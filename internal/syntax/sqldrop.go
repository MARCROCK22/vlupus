package syntax

import (
	"slices"
	"strings"
)

// SqlDrop is where V stops understanding a block of sql. It does not tell then: it writes
// no query for any of the block, which does nothing and gives an empty result.
type SqlDrop struct {
	Span
	Why string
}

// sqlWord is one of the pieces that V reads in a block. It joins the tokens with spaces and cuts
// them again at the spaces, so the words of a string count as those outside of it.
type sqlWord struct {
	Span
	text string
	str  bool // whether it is only a part of a string
}

// sqlSigns are the signs that V keeps. Of the others nothing is left.
var sqlSigns = func() (t [keywordEnd]bool) {
	for _, k := range []Kind{Comma, Dot, Assign, Define, Eq, Ne, Lt, Le, Gt, Ge, Plus, Minus, Star, Slash, Percent, Power,
		AndAnd, OrOr, LParen, RParen, LBrace, RBrace, LBrack, RBrack, NotIn, NotIs} {
		t[k] = true
	}
	return t
}()

// sqlRead is what V makes of a block of sql.
type sqlRead struct {
	drop, refused *SqlDrop  // where it gives up the block, or refuses it with an error, nil if it does not or if it is not certain
	fails         []SqlDrop // what it writes a query for that always fails
	full          bool      // it may understand the block in another way, by the rules of sql_has_full_feature
	from, where   int32     // the places of what follows the first of each, -1 if there is none
	n             int       // the statements that it reads, -1 if it refuses the block
}

// readSql returns what V makes of a block with the tokens in, by the rules of
// parse_sql_transform_stmts.
func readSql(src string, in []Token) (read sqlRead) {
	words := make([]sqlWord, 0, len(in))
	for _, t := range in {
		text, ok := sqlText(src, t)
		if !ok {
			return sqlRead{full: true, from: -1, where: -1, n: -1}
		}
		if text == "" {
			continue
		}
		for s := range strings.SplitSeq(text, " ") {
			words = append(words, sqlWord{Span{t.Pos, t.End}, s, t.Kind == String && len(s) < len(text)})
		}
	}
	after := func(s string) int32 {
		i := slices.IndexFunc(words, func(w sqlWord) bool { return w.text == s })
		if i < 0 || i+1 == len(words) {
			return -1
		}
		return words[i+1].P
	}
	read.from, read.where = after("from"), after("where")
	r := &sqlReader{w: sqlJoined(words)}
	all := len(r.w)
	for i, w := range r.w {
		switch w.text {
		case "with":
			read.full = read.full || i == 0
		case "group":
			read.full = read.full || r.at(i+1, all) == "by"
		case "having", "union", "intersect", "except":
			read.full = true
		case "order":
			read.full = read.full || strings.HasSuffix(r.at(i+2, all), "()")
		case "select":
			read.full = read.full || i > 0 && r.w[i-1].text == "("
		}
	}
	if read.refused = sqlRefused(words); all == 0 || read.refused != nil {
		read.n = -1
		return read
	}
	for i := 0; i < all && r.drop == nil; read.n++ {
		i = r.stmt(i)
	}
	read.drop, read.fails = r.drop, r.fails
	return read
}

// sqlText returns what V keeps of a token. ok is false if it is not known.
func sqlText(src string, t Token) (text string, ok bool) {
	text = src[t.Pos:t.End]
	switch k := t.Kind; {
	case k == Name || k == Number || k.IsKeyword() || sqlSigns[k]:
		return text, true
	case k == Rune:
		return strings.Trim(text, "`"), true
	case k == Unknown || k == Lifetime || k == Hash || k == Amp: // V refuses the last one
		return "", false
	case k != String:
		return "", true
	}
	var b strings.Builder
	last := 0
	ok = true
	Interpolations(text, func(from, to int) {
		b.WriteString(text[last:from])
		toks, _, _ := Tokens(text, from, to)
		glued := true
		for _, t := range toks {
			s, known := sqlText(text, t)
			ok = ok && known && !strings.Contains(s, "${")
			if s == "" {
				continue
			}
			if !glued && s != "." {
				b.WriteByte(' ')
			}
			b.WriteString(s)
			glued = s == "."
		}
		last = to
	})
	b.WriteString(text[last:])
	if text = b.String(); text[0] == 'r' || text[0] == 'j' {
		text = "'" + text + "'"
	}
	return text, ok
}

// sqlRefused returns where V refuses a block with an error for how it is written, before it
// tries to understand it, nil if it does not.
func sqlRefused(w []sqlWord) *SqlDrop {
	at := func(i int) string {
		if i < len(w) {
			return w[i].text
		}
		return ""
	}
	no := func(i int, why string) *SqlDrop {
		i = min(i, len(w)-1)
		if w[i].str {
			why = sqlInText
		}
		return &SqlDrop{w[i].Span, why}
	}
	find := func(s string) int { return slices.IndexFunc(w, func(x sqlWord) bool { return x.text == s }) }
	from, where := find("from"), find("where")
	tests, verb := false, ""
	if from >= 0 && w[from].str && where >= 0 { // V takes what follows it for the table
		last := from+2 >= len(w) || w[from+2].P != w[from].P
		if where > from || last && w[0].text != "dynamic" {
			return no(from, "")
		}
	}
	for i, x := range w {
		switch x.text {
		case "select", "update", "delete":
			if !x.str {
				verb = x.text
			}
		case "insert": // a struct that is written there
			if at(i+2) == "into" {
				continue
			}
			for _, y := range w[i+1:] {
				if y.text == "{" {
					return no(i+1, "`insert` only takes a variable: put this in one first")
				}
				if y.text == "into" {
					break
				}
			}
		case "sum", "avg": // of something that is not a column
			if i > 0 && (w[i-1].text == "select" || w[i-1].text == "distinct") && at(i+1) == "(" {
				if end := sqlPair(w, i+1, "(", ")"); end >= 0 && end != i+3 {
					return no(i, "`"+x.text+"` takes one column alone, as in `"+x.text+"(age)`")
				}
			}
		case "order":
			if from >= 0 && i > from && at(i+1) == "by" && i+2 < len(w) && (!sqlName(at(i+2)) || isDigit(at(i + 2)[0])) {
				return no(i+2, "`order by` only takes a column, or a function without arguments")
			}
		case "like", "ilike":
			if s := at(i + 1); i > 0 && s != "" && (!sqlName(w[i-1].text) || !sqlName(s) && !sqlQuoted(s)) {
				if sqlName(w[i-1].text) {
					i++
				}
				return no(i, "`"+x.text+"` goes between a column and a text, or a variable that holds one")
			}
			tests = tests || i > where+1
		case "==", "!=", "<", ">", "<=", ">=", "in", "!in", "is", "!is", "=":
			if x.str && verb != "update" && i+1 < len(w) && w[i+1].P == x.P && sqlName(w[i+1].text) && !isDigit(w[i+1].text[0]) &&
				!strings.HasPrefix(w[i+1].text, ".") && w[0].text != "dynamic" { // it takes what follows for a value
				return no(i, "")
			}
			tests = tests || i > where+1
		}
	}
	if at(from+2) == "[" && sqlPair(w, from+2, "[", "]") < 0 {
		return nil // it does not find the table
	}
	if from >= 0 && from+1 < len(w) && where >= 0 && where+1 < len(w) && !tests && w[0].text != "dynamic" {
		return no(where+1, "a `where` has to compare a column with something, as in `where id == 1`")
	}
	return nil
}

// sqlJoined joins the names that have a dot between them, and the calls without arguments.
func sqlJoined(in []sqlWord) (out []sqlWord) {
	call := func(i int) bool { return i+1 < len(in) && in[i].text == "(" && in[i+1].text == ")" }
	for i := 0; i < len(in); {
		w := in[i]
		i++
		switch {
		case w.text == "":
			continue
		case sqlName(w.text) && call(i):
			w.text += "()"
			w.E = in[i+1].E
			i += 2
		case w.text == "." && i < len(in):
			w.text += in[i].text
			w.E = in[i].E
			if i++; call(i) {
				w.text += "()"
				w.E = in[i+1].E
				i += 2
			}
			if n := len(out); n > 0 && sqlName(out[n-1].text) && (!slices.Contains(sqlAlone, out[n-1].text) ||
				n > 1 && slices.Contains([]string{"table", "into", "from", "update"}, out[n-2].text)) {
				out[n-1].text += w.text
				out[n-1].E = w.E
				continue
			}
		}
		out = append(out, w)
	}
	return out
}

// sqlAlone are the words that no dot follows.
var sqlAlone = strings.Fields(`create drop delete table insert upsert into select from where update set order by limit offset
	dynamic distinct and or in is none nil true false`)

// sqlName reports whether V takes a word for a name, a number too.
func sqlName(s string) bool {
	for i := range len(s) {
		if c := s[i]; !isLetter(c) && !isDigit(c) && c != '.' {
			return false
		}
	}
	return s != ""
}

func sqlQuoted(s string) bool {
	return len(s) > 1 && (s[0] == '\'' || s[0] == '"') && s[len(s)-1] == s[0]
}

// sqlDigits reports whether s is a number without a sign, with a dot at most.
func sqlDigits(s string) bool {
	return s != "" && s != "." && strings.Trim(s, "0123456789.") == "" && strings.Count(s, ".") < 2
}

// sqlSingle reports whether V takes a word for a value by itself.
func sqlSingle(s string) bool {
	return sqlName(strings.TrimSuffix(s, "()")) || sqlQuoted(s) || strings.HasPrefix(s, ".")
}

// sqlPair returns where the bracket at i closes, -1 if it does not.
func sqlPair(w []sqlWord, i int, open, end string) int {
	depth := 0
	for ; i < len(w); i++ {
		switch w[i].text {
		case open:
			depth++
		case end:
			if depth--; depth == 0 {
				return i
			}
		}
	}
	return -1
}

// sqlQualifier returns what goes before the last dot of a word, and lastName what goes after it.
func sqlQualifier(s string) string { return s[:max(strings.LastIndexByte(s, '.'), 0)] }

func lastName(s string) string { return s[strings.LastIndexByte(s, '.')+1:] }

// sqlReader reads a block as V does, until something that V does not understand. What reads a
// part goes from the word i to end, and returns where it ends.
type sqlReader struct {
	w     []sqlWord
	key   int // the word that begins the part
	drop  *SqlDrop
	fails []SqlDrop
	known bool // the statement is in fails already
	joins bool // the statement is about several tables
}

const sqlInText = "V also looks for the words of SQL in the strings, so put this one in a variable"

// at returns the word i, or "" from end on.
func (r *sqlReader) at(i, end int) string {
	if i < end {
		return r.w[i].text
	}
	return ""
}

// lose takes note that V gives up at the word i of a part.
func (r *sqlReader) lose(i int, why string) int {
	i = min(i, len(r.w)-1)
	for _, k := range []int{r.key, i} {
		if r.w[k].str {
			i, why = k, sqlInText
			break
		}
	}
	r.drop = &SqlDrop{r.w[i].Span, why}
	return len(r.w)
}

// fail takes note that the query always fails because of the word i.
func (r *sqlReader) fail(i int, why string) {
	if r.known {
		return
	}
	r.known = true
	if r.joins { // V leaves out some of what is wrong there
		why, _ = strings.CutSuffix(why, ": the query always fails")
	}
	if i = min(i, len(r.w)-1); r.w[i].str {
		why = sqlInText
	}
	r.fails = append(r.fails, SqlDrop{r.w[i].Span, why})
}

// until returns the first word from i on that is outside of any bracket and one of the words, or
// begins a statement if there are none.
func (r *sqlReader) until(i, end int, words ...string) int {
	depth := 0
	for ; i < end; i++ {
		switch r.w[i].text {
		case "{", "(", "[":
			depth++
		case "}", ")", "]":
			depth = max(depth-1, 0)
		}
		if depth == 0 && (slices.Contains(words, r.w[i].text) || len(words) == 0 && r.begins(i)) {
			break
		}
	}
	return i
}

// begins reports whether a statement begins at the word i.
func (r *sqlReader) begins(i int) bool {
	next := r.at(i+1, len(r.w))
	switch r.w[i].text {
	case "insert", "upsert", "select", "delete", "update":
		return true
	case "create", "drop":
		return next == "table"
	case "dynamic":
		return next == "select" || next == "update"
	}
	return false
}

func (r *sqlReader) stmt(i int) int {
	r.key, r.known = i, false
	verb := r.w[i].text
	if !r.begins(i) {
		if i > 0 {
			return r.lose(i, "it does not expect `"+verb+"` here")
		}
		return r.lose(i, "it knows no statement that begins with `"+verb+"`")
	}
	all := len(r.w)
	switch verb {
	case "create", "drop":
		return r.table(i+2, all)
	case "insert", "upsert":
		switch name := r.at(i+1, all); {
		case r.at(i+2, all) == "into" && sqlName(name) && !isDigit(name[0]) && name[0] != '.':
			return r.table(i+3, all)
		case name == "" || name == "into" || sqlName(name) && r.at(i+2, all) != "(" && r.at(i+2, all) != "[":
			return r.lose(i, "it only takes `"+verb+" variable into Table`")
		}
		return r.lose(i+1, "it can only "+verb+" a variable")
	}
	first, dynamic := i, verb == "dynamic"
	if dynamic {
		i++
		verb = r.w[i].text
	}
	end := r.until(i+1, all)
	switch verb {
	case "select":
		i = r.choose(i+1, end)
	case "delete":
		if r.at(i+1, end) != "from" {
			return r.lose(i, "`from` is missing")
		}
		i = r.table(i+2, end)
	case "update":
		if i = r.table(i+1, end); r.drop != nil {
			break
		}
		if r.at(i, end) != "set" {
			return r.lose(i-1, "`set` is missing")
		}
		i = r.sets(i+1, end, dynamic)
	}
	if r.drop != nil {
		return end
	}
	in := r.tail(i, end, dynamic)
	_, where := in["where"]
	offset, skips := in["offset"]
	switch {
	case r.drop != nil:
	case verb == "select":
		if _, ok := in["limit"]; skips && !ok {
			r.fail(offset, "an `offset` needs a `limit` too: without one the query always fails")
		}
	case !where:
		for k := first; k < end; k++ {
			if w := r.w[k]; w.str && slices.Contains([]string{"(", "{", "[", "where"}, w.text) {
				r.fail(k, "") // it hides what follows
			}
		}
		r.fail(first, "`"+verb+"` needs a `where`: without one the query always fails")
	default:
		for _, w := range []string{"order", "limit", "offset"} {
			if i, ok := in[w]; ok {
				r.fail(i, "`"+verb+"` has no `"+w+"`: the query always fails with one")
			}
		}
	}
	return end
}

// table reads the name of a table.
func (r *sqlReader) table(i, end int) int {
	name := r.at(i, end)
	if !sqlName(name) || name == "join" || name == "on" || slices.Contains(sqlAlone, name) {
		return r.lose(i-1, "the table is missing")
	}
	if last := lastName(name); isDigit(name[0]) || name[0] == '.' || last == "" || strings.Count(name, ".") > 1 ||
		(last[0] < 'A' || last[0] > 'Z') && (last != name || slices.Contains(Keywords(), name)) {
		return r.lose(i, "it only takes a struct for a table")
	}
	if i++; r.at(i, end) == "[" {
		if k := sqlPair(r.w[:end], i, "[", "]"); k > i+1 {
			return k + 1
		}
		return r.lose(i, "the name of the table is not complete")
	}
	return i
}

// choose reads what a select gives, the table and those that it joins.
func (r *sqlReader) choose(i, end int) int {
	if r.at(i, end) == "distinct" {
		i++
	}
	switch w := r.at(i, end); w {
	case "count":
		if i++; r.at(i, end) != "from" {
			return r.lose(i-1, "it only counts rows, with `select count from`")
		}
	case "sum", "avg", "min", "max":
		if i += 4; r.at(i-3, end) != "(" || !sqlName(r.at(i-2, end)) || r.at(i-1, end) != ")" || r.at(i, end) != "from" {
			return r.lose(i-4, "it only takes `select "+w+"(column) from`")
		}
	default:
		for name := false; r.at(i, end) != "from"; i++ {
			w := r.at(i, end)
			if w == "" {
				return r.lose(i-1, "`from` is missing")
			}
			if w != "," && (name || !sqlName(w)) {
				return r.lose(i, "it only selects columns, with a comma between them")
			}
			if sqlDigits(w) {
				r.fail(i, "V looks for a column called `"+w+"`, which no table has: the query always fails")
			}
			name = w != ","
		}
	}
	from := i + 1
	i = r.table(from, end)
	tables := []string{r.at(from, end)}
	for r.drop == nil {
		k := i
		switch r.at(k, end) {
		case "inner", "left", "right":
			k++
		case "full":
			if k++; r.at(k, end) == "outer" {
				k++
			}
		}
		if r.at(k, end) != "join" {
			break
		}
		r.key = k
		if i = r.table(k+1, end); r.drop != nil {
			break
		}
		mine := r.w[k+1].text
		a, b := sqlQualifier(r.at(i+1, end)), sqlQualifier(r.at(i+3, end))
		if r.at(i, end) != "on" || r.at(i+2, end) != "==" || a == "" || b == "" {
			return r.lose(i-1, "it only joins a table with `on Table.column == Other.column`")
		}
		any := func(s string) bool { return len(s) == 1 && s[0] >= 'A' && s[0] <= 'Z' } // as T
		is := func(q string) func(string) bool {
			return func(t string) bool { return any(q) || any(t) || lastName(q) == lastName(t) }
		}
		if !(is(b)(mine) && slices.ContainsFunc(tables, is(a))) && !(is(a)(mine) && slices.ContainsFunc(tables, is(b))) {
			return r.lose(i+1, "it only joins `"+mine+"` by one of its columns and one of a table before it")
		}
		tables = append(tables, mine)
		r.joins = true
		i += 4
	}
	return i
}

// sets reads what an update writes.
func (r *sqlReader) sets(i, end int, dynamic bool) int {
	from := i
	if dynamic {
		i = r.until(i, end, "where")
	}
	for !dynamic && i < end && r.w[i].text != "where" {
		if !sqlName(r.w[i].text) || r.at(i+1, end) != "=" {
			return r.lose(i, "it only sets `column = value`, with a comma between them")
		}
		to := r.until(i+2, end, ",", "where")
		if to == i+2 {
			return r.lose(i+1, "the value is missing")
		}
		r.written(i+2, to)
		if i = to; r.at(i, end) == "," {
			r.key = i
			i++
		}
	}
	if i == from {
		return r.lose(i-1, "there is nothing to set")
	}
	return i
}

// written reads one of the values that an update writes.
func (r *sqlReader) written(i, end int) {
	depth, last := 0, false // whether an operand is before this
	for from := i; i < end; i++ {
		w := r.w[i].text
		if r.w[i].str && !(last && r.w[i].P != r.w[i-1].P && depth == 0 && i > from) { // the rest of a string is not read
			last = true
			continue
		}
		operand := r.w[i].str || sqlDigits(w) || sqlQuoted(w) || sqlName(strings.TrimSuffix(w, "()")) && !sqlJoins[w]
		if last && w[0] == '.' { // .name, after a bracket
			continue
		}
		switch w {
		case "(", "[", "{":
			depth++
		case ")", "]", "}":
			depth--
		case "=":
			r.fail(i-1, "a `,` is missing before this column")
			return
		case ";":
			r.fail(i, "the columns are separated with `,`")
			return
		case "&&", "||":
			r.fail(i, "V does not read `"+w+"` in the value of a column: put it in a variable first")
			return
		}
		if depth == 0 && last && operand && r.at(i+1, end) != "=" {
			r.fail(i, "an operator or a `,` is missing before this")
			return
		}
		last = operand || w == ")" || w == "]"
	}
}

// sqlJoins are the names that go between two values, or before one.
var sqlJoins = map[string]bool{"or": true, "and": true, "not": true, "in": true, "is": true, "as": true, "like": true, "ilike": true, "if": true, "else": true,
	"match": true, "fn": true, "unsafe": true, "mut": true, "spawn": true, "go": true, "sizeof": true, "typeof": true}

// tail reads what follows the tables, and returns where each of its parts begins.
func (r *sqlReader) tail(i, end int, dynamic bool) map[string]int {
	seen, in := map[string]bool{}, map[string]int{}
	last := "" // the one before
	for i < end && r.drop == nil {
		w := r.w[i].text
		r.key = i
		if seen[w] {
			r.lose(i, "there is more than one `"+w+"`")
			return in
		}
		in[w] = i
		i++
		switch w {
		case "where":
			to := r.until(i, end, "order", "limit", "offset")
			if i == to {
				r.lose(i-1, "the condition is missing")
			} else if !dynamic {
				seen[w] = r.tests(i, to)
			}
			i = to
		case "order":
			if r.at(i, end) != "by" || !sqlName(r.at(i+1, end)) {
				r.lose(i-1, "it only takes `order by column`")
				return in
			}
			seen[w] = true
			if i += 2; r.at(i, end) == "asc" || r.at(i, end) == "desc" {
				i++
			}
		case "limit", "offset":
			seen[w] = true
			switch s := r.at(i, end); {
			case (s == "-" || s == "+") && sqlDigits(r.at(i+1, end)) && !strings.Contains(r.w[i+1].text, "."):
				i++
			case s == "":
				r.lose(i-1, "the value is missing")
			case !sqlSingle(s):
				r.lose(i, "`"+w+"` only takes a number or a variable")
			}
			i++
		default:
			switch last {
			case "order":
				r.lose(i-1, "it only orders by a column, `asc` or `desc`")
			case "limit", "offset":
				r.lose(i-1, "`"+last+"` only takes a number or a variable")
			default:
				r.lose(i-1, "it does not expect `"+w+"` here")
			}
		}
		last = w
	}
	return in
}

// tests reads the conditions of a query that is not dynamic. It reports whether V takes them: for
// some values it writes an error instead, which the program gives when it runs.
func (r *sqlReader) tests(i, end int) bool {
	from, done := i, false // whether a condition is before this
	var open []int
	missing := func() string {
		if i == from {
			return "a condition is missing here: the query always fails"
		}
		return "a condition is missing after `" + r.w[i-1].text + "`: the query always fails"
	}
	for i < end {
		switch w := r.w[i].text; w {
		case "(":
			if done {
				r.fail(i, "`&&` or `||` is missing before this: the query always fails")
			}
			open = append(open, i)
			i++
			continue
		case ")":
			if !done {
				r.fail(i, missing())
			} else if len(open) == 0 {
				r.fail(i, "no `(` goes with this `)`: the query always fails")
			}
			open = open[:max(len(open)-1, 0)]
			i++
			continue
		case "&&", "and", "||", "or":
			if !done {
				r.fail(i, missing())
			}
			done = false
			i++
			continue
		}
		if sqlDigits(r.w[i].text) {
			r.fail(i, "the column goes first, and then what it is compared with")
			return false
		}
		op := r.at(i+1, end)
		from := min(i+2, end)
		to := r.value(from, end)
		var value []string
		for _, w := range r.w[from:to] {
			value = append(value, w.text)
		}
		bare := sqlBare(value)
		null := len(bare) == 1 && (bare[0] == "none" || bare[0] == "nil")
		switch {
		case !sqlName(r.w[i].text):
			r.lose(i, "it only compares `column == value`, with the column alone")
			return false
		case i+2 >= end || to == from:
			r.lose(i, "the value is missing")
			return false
		}
		switch op {
		case "is", "!is":
			if len(value) != 1 || !null {
				r.fail(from, "`"+op+"` only goes before `none`: the query always fails")
				return false
			}
		case "==", "!=", "=":
		case "<", ">", "<=", ">=", "in", "!in", "like", "ilike":
			if null {
				r.lose(i, "it does not compare `"+bare[0]+"` with `"+op+"`")
				return false
			}
		default:
			r.lose(i, "it only compares `column == value`, with the column alone")
			return false
		}
		if !null && !sqlTakes(bare) {
			why := "V does not know how to read this value: the query always fails, so put it in a variable first"
			if bare[0] == "[" {
				why = "V takes no list that is written here: the query always fails, so put it in a variable first"
			} else if k := slices.IndexFunc(r.w[from+1:to], func(w sqlWord) bool { return sqlOperators[w.text] }); k > 0 {
				from += k
				why = "`&&` or `||` is missing before this: the query always fails"
			}
			r.fail(from, why)
			return false
		}
		for k := from; k < to; k++ { // it goes on in a pair of parentheses
			if w := r.w[k]; w.str && slices.Contains([]string{"and", "or", "&&", "||"}, w.text) {
				r.fail(k, "")
				return false
			}
		}
		if k := r.compares(from, to); k >= 0 {
			r.fail(k, "V takes all that follows `"+r.w[i].text+" "+op+"` for the value: write one comparison alone")
			return false
		}
		if done {
			r.fail(i, "`&&` or `||` is missing before this: the query always fails")
		}
		i, done = to, true
	}
	if !done && i > from {
		r.fail(i-1, missing())
	} else if len(open) > 0 {
		r.fail(open[len(open)-1], "no `)` goes with this `(`: the query always fails")
	}
	return true
}

// compares returns the first word from i to end that compares something, outside of any bracket, -1 if there is none.
func (r *sqlReader) compares(i, end int) int {
	for depth := 0; i < end; i++ {
		switch w := r.w[i]; w.text {
		case "(", "[", "{":
			depth++
		case ")", "]", "}":
			depth--
		case "==", "!=", "<", ">", "<=", ">=":
			if depth == 0 && !w.str {
				return i
			}
		}
	}
	return -1
}

// sqlOperators are those that go between a column and a value.
var sqlOperators = map[string]bool{"==": true, "!=": true, "<": true, ">": true, "<=": true, ">=": true, "=": true, "in": true, "!in": true, "is": true,
	"!is": true, "like": true, "ilike": true}

// sqlTakes reports whether V can write what a column is compared with, by the rules of
// sql_static_where_value_is_supported.
func sqlTakes(w []string) bool {
	w = sqlBare(w)
	if len(w) == 0 {
		return false
	}
	first, last := w[0], w[len(w)-1]
	if len(w) == 1 && (sqlSingle(first) || strings.Trim(first[:1], "+-") == "" && sqlDigits(first[1:])) ||
		first[0] == '.' || (first[0] == '\'' || first[0] == '"') && last[len(last)-1] == first[0] {
		return true
	}
	if base := sqlIndexed(w); base > 0 {
		return sqlTakes(w[:base])
	}
	if i := sqlOutside(w, "or"); i > 0 && i+1 < len(w) && w[i+1] == "{" && sqlClose(w, i+1, "{", "}") == len(w)-1 {
		return sqlTakes(w[:i]) && sqlTakes(w[i+2:len(w)-1])
	}
	if i := sqlOperator(w); i > 0 {
		return sqlTakes(w[:i]) && sqlTakes(w[i+1:])
	}
	if args, ok := sqlCall(w); ok {
		return sqlTakesAll(args)
	}
	if of, args, ok := sqlMember(w); ok {
		return sqlTakes(of) && sqlTakesAll(args)
	}
	return false
}

func sqlTakesAll(list [][]string) bool {
	return !slices.ContainsFunc(list, func(w []string) bool { return !sqlTakes(w) })
}

// sqlBare returns a value without the parentheses around it, and with its sign if it is a number.
func sqlBare(w []string) []string {
	for len(w) > 1 && sqlClose(w, 0, "(", ")") == len(w)-1 {
		w = w[1 : len(w)-1]
	}
	if len(w) == 2 && (w[0] == "-" || w[0] == "+") && sqlDigits(w[1]) {
		return []string{strings.TrimPrefix(w[0], "+") + w[1]}
	}
	return w
}

// sqlClose returns where the bracket at i closes, -1 if there is none or it does not.
func sqlClose(w []string, i int, open, end string) int {
	if w[i] != open {
		return -1
	}
	depth := 0
	for ; i < len(w); i++ {
		switch w[i] {
		case open:
			depth++
		case end:
			if depth--; depth == 0 {
				return i
			}
		}
	}
	return -1
}

// sqlOutside returns where a word is that no bracket has inside, -1 if it is not there.
func sqlOutside(w []string, word string) int {
	depth := 0
	for i, x := range w {
		switch x {
		case "{", "(", "[":
			depth++
		case "}", ")", "]":
			depth = max(depth-1, 0)
		case word:
			if depth == 0 {
				return i
			}
		}
	}
	return -1
}

// sqlIndexed returns how many words are before the indexes at the end of a value, 0 if it has
// none or V does not take what they are of.
func sqlIndexed(w []string) int {
	n := len(w)
	for n > 0 && w[n-1] == "]" {
		depth, open := 0, -1
		for i := n - 1; i >= 0 && open < 0; i-- {
			switch w[i] {
			case "]":
				depth++
			case "[":
				if depth--; depth == 0 {
					open = i
				}
			}
		}
		if open < 0 || open+1 >= n-1 {
			return 0
		}
		n = open
	}
	if n == 0 || n == len(w) {
		return 0
	}
	of := w[:n]
	if n == 1 {
		if !sqlName(strings.TrimSuffix(of[0], "()")) {
			return 0
		}
		return n
	}
	if sqlClose(of, 0, "(", ")") == n-1 {
		return n
	}
	if _, ok := sqlCall(of); ok {
		return n
	}
	if _, _, ok := sqlMember(of); ok {
		return n
	}
	return 0
}

// sqlOperator returns where the operator is that V works out the last in a value, 0 if none is.
func sqlOperator(w []string) int {
	groups := [][]string{{"==", "!=", ">=", "<=", ">", "<"}, {"+", "-"}, {"*", "/", "%"}}
	for _, group := range groups {
		depth := 0
		for i := len(w) - 1; i > 0; i-- {
			switch w[i] {
			case ")", "]", "}":
				depth++
			case "(", "[", "{":
				depth--
			}
			if depth == 0 && i+1 < len(w) && slices.Contains(group, w[i]) &&
				!slices.ContainsFunc(groups, func(g []string) bool { return slices.Contains(g, w[i-1]) }) {
				return i
			}
		}
	}
	return 0
}

// sqlCall returns the arguments of a value that is a call: f(a, b).
func sqlCall(w []string) (args [][]string, ok bool) {
	open := slices.Index(w, "(")
	if open <= 0 || sqlClose(w, open, "(", ")") != len(w)-1 {
		return nil, false
	}
	for _, x := range w[:open] {
		if !sqlName(x) {
			return nil, false
		}
	}
	return sqlArgs(w[open+1 : len(w)-1])
}

func sqlArgs(w []string) (args [][]string, ok bool) {
	depth, from := 0, 0
	for i, x := range w {
		switch x {
		case "(", "[", "{":
			depth++
		case ")", "]", "}":
			depth--
		case ",":
			if depth == 0 {
				if i == from {
					return nil, false
				}
				args = append(args, w[from:i])
				from = i + 1
			}
		}
	}
	if from < len(w) {
		args = append(args, w[from:])
	} else if from > 0 {
		return nil, false
	}
	return args, true
}

// sqlMember returns what a value takes a member of, and the arguments if it is a method:
// f(a).b(c).
func sqlMember(w []string) (of []string, args [][]string, ok bool) {
	depth, at := 0, 0
	for i := len(w) - 1; i > 0 && at == 0; i-- {
		switch w[i] {
		case ")", "]", "}":
			depth++
		case "(", "[", "{":
			depth--
		default:
			if depth == 0 && len(w[i]) > 1 && w[i][0] == '.' {
				at = i
			}
		}
	}
	if at == 0 {
		return nil, nil, false
	}
	name, call := strings.CutSuffix(w[at][1:], "()")
	for part := range strings.SplitSeq(name, ".") {
		if !sqlName(part) {
			return nil, nil, false
		}
	}
	if rest := w[at+1:]; len(rest) > 0 {
		if call || sqlClose(rest, 0, "(", ")") != len(rest)-1 {
			return nil, nil, false
		}
		if args, ok = sqlArgs(rest[1 : len(rest)-1]); !ok {
			return nil, nil, false
		}
	}
	if of = w[:at]; sqlOperator(of) > 0 {
		return nil, nil, false
	}
	return sqlBare(of), args, true
}

// value reads what a column is compared with.
func (r *sqlReader) value(i, end int) int {
	depth := 0
	for from := i; i < end; i++ {
		switch r.w[i].text {
		case "&&", "and", "||":
			if depth == 0 {
				return i
			}
		case "or":
			if depth == 0 && (i == from || r.at(i+1, end) != "{") {
				return i
			}
		case "(", "[", "{":
			depth++
		case ")", "]", "}":
			if depth == 0 {
				return i
			}
			depth--
		}
	}
	return i
}
