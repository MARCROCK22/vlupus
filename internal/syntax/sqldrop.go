package syntax

import (
	"slices"
	"strings"
)

// SqlDrop is where V 0.5.3 stops understanding a block of sql. It does not tell then: it writes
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

// sqlDropped returns where V gives up a block with the tokens in, nil if it does not, if it says
// so or if it is not certain. The rules are those of parse_sql_transform_stmts of V. later tells
// that the versions after 0.5.3 may understand it, by the rules of sql_has_full_feature.
func sqlDropped(src string, in []Token) (drop *SqlDrop, later bool) {
	words := make([]sqlWord, 0, len(in))
	for _, t := range in {
		text, ok := sqlText(src, t)
		if !ok {
			return nil, true
		}
		if text == "" {
			continue
		}
		for s := range strings.SplitSeq(text, " ") {
			words = append(words, sqlWord{Span{t.Pos, t.End}, s, t.Kind == String && len(s) < len(text)})
		}
	}
	r := &sqlReader{w: sqlJoined(words)}
	all := len(r.w)
	for i, w := range r.w {
		switch w.text {
		case "with":
			later = later || i == 0
		case "group":
			later = later || r.at(i+1, all) == "by"
		case "having", "union", "intersect", "except":
			later = true
		case "order":
			later = later || strings.HasSuffix(r.at(i+2, all), "()")
		case "select":
			later = later || i > 0 && r.w[i-1].text == "("
		}
	}
	if all == 0 || sqlRefused(words) {
		return nil, later
	}
	for i := 0; i < all && r.drop == nil; {
		i = r.stmt(i)
	}
	return r.drop, later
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

// sqlRefused reports whether V refuses a block with an error for how it is written, before it
// tries to understand it.
func sqlRefused(w []sqlWord) bool {
	at := func(i int) string {
		if i < len(w) {
			return w[i].text
		}
		return ""
	}
	find := func(s string) int { return slices.IndexFunc(w, func(x sqlWord) bool { return x.text == s }) }
	from, where := find("from"), find("where")
	tests := false
	for i, x := range w {
		switch x.text {
		case "insert": // a struct that is written there
			if at(i+2) == "into" {
				continue
			}
			for _, y := range w[i+1:] {
				if y.text == "{" {
					return true
				}
				if y.text == "into" {
					break
				}
			}
		case "sum", "avg": // of something that is not a column
			if i > 0 && (w[i-1].text == "select" || w[i-1].text == "distinct") && at(i+1) == "(" {
				if end := sqlPair(w, i+1, "(", ")"); end >= 0 && end != i+3 {
					return true
				}
			}
		case "order":
			if from >= 0 && i > from && at(i+1) == "by" && i+2 < len(w) && (!sqlName(at(i+2)) || at(i+3) == "(") {
				return true
			}
		case "like", "ilike":
			if s := at(i + 1); i > 0 && s != "" && (!sqlName(w[i-1].text) || !sqlName(s) && !sqlQuoted(s)) {
				return true
			}
			tests = tests || i > where+1
		case "==", "!=", "<", ">", "<=", ">=", "in", "!in", "is", "!is":
			if x.str { // it takes what follows for a value
				return true
			}
			tests = tests || i > where+1
		}
	}
	return from >= 0 && where >= 0 && where+1 < len(w) && !tests && w[0].text != "dynamic"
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
	w    []sqlWord
	key  int // the word that begins the part
	drop *SqlDrop
}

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
			i, why = k, "it also looks for the words of SQL in the strings, so put this one in a variable"
			break
		}
	}
	r.drop = &SqlDrop{r.w[i].Span, why}
	return len(r.w)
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
	r.key = i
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
		case r.at(i+2, all) == "into" && sqlName(name):
			return r.table(i+3, all)
		case name == "" || name == "into" || sqlName(name) && r.at(i+2, all) != "(" && r.at(i+2, all) != "[":
			return r.lose(i, "it only takes `"+verb+" variable into Table`")
		}
		return r.lose(i+1, "it can only "+verb+" a variable")
	}
	dynamic := verb == "dynamic"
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
	if r.drop == nil {
		r.tail(i, end, dynamic)
	}
	return end
}

// table reads the name of a table.
func (r *sqlReader) table(i, end int) int {
	if !sqlName(r.at(i, end)) || slices.Contains(sqlAlone, r.w[i].text) {
		return r.lose(i-1, "the table is missing")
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
		is := func(q string) func(string) bool {
			return func(t string) bool { return len(q) == 1 || len(t) == 1 || lastName(q) == lastName(t) } // T can be any
		}
		if !(is(b)(mine) && slices.ContainsFunc(tables, is(a))) && !(is(a)(mine) && slices.ContainsFunc(tables, is(b))) {
			return r.lose(i+1, "it only joins `"+mine+"` by one of its columns and one of a table before it")
		}
		tables = append(tables, mine)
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

// tail reads what follows the tables.
func (r *sqlReader) tail(i, end int, dynamic bool) {
	seen := map[string]bool{}
	last := "" // the one before
	for i < end && r.drop == nil {
		w := r.w[i].text
		r.key = i
		if seen[w] {
			r.lose(i, "there is more than one `"+w+"`")
			return
		}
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
				return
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
}

// tests reads the conditions of a query that is not dynamic. It reports whether V certainly
// takes them: for some values it writes an error instead, which the program gives.
func (r *sqlReader) tests(i, end int) (sure bool) {
	sure = true
	for i < end {
		switch r.w[i].text {
		case "(", ")", "&&", "and", "||", "or":
			i++
			continue
		}
		op := r.at(i+1, end)
		from := min(i+2, end)
		to := r.value(from, end)
		text := sqlValueText(r.w[from:to])
		null := text == "none" || text == "nil"
		why := ""
		switch op {
		case "is", "!is":
			if to > from && sqlName(r.w[i].text) && !null {
				return false
			}
		case "==", "!=", "=":
		case "<", ">", "<=", ">=", "in", "!in", "like", "ilike":
			if null {
				why = "it does not compare `" + text + "` with `" + op + "`"
			}
		default:
			why = "it only compares `column == value`, with the column alone"
		}
		switch {
		case !sqlName(r.w[i].text):
			why = "it only compares `column == value`, with the column alone"
		case to == from && why == "":
			why = "the value is missing"
		}
		if why != "" {
			if sure {
				r.lose(i, why)
			}
			return false
		}
		sure = sure && (sqlSingle(text) || strings.HasPrefix(text, "-") && sqlDigits(text[1:]))
		i = to
	}
	return sure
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

// sqlValueText joins the words of a value, without the parentheses around it.
func sqlValueText(w []sqlWord) string {
	for len(w) > 1 && w[0].text == "(" && sqlPair(w, 0, "(", ")") == len(w)-1 {
		w = w[1 : len(w)-1]
	}
	if len(w) == 2 && (w[0].text == "-" || w[0].text == "+") && sqlDigits(w[1].text) {
		return strings.TrimPrefix(w[0].text+w[1].text, "+")
	}
	var b strings.Builder
	for i, x := range w {
		if i > 0 {
			b.WriteByte(' ')
		}
		b.WriteString(x.text)
	}
	return b.String()
}
