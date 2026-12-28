package ide

// For the tests that compare them with a slower way to get the same.
var (
	Candidates = candidates
	Related    = related
)

func Match(typed, name string) (score int, ok bool) {
	q := newQuery(typed)
	return q.match(name)
}
