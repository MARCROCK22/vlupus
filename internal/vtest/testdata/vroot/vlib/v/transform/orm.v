module transform

struct Transformer {}

fn (t Transformer) sql_fallback_value(id int) int {
	return id
}

// transform_sql_expr leaves out the queries that V does not understand, as in V 0.5.3.
fn (t Transformer) transform_sql_expr(id int) int {
	return t.sql_fallback_value(id)
}
