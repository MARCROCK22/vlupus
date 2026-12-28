package sema

// Mentions returns the uses of what has a name, in order.
func (in *Info) Mentions(name string) (list []Use) {
	for _, u := range in.Uses {
		if u.Obj != nil && u.Obj.Name == name {
			list = append(list, u)
		}
	}
	return list
}
