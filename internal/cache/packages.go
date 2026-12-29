package cache

import (
	"maps"
	"path/filepath"
	"strings"

	"github.com/MARCROCK22/vlupus/internal/project"
	"github.com/MARCROCK22/vlupus/internal/sema"
)

type pkgKey struct {
	key    string
	target project.Target
}

// folder returns the directory that the files of the package are in.
func (k pkgKey) folder() string {
	key := strings.TrimSuffix(k.key, hiddenSuffix)
	if IsSource(key) {
		return filepath.Dir(key)
	}
	return key
}

// packages has those of a state. There can be thousands, since each test is one, and an
// edit leaves almost all of them as they are: the states before and after share these.
type packages struct {
	base map[pkgKey]*lazy[*sema.Package] // all of them built, and nobody changes it
	gone map[string]bool                 // the folders whose packages in base are of another state
	own  map[pkgKey]*lazy[*sema.Package]
}

func newPackages() packages {
	return packages{gone: map[string]bool{}, own: map[pkgKey]*lazy[*sema.Package]{}}
}

// get returns a package, which nobody may have built yet.
func (p *packages) get(k pkgKey) *lazy[*sema.Package] {
	if e := p.own[k]; e != nil {
		return e
	}
	if e := p.base[k]; e != nil && !p.gone[k.folder()] {
		return e
	}
	e := &lazy[*sema.Package]{}
	p.own[k] = e
	return e
}

// many is how many packages, or folders without them, are apart from the shared ones.
const many = 64

// next returns the packages for a state after this one. One that is still being built may
// read files that the next state does not have yet, which would then hold them twice.
func (p *packages) next() packages {
	built := map[pkgKey]*lazy[*sema.Package]{}
	for k, e := range p.own {
		if e.done.Load() {
			built[k] = e
		}
	}
	if len(built) <= many && len(p.gone) <= many {
		return packages{p.base, maps.Clone(p.gone), built}
	}
	for k := range built {
		delete(p.own, k)
	}
	for k, e := range p.base {
		if !p.gone[k.folder()] {
			built[k] = e
		}
	}
	p.base, p.gone = built, map[string]bool{}
	n := newPackages()
	n.base = built
	return n
}

// forget drops the packages of some folders.
func (p *packages) forget(folders ...string) {
	for _, dir := range folders {
		p.gone[dir] = true
	}
	maps.DeleteFunc(p.own, func(k pkgKey, _ *lazy[*sema.Package]) bool { return p.gone[k.folder()] })
}

// forgetIf drops those of the folders that a function chooses.
func (p *packages) forgetIf(drop func(folder string) bool) {
	known := map[string]bool{}
	for _, list := range []map[pkgKey]*lazy[*sema.Package]{p.base, p.own} {
		for k := range list {
			if dir := k.folder(); !p.gone[dir] || p.own[k] != nil {
				known[dir] = true
			}
		}
	}
	for dir := range known {
		if drop(dir) {
			p.forget(dir)
		}
	}
}
