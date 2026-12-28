module main

import os
import time
import strings
import json2
import net.http
import encoding.base64

enum Color {
	red
	green
}

struct Point {
	x    int
	y    f64
	tags []string
	next &Point = unsafe { nil }
}

fn (p Point) moved(d int) Point {
	return Point{
		...p
		x: p.x + d
	}
}

fn (p &Point) maybe() ?string {
	return if p.x > 0 { 'a' } else { none }
}

struct Box[T] {
	item  T
	items []T
}

fn (b Box[T]) first() T {
	return b.item
}

interface Named {
	name() string
}

struct Dog {}

fn (d Dog) name() string {
	return 'dog'
}

type Shape = Point | Dog
type Id = u64

const limit = 3.5
const names = ['a', 'b']

fn pair() (int, string) {
	return 1, 'a'
}

fn may_fail(n int) ![]Point {
	if n < 0 {
		return error('negative')
	}
	return [Point{}]
}

fn same[T](a T) T {
	return a
}

fn wrap[T](a T) Box[T] {
	return Box[T]{
		item: a
	}
}


fn case_01() ! {
	v01 := 1
	println('v01 ' + typeof(v01).name)
}

fn case_02() ! {
	v02 := 1.5
	println('v02 ' + typeof(v02).name)
}

fn case_03() ! {
	d01 := 1
	v03 := 'text ${d01}'
	println('v03 ' + typeof(v03).name)
}

fn case_04() ! {
	v04 := `a`
	println('v04 ' + typeof(v04).name)
}

fn case_05() ! {
	d02 := 1.5
	v05 := d02 > 1
	println('v05 ' + typeof(v05).name)
}

fn case_06() ! {
	v06 := [1, 2, 3]
	println('v06 ' + typeof(v06).name)
}

fn case_07() ! {
	v07 := {
		'a': 1.5
	}
	println('v07 ' + typeof(v07).name)
}

fn case_08() ! {
	v08 := [][]string{}
	println('v08 ' + typeof(v08).name)
}

fn case_09() ! {
	v09 := u8(7)
	println('v09 ' + typeof(v09).name)
}

fn case_10() ! {
	d09 := u8(7)
	v10 := i64(d09) + 1
	println('v10 ' + typeof(v10).name)
}

fn case_11() ! {
	v11 := limit
	println('v11 ' + typeof(v11).name)
}

fn case_12() ! {
	v12 := names[0]
	println('v12 ' + typeof(v12).name)
}

fn case_13() ! {
	d06 := [1, 2, 3]
	v13 := d06[0..2]
	println('v13 ' + typeof(v13).name)
}

fn case_14() ! {
	d07 := {
		'a': 1.5
	}
	v14 := d07['a']
	println('v14 ' + typeof(v14).name)
}

fn case_15() ! {
	d01 := 1
	d03 := 'text ${d01}'
	v15 := d03.split(' ')
	println('v15 ' + typeof(v15).name)
}

fn case_16() ! {
	d01 := 1
	d03 := 'text ${d01}'
	v16 := d03.len
	println('v16 ' + typeof(v16).name)
}

fn case_17() ! {
	d01 := 1
	d03 := 'text ${d01}'
	v17 := d03[0]
	println('v17 ' + typeof(v17).name)
}

fn case_18() ! {
	d01 := 1
	d03 := 'text ${d01}'
	v18 := d03.to_upper().bytes()
	println('v18 ' + typeof(v18).name)
}

fn case_19() ! {
	d06 := [1, 2, 3]
	v19 := d06.map(it * 2)
	println('v19 ' + typeof(v19).name)
}

fn case_20() ! {
	d06 := [1, 2, 3]
	v20 := d06.map(it.str())
	println('v20 ' + typeof(v20).name)
}

fn case_21() ! {
	d01 := 1
	d03 := 'text ${d01}'
	d15 := d03.split(' ')
	v21 := d15.filter(it.len > 1)
	println('v21 ' + typeof(v21).name)
}

fn case_22() ! {
	d01 := 1
	d03 := 'text ${d01}'
	d15 := d03.split(' ')
	v22 := d15.map(it.len > 1)
	println('v22 ' + typeof(v22).name)
}

fn case_23() ! {
	d07 := {
		'a': 1.5
	}
	v23 := d07.keys()
	println('v23 ' + typeof(v23).name)
}

fn case_24() ! {
	d06 := [1, 2, 3]
	v24 := d06.len + 1
	println('v24 ' + typeof(v24).name)
}

fn case_25() ! {
	v25 := Point{
		x:    1
		tags: ['t']
	}
	println('v25 ' + typeof(v25).name)
}

fn case_26() ! {
	v26 := &Point{
		x: 1
	}
	println('v26 ' + typeof(v26).name)
}

fn case_27() ! {
	d25 := Point{
		x:    1
		tags: ['t']
	}
	v27 := d25.y
	println('v27 ' + typeof(v27).name)
}

fn case_28() ! {
	d25 := Point{
		x:    1
		tags: ['t']
	}
	v28 := d25.tags.first()
	println('v28 ' + typeof(v28).name)
}

fn case_29() ! {
	d25 := Point{
		x:    1
		tags: ['t']
	}
	v29 := d25.moved(1).x
	println('v29 ' + typeof(v29).name)
}

fn case_30() ! {
	d26 := &Point{
		x: 1
	}
	v30 := d26.maybe() or { 'nothing' }
	println('v30 ' + typeof(v30).name)
}

fn case_31() ! {
	d26 := &Point{
		x: 1
	}
	v31 := d26.maybe()
	println('v31 ' + typeof(v31).name)
}

fn case_32() ! {
	v32 := may_fail(1) or { [] }
	println('v32 ' + typeof(v32).name)
}

fn case_33() ! {
	v33 := may_fail(1)![0].moved(2)
	println('v33 ' + typeof(v33).name)
}

fn case_34() ! {
	v34, v35 := pair()
	println('v34 ' + typeof(v34).name)
	println('v35 ' + typeof(v35).name)
}

fn case_36() ! {
	d25 := Point{
		x:    1
		tags: ['t']
	}
	v36 := same(d25)
	println('v36 ' + typeof(v36).name)
}

fn case_37() ! {
	v37 := same[u16](1)
	println('v37 ' + typeof(v37).name)
}

fn case_38() ! {
	v38 := wrap('a')
	println('v38 ' + typeof(v38).name)
}

fn case_39() ! {
	v39 := wrap(2.5).first()
	println('v39 ' + typeof(v39).name)
}

fn case_40() ! {
	d38 := wrap('a')
	v40 := d38.items
	println('v40 ' + typeof(v40).name)
}

fn case_41() ! {
	d02 := 1.5
	d05 := d02 > 1
	v41 := if d05 { 'yes' } else { 'no' }
	println('v41 ' + typeof(v41).name)
}

fn case_42() ! {
	d01 := 1
	d25 := Point{
		x:    1
		tags: ['t']
	}
	v42 := match d01 {
		1 { d25 }
		else { Point{} }
	}
	println('v42 ' + typeof(v42).name)
}

fn case_43() ! {
	v43 := Color.red
	println('v43 ' + typeof(v43).name)
}

fn case_44() ! {
	v44 := Id(5)
	println('v44 ' + typeof(v44).name)
}

fn case_45() ! {
	d25 := Point{
		x:    1
		tags: ['t']
	}
	v45 := Shape(d25)
	println('v45 ' + typeof(v45).name)
}

fn case_46() ! {
	v46 := Named(Dog{})
	println('v46 ' + typeof(v46).name)
}

fn case_47() ! {
	d46 := Named(Dog{})
	v47 := d46.name()
	println('v47 ' + typeof(v47).name)
}

fn case_48() ! {
	v48 := os.args
	println('v48 ' + typeof(v48).name)
}

fn case_49() ! {
	v49 := os.read_file('nothing') or { '' }
	println('v49 ' + typeof(v49).name)
}

fn case_50() ! {
	v50 := os.ls('.') or { [] }
	println('v50 ' + typeof(v50).name)
}

fn case_51() ! {
	v51 := time.now()
	println('v51 ' + typeof(v51).name)
}

fn case_52() ! {
	d51 := time.now()
	v52 := d51.unix()
	println('v52 ' + typeof(v52).name)
}

fn case_53() ! {
	d51 := time.now()
	v53 := d51 - d51
	println('v53 ' + typeof(v53).name)
}

fn case_54() ! {
	v54 := strings.new_builder(10)
	println('v54 ' + typeof(v54).name)
}

fn case_55() ! {
	v55 := base64.encode_str('a')
	println('v55 ' + typeof(v55).name)
}

fn case_56() ! {
	d25 := Point{
		x:    1
		tags: ['t']
	}
	v56 := json2.encode(d25)
	println('v56 ' + typeof(v56).name)
}

fn case_57() ! {
	v57 := http.Request{}
	println('v57 ' + typeof(v57).name)
}

fn case_58() ! {
	d57 := http.Request{}
	v58 := d57.header
	println('v58 ' + typeof(v58).name)
}

fn case_59() ! {
	v59 := fn (a int) string {
		return a.str()
	}
	println('v59 ' + typeof(v59).name)
}

fn case_60() ! {
	d59 := fn (a int) string {
		return a.str()
	}
	v60 := d59(1)
	println('v60 ' + typeof(v60).name)
}

fn case_61() ! {
	v61 := [3]int{}
	println('v61 ' + typeof(v61).name)
}

fn case_62() ! {
	v62 := chan string{}
	println('v62 ' + typeof(v62).name)
}

fn case_63() ! {
	d01 := 1
	v63 := unsafe { &d01 }
	println('v63 ' + typeof(v63).name)
}

fn case_64() ! {
	d01 := 1
	d63 := unsafe { &d01 }
	v64 := *d63
	println('v64 ' + typeof(v64).name)
}

fn case_65() ! {
	v65 := 'a' in names
	println('v65 ' + typeof(v65).name)
}

fn case_66() ! {
	d25 := Point{
		x:    1
		tags: ['t']
	}
	d45 := Shape(d25)
	v66 := d45 is Point
	println('v66 ' + typeof(v66).name)
}

fn case_67() ! {
	d25 := Point{
		x:    1
		tags: ['t']
	}
	v67 := d25.next
	println('v67 ' + typeof(v67).name)
}

fn case_68() ! {
	v68 := 'a,b'.split(',').map(it.to_upper()).join('-')
	println('v68 ' + typeof(v68).name)
}

fn case_69() ! {
	d25 := Point{
		x:    1
		tags: ['t']
	}
	v69 := {
		1: [d25.tags]
	}
	println('v69 ' + typeof(v69).name)
}

fn case_70() ! {
	d25 := Point{
		x:    1
		tags: ['t']
	}
	d69 := {
		1: [d25.tags]
	}
	v70 := d69[1][0]
	println('v70 ' + typeof(v70).name)
}

fn case_71() ! {
	d25 := Point{
		x:    1
		tags: ['t']
	}
	v71 := json2.decode[Point]('{}') or { d25 }
	println('v71 ' + typeof(v71).name)
}

fn case_72() ! {
	v72 := 7 / 2.0
	println('v72 ' + typeof(v72).name)
}

fn case_73() ! {
	d09 := u8(7)
	v73 := d09 + 1
	println('v73 ' + typeof(v73).name)
}

fn case_74() ! {
	d01 := 1
	v74 := typeof(d01).name
	println('v74 ' + typeof(v74).name)
}

fn case_75() ! {
	v75 := sizeof(Point)
	println('v75 ' + typeof(v75).name)
}

fn case_76() ! {
	d06 := [1, 2, 3]
	v76 := d06.clone().reverse()
	println('v76 ' + typeof(v76).name)
}

fn case_77() ! {
	v77 := os.environ()
	println('v77 ' + typeof(v77).name)
}

fn case_78() ! {
	v78 := 'a'.index('b')
	println('v78 ' + typeof(v78).name)
}

fn case_79() ! {
	d01 := 1
	d03 := 'text ${d01}'
	d15 := d03.split(' ')
	for v79, v80 in d15 {
		println('v79 ' + typeof(v79).name)
		println('v80 ' + typeof(v80).name)
	}
}

fn case_81() ! {
	d07 := {
		'a': 1.5
	}
	for v81, v82 in d07 {
		println('v81 ' + typeof(v81).name)
		println('v82 ' + typeof(v82).name)
	}
}

fn case_83() ! {
	for v83 in 0 .. 3 {
		println('v83 ' + typeof(v83).name)
	}
}

fn case_84() ! {
	d06 := [1, 2, 3]
	for v84 in d06 {
		println('v84 ' + typeof(v84).name)
	}
}

fn case_85() ! {
	d26 := &Point{
		x: 1
	}
	if v85 := d26.maybe() {
		println('v85 ' + typeof(v85).name)
	}
}

fn main() {
	case_01() or { panic(err) }
	case_02() or { panic(err) }
	case_03() or { panic(err) }
	case_04() or { panic(err) }
	case_05() or { panic(err) }
	case_06() or { panic(err) }
	case_07() or { panic(err) }
	case_08() or { panic(err) }
	case_09() or { panic(err) }
	case_10() or { panic(err) }
	case_11() or { panic(err) }
	case_12() or { panic(err) }
	case_13() or { panic(err) }
	case_14() or { panic(err) }
	case_15() or { panic(err) }
	case_16() or { panic(err) }
	case_17() or { panic(err) }
	case_18() or { panic(err) }
	case_19() or { panic(err) }
	case_20() or { panic(err) }
	case_21() or { panic(err) }
	case_22() or { panic(err) }
	case_23() or { panic(err) }
	case_24() or { panic(err) }
	case_25() or { panic(err) }
	case_26() or { panic(err) }
	case_27() or { panic(err) }
	case_28() or { panic(err) }
	case_29() or { panic(err) }
	case_30() or { panic(err) }
	case_31() or { panic(err) }
	case_32() or { panic(err) }
	case_33() or { panic(err) }
	case_34() or { panic(err) }
	case_36() or { panic(err) }
	case_37() or { panic(err) }
	case_38() or { panic(err) }
	case_39() or { panic(err) }
	case_40() or { panic(err) }
	case_41() or { panic(err) }
	case_42() or { panic(err) }
	case_43() or { panic(err) }
	case_44() or { panic(err) }
	case_45() or { panic(err) }
	case_46() or { panic(err) }
	case_47() or { panic(err) }
	case_48() or { panic(err) }
	case_49() or { panic(err) }
	case_50() or { panic(err) }
	case_51() or { panic(err) }
	case_52() or { panic(err) }
	case_53() or { panic(err) }
	case_54() or { panic(err) }
	case_55() or { panic(err) }
	case_56() or { panic(err) }
	case_57() or { panic(err) }
	case_58() or { panic(err) }
	case_59() or { panic(err) }
	case_60() or { panic(err) }
	case_61() or { panic(err) }
	case_62() or { panic(err) }
	case_63() or { panic(err) }
	case_64() or { panic(err) }
	case_65() or { panic(err) }
	case_66() or { panic(err) }
	case_67() or { panic(err) }
	case_68() or { panic(err) }
	case_69() or { panic(err) }
	case_70() or { panic(err) }
	case_71() or { panic(err) }
	case_72() or { panic(err) }
	case_73() or { panic(err) }
	case_74() or { panic(err) }
	case_75() or { panic(err) }
	case_76() or { panic(err) }
	case_77() or { panic(err) }
	case_78() or { panic(err) }
	case_79() or { panic(err) }
	case_81() or { panic(err) }
	case_83() or { panic(err) }
	case_84() or { panic(err) }
	case_85() or { panic(err) }
}
