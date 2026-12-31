// Command vjudge checks what the server answers about every token and name of a V
// project, one feature at a time. Each track has its own judge, V itself if possible.
//
//	vjudge [-shard 1/4] [-out folder] [-limit 1m] track folder
//	vjudge -seed 12 constraints folder
//
// The second form makes only one of the random programs of that track, and prints it with what V
// and vlupus say of each line. The number is the first one of the places of its lists.
//
// The file known/<track>.txt explains each difference that is not a fault of vlupus.
package main

import (
	"embed"
	"flag"
	"fmt"
	"os"
	"strings"
	"time"
)

//go:embed all:known
var known embed.FS

// tracks has what each feature checks. The file of each one adds itself.
var tracks = map[string]func(c *corpus, r *report) error{}

func main() {
	shard := flag.String("shard", "1/1", "which part of the files to check, and of how many")
	out := flag.String("out", ".", "folder for the full list of differences")
	limit := flag.Duration("limit", time.Hour, "begin nothing else after this long, and tell how much is left")
	seed := flag.Int("seed", -1, "make only this program of the track constraints, and print it")
	flag.Parse()
	run := tracks[flag.Arg(0)]
	if run == nil || flag.NArg() != 2 || *seed >= 0 && flag.Arg(0) != "constraints" {
		flag.Usage()
		os.Exit(2)
	}
	c, err := open(flag.Arg(1), *shard, ".v", ".vsh")
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	r := newReport(flag.Arg(0))
	start := time.Now()
	c.until, c.seed = start.Add(*limit), *seed
	if err := run(c, r); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	fmt.Printf("%s: %d of %d files in %v\n", flag.Arg(0), len(c.files), len(c.all), time.Since(start).Round(time.Second))
	if !r.print(*out + "/" + flag.Arg(0) + "-" + strings.ReplaceAll(*shard, "/", "-") + ".tsv") {
		os.Exit(1)
	}
}
