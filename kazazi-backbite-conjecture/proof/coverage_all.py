#!/usr/bin/env python3
"""Runs coverage_test with several size ranges and reports which of the 3304 worlds were hit by a concrete instance."""
import sys
from coverage_test import main
from gen_lemmas import classes, variants, build, Impossible
hit = set()
for (ninst, seed, lo, hi) in [(600, 11, 5, 13), (500, 12, 12, 18), (300, 13, 16, 22)]:
    hit |= main(ninst, seed, lo, hi); sys.stdout.flush()
worlds_hit = set()
for (cls, st) in hit:
    worlds_hit.add(build(*cls, st))
allw = set()
for cls in classes():
    for st in variants(cls):
        try: allw.add(build(*cls, st))
        except Impossible: pass
print('worlds hit by at least one concrete instance: %d / %d' % (len(worlds_hit & allw), len(allw)))
