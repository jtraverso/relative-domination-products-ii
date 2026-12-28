"""Restricted support LP for relative fractional fair reception.
Lean verifies the primal and dual also against every omitted constraint and column.
"""
from certo import LPSpec
from functools import reduce
from operator import or_

def spec():
    profiles = [15,39,7,25,24,98,96,384,384,512,1024,640,1280,1040,576,193,316]
    tests = [7,9,24,34,44,50,69,80,96,104,129,136,192,224,278,290,
             388,400,448,512,536,640,768,1024,1304,1536]
    choices = [[7],[10],[1,9],[5,11,16],[9,15,16],[0,5,7,13],[0,5,11,12],
               [0,7,13,14],[0,12,14,16],[1,4,7,14],[1,4,12,14],[1,4,12,15]]
    p = LPSpec(sense='max',title='G1 relative fractional reception on active supports')
    for t in tests:
        p.variable('t%d'%t)
    p.objective({'t%d'%t:1 for t in tests})
    for j,a in enumerate(choices):
        r = sum(1<<i for i in a if i<11)
        h = reduce(or_, (profiles[i] for i in a))
        p.constraint({'t%d'%t:1 for t in tests if r&t or not t&~h},'<=',len(a),name='A%d'%j)
    return p
