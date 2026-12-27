# The problem

For every integer n at least three, let D be any loopless digraph whose underlying simple graph is an n-cycle. Each edge carries one or both possible arcs. Distances are minimum directed walk lengths from a source, with zero for the empty walk and infinity for unreachable targets. A fixed set S is solid-resolving if for every vertex v and every nonempty subset X other than {v}, some s in S has d(s,v) different from the minimum of d(s,x) over x in X. Find an explicit minimum size and a set attaining it.

The question is in [Hakanen and Pavan, version 1, Section 7](https://arxiv.org/pdf/2610.35041v1#page=22). The paper in this distribution gives the answer in Theorem 2. It applies to every cyclic labelling. For any tail of a one-way edge, or any vertex when all edges are bidirectional, (5) gives a feasible set, its cardinality, and a lower bound on every feasible set. The Lean statement is P48.Claim and the proof is P48.solution_correct.
