# The solid-metric dimension of digraphs on a cycle

Bowen Zuo and Xiaojuan Luo (corresponding author) · East China University of Science and Technology

[Paper](paper/mixed-cycles.pdf) · [LaTeX](paper/mixed-cycles.tex) · [Question and result](STATEMENT.md) · [Lean statement](lean/Contract.lean)

Every edge may point forward, backward or both ways. The witnesses for an ordered pair of distinct vertices form one circular interval. Cutting at a forced vertex, or using symmetry when all arcs are paired, turns these into ordinary intervals. Their right endpoints give a minimum set in quadratic time.

## Try a six-cycle

Run from the repository root with Python 3.12. The letters +, - and * describe the arcs on successive edges, starting with the edge from 0 to 1. Quote the word to protect the asterisks.

    python3 -IB code/basis.py '*+-***'
    python3 -IB code/examples.py

The first command gives vertices 1, 3 and 5. The second checks eight cases directly against nonempty subsets and tests a faulty weak comparison. The Python implementation and time bound are outside the Lean theorem.

## Check the proof

Use Lean 4.33.1 and the locked Mathlib revision. With the dependencies present and built, run the following from a clean copy. The script takes the directory containing the nine dependency checkouts. If starting without dependencies, fetch the locked versions with Lake and populate the Mathlib cache first.

    cd lean
    lake exe cache get
    bash check.sh .lake/packages

The check compiles this project's sources serially and replays every module with leanchecker. It compares the full ordered type and axiom output with a pinned digest. Use a fresh working directory for each run. The cache covers external dependencies only. The actual build logs in the verification revision identify the environment. The raw proof proceeds from walks and finite sets in Core48 and Solid through the two arc directions in Coords, Arc, Radii and Intervals. Greedy proves the interval minimum separately. Assembly and CycleFormula give the attainment and lower bound and transport them to arbitrary vertex labels. Contract checks the expanded target. The proof uses no external enumeration.

Bowen Zuo provided the ideas, decisions and methods. AI assisted with coding and related work. The software is licensed under Apache-2.0. The paper is distributed separately by its authors and is excluded from the software license.
