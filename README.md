# Mutual visibility on cylinders

## BLUF

Danilo Korže and Aleksander Vesel, [*Mutual-visibility sets in Cartesian products of paths and cycles*, arXiv:2309.15201v1, p. 9](https://arxiv.org/pdf/2309.15201v1#page=9),
[Results in Mathematics 79, 116 (2024)](https://doi.org/10.1007/s00025-024-02139-x), state

> Conjecture 2.6. If $t\ge12$, then $\mu(P_s\square C_t)=\min\{3s,2t\}$.

We prove this for every positive path order $s$. The [paper](paper/paper.pdf) gives a uniform construction
for $t\ge18$ and explicit certificates for the six circumferences already reported by Korže and Vesel.
The whole result is kernel-checked in Lean 4, with independent finite checks in Python.

**Status**  
Draft preprint, not peer reviewed; no human mathematician has checked the argument line by line.

## Main results

A row of $P_s\square C_t$ is a cycle and a column is a path. A set of marked vertices is a mutual-visibility
set if each pair of marks has a shortest path between them with no internal mark. Its largest possible size is $\mu$.

**Theorem 1.1 (Conjecture 2.6 of Korže and Vesel).** For every $s\ge1$ and $t\ge12$,
$\mu(P_s\square C_t)=\min\{3s,2t\}$.

A row can hold at most three marks and a column at most two. To attain the bound for $t\ge18$, we order two
families of triples so that every column with two marks spans a common row. Unrolling a shortest cycle arc
turns the path problem into a rectangle. If all monotone paths were blocked, two obstacles on opposite sides
would occur in an order excluded by the common row or by the spacing within rows. Taking a prefix of full
rows or appending empty rows gives every height.

The Lean statement in [Graph.lean](lean/Graph.lean), namespace `Cylinder.Graph`, gives both the bound and attainment.

```lean
theorem korze_vesel (s t : ℕ) (ht : 12 ≤ t) :
    (∀ M, Inside s t M → MutualVisibility s t M → M.card ≤ min (3*s) (2*t)) ∧
    ∃ M, Inside s t M ∧ MutualVisibility s t M ∧ M.card = min (3*s) (2*t)
```

## Prior work

**Prior work (audited 19 December 2026).** Korže and Vesel already prove the upper bound (Proposition 2.1), the cases s ≤ 2 (with Di Stefano, Lemma 2.8, for s = 1) and s ≥ t − 1 (Theorem 2.4), and report equality for 12 ≤ t ≤ 17. New here: the remaining range t ≥ 18, 3 ≤ s ≤ t − 2, by a uniform proof, and a single Lean theorem covering the whole conjecture. No other claim found. Details in [PRIOR_WORK.md](PRIOR_WORK.md).

## Verification

| Claim | Paper | Lean 4 (kernel-checked) | Independent computations |
|---|---|---|---|
| Upper bound | Section 2 | [Upper.lean](lean/Upper.lean) | |
| Uniform construction for $t\ge18$ | Sections 3–5 | [Cylinder.remaining](lean/Main.lean) | Both critical heights through $t=75$ |
| $12\le t\le17$, every height | Section 6 | [Checker soundness](lean/Check.lean) and [six certificates](lean/Small.lean) by kernel reduction | All 2,471 routes and all marked-source distances |
| Full graph theorem | Theorem 1.1 | [Cylinder.conjecture](lean/Complete.lean), [Walk.lean](lean/Walk.lean) and [Cylinder.Graph.korze_vesel](lean/Graph.lean) | |

The [definition mapping](lean/faithfulness.md) explains the locally defined product edges and walks.
Lean proves the equivalence with the unrolled-path criterion. The [build transcript](lean/build.log)
reports only `propext`, `Classical.choice` and `Quot.sound` for all three main theorems.
The search and Python programs are outside the Lean proof's trust base.

## Reproduce

Run from the repository root. The Python programs use only the standard library (Python 3.8 or later).

```sh
python3 -B code/check.py
python3 -B code/mutation.py
python3 -B code/crosscheck.py
```

- [check.py](code/check.py) decodes the [certificates](code/certificates.json) and independently checks distances by breadth-first search. It accepts an alternate JSON file as its first argument.
- [mutation.py](code/mutation.py) checks that exchanging columns across rows, flipping a step and clearing a mask are each rejected. It rewrites [Reject.lean](lean/Reject.lean) with the corresponding kernel tests.
- [crosscheck.py](code/crosscheck.py) compares the table in [paper.tex](paper/paper.tex) and the Lean input with the JSON. It checks the [constructor](code/construct.py) at $\lfloor2t/3\rfloor$ and $\lceil2t/3\rceil$ for $12\le t\le75$.

To print an optimal layout for $s=13$, $t=20$, run `python3 -B code/construct.py 13 20`.
Each list gives the zero-based marked columns in one row.

The original search program was absent from the source folder. To regenerate the JSON paths and
`lean/Small.lean` from the six printed boards, run `python3 -B code/generate.py --from-paper`
before the checks. Without the flag the program renders the saved JSON as Lean input.

### Lean

Use Linux with Bash, `taskset` and Lean 4.33.1 on the command path. Export `FC` as the directory of
a Lean 4.33.1 project with Mathlib prebuilt under its Lake packages directory. The build reads
the project's toolchain and packages and compiles the local modules in order. It uses two threads
and defaults to CPUs 0 and 1. Set `CYL_CPUS` to an allowed pair if needed.

```sh
bash lean/build.sh
```

### Paper

Use Tectonic with DejaVu Sans Mono installed for the Unicode Lean listing.

```sh
tectonic paper/paper.tex
```

## AI-use disclosure

The proof, the programs and the Lean formalisation in this repository were produced by AI agents under the
direction of the author, Finnegan Norris. The paper was drafted by an AI agent. Verification rests on the
Lean kernel for Theorem 1.1 and on the independent programs in `code/` for the computational evidence.
No human mathematician has checked the argument line by line. The author takes responsibility for the content.

## How to cite

```bibtex
@misc{Norris2026Cylinders,
  author = {Finnegan Norris},
  title  = {Mutual visibility on cylinders},
  year   = {2026},
  note   = {Preprint draft, not peer reviewed}
}
```

See also [CITATION.cff](CITATION.cff). Please also cite Korže and Vesel for the problem and the conjecture.

## License

Code, data and Lean sources use the Apache License 2.0 ([LICENSE](LICENSE)).
The paper is licensed under CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
