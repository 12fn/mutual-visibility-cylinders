# Faithfulness of the Lean statement

The target is [Korže and Vesel, sections 1 and 2, especially Conjecture 2.6](https://arxiv.org/pdf/2309.15201v1#page=9). The final theorem is `Cylinder.Graph.korze_vesel` in [Graph.lean](Graph.lean).

## What the theorem says

For natural numbers $s,t$ with $12\le t$, the theorem asserts both a universal bound on the cardinality of every admissible set and existence of an admissible set of that cardinality. The cardinality is $\min(3s,2t)$. These two clauses express the maximum directly. The paper uses $s\ge2$ for paths. The statement covers those paths, the one-vertex path, and even the empty vertex range at $s=0$ under the formal definitions.

| Paper object | Lean meaning |
|---|---|
| $V(P_s)\times V(C_t)$ | A pair of natural numbers $(a,c)$ with $a<s$, $c<t$. Coordinates are zero-based. `Cylinder.Inside` imposes these bounds on each point of the finite set `Board`. |
| Cartesian product edges | [Walk.lean](Walk.lean), `Graph.Edge`. Vertical steps keep $c$ and change $a$ by one. Clockwise steps keep $a$ and require $c+1=d$ or $c+1=d+t$. Counterclockwise steps reverse this relation. Each constructor checks the endpoint bounds. |
| Walk with all internal vertices outside $M$ | `Graph.Walk s t M a c b d i j k` starts at $(a,c)$ and ends at $(b,d)$. The last three numbers count vertical, clockwise and counterclockwise edges. The zero-edge constructor checks the start. Appending an edge adds its counts and requires the previous last vertex to be unmarked unless the preceding walk had length zero. Thus neither endpoint is tested for exclusion, and every internal occurrence is tested. |
| Shortest unhindered path | `Graph.Visible` requires such a walk of length $i+j+k$ no greater than the length of **any** walk between these vertices with the empty forbidden set. A minimum-length walk cannot repeat a vertex, since deleting the intervening closed segment would shorten it. This also explains why excluding internal repetitions of either endpoint does not strengthen the paper's condition. |
| Mutual visibility | `Graph.MutualVisibility` quantifies over every ordered pair of marks. Self-pairs are harmless by the zero-length path. |
| $\mu$ | In `korze_vesel`, the first conjunct says all such sets have size at most the displayed number, the second exhibits equality. The existential witness must satisfy both `Inside` and `MutualVisibility`. |

## Why the working model is equivalent

[Grid.lean](Grid.lean) defines `Trail` by appending positive coordinate steps, testing the previous cell for obstacles. [Model.lean](Model.lean) defines `Via` on the unrolled shortest arc. The row offset increases along the endpoint interval in either orientation, using `row`. The column offset increases clockwise with at most one wrap, using `col`. The origin is removed from `obstacles`. The final cell can be entered even when marked. `Mutual` allows either order of the endpoints, including both choices at a half-turn.

The equivalence is proved inside Lean. `Walk.vertical` and `Walk.lift` control displacement. `Walk.lower` proves the distance lower bound, `attain` constructs a walk attaining it in the full graph and `Walk.straight` shows shortestness forces the correct row step count and only one direction of cycle steps. `Walk.rev`, `Walk.trailAux`, `Walk.via` and `realize` transfer actual paths. See `Graph.equivalence` and `Graph.mutual_iff` for the two directions.

## Where the proof enters

* [Upper.lean](Upper.lean) excludes three marks in a column and four in a row. Rank maps inject into sets of sizes $2t$ and $3s$.
* [Grid.lean](Grid.lean) proves the two possible obstructions in Section 3 of the proof. [Model.lean](Model.lean) specializes the cylinder criterion using a cut position for each column between $m$ and $m+1$. A pair in column $c$ must have row numbers $u<\mathrm{cut}(c)\le v$. This implies $u\le m\le v$ and rules out three by applying it to consecutive pairs.
* [Order.lean](Order.lean) defines the permutation. [Layout.lean](Layout.lean) uses `A` and `D` for the paper proof's families $A$ and $B$, and `z` for the number of middle rows. The cut is $b+z$ for column zero and also for column $b+1$ when $f=1$, and $b$ elsewhere. [Main.lean](Main.lean) takes the image of the first $\min(3s,2t)$ indices. `slot` skips a missing entry of the two-mark middle row. The injection, coordinate bounds, separation and visibility are proved for all $t\ge18$.
* [Check.lean](Check.lean) proves that the finite checker implies the same extremal conclusion for **every** height. It only needs the bit mask to cover the listed marks. A path avoiding the mask also avoids each retained subset. `checked_pairs` gives distinctness and visibility. `checked_cells` bounds the row of the $i$-th point by $i/3$ rounded down. `sound` takes a prefix of length at most $3s$. [Small.lean](Small.lean) uses kernel reduction for the six explicit boards. [Complete.lean](Complete.lean) combines the ranges.
* [Reject.lean](Reject.lean) checks three negative controls. It is outside the theorem's dependency chain.

## Reproduction

From the parent directory run `bash lean/build.sh` with `FC` set as described in the [README](../README.md). Only prebuilt dependencies from the given checkout are used. All proof modules are recompiled locally, in order. The [build transcript](build.log) contains the axiom reports for the large case, the combined result, and the graph theorem. Each lists only `propext`, `Classical.choice` and `Quot.sound`.
