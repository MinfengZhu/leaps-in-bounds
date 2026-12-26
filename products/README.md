# Nine three-color Ramsey constructions

Run `python -B products/check.py` and `python -B products/join.py` from the repository root using Python 3.10+ without optimization. Both compare the complete witnesses, with optional regeneration via `--write`. The original Atlas example can be checked separately with `python -B products/construct.py`.

## Products

The rule was inferred from [Courties's 5858-vertex coloring in Atlas v26](https://github.com/JuloJC/multicolour-ramsey-numbers/blob/5c7cd543330182e8e0fc291b35d57fcbc3673cd3/library/Atome_Modele.txt#L1674). The correspondence on all 5857 distances is checked with the [202-vertex seed](https://github.com/JuloJC/multicolour-ramsey-numbers/blob/1ea12a283eba849c19650976307c3c83b8a08d04/bricks/bricks_vectors.txt#L156) using x ↦ (x mod 202, x mod 29). OpenAI Codex searched additional circulants and seed substitutions for MinfengZhu. The search code circul.cpp takes the order, permitted size in color 0, and additive increase in the independence cap. The independent Python checker does not rely on this search.

Let G be an n-vertex graph avoiding cliques of order a and independent sets of order b. Let H be a p-vertex circulant graph. The vertices are (i,j) in G × H, in lexicographic order. For two distinct vertices (i,j) and (k,l), use the table below before permuting colors into increasing threshold order.

| Condition | j,l adjacent in H | j,l nonadjacent in H, including equality |
|---|---:|---:|
| i = k | 2 | 0 |
| i,k adjacent in G | 0 | 1 |
| i ≠ k and i,k nonadjacent in G | 0 | 2 |

Color 1 projects injectively to a clique of G. In each other color, group the vertices of a hypothetical clique by first coordinate.

* In color 0 each group is independent in H and distinct groups are completely adjacent in H. For threshold r it suffices to rule out r vertices across at most r groups.
* In color 2 each group is a clique in H and distinct groups are completely nonadjacent in H. Equal second coordinates across groups are permitted. The first coordinates are independent in G so there are at most b−1 groups.

The finite checker enumerates all eligible nonempty groups and tries them in nonincreasing size. By translation we may put coordinate zero in the first group. Every choice intersects the residues still available with all its required cross-group neighborhoods. The remaining number of groups times the maximum size of each bounds what can still be added. This checks both exclusions exhaustively.

| p | Positive distances (also take negatives) | r | b | a |
|---:|---|---:|---:|---|
| 7 | 1 | 4 | 9 | 10 |
| 18 | 1,3,4 | 5 | 7 | 7 |
| 29 | 1,4,5,6,7,9,13 | 6 | 7 | 4,6,7,8 |
| 39 | 1,4,6,7,9,10,11,15 | 7 | 7 | 4,7 |

All seed graphs are from [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds/tree/3336bfd/certificates/ramsey). The checker exhaustively checks both colors on seeds through 218 vertices and pins the verified 580-vertex graph by digest. This last seed is the Xu–Shao–Radziszowski graph in ramsey-9-10-lower-581. When a exceeds b, we take the complement of the stored graph.

## Join

Start with the 8568-vertex (7,8,9) coloring checked by many.py, and the 218-vertex (7,8) graph of Tatarevic from ramsey-7-8-lower-219. Use colors 0 and 1 within this second graph. All cross edges have color 2. A clique in either of the first two colors lies in one part. A clique in the last color has at most eight vertices in the first part and one in the second. The checker rechecks both parts and the full concatenation.
