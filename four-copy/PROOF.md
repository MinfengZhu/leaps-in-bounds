# Four-copy Ramsey witnesses

These are applications of Xu, Xie, Exoo and Radziszowski, [Corollary 5, equation (15), page 16](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1r35/pdf#page=16). The layer description follows [Karabatakis’s construction notes](https://github.com/karabou1/leaps-in-bounds/blob/e48dabefce4caf825f6237dc56fc9fb67626451c/ramsey/LIFTS.md). OpenAI Codex applied the rule to four different seed colorings and checked the expanded witnesses.

Write B, G, R for the original colors 0, 1, 2. Assume maximum clique sizes at most b, g, r with r ≥ 3. Take four layers numbered modulo four. Across opposite layers give copies of the same vertex color R and different vertices B. Otherwise give copies of the same vertex B and different vertices their original color.

* A G-clique projects injectively onto an original G-clique.
* An R-clique projects onto an R-clique. Repeated vertices occur only as opposite pairs. Two repeated vertices must occupy disjoint pairs of layers, which excludes any third original vertex. Hence its size is at most max(r+1,4).
* In a B-clique any repeated vertex occurs in two adjacent layers. Assign each such vertex to both groups. Assign each singleton in layers 0,1 to the first group and each other singleton to the second. Any two distinct original vertices assigned to a common group have representatives in non-opposite layers, hence are joined by B in the original graph. Each group has size at most b, giving at most 2b representatives overall.

The script rechecks the seeds, checks the exact forbidden clique parameters and compares every expanded edge to the rule. The four seed files are from the [Leaps in Bounds certificates](https://github.com/daniel-munro/leaps-in-bounds/tree/43da0cef127d43ec484aaa0fd430b723829f605d/certificates/three-color-ramsey). The seed checkers check_seed.py and check_distance.py are unchanged from [Adam Karabatakis’s repository](https://github.com/karabou1/leaps-in-bounds/tree/e48dabefce4caf825f6237dc56fc9fb67626451c/ramsey). Run python -B validate.py in this directory. Rebuilding the four target files with construct.py additionally needs NumPy.
