# Wilf’s conjecture for embedding dimension five

**Luke Friedrichs** · Lean 4.36.0 · Apache-2.0

Let $S$ be a numerical semigroup with conductor $c$, multiplicity $m$ and
$e$ minimal generators. Write $L=S\cap[0,c)$. The [main theorems](Wilf/WilfFiveAll.lean)
prove Wilf’s inequality $c\le e|L|$ for **every $e\le 5$**. For $e=5$ they also give

$$
250(5|L|-c)\ge m-237.
$$

In particular, $c<5|L|$ whenever $e=5$ and $m\ge 238$.
The case of arbitrary embedding dimension remains outside the scope of this project.

## Statement in Mathlib terms

```lean
open Classical in
theorem Wilf.wilf_five_plain (A : Finset ℕ) (hA : A.card ≤ 5)
    (hfin : ((AddSubmonoid.closure (A : Set ℕ) : Set ℕ)ᶜ).Finite) (c : ℕ)
    (hc : IsLeast {c : ℕ | ∀ n, c ≤ n → n ∈ AddSubmonoid.closure (A : Set ℕ)} c) :
    c ≤ A.card * ((Finset.range c).filter fun x => x ∈ AddSubmonoid.closure (A : Set ℕ)).card
```

Here `A` generates $S$ by addition. The complement of $S$ in the natural
numbers is finite by `hfin`, and `hc` says that $c$ is its conductor.
Taking the minimal generating set for `A` gives exactly Wilf’s inequality.
The direct semigroup statements are in the namespace `Wilf.NumSgp`.

| Declaration | Conclusion |
| --- | --- |
| `wilf_five` | Wilf’s inequality for $e=5$ |
| `wilf_five_bound` | The inequality and the quantitative bound above |
| `wilf_five_strict` | Strict inequality for $e=5$ and $m\ge 238$ |
| `wilf_le_five` | Wilf’s inequality for $e\le 5$ |

## Reproduce the proof

Install [elan](https://github.com/leanprover/elan), then run these commands
from the repository root.

```bash
lake exe cache get
./scripts/check.sh
```

The script builds the project and checks the axioms of all five statements.
Each uses only `propext`, `Classical.choice` and `Quot.sound`.
The [manifest](lake-manifest.json) pins Mathlib and its dependencies.
All finite checks in the proof use Lean’s kernel. The build requires no
external certificate generator, optimizer or Python program.

## How the proof works

1. **Pass to four coordinates.** For $m\le 15$ the [bound for $m\le 3e$](Wilf/ThreeE.lean)
   suffices. For larger $m$, choose one factorization of the least element of
   $S$ in each residue class modulo $m$. The four generators other than $m$
   give a [downward closed set](Wilf/Five/Build.lean) of $m$ exponent vectors.
   A vector represents a word whose length is the sum of its exponents.
2. **Count words and their extensions.** The [semigroup estimate](Wilf/Five/Bridge.lean)
   reduces the desired bound to a sum of local inequalities. The proof
   combines counts along coordinate lines, [edge counts](Wilf/Five/Flow.lean)
   with and without multiplicity, and [distinct residue marks](Wilf/Five/Marks.lean).
   The [step injection](Wilf/Five/Step.lean) handles words using all four letters.
3. **Choose one of nine sets of coefficients.** A support occurs precisely
   when its squarefree word occurs. The [case split](Wilf/Five/Shapes.lean)
   first tests for a four-letter word. Otherwise it counts the triples
   and, if there is exactly one triple, the pairs. The nine files
   `Wilf/Five/Plan0.lean` through `Plan8.lean` give integer coefficients
   and prove their checks with `decide +kernel`.
4. **Cover arbitrary lengths.** For lengths up to nine, the proof checks
   finite ranges of local parameters. For greater lengths, adding a copy
   of a letter increases the exponent sum in blocked directions by zero
   or one. [The induction](Wilf/Five/Numeric.lean) proves that both increments
   preserve the bound. There is no upper limit on the multiplicity or conductor.
5. **Assemble the certificate.** [Assembly.lean](Wilf/Five/Assembly.lean)
   constructs the required certificate for every applicable staircase.
   [WilfFiveAll.lean](Wilf/WilfFiveAll.lean) applies it and combines the result
   with the lower-dimensional cases.

## Relation to earlier work

[Wilf’s original question](https://doi.org/10.2307/2320864) concerns the
number of gaps $g$ and the conductor. Since $|L|=c-g$, the form
$c\le e(c-g)$ is equivalent to the inequality used here.
[Zhai](https://arxiv.org/abs/1111.2779) and
[Hellus, Rechenauer and Waldi](https://arxiv.org/abs/1804.06141)
study weighted exponent vectors in this problem.
[Eliahou](https://arxiv.org/abs/1909.03699) proves the range $m\le 3e$,
which supplies the small-multiplicity case of the present argument.

[Delgado, Eliahou and Fromentin](https://arxiv.org/abs/2310.07742)
verified Wilf’s inequality up to genus 100.
[Svoray’s preprint](https://arxiv.org/abs/2612.15621) gives a finite reduction
for the general conjecture and treats semigroups with at most four minimal
generators below the conductor. The five-generator theorem here also covers
the situation where all five minimal generators lie below the conductor,
with no genus bound. This project makes no claim of priority.

## Provenance

This repository includes the numerical semigroup library and lower-dimensional
proofs from [wilf-four](https://github.com/LckyLke/wilf-four/tree/0566191b81ccbfe851b21a0706d9224ff54cf76f).
The five-generator development is in [Wilf/Five](Wilf/Five) and
[Wilf/WilfFiveAll.lean](Wilf/WilfFiveAll.lean). AI agents helped develop the
mathematical argument, search for the coefficients and write the Lean code
under the author’s direction. The formal checks are reproducible locally.
No independent human review is claimed.

The [Palomar branch](https://github.com/LckyLke/wilf-five/tree/palomar) adds the comparison files and submission metadata.

## Palomar comparison

This branch adds an isolated [Challenge](Challenge.lean), a
[Solution](Solution.lean), the [Comparator configuration](comparator.json)
and [formalization metadata](formalization.yaml). The only `sorry` is the
intentional placeholder for the statement in the Challenge. The solution
imports the proof directly and does not import the Challenge.

After building, run `lake comparator --paranoid` with Bubblewrap available.
The configured comparison covers `Wilf.wilf_five_plain`. The stronger bound
is checked by the project build and axiom audit.

Pushes to this branch also run the [Palomar mechanical preflight](.github/workflows/palomar.yml)
on GitHub Actions against the pushed commit. This check is advisory.
Registration and editorial review require a separate submission.
