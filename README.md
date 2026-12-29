# Sharp root counts for the trimodal random-field Ising equation

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof](Trimodal.lean) · [Verification notes](AUDIT.md)

Consider the mean-field map with field masses $q$ at zero and $(1-q)/2$ at each of $\pm h$, where $\beta,h>0$ and $0<q<1$.

$$
T(m)=q\tanh(\beta m)+\frac{1-q}{2}\big[\tanh(\beta(m+h))+\tanh(\beta(m-h))\big].
$$

The equation $T(m)=m$ has at most **seven distinct real roots**. The seven-root region is open and nonempty. In increasing order the roots alternate between attraction and repulsion under iteration, starting with attraction.

At a fixed $a=\beta h$, let $s=\tanh^2 a$. Allowing all admissible triples with this product gives the following exact list.

| Range of $s$ | Attainable counts |
| --- | --- |
| $0<s\le 1/3$ | 1, 3 |
| $1/3<s\le 3/5$ | 1, 3, 5 |
| $3/5<s<1$ | 1, 3, 5, 7 |

Section 3 gives a cubic test for a specified triple and proves that $\beta\ge 24$, $15/32\le h\le 5/8$, $1/24<q\le 1/4$ suffice. For example, $(\beta,h,q)=(25,1/2,1/5)$ gives seven roots. Section 5 shows that nonzero fixed points with multiplier one are either attracting on both sides or semistable. All stationary points enter the count, including unstable ones.

## Check the proof

Use Lean 4.19.0 with Lake and the committed manifest. From the repository root run

```sh
lake exe cache get
lake env lean -j1 Trimodal.lean
```

The first command obtains the Mathlib cache. The second checks the entire file and prints the axiom dependencies. The main declarations are `Trimodal.main` and `Trimodal.spectrum`. A conventional library build is also available with `lake build`.

## Build the paper

Use a current TeX Live installation with the New TX fonts. Run pdfLaTeX twice for cross-references.

```sh
pdflatex -halt-on-error -no-shell-escape paper.tex
pdflatex -halt-on-error -no-shell-escape paper.tex
```
