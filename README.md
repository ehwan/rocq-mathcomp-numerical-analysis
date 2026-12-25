# rocq-mathcomp-numerical-analysis

Rocq · MathComp Analysis · [CeCILL-C](LICENSE)

## [Taylor polynomials](taylor_poly.v)

```coq
Context (R : realType) (W : normedModType R) (f : R -> W) (a : R) (n : nat).
```

| Rocq | Formula |
| --- | --- |
| `taylor_term` | $`t_i[f](x)=\frac{(x-a)^i}{i!}f^{(i)}(a),\quad f^{(0)}=f`$ |
| `taylor_sum` | $`T_n[f](x)=\sum_{i=0}^n t_i[f](x)`$ |
| `taylor_term0`, `taylor_sum0` | $`t_0[f](x)=T_0[f](x)=f(a)`$ |
| `taylor_term_centerS`, `taylor_sum_center` | $`t_{n+1}[f](a)=0,\quad T_n[f](a)=f(a)`$ |
| `taylor_sumS` | $`T_{n+1}[f]=T_n[f]+t_{n+1}[f]`$ |
| `taylor_linear` | $`T_1[f](a+h)=f(a)+hf'(a)`$ |
| `taylor_quadratic` | $`T_2[f](a+h)=T_1[f](a+h)+\frac{h^2}{2}f''(a)`$ |
| `taylor_term_derivable` | `derivable (taylor_term f n a) x 1` |
| `taylor_sum_derivable` | `derivable (taylor_sum f n a) x 1` |
| `derive_taylor_term0`, `derive_taylor_sum0` | $`(t_0[f])'=(T_0[f])'=0`$ |
| `derive_taylor_termS` | $`(t_{n+1}[f])'=t_n[f']`$ |
| `derive_taylor_sumS` | $`(T_{n+1}[f])'=T_n[f']`$ |

## [Remainder bounds](taylor.v) · $R\to W$

$E_n(x)=f(x)-T_n[f](x)$

### Interval

```math
\lVert E_n(x)\rVert\le\frac{L}{(n+1)!}\lvert x-a\rvert^{n+1}
```

```coq
Context (I : interval R) (L x : R) (a_in : a \in I) (x_in : x \in I).
```

`taylor_expansion_bound`

```coq
Hypothesis df_itv : forall d, (d < n)%N ->
  {in I, forall y, derivable (f^`(d)) y 1}.
Hypothesis df_n_bound : {in I, forall y, `|f^`(n) y - f^`(n) a| <= L * `|y - a|}.
```

`taylor_expansion_bound_derivative`

```coq
Hypothesis df_itv : forall d, (d <= n)%N ->
  {in I, forall y, derivable (f^`(d)) y 1}.
Hypothesis df_bound : {in I, forall y, `|f^`(n.+1) y| <= L}.
```

[Taylor series](taylor_analytic.v) · `taylor_theorem2`

### Local · $x\to a$

```coq
Hypothesis df_near : forall d, (d < n)%N ->
  \forall x \near a, derivable (f^`(d)) x 1.
Hypothesis df_n : derivable (f^`(n)) a 1.
```

| Lemma | Remainder |
| --- | --- |
| `taylor_theorem` | $`E_{n+1}(x)=o(\lvert x-a\rvert^{n+1})`$ |
| `taylor_expansion_big_O` | $`E_n(x)=O(\lvert x-a\rvert^{n+1})`$ |

### [Lagrange remainder](taylor_lagrange.v) · $R\to R$

`taylor_expansion_lagrange`

```coq
Context (f : R -> R) (a x : R) (n : nat) (I : interval R).
Context (a_in : a \in I) (x_in : x \in I).
Hypothesis F_derivable : forall d, (d <= n)%N ->
  {in I, forall y, derivable (f^`(d)) y 1}.
```

```math
\exists\,\xi\in I,\qquad E_n(x)=\frac{f^{(n+1)}(\xi)}{(n+1)!}(x-a)^{n+1}
```

## [First-order bound](taylor.v) · $V\to W$

$\lVert A\rVert_{\mathrm{op}}=\sup_{\lVert v\rVert\le1}\lVert Av\rVert$ ([operator norm](operator_norm.v))

`taylor_linear_bound_v`

```coq
Context (R : realType) (V W : normedModType R).
Context (f : V -> W) (D : set V) (L : R) (a b : V).
Context (D_convex : convex_set D) (a_in : D a) (b_in : D b).
Hypothesis df_D : forall y, D y -> differentiable f y.
Hypothesis df_bound : forall y, D y -> op_norm ('d f y - 'd f a) <= L * `|y - a|.
```

```math
\lVert f(b)-f(a)-Df(a)[b-a]\rVert\le\frac{L}{2}\lVert b-a\rVert^2
```
