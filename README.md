# rocq-mathcomp-numerical-analysis

This project formalizes results in numerical analysis using Rocq and MathComp Analysis.

## Taylor polynomials · [taylor_poly.v](taylor_poly.v)

Let $R$ be a `realType` and $W$ a `normedModType R`. Fix $f : R \to W$ and an expansion center $a \in R$. Write $f^{(i)}$ for the $i$th derivative, with $f^{(0)}=f$. The center stays fixed when differentiating with respect to $x$.

| Definition | Notation | Formula |
| --- | --- | --- |
| `taylor_term (R : realType) (W : normedModType R) (f : R -> W) (i : nat) (a : R)` | $`t_i[f]`$ | $`x \mapsto \dfrac{(x-a)^i}{i!}\,f^{(i)}(a)`$ |
| `taylor_sum (R : realType) (W : normedModType R) (f : R -> W) (n : nat) (a : R)` | $`T_n[f]`$ | $`x \mapsto \displaystyle\sum_{i=0}^{n}t_i[f](x)`$ |

| Lemma | Statement |
| --- | --- |
| `taylor_term_derivable`, `taylor_sum_derivable` | Both $`t_n[f]`$ and $`T_n[f]`$ are differentiable at every $`x`$. |
| `taylor_term0`, `taylor_sum0` | $`t_0[f](x)=T_0[f](x)=f(a)`$ |
| `taylor_term_centerS`, `taylor_sum_center` | At the center, $`t_{n+1}[f](a)=0`$ and $`T_n[f](a)=f(a)`$. |
| `taylor_sumS` | $`T_{n+1}[f](x)=T_n[f](x)+t_{n+1}[f](x)`$ |
| `taylor_linear` | $`T_1[f](a+\delta)=f(a)+\delta\,f'(a)`$ |
| `taylor_quadratic` | $`T_2[f](a+\delta)=f(a)+\delta\,f'(a)+\dfrac{\delta^2}{2}\,f''(a)`$ |
| `derive_taylor_term0`, `derive_taylor_sum0` | $`\dfrac{d}{dx}t_0[f](x)=\dfrac{d}{dx}T_0[f](x)=0`$ |
| `derive_taylor_termS` | $`\dfrac{d}{dx}t_{n+1}[f](x)=t_n[f'](x)`$ |
| `derive_taylor_sumS` | $`\dfrac{d}{dx}T_{n+1}[f](x)=T_n[f'](x)`$ |

## Taylor remainder bounds · [taylor.v](taylor.v)

`taylor_expansion_bound`

```math
\begin{aligned}
&a, x \in I \quad (I \text{ an interval}), \\
&\forall\,d < n,\ \forall\,y \in I,\quad f^{(d)} \text{ is differentiable at } y, \\
&\forall\,y \in I,\quad \bigl\lVert f^{(n)}(y) - f^{(n)}(a)\bigr\rVert \le L\lvert y - a\rvert \\
\Longrightarrow\quad
&\bigl\lVert f(x) - T_n[f](x)\bigr\rVert \le \frac{L}{(n+1)!}\lvert x - a\rvert^{n+1}.
\end{aligned}
```

`taylor_expansion_bound_derivative` gives the same bound when $f^{(d)}$ is differentiable on $I$ for every $d \le n$ and $\lVert f^{(n+1)}(y)\rVert \le L$ on $I$. The [Taylor series convergence proof](taylor_analytic.v) uses this form.

`taylor_linear_bound_v` · first-order Taylor bound for $f : V \to W$

Let $V$ and $W$ be `normedModType R` spaces. Assume $D\subseteq V$ is convex, $a,b\in D$, and $f$ is Fréchet differentiable at every point of $D$.

```math
\begin{aligned}
&\forall\,y\in D,\quad
\lVert Df(y)-Df(a)\rVert_{\mathrm{op}} \le L\lVert y-a\rVert\\
\Longrightarrow\quad
&\lVert f(b)-f(a)-Df(a)[b-a]\rVert \le \frac{L}{2}\lVert b-a\rVert^2.
\end{aligned}
```

The [operator norm](operator_norm.v) is $\lVert A\rVert_{\mathrm{op}}=\sup_{\lVert v\rVert\le 1}\lVert Av\rVert$. The proof uses `op_norm_apply` in the direction $b-a$ and applies `taylor_expansion_bound` at degree one to $g(t)=f(a+t(b-a))$ on $[0,1]$. The chain rule gives $g'(t)=Df(a+t(b-a))[b-a]$.

`taylor_theorem` · [Taylor's theorem in one real variable](https://en.wikipedia.org/wiki/Taylor%27s_theorem#Statement_of_the_theorem)

```math
\begin{aligned}
&f^{(n)} \text{ is differentiable at } a, \\
&\forall\,d < n,\ \forall\,x \text{ near } a,\quad f^{(d)} \text{ is differentiable at } x \\
\Longrightarrow\quad
&\forall\,\varepsilon > 0,\ \forall\,x \text{ near } a,\quad \bigl\lVert f(x) - T_{n+1}[f](x)\bigr\rVert \le \varepsilon\lvert x - a\rvert^{n+1} \\
\Longleftrightarrow\quad
&f(x) - T_{n+1}[f](x) = o\!\left((x - a)^{n+1}\right) \qquad (x \to a).
\end{aligned}
```

`taylor_expansion_big_O`

```math
\begin{aligned}
&f^{(n)} \text{ is differentiable at } a, \\
&\forall\,d < n,\ \forall\,x \text{ near } a,\quad f^{(d)} \text{ is differentiable at } x \\
\Longrightarrow\quad
&\exists\,C > 0,\ \forall\,x \text{ near } a,\quad \bigl\lVert f(x) - T_n[f](x)\bigr\rVert \le C\lvert x - a\rvert^{n+1} \\
\Longleftrightarrow\quad
&f(x) - T_n[f](x) = O\!\left((x - a)^{n+1}\right) \qquad (x \to a).
\end{aligned}
```

## Lagrange remainder · [taylor_lagrange.v](taylor_lagrange.v)

The Lagrange equality `taylor_expansion_lagrange` assumes $f : R \to R$.

```math
\begin{aligned}
&a, x \in I \quad (I \text{ an interval}), \\
&\forall\,d \le n,\ \forall\,y \in I,\quad f^{(d)} \text{ is differentiable at } y \\
\Longrightarrow\quad
&\exists\,\xi \in I,\quad f(x) = T_n[f](x) + \frac{f^{(n+1)}(\xi)}{(n+1)!}(x - a)^{n+1}.
\end{aligned}
```

## License

This project uses [CeCILL-C](LICENSE), the same license as [MathComp Analysis](https://github.com/math-comp/analysis/blob/master/LICENCE).
