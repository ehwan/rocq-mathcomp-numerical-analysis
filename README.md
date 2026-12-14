# rocq-mathcomp-numerical-analysis

This project formalizes results in numerical analysis using Rocq and MathComp Analysis.

## Taylor polynomials · [taylor_poly.v](taylor_poly.v)

Fix a real function $f$ and an expansion center $a$. Write $f^{(i)}$ for the $i$th derivative, with $f^{(0)}=f$. The center stays fixed when differentiating with respect to $x$.

| Definition | Notation | Formula |
| --- | --- | --- |
| `taylor_term (R : realType) (f : R -> R) (i : nat) (a : R)` | $`t_i[f]`$ | $`x \mapsto \dfrac{f^{(i)}(a)}{i!}(x-a)^i`$ |
| `taylor_sum (R : realType) (f : R -> R) (n : nat) (a : R)` | $`T_n[f]`$ | $`x \mapsto \displaystyle\sum_{i=0}^{n}t_i[f](x)`$ |

| Lemma | Statement |
| --- | --- |
| `taylor_term_derivable`, `taylor_sum_derivable` | Both $`t_n[f]`$ and $`T_n[f]`$ are differentiable at every $`x`$. |
| `taylor_term0`, `taylor_sum0` | $`t_0[f](x)=T_0[f](x)=f(a)`$ |
| `taylor_term_centerS`, `taylor_sum_center` | At the center, $`t_{n+1}[f](a)=0`$ and $`T_n[f](a)=f(a)`$. |
| `taylor_sumS` | $`T_{n+1}[f](x)=T_n[f](x)+t_{n+1}[f](x)`$ |
| `taylor_linear` | $`T_1[f](a+\delta)=f(a)+f'(a)\delta`$ |
| `taylor_quadratic` | $`T_2[f](a+\delta)=f(a)+f'(a)\delta+\dfrac{f''(a)}{2}\delta^2`$ |
| `derive_taylor_term0`, `derive_taylor_sum0` | $`\dfrac{d}{dx}t_0[f](x)=\dfrac{d}{dx}T_0[f](x)=0`$ |
| `derive_taylor_termS` | $`\dfrac{d}{dx}t_{n+1}[f](x)=t_n[f'](x)`$ |
| `derive_taylor_sumS` | $`\dfrac{d}{dx}T_{n+1}[f](x)=T_n[f'](x)`$ |

## Taylor remainder bounds · [taylor.v](taylor.v)

`taylor_expansion_bound`

```math
\begin{aligned}
&a, x \in I \quad (I \text{ an interval}), \\
&\forall\,d < n,\ \forall\,y \in I,\quad f^{(d)} \text{ is differentiable at } y, \\
&\forall\,y \in I,\quad \bigl\lvert f^{(n)}(y) - f^{(n)}(a)\bigr\rvert \le L\lvert y - a\rvert \\
\Longrightarrow\quad
&\bigl\lvert f(x) - T_n[f](x)\bigr\rvert \le \frac{L}{(n+1)!}\lvert x - a\rvert^{n+1}.
\end{aligned}
```

`taylor_theorem` · [Taylor's theorem in one real variable](https://en.wikipedia.org/wiki/Taylor%27s_theorem#Statement_of_the_theorem)

```math
\begin{aligned}
&f^{(n)} \text{ is differentiable at } a, \\
&\forall\,d < n,\ \forall\,x \text{ near } a,\quad f^{(d)} \text{ is differentiable at } x \\
\Longrightarrow\quad
&\forall\,\varepsilon > 0,\ \forall\,x \text{ near } a,\quad \bigl\lvert f(x) - T_{n+1}[f](x)\bigr\rvert \le \varepsilon\lvert x - a\rvert^{n+1} \\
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
&\exists\,C > 0,\ \forall\,x \text{ near } a,\quad \bigl\lvert f(x) - T_n[f](x)\bigr\rvert \le C\lvert x - a\rvert^{n+1} \\
\Longleftrightarrow\quad
&f(x) - T_n[f](x) = O\!\left((x - a)^{n+1}\right) \qquad (x \to a).
\end{aligned}
```

## Lagrange remainder · [taylor_lagrange.v](taylor_lagrange.v)

`taylor_expansion_lagrange`

```math
\begin{aligned}
&a, x \in I \quad (I \text{ an interval}), \\
&\forall\,d \le n,\ \forall\,y \in I,\quad f^{(d)} \text{ is differentiable at } y \\
\Longrightarrow\quad
&\exists\,\xi \in I,\quad f(x) = T_n[f](x) + \frac{f^{(n+1)}(\xi)}{(n+1)!}(x - a)^{n+1}.
\end{aligned}
```

## Scalar initial value problem · [ode.v](ode.v)

Fix intervals $I, D_t, D_x$ with $0 \in I \subseteq D_t$, an initial value $x_0 \in D_x$, and a function $f \colon \mathbb{R}^2 \to \mathbb{R}$.

`ode_solution_exists` assumes that every such problem has a solution on $I$ (`Admitted`).

```math
\exists\, x \colon \mathbb{R} \to \mathbb{R}, \qquad
x(0) = x_0, \qquad
\forall t \in I,\quad x(t) \in D_x \;\land\; x'(t) = f(t, x(t)).
```

## License

This project uses [CeCILL-C](LICENSE), the same license as [MathComp Analysis](https://github.com/math-comp/analysis/blob/master/LICENCE).
