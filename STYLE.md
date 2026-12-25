# Rocq / MathComp Style Guide

This document defines the coding and proof style for this repository. Follow MathComp Analysis naming, notation, and structural conventions, while prioritizing the principles of **vertical readability, transparent syntax, and pragmatic automation** below.

## Core Principles

1. **Vertical readability**: Put one conceptual unit per line. Avoid horizontal compression (`;`, `[... | ...]`, `first`, or cramming multiple tactics onto a single line).
2. **Transparent, intuitive syntax**: Avoid custom syntax notations (`Local Notation`), unfamiliar SSReflect tactics (`suff`, etc.), named internal parameters (`(y := ...)`), and placeholder `_` in lemma applications so proofs read cleanly from top to bottom.
3. **English ASCII block comments and blank lines**: Place 1–2 line English + ASCII math comments at the start of logical blocks, separated by blank lines.
4. **Pragmatic arithmetic automation**: Avoid verbose manual monotonicity boilerplate; extract only the key supporting facts and delegate mechanical inequalities and algebra to `lia`, `lra`, `nra`, `ring`, and `field`.
5. **Self-contained declarations**: Keep public lemmas and file structure readable without forcing the reader to chase hidden context or custom grammar.

---

## 1. Macro — Files, Sections, and Abbreviations

- **File granularity**: Do not enforce a fixed file size or splitting rule; organize files flexibly by topic.
- **Parallel 1D and `normedModType` layout**: Place 1D (`R -> R`) theory and its `normedModType R` generalization in parallel `Section`s within the same file so corresponding lemmas are easy to compare.
- **Top-of-file roadmap comment**: For files with multiple sections, place a brief (3–6 line) English ASCII roadmap comment at the top summarizing each section's role and order.

  ```coq
  (* Taylor remainder theorems:
     1. taylor_bound         -- 1D Taylor bound via Cauchy MVT
     2. taylor_bound_v       -- first-order Frechet bound for V -> W
     3. local_taylor_helpers -- neighborhood and local derivative utilities
     4. local_taylor         -- Peano and local big-O remainder bounds *)
  ```

- **`Section` and `Context` scope**:
  - In nested sections, put shared parameters in the outer `Context`. Declare parameters that must vary between applications in each subsection. Use named `Hypothesis` declarations for assumptions shared by lemmas in a subsection (see Section 6).
  - Keep single-theorem hypotheses directly in the `Lemma`/`Theorem` statement so the declaration is self-contained.
- **Derivatives**: Use `'D_h f` for a directional derivative and `'d f a h` for the Fréchet differential at `a` applied to `h`.
- **Abbreviations (`Local Abbreviation` / `pose` over `Local Notation`)**:
  - Avoid custom syntax `Local Notation` such as `R_(d; i)` or `T_(n)`.
  - Use original definition names (`taylor_sum`, `taylor_term`) in public `Lemma`/`Theorem` statements.
  - For complex expressions repeated across lemmas in a section, use a plain identifier via `Local Abbreviation`; for expressions repeated within a single proof, use `pose`.

---

## 2. Meso — Proof Structure, Comments, and Whitespace

- **Comments and blank lines**:
  - Write comments in **English with ASCII math only**. Do not use Korean prose or Unicode math symbols (`∀`, `≤`, `ξ`, `⇒`, etc.).
  - Keep **medium comment density**: do not comment every tactic; instead, put a concise 1–2 line summary or equation at the beginning of each logical block.
  - Insert **blank lines** between logical blocks to visually separate proof phases.
- **Inline `have` vs. `Local Lemma`**:
  - Decide like local closures vs. top-level helper functions in general programming:
    - If a step tightly depends on proof-local `pose` definitions or branch-specific hypotheses, keep it as an inline `have`.
    - If it has a clean standalone signature or is reused across proofs, extract it as a `Local Lemma`.
  - Also extract small `Local Lemma` helpers (e.g., `nbhs_open_itv2`) when repeatedly unpacking conjunction boilerplate would obscure the main argument.
- **Local variable and hypothesis naming**:
  - Prefer descriptive `snake_case` with consistent suffixes (`a_in`, `C_pos`, `norm_ge0`, `x_neq_a`, `rem_bound`, `C_bound`, `df_near`, `F_derivable`).
  - Avoid opaque names like `H1` or `Ha`.

---

## 3. Micro — Declarations, Tactics, and Rewriting

### Declarations and Type Annotations
- Always annotate parameter types in `Definition`, `Lemma`, and `Theorem` declarations, grouping parameters of the same type such as `(x y : R)`.
- Inside proofs, parameter types on `have` (e.g., `have path_in t : ...`) may be omitted when obvious from the statement.

### One Conceptual Unit per Line & Tactic Vocabulary
- Write **one conceptual unit per line**:
  - Do not chain tactics with `;`, branch lists `[... | ...]`, or `first`.
  - Keep `rewrite` and `move=>` on separate lines (`rewrite invr_gt0 => C_pos.` ❌ → `rewrite invr_gt0.` followed by `move=> C_pos.` ✅).
- Group `rewrite` steps only when they serve a single calculation purpose (e.g., `rewrite normrM normf_div normrX.` for expanding norms), and split lines when the purpose changes (e.g., expanding a sum, applying `IH`, and canceling a center term).
- Stick to standard, immediately readable tactics; avoid obscure SSReflect idioms such as `suff`.

### Writing `have`
- **Default**: State the proposition type explicitly and end with a period (`.`), then prove it on the next line. Do not mix statement and proof on one line (`have h : P by ...`).
- **Exception (`have :=`)**: When instantiating an existing hypothesis or lemma whose meaning is immediately clear from its name and arguments, `have :=` is allowed to avoid repeating a verbose type.
  - Example: `have peano := taylor_theorem ltr01.`

### Lemma Application and Arguments
- When a goal closes directly with no premises or with **1–2 short hypotheses already in context**, `exact: lemma.` or `exact: (lemma h1 h2).` is allowed.
  - Examples: `exact: (nbhs_singleton eq_near).`, `exact: (filterI nearP nearQ).`
- When a lemma takes **3 or more premises** or requires nontrivial subproofs, apply it without arguments (`apply: lemma.`) and prove each subgoal with bullets.
- **Disallowed forms**:
  - Placeholder `_` in lemma applications (e.g., `ler_normD _ _`, `taylor_expansion_lagrange a_in _ x_in`)
  - Named internal parameters (e.g., `(y := ...)`, `(is_derive := ...)`)
  - Explicit application with `@`
- Restrict `_` strictly to **stating an intermediate equation in `rewrite (_ : lhs = rhs).`** and **discarding unused hypotheses in `move=> x _.`**.
- In `rewrite`, pass only value arguments that cannot be inferred from the matched term (e.g., `rewrite -[X in _ --> X](mulr0 C).`).

### Chaining Inequalities (`le_trans`, etc.)
- If the first inequality is already a hypothesis `h` in context, `apply: (le_trans h).` is allowed to avoid an extra bullet.
- Otherwise — or when passing the first step would require `_` (such as `ler_normD`) — use bare `apply: le_trans.` and prove each branch in order. Never specify intermediate terms via `(y := ...)`.

### Subgoals, Bullets, and Closing Proofs
- Continue at the same indentation while a single goal persists; use bullets (`-`, `+`, `*`, `--`, `++`) and indentation whenever goals branch.
- Use `/=`, `//`, and `//=` in `rewrite` to simplify expressions and discharge trivial side conditions (such as hypotheses already in context), while ensuring no important lemma application is hidden inside `//`.
- Prove any remaining side condition not closed by `//` or `//=` under a bullet, then resume the main proof at the original depth.
- Always close branches and proofs explicitly with `exact:` or `by ...` (including `by rewrite ... //`).

### Arithmetic Tactics (`lia`, `lra`, `nra`, `ring`, `field`)
- Actively use `lia` (linear integer arithmetic), `lra` (linear real arithmetic), `nra` (nonlinear real arithmetic), `ring` (polynomial equalities), and `field` (rational equalities).
- Prefer extracting only the key supporting facts via `have` and closing with arithmetic tactics over verbose manual monotonicity proofs (`ler_wpM2l`, `ltW`, `mulr_ge0`, etc.).
  - Example: prove `have norm_ge0 : 0 <= `|x - a|.` or `have fact_ge1 : (1 : R) <= m.+1`!%:R.` and finish with `by nra.`.
  - For absolute value bounds like `|x| < a`, extract `-a < x` and `x < a` first before invoking `lra`/`nra`.
- Use manual `rewrite` only for steps arithmetic tactics cannot handle directly (e.g., clearing denominators with `ler_pdivrMr`) or for core algebraic cancellations.

---

## 4. `normedModType` Generalization

- To keep proofs generalizable to `normedModType R`, do not unfold scalar multiplication (`*:`) into ring multiplication (`*`) via `rewrite /GRing.scale`; use `lmodType` lemmas (`scaler0`, `scale0r`, `scaler1`, `scalerA`) instead.
- Distinguish scalar coefficients from vector terms using `scalar *: vector`, and prefer `congr (_ *: _)` over `congr (_ * _)` when the underlying identity relies on `R` coercing scalar multiplication.

---

## 5. Quick Reference (Do / Don't)

| Topic | Do | Don't |
|---|---|---|
| One unit per line | `rewrite invr_gt0.` then `move=> C_pos.` | `rewrite invr_gt0 => C_pos.`, `t1; t2` |
| `have` | `have a_in : a \in I.` then `- by ...` | `have a_in : a \in I by ...` |
| `have :=` | `have peano := taylor_theorem ltr01.` (self-evident) | Omitting types of nontrivial intermediate claims |
| Short application | `exact: (nbhs_singleton eq_near).` (1–2 args) | Cramming 3+ args into one-line `exact:` |
| Placeholders | `apply: le_trans.` then `- exact: ler_normD.` | `apply: (le_trans (ler_normD _ _)).` |
| Named params | `apply: (le_trans rem_bound).` or `apply: le_trans.` | `apply: (le_trans (y := ...)).` |
| Arithmetic | Extract key facts with `have`, then `by lra.` / `by nra.` | Manual `ler_wpM2l`/`ltW` monotonicity boilerplate |
| Comments & spacing | English + ASCII math, medium density, blank lines | Korean prose, Unicode math, dense unspaced blocks |
| Fréchet differential | `'d f a h` | Hiding the direction in a local notation |
| Abbreviations | `Local Abbreviation`, `pose`, original names in public API | `Local Notation "'T_' '(' n ')'"` |
| Nested sections | Outer `Context` for shared parameters, inner `Hypothesis` for shared assumptions | Hoisting a parameter that must vary between applications |

---

## 6. Canonical Example

Shared context and `le_trans` (excerpt from [taylor.v](./taylor.v) `local_taylor`)

```coq
Section taylor_remainders.
Context (R : realType) (a : R) (n : nat).

(* The interval bound and neighborhood helpers are omitted here. *)

Section local_taylor.
Context (f : R -> R).
Hypothesis df_near : forall d : nat, (d < n)%N ->
  \forall x \near a, derivable (f^`(d)) x 1.
Hypothesis df_n : derivable (f^`(n)) a 1.

(* The proof of taylor_theorem is omitted here. *)

(* Local big-O remainder: exists C > 0, |f(x) - T_n[f](x)| <= C |x - a|^{n+1} near a *)
Lemma taylor_expansion_big_O :
  exists2 C : R, 0 < C &
    \forall x \near a, `|f x - taylor_sum f n a x| <= C * `|x - a|^+n.+1.
Proof.
(* Peano theorem at n + 1 with eps = 1 *)
have peano := taylor_theorem ltr01.

(* Set c = f^{(n+1)}(a) / (n+1)! and C = 1 + |c| > 0 *)
pose c := f^`(n.+1) a / n.+1`!%:R.
exists (1 + `|c|).
- have c_ge0 : 0 <= `|c|.
  + exact: normr_ge0.
  by lra.

(* |f(x) - T_n(x)| <= |f(x) - T_{n+1}(x)| + |c| |x - a|^{n+1} <= (1 + |c|) |x - a|^{n+1} *)
move: peano.
apply: filterS.
move=> x rem_bound.
rewrite (_ : f x - taylor_sum f n a x =
    (f x - taylor_sum f n.+1 a x) + c * (x - a)^+n.+1).
- rewrite taylor_sumS /taylor_term !fctE /c.
  by rewrite opprD addrA subrK.
apply: le_trans.
- exact: ler_normD.
- rewrite mulrDl normrM normrX.
  rewrite lerD2r.
  exact: rem_bound.
Qed.

End local_taylor.
End taylor_remainders.
```
