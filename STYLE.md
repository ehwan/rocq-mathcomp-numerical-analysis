# Rocq / MathComp Style Guide

This document defines the coding and proof style for this repository. Follow MathComp Analysis naming, notation, and structural conventions, while prioritizing the principles of **vertical readability, transparent syntax, and pragmatic automation** below.

## Core Principles

1. **Vertical readability**: Put one conceptual unit per line. Avoid horizontal compression (`;`, `[... | ...]`, `first`, or cramming multiple tactics onto a single line).
2. **Transparent, intuitive syntax**: Avoid custom syntax notations (`Local Notation`), unfamiliar SSReflect tactics (`suff`, etc.), named internal parameters (`(y := ...)`), and placeholder `_` in lemma applications so proofs read cleanly from top to bottom.
3. **English ASCII comments and blank lines**: Separate logical blocks with blank lines. Use a short comment to explain the mathematical idea behind a non-obvious step.
4. **Pragmatic arithmetic automation**: Avoid verbose manual monotonicity boilerplate; extract only the key supporting facts and delegate mechanical inequalities and algebra to `lia`, `lra`, `nra`, `ring`, and `field`.
5. **Self-contained declarations**: Keep public lemmas and file structure readable without forcing the reader to chase hidden context or custom grammar.

---

## 1. Macro — Files, Sections, and Public APIs

- **File granularity**: Do not enforce a fixed file size or splitting rule; organize files flexibly by topic.
- **Top-of-file roadmap comment**: For files with multiple sections, place a brief (3–6 line) English ASCII roadmap comment at the top summarizing each section's role and order.

  ```coq
  (* Taylor remainder theorems
     1. local_taylor_helpers -- local derivatives and difference quotients
     2. vector_comparison and interval_comparison -- mean value inequalities
     3. taylor_remainders -- interval and local bounds for R -> W
     4. taylor_bound_v -- first-order Frechet bound for V -> W *)
  ```

- **Definitions and their API**: Put basic evaluation and rewrite lemmas near the definition. Choose a consistent mathematical form for downstream proofs. For example, `taylor_sumS` exposes the last term of the sum without requiring callers to know its indexing.
  - Unfold definitions in their basic lemmas and unfold proof-local abbreviations freely. Repeated unfolding in callers is a reason to look for or add a rewrite lemma.
  - Follow MathComp names such as `taylor_sumS`, `op_normD` and `op_normZ`. For example, the following proposed evaluation lemma would replace repeated `rewrite /taylor_term !fctE.` in callers.

  ```coq
  Lemma taylor_termE (i : nat) (x : R) :
    taylor_term f i a x = (i`!%:R^-1 * (x - a)^+i) *: f^`(i) a.
  Proof.
  by rewrite /taylor_term !fctE.
  Qed.
  ```

- **Statements**: Give independently useful conclusions their own lemmas with just the hypotheses they need. Keep facts together when the same witness matters. For example, `nbhs_open_itv2` supplies one radius on which both properties hold.
- **Public documentation**: For a nontrivial public definition or result, explain its purpose, when to apply it, or how it differs from a nearby result. For example, `taylor_expansion_bound` gives an explicit interval estimate, while `taylor_expansion_big_O` gives a local estimate with an unspecified constant. Put the proof strategy inside `Proof.`
- **`Section` and `Context` scope**:
  - In nested sections, put shared parameters in the outer `Context`. Declare parameters that must vary between applications in each subsection. Use named `Hypothesis` declarations for assumptions shared by lemmas in a subsection (see Section 5).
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
  - Separate proof phases with blank lines. Start a non-obvious block with 1–2 lines explaining a choice of witness, a reduction, or the key equation. Skip narration of routine tactics.
  - When rewriting a proof, move useful explanations with the argument. Correct stale comments and remove redundant tactic descriptions. See the choice of `C` in Section 5.
- **Choosing the scope of a proof step**:
  - Keep branch-specific reasoning and steps tied to a local `pose` in a typed `have`. Name a step once if it recurs in the same proof.
  - Try stating the step on its own. If it drops significant assumptions, has a clear mathematical meaning, or simplifies several proofs in the file, extract a `Local Lemma`.
  - For a reusable fact, look for an existing lemma across files and in MathComp. Put a missing shared lemma next to the concept it describes. For instance, the `taylor_g_zero` step in `taylor_theorem` needs only vanishing derivatives through order `n` at the center. It can be stated for any such function, independently of the Peano estimate.
- **Proof length**: Above 50 lines, review the proof for independent arguments. Above 100, try splitting it. These are review prompts. Keep a coherent argument together when extraction would just pass its entire local context through a helper.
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
- When a goal closes directly with no premises or with **1–2 short hypotheses already in context**, prefer `exact: lemma.` or `exact: (lemma h1 h2).` over bullets that only pass those hypotheses along. Keep distinct mathematical steps visible. For example, given `ha` and `hb` bounding the two norms, separate the triangle inequality from addition of the bounds.

  ```coq
  apply: le_trans.
  - exact: ler_normD.
  - exact: (lerD ha hb).
  ```

- When a lemma takes **3 or more premises** or requires nontrivial subproofs, apply it without arguments (`apply: lemma.`) and prove each subgoal with bullets.
- **Disallowed forms**:
  - Placeholder `_` in lemma applications (e.g., `ler_normD _ _`, `taylor_expansion_lagrange a_in _ x_in`)
  - Named internal parameters (e.g., `(y := ...)`, `(is_derive := ...)`)
  - Explicit application with `@`
- Use `_` for an intermediate equation in `rewrite (_ : lhs = rhs).`, a pattern such as `congr (_ + _).`, or an unused hypothesis in `move=> x _.`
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
  - For example, prove ``have norm_ge0 : 0 <= `|x - a|.`` or ``have fact_ge1 : (1 : R) <= m.+1`!%:R.`` and finish with `by nra.`
  - For absolute value bounds like `|x| < a`, extract `-a < x` and `x < a` first before invoking `lra`/`nra`.
- Use manual `rewrite` only for steps arithmetic tactics cannot handle directly (e.g., clearing denominators with `ler_pdivrMr`) or for core algebraic cancellations.

---

## 4. Quick Reference (Do / Don't)

| Topic | Do | Don't |
|---|---|---|
| One unit per line | `rewrite invr_gt0.` then `move=> C_pos.` | `rewrite invr_gt0 => C_pos.`, `t1; t2` |
| `have` | `have a_in : a \in I.` then `- by ...` | `have a_in : a \in I by ...` |
| `have :=` | `have peano := taylor_theorem ltr01.` (self-evident) | Omitting types of nontrivial intermediate claims |
| Short application | `exact: (lerD ha hb).` for two available bounds | Nesting the entire inequality chain in `exact:` |
| Placeholders | `apply: le_trans.` then `- exact: ler_normD.` | `apply: (le_trans (ler_normD _ _)).` |
| Named params | `apply: (le_trans rem_bound).` or `apply: le_trans.` | `apply: (le_trans (y := ...)).` |
| Arithmetic | Extract key facts with `have`, then `by lra.` / `by nra.` | Manual `ler_wpM2l`/`ltW` monotonicity boilerplate |
| Definitions | Use `taylor_sumS` to expose the last term | Repeatedly unfolding the sum in callers |
| Statements | Split independent results, keep a shared radius in `nbhs_open_itv2` | Losing the common witness |
| Public documentation | Explain when to use the local or interval estimate | Repeating the type or detailing tactics |
| Proof comments | Explain a choice in English and ASCII math, preserve it during edits | Narrating each tactic or retaining a stale explanation |
| Helper scope | Try stating `taylor_g_zero` using only vanishing derivatives | Carrying unrelated hypotheses into a helper |
| Proof length | Review above 50 lines, try a split above 100 | Compressing tactics to satisfy a line count |
| Fréchet differential | `'d f a h` | Hiding the direction in a local notation |
| Abbreviations | `Local Abbreviation`, `pose`, original names in public API | `Local Notation "'T_' '(' n ')'"` |
| Nested sections | Outer `Context` for shared parameters, inner `Hypothesis` for shared assumptions | Hoisting a parameter that must vary between applications |

---

## 5. Canonical Example

Adapted from `local_taylor` in [taylor.v](./taylor.v), using the proposed `taylor_termE` from Section 1. The declaration comment explains when the result applies. The proof comments explain the choice of constant and the reduction to the triangle inequality.

```coq
Section taylor_remainders.
Context (R : realType) (W : normedModType R) (a : R) (n : nat).

(* The interval bound and neighborhood helpers are omitted here. *)

Section local_taylor.
Context (f : R -> W).
Hypothesis df_near : forall d : nat, (d < n)%N ->
  \forall x \near a, derivable (f^`(d)) x 1.
Hypothesis df_n : derivable (f^`(n)) a 1.

(* The proof of taylor_theorem is omitted here. *)

(* Use this local bound when no Lipschitz constant on an interval is available. *)
Lemma taylor_expansion_big_O :
  exists2 C : R, 0 < C &
    \forall x \near a, `|f x - taylor_sum f n a x| <= C * `|x - a|^+n.+1.
Proof.
(* With eps = 1, the Peano remainder contributes 1 to the constant.
   The omitted term of degree n + 1 contributes the norm of its coefficient. *)
have peano := taylor_theorem ltr01.
pose c := n.+1`!%:R^-1 *: f^`(n.+1) a.
exists (1 + `|c|).
- have c_ge0 : 0 <= `|c|.
  + exact: normr_ge0.
  by lra.

(* Split off the omitted term so both bounds share the factor |x - a|^(n+1). *)
move: peano.
apply: filterS.
move=> x rem_bound.
rewrite (_ : f x - taylor_sum f n a x =
    (f x - taylor_sum f n.+1 a x) + (x - a)^+n.+1 *: c).
- rewrite taylor_sumS taylor_termE /c.
  by rewrite scalerA mulrC opprD addrA subrK.
apply: le_trans.
- exact: ler_normD.
- rewrite mulrDl normrZ normrX mulrC.
  rewrite lerD2r.
  exact: rem_bound.
Qed.

End local_taylor.
End taylor_remainders.
```
