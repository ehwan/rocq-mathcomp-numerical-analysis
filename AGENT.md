# Agent Guidelines

## Style Compliance

- Follow [STYLE.md](./STYLE.md) for all Rocq code that will remain in the repository. During exploration, use scratch files or temporary probes freely.

## Proof Workflow

### Check the mathematics before proving

1. Read the target as a mathematical claim. Compare its quantifiers, domain, hypotheses and conclusion with the intended result and any cited source. Identify which variables each witness can depend on. For example, one error constant must work for every admissible step size and step count in a uniform error bound.
2. Try to falsify the statement at relevant boundaries such as `n = 0`, `x = a` or an interval endpoint. Check where functions are evaluated, including intermediate stages. Identify assumptions that may be missing, redundant or stronger than necessary. Test whether a local bound suffices.
3. Sketch the argument and work backwards to intermediate statements. If a counterexample or a new hypothesis changes the target, report the discrepancy explicitly. Keep proof-only edits faithful to the original statement.
4. Before adding a helper, search this repository and the installed MathComp libraries by statement shape and by name. Use `Search` and `Check` in the intended import context. Check whether existing lemmas compose directly. If reporting a missing lemma, include the closest match and what is missing.

### Explore the proof

- Lay out typed `have` steps for a long argument. Prove them in dependency order and compile small changes as you go.
- Inspect the actual hypotheses and goal in the editor or with `Show.` Base temporary goal notes on Rocq's output. Try candidate lemmas and automation on the isolated goal.

### Finalize and verify

- Retain the clearest stable proof. Use the lemmas found during search, keep mathematical explanations with their steps, and remove temporary `Show`, `Search`, `Check`, goal dumps and abandoned attempts. Recompile the cleaned proof.
- For proof-only refactoring, compare definitions and theorem statements before and after the edit. Check the exported type after `End` with `Check` when section dependencies may have changed.
- Rebuild the affected files and their dependents with the options in [_CoqProject](./_CoqProject). For example, changes to `taylor_poly.v` affect both `taylor.v` and `taylor_lagrange.v`. Report any checks that could not run.
- Finish proofs without `admit`, `Admitted` or new axioms. Inspect the assumptions of affected public results, for example `Print Assumptions taylor_expansion_big_O.` Compare with the expected library assumptions, including dependencies through helpers.
- When investigating a slowdown, measure the affected commands with `rocq compile -time` before and after the change under the same build conditions.

## Reporting Mathematical Progress

When reporting project progress or handing off a substantial proof, name the target and distinguish three questions.

1. **Code coverage.** Which files and declarations were checked? Give completed and total counts only for a defined inventory. Flag unfinished proofs, failed builds and unverified work.
2. **Target dependencies.** Which results needed by this target are proved, and which step is still open? Trace the actual chain with the proof or `Print Opaque Dependencies` and distinguish it from planned work. For example, `taylor_expansion_big_O` uses `taylor_theorem`, which uses `taylor_expansion_bound`.
3. **Remaining hypotheses.** Read the exported type. Separate intended hypotheses from extra conditions still to discharge for the requested result. A bound assuming that all stages stay in the domain is complete as stated. Deriving that condition from step-size restrictions is a separate task if the target requires it.

Keep the report concise. Name the next mathematical obligation when one remains. Check library axioms separately with `Print Assumptions`.

## Style Discovery & Recording for New Patterns

When encountering a new code or proof pattern not yet covered by [STYLE.md](./STYLE.md) (e.g., a new tactic idiom, proof structure, abstraction, or section layout), do not silently improvise a permanent style. Follow this workflow instead:

1. **Present candidates**: Apply 2–4 concrete style variations to a real snippet where the pattern occurs and present them to the user for comparison, sized appropriately to the pattern's scale (Micro, Meso, or Macro).
2. **Confirm and record**: Once the user selects a preferred style (or conditional rule), immediately record the rule and a concise example in the corresponding scale section and the Quick Reference table of [STYLE.md](./STYLE.md).
3. **Maintain consistency**: Check that the new rule does not conflict with existing rules, and update existing entries if needed.
