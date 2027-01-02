# Agent Guidelines

## Style Compliance

- Whenever writing or modifying Rocq code, strictly follow the style guide defined in [STYLE.md](./STYLE.md).

## Proof Workflow

### Plan the statement

1. State the target and sketch the mathematical steps before choosing tactics. For a proof from a reference, compare the quantifiers, domain, hypotheses and conclusion with the source. Check relevant boundary cases such as `n = 0` and `x = a`.
2. Work backwards to the intermediate statements, then prove them in dependency order. For instance, the constant in `taylor_expansion_big_O` must work throughout one neighborhood, so choose it before introducing `x`.
3. Before adding a helper, search this repository and the installed MathComp libraries by statement shape and by name. Use `Search` and `Check` in the intended import context. Check whether existing lemmas compose directly. If reporting a missing lemma, include the closest match and what is missing.

### Develop the proof

- For a long argument, lay out typed `have` steps. Compile small changes as you go. If a tactic fails, inspect the actual hypotheses and goal in the editor or with `Show.` before changing the argument.
- Temporary goal notes should reflect Rocq's output. Remove probes and routine goal dumps once the proof works. Keep the mathematical reason for a non-obvious choice with the step it explains.
- If a step seems to require a stronger assumption, recheck the statement, source and available lemmas. Keep any proposed change to the theorem explicit.

### Verify the result

- For proof-only refactoring, compare definitions and theorem statements before and after the edit. Check the exported type after `End` with `Check` when section dependencies may have changed.
- Rebuild the affected files and their dependents with the options in [_CoqProject](./_CoqProject). For example, changes to `taylor_poly.v` affect both `taylor.v` and `taylor_lagrange.v`. Report any checks that could not run.
- Finish proofs without `admit`, `Admitted` or new axioms. Inspect the assumptions of affected public results, for example `Print Assumptions taylor_expansion_big_O.` Compare with the expected library assumptions, including dependencies through helpers.
- When investigating a slowdown, measure the affected commands with `rocq compile -time` before and after the change under the same build conditions.

## Style Discovery & Recording for New Patterns

When encountering a new code or proof pattern not yet covered by [STYLE.md](./STYLE.md) (e.g., a new tactic idiom, proof structure, abstraction, or section layout), do not silently improvise a permanent style. Follow this workflow instead:

1. **Present candidates**: Apply 2–4 concrete style variations to a real snippet where the pattern occurs and present them to the user for comparison, sized appropriately to the pattern's scale (Micro, Meso, or Macro).
2. **Confirm and record**: Once the user selects a preferred style (or conditional rule), immediately record the rule and a concise example in the corresponding scale section and the Quick Reference table of [STYLE.md](./STYLE.md).
3. **Maintain consistency**: Check that the new rule does not conflict with existing rules, and update existing entries if needed.
