# Agent Guidelines

## Style Compliance

- Whenever writing or modifying Rocq code, strictly follow the style guide defined in [STYLE.md](./STYLE.md).

## Style Discovery & Recording for New Patterns

When encountering a new code or proof pattern not yet covered by [STYLE.md](./STYLE.md) (e.g., a new tactic idiom, proof structure, abstraction, or section layout), do not silently improvise a permanent style. Follow this workflow instead:

1. **Present candidates**: Apply 2–4 concrete style variations to a real snippet where the pattern occurs and present them to the user for comparison, sized appropriately to the pattern's scale (Micro, Meso, or Macro).
2. **Confirm and record**: Once the user selects a preferred style (or conditional rule), immediately record the rule and a concise example in the corresponding scale section and the Quick Reference table of [STYLE.md](./STYLE.md).
3. **Maintain consistency**: Check that the new rule does not conflict with existing rules, and update existing entries if needed.
