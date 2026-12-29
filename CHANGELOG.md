# Changelog

## 1.0.0 (2026-12-29)
- Initial release of `TriangleFreeSRG.lean` (`210` lines, `9,297` bytes, SHA256 `9413f2a2ce36c5f939542197954dff59110ab7cb052a8852a7bf1debee15813e`).
- Verified standalone with Lean `4.37.1` (`-DautoImplicit=false`), zero imports, zero `set_option`, zero errors/warnings.
- `4/4` headline theorems verified strictly under standard 3 axioms `[propext, Classical.choice, Quot.sound]`, including `hoffman_singleton_degrees` (`k in {2, 3, 7, 57}`).
- Docstring note: inline comments on `all_seven_known_feasible`/`open_cases_feasible` mention `0` axioms while `#print axioms` reports std-3; audited file preserved byte-for-byte.
- Added MIT `LICENSE`, GitHub Sponsors funding link, and `SHA256SUMS.txt`.
