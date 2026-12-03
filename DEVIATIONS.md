# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-92533`
- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Original Source**: [https://mathoverflow.net/questions/92533](https://mathoverflow.net/questions/92533) (Literal disproof via n = 1 degenerate rotation group SO(1) = {1})
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_92533.lean`](lean/OMAStatements/S_mo_92533.lean)
- **Statement Author**: `@AndrewG179` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_92533.main`
- **Verified Resolution**: `OMA.disproof : ¬ (type_of% @OMA.S_mo_92533.main)` (`disproof`)
- **Proof SHA-256**: `134d53ab7da840226680e06adc23c1dc61b2d8ecd429b9076bc1f7d9ff74b231`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_92533.lean`)

```lean
theorem main : ∀ (n : ℕ) (_ : 0 < n) (μ : Measure (Rot n))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (f : V n → ℂ),
    Integrable f →
    (∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : Fin m → ℂ) (v : Fin m → V n),
      (∫ x, ‖radial μ f x - ∑ j, c j * f (x + v j)‖) < ε) →
    ∀ ξ : V n, fourier f ξ ≠ 0 := by sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: SCOPE CAVEAT: Refutes OMA.S_mo_92533.main at n = 1 using indicator 1_{[0,1]} where SO(1) is trivial (higher-dimensional ball indicators also refute it).
- **Proof Technique Summary**: Direct L^1 translate verification and zero of sinc Fourier transform for 1_{[0,1]} (127 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-92533.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_92533.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
