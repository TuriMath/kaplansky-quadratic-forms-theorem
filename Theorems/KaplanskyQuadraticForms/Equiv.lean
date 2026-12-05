import Theorems.KaplanskyQuadraticForms.A
import Theorems.KaplanskyQuadraticForms.B

/-!
# Kaplansky's theorem: statements A and B are equivalent (Euler)

Matching proof: the only differences are `x, y : ℤ` (A) versus `x, y : ℕ` (B), `p % 16 = r`
versus `p ≡ r [MOD 16]`, and `Xor` versus an explicit disjunction. Each direction takes the
other statement as hypothesis; no instance of the theorem is proved.
-/

namespace TuriMath.KaplanskyQuadraticForms

open B in
theorem equiv : A.Statement ↔ B.Statement := by
  have hmod : ∀ (p r : ℕ), r < 16 → (p ≡ r [MOD 16] ↔ p % 16 = r) := by
    intro p r hr
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hr]
  constructor
  · intro hA p hp
    obtain ⟨h1, h2⟩ := hA p hp
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hmod _ _ (by norm_num)] at h
      rw [Rep32_iff_int, Rep64_iff_int]
      exact h1 h
    · rw [hmod _ _ (by norm_num)] at h
      rw [Rep32_iff_int, Rep64_iff_int]
      rcases h2 h with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a, b⟩
      · exact Or.inr ⟨b, a⟩
  · intro hB p hp
    obtain ⟨h1, h2⟩ := hB p hp
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← Rep32_iff_int, ← Rep64_iff_int]
      exact h1 ((hmod _ _ (by norm_num)).2 h)
    · rw [← Rep32_iff_int, ← Rep64_iff_int]
      rcases h2 ((hmod _ _ (by norm_num)).2 h) with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a, b⟩
      · exact Or.inr ⟨b, a⟩

end TuriMath.KaplanskyQuadraticForms
