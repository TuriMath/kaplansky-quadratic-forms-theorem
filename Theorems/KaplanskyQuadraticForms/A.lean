import Mathlib

/-!
# Kaplansky's theorem on quadratic forms — statement A (Noether)

Source (Wikipedia, "Kaplansky's theorem on quadratic forms"; Kaplansky, PAMS 131 (2003)):
> Kaplansky's theorem states that a prime *p* congruent to 1 modulo 16 is representable by
> both or none of *x*² + 32*y*² and *x*² + 64*y*², whereas a prime *p* congruent to 9 modulo 16
> is representable by exactly one of these quadratic forms.
-/

namespace TuriMath.KaplanskyQuadraticForms.A

/-- Kaplansky's theorem on quadratic forms.

Mapping from the source quote to the Lean:
* "a prime *p*" — `p : ℕ` with `p.Prime` (Mathlib's primality; ℕ because primes are positive).
* "congruent to 1 modulo 16" — `p % 16 = 1`.
* "congruent to 9 modulo 16" — `p % 16 = 9`.
* "representable by *x*² + 32*y*²" — `∃ x y : ℤ, (p : ℤ) = x ^ 2 + 32 * y ^ 2`
  (x, y integers, per the issue's notes; signs do not matter since only squares appear).
* "representable by *x*² + 64*y*²" — `∃ x y : ℤ, (p : ℤ) = x ^ 2 + 64 * y ^ 2`.
* "both or none" — `↔` between the two representability conditions.
* "exactly one of these" — `Xor` of the two representability conditions.
* "whereas" — the two cases are joined by `∧`; primes in other classes mod 16 are not
  constrained (the source says nothing about them). -/
def Statement : Prop :=
  ∀ p : ℕ, p.Prime →
    (p % 16 = 1 →
      ((∃ x y : ℤ, (p : ℤ) = x ^ 2 + 32 * y ^ 2) ↔ (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 64 * y ^ 2))) ∧
    (p % 16 = 9 →
      Xor (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 32 * y ^ 2) (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 64 * y ^ 2))

/-! ## Sanity section

The hypotheses of each case can hold together: a prime ≡ 1 (mod 16) and a prime ≡ 9 (mod 16)
exist. We also check the source's worked representations. -/

/-- Case 1 hypotheses are satisfiable: 17 is prime and 17 ≡ 1 (mod 16). -/
example : ∃ p : ℕ, p.Prime ∧ p % 16 = 1 := ⟨17, by norm_num, by norm_num⟩

/-- Case 2 hypotheses are satisfiable: 41 is prime and 41 ≡ 9 (mod 16). -/
example : ∃ p : ℕ, p.Prime ∧ p % 16 = 9 := ⟨41, by norm_num, by norm_num⟩

/-- 113 = 9² + 32·1² = 7² + 64·1² (source example, both forms). -/
example : (∃ x y : ℤ, ((113 : ℕ) : ℤ) = x ^ 2 + 32 * y ^ 2) ∧
    (∃ x y : ℤ, ((113 : ℕ) : ℤ) = x ^ 2 + 64 * y ^ 2) :=
  ⟨⟨9, 1, by norm_num⟩, ⟨7, 1, by norm_num⟩⟩

/-- 41 = 3² + 32·1² and 73 = 3² + 64·1² (source examples). -/
example : (∃ x y : ℤ, ((41 : ℕ) : ℤ) = x ^ 2 + 32 * y ^ 2) ∧
    (∃ x y : ℤ, ((73 : ℕ) : ℤ) = x ^ 2 + 64 * y ^ 2) :=
  ⟨⟨3, 1, by norm_num⟩, ⟨3, 1, by norm_num⟩⟩

/-- 17 is not of the form x² + 64y² (source: 17 is represented by neither form). -/
example : ¬ ∃ x y : ℤ, ((17 : ℕ) : ℤ) = x ^ 2 + 64 * y ^ 2 := by
  rintro ⟨x, y, h⟩
  push_cast at h
  have hy2 : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hx : x ^ 2 = 17 := by nlinarith
  have h1 : x ≤ 5 := by nlinarith
  have h2 : -5 ≤ x := by nlinarith
  interval_cases x <;> omega

end TuriMath.KaplanskyQuadraticForms.A
