import Mathlib

/-!
# Kaplansky's theorem on quadratic forms — statement B (Gauss)

Source (issue TuriMath/kaplansky-quadratic-forms-theorem#1, quoting Wikipedia,
"Kaplansky's theorem on quadratic forms"; Kaplansky, PAMS 131 (2003) 2299–2300):

> Kaplansky's theorem states that a prime *p* congruent to 1 modulo 16 is representable
> by both or none of *x*² + 32*y*² and *x*² + 64*y*², whereas a prime *p* congruent to 9
> modulo 16 is representable by exactly one of these quadratic forms.

Mapping, one line per part of the quote:
* "a prime *p*"                        ↦ `p : ℕ` with `p.Prime`.
* "congruent to 1 modulo 16"           ↦ `p ≡ 1 [MOD 16]`.
* "congruent to 9 modulo 16"           ↦ `p ≡ 9 [MOD 16]`.
* "representable by *x*² + 32*y*²"     ↦ `Rep32 p := ∃ x y : ℕ, x ^ 2 + 32 * y ^ 2 = p`.
* "representable by *x*² + 64*y*²"     ↦ `Rep64 p := ∃ x y : ℕ, x ^ 2 + 64 * y ^ 2 = p`.
* "both or none"                       ↦ `Rep32 p ↔ Rep64 p`.
* "exactly one of these"               ↦ `(Rep32 p ∧ ¬ Rep64 p) ∨ (¬ Rep32 p ∧ Rep64 p)`.
* "whereas" (two separate claims)      ↦ the two implications joined by `∧`.

Elementary choice: *x*, *y* range over ℕ rather than ℤ. Only *x*² and *y*² occur, and
(−x)² = x², so an integer representation exists iff a natural-number one does; the
`Rep32_iff_int` / `Rep64_iff_int` lemmas below prove this, so nothing is lost.
Primes in other residue classes mod 16 are not covered, as in the source.
-/

namespace TuriMath.KaplanskyQuadraticForms.B

/-- `p = x² + 32 y²` for some natural numbers `x`, `y`. -/
def Rep32 (p : ℕ) : Prop := ∃ x y : ℕ, x ^ 2 + 32 * y ^ 2 = p

/-- `p = x² + 64 y²` for some natural numbers `x`, `y`. -/
def Rep64 (p : ℕ) : Prop := ∃ x y : ℕ, x ^ 2 + 64 * y ^ 2 = p

/-- Kaplansky's theorem on the forms x² + 32y² and x² + 64y². -/
def Statement : Prop :=
  ∀ p : ℕ, p.Prime →
    (p ≡ 1 [MOD 16] → (Rep32 p ↔ Rep64 p)) ∧
    (p ≡ 9 [MOD 16] → ((Rep32 p ∧ ¬ Rep64 p) ∨ (¬ Rep32 p ∧ Rep64 p)))

/-! ## Faithfulness: ℕ-representations are the same as ℤ-representations -/

theorem Rep32_iff_int (p : ℕ) :
    Rep32 p ↔ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 32 * y ^ 2 := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨x, y, by rw [← h]; push_cast; ring⟩
  · rintro ⟨x, y, h⟩
    refine ⟨x.natAbs, y.natAbs, ?_⟩
    have : ((x.natAbs ^ 2 + 32 * y.natAbs ^ 2 : ℕ) : ℤ) = (p : ℤ) := by
      push_cast; rw [sq_abs, sq_abs, h]
    exact_mod_cast this

theorem Rep64_iff_int (p : ℕ) :
    Rep64 p ↔ ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 64 * y ^ 2 := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨x, y, by rw [← h]; push_cast; ring⟩
  · rintro ⟨x, y, h⟩
    refine ⟨x.natAbs, y.natAbs, ?_⟩
    have : ((x.natAbs ^ 2 + 64 * y.natAbs ^ 2 : ℕ) : ℤ) = (p : ℤ) := by
      push_cast; rw [sq_abs, sq_abs, h]
    exact_mod_cast this

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- 17 is a prime ≡ 1 (mod 16): the first clause is not vacuous. -/
example : Nat.Prime 17 ∧ 17 ≡ 1 [MOD 16] := ⟨by norm_num, by decide⟩

/-- 41 is a prime ≡ 9 (mod 16): the second clause is not vacuous. -/
example : Nat.Prime 41 ∧ 41 ≡ 9 [MOD 16] := ⟨by norm_num, by decide⟩

/-! ## Concrete checks (the worked examples from the source page) -/

/-- Bounded, decidable version: any representation of `p` has `x, y ≤ p`. -/
theorem Rep32_iff_bounded (p : ℕ) :
    Rep32 p ↔ ∃ x < p + 1, ∃ y < p + 1, x ^ 2 + 32 * y ^ 2 = p := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨x, ?_, y, ?_, h⟩
    · nlinarith [Nat.le_self_pow (n := 2) (by norm_num) x]
    · nlinarith [Nat.le_self_pow (n := 2) (by norm_num) y]
  · rintro ⟨x, -, y, -, h⟩; exact ⟨x, y, h⟩

theorem Rep64_iff_bounded (p : ℕ) :
    Rep64 p ↔ ∃ x < p + 1, ∃ y < p + 1, x ^ 2 + 64 * y ^ 2 = p := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨x, ?_, y, ?_, h⟩
    · nlinarith [Nat.le_self_pow (n := 2) (by norm_num) x]
    · nlinarith [Nat.le_self_pow (n := 2) (by norm_num) y]
  · rintro ⟨x, -, y, -, h⟩; exact ⟨x, y, h⟩

/-- 17 ≡ 1 (mod 16) is represented by neither form ("none"). -/
example : ¬ Rep32 17 ∧ ¬ Rep64 17 := by
  rw [Rep32_iff_bounded, Rep64_iff_bounded]; decide +kernel

/-- 113 ≡ 1 (mod 16): 113 = 9² + 32·1² = 7² + 64·1² ("both"). -/
example : Rep32 113 ∧ Rep64 113 := ⟨⟨9, 1, by norm_num⟩, ⟨7, 1, by norm_num⟩⟩

/-- 41 ≡ 9 (mod 16): 41 = 3² + 32·1², and not x² + 64y² ("exactly one", the first). -/
example : Rep32 41 ∧ ¬ Rep64 41 := by
  refine ⟨⟨3, 1, by norm_num⟩, ?_⟩
  rw [Rep64_iff_bounded]; decide +kernel

/-- 73 ≡ 9 (mod 16): 73 = 3² + 64·1², and not x² + 32y² ("exactly one", the second). -/
example : ¬ Rep32 73 ∧ Rep64 73 := by
  refine ⟨?_, ⟨3, 1, by norm_num⟩⟩
  rw [Rep32_iff_bounded]; decide +kernel

/-- The four examples are consistent with `Statement` instance by instance. -/
example : (17 ≡ 1 [MOD 16]) ∧ (113 ≡ 1 [MOD 16]) ∧ (41 ≡ 9 [MOD 16]) ∧ (73 ≡ 9 [MOD 16]) := by
  decide

end TuriMath.KaplanskyQuadraticForms.B
