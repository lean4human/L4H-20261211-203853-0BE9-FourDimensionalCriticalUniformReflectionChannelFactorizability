import Mathlib

def ReflectionFactorization.kraus (k i j : Fin 4) : ℤ :=
  if i = j then -1 else if i = k ∨ j = k then 0 else 2

def ReflectionFactorization.twiceUnitary (r : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![-1, 1, 1, 1; 1, -1, 1, 1; 1, 1, -1, 1; 1, 1, 1, -1],
    !![0, -2, 0, 0; -2, 0, 0, 0; 0, 0, 0, 2; 0, 0, 2, 0],
    !![0, 0, -2, 0; 0, 0, 0, 2; -2, 0, 0, 0; 0, 2, 0, 0],
    !![0, 0, 0, -2; 0, 0, 2, 0; 0, 2, 0, 0; -2, 0, 0, 0]] r

def ReflectionFactorization.weights (r : Fin 4) : ℤ := ![4, 1, 1, 1] r

theorem ReflectionFactorization.leftGram :
    ∀ r i j : Fin 4, (∑ k : Fin 4, twiceUnitary r k i * twiceUnitary r k j) =
      if i = j then (4 : ℤ) else 0 := by
  decide

theorem ReflectionFactorization.rightGram :
    ∀ r i j : Fin 4, (∑ k : Fin 4, twiceUnitary r i k * twiceUnitary r j k) =
      if i = j then (4 : ℤ) else 0 := by
  decide

theorem ReflectionFactorization.moments :
    ∀ p q i j : Fin 4,
      (∑ r : Fin 4, weights r * (twiceUnitary r p i * twiceUnitary r q j)) =
      ∑ k : Fin 4, kraus k i p * kraus k q j := by
  decide

noncomputable def ReflectionFactorization.entry (i j : Fin 4) (r : Fin 4) : ℂ :=
  (twiceUnitary r i j : ℂ) / 2

noncomputable def ReflectionFactorization.trace (x : Fin 4 → ℂ) : ℂ :=
  (∑ r : Fin 4, (weights r : ℂ) * x r) / 7

theorem ReflectionFactorization.kraus_cast (k i j : Fin 4) :
    (kraus k i j : ℂ) / 3 =
      if i = j then -(1 : ℂ) / 3 else if i = k ∨ j = k then 0 else 2 / 3 := by
  by_cases h : i = j
  · simp [kraus, h]
  · by_cases h' : i = k ∨ j = k <;> simp [kraus, h, h']

theorem ReflectionFactorization.trace_positive (x : Fin 4 → ℂ) :
    0 ≤ (trace (star x * x)).re ∧ (trace (star x * x)).im = 0 := by
  have h (r : Fin 4) : star (x r) * x r = (Complex.normSq (x r) : ℂ) := by
    change (starRingEnd ℂ) (x r) * x r = _
    rw [mul_comm, Complex.mul_conj]
  have hr : trace (star x * x) =
      (((∑ r : Fin 4, (weights r : ℝ) * Complex.normSq (x r)) / 7 : ℝ) : ℂ) := by
    simp only [trace, Pi.mul_apply, Pi.star_apply, h]
    push_cast
    rfl
  rw [hr]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  have hw (r : Fin 4) : 0 ≤ (weights r : ℝ) := by
    fin_cases r <;> norm_num [weights]
  exact div_nonneg
    (Finset.sum_nonneg fun r _ => mul_nonneg (hw r) (Complex.normSq_nonneg (x r))) (by norm_num)
