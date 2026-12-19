import Target
import ReflectionFactorization

open ReflectionFactorization in
theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  refine ⟨Fin 4 → ℂ, inferInstance, inferInstance, star, trace, entry,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trace_positive, ?_, ?_, ?_⟩
  · exact star_star
  · exact star_add
  · exact star_mul
  · intro z
    ext r
    rfl
  · norm_num [trace, Fin.sum_univ_four, weights]
  · intro x y
    simp [trace, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · intro z x
    change trace (fun r => z * x r) = z * trace x
    simp only [trace]
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    ring
  · intro x
    simp [trace, star_div₀, star_sum, star_mul, mul_comm]
  · intro x y
    rw [mul_comm]
  · intro i j
    ext r
    change (∑ k : Fin 4, star (entry k i r) * entry k j r) = _
    have h := congrArg (fun x : ℤ => (x : ℂ)) (leftGram r i j)
    push_cast at h
    have hs (k : Fin 4) :
        star (entry k i r) * entry k j r =
          (twiceUnitary r k i : ℂ) * (twiceUnitary r k j : ℂ) / 4 := by
      simp [entry, star_div₀]
      ring
    simp_rw [hs]
    rw [← Finset.sum_div, h]
    split <;> norm_num
  · intro i j
    ext r
    change (∑ k : Fin 4, entry i k r * star (entry j k r)) = _
    have h := congrArg (fun x : ℤ => (x : ℂ)) (rightGram r i j)
    push_cast at h
    have hs (k : Fin 4) :
        entry i k r * star (entry j k r) =
          (twiceUnitary r i k : ℂ) * (twiceUnitary r j k : ℂ) / 4 := by
      simp [entry, star_div₀]
      ring
    simp_rw [hs]
    rw [← Finset.sum_div, h]
    split <;> norm_num
  · intro p q i j
    simp_rw [← kraus_cast]
    have h := congrArg (fun x : ℤ => (x : ℂ)) (moments p q i j)
    push_cast at h
    have hs (r : Fin 4) :
        (weights r : ℂ) * (star (entry p i r) * entry q j r) =
        (weights r : ℂ) * ((twiceUnitary r p i : ℂ) * (twiceUnitary r q j : ℂ)) / 4 := by
      simp [entry, star_div₀]
      ring
    have ht (k : Fin 4) :
        ((kraus k i p : ℂ) / 3) * ((kraus k q j : ℂ) / 3) =
        ((kraus k i p : ℂ) * (kraus k q j : ℂ)) / 9 := by ring
    change (∑ r : Fin 4, (weights r : ℂ) * (star (entry p i r) * entry q j r)) / 7 = _
    simp_rw [hs, ht]
    rw [← Finset.sum_div, h, ← Finset.sum_div]
    ring
