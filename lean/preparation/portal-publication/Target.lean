import Mathlib

def wishpool_target_prop : Prop :=
  let krausEntry : Fin 4 → Fin 4 → Fin 4 → ℂ := fun k i j =>
    if i = j then -(1 : ℂ) / 3
    else if i = k ∨ j = k then 0
    else 2 / 3
  ∃ (N : Type) (ringN : Ring N),
    letI : Ring N := ringN
    ∃ (algebraN : Algebra ℂ N) (adjoint : N → N) (tau : N → ℂ)
      (entry : Fin 4 → Fin 4 → N),
      letI : Algebra ℂ N := algebraN
      (∀ x, adjoint (adjoint x) = x) ∧
      (∀ x y, adjoint (x + y) = adjoint x + adjoint y) ∧
      (∀ x y, adjoint (x * y) = adjoint y * adjoint x) ∧
      (∀ z : ℂ, adjoint (algebraMap ℂ N z) = algebraMap ℂ N (star z)) ∧
      tau 1 = 1 ∧
      (∀ x y, tau (x + y) = tau x + tau y) ∧
      (∀ (z : ℂ) (x : N), tau (algebraMap ℂ N z * x) = z * tau x) ∧
      (∀ x, tau (adjoint x) = star (tau x)) ∧
      (∀ x y, tau (x * y) = tau (y * x)) ∧
      (∀ x, 0 ≤ (tau (adjoint x * x)).re ∧ (tau (adjoint x * x)).im = 0) ∧
      (∀ i j, Finset.univ.sum (fun k : Fin 4 => adjoint (entry k i) * entry k j) =
        (if i = j then 1 else 0)) ∧
      (∀ i j, Finset.univ.sum (fun k : Fin 4 => entry i k * adjoint (entry j k)) =
        (if i = j then 1 else 0)) ∧
      ∀ p q i j, tau (adjoint (entry p i) * entry q j) =
        (9 / 28 : ℂ) * Finset.univ.sum (fun k : Fin 4 => krausEntry k i p * krausEntry k q j)
