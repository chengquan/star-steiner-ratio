/-
Audit.lean: the result once more in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`, with nothing but Mathlib in the statement.
-/
import Sharp

/-- **The star Steiner ratio of the plane is `4/π`**, in `EuclideanSpace ℝ (Fin 2)`. -/
theorem star_steiner_ratio_of_the_plane :
    IsLeast {c : ℝ | ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → EuclideanSpace ℝ (Fin 2), Function.Injective p →
      ∀ m : Fin n → ℝ, (∀ i, 0 < m i) → ∀ o : EuclideanSpace ℝ (Fin 2),
        ∃ i, ∑ j, m j * dist (p j) (p i) ≤ c * ∑ j, m j * dist (p j) o} (4 / Real.pi) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have h := Hub.starSteinerRatio
  constructor
  · intro n hn p hp m hm o
    obtain ⟨i, hi⟩ := h.1 n hn (fun j => e (p j)) m (e.injective.comp hp) hm (e o)
    exact ⟨i, by simpa only [Hub.cost, ← dist_eq_norm, e.dist_map] using hi⟩
  · intro c hc
    refine h.2 fun n hn p m hp hm o => ?_
    obtain ⟨i, hi⟩ := hc n hn (fun j => e.symm (p j)) (e.symm.injective.comp hp) m hm (e.symm o)
    exact ⟨i, by simpa only [Hub.cost, ← dist_eq_norm, e.symm.dist_map] using hi⟩

/-- **Theorem 1** in `EuclideanSpace ℝ (Fin 2)`: the inequality is strict. -/
theorem some_site_is_cheap (n : ℕ) (hn : 2 ≤ n) (p : Fin n → EuclideanSpace ℝ (Fin 2)) (hp : Function.Injective p)
    (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) (o : EuclideanSpace ℝ (Fin 2)) :
    ∃ i, ∑ j, m j * dist (p j) (p i) < 4 / Real.pi * ∑ j, m j * dist (p j) o := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨i, hi⟩ := Hub.mainTheorem n hn (fun j => e (p j)) m (e.injective.comp hp) hm (e o)
  exact ⟨i, by simpa only [Hub.cost, ← dist_eq_norm, e.dist_map] using hi⟩

#print axioms star_steiner_ratio_of_the_plane
#print axioms some_site_is_cheap
