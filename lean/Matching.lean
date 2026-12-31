/-
Matching.lean: points with repetitions, and Corollary cor:match of the paper.  Theorem 1 of Fekete and Meijer (2000)
is not proved here; it is the hypothesis `FeketeMeijer`.
-/
import MainThm

open Finset

namespace Hub

/-- Theorem thm:main for finitely many points with repetitions, not all equal (unit weights): the multiplicities are the weights. -/
theorem repeated {ι : Type} [Fintype ι] (P : ι → ℂ) (h : ∃ i j, P i ≠ P j) (o : ℂ) :
    ∃ i, ∑ j, ‖P j - P i‖ < 4 / Real.pi * ∑ j, ‖P j - o‖ := by
  classical
  set S := univ.image P with hS
  let e : Fin S.card ≃ S := S.equivFin.symm
  let m : Fin S.card → ℝ := fun k => ((univ.filter fun i => P i = (e k : ℂ)).card : ℝ)
  have key : ∀ y : ℂ, cost (fun k => (e k : ℂ)) m y = ∑ j, ‖P j - y‖ := by
    intro y
    rw [Finset.sum_comp (fun z : ℂ => ‖z - y‖) P, ← hS, ← Finset.sum_coe_sort S]
    unfold cost
    rw [← Equiv.sum_comp e]
    exact sum_congr rfl fun k _ => (nsmul_eq_mul _ _).symm
  have card2 : 2 ≤ S.card := by
    obtain ⟨i, j, hij⟩ := h
    exact Finset.one_lt_card.2 ⟨P i, mem_image_of_mem _ (mem_univ i), P j, mem_image_of_mem _ (mem_univ j), hij⟩
  obtain ⟨k, hk⟩ := mainTheorem S.card card2 (fun k => (e k : ℂ)) m (Subtype.val_injective.comp e.injective)
    (fun k => by
      obtain ⟨i, -, hi⟩ := mem_image.1 (e k).2
      exact Nat.cast_pos.2 (card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩)) o
  obtain ⟨i, -, hi⟩ := mem_image.1 (e k).2
  refine ⟨i, ?_⟩
  rw [key, key] at hk
  rw [hi]; exact hk

/-- a perfect matching: a map that sends every point to its partner -/
structure PerfectMatching (ι : Type) where
  partner : ι → ι
  invol : ∀ i, partner (partner i) = i
  ne : ∀ i, partner i ≠ i

/-- the length of a matching; every edge is counted at both ends -/
noncomputable def PerfectMatching.length {ι : Type} [Fintype ι] (M : PerfectMatching ι) (P : ι → ℂ) : ℝ :=
  (∑ i, ‖P i - P (M.partner i)‖) / 2

/-- Theorem 1 of Fekete and Meijer, On minimum stars and maximum matchings, Discrete Comput. Geom. 23 (2000):
the shortest star with a free centre has at most `2/√3` times the length of a longest perfect matching. -/
def FeketeMeijer : Prop := ∀ (ι : Type) [Fintype ι] (P : ι → ℂ), Even (Fintype.card ι) →
  ∃ M : PerfectMatching ι, ∃ o : ℂ, ∑ j, ‖P j - o‖ ≤ 2 / √3 * M.length P

/-- **Corollary cor:match**, from the theorem of Fekete and Meijer: some star centred at one of the points is shorter than
`8/(π√3)` times some perfect matching, hence than `8/(π√3)` times a longest one. -/
theorem matching (hFM : FeketeMeijer) {ι : Type} [Fintype ι] (P : ι → ℂ) (he : Even (Fintype.card ι))
    (h : ∃ i j, P i ≠ P j) : ∃ i, ∃ M : PerfectMatching ι, ∑ j, ‖P j - P i‖ < 8 / (Real.pi * √3) * M.length P := by
  obtain ⟨M, o, ho⟩ := hFM ι P he
  obtain ⟨i, hi⟩ := repeated P h o
  refine ⟨i, M, hi.trans_le ?_⟩
  calc 4 / Real.pi * ∑ j, ‖P j - o‖ ≤ 4 / Real.pi * (2 / √3 * M.length P) :=
        mul_le_mul_of_nonneg_left ho (by positivity)
    _ = _ := by rw [← mul_assoc, div_mul_div_comm]; norm_num

end Hub

#print axioms Hub.repeated
#print axioms Hub.matching
