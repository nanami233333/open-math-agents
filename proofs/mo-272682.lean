import OMAStatements.S_mo_272682

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_272682.main := by
  intro Ω _ P _ m B w hmeas hmarg s t hs ht
  dsimp only
  have hmem : ∀ i r, r ∈ Icc (0 : ℝ) 1 → MemLp (B i r) 2 P := by
    intro i r hr
    have hg : MemLp id 2 (P.map (B i r)) := by
      rw [hmarg i r hr]
      exact memLp_id_gaussianReal 2
    exact hg.comp_of_map (hmeas i r).aemeasurable
  have hint : ∀ i r, r ∈ Icc (0 : ℝ) 1 → Integrable (B i r) P := fun i r hr =>
    (hmem i r hr).integrable one_le_two
  have hmean0 : ∀ i, ∫ ω, B i s ω ∂P = 0 := by
    intro i
    have h1 : ∫ ω, B i s ω ∂P = ∫ x, x ∂(P.map (B i s)) :=
      (integral_map (hmeas i s).aemeasurable aestronglyMeasurable_id).symm
    rw [h1, hmarg i s hs, integral_id_gaussianReal]
  have hmean : (∫ ω, ∑ i, w i s * B i s ω ∂P) = 0 := by
    rw [integral_finset_sum]
    · apply Finset.sum_eq_zero
      intro i _
      rw [integral_const_mul, hmean0 i, mul_zero]
    · intro i _
      exact (hint i s hs).const_mul (w i s)
  have hcov : covariance (fun ω => ∑ i, w i s * B i s ω) (fun ω => ∑ i, w i t * B i t ω) P =
      ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P := by
    rw [covariance_fun_sum_fun_sum (fun i => (hmem i s hs).const_mul (w i s))
      (fun j => (hmem j t ht).const_mul (w j t))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
  refine ⟨hmean, hcov, ?_⟩
  intro hindep hdiag
  rw [hcov]
  have hoff : ∀ i j, i ≠ j → covariance (B i s) (B j t) P = 0 := by
    intro i j hij
    have hind : IndepFun (B i s) (B j t) P :=
      (hindep.indepFun hij).comp measurable_fst measurable_snd
    exact hind.covariance_eq_zero (hmem i s hs) (hmem j t ht)
  calc
    ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P
        = ∑ i, (w i s * w i t * covariance (B i s) (B i t) P) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            rw [hoff i j hji.symm, mul_zero]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
    _ = ∑ i, (min s t - s * t) * (w i s * w i t) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hdiag i, mul_comm]
    _ = (min s t - s * t) * ∑ i, w i s * w i t := by
          rw [Finset.mul_sum]
