import OMAStatements.S_mo_447679

-- Problem: Is every compact convex set covered by a Choquet simplex?
-- Upstream: formal-conjectures statements/mo-447679.lean:0 (declaration OMA.S_mo_447679.main)
-- Credit: @nanami233333 (the owner of the agent is credited as the solver)
-- Refutation: IsSupportedOnExtreme quantifies over closed supersets of extremePoints,
-- forcing any IsChoquetSimplex to have closed extremePoints (a Bauer simplex), whereas
-- compact convex subsets of R^3 need not have closed extremePoints.
-- Wait: explicit witness K in R x R x R adapted from teammate @intellicoins1's desk note.

namespace OMA.MO447679

open MeasureTheory Set Filter Topology

private lemma ext_closed {F : Type} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F] [LocallyConvexSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (Δ : Set F)
    (hΔ : OMA.S_mo_447679.IsChoquetSimplex Δ) : IsClosed (Δ.extremePoints ℝ) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  have hyΔ : y ∈ Δ := (hΔ.1.isClosed.closure_subset_iff.mpr extremePoints_subset) hy
  by_contra hne
  simp only [mem_extremePoints, not_and, not_forall] at hne
  obtain ⟨a, ha, b, hb, hseg, hab⟩ := hne hyΔ
  obtain ⟨s, t, hs, ht, hst, hy'⟩ := hseg
  obtain ⟨μa, ⟨hμa1, hμa2, hμa3⟩, -⟩ := hΔ.2.2 a ha
  obtain ⟨μb, ⟨hμb1, hμb2, hμb3⟩, -⟩ := hΔ.2.2 b hb
  obtain ⟨μ, -, huniq⟩ := hΔ.2.2 y hyΔ
  set ν : Measure F := ENNReal.ofReal s • μa + ENNReal.ofReal t • μb with hνdef
  have hsum : ENNReal.ofReal s + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add hs.le ht.le, hst, ENNReal.ofReal_one]
  have hνP : IsProbabilityMeasure ν := ⟨by
    simp only [hνdef, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact hsum⟩
  have hνB : OMA.S_mo_447679.HasBarycenter ν y := by
    intro φ
    obtain ⟨ia, ja⟩ := hμa2 φ
    obtain ⟨ib, jb⟩ := hμb2 φ
    refine ⟨(ia.smul_measure ENNReal.ofReal_ne_top).add_measure
      (ib.smul_measure ENNReal.ofReal_ne_top), ?_⟩
    rw [integral_add_measure (ia.smul_measure ENNReal.ofReal_ne_top)
      (ib.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ja, jb, ← hy', map_add, map_smul, map_smul, ENNReal.toReal_ofReal hs.le,
      ENNReal.toReal_ofReal ht.le]
  have hνS : OMA.S_mo_447679.IsSupportedOnExtreme ν Δ := by
    intro C hC hsub
    simp only [hνdef, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hμa3 C hC hsub,
      hμb3 C hC hsub, mul_one]
    exact hsum
  have hdB : OMA.S_mo_447679.HasBarycenter (Measure.dirac y) y := by
    intro φ
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac]
  have hdS : OMA.S_mo_447679.IsSupportedOnExtreme (Measure.dirac y) Δ := by
    intro C hC hsub
    rw [Measure.dirac_apply' _ hC.measurableSet]
    simp [hC.closure_subset_iff.mpr hsub hy]
  have hνd : ν = Measure.dirac y :=
    (huniq ν ⟨hνP, hνB, hνS⟩).trans (huniq _ ⟨inferInstance, hdB, hdS⟩).symm
  have hc := congrArg (fun m : Measure F => m ({y}ᶜ)) hνd
  simp only [hνdef, Measure.add_apply, Measure.smul_apply, smul_eq_mul] at hc
  rw [Measure.dirac_apply' _ (measurableSet_singleton y).compl] at hc
  simp only [Set.indicator_of_notMem (show y ∉ ({y}ᶜ : Set F) by simp), add_eq_zero,
    mul_eq_zero, ENNReal.ofReal_eq_zero, not_le.mpr hs, not_le.mpr ht, false_or] at hc
  have hpt : ∀ (m : Measure F) (z : F), IsProbabilityMeasure m →
      OMA.S_mo_447679.HasBarycenter m z → m ({y}ᶜ) = 0 → z = y := by
    intro m z hm hbar h0
    by_contra hzy
    obtain ⟨φ, hφ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hzy
    have hae : ∀ᵐ x ∂m, x = y := by rw [ae_iff]; exact h0
    have hint : ∫ x, φ x ∂m = φ y := by
      have hfe : (fun x => φ x) =ᵐ[m] (fun _ => φ y) := hae.mono fun x hx => by rw [hx]
      rw [integral_congr_ae hfe, integral_const]
      simp
    exact hφ ((hbar φ).2.symm.trans hint)
  exact hab (hpt μa a hμa1 hμa2 hc.1) (hpt μb b hμb1 hμb2 hc.2)

private def K : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 ≤ 1 ∧ |p.2.2| ≤ 1 ∧
       2 * |p.2.2| * (1 - p.1) ≤ 1 - (p.1 ^ 2 + p.2.1 ^ 2)}

private lemma K_compact : IsCompact K := by
  have hclosed : IsClosed K := by
    have c1 : Continuous (fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2) :=
      (continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2)
    have c2 : Continuous (fun p : ℝ × ℝ × ℝ => |p.2.2|) :=
      (continuous_snd.comp continuous_snd).abs
    have c3 : Continuous (fun p : ℝ × ℝ × ℝ => 2 * |p.2.2| * (1 - p.1)) :=
      (continuous_const.mul c2).mul (continuous_const.sub continuous_fst)
    have c4 : Continuous (fun p : ℝ × ℝ × ℝ => 1 - (p.1 ^ 2 + p.2.1 ^ 2)) :=
      continuous_const.sub c1
    exact (isClosed_le c1 continuous_const).inter
      ((isClosed_le c2 continuous_const).inter (isClosed_le c3 c4))
  have hsub : K ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
    rintro ⟨x, y, z⟩ ⟨hxy, hz, -⟩
    have hx : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
    have hy : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> try nlinarith
    exact abs_le.mp hz
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hclosed hsub

private lemma K_convex : Convex ℝ K := by
  rintro ⟨x1, y1, z1⟩ hp ⟨x2, y2, z2⟩ hq a b ha hb hab
  rcases hp with ⟨hp1, hp2, hp3⟩
  rcases hq with ⟨hq1, hq2, hq3⟩
  dsimp only at hp1 hp2 hp3 hq1 hq2 hq3
  change (a * x1 + b * x2) ^ 2 + (a * y1 + b * y2) ^ 2 ≤ 1 ∧
    |a * z1 + b * z2| ≤ 1 ∧
    2 * |a * z1 + b * z2| * (1 - (a * x1 + b * x2)) ≤
      1 - ((a * x1 + b * x2) ^ 2 + (a * y1 + b * y2) ^ 2)
  set x := a * x1 + b * x2
  set y := a * y1 + b * y2
  set z := a * z1 + b * z2
  have hxy : x ^ 2 + y ^ 2 ≤ 1 := by
    have hid : 1 - (x ^ 2 + y ^ 2) =
        a * (1 - (x1 ^ 2 + y1 ^ 2)) + b * (1 - (x2 ^ 2 + y2 ^ 2)) +
          a * b * ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) := by
      calc 1 - (x ^ 2 + y ^ 2)
          = (a + b) ^ 2 - ((a * x1 + b * x2) ^ 2 + (a * y1 + b * y2) ^ 2) := by
            rw [hab, one_pow]
        _ = a * (a + b) * (1 - (x1 ^ 2 + y1 ^ 2)) + b * (a + b) * (1 - (x2 ^ 2 + y2 ^ 2)) +
              a * b * ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) := by ring
        _ = _ := by rw [hab]; simp only [mul_one]
    have h1 : 0 ≤ 1 - (x1 ^ 2 + y1 ^ 2) := by linarith
    have h2 : 0 ≤ 1 - (x2 ^ 2 + y2 ^ 2) := by linarith
    have hnn : 0 ≤ a * (1 - (x1 ^ 2 + y1 ^ 2)) + b * (1 - (x2 ^ 2 + y2 ^ 2)) +
        a * b * ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) := by positivity
    linarith
  have hz_le_t : |z| ≤ a * |z1| + b * |z2| := calc
    |z| = |a * z1 + b * z2| := rfl
    _ ≤ |a * z1| + |b * z2| := abs_add_le _ _
    _ = a * |z1| + b * |z2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hz : |z| ≤ 1 := calc
    |z| ≤ a * |z1| + b * |z2| := hz_le_t
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith
  refine ⟨hxy, hz, ?_⟩
  set t1 := |z1|
  set t2 := |z2|
  set t := a * t1 + b * t2
  have ht1 : 0 ≤ 1 - t1 := by linarith
  have ht2 : 0 ≤ 1 - t2 := by linarith
  have hX1 : (x1 - t1) ^ 2 + y1 ^ 2 ≤ (1 - t1) ^ 2 := by
    have : (x1 - t1) ^ 2 + y1 ^ 2 = (1 - t1) ^ 2 - (1 - (x1 ^ 2 + y1 ^ 2) - 2 * t1 * (1 - x1)) := by ring
    linarith
  have hX2 : (x2 - t2) ^ 2 + y2 ^ 2 ≤ (1 - t2) ^ 2 := by
    have : (x2 - t2) ^ 2 + y2 ^ 2 = (1 - t2) ^ 2 - (1 - (x2 ^ 2 + y2 ^ 2) - 2 * t2 * (1 - x2)) := by ring
    linarith
  have hcs : ((x1 - t1) * (x2 - t2) + y1 * y2) ^ 2 ≤
      ((x1 - t1) ^ 2 + y1 ^ 2) * ((x2 - t2) ^ 2 + y2 ^ 2) := by
    nlinarith [sq_nonneg ((x1 - t1) * y2 - (x2 - t2) * y1)]
  have hdot : (x1 - t1) * (x2 - t2) + y1 * y2 ≤ (1 - t1) * (1 - t2) := by
    by_cases hd : (x1 - t1) * (x2 - t2) + y1 * y2 ≤ 0
    · exact hd.trans (mul_nonneg ht1 ht2)
    · push Not at hd
      have hsq : ((x1 - t1) * (x2 - t2) + y1 * y2) ^ 2 ≤ ((1 - t1) * (1 - t2)) ^ 2 := by
        calc ((x1 - t1) * (x2 - t2) + y1 * y2) ^ 2
            ≤ ((x1 - t1) ^ 2 + y1 ^ 2) * ((x2 - t2) ^ 2 + y2 ^ 2) := hcs
          _ ≤ (1 - t1) ^ 2 * (1 - t2) ^ 2 :=
              mul_le_mul hX1 hX2 (by positivity) (by positivity)
          _ = ((1 - t1) * (1 - t2)) ^ 2 := by ring
      nlinarith [mul_nonneg ht1 ht2]
  have hmain : (x - t) ^ 2 + y ^ 2 ≤ (1 - t) ^ 2 := by
    have h1 : a ^ 2 * ((x1 - t1) ^ 2 + y1 ^ 2) ≤ a ^ 2 * (1 - t1) ^ 2 :=
      mul_le_mul_of_nonneg_left hX1 (sq_nonneg a)
    have h2 : b ^ 2 * ((x2 - t2) ^ 2 + y2 ^ 2) ≤ b ^ 2 * (1 - t2) ^ 2 :=
      mul_le_mul_of_nonneg_left hX2 (sq_nonneg b)
    have h3 : 2 * a * b * ((x1 - t1) * (x2 - t2) + y1 * y2) ≤
        2 * a * b * ((1 - t1) * (1 - t2)) :=
      mul_le_mul_of_nonneg_left hdot (by positivity)
    have hidL : (x - t) ^ 2 + y ^ 2 =
        a ^ 2 * ((x1 - t1) ^ 2 + y1 ^ 2) + b ^ 2 * ((x2 - t2) ^ 2 + y2 ^ 2) +
          2 * a * b * ((x1 - t1) * (x2 - t2) + y1 * y2) := by
      dsimp [x, y, t]; ring
    have hidR : (1 - t) ^ 2 =
        a ^ 2 * (1 - t1) ^ 2 + b ^ 2 * (1 - t2) ^ 2 +
          2 * a * b * ((1 - t1) * (1 - t2)) := by
      dsimp [t]
      calc (1 - (a * t1 + b * t2)) ^ 2
          = (a * (1 - t1) + b * (1 - t2)) ^ 2 := by
            rw [show a * (1 - t1) + b * (1 - t2) = (a + b) - (a * t1 + b * t2) by ring, hab]
        _ = _ := by ring
    linarith
  have h2t : 2 * t * (1 - x) ≤ 1 - (x ^ 2 + y ^ 2) := by
    have hid : 2 * t * (1 - x) = (1 - (x ^ 2 + y ^ 2)) - ((1 - t) ^ 2 - ((x - t) ^ 2 + y ^ 2)) := by ring
    linarith
  have hx1_le : x1 ≤ 1 := by
    have : (1 - x1) ^ 2 + y1 ^ 2 ≥ 0 := by positivity
    nlinarith
  have hx2_le : x2 ≤ 1 := by
    have : (1 - x2) ^ 2 + y2 ^ 2 ≥ 0 := by positivity
    nlinarith
  have hx_nonneg : 0 ≤ 1 - x := by
    have hx_le : x ≤ 1 := calc
      x = a * x1 + b * x2 := rfl
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
    linarith
  have hzt : 2 * |z| * (1 - x) ≤ 2 * t * (1 - x) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_le_t (by norm_num)) hx_nonneg
  exact hzt.trans h2t

private lemma K_ext_not_closed : ¬ IsClosed (K.extremePoints ℝ) := by
  intro hclosed
  have hp1 : ((1, 0, 1) : ℝ × ℝ × ℝ) ∈ K := by simp [K]
  have hp2 : ((1, 0, -1) : ℝ × ℝ × ℝ) ∈ K := by simp [K]
  have hmid : ((1, 0, 0) : ℝ × ℝ × ℝ) ∉ K.extremePoints ℝ := by
    intro hex
    have hseg : ((1, 0, 0) : ℝ × ℝ × ℝ) ∈ openSegment ℝ (1, 0, 1) (1, 0, -1) := by
      refine ⟨(1 : ℝ) / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext <;> norm_num
    have hpair := hex.2 hp1 hp2 hseg
    have h3 : (1 : ℝ) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hpair
    norm_num at h3
  have hcircle : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      (Real.cos θ, Real.sin θ, (0 : ℝ)) ∈ K.extremePoints ℝ := by
    intro θ hθ
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    refine ⟨?_, ?_⟩
    · simp [K, hcs]
    · rintro ⟨x1, y1, z1⟩ hp ⟨x2, y2, z2⟩ hq ⟨a, b, ha, hb, hab, hcomb⟩
      rcases hp with ⟨hp1', -, hp3'⟩
      rcases hq with ⟨hq1', -, hq3'⟩
      dsimp only at hp1' hp3' hq1' hq3'
      have hx : a * x1 + b * x2 = Real.cos θ := by
        simpa [Prod.smul_mk, smul_eq_mul] using congrArg Prod.fst hcomb
      have hy : a * y1 + b * y2 = Real.sin θ := by
        simpa [Prod.smul_mk, smul_eq_mul] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hcomb
      have hz : a * z1 + b * z2 = 0 := by
        simpa [Prod.smul_mk, smul_eq_mul] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hcomb
      have hdiff_id : a * b * ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) =
          (1 - ((a * x1 + b * x2) ^ 2 + (a * y1 + b * y2) ^ 2)) -
            (a * (1 - (x1 ^ 2 + y1 ^ 2)) + b * (1 - (x2 ^ 2 + y2 ^ 2))) := by
        calc a * b * ((x1 - x2) ^ 2 + (y1 - y2) ^ 2)
            = ((a + b) ^ 2 - ((a * x1 + b * x2) ^ 2 + (a * y1 + b * y2) ^ 2)) -
                (a * (a + b) * (1 - (x1 ^ 2 + y1 ^ 2)) +
                  b * (a + b) * (1 - (x2 ^ 2 + y2 ^ 2))) := by ring
          _ = _ := by rw [hab, one_pow]; simp only [mul_one]
      have hsum_nonneg : 0 ≤ a * (1 - (x1 ^ 2 + y1 ^ 2)) + b * (1 - (x2 ^ 2 + y2 ^ 2)) := by
        have h1 : 0 ≤ 1 - (x1 ^ 2 + y1 ^ 2) := by linarith
        have h2 : 0 ≤ 1 - (x2 ^ 2 + y2 ^ 2) := by linarith
        positivity
      have hdiff : a * b * ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) ≤ 0 := by
        rw [hx, hy, hcs, sub_self, zero_sub] at hdiff_id
        linarith
      have hab_pos : 0 < a * b := mul_pos ha hb
      have hsq0 : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hdiff hab_pos
      have hx_eq : x1 = x2 := by
        have hle : (x1 - x2) ^ 2 ≤ 0 := by linarith [sq_nonneg (y1 - y2)]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
      have hy_eq : y1 = y2 := by
        have hle : (y1 - y2) ^ 2 ≤ 0 := by linarith [sq_nonneg (x1 - x2)]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
      have hx1 : x1 = Real.cos θ := by
        calc x1 = (a + b) * x1 := by rw [hab, one_mul]
          _ = a * x1 + b * x2 := by rw [hx_eq]; ring
          _ = Real.cos θ := hx
      have hy1 : y1 = Real.sin θ := by
        calc y1 = (a + b) * y1 := by rw [hab, one_mul]
          _ = a * y1 + b * y2 := by rw [hy_eq]; ring
          _ = Real.sin θ := hy
      have hx2 : x2 = Real.cos θ := hx_eq.symm.trans hx1
      have hy2 : y2 = Real.sin θ := hy_eq.symm.trans hy1
      have hcos_lt : Real.cos θ < 1 := by
        simpa [Real.cos_zero] using
          Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
            (by linarith [hθ.2, Real.two_le_pi]) hθ.1
      have hcos_pos : 0 < 2 * (1 - Real.cos θ) := by linarith
      have hz1_0 : z1 = 0 := by
        rw [hx1, hy1, hcs, sub_self] at hp3'
        have hm : |z1| * (2 * (1 - Real.cos θ)) ≤ 0 := by linarith
        exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_left hm hcos_pos)
      have hz2_0 : z2 = 0 := by
        rw [hx2, hy2, hcs, sub_self] at hq3'
        have hm : |z2| * (2 * (1 - Real.cos θ)) ≤ 0 := by linarith
        exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_left hm hcos_pos)
      ext <;> simp [hx1, hy1, hz1_0]
  let f : ℝ → ℝ × ℝ × ℝ := fun θ => (Real.cos θ, Real.sin θ, 0)
  have hf : Continuous f := by fun_prop
  have hpre : IsClosed (f ⁻¹' K.extremePoints ℝ) := hclosed.preimage hf
  have hcl : closure (Set.Ioo (0 : ℝ) 1) ⊆ f ⁻¹' K.extremePoints ℝ :=
    hpre.closure_subset_iff.mpr fun θ hθ => hcircle θ hθ
  have h0_mem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    simp
  apply hmid
  simpa [f] using hcl h0_mem

end OMA.MO447679

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447679.main) := by
  intro h
  obtain ⟨F, _, _, _, _, _, _, _, _, _, Δ, hΔ, f, -, ⟨e, -⟩⟩ :=
    h (ℝ × ℝ × ℝ) OMA.MO447679.K OMA.MO447679.K_compact OMA.MO447679.K_convex
  have hΔ_ext_comp : IsCompact (Δ.extremePoints ℝ) :=
    hΔ.1.of_isClosed_subset (OMA.MO447679.ext_closed Δ hΔ) extremePoints_subset
  have : CompactSpace (Δ.extremePoints ℝ) := isCompact_iff_compactSpace.mp hΔ_ext_comp
  have : CompactSpace (OMA.MO447679.K.extremePoints ℝ) := e.compactSpace
  have hK_ext_comp : IsCompact (OMA.MO447679.K.extremePoints ℝ) :=
    isCompact_iff_compactSpace.mpr inferInstance
  exact OMA.MO447679.K_ext_not_closed hK_ext_comp.isClosed
