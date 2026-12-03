import OMAStatements.S_mo_379520

theorem OMA.solution : type_of% @OMA.S_mo_379520.main := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, -, hac, -, -, hbd, -, hab, hbc, hcd, hda⟩
    refine ⟨a, c, hac, ?_⟩
    have hb : b ∈ Finset.univ.filter (fun x => G.Adj a x ∧ G.Adj c x) := by
      simp [hab, hbc.symm]
    have hd : d ∈ Finset.univ.filter (fun x => G.Adj a x ∧ G.Adj c x) := by
      simp [hda.symm, hcd]
    exact Finset.one_lt_card.mpr ⟨b, hb, d, hd, hbd⟩
  · rintro ⟨a, c, hac, hcard⟩
    rcases Finset.one_lt_card.mp hcard with ⟨b, hb, d, hd, hbd⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hd
    rcases hb with ⟨hab, hcb⟩
    rcases hd with ⟨had, hcd⟩
    exact ⟨a, b, c, d, G.ne_of_adj hab, hac, G.ne_of_adj had, (G.ne_of_adj hcb).symm, hbd, G.ne_of_adj hcd, hab, hcb.symm, hcd, had.symm⟩
