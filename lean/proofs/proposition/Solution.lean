import Target

open scoped BigOperators

noncomputable def VegaCounting.indicator (p : Prop) : ℚ := by
  classical
  exact if p then 1 else 0

theorem VegaCounting.sum_indicator {n : ℕ} (p : Fin n → Prop) :
    (∑ u, VegaCounting.indicator (p u)) = ({u | p u}.ncard : ℚ) := by
  classical
  unfold VegaCounting.indicator
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card]
  have he : (Set.toFinite {u | p u}).toFinset = Finset.univ.filter p := by
    ext u
    simp
  rw [he]

-- Count the three adjacencies and the missed vertices of the other border colors.
theorem VegaCounting.border_count {i : ℕ} (dY dR : Bool) (c : VegaColor) (v w : VegaVertex i)
    (hv : VegaAllowed dY dR v) (hw : VegaAllowed dY dR w)
    (hc : VegaBorderColor v = some c) :
    VegaCounting.indicator (VegaAdj dY dR v w) +
    VegaCounting.indicator (VegaAdj dY dR (.cycleX c) w) +
    VegaCounting.indicator (VegaAdj dY dR (.cycleY c) w) +
    VegaCounting.indicator
      ((VegaBorderColor w).isSome ∧ VegaBorderColor w ≠ some c ∧ ¬ VegaAdj dY dR v w) =
      1 + VegaCounting.indicator (VegaBorderColor w = some c) := by
  classical
  cases v <;> simp only [VegaBorderColor, Option.some.injEq, reduceCtorEq] at hc
  all_goals subst c
  all_goals
    cases w <;> simp [VegaAdj, VegaForward, VegaBorderColor, VegaCounting.indicator, hw, hv] at *
  all_goals
    norm_num [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor, VegaCounting.indicator,
      hw, hv] at *
  all_goals split_ifs <;> norm_num <;> first | omega | solve_by_elim [Eq.symm]


theorem VegaCounting.degree_ge {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hf : VegaBlowup G dY dR f)
    (hd : OneThirdMinimumDegree G) {v : VegaVertex i} (hv : VegaAllowed dY dR v) :
    (n : ℚ) / 3 ≤ VegaDegree dY dR f v := by
  obtain ⟨u, rfl⟩ := hf.2.1 v hv
  have he : G.neighborSet u = {w | VegaAdj dY dR (f u) (f w)} := by
    ext w
    exact hf.2.2 u w
  have hh := hd u
  rw [he] at hh
  have hq : (n : ℚ) < 3 * ({w | VegaAdj dY dR (f u) (f w)}.ncard : ℚ) := by
    exact_mod_cast hh
  unfold VegaDegree
  linarith

-- The neighbors of the two apices partition the vertices outside the borders.
-- The second incidence count uses the formal neighbors of the second apex
-- even when that apex is deleted.
theorem VegaCounting.apex_count {i : ℕ} (dY dR : Bool) (w : VegaVertex i)
    (hw : VegaAllowed dY dR w) :
    VegaCounting.indicator (VegaBorderColor w = some .red) +
    VegaCounting.indicator (VegaBorderColor w = some .blue) +
    VegaCounting.indicator (VegaBorderColor w = some .green) +
    VegaCounting.indicator (VegaAdj dY dR .apexX w) +
    VegaCounting.indicator (VegaAdj false dR .apexY w) = 1 := by
  classical
  cases w with
  | cycleX c | cycleY c =>
    cases c <;> norm_num [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor, VegaCounting.indicator]
  | _ =>
    norm_num [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor, VegaCounting.indicator] at *
    all_goals norm_num [hw]

theorem VegaCounting.x_cycle_count {i : ℕ} (dY dR : Bool) (w : VegaVertex i)
    (hw : VegaAllowed dY dR w) :
    VegaCounting.indicator (VegaAdj dY dR (.cycleX .red) w) +
    VegaCounting.indicator (VegaAdj dY dR (.cycleX .blue) w) +
    VegaCounting.indicator (VegaAdj dY dR (.cycleX .green) w) =
    VegaCounting.indicator (VegaBorderColor w = some .red) +
    VegaCounting.indicator (VegaBorderColor w = some .blue) +
    VegaCounting.indicator (VegaBorderColor w = some .green) +
    (VegaCounting.indicator (VegaAdj false dR .apexY w) +
      VegaCounting.indicator (VegaAdj false dR .apexY w)) +
    VegaCounting.indicator (w = .apexX) := by
  classical
  cases w with
  | cycleX c | cycleY c =>
    cases c <;> norm_num [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor, VegaCounting.indicator]
  | _ =>
    norm_num [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor, VegaCounting.indicator] at *
    all_goals first | (norm_num [hw]; done) | grind

theorem VegaCounting.total_bound {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hf : VegaBlowup G dY dR f)
    (hd : OneThirdMinimumDegree G) :
    let total := (VegaBorderSize f .red : ℚ) + VegaBorderSize f .blue + VegaBorderSize f .green
    total ≤ (n : ℚ) / 3 + VegaClassSize f .apexX ∧
      (dY = false → total ≤ (n : ℚ) / 3) := by
  classical
  have hpartition := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
    (fun u _ => VegaCounting.apex_count dY dR (f u) (hf.1 u))
  have hcycle := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
    (fun u _ => VegaCounting.x_cycle_count dY dR (f u) (hf.1 u))
  simp only [Finset.sum_add_distrib, VegaCounting.sum_indicator, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hpartition hcycle
  change _ + (VegaDegree dY dR f .apexX : ℚ) + (VegaDegree false dR f .apexY : ℚ) = _ at hpartition
  have hx := VegaCounting.degree_ge hf hd (v := .apexX) trivial
  have hr := VegaCounting.degree_ge hf hd (v := .cycleX .red) trivial
  have hb := VegaCounting.degree_ge hf hd (v := .cycleX .blue) trivial
  have hg := VegaCounting.degree_ge hf hd (v := .cycleX .green) trivial
  constructor
  · unfold VegaBorderSize VegaClassSize VegaDegree at *
    linarith
  · intro hy
    subst dY
    have hy' := VegaCounting.degree_ge hf hd (v := .apexY) rfl
    unfold VegaBorderSize VegaDegree at *
    linarith

theorem VegaCounting.cycle_comparison {i : ℕ} (dY dR : Bool) (c : VegaColor)
    (hc : c ≠ .green) (w : VegaVertex i) (hw : VegaAllowed dY dR w) :
    (VegaCounting.indicator (VegaAdj dY dR (.cycleY c) w) +
        VegaCounting.indicator (w = .cycleX c) +
        VegaCounting.indicator (VegaBorderColor w = some .green) =
      VegaCounting.indicator (VegaAdj dY dR (.cycleY .green) w) +
        VegaCounting.indicator (w = .cycleX .green) +
        VegaCounting.indicator (VegaBorderColor w = some c)) ∧
    (VegaCounting.indicator (VegaAdj dY dR (.cycleX c) w) +
        VegaCounting.indicator (w = .cycleY c) +
        VegaCounting.indicator (VegaBorderColor w = some .green) =
      VegaCounting.indicator (VegaAdj dY dR (.cycleX .green) w) +
        VegaCounting.indicator (w = .cycleY .green) +
        VegaCounting.indicator (VegaBorderColor w = some c)) := by
  classical
  cases c <;> try contradiction
  all_goals
    cases w with
    | cycleX c | cycleY c =>
      cases c <;> norm_num [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor, VegaCounting.indicator]
    | _ =>
      norm_num [VegaAdj, VegaAllowed, VegaForward, VegaBorderColor, VegaCounting.indicator] at *
      all_goals first | (norm_num [hw]; done) | grind

theorem VegaCounting.missed_green {i : ℕ} (hi : 2 ≤ i) (dY dR : Bool) (c : VegaColor)
    (hc : c = .blue ∨ (c = .red ∧ dR = false)) :
    ∃ v : VegaVertex i, VegaAllowed dY dR v ∧ VegaBorderColor v = some c ∧
      ∀ w : VegaVertex i, VegaAllowed dY dR w →
        (((VegaBorderColor w).isSome ∧ VegaBorderColor w ≠ some c ∧ ¬ VegaAdj dY dR v w) ↔
          VegaBorderColor w = some .green) := by
  rcases hc with rfl | ⟨rfl, rfl⟩
  · let j : Fin i := ⟨i - 1, by omega⟩
    refine ⟨.blue j, trivial, rfl, ?_⟩
    intro w hw
    cases w <;> simp [VegaAdj, VegaForward, VegaAllowed, VegaBorderColor, j] at *
    · exact ⟨hw, by omega⟩
    · omega
  · let j : Fin i := ⟨0, by omega⟩
    refine ⟨.red j, by simp [VegaAllowed], rfl, ?_⟩
    intro w hw
    cases w <;> simp [VegaAdj, VegaForward, VegaAllowed, VegaBorderColor, j] at *

theorem VegaCounting.color_order {n i : ℕ} {G : SimpleGraph (Fin n)} {dY dR : Bool}
    {f : Fin n → VegaVertex i} (hi : 2 ≤ i) (hf : VegaBlowup G dY dR f)
    (hd : OneThirdMinimumDegree G) (c : VegaColor)
    (hc : c = .blue ∨ (c = .red ∧ dR = false)) :
    (VegaBorderSize f .green : ℚ) + VegaColorSlack dY dR f c ≤ VegaBorderSize f c ∧
      VegaClassSize f (.cycleX .green) ≤ VegaClassSize f (.cycleX c) ∧
      VegaClassSize f (.cycleY .green) ≤ VegaClassSize f (.cycleY c) := by
  classical
  have hcg : c ≠ .green := by rcases hc with rfl | ⟨rfl, _⟩ <;> decide
  obtain ⟨v, hv, hvc, hm⟩ := VegaCounting.missed_green hi dY dR c hc
  have hborder := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
    (fun u _ => VegaCounting.border_count dY dR c v (f u) hv (hf.1 u) hvc)
  simp only [Finset.sum_add_distrib, VegaCounting.sum_indicator,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hborder
  have hset : {u : Fin n | (VegaBorderColor (f u)).isSome ∧
      VegaBorderColor (f u) ≠ some c ∧ ¬ VegaAdj dY dR v (f u)} =
      {u | VegaBorderColor (f u) = some .green} := by
    ext u
    exact hm (f u) (hf.1 u)
  rw [hset] at hborder
  have hX := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
    (fun u _ => (VegaCounting.cycle_comparison dY dR c hcg (f u) (hf.1 u)).1)
  have hY := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
    (fun u _ => (VegaCounting.cycle_comparison dY dR c hcg (f u) (hf.1 u)).2)
  simp only [Finset.sum_add_distrib, VegaCounting.sum_indicator] at hX hY
  have hdv := VegaCounting.degree_ge hf hd hv
  have hdX := VegaCounting.degree_ge hf hd (v := .cycleX c) trivial
  have hdY := VegaCounting.degree_ge hf hd (v := .cycleY c) trivial
  have hgX := VegaCounting.degree_ge hf hd (v := .cycleX .green) trivial
  have hgY := VegaCounting.degree_ge hf hd (v := .cycleY .green) trivial
  unfold VegaColorSlack VegaSlack VegaDegree VegaBorderSize VegaClassSize at *
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · exact_mod_cast (show ({u | f u = .cycleX .green}.ncard : ℚ) ≤
        {u | f u = .cycleX c}.ncard by linarith)
  · exact_mod_cast (show ({u | f u = .cycleY .green}.ncard : ℚ) ≤
        {u | f u = .cycleY c}.ncard by linarith)

theorem wishpool_solution : wishpool_target_prop := by
  intro n G i hi dY dR f hf hd
  have ht := VegaCounting.total_bound hf hd
  push_cast
  refine ⟨?_, ht.2, VegaCounting.color_order hi hf hd .blue (Or.inl rfl), ?_⟩
  · have hnonneg : 0 ≤ (VegaClassSize f .apexY : ℚ) := Nat.cast_nonneg _
    linarith [ht.1]
  · intro hr
    exact VegaCounting.color_order hi hf hd .red (Or.inr ⟨rfl, hr⟩)
