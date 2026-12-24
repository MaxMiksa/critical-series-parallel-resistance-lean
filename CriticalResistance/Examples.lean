import CriticalResistance.BetaRate

/-! Section 7. Examples and the role of the coupling. -/

section
open Filter MeasureTheory Set
open scoped Topology
namespace Critical.Examples
open General Network
noncomputable section

/-- Compact part and comparison at infinity, with no condition on negative inputs. -/
private lemma powerTail {g : ℝ → ℝ} {s : ℝ} (hs : s < -1)
    (hc : ContinuousOn g (Ici 0)) (hb : ∀ x : ℝ, 1 < x → ‖g x‖ ≤ x ^ s) :
    IntegrableOn g (Ici 0) volume := by
  have h₁ : IntegrableOn g (Icc 0 1) volume :=
    (hc.mono Icc_subset_Ici_self).integrableOn_Icc
  have h₂ : IntegrableOn g (Ioi 1) volume := by
    refine (integrableOn_Ioi_rpow_of_lt hs zero_lt_one).mono'
      ((hc.mono (Ioi_subset_Ici_iff.mpr zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hb x hx
  apply (h₁.union h₂).mono_set
  intro x hx
  exact (le_or_gt x 1).imp_left fun h => ⟨hx,h⟩

def algebraic (p d : ℝ) : ℝ := (1 + d) ^ (-p) / p

private lemma algebraic_deriv {p d : ℝ} (hp : 1 < p) (hd : 0 ≤ d) :
    HasDerivAt (algebraic p) (-((1 + d) ^ (-p - 1))) d := by
  have h : HasDerivAt (fun x : ℝ => 1 + x) 1 d := (hasDerivAt_id' d).const_add 1
  have h0 : p ≠ 0 := by linarith
  convert (h.rpow_const (p := -p) (Or.inl (by dsimp; positivity))).div_const p using 1
  dsimp
  field_simp
  ring

private lemma algebraic_cont {p : ℝ} (hp : 1 < p) : ContinuousOn (algebraic p) (Ici 0) :=
  fun _ hd => (algebraic_deriv hp hd).continuousAt.continuousWithinAt

private lemma algebraic_bound {p d : ℝ} (hp : 1 < p) (hd : 1 < d) :
    ‖algebraic p d‖ ≤ d ^ (-p) := by
  have hp0 : 0 < p := by linarith
  have hd0 : 0 < d := by linarith
  unfold algebraic
  rw [Real.norm_of_nonneg (by positivity)]
  exact (div_le_self (by positivity) hp.le).trans
    (Real.rpow_le_rpow_of_nonpos hd0 (by linarith) (by linarith))

theorem algebraic_standing {p : ℝ} (hp : 1 < p) : Standing (algebraic p) where
  nonneg d hd := by
    have : 0 < p := by linarith
    unfold algebraic
    positivity
  anti := by
    intro x hx y _ hxy
    change 0 ≤ x at hx
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) (by linarith)
  lip := by
    intro x y hx hy
    have hb : ∀ d ∈ Ici (0 : ℝ), ‖-((1 + d) ^ (-p - 1))‖ ≤ 1 := by
      intro d hd
      change 0 ≤ d at hd
      rw [norm_neg, Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    simpa [Real.norm_eq_abs] using (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun d hd => (algebraic_deriv hp hd).hasDerivWithinAt) hb
      (show y ∈ Ici (0 : ℝ) from hy) (show x ∈ Ici (0 : ℝ) from hx)
  pos0 := by
    have : 0 < p := by linarith
    unfold algebraic
    positivity
  integrable := powerTail (s := -p) (by linarith) (algebraic_cont hp)
    (fun _ hd => algebraic_bound hp hd)

theorem algebraic_firstMoment {p : ℝ} (hp : 2 < p) : FirstMoment (algebraic p) where
  toStanding := algebraic_standing (by linarith)
  integrable_mul := by
    have h : 1 < p := by linarith
    refine powerTail (s := -p + 1) (by linarith) (continuousOn_id.mul (algebraic_cont h)) ?_
    intro x hx
    have hx0 : 0 < x := by linarith
    rw [norm_mul, Real.norm_of_nonneg hx0.le, Real.rpow_add_one hx0.ne', mul_comm _ x]
    exact mul_le_mul_of_nonneg_left (algebraic_bound h hx) hx0.le

def hipster (d : ℝ) : ℝ := max (1 - d) 0

theorem hipster_standing : Standing hipster where
  nonneg _ _ := le_max_right _ _
  anti := fun _ _ _ _ h => max_le_max (sub_le_sub_left h _) le_rfl
  lip := by
    intro x y _ _
    unfold hipster
    simp only [max_def, abs_le]
    split_ifs <;> constructor <;> linarith [le_abs_self (x-y), neg_le_abs (x-y)]
  pos0 := by norm_num [hipster]
  integrable := by
    refine powerTail (s := -2) (by norm_num) (by unfold hipster; fun_prop) ?_
    intro x hx
    have hx0 : 0 < x := by linarith
    rw [hipster, max_eq_right (by linarith), norm_zero]
    positivity

theorem hipster_firstMoment : FirstMoment hipster where
  toStanding := hipster_standing
  integrable_mul := by
    refine powerTail (s := -2) (by norm_num) (by unfold hipster; fun_prop) ?_
    intro x hx
    have hx0 : 0 < x := by linarith
    rw [hipster, max_eq_right (by linarith), mul_zero, norm_zero]
    positivity

/-! The ordered recursion on integral inputs. -/

lemma hipster_step (b : Bool) (i j : ℤ) :
    nodef hipster b i j =
      if i = j then (i : ℝ) + (if b then 1 else -1)
      else if b then max (i : ℝ) j else min (i : ℝ) j := by
  by_cases h : i = j
  · subst j
    cases b <;> simp [nodef, Sf, Pf, hipster, sub_eq_add_neg]
  have hd : 1 ≤ |(i : ℝ) - j| := by
    have hi : (1 : ℤ) ≤ |i - j| := by
      have := abs_pos.mpr (sub_ne_zero.mpr h)
      omega
    exact_mod_cast hi
  have hz : hipster |(i : ℝ) - j| = 0 := max_eq_right (by linarith)
  cases b <;> simp [h, nodef, Sf, Pf, hz]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma hipster_integer (T : History μ) (n : ℕ) (z : Ω) :
    ∃ i : ℤ, Xf T hipster n z = i := by
  induction n generalizing z with
  | zero => exact ⟨0, by simp [Xf]⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := ih (T.left z)
    obtain ⟨j, hj⟩ := ih (T.right z)
    rw [Xf, hi, hj, hipster_step]
    refine ⟨if i = j then i + (if T.label z then 1 else -1)
      else if T.label z then max i j else min i j, ?_⟩
    split_ifs <;> simp

/-- Rational CDF brackets suffice; atoms at finite depths are allowed. -/
lemma beta_brackets {H : ℕ → ℝ → ℝ} (mono : ∀ n, Monotone (H n))
    (marginal : ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun n => H n q) atTop (𝓝 (L q)))
    {x : ℕ → ℝ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hr : Tendsto (fun n => H n (x n)) atTop (𝓝 u)) :
    Tendsto x atTop (𝓝 (invL u)) := by
  obtain ⟨hx, eq⟩ := invL_spec (Ioo_subset_Icc_self hu)
  have left : 0 < invL u := by
    refine hx.1.lt_of_ne ?_
    intro e
    rw [← e, L_zero] at eq
    exact hu.1.ne eq
  have right : invL u < 1 := by
    refine hx.2.lt_of_ne ?_
    intro e
    rw [e, L_one] at eq
    exact hu.2.ne eq.symm
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨q,hq,h⟩ := exists_rat_btwn (max_lt ha left)
    obtain ⟨aq,qp⟩ := max_lt_iff.mp hq
    have qi : (q:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨qp,h.trans right⟩
    have gap : L q < u := (strictL (Ioo_subset_Icc_self qi) hx h).trans_eq eq
    filter_upwards [(marginal q qi).eventually_lt hr gap] with n hn
    exact aq.trans (lt_of_not_ge fun bad => not_le.mpr hn (mono n bad))
  · intro b hb
    obtain ⟨q,h,hq⟩ := exists_rat_btwn (lt_min hb right)
    obtain ⟨qb,q1⟩ := lt_min_iff.mp hq
    have qi : (q:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨left.trans h,q1⟩
    have gap : u < L q := eq.symm.trans_lt (strictL hx (Ioo_subset_Icc_self qi) h)
    filter_upwards [hr.eventually_lt (marginal q qi) gap] with n hn
    exact lt_trans (lt_of_not_ge fun bad => not_le.mpr hn (mono n bad)) qb

def hipsterScale (n : ℕ) : ℝ := (36 * (n : ℝ)) ^ (1 / 3 : ℝ)

def orderedY (T : History μ) (n : ℕ) (z : Ω) : ℝ :=
  1 / 2 + Xf T hipster n z / hipsterScale n

def orderedCDF (T : History μ) (n : ℕ) (s : ℝ) : ℝ :=
  μ.real {z | orderedY T n z ≤ s}

lemma ordered_rank_identity (T : History μ) {n : ℕ} (hn : 0 < n) (z : Ω) :
    orderedCDF T n (orderedY T n z) = Ff T hipster n (Xf T hipster n z) := by
  have hp : 0 < hipsterScale n := by unfold hipsterScale; positivity
  simp only [orderedCDF, orderedY, Ff, add_le_add_iff_left, div_le_div_iff_of_pos_right hp]

variable [IsProbabilityMeasure μ]

theorem ordered_limit (T : History μ)
    (marginal : ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun n => orderedCDF T n q) atTop (𝓝 (L q)))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {z : Ω}
    (rank : Tendsto (fun n => Ff T hipster n (Xf T hipster n z)) atTop (𝓝 u)) :
    Tendsto (fun n => orderedY T n z) atTop (𝓝 (invL u)) := by
  refine beta_brackets (H := orderedCDF T) ?_ marginal hu ?_
  · intro n a b hab
    exact measureReal_mono (fun y (hy : orderedY T n y ≤ a) => hy.trans hab)
  · apply rank.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (ordered_rank_identity T hn z).symm

/-! Qualitative transfer directly from the marginal law. We adapt the
two signed comparisons of Pathwise and the finite iteration of Rank.
Stepping back k levels costs k in the threshold and k in the root value.
Thus a buffer of 2k allows comparison at the final time alone. -/
section Transfer
variable (T : History μ)

private def low (d : Bool) (n : ℕ) (t : ℝ) := {z | sign d (Xf T hipster n z) ≤ t}
private def bad (d : Bool) (n : ℕ) (t q : ℝ) := low T d n t ∩ T.side d q

omit [IsProbabilityMeasure μ] in
private lemma mlow (d n t) : MeasurableSet (low T d n t) := by
  cases d
  · exact measurableSet_le (mXf T hipster hipster_standing n).neg measurable_const
  · exact measurableSet_le (mXf T hipster hipster_standing n) measurable_const

private lemma strongStep (d : Bool) (x y : ℝ) :
    max (sign d x) (sign d y) ≤ sign d (nodef hipster d x y) := by
  have h := hipster_standing.nonneg _ (abs_nonneg (x-y))
  cases d <;> simp only [sign,nodef,Sf,Pf, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, min_def, max_def] <;> split_ifs <;> linarith

private lemma weakStep (d : Bool) (x y : ℝ) :
    min (sign d x) (sign d y) - 1 ≤ sign d (nodef hipster (!d) x y) := by
  have h : hipster |x-y| ≤ 1 := max_le (by linarith [abs_nonneg (x-y)]) zero_le_one
  cases d <;> simp only [sign,nodef,Sf,Pf, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, min_def, max_def] <;> split_ifs <;> linarith

private lemma cover (d n t q) :
    bad T d (n+1) t q ≤ᶠ[ae μ]
      (T.eitherPair d (low T d n t) (bad T d n (t+1) q) ∪
      T.eitherPair (!d) (T.side d q) (bad T d n (t+1) q) : Set Ω) := by
  filter_upwards [T.rootRule] with z hz
  rintro ⟨hx,hu⟩
  change sign d (nodef hipster (T.label z) (Xf T hipster n (T.left z)) (Xf T hipster n (T.right z))) ≤ t at hx
  by_cases h : T.label z = d
  · rw [h] at hx hz
    have a := max_le_iff.mp ((strongStep d _ _).trans hx)
    have b : T.left z ∈ T.side d q ∨ T.right z ∈ T.side d q := by
      cases d <;> simp [History.side,hz] at hu ⊢ <;> exact hu
    left
    rcases b with l|r
    · exact Or.inr ⟨h,⟨a.1.trans (le_add_of_nonneg_right zero_le_one),l⟩,a.2⟩
    · exact Or.inl ⟨h,a.1,⟨a.2.trans (le_add_of_nonneg_right zero_le_one),r⟩⟩
  · have g : T.label z = !d := by cases d <;> cases e : T.label z <;> simp_all
    rw [g] at hx hz
    have a := min_le_iff.mp (sub_le_iff_le_add.mp ((weakStep d _ _).trans hx))
    have b : T.left z ∈ T.side d q ∧ T.right z ∈ T.side d q := by
      cases d <;> simp [History.side,hz] at hu ⊢ <;> exact hu
    right
    rcases a with l|r
    · exact Or.inr ⟨g,⟨l,b.1⟩,b.2⟩
    · exact Or.inl ⟨g,b.1,⟨r,b.2⟩⟩

private theorem comparison (d n t q) :
    μ.real (bad T d (n+1) t q) ≤
      (μ.real (low T d n t) + μ.real (T.side d q)) * μ.real (bad T d n (t+1) q) := by
  have m := (mlow T d n (t+1)).inter (T.mside d q)
  rw [add_mul]
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae (cover T d n t q))).trans
    ((measureReal_union_le ..).trans (add_le_add (T.pairBound d _ _ (mlow T ..) m)
      (T.pairBound (!d) _ _ (T.mside ..) m)))

private lemma finiteSteps (d : Bool) (q ρ : ℝ) (hr : 0 ≤ ρ) (m k : ℕ) (t : ℝ)
    (h : ∀ i : ℕ, m ≤ i → i < m+k → ∀ s, s ≤ t+k*1 →
      μ.real (low T d i s) + μ.real (T.side d q) ≤ ρ) :
    μ.real (bad T d (m+k) t q) ≤ ρ^k := by
  induction k generalizing t with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ k ih =>
    rw [pow_succ']
    apply (comparison T d (m+k) t q).trans
    refine mul_le_mul (h _ (by omega) (by omega) t (le_add_of_nonneg_right
      (mul_nonneg (by positivity) zero_le_one))) (ih (t+1) ?_) measureReal_nonneg hr
    intro i hi hi' s hs
    apply h i hi (by omega) s
    push_cast
    linarith


omit [IsProbabilityMeasure μ] in
private lemma oneLayer (n : ℕ) (z : Ω) :
    |Xf T hipster (n+1) z - Xf T hipster n z| ≤ 1 := by
  induction n generalizing z with
  | zero => cases h : T.label z <;> norm_num [Xf,nodef,h,Sf,Pf,hipster]
  | succ n ih =>
    have a := abs_le.mp (ih (T.left z))
    have b := abs_le.mp (ih (T.right z))
    change |nodef hipster (T.label z) (Xf T hipster (n+1) (T.left z))
      (Xf T hipster (n+1) (T.right z)) - nodef hipster (T.label z)
      (Xf T hipster n (T.left z)) (Xf T hipster n (T.right z))| ≤ 1
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,add_comm,← nodef_shift]
      exact nodef_mono hipster_standing _ (by linarith) (by linarith)
    · rw [sub_le_iff_le_add,add_comm (1 : ℝ),← nodef_shift]
      exact nodef_mono hipster_standing _ (by linarith) (by linarith)

omit [IsProbabilityMeasure μ] in
private lemma drift (d : Bool) (z : Ω) (i j : ℕ) :
    sign d (Xf T hipster (i+j) z) ≤ sign d (Xf T hipster i z) + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := abs_le.mp (oneLayer T (i+j) z)
    rw [← Nat.add_assoc]
    push_cast
    cases d <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;> linarith

private lemma buffered (d : Bool) (n k : ℕ) (hk : k ≤ n) (t q ρ : ℝ)
    (hr : 0 ≤ ρ) (gap : μ.real (low T d n t) + μ.real (T.side d q) ≤ ρ) :
    μ.real (bad T d n (t - 2*k) q) ≤ ρ^k := by
  obtain ⟨m,hn⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm] at hn
  rw [hn]
  apply finiteSteps T d q ρ hr
  intro i hi hi' s hs
  refine le_trans (add_le_add (measureReal_mono (show low T d i s ⊆ low T d n t from ?_)) le_rfl) gap
  intro z hz
  change sign d (Xf T hipster i z) ≤ s at hz
  change sign d (Xf T hipster n z) ≤ t
  have hj : ((n-i : ℕ) : ℝ) ≤ k := by exact_mod_cast (show n-i ≤ k by omega)
  have h := drift T d z i (n-i)
  rw [Nat.add_sub_of_le (by omega : i ≤ n)] at h
  linarith

private def cut (s : ℝ) (n : ℕ) := (s - 1/2) * hipsterScale n - 2 * block n

private lemma rare (d : Bool) (s : ℚ) (q : ℝ)
    (hm : Tendsto (fun n => orderedCDF T n s) atTop (𝓝 (L s)))
    (gap : L s + μ.real (T.side d q) < 1) :
    ∀ᵐ z ∂μ, ∀ᶠ n in atTop, z ∉ bad T d n (cut s n) q := by
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (max_lt gap zero_lt_one)
  obtain ⟨hgap,hpos⟩ := max_lt_iff.mp hρ
  have sm : Summable (fun n => μ.real (bad T d n (cut s n) q)) := by
    apply Summable.of_norm_bounded_eventually_nat _ (stretched hpos.le hρ')
    filter_upwards [hm.eventually (gt_mem_nhds (show L s < ρ - μ.real (T.side d q) by linarith)),
      eventually_gt_atTop (0 : ℕ)] with n hn hn0
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    apply buffered T d n (block n)
      ((Nat.le_self_pow (by decide : 12 ≠ 0) _).trans (blockSpec n).1) _ _ _ hpos.le
    have sym (t : ℝ) : μ.real (low T d n t) = μ.real (low T true n t) := by
      cases d
      · rw [← T.law _ (mlow T true n t)]
        simp [low,sign,Set.preimage,Xf_neg]
      · rfl
    rw [sym]
    have hp : 0 < hipsterScale n := by unfold hipsterScale; positivity
    have he : low T true n (((s : ℝ) - 1/2) * hipsterScale n) =
        {z | orderedY T n z ≤ s} := by
      ext z
      simp only [low, sign, orderedY, mem_setOf_eq, ↓reduceIte, ← le_sub_iff_add_le',
        div_le_iff₀ hp]
    rw [he]
    exact (lt_sub_iff_add_lt.mp hn).le
  apply ae_eventually_not_mem
  have e := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) sm
  simp only [ofReal_measureReal (measure_ne_top μ _)] at e
  rw [← e]
  exact ENNReal.ofReal_ne_top

end Transfer

private lemma buffer_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2 * (block n : ℝ) < ε * hipsterScale n := by
  have ht : Tendsto (fun n => (block n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp blockTop
  filter_upwards [ht.eventually (eventually_gt_atTop (2 / ε)),
    blockTop.eventually (eventually_ge_atTop 1)] with n hn hk
  have h₁ : (1 : ℝ) ≤ block n := by exact_mod_cast hk
  have hb : (block n : ℝ)^2 ≤ hipsterScale n := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by unfold hipsterScale; positivity)
      (by decide : (3 : ℕ) ≠ 0)).mp
    unfold hipsterScale
    rw [← Real.rpow_mul_natCast (by positivity), ← pow_mul]
    norm_num
    have h₁₂ : (block n : ℝ)^12 ≤ n := by exact_mod_cast (blockSpec n).1
    exact (pow_le_pow_right₀ h₁ (by decide : 6 ≤ 12)).trans (by linarith)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hb hε.le)
  have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hn)
    (show 0 < (block n : ℝ) by linarith)
  nlinarith

/-- The sole probabilistic input beyond the history is the weak limit,
in its rational interior CDF form. No joint law across depths is assumed. -/
theorem ordered_from_marginal (T : History μ)
    (marginal : ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun n => orderedCDF T n q) atTop (𝓝 (L q))) :
    ∀ᵐ z ∂μ, Tendsto (fun n => orderedY T n z) atTop (𝓝 (invL (T.U z))) := by
  have allCuts : ∀ᵐ z ∂μ, ∀ (d : Bool) (s q : ℚ), (s : ℝ) ∈ Ioo (0 : ℝ) 1 →
      L s + μ.real (T.side d q) < 1 → ∀ᶠ n in atTop, z ∉ bad T d n (cut s n) q := by
    simp only [ae_all_iff]
    intro d s q hs h
    exact rare T d s q (marginal s hs) h
  filter_upwards [allCuts, uniformInterior T.mU T.uniform] with z hz hu
  obtain ⟨hx, eq⟩ := invL_spec (Ioo_subset_Icc_self hu)
  have left : 0 < invL (T.U z) := by
    refine hx.1.lt_of_ne ?_
    intro e
    rw [← e, L_zero] at eq
    exact hu.1.ne eq
  have right : invL (T.U z) < 1 := by
    refine hx.2.lt_of_ne ?_
    intro e
    rw [e, L_one] at eq
    exact hu.2.ne eq.symm
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨s,h,hx'⟩ := exists_rat_btwn (max_lt ha left)
    obtain ⟨ha',hs⟩ := max_lt_iff.mp h
    have si : (s : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hs,hx'.trans right⟩
    have gap : L s < T.U z := (strictL (Ioo_subset_Icc_self si) hx hx').trans_eq eq
    obtain ⟨q,hq,hzq⟩ := exists_rat_btwn (max_lt gap hu.1)
    obtain ⟨hqs,hq0⟩ := max_lt_iff.mp hq
    have g : L s + μ.real (T.side true q) < 1 := by
      rw [T.sideMass true q ⟨hq0.le,(hzq.trans hu.2).le⟩]
      simp only [↓reduceIte]
      linarith
    filter_upwards [hz true s q si g, buffer_small (sub_pos.mpr ha'),
      eventually_gt_atTop (0 : ℕ)] with n hn hb hn0
    have hp : 0 < hipsterScale n := by unfold hipsterScale; positivity
    have ht : cut s n < Xf T hipster n z := lt_of_not_ge fun h => hn ⟨h,hzq⟩
    unfold cut at ht
    rw [orderedY, ← sub_lt_iff_lt_add', lt_div_iff₀ hp]
    linarith
  · intro b hb
    obtain ⟨s,h,hx'⟩ := exists_rat_btwn (max_lt (show 1-b < 1-invL (T.U z) by linarith)
      (show 0 < 1-invL (T.U z) by linarith))
    obtain ⟨hb',hs⟩ := max_lt_iff.mp h
    have si : (s : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hs,by linarith⟩
    have gap : T.U z < L (1-s) := eq.symm.trans_lt
      (strictL hx ⟨by linarith,by linarith⟩ (by linarith))
    obtain ⟨q,hzq,hq⟩ := exists_rat_btwn (lt_min gap hu.2)
    obtain ⟨hqs,hq1⟩ := lt_min_iff.mp hq
    have g : L s + μ.real (T.side false q) < 1 := by
      rw [T.sideMass false q ⟨(hu.1.trans hzq).le,hq1.le⟩]
      have he : L (1-s) = 1-L s := by unfold L; ring
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    filter_upwards [hz false s q si g, buffer_small (sub_pos.mpr hb'),
      eventually_gt_atTop (0 : ℕ)] with n hn hbuf hn0
    have hp : 0 < hipsterScale n := by unfold hipsterScale; positivity
    have ht : cut s n < -Xf T hipster n z := lt_of_not_ge fun h => hn ⟨h,hzq.le⟩
    unfold cut at ht
    rw [orderedY, ← lt_sub_iff_add_lt', div_lt_iff₀ hp]
    linarith

/-- The rank input is separated from the marginal input, so that the proof
can be used independently of any particular quantitative rank estimate. -/
theorem ordered_ae_limit (T : History μ)
    (marginal : ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun n => orderedCDF T n q) atTop (𝓝 (L q)))
    (rank : ∀ᵐ z ∂μ, Tendsto (fun n => Ff T hipster n (Xf T hipster n z))
      atTop (𝓝 (T.U z))) :
    ∀ᵐ z ∂μ, Tendsto (fun n => orderedY T n z) atTop (𝓝 (invL (T.U z))) := by
  filter_upwards [rank, uniformInterior T.mU T.uniform] with z hz hu
  exact ordered_limit T marginal hu hz

open Canonical

/-- In the canonical history, the resistance side uses the existing tracking
theorem, not an additional rank hypothesis. -/
theorem ordered_coupling {ν : Measure Lab} [IsProbabilityMeasure ν] (law : Fair ν)
    (marginal : ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun n => orderedCDF (model ν law) n q) atTop (𝓝 (L q)))
    (resMarginal : ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun n => closedY ν id n q) atTop (𝓝 (L q))) :
    ∀ᵐ z ∂ν, Tendsto (fun n => Xf (model ν law) hipster n z / hipsterScale n -
      Real.log (minimum n z) / normalizer n) atTop (𝓝 0) := by
  let T := model ν law
  obtain ⟨K,_,track⟩ := T.tracking
  filter_upwards [ordered_from_marginal T marginal, track, uniformInterior T.mU T.uniform]
    with z hz ht hu
  have g (n : ℕ) (x : Lab) : minimum n x = T.R n x := by
    rw [value, original _ law]
  have hr : Tendsto (fun n => closedY ν id n (Y n z)) atTop (𝓝 (T.U z)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (rankError_zero K) (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [ht, eventually_gt_atTop (0 : ℕ)] with n hn hp
    rw [Real.dist_eq, rankIdentity id hp]
    simp only [id_eq, g, History.R, Real.log_exp]
    exact hn
  have hy := rationalBrackets id resMarginal hu hr
  simpa only [orderedY, Y, add_sub_add_left_eq_sub, sub_self] using hz.sub hy

/-- A pointwise function of the labels, independent of the ambient law. -/
def orderedRoot := Xf (model coins fairCoins) hipster

lemma orderedRoot_eq {ν : Measure Lab} [IsProbabilityMeasure ν] (law : Fair ν)
    (n : ℕ) (x : Lab) : orderedRoot n x = Xf (model ν law) hipster n x := by
  unfold orderedRoot
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [Xf, ih]; rfl

/-- The same realization on the original space of arbitrary fair iid labels.
Both marginal hypotheses concern the given space, not a new coupling. -/
theorem ordered_coupling_labels (labels : Ω → Lab) (ml : Measurable labels)
    (iid : ∀ (s : Finset V) (a : Lab),
      μ.real {z | ∀ v ∈ s, labels z v = a v} = (1/2:ℝ)^s.card)
    (marginal : ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun n => μ.real {z | 1/2 + orderedRoot n (labels z) / hipsterScale n ≤ q})
        atTop (𝓝 (L q)))
    (resMarginal : ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun n => closedY μ labels n q) atTop (𝓝 (L q))) :
    ∀ᵐ z ∂μ, Tendsto (fun n => orderedRoot n (labels z) / hipsterScale n -
      Real.log (minimum n (labels z)) / normalizer n) atTop (𝓝 0) := by
  haveI : IsProbabilityMeasure (μ.map labels) := isProbabilityMeasure_map ml.aemeasurable
  have p (A : Set Lab) (ma : MeasurableSet A) :
      (μ.map labels).real A = μ.real (labels ⁻¹' A) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply ml ma]
  have law : Fair (μ.map labels) := fun s a => (p _ (mcyl s a)).trans (iid s a)
  let T := model (μ.map labels) law
  have hm (q : ℚ) (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun n => orderedCDF T n q) atTop (𝓝 (L q)) := by
    apply (marginal q hq).congr
    intro n
    have m : Measurable (orderedY T n) :=
      measurable_const.add ((mXf T hipster hipster_standing n).div_const _)
    simp only [orderedRoot_eq law]
    exact (p _ (measurableSet_le m measurable_const)).symm
  have hr (q : ℚ) (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) :
      Tendsto (fun n => closedY (μ.map labels) id n q) atTop (𝓝 (L q)) := by
    apply (resMarginal q hq).congr
    intro n
    have m : Measurable (Y n) := by
      change Measurable (fun x => Y n x)
      simp only [Y, value, original _ law, History.R, Real.log_exp]
      exact measurable_const.add ((T.mx n).div_const _)
    exact (p _ (measurableSet_le m measurable_const)).symm
  simp only [orderedRoot_eq law]
  exact ae_of_ae_map ml.aemeasurable (ordered_coupling law hm hr)

theorem algebraic_sixth (T : History μ) {p : ℝ} (hp : 1 < p) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      Qf T (algebraic p) n r ≤ C * (n : ℝ) ^ (-(1 / 6 : ℝ)) :=
  concentration_sixth T _ (algebraic_standing hp) r hr

theorem algebraic_two_ninths (T : History μ) {p : ℝ} (hp : 2 < p) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      Qf T (algebraic p) n r ≤ C * (n : ℝ) ^ (-(2 / 9 : ℝ)) :=
  (concentration_two_ninths_and_lower T _ (algebraic_firstMoment hp)).2.1 r hr

theorem hipster_two_ninths (T : History μ) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      Qf T hipster n r ≤ C * (n : ℝ) ^ (-(2 / 9 : ℝ)) :=
  (concentration_two_ninths_and_lower T _ hipster_firstMoment).2.1 r hr

end
end Critical.Examples

end

section
open Filter Set
open scoped Topology

namespace Critical.Examples
open General Sharp
noncomputable section

def fθ (θ d : ℝ) : ℝ := θ * fRes d

variable {θ : ℝ}

private lemma theta_strict (ht : 0 < θ) (ht1 : θ ≤ 1) (y : ℝ) :
    StrictMono (fun x => Sf (fθ θ) x y) := by
  have form (x : ℝ) : Sf (fθ θ) x y =
      θ * Sf fRes x y + (1 - θ) * max x y := by
    unfold Sf fθ
    ring
  intro x z hx
  dsimp only
  rw [form, form]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (fRes_thresholdCond.strict y hx) ht)
    (mul_le_mul_of_nonneg_left (max_le_max hx.le le_rfl) (sub_nonneg.mpr ht1))

/-- The two halves of the zero set are exchanged by swapping the coordinates. -/
private lemma theta_exists (ht : 0 < θ) (u : ℝ) (hu : 0 < u) :
    ∃ v, 0 < v ∧ Sf (fθ θ) (-v) (-u) = 0 := by
  have pos (d : ℝ) (hd : 0 ≤ d) : 0 < fθ θ d :=
    mul_pos ht (fRes_thresholdCond.pos d hd)
  have cont : Continuous (fθ θ) := by
    unfold fθ fRes
    exact continuous_const.mul (Continuous.log
      (continuous_const.add (Real.continuous_exp.comp continuous_neg)) (by intro x; positivity))
  have root (d : ℝ) (hd : 0 ≤ d) :
      Sf (fθ θ) (-(d + fθ θ d)) (-fθ θ d) = 0 := by
    rw [Sf, max_eq_right (by linarith : -(d + fθ θ d) ≤ -fθ θ d),
      show -(d + fθ θ d) - -fθ θ d = -d by ring, abs_neg, abs_of_nonneg hd, neg_add_cancel]
  rcases le_total u (fθ θ 0) with h|h
  · have tend : Tendsto (fun d : ℝ => θ * Real.exp (-d)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul θ
    obtain ⟨D, hD, hDu⟩ := ((eventually_ge_atTop (0 : ℝ)).and (tend.eventually
      (gt_mem_nhds hu))).exists
    obtain ⟨d, hd, rfl⟩ := intermediate_value_Icc' hD cont.continuousOn
      (show u ∈ Icc (fθ θ D) (fθ θ 0) from
        ⟨(mul_le_mul_of_nonneg_left (fRes_le_exp D) ht.le).trans hDu.le, h⟩)
    exact ⟨_, add_pos_of_nonneg_of_pos hd.1 hu, root d hd.1⟩
  · obtain ⟨d, hd, rfl⟩ := intermediate_value_Icc hu.le (continuous_id'.add cont).continuousOn
      (show u ∈ Icc (0 + fθ θ 0) (u + fθ θ u) from
        ⟨by simpa using h, le_add_of_nonneg_right (pos u hu.le).le⟩)
    exact ⟨_, pos d hd.1, (Sf_sym _ _ _).trans (root d hd.1)⟩

/-- Moving both coordinates by the same amount preserves the gap and
identifies the scaled zero set with the resistance zero set. -/
private lemma theta_shift (ht : 0 < θ) (ht1 : θ ≤ 1) {u v : ℝ} (hu : 0 < u)
    (hr : Sf (fθ θ) (-v) (-u) = 0) :
    ∃ t, 0 ≤ t ∧ t ≤ fRes 0 ∧ θ * t = (1 - θ) * min u v ∧ ψRes (u+t) = v+t := by
  let d := |-v - -u|
  have hd : 0 ≤ d := abs_nonneg _
  have hm : max (-v) (-u) = -min u v := by
    rcases le_total u v with h|h
    · rw [min_eq_left h, max_eq_right (neg_le_neg h)]
    · rw [min_eq_right h, max_eq_left (neg_le_neg h)]
  have he : θ * fRes d = min u v := by
    rw [Sf, hm, fθ] at hr
    unfold d
    linarith
  let t := (1 - θ) * fRes d
  have hn : 0 ≤ t := mul_nonneg (sub_nonneg.mpr ht1) (fRes_nonneg _)
  refine ⟨t, hn, ?_, ?_, ?_⟩
  · exact (mul_le_of_le_one_left (fRes_nonneg d) (by linarith : 1 - θ ≤ 1)).trans
      (fRes_firstMoment.anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hd) hd)
  · rw [← he]
    unfold t
    ring
  · have hroot : Sf fRes (-(v+t)) (-(u+t)) = 0 := by
      rw [neg_add, neg_add u, Sf_shift, Sf, hm]
      change -min u v + fRes d + -t = 0
      unfold t
      linarith
    exact neg_injective ((fRes_thresholdCond.strict (-(u+t))).injective
      ((threshold_res.root _ (by linarith : 0 < u+t)).trans hroot.symm))

private lemma theta_threshold (ht : 0 < θ) (ht1 : θ ≤ 1) :
    ∃ ψ, Threshold (fθ θ) ψ := by
  have ex : ∀ u : ℝ, ∃ v : ℝ, 0 < u → 0 < v ∧ Sf (fθ θ) (-v) (-u) = 0 := by
    intro u
    by_cases hu : 0 < u
    · obtain ⟨v, hv⟩ := theta_exists ht u hu
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose ψ hψ using ex
  have anti : AntitoneOn ψ (Ioi 0) := by
    intro x hx y hy hxy
    by_contra! h
    have h₁ := theta_strict ht ht1 (-y) (neg_lt_neg h)
    have h₂ := (theta_strict ht ht1 (-ψ x)).monotone (neg_le_neg hxy)
    dsimp only at h₁ h₂
    rw [Sf_sym _ (-y), Sf_sym _ (-x), (hψ x hx).2] at h₂
    rw [(hψ y hy).2] at h₁
    exact (not_lt_of_ge h₂) h₁
  have shift (x : ℝ) (hx : 0 < x) := theta_shift ht ht1 hx (hψ x hx).2
  refine ⟨ψ, fun x hx => (hψ x hx).1, fun x hx => (hψ x hx).2, ?_, ?_, ?_⟩
  · intro x hx
    apply neg_injective
    apply (theta_strict ht ht1 (-ψ x)).injective
    dsimp only
    rw [(hψ _ (hψ x hx).1).2, Sf_sym _ (-x), (hψ x hx).2]
  · refine ⟨Real.log 6 + fRes 0, ?_⟩
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    change ψ x - ψ (6*x) ≤ _
    change 0 < x at hx
    have hy : 0 < 6*x := by positivity
    obtain ⟨s, hs, _, es, ps⟩ := shift x hx
    obtain ⟨t, ht0, htmax, et, pt⟩ := shift (6*x) hy
    have hmin : min (6*x) (ψ (6*x)) ≤ 6 * min x (ψ x) := by
      rcases le_total x (ψ x) with h|h
      · rw [min_eq_left h]
        exact min_le_left _ _
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans ((anti hx hy (by linarith)).trans
          (by linarith [(hψ x hx).1]))
    have hle : t ≤ 6*s := by
      apply le_of_mul_le_mul_left _ ht
      linarith [mul_le_mul_of_nonneg_left hmin (sub_nonneg.mpr ht1)]
    have hh := (threshold_res.anti fRes_thresholdCond).antitoneOn
      (mem_Ioi.mpr (by linarith : 0 < 6*x+t)) (mem_Ioi.mpr (by linarith : 0 < 6*(x+s)))
      (by linarith)
    linarith [ψRes_jump (by linarith : 0 < x+s)]
  · intro b _
    let E := Real.exp (-(b + fRes 0))
    have he : 0 < E := Real.exp_pos _
    refine ⟨E * θ / (1 + E), by positivity, ?_⟩
    intro x hx y hy
    wlog hxy : x ≤ y generalizing x y
    · rw [abs_sub_comm, abs_sub_comm (ψ x)]
      exact this y hy x hx (le_of_not_ge hxy)
    have hanti := anti hx.1 hy.1 hxy
    obtain ⟨s, hs, hsmax, es, ps⟩ := shift x hx.1
    obtain ⟨t, ht0, htmax, et, pt⟩ := shift y hy.1
    have hmin : min x (ψ x) - min y (ψ y) ≤ ψ x - ψ y := by
      rcases le_total y (ψ y) with h|h
      · rw [min_eq_left h]
        linarith [min_le_left x (ψ x)]
      · rw [min_eq_right h]
        linarith [min_le_right x (ψ x)]
    have hst : θ * (s - t) ≤ (1 - θ) * (ψ x - ψ y) := by
      rw [mul_sub, es, et, ← mul_sub]
      exact mul_le_mul_of_nonneg_left hmin (sub_nonneg.mpr ht1)
    have hx' : x+s ∈ Ioc 0 (b + fRes 0) :=
      ⟨add_pos_of_pos_of_nonneg hx.1 hs, add_le_add hx.2 hsmax⟩
    have hy' : y+t ∈ Ioc 0 (b + fRes 0) :=
      ⟨add_pos_of_pos_of_nonneg hy.1 ht0, add_le_add hy.2 htmax⟩
    have horder : x+s ≤ y+t := by
      by_contra! hh
      have ha := threshold_res.anti fRes_thresholdCond hy'.1 hx'.1 hh
      rw [ps, pt] at ha
      linarith
    have hrev := (threshold_res.anti fRes_thresholdCond).antitoneOn hx'.1 hy'.1 horder
    rw [ps, pt] at hrev
    have hl := ψRes_lower _ _ hx' _ hy'
    rw [ps, pt, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr horder),
      abs_of_nonneg (sub_nonneg.mpr hrev)] at hl
    change E * _ ≤ _ at hl
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hanti),
      div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + E)]
    have hst' : θ * (s - t) ≤ ψ x - ψ y :=
      hst.trans (mul_le_of_le_one_left (sub_nonneg.mpr hanti) (by linarith))
    linarith only [mul_le_mul_of_nonneg_left hl ht.le, hst, mul_le_mul_of_nonneg_left hst' he.le]

/-- Example 1, including the endpoint θ = 1. -/
theorem fθ_thresholdCond (ht : 0 < θ) (ht1 : θ ≤ 1) : ThresholdCond (fθ θ) where
  nonneg d _ := mul_nonneg ht.le (fRes_nonneg d)
  anti := fun _ hx _ hy h =>
    mul_le_mul_of_nonneg_left (fRes_firstMoment.anti hx hy h) ht.le
  lip x y hx hy := by
    rw [fθ, fθ, ← mul_sub, abs_mul, abs_of_pos ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans (fRes_firstMoment.lip x y hx hy)
  pos0 := mul_pos ht fRes_firstMoment.pos0
  integrable := fRes_firstMoment.integrable.const_mul θ
  pos d hd := mul_pos ht (fRes_thresholdCond.pos d hd)
  decreasing := fun _ hx _ hy h =>
    mul_lt_mul_of_pos_left (fRes_thresholdCond.decreasing hx hy h) ht
  increasing := by
    intro x hx y hy h
    have hi := theta_strict ht ht1 0 h
    dsimp only at hi
    rwa [Sf, Sf, max_eq_left (mem_Ici.mp hx), max_eq_left (mem_Ici.mp hy),
      sub_zero, sub_zero, abs_of_nonneg (mem_Ici.mp hx), abs_of_nonneg (mem_Ici.mp hy)] at hi
  decay := ⟨θ, 1, ht, zero_lt_one, Eventually.of_forall fun d => by
    simpa only [neg_one_mul] using mul_le_mul_of_nonneg_left (fRes_le_exp d) ht.le⟩
  threshold := theta_threshold ht ht1

end
end Critical.Examples

end

section
open Filter MeasureTheory Set Asymptotics
open scoped Topology
namespace Critical.Examples
open General Sharp BetaRate Main Canonical Network
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (T : History μ)
  [IsProbabilityMeasure μ]

/-! All the examples use the same tree variable T.U. -/

theorem algebraic_tracking {p : ℝ} (hp : 1 < p) :
    Escape T (algebraic p) ∧ Upper T (algebraic p) (1/6) ∧ Tracking T (algebraic p) (1/6) := by
  obtain ⟨he,hu,ht,_⟩ := (theorem_general T).2.2.2 _ (algebraic_standing hp)
  exact ⟨he,hu,ht⟩

theorem algebraic_tracking_finite {p : ℝ} (hp : 2 < p) :
    Escape T (algebraic p) ∧ Upper T (algebraic p) (2/9) ∧ Tracking T (algebraic p) (2/9) := by
  have hm := algebraic_firstMoment hp
  obtain ⟨he,_,_,h,_⟩ := (theorem_general T).2.2.2 _ hm.toStanding
  exact ⟨he,h hm⟩

theorem hipster_tracking :
    Escape T hipster ∧ Upper T hipster (2/9) ∧ Tracking T hipster (2/9) := by
  obtain ⟨he,_,_,h,_⟩ := (theorem_general T).2.2.2 _ hipster_standing
  exact ⟨he,h hipster_firstMoment⟩

theorem theta_tracking {θ : ℝ} (hθ : 0 < θ) (h₁ : θ ≤ 1) :
    Escape T (fθ θ) ∧ Upper T (fθ θ) (1/3) ∧ Tracking T (fθ θ) (1/3) ∧ Lower T (fθ θ) := by
  have hf := fθ_thresholdCond hθ h₁
  obtain ⟨he,_,_,_,h⟩ := (theorem_general T).2.2.2 _ hf.toStanding
  exact ⟨he,h hf⟩

theorem theta_rate {θ : ℝ} (hθ : 0 < θ) (h₁ : θ ≤ 1)
    {ψ : ℝ → ℝ} (hψ : Threshold (fθ θ) ψ) :
    Kolmogorov T (fθ θ) ψ ∧ PathRate T (fθ θ) ψ :=
  BetaRate.rate T (fθ_thresholdCond hθ h₁) hψ

theorem theta_paths {θ : ℝ} (hθ : 0 < θ) (h₁ : θ ≤ 1) :
    ∃ ψ : ℝ → ℝ, Threshold (fθ θ) ψ ∧ 0 < I ψ ∧
      Kolmogorov T (fθ θ) ψ ∧ PathRate T (fθ θ) ψ := by
  have hf := fθ_thresholdCond hθ h₁
  obtain ⟨ψ,hψ⟩ := hf.threshold
  exact ⟨ψ,hψ,I_pos hf hψ,BetaRate.rate T hf hψ⟩

omit [IsProbabilityMeasure μ] in
/-- Divide the path remainder by its own positive scale. -/
lemma normalized_path {f ψ : ℝ → ℝ} (hI : 0 < I ψ) (hpath : PathRate T f ψ) :
    ∀ᵐ z ∂μ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      |Xf T f n z / a ψ n - (2*invL (T.U z)-1)| ≤ K * rateFactor n := by
  filter_upwards [hpath] with z hz
  obtain ⟨C,hC,h⟩ := hz
  let b := (9*I ψ/2)^(1/3:ℝ)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨C/b,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn₀
  have ha := a_pos hI hn₀
  have e : C * Real.log n / a ψ n = C/b * rateFactor n := by
    rw [div_eq_iff ha.ne', mul_assoc, mul_comm (rateFactor n), scale_factor hI hn₀]
    change C * Real.log n = C/b * (b * Real.log n)
    field_simp
    ring
  rw [← e, show Xf T f n z / a ψ n - (2*invL (T.U z)-1) =
    (Xf T f n z - a ψ n * (2*invL (T.U z)-1)) / a ψ n by field_simp,
    abs_div, abs_of_pos ha]
  exact div_le_div_of_nonneg_right hn ha.le

/-- The exceptional set is allowed to depend on the two fixed parameters.
The two (generally different) normalizers are not interchanged. -/
theorem theta_coupling
    {θ₁ θ₂ : ℝ} (ht₁ : 0 < θ₁) (hu₁ : θ₁ ≤ 1) (ht₂ : 0 < θ₂) (hu₂ : θ₂ ≤ 1)
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : Threshold (fθ θ₁) ψ₁) (hψ₂ : Threshold (fθ θ₂) ψ₂) :
    ∀ᵐ z ∂μ, (fun n => Xf T (fθ θ₁) n z / a ψ₁ n - Xf T (fθ θ₂) n z / a ψ₂ n)
      =O[atTop] rateFactor := by
  have h₁ := fθ_thresholdCond ht₁ hu₁
  have h₂ := fθ_thresholdCond ht₂ hu₂
  filter_upwards [normalized_path T (I_pos h₁ hψ₁) (BetaRate.rate T h₁ hψ₁).2,
    normalized_path T (I_pos h₂ hψ₂) (BetaRate.rate T h₂ hψ₂).2] with z hz₁ hz₂
  obtain ⟨C₁,_,he₁⟩ := hz₁
  obtain ⟨C₂,_,he₂⟩ := hz₂
  refine Asymptotics.IsBigO.of_bound (C₁+C₂) ?_
  filter_upwards [he₁,he₂] with n hn₁ hn₂
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (rateFactor_nn n), add_mul]
  apply le_trans (abs_sub_le _ (2*invL (T.U z)-1) _)
  rw [abs_sub_comm (2*invL (T.U z)-1)]
  exact add_le_add hn₁ hn₂

theorem theta_normalized_limit {θ : ℝ} (hθ : 0 < θ) (h₁ : θ ≤ 1)
    {ψ : ℝ → ℝ} (hψ : Threshold (fθ θ) ψ) :
    ∀ᵐ z ∂μ, Tendsto (fun n => Xf T (fθ θ) n z / a ψ n) atTop
      (𝓝 (2*invL (T.U z)-1)) := by
  have hf := fθ_thresholdCond hθ h₁
  filter_upwards [normalized_path T (I_pos hf hψ) (BetaRate.rate T hf hψ).2] with z hz
  obtain ⟨K,_,he⟩ := hz
  have ht := rateFactor_zero.const_mul K
  rw [mul_zero] at ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  simpa only [Real.dist_eq] using he

theorem theta_pair
    {θ₁ θ₂ : ℝ} (ht₁ : 0 < θ₁) (hu₁ : θ₁ ≤ 1) (ht₂ : 0 < θ₂) (hu₂ : θ₂ ≤ 1) :
    ∃ ψ₁ ψ₂ : ℝ → ℝ, Threshold (fθ θ₁) ψ₁ ∧ Threshold (fθ θ₂) ψ₂ ∧
      ∀ᵐ z ∂μ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
        |Xf T (fθ θ₁) n z / a ψ₁ n - Xf T (fθ θ₂) n z / a ψ₂ n| ≤
          K * ((n : ℝ)^(-(1/3 : ℝ)) * Real.log n) := by
  obtain ⟨ψ₁,hψ₁⟩ := (fθ_thresholdCond ht₁ hu₁).threshold
  obtain ⟨ψ₂,hψ₂⟩ := (fθ_thresholdCond ht₂ hu₂).threshold
  refine ⟨ψ₁,ψ₂,hψ₁,hψ₂,?_⟩
  filter_upwards [theta_coupling T ht₁ hu₁ ht₂ hu₂ hψ₁ hψ₂] with z hz
  obtain ⟨K,hK,he⟩ := hz.exists_pos
  refine ⟨K,hK,?_⟩
  filter_upwards [he.bound] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (rateFactor_nn n)] at hn
  exact hn

omit [IsProbabilityMeasure μ] in
lemma closedY_limit_of_rate (labels : Ω → Lab)
    (hk : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ s,
      |closedY μ labels n s - betaCDF s| ≤ C * rateFactor n)
    (q : ℚ) (hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => closedY μ labels n q) atTop (𝓝 (L q)) := by
  obtain ⟨C,_,he⟩ := hk
  have h := rateFactor_zero.const_mul C
  rw [mul_zero] at h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [he] with n hn
  simpa only [Real.dist_eq, betaCDF, min_eq_right hq.2.le, max_eq_right hq.1.le] using hn q

/-- No independent resistance marginal input is needed: the graph
Kolmogorov estimate supplies the rational brackets. -/
theorem hipster_resistance_coupling (labels : Ω → Lab) (ml : Measurable labels)
    (iid : ∀ (s : Finset V) (a : Lab),
      μ.real {z | ∀ v ∈ s, labels z v = a v} = (1/2:ℝ)^s.card)
    (marginal : ∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun n => μ.real {z | 1/2 + orderedRoot n (labels z) / hipsterScale n ≤ q})
        atTop (𝓝 (L q))) :
    ∀ᵐ z ∂μ, Tendsto (fun n => orderedRoot n (labels z) / hipsterScale n -
      Real.log (minimum n (labels z)) / normalizer n) atTop (𝓝 0) :=
  by
    obtain ⟨_,_,_,_,_,_,_,_,_,hk,_⟩ := theorem_main labels ml iid
    exact ordered_coupling_labels labels ml iid marginal (closedY_limit_of_rate labels hk)

end
end Critical.Examples

end

section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace Critical.Examples.Preferred
open Canonical Network
noncomputable section

/-- First bit: preferred child. Second bit: sign used only at a tie. -/
abbrev Tree := V → Bool × Bool

def view (v : V) (x : Tree) : Tree := fun w => x (v ++ w)

def step (b : Bool × Bool) (l r : ℝ) : ℝ :=
  (if b.1 then r else l) + if l = r then (if b.2 then 1 else -1) else 0

def root : ℕ → Tree → ℝ
  | 0, _ => 0
  | n+1, x => step (x []) (root n (view [false] x)) (root n (view [true] x))

def scaled (n : ℕ) (x : Tree) := 1/2 + root n x / hipsterScale n

def path : ℕ → Tree → V
  | 0, _ => []
  | m+1, x => (x []).1 :: path m (view [(x []).1] x)

lemma path_length (m : ℕ) (x : Tree) : (path m x).length = m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [path, ih]

lemma root_lower (m k : ℕ) (x : Tree) :
    root k (view (path m x) x) - m ≤ root (k+m) x := by
  induction m generalizing x with
  | zero => simp [path, show view [] x = x from rfl]
  | succ m ih =>
    have h := ih (view [(x []).1] x)
    have he : view (path (m+1) x) x =
        view (path m (view [(x []).1] x)) (view [(x []).1] x) := rfl
    rw [he, ← Nat.add_assoc, root]
    push_cast
    unfold step
    cases e : (x []).1 <;> rw [e] at h <;> simp only [e, Bool.false_eq_true, ↓reduceIte] at * <;>
      split_ifs <;> linarith

def levels : ℕ → Finset V
  | 0 => ∅
  | n+1 => insert [] ((levels n).image (List.cons false) ∪
      (levels n).image (List.cons true))

lemma mem_levels (n : ℕ) (v : V) : v ∈ levels n ↔ v.length < n := by
  induction n generalizing v with
  | zero => simp [levels]
  | succ n ih =>
    cases v with
    | nil => simp [levels]
    | cons b v => cases b <;> simp [levels, ih]

lemma prefix_eq (n : ℕ) {x y : Tree} (h : ∀ v ∈ levels n, x v = y v) :
    root n x = root n y ∧ path n x = path n y := by
  induction n generalizing x y with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have e := h [] (by simp [levels])
    have he (b : Bool) : root n (view [b] x) = root n (view [b] y) ∧
        path n (view [b] x) = path n (view [b] y) := by
      apply ih
      intro v hv
      exact h (b::v) (by simpa [mem_levels] using (mem_levels n v).mp hv)
    rw [root, root, path, path, e, (he false).1, (he true).1, (he (y []).1).2]
    exact ⟨rfl,rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (labels : Ω → Tree)

/-- The finite cylinder law for two independent fair bits at every vertex. -/
def FairBits (μ : Measure Ω) (labels : Ω → Tree) : Prop :=
  ∀ (s : Finset V) (a : Tree), μ.real {z | ∀ v ∈ s, labels z v = a v} = (1/4:ℝ)^s.card

abbrev Pattern (s : Finset V) := ↥s → Bool × Bool

def fill {s : Finset V} (a : Pattern s) : Tree :=
  fun v => if h : v ∈ s then a ⟨v,h⟩ else (false,false)

def cell (s : Finset V) (a : Pattern s) := {z | ∀ v ∈ s, labels z v = fill a v}

lemma mcell (ml : Measurable labels) (s : Finset V) (a : Pattern s) :
    MeasurableSet (cell labels s a) := by
  simp only [cell,setOf_forall]
  exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
    ((measurable_pi_apply v).comp ml) (measurableSet_singleton (fill a v))

omit [MeasurableSpace Ω] in
lemma cells_unique (s : Finset V) (z : Ω) :
    ∃! a : Pattern s, a ∈ Finset.univ ∧ z ∈ cell labels s a := by
  refine ⟨fun v => labels z v, ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · intro v hv
    simp [fill,hv]
  intro a ha
  funext v
  simpa [fill,v.property] using (ha.2 v v.property).symm

lemma mview (v : V) : Measurable (view v) :=
  measurable_pi_iff.mpr fun w => measurable_pi_apply (v ++ w)

lemma mroot (n : ℕ) : Measurable (root n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have l := ih.comp (mview [false])
    have r := ih.comp (mview [true])
    have e : Measurable (fun x : Tree => x []) := measurable_pi_apply _
    simp only [show root (n+1) = fun x => step (x []) (root n (view [false] x))
      (root n (view [true] x)) from rfl, step]
    exact (Measurable.ite (e.fst (measurableSet_singleton true)) r l).add
      (Measurable.ite (measurableSet_eq_fun l r)
        (Measurable.ite (e.snd (measurableSet_singleton true))
          measurable_const measurable_const) measurable_const)

lemma mscaled (n : ℕ) : Measurable (scaled n) :=
  measurable_const.add ((mroot n).div_const _)

omit [IsProbabilityMeasure μ] in
/-- A subtree cylinder disjoint from the prefix has the original cylinder
probability even after specifying the whole prefix. -/
lemma cylinder_split (iid : FairBits μ labels) (m : ℕ) (a : Pattern (levels m))
    (v : V) (hv : v.length = m) (s : Finset V) (b : Pattern s) :
    μ.real (cell (view v ∘ labels) s b ∩ cell labels (levels m) a) =
      μ.real (cell labels s b) * μ.real (cell labels (levels m) a) := by
  let f : V → V := fun w => v ++ w
  let c : Tree := fun w => if w.length < m then fill a w else fill b (w.drop m)
  have e : cell (view v ∘ labels) s b ∩ cell labels (levels m) a =
      {z | ∀ w ∈ s.image f ∪ levels m, labels z w = c w} := by
    ext z
    constructor
    · rintro ⟨h,k⟩ w hw
      rcases Finset.mem_union.mp hw with h'|h'
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h'
        have he : (v ++ u).drop m = u := by rw [← hv]; simp
        change labels z (v ++ u) = _
        simpa [c, f, he, List.length_append, hv, view, Function.comp_def] using h u hu
      · simpa [c,(mem_levels m w).mp h'] using k w h'
    · intro h
      constructor
      · intro u hu
        have he : (v ++ u).drop m = u := by rw [← hv]; simp
        have h' := h (f u) (Finset.mem_union_left _ (Finset.mem_image_of_mem f hu))
        simpa [c,f,he,List.length_append,hv,view,Function.comp_def] using h'
      · intro w hw
        simpa [c,(mem_levels m w).mp hw] using h w (Finset.mem_union_right _ hw)
  have dj : Disjoint (s.image f) (levels m) := by
    rw [Finset.disjoint_left]
    intro w hw
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hw
    simp [mem_levels,f,hv]
  have inj : Function.Injective f := fun _ _ h => List.append_cancel_left h
  rw [e, iid, Finset.card_union_of_disjoint dj, Finset.card_image_of_injective _ inj, pow_add]
  unfold cell
  rw [iid, iid]

lemma scale_cube (k : ℕ) : hipsterScale k ^ 3 = 36 * (k : ℝ) := by
  unfold hipsterScale
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-! Equality of the one-time laws. For each fixed depth we permute
the pairs of bits from the leaves upwards. This permutation depends on
the depth and therefore does not identify the two stochastic processes. -/

def first (x : Tree) : Lab := fun v => (x v).1

def ordered (n : ℕ) (x : Tree) := orderedRoot n (first x)

lemma ordered_succ (n : ℕ) (x : Tree) :
    ordered (n+1) x = General.nodef hipster (x []).1
      (ordered n (view [false] x)) (ordered n (view [true] x)) := rfl

lemma ordered_prefix (n : ℕ) {x y : Tree} (h : ∀ v ∈ levels n, x v = y v) :
    ordered n x = ordered n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have he (b : Bool) : ordered n (view [b] x) = ordered n (view [b] y) := by
      apply ih
      intro v hv
      exact h (b::v) (by simpa [mem_levels] using (mem_levels n v).mp hv)
    rw [ordered_succ, ordered_succ, h [] (by simp [levels]), he false, he true]

def recode (l r : ℝ) (b : Bool × Bool) : Bool × Bool :=
  if l = r then (b.2, b.1) else if l < r then b else (!b.1, b.2)

lemma recode_injective (l r : ℝ) : Function.Injective (recode l r) := by
  intro a b h
  unfold recode at h
  split_ifs at h <;> simp [Prod.ext_iff] at h ⊢ <;> tauto

lemma recode_step (b : Bool × Bool) (i j : ℤ) :
    step (recode i j b) i j = General.nodef hipster b.1 i j := by
  rw [hipster_step]
  rcases lt_trichotomy i j with h|h|h
  · have h' : (i : ℝ) < j := by exact_mod_cast h
    simp [step,recode,h.ne,h'.ne,h',max_eq_right h'.le,min_eq_left h'.le]
  · subst j
    simp [step,recode]
  · have h' : (j : ℝ) < i := by exact_mod_cast h
    cases e : b.1 <;>
      simp [step,recode,h.ne',h'.ne',not_lt.mpr h'.le,max_eq_left h'.le,min_eq_right h'.le,e]

def encode : ℕ → Tree → Tree
  | 0, x => x
  | n+1, x => fun
    | [] => recode (ordered n (view [false] x)) (ordered n (view [true] x)) (x [])
    | b::v => encode n (view [b] x) v

lemma encode_root (n : ℕ) (x : Tree) : root n (encode n x) = ordered n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have e (b : Bool) : view [b] (encode (n+1) x) = encode n (view [b] x) := rfl
    rw [root,e,e,ih,ih,ordered_succ]
    have hi (b : Bool) : ∃ i : ℤ, ordered n (view [b] x) = i :=
      hipster_integer (model coins fairCoins) n (first (view [b] x))
    obtain ⟨i,hi'⟩ := hi false
    obtain ⟨j,hj'⟩ := hi true
    rw [encode,hi',hj']
    exact recode_step _ _ _

lemma encode_inj (n : ℕ) {x y : Tree}
    (h : ∀ v ∈ levels n, encode n x v = encode n y v) :
    ∀ v ∈ levels n, x v = y v := by
  induction n generalizing x y with
  | zero => simp [levels]
  | succ n ih =>
    have he (b : Bool) : ∀ v ∈ levels n, view [b] x v = view [b] y v := by
      apply ih
      intro v hv
      exact h (b::v) (by simpa [mem_levels] using (mem_levels n v).mp hv)
    intro v hv
    cases v with
    | nil =>
      have h₀ := h [] hv
      simp only [encode, ordered_prefix n (he false), ordered_prefix n (he true)] at h₀
      exact recode_injective _ _ h₀
    | cons b w => exact he b w (by simpa [mem_levels] using hv)

def permute (n : ℕ) (a : Pattern (levels n)) : Pattern (levels n) :=
  fun v => encode n (fill a) v

lemma permute_inj (n : ℕ) : Function.Injective (permute n) := by
  intro a b h
  have he : ∀ v ∈ levels n, fill a v = fill b v :=
    encode_inj n fun v hv => congrFun h ⟨v,hv⟩
  funext v
  simpa [fill,v.property] using he v v.property

lemma permute_value (n : ℕ) (a : Pattern (levels n)) :
    root n (fill (permute n a)) = ordered n (fill a) := by
  rw [← encode_root]
  apply (prefix_eq n _).1
  intro v hv
  simp [fill, hv, permute]

lemma mfirst : Measurable first :=
  measurable_pi_iff.mpr fun v => (measurable_pi_apply v).fst

lemma pattern_law (ml : Measurable labels) (iid : FairBits μ labels)
    (s : Finset V) (A : Set Tree) [DecidablePred (· ∈ A)] (ma : MeasurableSet A)
    (dep : ∀ x y : Tree, (∀ v ∈ s, x v = y v) → (x ∈ A ↔ y ∈ A)) :
    μ.real (labels ⁻¹' A) = ∑ a : Pattern s, if fill a ∈ A then (1/4:ℝ)^s.card else 0 := by
  rw [History.partition Finset.univ _ (mcell labels ml s) (cells_unique _ _) _ (ml ma)]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with h
  · have sub : cell labels s a ⊆ labels ⁻¹' A := fun z hz => (dep _ _ hz).mpr h
    rw [inter_eq_left.mpr sub]
    exact iid _ _
  · have hd : Disjoint (cell labels s a) (labels ⁻¹' A) :=
      Set.disjoint_left.mpr fun z hz e => h ((dep _ _ hz).mp e)
    rw [hd.inter_eq, measureReal_empty]

theorem same_law (ml : Measurable labels) (iid : FairBits μ labels)
    (n : ℕ) (A : Set ℝ) (ma : MeasurableSet A) :
    μ.real {z | root n (labels z) ∈ A} = μ.real {z | ordered n (labels z) ∈ A} := by
  classical
  have mo : Measurable (ordered n) :=
    (General.mXf (model coins fairCoins) hipster hipster_standing n).comp mfirst
  have p := pattern_law labels ml iid (levels n) (root n ⁻¹' A) ((mroot n) ma)
    (fun x y h => by simp only [mem_preimage, (prefix_eq n h).1])
  have q := pattern_law labels ml iid (levels n) (ordered n ⁻¹' A) (mo ma)
    (fun x y h => by simp only [mem_preimage, ordered_prefix n h])
  refine p.trans (Eq.trans ?_ q.symm)
  let e := Equiv.ofBijective (permute n)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨permute_inj n,rfl⟩)
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro a _
  have he : root n (fill (e a)) = ordered n (fill a) := permute_value n a
  simp only [mem_preimage, he]

/-- The preference bits themselves have the finite fair cylinder law
required by the ordered realization. -/
theorem first_fair (ml : Measurable labels) (iid : FairBits μ labels)
    (s : Finset V) (a : Lab) :
    μ.real {z | ∀ v ∈ s, first (labels z) v = a v} = (1/2:ℝ)^s.card := by
  classical
  let pair : (↥s → Bool) → Tree := fun b v => (a v, if h : v ∈ s then b ⟨v,h⟩ else false)
  let C : (↥s → Bool) → Set Ω := fun b => {z | ∀ v ∈ s, labels z v = pair b v}
  have mc (b) : MeasurableSet (C b) := by
    simp only [C,setOf_forall]
    exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
      ((measurable_pi_apply v).comp ml) (measurableSet_singleton _)
  have dj : Pairwise (Function.onFun Disjoint C) := by
    intro b c h
    apply Set.disjoint_left.mpr
    intro z hb hc
    apply h
    funext v
    have he := congrArg Prod.snd ((hb v v.property).symm.trans (hc v v.property))
    simpa [pair,v.property] using he
  have he : {z | ∀ v ∈ s, first (labels z) v = a v} = ⋃ b, C b := by
    ext z
    constructor
    · intro hz
      refine mem_iUnion.mpr ⟨fun v => (labels z v).2, ?_⟩
      intro v hv
      exact Prod.ext (hz v hv) (by simp [pair,hv])
    · intro hz
      obtain ⟨b,hb⟩ := mem_iUnion.mp hz
      intro v hv
      exact congrArg Prod.fst (hb v hv)
  rw [he,measureReal_iUnion_fintype dj mc]
  have hc (b) : μ.real (C b) = (1/4:ℝ)^s.card := iid s (pair b)
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num

end
end Critical.Examples.Preferred

end

section
/-! Macroscopic anti-concentration for the ordered Hipster, without a
marginal limit. We keep the window fixed while summing the three-sample gain. -/
open Filter MeasureTheory Set
open scoped Topology

namespace Critical.Examples
open Critical.General
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (T : History μ) [IsProbabilityMeasure μ]

/-- The cells have width 1/3. The two endpoint cells are counted even
when the window endpoints do not lie on the cell grid. -/
private lemma macro_cover (n : ℕ) {r : ℝ} (hr : 1 ≤ r) (t : ℝ) :
    ∃ S : Finset ℤ, (S.card : ℝ) ≤ 5*r ∧
      μ.real (winF T hipster r n t) ≤ ∑ i ∈ S, cellProb T hipster n i := by
  let a := ⌈3*(t-r)⌉ - 1
  let b := ⌈3*t⌉ - 1
  let S := Finset.Icc a b
  have hab : a ≤ b := sub_le_sub_right (Int.ceil_le_ceil (by linarith : 3*(t-r) ≤ 3*t)) 1
  refine ⟨S,?_,?_⟩
  · have he : (S.card : ℝ) = (b : ℝ) + 1 - a := by
      rw [show S = Finset.Icc a b from rfl, Int.card_Icc,
        ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      rfl
    rw [he]
    unfold a b
    push_cast
    linarith [Int.ceil_lt_add_one (3*t), Int.le_ceil (3*(t-r))]
  · let W := fun i : ℤ => winF T hipster (wf hipster) n (((i+1 : ℤ) : ℝ) * wf hipster)
    have hsub : winF T hipster r n t ⊆ ⋃ i ∈ S, W i := by
      intro z hz
      obtain ⟨hl,hu⟩ := hz
      let y := Xf T hipster n z
      have h₁ : 3*(t-r) ≤ 3*y := by dsimp [y]; linarith
      have h₂ : 3*y ≤ 3*t := by dsimp [y]; linarith
      refine mem_iUnion₂.mpr ⟨⌈3*y⌉-1, Finset.mem_Icc.mpr
        ⟨sub_le_sub_right (Int.ceil_le_ceil h₁) 1,
         sub_le_sub_right (Int.ceil_le_ceil h₂) 1⟩, ?_⟩
      change (((⌈3*y⌉-1+1 : ℤ) : ℝ) * wf hipster) - wf hipster < y ∧
        y ≤ ((⌈3*y⌉-1+1 : ℤ) : ℝ) * wf hipster
      rw [sub_add_cancel, show wf hipster = 1/3 by norm_num [wf, hipster]]
      constructor <;> linarith [Int.ceil_lt_add_one (3*y), Int.le_ceil (3*y)]
    exact (measureReal_mono hsub).trans (measureReal_biUnion_finset_le S W)

/-- A tangent minorant of the cube replaces two applications of Cauchy-Schwarz. -/
private lemma macro_cube (S : Finset ℤ) (p : ℤ → ℝ) (hp : ∀ i, 0 ≤ p i)
    {r : ℝ} (hr : 1 ≤ r) (hc : (S.card : ℝ) ≤ 5*r)
    (hm : 1/2 < ∑ i ∈ S, p i) :
    1 ≤ (20*r)^2 * ∑ i ∈ S, (p i)^3 := by
  have hb : 0 < 20*r := by linarith
  have h (i : ℤ) : 3 * p i ≤ 2/(20*r) + (20*r)^2 * (p i)^3 := by
    have ht := mul_nonneg (sq_nonneg (20*r*p i - 1))
      (show 0 ≤ 20*r*p i + 2 by have := hp i; positivity)
    apply le_of_mul_le_mul_left _ hb
    rw [mul_add, mul_div_cancel₀ _ hb.ne']
    linarith only [ht]
  have hs := Finset.sum_le_sum (s := S) (fun i _ => h i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum] at hs
  have hc' : (S.card : ℝ) * (2/(20*r)) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ hb]
    linarith
  linarith

private lemma macro_gain {r : ℝ} (hr : 1 ≤ r) (n : ℕ)
    (hq : 1/2 < Qf T hipster n r) :
    (n : ℝ) * deltaF hipster ≤ (20*r)^2 * DF T hipster n := by
  induction n with
  | zero => simp [DF_zero]
  | succ n ih =>
    have hq' := hq.trans_le (QstepF T hipster hipster_standing r (by linarith) n)
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := exists_lt_of_lt_csSup (range_nonempty _) hq'
    obtain ⟨S,hc,hs⟩ := macro_cover T n hr t
    have h₁ := macro_cube S (cellProb T hipster n) (fun _ => measureReal_nonneg)
      hr hc (ht.trans_le hs)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (deltaF_pos hipster_standing).le
    have h₃ := mul_le_mul_of_nonneg_left (stepDF_cells T hipster hipster_standing n S)
      (sq_nonneg (20*r))
    push_cast
    linarith only [ih hq',h₂,h₃]

private lemma macro_distance :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, DF T hipster n ≤ C * hipsterScale n := by
  obtain ⟨C,hC,hv⟩ := (concentration_two_ninths_and_lower T hipster hipster_firstMoment).1
  refine ⟨Real.sqrt (2*C), by positivity, ?_⟩
  intro n
  have hscale : (n : ℝ) ^ (2/3 : ℝ) ≤ (hipsterScale n)^2 := by
    rw [hipsterScale, ← Real.rpow_mul_natCast (by positivity),
      show (1/3 : ℝ) * ↑(2:ℕ) = 2/3 by norm_num]
    exact Real.rpow_le_rpow (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by norm_num)
  have hsq : (DF T hipster n)^2 ≤ (Real.sqrt (2*C) * hipsterScale n)^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h := mul_le_mul_of_nonneg_left hscale hC.le
    linarith only [h, hv n, DF_sq_le_two_VF T hipster hipster_standing n]
  exact (pow_le_pow_iff_left₀ (DF_nonneg T hipster n)
    (by unfold hipsterScale; positivity) (by decide : (2 : ℕ) ≠ 0)).mp hsq

private lemma macro_scale_cube (n : ℕ) : (hipsterScale n)^3 = 36 * (n : ℝ) := by
  rw [hipsterScale, ← Real.rpow_mul_natCast (by positivity),
    show (1/3 : ℝ) * ↑(3:ℕ) = 1 by norm_num, Real.rpow_one]

/-- At a sufficiently small fixed fraction of the macroscopic scale, no
window can capture more than half the mass, without any weak limit input. -/
theorem hipster_macro :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, Qf T hipster n (4*δ*hipsterScale n) ≤ 1/2 := by
  obtain ⟨C,hC,hd⟩ := macro_distance T
  have hp := deltaF_pos hipster_standing
  let δ := Real.sqrt (deltaF hipster / (2 * 80^2 * 36 * C))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ^2 * (2 * 80^2 * 36 * C) = deltaF hipster := by
    unfold δ
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hlarge : Tendsto hipsterScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 36))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [(hlarge.const_mul_atTop (by positivity : 0 < 4*δ)).eventually
    (eventually_ge_atTop 1), eventually_gt_atTop (0 : ℕ)] with n hr hn
  by_contra! hq
  have hu := (macro_gain T hr n hq).trans
    (mul_le_mul_of_nonneg_left (hd n) (sq_nonneg _))
  have heq : (20*(4*δ*hipsterScale n))^2 * (C * hipsterScale n) =
      (n : ℝ) * deltaF hipster / 2 := by
    calc
      _ = 80^2 * δ^2 * C * (hipsterScale n)^3 := by ring
      _ = _ := by rw [macro_scale_cube, ← he]; ring
  rw [heq] at hu
  linarith [show 0 < (n : ℝ) * deltaF hipster by positivity]

end
end Critical.Examples

end

section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace Critical.Examples.Preferred
open Canonical Network
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace TailGap
variable (labels : Ω → Tree) (δ : ℝ)

def high (k : ℕ) := {x : Tree | 1/2 + δ < scaled k x}

lemma mhigh (k : ℕ) : MeasurableSet (high δ k) :=
  measurableSet_lt measurable_const (mscaled k)

omit [MeasurableSpace Ω] in
lemma high_on_cell (k : ℕ) (b : Pattern (levels k)) {z : Ω}
    (hz : z ∈ cell labels (levels k) b) :
    labels z ∈ high δ k ↔ fill b ∈ high δ k := by
  simp only [high, mem_setOf_eq, scaled, (prefix_eq k hz).1]

lemma subtree_high (ml : Measurable labels) (iid : FairBits μ labels)
    (m k : ℕ) (a : Pattern (levels m)) (v : V) (hv : v.length = m) :
    μ.real (cell labels (levels m) a ∩ (view v ∘ labels) ⁻¹' high δ k) =
      μ.real (labels ⁻¹' high δ k) * μ.real (cell labels (levels m) a) := by
  classical
  have mv := (mview v).comp ml
  rw [History.partition Finset.univ _ (mcell _ mv (levels k)) (cells_unique _ _)
    _ ((mcell labels ml _ a).inter (mv (mhigh δ k))),
    History.partition Finset.univ _ (mcell labels ml (levels k)) (cells_unique _ _)
    _ (ml (mhigh δ k)), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : fill b ∈ high δ k
  · have h₁ : cell (view v ∘ labels) (levels k) b ⊆ (view v ∘ labels) ⁻¹' high δ k :=
      fun _ hz => (high_on_cell _ δ _ _ hz).mpr h
    have h₂ : cell labels (levels k) b ⊆ labels ⁻¹' high δ k :=
      fun _ hz => (high_on_cell _ δ _ _ hz).mpr h
    rw [← inter_assoc, inter_eq_left.mpr (inter_subset_left.trans h₁), inter_eq_left.mpr h₂]
    exact cylinder_split labels iid m a v hv _ b
  · have h₁ : Disjoint (cell (view v ∘ labels) (levels k) b)
        ((view v ∘ labels) ⁻¹' high δ k) :=
      Set.disjoint_left.mpr fun _ hz he => h ((high_on_cell _ δ _ _ hz).mp he)
    have h₂ : Disjoint (cell labels (levels k) b) (labels ⁻¹' high δ k) :=
      Set.disjoint_left.mpr fun _ hz he => h ((high_on_cell _ δ _ _ hz).mp he)
    rw [inter_comm (cell labels (levels m) a), ← inter_assoc, h₁.inter_eq, h₂.inter_eq]
    simp

lemma separated {m k : ℕ} (hm : m ≤ k) (hδ : 0 < δ)
    (hk : (2*(m : ℝ)/δ)^3 ≤ k) (hk0 : 0 < k)
    {x : Tree} (hl : scaled m x ≤ 1/2) (hh : view (path m x) x ∈ high δ k) :
    δ/4 ≤ scaled (k+m) x - scaled m x := by
  have hp : 0 < hipsterScale k := by unfold hipsterScale; positivity
  have hp' : 0 < hipsterScale (k+m) := by unfold hipsterScale; positivity
  have a : 2 * (m : ℝ)/δ ≤ hipsterScale k := by
    apply (pow_le_pow_iff_left₀ (by positivity) hp.le (by decide : (3:ℕ) ≠ 0)).mp
    rw [scale_cube]
    exact hk.trans (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [div_le_iff₀ hδ] at a
  have b : hipsterScale (k+m) ≤ 2 * hipsterScale k := by
    apply (pow_le_pow_iff_left₀ hp'.le (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
    rw [scale_cube, mul_pow, scale_cube, Nat.cast_add]
    linarith [show (m : ℝ) ≤ k by exact_mod_cast hm]
  change 1/2 + δ < 1/2 + root k (view (path m x) x) / hipsterScale k at hh
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hp] at hh
  have g : δ/4 ≤ root (k+m) x / hipsterScale (k+m) := by
    rw [le_div_iff₀ hp']
    linarith only [a, hh, root_lower m k x, mul_le_mul_of_nonneg_left b hδ.le]
  unfold scaled at hl ⊢
  linarith

def gapEvent (m k : ℕ) := {z | δ/4 ≤ scaled (k+m) (labels z) - scaled m (labels z)}

/-- The preferred vertex may depend on the prefix. Partitioning first
freezes that vertex and allows the fixed-subtree identity on each cell. -/
lemma gap_bound (ml : Measurable labels) (iid : FairBits μ labels)
    {m k : ℕ} (hm : m ≤ k) (hδ : 0 < δ)
    (hk : (2*(m : ℝ)/δ)^3 ≤ k) (hk0 : 0 < k) :
    μ.real (labels ⁻¹' high δ k) * μ.real {z | scaled m (labels z) ≤ 1/2} ≤
      μ.real (gapEvent labels δ m k) := by
  have low : MeasurableSet {z | scaled m (labels z) ≤ 1/2} :=
    measurableSet_le ((mscaled m).comp ml) measurable_const
  have mg : MeasurableSet (gapEvent labels δ m k) :=
    measurableSet_le measurable_const (((mscaled (k+m)).comp ml).sub ((mscaled m).comp ml))
  rw [History.partition Finset.univ _ (mcell labels ml (levels m)) (cells_unique _ _) _ low,
    History.partition Finset.univ _ (mcell labels ml (levels m)) (cells_unique _ _) _ mg,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have he {z : Ω} (hz : z ∈ cell labels (levels m) a) :
      scaled m (labels z) = scaled m (fill a) := by
    rw [scaled, scaled, (prefix_eq m hz).1]
  by_cases h : scaled m (fill a) ≤ 1/2
  · have sub : cell labels (levels m) a ⊆ {z | scaled m (labels z) ≤ 1/2} :=
      fun _ hz => (he hz).trans_le h
    rw [inter_eq_left.mpr sub, ← subtree_high labels δ ml iid m k a _ (path_length m (fill a))]
    refine measureReal_mono ?_
    rintro z ⟨hz,hh⟩
    refine ⟨hz,separated δ hm hδ hk hk0 (sub hz) ?_⟩
    rw [(prefix_eq m hz).2]
    exact hh
  · have hd : Disjoint (cell labels (levels m) a) {z | scaled m (labels z) ≤ 1/2} :=
      Set.disjoint_left.mpr fun _ hz h' => h ((he hz).symm.trans_le h')
    rw [hd.inter_eq, measureReal_empty, mul_zero]
    exact measureReal_nonneg

end TailGap

/-- Two eventually separated marginal tails suffice; no limiting law or
measurability of the proposed limit is required. -/
theorem not_tendsto_of_tail (labels : Ω → Tree) (ml : Measurable labels)
    (iid : FairBits μ labels)
    (htail : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      1/5 ≤ μ.real {z | 1/2 + δ < scaled n (labels z)} ∧
      1/3 ≤ μ.real {z | scaled n (labels z) ≤ 1/2})
    (Z : Ω → ℝ) :
    ¬ TendstoInMeasure μ (fun n z => scaled n (labels z)) atTop Z := by
  intro h
  obtain ⟨δ,hδ,htails⟩ := htail
  let E := fun n : ℕ => {z | δ/8 ≤ ‖scaled n (labels z) - Z z‖}
  have ht : Tendsto (fun n => μ.real (E n)) atTop (𝓝 0) := by
    have t := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((tendstoInMeasure_iff_norm.mp h) (δ/8) (by positivity))
    simpa only [ENNReal.toReal_zero] using t
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32)))
  obtain ⟨m,hm,_,hl⟩ := ((eventually_ge_atTop N).and htails).exists
  obtain ⟨K,hK⟩ := exists_nat_ge ((2*(m : ℝ)/δ)^3)
  obtain ⟨k,hk,hk',hk0,hr,_⟩ := ((eventually_ge_atTop m).and
    ((eventually_ge_atTop K).and ((eventually_gt_atTop 0).and htails))).exists
  have hgap : (1:ℝ)/5 * (1/3) ≤ μ.real (TailGap.gapEvent labels δ m k) := by
    refine le_trans ?_ (TailGap.gap_bound labels δ ml iid hk hδ
      (hK.trans (by exact_mod_cast hk')) hk0)
    exact mul_le_mul hr hl (by norm_num) measureReal_nonneg
  have sub : TailGap.gapEvent labels δ m k ⊆ E (k+m) ∪ E m := by
    intro z hz
    change δ/4 ≤ scaled (k+m) (labels z) - scaled m (labels z) at hz
    by_contra bad
    simp only [E, mem_union, mem_setOf_eq, Real.norm_eq_abs, not_or, not_le, abs_lt] at bad
    linarith
  have ub := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le ..)
  linarith only [hgap, ub, hN m hm, hN (k+m) (by omega)]

end
end Critical.Examples.Preferred

end

section
open Filter MeasureTheory Set
namespace Critical.Examples.Preferred
open Critical.General Critical.Canonical
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma ordered_tails (T : History μ) {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hn : 0 < n)
    (hQ : Qf T hipster n (4*δ*hipsterScale n) ≤ 1/2) :
    1/5 ≤ μ.real {z | 1/2 + δ < orderedY T n z} ∧
    1/3 ≤ μ.real {z | orderedY T n z ≤ 1/2} := by
  let X := Xf T hipster n
  let r := δ*hipsterScale n
  have hp : 0 < hipsterScale n := by unfold hipsterScale; positivity
  have hr : 0 < r := mul_pos hδ hp
  have hm : Measurable X := mXf T hipster hipster_standing n
  have hneg (z) : X (T.flip z) = -X z := Xf_neg T hipster n z
  let H := {z | r < X z}
  let B := {z | X z ≤ 0}
  have h₁ : (univ : Set Ω) ⊆ (H ∪ (T.flip ⁻¹' H)) ∪ winF T hipster (4*δ*hipsterScale n) n (2*r) := by
    intro z _
    by_cases hz : r < X z
    · exact Or.inl (Or.inl hz)
    by_cases hl : r < X (T.flip z)
    · exact Or.inl (Or.inr hl)
    rw [hneg] at hl
    right
    rw [show 4*δ*hipsterScale n = 4*r by unfold r; ring]
    exact ⟨by change 2*r-4*r < X z; linarith,by change X z ≤ 2*r; linarith⟩
  have h₂ : (univ : Set Ω) ⊆ B ∪ T.flip ⁻¹' B := by
    intro z _
    rcases le_total (X z) 0 with h|h
    · exact Or.inl h
    · right; change X (T.flip z) ≤ 0; rw [hneg]; exact neg_nonpos.mpr h
  have hh := (measureReal_mono (μ := μ) h₁).trans (measureReal_union_le ..)
  have hh' := measureReal_union_le (μ := μ) H (T.flip ⁻¹' H)
  have hb := (measureReal_mono (μ := μ) h₂).trans (measureReal_union_le ..)
  have mh : MeasurableSet H := measurableSet_lt measurable_const hm
  have mb : MeasurableSet B := measurableSet_le hm measurable_const
  rw [measureReal_univ_eq_one] at hh hb
  rw [T.law _ mh] at hh'
  rw [T.law _ mb] at hb
  have eh : {z | 1/2 + δ < orderedY T n z} = H := by
    ext z; simp only [orderedY,mem_setOf_eq,add_lt_add_iff_left,lt_div_iff₀ hp]; rfl
  have eb : {z | orderedY T n z ≤ 1/2} = B := by
    ext z; simp only [orderedY,mem_setOf_eq,add_le_iff_nonpos_right,div_le_iff₀ hp,zero_mul]; rfl
  rw [eh,eb]
  exact ⟨by linarith [(winF_le_Qf T hipster n _ (2*r)).trans hQ],by linarith⟩

lemma scaled_law (labels : Ω → Tree) (ml : Measurable labels) (iid : FairBits μ labels)
    [IsProbabilityMeasure (μ.map (first ∘ labels))]
    (law : Fair (μ.map (first ∘ labels))) (n : ℕ) (A : Set ℝ) (hma : MeasurableSet A) :
    μ.real {z | scaled n (labels z) ∈ A} =
      (μ.map (first ∘ labels)).real {z | orderedY (model _ law) n z ∈ A} := by
  let T := model _ law
  have hm : Measurable (orderedY T n) :=
    measurable_const.add ((mXf T hipster hipster_standing n).div_const _)
  change _ = (μ.map (first ∘ labels)).real (orderedY T n ⁻¹' A)
  rw [Measure.real, Measure.real, Measure.map_apply (mfirst.comp ml) (hm hma)]
  have ma : Measurable (fun x : ℝ => 1/2 + x/hipsterScale n) :=
    measurable_const.add (measurable_id.div_const _)
  have he := same_law labels ml iid n _ (ma hma)
  simp only [ordered, orderedRoot_eq law] at he
  exact he

/-- A quantitative finite-prefix independence argument: no external
marginal theorem and no measurability hypothesis on the proposed limit. -/
theorem fixed_preference_no_limit (labels : Ω → Tree) (ml : Measurable labels)
    (iid : FairBits μ labels) (Z : Ω → ℝ) :
    ¬ TendstoInMeasure μ (fun n z => scaled n (labels z)) atTop Z := by
  apply not_tendsto_of_tail labels ml iid _ Z
  let ν := μ.map (first ∘ labels)
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map (mfirst.comp ml).aemeasurable
  have law : Fair ν := by
    intro s b
    change (μ.map (first ∘ labels)).real _ = _
    rw [Measure.real, Measure.map_apply (mfirst.comp ml) (mcyl s b)]
    exact first_fair labels ml iid s b
  let T := model ν law
  obtain ⟨δ,hδ,hQ⟩ := hipster_macro T
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hQ,eventually_gt_atTop 0] with n hn hn'
  have hl := scaled_law labels ml iid law n (Iic (1/2)) measurableSet_Iic
  have hh := scaled_law labels ml iid law n (Ioi (1/2+δ)) measurableSet_Ioi
  simp only [mem_Iic,mem_Ioi] at hh hl
  rw [hh,hl]
  exact ordered_tails T hδ hn' hn

end
end Critical.Examples.Preferred

end
