import CriticalResistance.Network

/-! Section 5. The rank is the closed marginal CDF, including the whole tie. -/
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace Critical
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma sevenWindows : 2*c ≤ 7*w := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^2)
    (by norm_num : (2:ℝ)^2 ≤ (5/4)^7)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  exact h

namespace History
variable (T : History μ) [IsProbabilityMeasure μ]

def F (n : ℕ) (t : ℝ) := μ.real {z | T.X n z ≤ t}

lemma closedTail (n : ℕ) (t : ℝ) :
    μ.real (T.low false n (-t)) = 1 - T.F n t + μ.real (T.atom n t) := by
  have h := measureReal_union_add_inter (μ := μ) (s := T.low true n t)
    (T.mlow false n (-t))
  have u : T.low true n t ∪ T.low false n (-t) = univ := by
    ext z
    simp [low,sign,le_total]
  have i : T.low true n t ∩ T.low false n (-t) = T.atom n t := by
    ext z
    simp [low,sign,atom]
    exact le_antisymm_iff.symm
  rw [u,i,measureReal_univ_eq_one] at h
  change _ = 1 - μ.real (T.low true n t) + _
  linarith

lemma shiftBound (n : ℕ) {b : ℝ} (hb : ∀ t, μ.real (T.window n t) ≤ b)
    (d : Bool) (t : ℝ) (j : ℕ) :
    μ.real (T.low d n (t+j*w)) ≤ μ.real (T.low d n t) + j*b := by
  rw [T.symmetry d,T.symmetry d]
  induction j with
  | zero => simp
  | succ j ih =>
    have h : T.low true n (t+↑(j+1)*w) ⊆
        T.low true n (t+j*w) ∪ T.window n (t+↑(j+1)*w) := by
      intro z hz
      simp only [low,sign,window,mem_setOf_eq,mem_union,if_true] at *
      by_cases p : T.X n z ≤ t+j*w
      · exact .inl p
      · exact .inr ⟨by push_cast; linarith,hz⟩
    refine (measureReal_mono h).trans ((measureReal_union_le ..).trans ?_)
    apply (add_le_add ih (hb _)).trans
    push_cast
    exact le_of_eq (by ring)

omit [IsProbabilityMeasure μ] in
lemma drift (d : Bool) (z : Ω) (i j : ℕ) :
    sign d (T.X (i+j) z) ≤ sign d (T.X i z) + j*c := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := abs_le.mp (T.oneLayer (i+j) z)
    rw [← Nat.add_assoc]
    push_cast
    cases d <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;> linarith

/-- Only indices between m and m+k are needed. -/
lemma finiteSteps (d : Bool) (q ρ : ℝ) (hr : 0 ≤ ρ) (m k : ℕ) (t : ℝ)
    (h : ∀ i : ℕ, m ≤ i → i < m+k → ∀ s, s ≤ t+k*c →
      μ.real (T.low d i s) + μ.real (T.side d q) ≤ ρ) :
    μ.real (T.bad d (m+k) t q) ≤ ρ^k := by
  induction k generalizing t with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ k ih =>
    rw [pow_succ']
    apply (T.comparison d (m+k) t q).trans
    refine mul_le_mul (h _ (by omega) (by omega) t (le_add_of_nonneg_right
      (mul_nonneg (by positivity) cpos.le))) (ih (t+c) ?_) measureReal_nonneg hr
    intro i hi hi' s hs
    apply h i hi (by omega) s
    push_cast
    linarith

lemma back (n k : ℕ) {b e : ℝ} (hb : ∀ t, μ.real (T.window n t) ≤ b)
    (hk : k ≤ n) (he : e ≤ 1)
    (d : Bool) (t q : ℝ)
    (gap : μ.real (T.low d n t) + μ.real (T.side d q) + 7*k*b ≤ 1-e/2) :
    μ.real (T.bad d n t q) ≤ Real.exp (-(k:ℝ)*e/2) := by
  obtain ⟨m,hn⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm] at hn
  have hp : 0 ≤ 1-e/2 := by linarith
  apply le_trans (b := (1-e/2)^k)
  · rw [hn]
    apply T.finiteSteps d q _ hp
    intro i hi hi' s hs
    let j := n-i
    have ji : i+j = n := by unfold j; omega
    have jk : (j:ℝ) ≤ k := by exact_mod_cast (show j ≤ k by unfold j; omega)
    have sub : T.low d i s ⊆ T.low d n (t+↑(7*k)*w) := by
      intro z hz
      change sign d (T.X i z) ≤ s at hz
      change sign d (T.X n z) ≤ _
      have a := T.drift d z i j
      rw [ji] at a
      push_cast
      linarith [mul_le_mul_of_nonneg_right jk cpos.le,
        mul_le_mul_of_nonneg_left sevenWindows (Nat.cast_nonneg (α := ℝ) k)]
    have v := (measureReal_mono sub).trans (T.shiftBound n hb d t (7*k))
    push_cast at v
    linarith
  · rw [show -(k:ℝ)*e/2 = k*(-e/2) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hp (by linarith [Real.add_one_le_exp (-e/2)]) _

def crossed (n : ℕ) (e q : ℝ) : Set Ω :=
  {z | T.F n (T.X n z) ≤ q-e ∧ q < T.U z} ∪
  {z | q+e ≤ T.F n (T.X n z) ∧ T.U z ≤ q}

lemma fixedCut (n k : ℕ) {b e : ℝ} (hb : ∀ t, μ.real (T.window n t) ≤ b)
    (kp : 1 ≤ k) (hk : k ≤ n) (he : e ≤ 1) (small : 16*k*b ≤ e)
    (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    μ.real (T.crossed n e q) ≤ 2 * Real.exp (-(k:ℝ)*e/2) := by
  classical
  have bp : 0 ≤ b := measureReal_nonneg.trans (hb 0)
  have kb : b ≤ k*b := le_mul_of_one_le_left bp (by exact_mod_cast kp)
  unfold crossed
  rw [two_mul]
  apply (measureReal_union_le ..).trans
  apply add_le_add
  · let s := (T.pts n).filter fun x => T.F n x ≤ q-e
    by_cases h : s.Nonempty
    · let t := s.max' h
      have ht := (Finset.mem_filter.mp (s.max'_mem h)).2
      refine le_trans ?_ (T.back n k hb hk he true t q ?_)
      · refine measureReal_mono ?_
        rintro z ⟨hz,hu⟩
        exact ⟨s.le_max' _ (Finset.mem_filter.mpr ⟨T.mem n z,hz⟩),hu⟩
      · rw [T.sideMass true q hq]
        change T.F n t + (1-q) + _ ≤ _
        linarith
    · have emp : {z | T.F n (T.X n z) ≤ q-e ∧ q < T.U z} = ∅ := by
        refine Set.Subset.antisymm ?_ (Set.empty_subset _)
        intro z hz
        exact h ⟨_,Finset.mem_filter.mpr ⟨T.mem n z,hz.1⟩⟩
      rw [emp,measureReal_empty]
      exact (Real.exp_pos _).le
  · let s := (T.pts n).filter fun x => q+e ≤ T.F n x
    by_cases h : s.Nonempty
    · let t := s.min' h
      have ht := (Finset.mem_filter.mp (s.min'_mem h)).2
      refine le_trans ?_ (T.back n k hb hk he false (-t) q ?_)
      · refine measureReal_mono ?_
        rintro z ⟨hz,hu⟩
        exact ⟨neg_le_neg (s.min'_le _ (Finset.mem_filter.mpr ⟨T.mem n z,hz⟩)),hu⟩
      · have ha : μ.real (T.atom n t) ≤ b := by
          apply le_trans _ (hb t)
          refine measureReal_mono ?_
          intro z hz
          change T.X n z = t at hz
          exact ⟨by linarith [wpos],hz.le⟩
        rw [T.closedTail,T.sideMass false q hq]
        change 1 - T.F n t + _ + q + _ ≤ _
        linarith
    · have emp : {z | q+e ≤ T.F n (T.X n z) ∧ T.U z ≤ q} = ∅ := by
        refine Set.Subset.antisymm ?_ (Set.empty_subset _)
        intro z hz
        exact h ⟨_,Finset.mem_filter.mpr ⟨T.mem n z,hz.1⟩⟩
      rw [emp,measureReal_empty]
      exact (Real.exp_pos _).le

end History

lemma mesh {e x y : ℝ} (ep : 0 < e) (hx : 0 ≤ x) (hy : y ≤ 1)
    (gap : x+2*e < y) :
    ∃ i : ℕ, i ≤ ⌈1/e⌉₊ ∧ x+e ≤ i/(⌈1/e⌉₊:ℝ) ∧ i/(⌈1/e⌉₊:ℝ) < y := by
  let J := ⌈1/e⌉₊
  have a : 1/e ≤ (J:ℝ) := Nat.le_ceil _
  have p : (0:ℝ) < J := lt_of_lt_of_le (by positivity) a
  have b := (div_le_iff₀ ep).mp a
  let i := ⌈(x+e)*J⌉₊
  have u : (i:ℝ) < y*J := by
    have v : (i:ℝ) < (x+e)*J+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [mul_lt_mul_of_pos_right gap p]
  refine ⟨i,?_,(le_div_iff₀ p).mpr (Nat.le_ceil _),(div_lt_iff₀ p).mpr u⟩
  exact_mod_cast (u.le.trans (mul_le_of_le_one_left p.le hy))

namespace History
variable (T : History μ) [IsProbabilityMeasure μ]

def miss (n : ℕ) (e : ℝ) := {z | 2*e < |T.F n (T.X n z) - T.U z|}

lemma measurableMiss (n : ℕ) (e : ℝ) : MeasurableSet (T.miss n e) := by
  have m : Monotone (T.F n) := by
    intro a b hab
    exact measureReal_mono (fun _ hz => le_trans hz hab)
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
    ((m.measurable.comp (T.mx n)).sub T.mU))

theorem grid (n k : ℕ) {b e : ℝ} (hb : ∀ t, μ.real (T.window n t) ≤ b)
    (kp : 1 ≤ k) (hk : k ≤ n) (ep : 0 < e) (he : e ≤ 1) (small : 16*k*b ≤ e) :
    μ.real (T.miss n e) ≤ ((⌈1/e⌉₊:ℝ)+1) * (2 * Real.exp (-(k:ℝ)*e/2)) := by
  let J := ⌈1/e⌉₊
  let A := fun i : ℕ => T.crossed n e (i/(J:ℝ))
  have sub : T.miss n e ⊆ ⋃ i ∈ Finset.range (J+1), A i := by
    intro z hz
    change 2*e < |T.F n (T.X n z) - T.U z| at hz
    have f : T.F n (T.X n z) ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
    have u := T.unitU z
    rcases lt_abs.mp hz with h|h
    · obtain ⟨i,hi,l,r⟩ := mesh ep (sub_nonneg.mpr f.2)
        (sub_le_self 1 u.1) (by linarith)
      have jp : (0:ℝ) < J := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/e) (Nat.le_ceil _)
      have sub : ((J-i:ℕ):ℝ)/(J:ℝ) = 1-i/(J:ℝ) := by
        rw [Nat.cast_sub hi,sub_div,div_self jp.ne']
      refine mem_iUnion₂.mpr ⟨J-i,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le ..)),Or.inr ⟨?_,?_⟩⟩
      all_goals rw [sub]; unfold J; linarith
    · obtain ⟨i,hi,l,r⟩ := mesh ep f.1 u.2 (by linarith)
      refine mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),Or.inl ⟨?_,r⟩⟩
      unfold J
      linarith
  apply (measureReal_mono sub).trans
  apply (measureReal_biUnion_finset_le _ A).trans
  have jp : (0:ℝ) < J := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/e) (Nat.le_ceil _)
  refine le_trans (Finset.sum_le_sum (g := fun _ => 2 * Real.exp (-(k:ℝ)*e/2)) ?_) ?_
  · intro i hi
    apply T.fixedCut n k hb kp hk he small
    exact ⟨by positivity,(div_le_one jp).mpr (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩
  · simp [J]

end History

def width (C : ℝ) (n : ℕ) := C / (n:ℝ)^(1/6:ℝ)
def eps (C : ℝ) (n : ℕ) := Real.sqrt (256 * width C n * Real.log n)

lemma scale {C : ℝ} (hc : 1 ≤ C) (n : ℕ) (hn : 1 ≤ n) :
    0 < width C n ∧ 1 ≤ n * width C n := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  have r := Real.rpow_pos_of_pos p (1/6:ℝ)
  unfold width
  refine ⟨div_pos (by linarith) r,?_⟩
  rw [← mul_div_assoc,le_div_iff₀ r,one_mul]
  apply le_trans _ (le_mul_of_one_le_right p.le hc)
  simpa using Real.rpow_le_rpow_of_exponent_le a (by norm_num : (1/6:ℝ) ≤ 1)

lemma rounding {b e : ℝ} {n : ℕ} (bp : 0 < b) (big : 1 ≤ n*b)
    (ep : 0 < e) (he : e ≤ 1) (sq : e^2 = 256*b*Real.log n) (hl : 1 ≤ Real.log n) :
    let k := ⌊e/(16*b)⌋₊
    1 ≤ k ∧ k ≤ n ∧ 16*k*b ≤ e ∧ e/(32*b) ≤ k ∧ ⌈1/e⌉₊ ≤ n := by
  let k := ⌊e/(16*b)⌋₊
  have eb : 256*b ≤ e := by
    nlinarith [mul_le_mul_of_nonneg_left hl bp.le]
  have lo : 2 ≤ e/(16*b) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have a : (k:ℝ) ≤ e/(16*b) := Nat.floor_le (by positivity)
  have x := (le_div_iff₀ (by positivity)).mp a
  have y : e/(16*b) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have z : e/(32*b) = e/(16*b)/2 := by ring
  have kn : (k:ℝ) ≤ n := a.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  refine ⟨?_,by exact_mod_cast kn,by linarith,by rw [z]; linarith,?_⟩
  · exact_mod_cast (show (1:ℝ) ≤ k by linarith)
  · rw [Nat.ceil_le,div_le_iff₀ ep]
    linarith [mul_le_mul_of_nonneg_left eb (Nat.cast_nonneg (α := ℝ) n)]

lemma expBound {b e : ℝ} {n k : ℕ} (np : (0:ℝ) < n) (bp : 0 < b) (ep : 0 < e)
    (sq : e^2 = 256*b*Real.log n) (hk : e/(32*b) ≤ k) :
    Real.exp (-(k:ℝ)*e/2) ≤ 1/(n:ℝ)^4 := by
  have a := (div_le_iff₀ (by positivity)).mp hk
  have u : 4 * Real.log n ≤ k*e/2 := by
    apply le_of_mul_le_mul_left _ bp
    linarith [mul_le_mul_of_nonneg_right a ep.le]
  apply le_trans (Real.exp_le_exp.mpr (show -(k:ℝ)*e/2 ≤ -(4*Real.log n) by linarith))
  rw [Real.exp_neg,show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log np,one_div]

def recip (n : ℕ) : ℝ := 1 / (n+1:ℝ)

lemma majorant : Summable (fun n : ℕ => 24 * (recip n - recip (n+1))) := by
  apply Summable.mul_left
  apply summable_of_sum_range_le (c := recip 0)
  · intro n
    unfold recip
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  · intro n
    rw [Finset.sum_range_sub']
    exact sub_le_self _ (by unfold recip; positivity)

lemma compareSeries (n : ℕ) (hn : (1:ℝ) ≤ n) :
    ((n:ℝ)+1)*(2*(1/(n:ℝ)^4)) ≤ 24 * (recip n - recip (n+1)) := by
  have np : (0:ℝ) < n := by linarith
  unfold recip
  push_cast
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [one_le_pow₀ (n := 4) hn,mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg (n:ℝ)),
    pow_le_pow_right₀ hn (show (3:ℕ) ≤ 4 by decide),
    pow_le_pow_right₀ hn (show (2:ℕ) ≤ 4 by decide),
    pow_le_pow_right₀ hn (show (1:ℕ) ≤ 4 by decide)]

namespace History
variable (T : History μ) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma windows {C : ℝ} (hc : 1 ≤ C) (hm : T.Mass C) (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    μ.real (T.window n t) ≤ width C n := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (scale hc n hn).1.le
  unfold width
  rw [div_pow,← Real.rpow_mul_natCast p.le,show (1/6:ℝ)*↑(6:ℕ) = 1 by norm_num,
    Real.rpow_one,le_div_iff₀ p,mul_comm]
  exact hm n hn t

lemma sumMiss {C : ℝ} (hc : 1 ≤ C) (hm : T.Mass C) :
    Summable (fun n => μ.real (T.miss n (eps C n))) := by
  apply Summable.of_norm_bounded_eventually_nat _ majorant
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with n hn hl
  change 1 ≤ Real.log n at hl
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  apply le_trans _ (compareSeries n np)
  obtain ⟨bp,big⟩ := scale hc n hn
  have lp : 0 < Real.log n := by linarith
  have ep : 0 < eps C n := by unfold eps; positivity
  have sq : (eps C n)^2 = 256*width C n*Real.log n := Real.sq_sqrt (by positivity)
  by_cases he : eps C n ≤ 1
  · obtain ⟨kp,kn,small,lower,j⟩ := rounding bp big ep he sq hl
    apply (T.grid n _ (T.windows hc hm n hn) kp kn ep he small).trans
    exact mul_le_mul (add_le_add (Nat.cast_le.mpr j) le_rfl)
      (mul_le_mul_of_nonneg_left (expBound (by linarith) bp ep sq lower) (by norm_num))
      (by positivity) (by positivity)
  · have emp : T.miss n (eps C n) = ∅ := by
      refine Set.Subset.antisymm ?_ (Set.empty_subset _)
      intro z hz
      have f : T.F n (T.X n z) ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
      have u := T.unitU z
      change 2*eps C n < |T.F n (T.X n z) - T.U z| at hz
      rcases lt_abs.mp hz with h|h <;> linarith [f.1,f.2,u.1,u.2]
    rw [emp,measureReal_empty]
    positivity

end History

lemma epsScale {C : ℝ} (hc : 1 ≤ C) (n : ℕ) :
    2 * eps C n = (2 * Real.sqrt (256*C)) *
      ((n:ℝ)^(-(1/12:ℝ)) * Real.sqrt (Real.log n)) := by
  have cp : 0 < C := by linarith
  unfold eps width
  rw [← mul_div_assoc,Real.sqrt_mul (by positivity),Real.sqrt_div (by positivity),
    Real.rpow_neg (by positivity)]
  have e : Real.sqrt ((n:ℝ)^(1/6:ℝ)) = (n:ℝ)^(1/12:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
    norm_num
  rw [e,div_eq_mul_inv]
  ring

namespace History
variable (T : History μ) [IsProbabilityMeasure μ]

theorem tracking :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ z ∂μ, ∀ᶠ n : ℕ in atTop,
      |T.F n (T.X n z) - T.U z| ≤ K * ((n:ℝ)^(-(1/12:ℝ)) * Real.sqrt (Real.log n)) := by
  obtain ⟨B,hB,m⟩ := T.antiConcentration
  let C := 1+B
  have hc : 1 ≤ C := le_add_of_nonneg_right hB
  have cp : 0 < C := by linarith
  have hm : T.Mass C := fun n hn t => (m n hn t).trans
    (pow_le_pow_left₀ hB (le_add_of_nonneg_left zero_le_one) _)
  have rareMiss : ∀ᵐ z ∂μ, ∀ᶠ n in atTop, z ∉ T.miss n (eps C n) := by
    apply ae_eventually_not_mem
    have e := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) (T.sumMiss hc hm)
    simp only [ofReal_measureReal (measure_ne_top μ _)] at e
    rw [← e]
    exact ENNReal.ofReal_ne_top
  refine ⟨2 * Real.sqrt (256*C),by positivity,?_⟩
  filter_upwards [rareMiss] with z hz
  filter_upwards [hz] with n hn
  rw [← epsScale hc]
  exact le_of_not_gt hn

end History

namespace Network
open Canonical

/-- The original graph, original probability space and actual closed marginal.
The two escape events identify the same witness as in Theorem 1. -/
theorem rankPaths [IsProbabilityMeasure μ] (labels : Ω → Lab) (ml : Measurable labels)
    (iid : ∀ (u : Finset V) (a : Lab),
      μ.real {z | ∀ v ∈ u, labels z v = a v} = (1/2:ℝ)^u.card) :
    ∃ U : Lab → ℝ, Measurable U ∧ (∀ z, U z ∈ Icc (0:ℝ) 1) ∧
      (∀ q ∈ Icc (0:ℝ) 1, μ.real {z | U (labels z) ≤ q} = q) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᵐ z ∂μ,
        (Tendsto (fun n => minimum n (labels z)) atTop atTop ↔ 1/2 < U (labels z)) ∧
        (Tendsto (fun n => minimum n (labels z)) atTop (𝓝 0) ↔ U (labels z) < 1/2) ∧
        ∀ᶠ n : ℕ in atTop,
          |μ.real {y | Real.log (minimum n (labels y)) ≤ Real.log (minimum n (labels z))} -
            U (labels z)| ≤ K * ((n:ℝ)^(-(1/12:ℝ)) * Real.sqrt (Real.log n)) := by
  haveI : IsProbabilityMeasure (μ.map labels) := isProbabilityMeasure_map ml.aemeasurable
  have p (A : Set Lab) (ma : MeasurableSet A) :
      μ.real (labels ⁻¹' A) = (μ.map labels).real A := by
    rw [measureReal_def,measureReal_def,Measure.map_apply ml ma]
  have h : Fair (μ.map labels) := fun s a => (p _ (mcyl s a)).symm.trans (iid s a)
  let T := model (μ.map labels) h
  have g (n : ℕ) (x : Lab) : minimum n x = T.R n x := by
    rw [value,original _ h]
  have f (n : ℕ) (x : Lab) :
      μ.real {y | Real.log (minimum n (labels y)) ≤ Real.log (minimum n x)} =
        T.F n (T.X n x) := by
    simp only [g,History.R,Real.log_exp]
    exact p _ (measurableSet_le (T.mx n) measurable_const)
  obtain ⟨K,kp,a⟩ := T.tracking
  refine ⟨T.U,T.mU,T.unitU,?_,K,kp,?_⟩
  · intro q hq
    exact (p _ (measurableSet_le T.mU measurable_const)).trans (T.uniform q hq)
  filter_upwards [ae_of_ae_map ml.aemeasurable T.dichotomy,ae_of_ae_map ml.aemeasurable a]
    with z hz ha
  refine ⟨by simp only [g]; exact hz.1,by simp only [g]; exact hz.2,?_⟩
  filter_upwards [ha] with n hn
  rw [f]
  exact hn

end Network
end
end Critical
