import CriticalResistance.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Theorem 1 (auxiliary scaling lemma). This lemma takes closed marginal convergence
at rational interior points, supplied as an argument of scalePaths. -/
open Filter MeasureTheory Set
open scoped Topology
namespace Critical.Network
open Canonical
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def zetaThree : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1)^3

lemma zetaThree_pos : 0 < zetaThree := by
  have h : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1)^3) := by
    apply Summable.of_nonneg_of_le (fun k => by positivity) _ majorant
    intro k
    unfold recip
    push_cast
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (k : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3]
  exact h.tsum_pos (fun k => by positivity) 0 (by norm_num)

def normalizer (n : ℕ) : ℝ := (72 * zetaThree * n) ^ (1/3 : ℝ)

lemma normalizer_pos {n : ℕ} (hn : 0 < n) : 0 < normalizer n := by
  have := zetaThree_pos
  unfold normalizer
  positivity

def Y (n : ℕ) (x : Lab) : ℝ := 1/2 + Real.log (minimum n x) / normalizer n

def L (s : ℝ) : ℝ := 3*s^2 - 2*s^3

lemma L_zero : L 0 = 0 := by norm_num [L]
lemma L_one : L 1 = 1 := by norm_num [L]

lemma strictL : StrictMonoOn L (Icc 0 1) := by
  intro x hx y hy h
  have a := hx.1
  have b := hy.2
  have c : 0 < y := a.trans_lt h
  have d : x < 1 := h.trans_le b
  apply sub_pos.mp
  rw [show L y - L x = (y-x) * (2*x*(1-x) + 2*y*(1-y) + x*(1-y) + y*(1-x))
    by unfold L; ring]
  have := sub_nonneg.mpr b
  have := sub_pos.mpr d
  have := sub_pos.mpr h
  positivity

lemma rootL {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ∃ s ∈ Icc (0:ℝ) 1, L s = u := by
  have hc : Continuous L := by unfold L; fun_prop
  have h := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
  exact h (by simpa [L_zero, L_one] using hu : u ∈ Icc (L 0) (L 1))

def invL (u : ℝ) : ℝ :=
  if h : u ∈ Icc (0:ℝ) 1 then (rootL h).choose else 0

lemma invL_spec {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    invL u ∈ Icc (0:ℝ) 1 ∧ L (invL u) = u := by
  rw [invL, dif_pos hu]
  exact (rootL hu).choose_spec

lemma invL_left {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : invL (L s) = s := by
  have h : L s ∈ Icc (0:ℝ) 1 := by
    have a := strictL.monotoneOn (left_mem_Icc.mpr zero_le_one) hs hs.1
    have b := strictL.monotoneOn hs (right_mem_Icc.mpr zero_le_one) hs.2
    simpa [L_zero, L_one, mem_Icc] using And.intro a b
  exact strictL.injOn (invL_spec h).1 hs (invL_spec h).2

lemma invL_ends : invL 0 = 0 ∧ invL 1 = 1 := by
  constructor
  · simpa [L_zero, L_one] using invL_left (left_mem_Icc.mpr zero_le_one)
  · simpa [L_zero, L_one] using invL_left (right_mem_Icc.mpr zero_le_one)

lemma rankError_zero (K : ℝ) :
    Tendsto (fun n : ℕ => K * ((n:ℝ)^(-(1/12:ℝ)) * Real.sqrt (Real.log n)))
      atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).tendsto_div_nhds_zero
  have g := (h.comp tendsto_natCast_atTop_atTop).sqrt.const_mul K
  rw [Real.sqrt_zero, mul_zero] at g
  refine g.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have e : Real.sqrt ((n:ℝ)^(1/6:ℝ)) = (n:ℝ)^(1/12:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    norm_num
  simp only [Function.comp_apply]
  rw [Real.sqrt_div hl, e, Real.rpow_neg (by positivity), div_eq_mul_inv, mul_comm (Real.sqrt _)]

variable [IsProbabilityMeasure μ]

lemma uniformInterior {u : Ω → ℝ} (m : Measurable u)
    (cdf : ∀ q ∈ Icc (0:ℝ) 1, μ.real {z | u z ≤ q} = q) :
    ∀ᵐ z ∂μ, u z ∈ Ioo (0:ℝ) 1 := by
  have a : ∀ᵐ z ∂μ, 0 < u z := by
    rw [ae_iff]
    simp only [not_lt]
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (cdf 0 (by simp))
  have b : ∀ᵐ z ∂μ, u z < 1 := by
    rw [ae_iff]
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    apply le_antisymm _ measureReal_nonneg
    apply le_of_not_gt
    intro hp
    let p := μ.real {z | ¬ u z < 1}
    have ple : p ≤ 1 := measureReal_le_one
    have hpos : 0 < p := hp
    let q := 1 - p/2
    have hq : q ∈ Icc (0:ℝ) 1 := ⟨by unfold q; linarith, by unfold q; linarith⟩
    have e : p ≤ μ.real {z | u z ≤ q}ᶜ := by
      refine measureReal_mono ?_
      intro z hz
      change ¬ u z < 1 at hz
      change ¬ u z ≤ q
      unfold q
      linarith
    rw [measureReal_compl (measurableSet_le m measurable_const),
      measureReal_univ_eq_one, cdf q hq] at e
    unfold q at e
    linarith
  exact a.and b

def closedY (μ : Measure Ω) (labels : Ω → Lab) (n : ℕ) (s : ℝ) :=
  μ.real {y | Y n (labels y) ≤ s}

omit [IsProbabilityMeasure μ] in
lemma rankIdentity (labels : Ω → Lab) {n : ℕ} (hn : 0 < n) (x : Lab) :
    closedY μ labels n (Y n x) =
      μ.real {y | Real.log (minimum n (labels y)) ≤ Real.log (minimum n x)} := by
  simp only [closedY, Y, add_le_add_iff_left, div_le_div_iff_of_pos_right (normalizer_pos hn)]

lemma monoClosed (labels : Ω → Lab) (n : ℕ) : Monotone (closedY μ labels n) := by
  intro s t h
  exact measureReal_mono (fun y (hy : Y n (labels y) ≤ s) => hy.trans h)

lemma rationalBrackets (labels : Ω → Lab)
    (marginal : ∀ q : ℚ, (q:ℝ) ∈ Ioo (0:ℝ) 1 →
      Tendsto (fun n => closedY μ labels n q) atTop (𝓝 (L q)))
    {x : Lab} {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hr : Tendsto (fun n => closedY μ labels n (Y n x)) atTop (𝓝 u)) :
    Tendsto (fun n => Y n x) atTop (𝓝 (invL u)) := by
  obtain ⟨hx, eq⟩ := invL_spec (Ioo_subset_Icc_self hu)
  have left : 0 < invL u := by
    refine hx.1.lt_of_ne ?_
    intro e
    rw [← e] at eq
    exact hu.1.ne (by simpa [L] using eq)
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
    exact aq.trans (lt_of_not_ge fun bad => not_le.mpr hn (monoClosed (μ := μ) labels n bad))
  · intro b hb
    obtain ⟨q,h,hq⟩ := exists_rat_btwn (lt_min hb right)
    obtain ⟨qb,q1⟩ := lt_min_iff.mp hq
    have qi : (q:ℝ) ∈ Ioo (0:ℝ) 1 := ⟨left.trans h,q1⟩
    have gap : u < L q := eq.symm.trans_lt (strictL hx (Ioo_subset_Icc_self qi) h)
    filter_upwards [hr.eventually_lt (marginal q qi) gap] with n hn
    exact lt_trans (lt_of_not_ge fun bad => not_le.mpr hn (monoClosed (μ := μ) labels n bad)) qb

/-- Extend the single witness returned by rankPaths. Only the rank has a rate. -/
theorem scalePaths (labels : Ω → Lab) (ml : Measurable labels)
    (iid : ∀ (u : Finset V) (a : Lab),
      μ.real {z | ∀ v ∈ u, labels z v = a v} = (1/2:ℝ)^u.card)
    (marginal : ∀ q : ℚ, (q:ℝ) ∈ Ioo (0:ℝ) 1 →
      Tendsto (fun n => closedY μ labels n q) atTop (𝓝 (L q))) :
    ∃ U : Lab → ℝ, Measurable U ∧ (∀ z, U z ∈ Icc (0:ℝ) 1) ∧
      (∀ q ∈ Icc (0:ℝ) 1, μ.real {z | U (labels z) ≤ q} = q) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᵐ z ∂μ,
        (Tendsto (fun n => minimum n (labels z)) atTop atTop ↔ 1/2 < U (labels z)) ∧
        (Tendsto (fun n => minimum n (labels z)) atTop (𝓝 0) ↔ U (labels z) < 1/2) ∧
        (∀ᶠ n : ℕ in atTop,
          |μ.real {y | Real.log (minimum n (labels y)) ≤ Real.log (minimum n (labels z))} -
            U (labels z)| ≤ K * ((n:ℝ)^(-(1/12:ℝ)) * Real.sqrt (Real.log n))) ∧
        U (labels z) ∈ Ioo (0:ℝ) 1 ∧
        Tendsto (fun n => closedY μ labels n (Y n (labels z))) atTop (𝓝 (U (labels z))) ∧
        Tendsto (fun n => Y n (labels z)) atTop (𝓝 (invL (U (labels z)))) := by
  obtain ⟨U,m,b,cdf,K,kp,paths⟩ := rankPaths labels ml iid
  refine ⟨U,m,b,cdf,K,kp,?_⟩
  filter_upwards [paths, uniformInterior (m.comp ml) cdf] with z hz hu
  have hr : Tendsto (fun n => closedY μ labels n (Y n (labels z))) atTop (𝓝 (U (labels z))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (rankError_zero K) (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hz.2.2, eventually_gt_atTop (0:ℕ)] with n hn hp
    rw [Real.dist_eq, rankIdentity labels hp]
    exact hn
  exact ⟨hz.1,hz.2.1,hz.2.2,hu,hr,rationalBrackets labels marginal hu hr⟩

end
end Critical.Network
