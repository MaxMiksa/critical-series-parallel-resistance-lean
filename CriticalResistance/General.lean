import CriticalResistance.Pathwise
import CriticalResistance.Network
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# General perturbed max/min recursions and Section 3 concentration bounds

Formalizes:
* Standing assumptions on `f : ℝ → ℝ` (nonnegative, nonincreasing, 1-Lipschitz,
  `f 0 > 0`, `∫_{0}^∞ f < ∞`).
* General recursion `Sf f x y = max x y + f |x - y|`, `Pf f x y = min x y - f |x - y|`,
  and equivalence with `Critical.S` / `Critical.History.X` for `f_res d = log (1 + exp (-d))`.
* Section 3 nonexpansion `Q_f (n + 1) r ≤ Q_f n r`.
* Section 3 three-sample gain and `1/6` concentration exponent under `Standing f`.
* Section 3 `2/9` concentration exponent, `V_n = O(n^{2/3})`, and lower bound
  `Q_n(r) ≥ c_r n^{-1/3}` under finite first moment `∫_0^∞ u f(u) du < ∞`.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Critical.General

noncomputable section

/-- Standing assumptions on the displacement function `f` (Section 1). -/
structure Standing (f : ℝ → ℝ) : Prop where
  nonneg : ∀ d, 0 ≤ d → 0 ≤ f d
  anti : AntitoneOn f (Ici 0)
  lip : ∀ x y, 0 ≤ x → 0 ≤ y → |f x - f y| ≤ |x - y|
  pos0 : 0 < f 0
  integrable : IntegrableOn f (Ici 0) volume

/-- Extra first-moment assumption for the `2/9` exponent and `n^{-1/3}` lower bound (Section 3). -/
structure FirstMoment (f : ℝ → ℝ) : Prop extends Standing f where
  integrable_mul : IntegrableOn (fun u => u * f u) (Ici 0) volume

/-- The series-parallel resistance displacement `f_res(d) = log(1 + e^{-d})`. -/
def fRes (d : ℝ) : ℝ := Real.log (1 + Real.exp (-d))

def Sf (f : ℝ → ℝ) (x y : ℝ) : ℝ := max x y + f |x - y|
def Pf (f : ℝ → ℝ) (x y : ℝ) : ℝ := min x y - f |x - y|
def nodef (f : ℝ → ℝ) (b : Bool) (x y : ℝ) : ℝ := if b then Sf f x y else Pf f x y

lemma Sf_sym (f : ℝ → ℝ) (x y : ℝ) : Sf f x y = Sf f y x := by
  simp [Sf, max_comm, abs_sub_comm]

lemma Pf_sym (f : ℝ → ℝ) (x y : ℝ) : Pf f x y = Pf f y x := by
  simp [Pf, min_comm, abs_sub_comm]

lemma Sf_shift (f : ℝ → ℝ) (x y r : ℝ) : Sf f (x + r) (y + r) = Sf f x y + r := by
  simp only [Sf, max_add_add_right, add_sub_add_right_eq_sub]
  ring

lemma Pf_shift (f : ℝ → ℝ) (x y r : ℝ) : Pf f (x + r) (y + r) = Pf f x y + r := by
  simp only [Pf, min_add_add_right, add_sub_add_right_eq_sub]
  ring

lemma nodef_shift (f : ℝ → ℝ) (b : Bool) (x y r : ℝ) :
    nodef f b (x + r) (y + r) = nodef f b x y + r := by
  cases b <;> simp [nodef, Sf_shift, Pf_shift]

lemma Pf_neg (f : ℝ → ℝ) (x y : ℝ) : Pf f x y = -Sf f (-x) (-y) := by
  unfold Pf Sf
  have h : |-x - -y| = |x - y| := by
    rw [show -x - -y = -(x - y) by ring, abs_neg]
  rw [h]
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma nodef_neg (f : ℝ → ℝ) (b : Bool) (x y : ℝ) :
    nodef f (!b) (-x) (-y) = -nodef f b x y := by
  cases b
  · simp [nodef, Pf_neg]
  · simp [nodef, Pf_neg]

lemma Sf_mono_left {f : ℝ → ℝ} (hf : Standing f) {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) (y : ℝ) :
    Sf f x₁ y ≤ Sf f x₂ y := by
  unfold Sf
  have hlip : f |x₁ - y| - f |x₂ - y| ≤ |(|x₁ - y| - |x₂ - y|)| :=
    (le_abs_self _).trans (hf.lip _ _ (abs_nonneg _) (abs_nonneg _))
  have htri : |(|x₁ - y| - |x₂ - y|)| ≤ |(x₁ - y) - (x₂ - y)| :=
    abs_abs_sub_abs_le_abs_sub (x₁ - y) (x₂ - y)
  have hsub : |(x₁ - y) - (x₂ - y)| = x₂ - x₁ := by
    rw [show (x₁ - y) - (x₂ - y) = -(x₂ - x₁) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr h)]
  rcases le_total x₁ y with h1 | h1 <;> rcases le_total x₂ y with h2 | h2
  · have hanti : f |x₁ - y| ≤ f |x₂ - y| := by
      apply hf.anti (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _))
      rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2)]
      linarith
    rw [max_eq_right h1, max_eq_right h2]
    linarith
  · rw [max_eq_right h1, max_eq_left h2]
    have hlip2 : f |x₁ - y| - f |x₂ - y| ≤ x₂ - y := by
      rcases le_total |x₁ - y| |x₂ - y| with hd | hd
      · have h3 : abs (f |x₁ - y| - f |x₂ - y|) ≤ abs (|x₁ - y| - |x₂ - y|) :=
          hf.lip |x₁ - y| |x₂ - y| (abs_nonneg _) (abs_nonneg _)
        have h4 : abs (|x₁ - y| - |x₂ - y|) = |x₂ - y| - |x₁ - y| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hd)]; ring
        have habs2 : |x₂ - y| = x₂ - y := abs_of_nonneg (sub_nonneg.mpr h2)
        linarith [(le_abs_self _).trans h3, abs_nonneg (x₁ - y)]
      · linarith [hf.anti (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) hd]
    linarith
  · have hx : x₁ = x₂ := by linarith
    subst hx; exact le_refl _
  · rw [max_eq_left h1, max_eq_left h2]
    linarith

lemma Sf_mono {f : ℝ → ℝ} (hf : Standing f) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    Sf f x₁ y₁ ≤ Sf f x₂ y₂ :=
  (Sf_mono_left hf hx y₁).trans (by rw [Sf_sym, Sf_sym f x₂]; exact Sf_mono_left hf hy x₂)

lemma Pf_mono {f : ℝ → ℝ} (hf : Standing f) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    Pf f x₁ y₁ ≤ Pf f x₂ y₂ := by
  rw [Pf_neg, Pf_neg]
  exact neg_le_neg (Sf_mono hf (neg_le_neg hx) (neg_le_neg hy))

lemma nodef_mono {f : ℝ → ℝ} (hf : Standing f) (b : Bool) {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) : nodef f b x₁ y₁ ≤ nodef f b x₂ y₂ := by
  cases b
  · exact Pf_mono hf hx hy
  · exact Sf_mono hf hx hy

lemma Sf_res_eq (x y : ℝ) : Sf fRes x y = Critical.S x y := by
  unfold Sf fRes Critical.S
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), show -(x - y) = y - x by ring]
    have h1 : Real.exp y * (1 + Real.exp (-(y - x))) = Real.exp x + Real.exp y := by
      rw [mul_add, mul_one, ← Real.exp_add]; ring_nf
    rw [← h1, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    have h1 : Real.exp x * (1 + Real.exp (-(x - y))) = Real.exp x + Real.exp y := by
      rw [mul_add, mul_one, ← Real.exp_add]; ring_nf
    rw [← h1, Real.log_mul (by positivity) (by positivity), Real.log_exp]

lemma Pf_res_eq (x y : ℝ) : Pf fRes x y = -Critical.S (-x) (-y) := by
  rw [Pf_neg, Sf_res_eq]

lemma nodef_res_eq (b : Bool) (x y : ℝ) : nodef fRes b x y = Critical.node b x y := by
  cases b <;> simp [nodef, Critical.node, Sf_res_eq, Pf_res_eq]

/-- `fRes` satisfies both `Standing` and `FirstMoment`. -/
lemma fRes_le_exp (d : ℝ) : fRes d ≤ Real.exp (-d) := by
  unfold fRes
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-d) by positivity)]

lemma fRes_nonneg (d : ℝ) : 0 ≤ fRes d :=
  Real.log_nonneg (by linarith [Real.exp_pos (-d)])

lemma fRes_firstMoment : FirstMoment fRes := by
  have hcont : Continuous fRes := by
    unfold fRes
    refine Continuous.log (continuous_const.add (Real.continuous_exp.comp continuous_neg)) ?_
    intro x; positivity
  have hanti : Antitone fRes := fun x y h =>
    Real.log_le_log (by positivity) (add_le_add_left (Real.exp_le_exp.mpr (neg_le_neg h)) 1)
  have hlip : ∀ x y : ℝ, |fRes x - fRes y| ≤ |x - y| := by
    intro x y
    wlog hxy : x ≤ y generalizing x y
    · rw [abs_sub_comm, abs_sub_comm x y]
      exact this y x (le_of_not_ge hxy)
    have hle : fRes y ≤ fRes x := hanti hxy
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    have : fRes x ≤ fRes y + (y - x) := by
      unfold fRes
      rw [← Real.log_exp (y - x), ← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log (by positivity)
      rw [add_mul, one_mul, ← Real.exp_add, show -y + (y - x) = -x by ring]
      have : 1 ≤ Real.exp (y - x) := Real.one_le_exp (sub_nonneg.mpr hxy)
      linarith
    linarith
  have hint_exp : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ici 0) volume := by
    simpa [Ioi, IntegrableOn] using
      (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)).congr_set_ae Ioi_ae_eq_Ici.symm
  have hint : IntegrableOn fRes (Ici 0) volume := by
    refine hint_exp.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (fRes_nonneg u)]
    exact fRes_le_exp u
  have hint_mul : IntegrableOn (fun u => u * fRes u) (Ici 0) volume := by
    have hdom : IntegrableOn (fun u : ℝ => 2 * Real.exp (-(1/2 : ℝ) * u)) (Ici 0) volume := by
      have h1 : IntegrableOn (fun u : ℝ => Real.exp (-(1/2 : ℝ) * u)) (Ici 0) volume := by
        simpa [IntegrableOn] using
          (integrableOn_exp_mul_Ioi (a := -(1/2 : ℝ)) (by norm_num) (0 : ℝ)).congr_set_ae
            Ioi_ae_eq_Ici.symm
      exact h1.const_mul 2
    refine hdom.mono' (continuous_id.mul hcont).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    have hu0 : 0 ≤ u := hu
    rw [Real.norm_of_nonneg (mul_nonneg hu0 (fRes_nonneg u))]
    have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
    have h2 : u * Real.exp (-u) ≤ 2 * Real.exp (-(1/2 : ℝ) * u) := by
      have he : Real.exp (-u) = Real.exp (-(u / 2)) * Real.exp (-(1/2 : ℝ) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      linarith
    exact (mul_le_mul_of_nonneg_left (fRes_le_exp u) hu0).trans h2
  exact {
    nonneg := fun d _ => fRes_nonneg d
    anti := fun x _ y _ h => hanti h
    lip := fun x y _ _ => hlip x y
    pos0 := by unfold fRes; rw [neg_zero, Real.exp_zero]; exact Real.log_pos (by norm_num)
    integrable := hint
    integrable_mul := hint_mul
  }

/-! ### Elementary integral bounds from `Standing` and `FirstMoment` -/

lemma Standing.mul_le_integral {f : ℝ → ℝ} (hf : Standing f) {d : ℝ} (hd : 0 ≤ d) :
    d * f d ≤ ∫ u in Ici (0 : ℝ), f u := by
  have hsub : Icc (0 : ℝ) d ⊆ Ici (0 : ℝ) := fun u hu => hu.1
  have h1 : ∫ u in Icc (0 : ℝ) d, f d ≤ ∫ u in Icc (0 : ℝ) d, f u := by
    refine setIntegral_mono_on (integrableOn_const.mpr (Or.inr measure_Icc_lt_top))
      (hf.integrable.mono_set hsub) measurableSet_Icc ?_
    intro u hu
    exact hf.anti hu.1 hd hu.2
  have h2 : ∫ u in Icc (0 : ℝ) d, f u ≤ ∫ u in Ici (0 : ℝ), f u :=
    setIntegral_mono_set hf.integrable
      (ae_restrict_of_forall_mem measurableSet_Ici fun u hu => hf.nonneg u hu)
      (Eventually.of_forall hsub)
  have h3 : ∫ u in Icc (0 : ℝ) d, f d = d * f d := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hd, sub_zero]
  linarith

lemma Standing.sq_gain_bound {f : ℝ → ℝ} (hf : Standing f) {d : ℝ} (hd : 0 ≤ d) :
    d * f d + (f d)^2 ≤ (∫ u in Ici (0 : ℝ), f u) + (f 0)^2 := by
  have h1 := hf.mul_le_integral hd
  have h2 : f d ≤ f 0 := hf.anti (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hd) hd
  have h3 : (f d)^2 ≤ (f 0)^2 := sq_le_sq' (by linarith [hf.nonneg d hd, hf.pos0]) h2
  linarith

/-- Discretized tail summability for any nonincreasing integrable function on `[0, ∞)`. -/
lemma summable_nat_of_antitone_integrable {g : ℝ → ℝ} (hnn : ∀ u, 0 ≤ u → 0 ≤ g u)
    (hanti : AntitoneOn g (Ici 0)) (hint : IntegrableOn g (Ici 0) volume)
    {w : ℝ} (hw : 0 < w) :
    Summable (fun k : ℕ => g ((k : ℝ) * w)) := by
  have hstep : ∀ k : ℕ, w * g (((k : ℕ) + 1 : ℕ) * w) ≤ ∫ u in Icc ((k : ℝ) * w) (((k : ℕ) + 1 : ℕ) * w), g u := by
    intro k
    have hle : (k : ℝ) * w ≤ ((k + 1 : ℕ) : ℝ) * w := by push_cast; nlinarith
    have hsub : Icc ((k : ℝ) * w) (((k + 1 : ℕ) : ℝ) * w) ⊆ Ici (0 : ℝ) := fun u hu =>
      le_trans (by positivity) hu.1
    have hc : ∫ u in Icc ((k : ℝ) * w) (((k + 1 : ℕ) : ℝ) * w), g (((k + 1 : ℕ) : ℝ) * w) =
        w * g (((k + 1 : ℕ) : ℝ) * w) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hle]
      congr 1; push_cast; ring
    rw [← hc]
    refine setIntegral_mono_on (integrableOn_const.mpr (Or.inr measure_Icc_lt_top))
      (hint.mono_set hsub) measurableSet_Icc ?_
    intro u hu
    exact hanti (hsub hu) (mem_Ici.mpr (by positivity)) hu.2
  have hsum_bdd : ∀ N : ℕ, ∑ k ∈ Finset.range N, w * g (((k + 1 : ℕ) : ℝ) * w) ≤
      ∫ u in Ici (0 : ℝ), g u := by
    intro N
    have h2 : ∑ k ∈ Finset.range N, ∫ u in Ioc ((k : ℝ) * w) (((k + 1 : ℕ) : ℝ) * w), g u =
        ∫ u in Ioc (0 : ℝ) ((N : ℝ) * w), g u := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have ha : (0 : ℝ) ≤ (m : ℝ) * w := by positivity
        have hb : (m : ℝ) * w ≤ ((m + 1 : ℕ) : ℝ) * w := by push_cast; nlinarith
        have hsub1 : Ioc (0 : ℝ) ((m : ℝ) * w) ⊆ Ici (0 : ℝ) := fun u hu => hu.1.le
        have hsub2 : Ioc ((m : ℝ) * w) (((m + 1 : ℕ) : ℝ) * w) ⊆ Ici (0 : ℝ) :=
          fun u hu => le_trans ha hu.1.le
        rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl _)) measurableSet_Ioc
          (hint.mono_set hsub1) (hint.mono_set hsub2), Ioc_union_Ioc_eq_Ioc ha hb]
    have h1 : ∑ k ∈ Finset.range N, w * g (((k + 1 : ℕ) : ℝ) * w) ≤
        ∑ k ∈ Finset.range N, ∫ u in Ioc ((k : ℝ) * w) (((k + 1 : ℕ) : ℝ) * w), g u := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]
      exact hstep k
    have h3 : ∫ u in Ioc (0 : ℝ) ((N : ℝ) * w), g u ≤ ∫ u in Ici (0 : ℝ), g u :=
      setIntegral_mono_set hint
        (ae_restrict_of_forall_mem measurableSet_Ici fun u hu => hnn u hu)
        (Eventually.of_forall fun u hu => hu.1.le)
    linarith
  have hs1 : Summable (fun k : ℕ => w * g (((k + 1 : ℕ) : ℝ) * w)) :=
    summable_of_sum_range_le (fun k => mul_nonneg hw.le (hnn _ (by positivity))) hsum_bdd
  have hs2 : Summable (fun k : ℕ => g (((k + 1 : ℕ) : ℝ) * w)) := by
    simpa [inv_mul_cancel_left₀ hw.ne'] using hs1.mul_left w⁻¹
  exact (summable_nat_add_iff 1).mp hs2

lemma Standing.summable_scaled {f : ℝ → ℝ} (hf : Standing f) {w : ℝ} (hw : 0 < w) :
    Summable (fun k : ℕ => f ((k : ℝ) * w)) :=
  summable_nat_of_antitone_integrable hf.nonneg hf.anti hf.integrable hw

lemma FirstMoment.summable_mul_scaled {f : ℝ → ℝ} (hf : FirstMoment f) {w : ℝ} (hw : 0 < w) :
    Summable (fun k : ℕ => ((k : ℝ) * w) * f ((k : ℝ) * w)) := by
  have hstep : ∀ k : ℕ,
      w * (((k : ℝ) * w) * f (((k + 1 : ℕ) : ℝ) * w)) ≤
        ∫ u in Icc ((k : ℝ) * w) (((k + 1 : ℕ) : ℝ) * w), u * f u := by
    intro k
    have hle : (k : ℝ) * w ≤ ((k + 1 : ℕ) : ℝ) * w := by push_cast; nlinarith
    have hsub : Icc ((k : ℝ) * w) (((k + 1 : ℕ) : ℝ) * w) ⊆ Ici (0 : ℝ) :=
      fun u hu => le_trans (by positivity) hu.1
    have hc : ∫ u in Icc ((k : ℝ) * w) (((k + 1 : ℕ) : ℝ) * w),
          ((k : ℝ) * w) * f (((k + 1 : ℕ) : ℝ) * w) =
        w * (((k : ℝ) * w) * f (((k + 1 : ℕ) : ℝ) * w)) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hle]
      congr 1; push_cast; ring
    rw [← hc]
    refine setIntegral_mono_on (integrableOn_const.mpr (Or.inr measure_Icc_lt_top))
      (hf.integrable_mul.mono_set hsub) measurableSet_Icc ?_
    intro u hu
    exact mul_le_mul hu.1 (hf.anti (hsub hu) (mem_Ici.mpr (by positivity)) hu.2)
      (hf.nonneg _ (by positivity)) (hsub hu)
  have hsum_bdd : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, w * (((k : ℝ) * w) * f (((k + 1 : ℕ) : ℝ) * w)) ≤
        ∫ u in Ici (0 : ℝ), u * f u := by
    intro N
    have h2 : ∑ k ∈ Finset.range N, ∫ u in Ioc ((k : ℝ) * w) (((k + 1 : ℕ) : ℝ) * w), u * f u =
        ∫ u in Ioc (0 : ℝ) ((N : ℝ) * w), u * f u := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have ha : (0 : ℝ) ≤ (m : ℝ) * w := by positivity
        have hb : (m : ℝ) * w ≤ ((m + 1 : ℕ) : ℝ) * w := by push_cast; nlinarith
        have hsub1 : Ioc (0 : ℝ) ((m : ℝ) * w) ⊆ Ici (0 : ℝ) := fun u hu => hu.1.le
        have hsub2 : Ioc ((m : ℝ) * w) (((m + 1 : ℕ) : ℝ) * w) ⊆ Ici (0 : ℝ) :=
          fun u hu => le_trans ha hu.1.le
        rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl _)) measurableSet_Ioc
          (hf.integrable_mul.mono_set hsub1) (hf.integrable_mul.mono_set hsub2),
          Ioc_union_Ioc_eq_Ioc ha hb]
    have h1 : ∑ k ∈ Finset.range N, w * (((k : ℝ) * w) * f (((k + 1 : ℕ) : ℝ) * w)) ≤
        ∑ k ∈ Finset.range N, ∫ u in Ioc ((k : ℝ) * w) (((k + 1 : ℕ) : ℝ) * w), u * f u := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]
      exact hstep k
    have h3 : ∫ u in Ioc (0 : ℝ) ((N : ℝ) * w), u * f u ≤ ∫ u in Ici (0 : ℝ), u * f u :=
      setIntegral_mono_set hf.integrable_mul
        (ae_restrict_of_forall_mem measurableSet_Ici fun u hu => mul_nonneg hu (hf.nonneg u hu))
        (Eventually.of_forall fun u hu => hu.1.le)
    linarith
  have hs1 : Summable (fun k : ℕ => ((k : ℝ) * w) * f (((k + 1 : ℕ) : ℝ) * w)) := by
    have h := summable_of_sum_range_le
      (fun k => mul_nonneg hw.le (mul_nonneg (by positivity) (hf.nonneg _ (by positivity)))) hsum_bdd
    simpa [inv_mul_cancel_left₀ hw.ne'] using h.mul_left w⁻¹
  have hs2 : Summable (fun k : ℕ => w * f (((k + 1 : ℕ) : ℝ) * w)) :=
    ((summable_nat_add_iff 1).mpr (hf.toStanding.summable_scaled hw)).mul_left w
  have hs3 : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * w) * f (((k + 1 : ℕ) : ℝ) * w)) := by
    have heq : (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * w) * f (((k + 1 : ℕ) : ℝ) * w)) =
        fun k : ℕ => ((k : ℝ) * w) * f (((k + 1 : ℕ) : ℝ) * w) + w * f (((k + 1 : ℕ) : ℝ) * w) := by
      ext k; push_cast; ring
    rw [heq]
    exact hs1.add hs2
  have hs4 : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) * w) * f (((k + 1 : ℕ) : ℝ) * w)) := hs3
  exact (summable_nat_add_iff (f := fun k : ℕ => ((k : ℝ) * w) * f ((k : ℝ) * w)) 1).mp hs4

/-! ### General tree process on `Critical.History` -/

section Process
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (T : Critical.History μ) (f : ℝ → ℝ)

/-- Root value at depth `n` under general displacement `f` with zero leaves. -/
def Xf : ℕ → Ω → ℝ
  | 0, _ => 0
  | n + 1, z => nodef f (T.label z) (Xf n (T.left z)) (Xf n (T.right z))

lemma Xf_res (n : ℕ) (z : Ω) : Xf T fRes n z = T.X n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp [Xf, Critical.History.X, ih, nodef_res_eq]

lemma Xf_neg (n : ℕ) (z : Ω) : Xf T f n (T.flip z) = -Xf T f n z := by
  induction n generalizing z with
  | zero => simp [Xf]
  | succ n ih =>
    simp only [Xf, T.fb, T.fl, T.fr, ih, nodef_neg]

lemma supportF (n : ℕ) : (range (Xf T f n)).Finite := by
  induction n with
  | zero =>
    apply (finite_singleton (0 : ℝ)).subset
    rintro _ ⟨z, rfl⟩; rfl
  | succ n ih =>
    apply ((ih.image2 (nodef f true) ih).union (ih.image2 (nodef f false) ih)).subset
    rintro _ ⟨z, rfl⟩
    cases h : T.label z
    · right; exact ⟨Xf T f n (T.left z), mem_range_self _, Xf T f n (T.right z), mem_range_self _, by simp [Xf, h]⟩
    · left; exact ⟨Xf T f n (T.left z), mem_range_self _, Xf T f n (T.right z), mem_range_self _, by simp [Xf, h]⟩

lemma mXf (hf : Standing f) (n : ℕ) : Measurable (Xf T f n) := by
  have hc : ContinuousOn f (Ici 0) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy hxy => ?_⟩
    exact (hf.lip y x hy hx).trans_lt (by simpa [Real.dist_eq] using hxy)
  have hfc : Continuous (fun d : ℝ => f |d|) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hxy => ?_⟩
    have h1 := hf.lip |y| |x| (abs_nonneg _) (abs_nonneg _)
    have h2 := abs_abs_sub_abs_le_abs_sub y x
    exact (h1.trans h2).trans_lt (by simpa [Real.dist_eq] using hxy)
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have a := ih.comp T.ml
    have b := ih.comp T.mr
    have hd : Measurable (fun z => f |Xf T f n (T.left z) - Xf T f n (T.right z)|) :=
      hfc.measurable.comp (a.sub b)
    exact Measurable.ite (T.mb (measurableSet_singleton true))
      ((a.max b).add hd) ((a.min b).sub hd)

def ptsF (n : ℕ) : Finset ℝ := (supportF T f n).toFinset
lemma memF (n : ℕ) (z : Ω) : Xf T f n z ∈ ptsF T f n := by simp [ptsF, mem_range_self]
def atomF (n : ℕ) (x : ℝ) : Set Ω := {z | Xf T f n z = x}
def EF (n : ℕ) (g : ℝ → ℝ) : ℝ := ∑ x ∈ ptsF T f n, μ.real (atomF T f n x) * g x
def avgF (g : ℝ → ℝ) (x y : ℝ) : ℝ := (g (Sf f x y) + g (Pf f x y)) / 2

lemma avgF_sym (g : ℝ → ℝ) (x y : ℝ) : avgF f g x y = avgF f g y x := by
  simp [avgF, Sf_sym, Pf_sym]

lemma matomF (hf : Standing f) (n : ℕ) (x : ℝ) : MeasurableSet (atomF T f n x) :=
  (mXf T f hf n) (measurableSet_singleton x)

lemma uniqF (n : ℕ) (z : Ω) : ∃! x, x ∈ ptsF T f n ∧ z ∈ atomF T f n x :=
  ⟨_, ⟨memF T f n z, rfl⟩, fun _ h => Eq.symm h.2⟩

lemma coeffF (n : ℕ) (g : ℝ → ℝ) (p : Set Ω) (v : ℝ) (hp : ∀ z ∈ p, Xf T f n z = v) :
    (∑ x ∈ ptsF T f n, μ.real (p ∩ atomF T f n x) * g x) = μ.real p * g v := by
  rcases p.eq_empty_or_nonempty with he | ⟨z, hz⟩
  · simp [he]
  rw [Finset.sum_eq_single_of_mem v (hp z hz ▸ memF T f n z)]
  · rw [inter_eq_left.mpr (show p ⊆ atomF T f n v from fun y hy => hp y hy)]
  · intro x _ h
    have g0 : p ∩ atomF T f n x = ∅ := Set.eq_empty_iff_forall_not_mem.mpr fun y hy =>
      h ((show Xf T f n y = x from hy.2).symm.trans (hp y hy.1))
    simp [g0]

lemma monoEF (n : ℕ) {g₁ g₂ : ℝ → ℝ} (h : ∀ x ∈ ptsF T f n, g₁ x ≤ g₂ x) :
    EF T f n g₁ ≤ EF T f n g₂ :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) measureReal_nonneg

lemma swapEF (m n : ℕ) (g : ℝ → ℝ → ℝ) :
    EF T f m (fun x => EF T f n (g x)) = EF T f n (fun y => EF T f m (fun x => g x y)) := by
  simp only [EF, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

lemma addEF (n : ℕ) (g₁ g₂ : ℝ → ℝ) :
    EF T f n (fun x => g₁ x + g₂ x) = EF T f n g₁ + EF T f n g₂ := by
  simp [EF, mul_add, Finset.sum_add_distrib]

lemma subEF (n : ℕ) (g₁ g₂ : ℝ → ℝ) :
    EF T f n (fun x => g₁ x - g₂ x) = EF T f n g₁ - EF T f n g₂ := by
  simp [EF, mul_sub, Finset.sum_sub_distrib]

lemma mulEF (n : ℕ) (a : ℝ) (g : ℝ → ℝ) :
    EF T f n (fun x => a * g x) = a * EF T f n g := by
  simp [EF, Finset.mul_sum, mul_left_comm]

lemma divEF (n : ℕ) (g : ℝ → ℝ) (a : ℝ) :
    EF T f n (fun x => g x / a) = EF T f n g / a := by
  simp [EF, Finset.sum_div, mul_div_assoc]

variable [IsProbabilityMeasure μ]

lemma expectF (hf : Standing f) (n : ℕ) (A : Set ℝ) [DecidablePred (· ∈ A)] (ma : MeasurableSet A) :
    μ.real {z | Xf T f n z ∈ A} = EF T f n (fun x => if x ∈ A then 1 else 0) := by
  change μ.real (Xf T f n ⁻¹' A) = _
  rw [Critical.History.partition (ptsF T f n) (atomF T f n) (matomF T f hf n) (uniqF T f n) _
    (mXf T f hf n ma)]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  by_cases h : x ∈ A
  · rw [if_pos h, mul_one, inter_eq_left.mpr]
    intro z hz
    change Xf T f n z ∈ A
    rwa [show Xf T f n z = x from hz]
  · rw [if_neg h, mul_zero, ← measureReal_empty (μ := μ)]
    congr 1
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro z hz
    exact h ((show Xf T f n z = x from hz.1) ▸ (show Xf T f n z ∈ A from hz.2))

lemma constEF (hf : Standing f) (n : ℕ) (a : ℝ) : EF T f n (fun _ => a) = a := by
  have h := Critical.History.partition (μ := μ) (ptsF T f n) (atomF T f n) (matomF T f hf n)
    (uniqF T f n) _ MeasurableSet.univ
  simp only [inter_univ, measureReal_univ_eq_one] at h
  rw [EF, ← Finset.sum_mul, ← h, one_mul]

lemma updateF (hf : Standing f) (n : ℕ) (g : ℝ → ℝ) :
    EF T f (n + 1) g = EF T f n (fun x => EF T f n (avgF f g x)) := by
  let A := fun p : Bool × ℝ × ℝ => T.pair p.1 (atomF T f n p.2.1) (atomF T f n p.2.2)
  let s := (Finset.univ : Finset Bool) ×ˢ (ptsF T f n ×ˢ ptsF T f n)
  have ma : ∀ p, MeasurableSet (A p) := fun p =>
    (T.mb (measurableSet_singleton p.1)).inter
      ((T.ml (matomF T f hf n p.2.1)).inter (T.mr (matomF T f hf n p.2.2)))
  have u : ∀ z, ∃! p, p ∈ s ∧ z ∈ A p := by
    intro z
    refine ⟨(T.label z, Xf T f n (T.left z), Xf T f n (T.right z)),
      ⟨by simp [s, memF], rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨b, x, y⟩ ⟨_, e, l, r⟩
    exact Prod.ext e.symm (Prod.ext (Eq.symm l) (Eq.symm r))
  have gval (p : Bool × ℝ × ℝ) (z) (hz : z ∈ A p) :
      Xf T f (n + 1) z = nodef f p.1 p.2.1 p.2.2 := by
    rw [Xf, hz.1, show Xf T f n (T.left z) = _ from hz.2.1,
      show Xf T f n (T.right z) = _ from hz.2.2]
  have e (x : ℝ) := Critical.History.partition (μ := μ) s A ma u _ (matomF T f hf (n + 1) x)
  unfold EF
  simp_rw [e, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [fun p => coeffF T f (n + 1) g (A p) _ (gval p)]
  have eq (p : Bool × ℝ × ℝ) : μ.real (A p) =
      μ.real (atomF T f n p.2.1) * μ.real (atomF T f n p.2.2) / 2 :=
    T.rect _ _ _ (matomF T f hf ..) (matomF T f hf ..)
  simp_rw [eq]
  simp only [s, Finset.sum_product, Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp [nodef, avgF]
  ring

/-! ### Distribution function `Ff`, concentration function `Qf`, and nonexpansion -/

def Ff (n : ℕ) (t : ℝ) : ℝ := μ.real {z | Xf T f n z ≤ t}
def winF (r : ℝ) (n : ℕ) (t : ℝ) : Set Ω := {z | t - r < Xf T f n z ∧ Xf T f n z ≤ t}
def Qf (n : ℕ) (r : ℝ) : ℝ := sSup (range fun t => μ.real (winF T f r n t))

lemma winF_le_Qf (n : ℕ) (r t : ℝ) : μ.real (winF T f r n t) ≤ Qf T f n r := by
  apply le_csSup _ (mem_range_self t)
  exact ⟨1, by rintro _ ⟨x, rfl⟩; exact measureReal_le_one⟩

lemma Qf_nonneg (n : ℕ) (r : ℝ) : 0 ≤ Qf T f n r :=
  measureReal_nonneg.trans (winF_le_Qf T f n r 0)

lemma Qf_le_one (n : ℕ) (r : ℝ) : Qf T f n r ≤ 1 := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨t, rfl⟩
  exact measureReal_le_one

lemma Qf_mono_r (n : ℕ) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : Qf T f n r₁ ≤ Qf T f n r₂ := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨t, rfl⟩
  refine le_trans ?_ (winF_le_Qf T f n r₂ t)
  exact measureReal_mono fun z hz => ⟨by linarith [hz.1], hz.2⟩

lemma Qf_subadd (n : ℕ) (r₁ r₂ : ℝ) : Qf T f n (r₁ + r₂) ≤ Qf T f n r₁ + Qf T f n r₂ := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨t, rfl⟩
  have hsub : winF T f (r₁ + r₂) n t ⊆ winF T f r₁ n t ∪ winF T f r₂ n (t - r₁) := by
    intro z hz
    by_cases h : t - r₁ < Xf T f n z
    · left; exact ⟨h, hz.2⟩
    · right; exact ⟨by linarith [hz.1], not_lt.mp h⟩
  calc μ.real (winF T f (r₁ + r₂) n t)
      ≤ μ.real (winF T f r₁ n t ∪ winF T f r₂ n (t - r₁)) := measureReal_mono hsub
    _ ≤ μ.real (winF T f r₁ n t) + μ.real (winF T f r₂ n (t - r₁)) := measureReal_union_le _ _
    _ ≤ Qf T f n r₁ + Qf T f n r₂ := add_le_add (winF_le_Qf ..) (winF_le_Qf ..)

lemma Qf_nat_mul (n : ℕ) (k : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    Qf T f n ((k : ℝ) * r) ≤ (k : ℝ) * Qf T f n r := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    apply csSup_le (range_nonempty _)
    rintro _ ⟨t, rfl⟩
    have he : winF T f 0 n t = ∅ := Set.eq_empty_iff_forall_not_mem.mpr fun z hz => by linarith [hz.1, hz.2]
    simp [he]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, add_mul, one_mul]
    exact (Qf_subadd T f n ((k : ℝ) * r) r).trans (add_le_add_right ih _)

lemma winF_eq_EF (hf : Standing f) (r : ℝ) (n : ℕ) (t : ℝ) :
    μ.real (winF T f r n t) = EF T f n (fun x => if t - r < x ∧ x ≤ t then 1 else 0) := by
  classical
  simpa [winF, Ioc] using expectF T f hf n (Ioc (t - r) t) measurableSet_Ioc

lemma cutF (hf : Standing f) (r : ℝ) (hr : 0 < r) (n : ℕ) (g : ℝ → ℝ) (hg : Monotone g) (t : ℝ) :
    EF T f n (fun x => (if g x ≤ t then (1 : ℝ) else 0) - (if g (x + r) ≤ t then 1 else 0)) ≤
      Qf T f n r := by
  let s := (ptsF T f n).filter (fun x => g x ≤ t)
  by_cases h : s.Nonempty
  · obtain ⟨a, ha, hm⟩ := s.exists_max_image id h
    have fa := (Finset.mem_filter.mp ha).2
    apply le_trans _ (winF_le_Qf T f n r a)
    rw [winF_eq_EF T f hf]
    apply monoEF
    intro x hx
    have p (hx' : g x ≤ t) : x ≤ a := hm x (Finset.mem_filter.mpr ⟨hx, hx'⟩)
    have b (hx' : x + r ≤ a) : g (x + r) ≤ t := (hg hx').trans fa
    by_cases gx : g x ≤ t
    · rw [if_pos gx]
      by_cases e : g (x + r) ≤ t
      · rw [if_pos e]; split_ifs <;> norm_num
      · have hgt : a - r < x := by linarith [lt_of_not_ge (mt b e)]
        rw [if_neg e, if_pos ⟨hgt, p gx⟩]; norm_num
    · rw [if_neg gx]
      have hne : ¬ g (x + r) ≤ t := fun hxr => gx ((hg (by linarith)).trans hxr)
      rw [if_neg hne]; split_ifs <;> norm_num
  · apply le_trans _ (Qf_nonneg T f n r)
    rw [← constEF T f hf n 0]
    apply monoEF
    intro x hx
    have gx : ¬ g x ≤ t := fun u => h ⟨x, Finset.mem_filter.mpr ⟨hx, u⟩⟩
    have hne : ¬ g (x + r) ≤ t := fun hxr => gx ((hg (by linarith)).trans hxr)
    rw [if_neg gx, if_neg hne]; norm_num

lemma cutKF (hf : Standing f) (r : ℝ) (hr : 0 < r) (n : ℕ) (t y : ℝ) :
    EF T f n (fun x =>
      avgF f (fun u => if u ≤ t then (1 : ℝ) else 0) x y -
      avgF f (fun u => if u ≤ t then (1 : ℝ) else 0) (x + r) y) ≤ Qf T f n r / 2 := by
  rcases le_or_gt y t with hy | hy
  · have e (x : ℝ) : (if Pf f x y ≤ t then (1 : ℝ) else 0) = 1 := by
      apply if_pos
      have hmin : min x y ≤ y := min_le_right x y
      have hnn : 0 ≤ f |x - y| := hf.nonneg _ (abs_nonneg _)
      unfold Pf; linarith
    simp only [avgF, e, ← sub_div, add_sub_add_right_eq_sub, divEF]
    exact div_le_div_of_nonneg_right
      (cutF T f hf r hr n (fun x => Sf f x y) (fun _ _ h => Sf_mono_left hf h y) t) (by norm_num)
  · have e (x : ℝ) : (if Sf f x y ≤ t then (1 : ℝ) else 0) = 0 := by
      apply if_neg
      have hmax : y ≤ max x y := le_max_right x y
      have hnn : 0 ≤ f |x - y| := hf.nonneg _ (abs_nonneg _)
      unfold Sf; linarith
    simp only [avgF, e, zero_add, ← sub_div, divEF]
    exact div_le_div_of_nonneg_right
      (cutF T f hf r hr n (fun x => Pf f x y) (fun _ _ h => Pf_mono hf h (le_refl y)) t) (by norm_num)

lemma QstepF (hf : Standing f) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    Qf T f (n + 1) r ≤ Qf T f n r := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨t, rfl⟩
  let I : ℝ → ℝ → ℝ := fun s x => if x ≤ s then 1 else 0
  let K : ℝ → ℝ → ℝ → ℝ := fun s x y => avgF f (I s) x y
  have hKshift (x y : ℝ) : K (t - r) x y = K t (x + r) (y + r) := by
    simp only [K, avgF, Sf_shift, Pf_shift, I]
    split_ifs <;> linarith
  have hKsym (x y : ℝ) : K t x y = K t y x := avgF_sym f (I t) x y
  have hW : (fun x => if t - r < x ∧ x ≤ t then (1 : ℝ) else 0) =
      fun x => I t x - I (t - r) x := by
    ext x
    unfold I
    by_cases h : x ≤ t - r
    · rw [if_neg (fun g => (not_lt.mpr h) g.1), if_pos (by linarith), if_pos h]; norm_num
    · simp [not_le.mp h, h]
  have ha : EF T f n (fun x => EF T f n (fun y => K t x y - K t (x + r) y)) ≤ Qf T f n r / 2 := by
    rw [swapEF, ← constEF T f hf n (Qf T f n r / 2)]
    exact monoEF T f n (fun y _ => cutKF T f hf r hr n t y)
  have hb : EF T f n (fun x => EF T f n (fun y => K t (x + r) y - K t (x + r) (y + r))) ≤
      Qf T f n r / 2 := by
    rw [← constEF T f hf n (Qf T f n r / 2)]
    refine monoEF T f n fun x _ => ?_
    simp_rw [hKsym (x + r)]
    exact cutKF T f hf r hr n t (x + r)
  have hwin : μ.real (winF T f r (n + 1) t) =
      EF T f (n + 1) (fun x => if t - r < x ∧ x ≤ t then 1 else 0) :=
    winF_eq_EF T f hf r (n + 1) t
  dsimp only
  rw [hwin, hW, subEF, updateF T f hf, updateF T f hf]
  change EF T f n (fun x => EF T f n (fun y => K t x y)) -
    EF T f n (fun x => EF T f n (fun y => K (t - r) x y)) ≤ Qf T f n r
  simp only [hKshift, subEF] at ha hb ⊢
  linarith

lemma QmonoF (hf : Standing f) (r : ℝ) (hr : 0 < r) {m n : ℕ} (h : m ≤ n) :
    Qf T f n r ≤ Qf T f m r := by
  induction h with
  | refl => exact le_refl _
  | @step k _ ih => exact (QstepF T f hf r hr k).trans ih

/-! ### Three-sample gain, `1/6` exponent, `2/9` exponent, and `n^{-1/3}` lower bound -/

def wf (f : ℝ → ℝ) : ℝ := f 0 / 3
def deltaF (f : ℝ → ℝ) : ℝ := f (wf f) - wf f

lemma wf_pos {f : ℝ → ℝ} (hf : Standing f) : 0 < wf f := by
  unfold wf; linarith [hf.pos0]

lemma deltaF_pos {f : ℝ → ℝ} (hf : Standing f) : 0 < deltaF f := by
  have h1 : |f 0 - f (wf f)| ≤ |0 - wf f| := hf.lip 0 (wf f) (le_refl 0) (wf_pos hf).le
  have h2 : f 0 - f (wf f) ≤ wf f := by
    have := (le_abs_self (f 0 - f (wf f))).trans h1
    simpa [abs_of_pos (wf_pos hf)] using this
  unfold deltaF wf at *
  linarith [hf.pos0]

def VF (n : ℕ) : ℝ := EF T f n (fun x => x^2)
def DF (n : ℕ) : ℝ := EF T f n (fun x => EF T f n (fun y => |x - y|))

lemma VF_nonneg (n : ℕ) : 0 ≤ VF T f n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg (sq_nonneg _)

lemma DF_nonneg (n : ℕ) : 0 ≤ DF T f n :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg measureReal_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg (abs_nonneg _))

lemma VF_zero : VF T f 0 = 0 := by
  unfold VF EF
  apply Finset.sum_eq_zero
  intro x hx
  simp only [ptsF, Finite.mem_toFinset] at hx
  obtain ⟨z, rfl⟩ := hx
  simp [Xf]

lemma DF_zero : DF T f 0 = 0 := by
  unfold DF EF
  apply Finset.sum_eq_zero
  intro x hx
  simp only [ptsF, Finite.mem_toFinset] at hx
  obtain ⟨z, rfl⟩ := hx
  have h0 : ∀ y ∈ ptsF T f 0, |Xf T f 0 z - y| = 0 := by
    intro y hy
    simp only [ptsF, Finite.mem_toFinset] at hy
    obtain ⟨z', rfl⟩ := hy
    simp [Xf]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y hy => by dsimp only; rw [h0 y hy, mul_zero])

lemma DF_sq_le_two_VF (hf : Standing f) (n : ℕ) : (DF T f n)^2 ≤ 2 * VF T f n := by
  -- E[|X-Y|]^2 ≤ E[(X-Y)^2] = E[X^2] + E[Y^2] - 2 E[X]E[Y] = 2 V_n (by symmetry E[X] = 0, or simply ≤ 2(X^2+Y^2))
  -- Wait: for (X-Y)^2 = X^2 + Y^2 - 2XY, we have E[X] = 0 by flip symmetry!
  have hmean : EF T f n (fun x => x) = 0 := by
    have hneg : ∀ x, μ.real (atomF T f n (-x)) = μ.real (atomF T f n x) := by
      intro x
      have heq : T.flip ⁻¹' atomF T f n (-x) = atomF T f n x := by
        ext z; simp [atomF, Xf_neg]
      rw [← T.law _ (matomF T f hf n (-x)), heq]
    have hpts : ∀ x ∈ ptsF T f n, -x ∈ ptsF T f n := by
      intro x hx
      simp only [ptsF, Finite.mem_toFinset] at hx ⊢
      obtain ⟨z, rfl⟩ := hx
      exact ⟨T.flip z, Xf_neg T f n z⟩
    have hsum : EF T f n (fun x => x) = EF T f n (fun x => -x) := by
      unfold EF
      refine Finset.sum_bij (fun x _ => -x) hpts (fun _ _ _ _ h => neg_inj.mp h) ?_ ?_
      · intro x hx; exact ⟨-x, hpts x hx, neg_neg x⟩
      · intro x _; rw [hneg x]; ring
    have hnegE : EF T f n (fun x => -x) = -EF T f n (fun x => x) := by
      simp [EF, Finset.sum_neg_distrib]
    linarith
  have hcs (x y : ℝ) : 2 * DF T f n * |x - y| ≤ (DF T f n)^2 + (x - y)^2 := by
    nlinarith [sq_nonneg (DF T f n - |x - y|), sq_abs (x - y)]
  have h1 : EF T f n (fun x => EF T f n (fun y => 2 * DF T f n * |x - y|)) ≤
      EF T f n (fun x => EF T f n (fun y => (DF T f n)^2 + (x - y)^2)) :=
    monoEF T f n fun x _ => monoEF T f n fun y _ => hcs x y
  have h2 : EF T f n (fun x => EF T f n (fun y => (x - y)^2)) = 2 * VF T f n := by
    have hinner : ∀ x : ℝ, EF T f n (fun y => (x - y)^2) =
        x^2 + VF T f n - 2 * x * EF T f n (fun y => y) := by
      intro x
      have hfn : (fun y => (x - y)^2) = fun y => (x^2 + y^2) - (2 * x) * y := by ext y; ring
      rw [hfn, subEF, addEF, constEF T f hf, mulEF]; rfl
    simp_rw [hinner, hmean, mul_zero, sub_zero, addEF, constEF T f hf]
    unfold VF; ring
  simp only [mulEF, addEF, constEF T f hf] at h1
  rw [h2] at h1
  unfold DF at *
  nlinarith

lemma avgF_sq_gain (x y : ℝ) :
    avgF f (fun a => a^2) x y = (x^2 + y^2) / 2 + |x - y| * f |x - y| + (f |x - y|)^2 := by
  wlog h : x ≤ y generalizing x y
  · rw [avgF_sym, add_comm (x^2), abs_sub_comm]
    exact this y x (le_of_not_ge h)
  have habs : |x - y| = y - x := by rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
  unfold avgF Sf Pf
  rw [max_eq_right h, min_eq_left h, habs]
  ring

lemma VF_step_bound (hf : Standing f) (n : ℕ) :
    VF T f (n + 1) ≤ VF T f n + ((∫ u in Ici (0 : ℝ), f u) + (f 0)^2) := by
  unfold VF
  rw [updateF T f hf]
  have hpt : ∀ x y : ℝ, avgF f (fun a => a^2) x y ≤
      (x^2 + y^2) / 2 + ((∫ u in Ici (0 : ℝ), f u) + (f 0)^2) := fun x y => by
    rw [avgF_sq_gain]
    linarith [hf.sq_gain_bound (abs_nonneg (x - y))]
  refine (monoEF T f n fun x _ => monoEF T f n fun y _ => hpt x y).trans ?_
  simp only [addEF, divEF, constEF T f hf]
  linarith

lemma VF_linear (hf : Standing f) (n : ℕ) :
    VF T f n ≤ ((∫ u in Ici (0 : ℝ), f u) + (f 0)^2) * n := by
  induction n with
  | zero => simp [VF_zero]
  | succ n ih =>
    push_cast
    linarith [VF_step_bound T f hf n]

lemma avgF_dist_ge {f : ℝ → ℝ} (hf : Standing f) (x y z : ℝ) :
    (|x - z| + |y - z|) / 2 ≤ avgF f (fun u => |u - z|) x y := by
  wlog h : x ≤ y generalizing x y
  · rw [avgF_sym, add_comm |x - z|]
    exact this y x (le_of_not_ge h)
  unfold avgF Sf Pf
  rw [max_eq_right h, min_eq_left h]
  have hnn : 0 ≤ f |x - y| := hf.nonneg _ (abs_nonneg _)
  have h1 := le_abs_self (y + f |x - y| - z)
  have h2 := neg_le_abs (y + f |x - y| - z)
  have h3 := le_abs_self (x - f |x - y| - z)
  have h4 := neg_le_abs (x - f |x - y| - z)
  rw [abs_eq_max_neg, abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

lemma avgF_dist_gain_win {f : ℝ → ℝ} (hf : Standing f) (t x y z : ℝ)
    (hx : t - wf f < x ∧ x ≤ t) (hy : t - wf f < y ∧ y ≤ t) (hz : t - wf f < z ∧ z ≤ t) :
    (|x - z| + |y - z|) / 2 + deltaF f ≤ avgF f (fun u => |u - z|) x y := by
  wlog h : x ≤ y generalizing x y
  · rw [avgF_sym, add_comm |x - z|]
    exact this y x hy hx (le_of_not_ge h)
  have hd : |x - y| ≤ wf f := by
    rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith [hx.1, hy.2]
  have hfd : f (wf f) ≤ f |x - y| := hf.anti (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (wf_pos hf).le) hd
  have hxz : |x - z| ≤ wf f := abs_le.mpr ⟨by linarith [hx.1, hz.2], by linarith [hx.2, hz.1]⟩
  have hyz : |y - z| ≤ wf f := abs_le.mpr ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.1]⟩
  unfold avgF Sf Pf deltaF
  rw [max_eq_right h, min_eq_left h]
  linarith [le_abs_self (y + f |x - y| - z), neg_le_abs (x - f |x - y| - z)]

lemma moveF (hf : Standing f) (n : ℕ) (z : ℝ) :
    EF T f n (fun x => |x - z|) ≤ EF T f (n + 1) (fun x => |x - z|) := by
  rw [updateF T f hf]
  refine le_trans ?_ (monoEF T f n fun x _ => monoEF T f n fun y _ => avgF_dist_ge hf x y z)
  simp only [divEF, addEF, constEF T f hf]
  linarith

lemma stepDF_win (hf : Standing f) (n : ℕ) (t : ℝ) :
    DF T f n + deltaF f * μ.real (winF T f (wf f) n t)^3 ≤ DF T f (n + 1) := by
  let W : ℝ → ℝ := fun u => if t - wf f < u ∧ u ≤ t then 1 else 0
  have hpt (x y z : ℝ) :
      (|x - z| + |y - z|) / 2 + deltaF f * (W z * (W x * W y)) ≤
        avgF f (fun u => |u - z|) x y := by
    unfold W
    split_ifs with hz hx hy
    · simpa using avgF_dist_gain_win hf t x y z hx hy hz
    all_goals simpa using avgF_dist_ge hf x y z
  have hstep1 (z : ℝ) :
      EF T f n (fun x => |x - z|) + deltaF f * (W z * (EF T f n W * EF T f n W)) ≤
        EF T f (n + 1) (fun x => |x - z|) := by
    rw [updateF T f hf]
    have h1 := monoEF T f n fun x _ => monoEF T f n fun y _ => hpt x y z
    have hlhs : EF T f n (fun x => EF T f n (fun y =>
        (|x - z| + |y - z|) / 2 + deltaF f * (W z * (W x * W y)))) =
        EF T f n (fun x => |x - z|) + deltaF f * (W z * (EF T f n W * EF T f n W)) := by
      have h1' : ∀ x : ℝ, EF T f n (fun y => (|x - z| + |y - z|) / 2 + deltaF f * (W z * (W x * W y))) =
          (|x - z| + EF T f n (fun y => |y - z|)) / 2 + deltaF f * (W z * (W x * EF T f n W)) := by
        intro x
        rw [addEF, divEF, addEF, constEF T f hf, mulEF, mulEF, mulEF]
      simp_rw [h1']
      rw [addEF, divEF, addEF, constEF T f hf, mulEF, mulEF]
      have hcomm : (fun x => W x * EF T f n W) = fun x => EF T f n W * W x := funext fun x => mul_comm _ _
      rw [hcomm, mulEF]; ring
    linarith [h1, hlhs]
  have h2 := monoEF T f n fun z _ => hstep1 z
  have hlhs2 : EF T f n (fun z => EF T f n (fun x => |x - z|) +
      deltaF f * (W z * (EF T f n W * EF T f n W))) =
      DF T f n + deltaF f * (EF T f n W)^3 := by
    simp_rw [addEF, mulEF]
    have hswap : EF T f n (fun z => EF T f n (fun x => |x - z|)) = DF T f n := by
      rw [swapEF]; unfold DF; rfl
    have hmul : EF T f n (fun z => W z * (EF T f n W * EF T f n W)) = (EF T f n W)^3 := by
      have : EF T f n (fun z => (EF T f n W * EF T f n W) * W z) =
          (EF T f n W * EF T f n W) * EF T f n W := mulEF T f n _ W
      have hcomm : (fun z => W z * (EF T f n W * EF T f n W)) =
          fun z => (EF T f n W * EF T f n W) * W z := funext fun z => mul_comm _ _
      rw [hcomm, this]; ring
    rw [hswap, hmul]
  have h3 : EF T f n (fun z => EF T f (n + 1) (fun x => |x - z|)) ≤ DF T f (n + 1) := by
    rw [swapEF]
    exact monoEF T f (n + 1) fun x _ => by
      simpa only [abs_sub_comm] using moveF T f hf n x
  have hW : EF T f n W = μ.real (winF T f (wf f) n t) := (winF_eq_EF T f hf (wf f) n t).symm
  rw [hlhs2, hW] at h2
  exact h2.trans h3

lemma stepDF_Q (hf : Standing f) (n : ℕ) :
    DF T f n + deltaF f * (Qf T f n (wf f))^3 ≤ DF T f (n + 1) := by
  have hpos := deltaF_pos hf
  have hQ0 := Qf_nonneg T f n (wf f)
  have hle : (Qf T f n (wf f))^3 ≤ (DF T f (n + 1) - DF T f n) / deltaF f := by
    have hroot : Qf T f n (wf f) ≤ ((DF T f (n + 1) - DF T f n) / deltaF f) ^ (1 / 3 : ℝ) := by
      apply csSup_le (range_nonempty _)
      rintro _ ⟨t, rfl⟩
      have ht := stepDF_win T f hf n t
      have h1 : μ.real (winF T f (wf f) n t) ^ 3 ≤ (DF T f (n + 1) - DF T f n) / deltaF f := by
        rw [le_div_iff₀ hpos]; linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg,
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hnn : 0 ≤ (DF T f (n + 1) - DF T f n) / deltaF f := by
      have ht := stepDF_win T f hf n 0
      have h3 : 0 ≤ deltaF f * μ.real (winF T f (wf f) n 0)^3 := by positivity
      exact div_nonneg (by linarith) hpos.le
    have h3 := pow_le_pow_left₀ hQ0 hroot 3
    have h4 : (((DF T f (n + 1) - DF T f n) / deltaF f) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) =
        (DF T f (n + 1) - DF T f n) / deltaF f := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn,
        show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    linarith
  rw [le_div_iff₀ hpos] at hle
  linarith

/-- Summed three-sample gain over disjoint cells `(i * wf, (i+1) * wf]` (Section 3, Eq. (gain)). -/
def cellProb (n : ℕ) (i : ℤ) : ℝ :=
  μ.real (winF T f (wf f) n (((i + 1 : ℤ) : ℝ) * wf f))

lemma stepDF_cells (hf : Standing f) (n : ℕ) (S : Finset ℤ) :
    DF T f n + deltaF f * ∑ i ∈ S, (cellProb T f n i)^3 ≤ DF T f (n + 1) := by
  let W : ℤ → ℝ → ℝ := fun i u =>
    if (((i + 1 : ℤ) : ℝ) * wf f) - wf f < u ∧ u ≤ (((i + 1 : ℤ) : ℝ) * wf f) then 1 else 0
  have hdisj (x y z : ℝ) :
      (|x - z| + |y - z|) / 2 + deltaF f * ∑ i ∈ S, (W i z * (W i x * W i y)) ≤
        avgF f (fun u => |u - z|) x y := by
    by_cases hex : ∃ i ∈ S, W i z * (W i x * W i y) ≠ 0
    · obtain ⟨i₀, hi₀, hne⟩ := hex
      have hW1 : W i₀ z = 1 ∧ W i₀ x = 1 ∧ W i₀ y = 1 := by
        unfold W at hne ⊢
        split_ifs at hne ⊢ <;> simp_all
      have hz0 : (((i₀ + 1 : ℤ) : ℝ) * wf f) - wf f < z ∧ z ≤ (((i₀ + 1 : ℤ) : ℝ) * wf f) := by
        by_contra hc; have h0 : W i₀ z = 0 := if_neg hc; linarith [hW1.1, h0]
      have hx0 : (((i₀ + 1 : ℤ) : ℝ) * wf f) - wf f < x ∧ x ≤ (((i₀ + 1 : ℤ) : ℝ) * wf f) := by
        by_contra hc; have h0 : W i₀ x = 0 := if_neg hc; linarith [hW1.2.1, h0]
      have hy0 : (((i₀ + 1 : ℤ) : ℝ) * wf f) - wf f < y ∧ y ≤ (((i₀ + 1 : ℤ) : ℝ) * wf f) := by
        by_contra hc; have h0 : W i₀ y = 0 := if_neg hc; linarith [hW1.2.2, h0]
      have hsum : ∑ i ∈ S, (W i z * (W i x * W i y)) = 1 := by
        rw [Finset.sum_eq_single_of_mem i₀ hi₀]
        · rw [hW1.1, hW1.2.1, hW1.2.2]; norm_num
        · intro j _ hji
          have hw := wf_pos hf
          unfold W
          split_ifs with hz hx hy
          · exfalso
            have h1 : ((j : ℤ) : ℝ) * wf f < z ∧ z ≤ (((j + 1 : ℤ) : ℝ) * wf f) := by
              push_cast at hz ⊢; constructor <;> linarith
            have h2 : ((i₀ : ℤ) : ℝ) * wf f < z ∧ z ≤ (((i₀ + 1 : ℤ) : ℝ) * wf f) := by
              push_cast at hz0 ⊢; constructor <;> linarith
            have hji1 : (j : ℝ) < (i₀ : ℝ) + 1 := by
              have : (j : ℝ) * wf f < ((i₀ : ℝ) + 1) * wf f := by
                have := lt_of_lt_of_le h1.1 h2.2
                push_cast at this; linarith
              exact lt_of_mul_lt_mul_right this hw.le
            have hji2 : (i₀ : ℝ) < (j : ℝ) + 1 := by
              have : (i₀ : ℝ) * wf f < ((j : ℝ) + 1) * wf f := by
                have := lt_of_lt_of_le h2.1 h1.2
                push_cast at this; linarith
              exact lt_of_mul_lt_mul_right this hw.le
            have : j < i₀ + 1 := by exact_mod_cast hji1
            have : i₀ < j + 1 := by exact_mod_cast hji2
            omega
          all_goals simp
      rw [hsum, mul_one]
      exact avgF_dist_gain_win hf _ x y z hx0 hy0 hz0
    · push_neg at hex
      rw [Finset.sum_eq_zero hex, mul_zero, add_zero]
      exact avgF_dist_ge hf x y z
  have hEF_sum : ∀ (g : ℤ → ℝ → ℝ),
      EF T f n (fun u => ∑ i ∈ S, g i u) = ∑ i ∈ S, EF T f n (g i) := by
    intro g
    unfold EF
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hstep1 (z : ℝ) :
      EF T f n (fun x => |x - z|) +
        deltaF f * ∑ i ∈ S, (W i z * (EF T f n (W i) * EF T f n (W i))) ≤
          EF T f (n + 1) (fun x => |x - z|) := by
    rw [updateF T f hf]
    have h1 := monoEF T f n fun x _ => monoEF T f n fun y _ => hdisj x y z
    have hlhs : EF T f n (fun x => EF T f n (fun y =>
        (|x - z| + |y - z|) / 2 + deltaF f * ∑ i ∈ S, (W i z * (W i x * W i y)))) =
        EF T f n (fun x => |x - z|) +
          deltaF f * ∑ i ∈ S, (W i z * (EF T f n (W i) * EF T f n (W i))) := by
      have h1' : ∀ x : ℝ, EF T f n (fun y =>
          (|x - z| + |y - z|) / 2 + deltaF f * ∑ i ∈ S, (W i z * (W i x * W i y))) =
          (|x - z| + EF T f n (fun y => |y - z|)) / 2 +
            deltaF f * ∑ i ∈ S, (W i z * (W i x * EF T f n (W i))) := by
        intro x
        rw [addEF, divEF, addEF, constEF T f hf, mulEF, hEF_sum]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mulEF, mulEF]
      simp_rw [h1']
      rw [addEF, divEF, addEF, constEF T f hf, mulEF, hEF_sum]
      have hsum_eq : ∑ i ∈ S, EF T f n (fun x => W i z * (W i x * EF T f n (W i))) =
          ∑ i ∈ S, W i z * (EF T f n (W i) * EF T f n (W i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mulEF]
        congr 1
        have hcomm : (fun x => W i x * EF T f n (W i)) = fun x => EF T f n (W i) * W i x :=
          funext fun x => mul_comm _ _
        rw [hcomm, mulEF]
      rw [hsum_eq]; ring
    linarith [h1, hlhs]
  have h2 := monoEF T f n fun z _ => hstep1 z
  have hW (i : ℤ) : EF T f n (W i) = cellProb T f n i :=
    (winF_eq_EF T f hf (wf f) n (((i + 1 : ℤ) : ℝ) * wf f)).symm
  have hlhs2 : EF T f n (fun z => EF T f n (fun x => |x - z|) +
      deltaF f * ∑ i ∈ S, (W i z * (EF T f n (W i) * EF T f n (W i)))) =
      DF T f n + deltaF f * ∑ i ∈ S, cellProb T f n i ^ 3 := by
    simp_rw [addEF, mulEF, hEF_sum]
    have hswap : EF T f n (fun z => EF T f n (fun x => |x - z|)) = DF T f n := by
      rw [swapEF]; unfold DF; rfl
    have hsum_eq : ∑ i ∈ S, EF T f n (fun z => W i z * (EF T f n (W i) * EF T f n (W i))) =
        ∑ i ∈ S, cellProb T f n i ^ 3 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcomm : (fun z => W i z * (EF T f n (W i) * EF T f n (W i))) =
          fun z => (EF T f n (W i) * EF T f n (W i)) * W i z := funext fun z => mul_comm _ _
      rw [hcomm, mulEF, hW i]; ring
    rw [hswap, hsum_eq]
  have h3 : EF T f n (fun z => EF T f (n + 1) (fun x => |x - z|)) ≤ DF T f (n + 1) := by
    rw [swapEF]
    exact monoEF T f (n + 1) fun x _ => by
      simpa only [abs_sub_comm] using moveF T f hf n x
  rw [hlhs2] at h2
  exact h2.trans h3

/-- Theorem (Section 3, exponent `1/6`): under `Standing f`, `Q_n(r) = O(n^{-1/6})`. -/
theorem concentration_sixth (hf : Standing f) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → Qf T f n r ≤ C * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
  have hsum : ∀ n : ℕ, (n : ℝ) * deltaF f * (Qf T f n (wf f))^3 ≤ DF T f n := by
    intro n
    induction n with
    | zero => simp [DF_zero]
    | succ n ih =>
      have hmono := QstepF T f hf (wf f) (wf_pos hf) n
      have hpow : (Qf T f (n + 1) (wf f))^3 ≤ (Qf T f n (wf f))^3 :=
        pow_le_pow_left₀ (Qf_nonneg ..) hmono 3
      have hstep := stepDF_Q T f hf n
      have hpos := deltaF_pos hf
      have hnn : 0 ≤ (n : ℝ) * deltaF f := by positivity
      have h1 : (n : ℝ) * deltaF f * (Qf T f (n + 1) (wf f))^3 ≤
          (n : ℝ) * deltaF f * (Qf T f n (wf f))^3 :=
        mul_le_mul_of_nonneg_left hpow hnn
      push_cast
      nlinarith
  let M := (∫ u in Ici (0 : ℝ), f u) + (f 0)^2
  have hM : 0 < M := by
    have hi : 0 ≤ ∫ u in Ici (0 : ℝ), f u :=
      setIntegral_nonneg measurableSet_Ici fun u hu => hf.nonneg u hu
    have hp : 0 < (f 0)^2 := sq_pos_of_pos hf.pos0
    dsimp only [M]; linarith
  let Cw := (Real.sqrt (2 * M) / deltaF f) ^ (1 / 3 : ℝ)
  have hCw_pos : 0 < Cw := by
    have := deltaF_pos hf
    positivity
  have hQw : ∀ n : ℕ, 0 < n → Qf T f n (wf f) ≤ Cw * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hD : DF T f n ≤ Real.sqrt (2 * M * n) := by
      have h1 := (DF_sq_le_two_VF T f hf n).trans (mul_le_mul_of_nonneg_left (VF_linear T f hf n) (by norm_num))
      exact Real.le_sqrt_of_sq_le (by dsimp only [M]; linarith)
    have hQ3 : (Qf T f n (wf f))^3 ≤ (Real.sqrt (2 * M) / deltaF f) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have h1 := (hsum n).trans hD
      rw [Real.sqrt_mul (by positivity)] at h1
      have hd := deltaF_pos hf
      have h2 : (Qf T f n (wf f))^3 ≤ Real.sqrt (2 * M) * Real.sqrt n / (n * deltaF f) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      refine h2.trans_eq ?_
      rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
      have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc Real.sqrt (2 * M) * Real.sqrt (n : ℝ) / ((n : ℝ) * deltaF f)
          = Real.sqrt (2 * M) * Real.sqrt (n : ℝ) / ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * deltaF f) := by rw [hsqn]
        _ = Real.sqrt (2 * M) / deltaF f * (Real.sqrt (n : ℝ))⁻¹ := by
            have hgen : ∀ a b c : ℝ, b ≠ 0 → c ≠ 0 → a * b / (b * b * c) = a / c * b⁻¹ :=
              fun a b c hb hc => by field_simp [hb, hc]; ring
            exact hgen (Real.sqrt (2 * M)) (Real.sqrt (n : ℝ)) (deltaF f) hsn hd.ne'
    have hQ := Real.rpow_le_rpow (pow_nonneg (Qf_nonneg ..) 3) hQ3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Qf_nonneg ..),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (by have := deltaF_pos hf; positivity) (by positivity),
      ← Real.rpow_mul hn_pos.le,
      show -(1 / 2 : ℝ) * (1 / 3 : ℝ) = -(1 / 6 : ℝ) by norm_num] at hQ
    exact hQ
  -- Cover width `r` by `k = ⌈r / wf⌉` windows of width `wf`
  let k : ℕ := Nat.ceil (r / wf f)
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (div_pos hr (wf_pos hf))
  have hr_le : r ≤ (k : ℝ) * wf f := by
    have := Nat.le_ceil (r / wf f)
    rwa [div_le_iff₀ (wf_pos hf)] at this
  refine ⟨(k : ℝ) * Cw, by positivity, fun n hn => ?_⟩
  calc Qf T f n r
      ≤ Qf T f n ((k : ℝ) * wf f) := Qf_mono_r T f n hr_le
    _ ≤ (k : ℝ) * Qf T f n (wf f) := Qf_nat_mul T f n k (wf f) (wf_pos hf).le
    _ ≤ (k : ℝ) * (Cw * (n : ℝ) ^ (-(1 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hQw n hn) (Nat.cast_nonneg k)
    _ = ((k : ℝ) * Cw) * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by ring

private lemma div_half_eq_aux (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x / (2 * y) * z⁻¹ = 1 / 2 / (y / x * z) := by
  field_simp [hx, hy, hz]; ring

set_option maxHeartbeats 800000 in
/-- Section 3: `V_n = O(n^{2/3})`, `D_n = O(n^{1/3})`, exponent `2/9`, and lower bound
    `Q_n(r) ≥ c_r n^{-1/3}` under `FirstMoment f`. -/
theorem concentration_two_ninths_and_lower (hf : FirstMoment f) :
    (∃ C_V : ℝ, 0 < C_V ∧ ∀ n : ℕ, VF T f n ≤ C_V * (n : ℝ) ^ (2 / 3 : ℝ)) ∧
    (∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      Qf T f n r ≤ C * (n : ℝ) ^ (-(2 / 9 : ℝ))) ∧
    (∀ r : ℝ, 0 < r → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      c * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ Qf T f n r) := by
  have hS := hf.toStanding
  have hw := wf_pos hS
  have hd := deltaF_pos hS
  -- Define kernel weights `k_j = (w(|j|+1) + f 0) * f(w * (|j|-1)_+)` for `j : ℤ`
  let a : ℤ → ℝ := fun j => wf f * max ((|j| : ℝ) - 1) 0
  let kv : ℤ → ℝ := fun j => (wf f * ((|j| : ℝ) + 1) + f 0) * f (a j)
  have hkv_nn : ∀ j : ℤ, 0 ≤ kv j := fun j =>
    mul_nonneg (by have := hS.pos0; positivity) (hS.nonneg _ (mul_nonneg hw.le (le_max_right _ _)))
  have hkv_sym : ∀ j : ℤ, kv (-j) = kv j := fun j => by simp [kv, a]
  -- Summability of `kv` over `ℤ` via `hf.summable_mul_scaled` and `hS.summable_scaled`
  have hkv_nat_sum : Summable (fun m : ℕ => kv (m : ℤ)) := by
    have h1 := hf.summable_mul_scaled hw
    have h2 := hS.summable_scaled hw
    -- For m ≥ 1, kv m = (w*(m+1) + f 0) * f ((m-1)*w)
    have hshift : Summable (fun m : ℕ => kv ((m + 1 : ℕ) : ℤ)) := by
      have hdom : Summable (fun m : ℕ =>
          ((m : ℝ) * wf f) * f ((m : ℝ) * wf f) + (2 * wf f + f 0) * f ((m : ℝ) * wf f)) :=
        h1.add (h2.mul_left (2 * wf f + f 0))
      refine Summable.of_nonneg_of_le (fun m => hkv_nn _) (fun m => ?_) hdom
      have ha_eq : a ((m + 1 : ℕ) : ℤ) = (m : ℝ) * wf f := by
        unfold a
        have habs : (|((m + 1 : ℕ) : ℤ)| : ℝ) = (m : ℝ) + 1 := by
          push_cast; rw [abs_of_nonneg (by positivity)]
        rw [habs, show (m : ℝ) + 1 - 1 = (m : ℝ) by ring, max_eq_left (Nat.cast_nonneg m), mul_comm]
      dsimp only [kv]
      rw [ha_eq]
      have hcoef : wf f * (|(((m + 1 : ℕ) : ℤ) : ℝ)| + 1) + f 0 = (m : ℝ) * wf f + (2 * wf f + f 0) := by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (m + 1))]
        push_cast; ring
      rw [hcoef, add_mul]
    exact (summable_nat_add_iff 1).mp hshift
  have hkv_sum : Summable kv := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hkv_nat_sum, by simpa [hkv_sym] using hkv_nat_sum⟩
  let K : ℝ := ∑' j : ℤ, kv j
  have hK_pos : 0 < K := by
    refine hkv_sum.tsum_pos hkv_nn 0 ?_
    unfold kv a
    simp only [abs_zero, Int.cast_zero, zero_sub, zero_add, mul_one]
    rw [max_eq_right (by norm_num), mul_zero]
    have := hS.pos0
    positivity
  -- For any finite depth `m`, cover `ptsF T f m` by a finite cell index set `S_m : Finset ℤ`
  have hVstep : ∀ m : ℕ, VF T f (m + 1) - VF T f m ≤ K * Real.sqrt ((DF T f (m + 1) - DF T f m) / deltaF f) := by
    intro m
    let cellIdx : ℝ → ℤ := fun x => Int.ceil (x / wf f) - 1
    have hcell_mem : ∀ x : ℝ, (((cellIdx x + 1 : ℤ) : ℝ) * wf f) - wf f < x ∧
        x ≤ (((cellIdx x + 1 : ℤ) : ℝ) * wf f) := by
      intro x
      unfold cellIdx
      rw [sub_add_cancel]
      constructor
      · have h1 := Int.ceil_lt_add_one (x / wf f)
        have h2 : ((Int.ceil (x / wf f) : ℝ) - 1) * wf f < x := by
          rw [← lt_div_iff₀ hw]; linarith
        linarith
      · have h1 := Int.le_ceil (x / wf f)
        rwa [div_le_iff₀ hw] at h1
    let S : Finset ℤ := (ptsF T f m).image cellIdx
    have hp_sum : ∑ i ∈ S, cellProb T f m i = 1 := by
      have hpart := Critical.History.partition (μ := μ) S
        (fun i => winF T f (wf f) m (((i + 1 : ℤ) : ℝ) * wf f))
        (fun i => (mXf T f hS m) measurableSet_Ioc)
        (fun z => by
          refine ⟨cellIdx (Xf T f m z),
            ⟨Finset.mem_image_of_mem _ (memF T f m z), hcell_mem _⟩, ?_⟩
          rintro j ⟨_, hj⟩
          have h0 := hcell_mem (Xf T f m z)
          have h1 : (j : ℝ) < (cellIdx (Xf T f m z) : ℝ) + 1 := by
            have : (j : ℝ) * wf f < ((cellIdx (Xf T f m z) : ℝ) + 1) * wf f := by
              have hlt := lt_of_lt_of_le hj.1 h0.2
              push_cast at hlt; linarith
            exact lt_of_mul_lt_mul_right this hw.le
          have h2 : (cellIdx (Xf T f m z) : ℝ) < (j : ℝ) + 1 := by
            have : (cellIdx (Xf T f m z) : ℝ) * wf f < ((j : ℝ) + 1) * wf f := by
              have hlt := lt_of_lt_of_le h0.1 hj.2
              push_cast at hlt; linarith
            exact lt_of_mul_lt_mul_right this hw.le
          have : j < cellIdx (Xf T f m z) + 1 := by exact_mod_cast h1
          have : cellIdx (Xf T f m z) < j + 1 := by exact_mod_cast h2
          omega)
        Set.univ MeasurableSet.univ
      simpa [cellProb, measureReal_univ_eq_one] using hpart.symm
    have hp_eq (i : ℤ) : cellProb T f m i =
        ∑ x ∈ (ptsF T f m).filter (fun x => cellIdx x = i), μ.real (atomF T f m x) := by
      rw [cellProb, winF_eq_EF T f hS, EF]
      have hite : ∀ x : ℝ, μ.real (atomF T f m x) *
          (if (((i + 1 : ℤ) : ℝ) * wf f) - wf f < x ∧ x ≤ (((i + 1 : ℤ) : ℝ) * wf f) then 1 else 0) =
          if (((i + 1 : ℤ) : ℝ) * wf f) - wf f < x ∧ x ≤ (((i + 1 : ℤ) : ℝ) * wf f) then
            μ.real (atomF T f m x) else 0 := fun x => by split_ifs <;> ring
      simp_rw [hite, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hx, hc⟩
        refine ⟨hx, ?_⟩
        have h0 := hcell_mem x
        have h1 : (i : ℝ) < (cellIdx x : ℝ) + 1 := by
          have : (i : ℝ) * wf f < ((cellIdx x : ℝ) + 1) * wf f := by push_cast at hc h0; linarith
          exact lt_of_mul_lt_mul_right this hw.le
        have h2 : (cellIdx x : ℝ) < (i : ℝ) + 1 := by
          have : (cellIdx x : ℝ) * wf f < ((i : ℝ) + 1) * wf f := by push_cast at hc h0; linarith
          exact lt_of_mul_lt_mul_right this hw.le
        have : i < cellIdx x + 1 := by exact_mod_cast h1
        have : cellIdx x < i + 1 := by exact_mod_cast h2
        omega
      · rintro ⟨hx, rfl⟩
        exact ⟨hx, hcell_mem x⟩
    -- Pairwise gain bound: for x in cell i, y in cell l, |x-y|*f|x-y| + f|x-y|^2 ≤ kv(l - i)
    have hpair_kv (x y : ℝ) :
        |x - y| * f |x - y| + (f |x - y|)^2 ≤ kv (cellIdx y - cellIdx x) := by
      have hx := hcell_mem x
      have hy := hcell_mem y
      set i := cellIdx x
      set l := cellIdx y
      have hlo : a (l - i) ≤ |x - y| := by
        unfold a
        have habs_cast : |((l - i : ℤ) : ℝ)| = |(l : ℝ) - (i : ℝ)| := by rw [Int.cast_sub]
        have hlo_aux : wf f * max (|(l : ℝ) - (i : ℝ)| - 1) 0 ≤ |x - y| := by
          rcases le_or_gt (|(l : ℝ) - (i : ℝ)| - 1) 0 with h0 | h0
          · rw [max_eq_right h0, mul_zero]; exact abs_nonneg _
          · rw [max_eq_left h0.le]
            rcases le_total i l with hil | hli
            · have habs : |(l : ℝ) - (i : ℝ)| = (l : ℝ) - (i : ℝ) :=
                abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hil))
              rw [habs]
              have : (l : ℝ) * wf f - ((i : ℝ) + 1) * wf f ≤ y - x := by
                push_cast at hx hy; linarith
              calc wf f * ((l : ℝ) - (i : ℝ) - 1) = (l : ℝ) * wf f - ((i : ℝ) + 1) * wf f := by ring
                _ ≤ y - x := this
                _ ≤ |y - x| := le_abs_self _
                _ = |x - y| := abs_sub_comm y x
            · have habs : |(l : ℝ) - (i : ℝ)| = (i : ℝ) - (l : ℝ) := by
                rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hli))]; ring
              rw [habs]
              have : (i : ℝ) * wf f - ((l : ℝ) + 1) * wf f ≤ x - y := by
                push_cast at hx hy; linarith
              calc wf f * ((i : ℝ) - (l : ℝ) - 1) = (i : ℝ) * wf f - ((l : ℝ) + 1) * wf f := by ring
                _ ≤ x - y := this
                _ ≤ |x - y| := le_abs_self _
        simpa [habs_cast] using hlo_aux
      have hhi : |x - y| ≤ wf f * (|((l - i : ℤ) : ℝ)| + 1) := by
        rw [Int.cast_sub, abs_le]
        have h1 : (l : ℝ) - (i : ℝ) ≤ |(l : ℝ) - (i : ℝ)| := le_abs_self _
        have h2 : (i : ℝ) - (l : ℝ) ≤ |(l : ℝ) - (i : ℝ)| := by
          have := neg_le_abs ((l : ℝ) - (i : ℝ)); linarith
        push_cast at hx hy
        constructor <;> nlinarith
      have hfa : f |x - y| ≤ f (a (l - i)) :=
        hS.anti (mem_Ici.mpr (mul_nonneg hw.le (le_max_right _ _))) (mem_Ici.mpr (abs_nonneg _)) hlo
      have hf0 : f |x - y| ≤ f 0 :=
        hS.anti (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr (abs_nonneg _)) (abs_nonneg _)
      unfold kv
      calc |x - y| * f |x - y| + (f |x - y|)^2
          = (|x - y| + f |x - y|) * f |x - y| := by ring
        _ ≤ (wf f * (|((l - i : ℤ) : ℝ)| + 1) + f 0) * f (a (l - i)) :=
            mul_le_mul (add_le_add hhi hf0) hfa (hS.nonneg _ (abs_nonneg _)) (by have := hS.pos0; positivity)
    -- Step 1: bound V_{m+1} - V_m by ∑_{i, l ∈ S} p_i p_l kv(l - i)
    have hVdiff : VF T f (m + 1) - VF T f m ≤
        ∑ i ∈ S, ∑ l ∈ S, cellProb T f m i * cellProb T f m l * kv (l - i) := by
      have hupd : VF T f (m + 1) - VF T f m =
          EF T f m (fun x => EF T f m (fun y => |x - y| * f |x - y| + (f |x - y|)^2)) := by
        unfold VF
        rw [updateF T f hS]
        have hstep : EF T f m (fun x => EF T f m (avgF f (fun a => a^2) x)) =
            EF T f m (fun x => x^2) +
            EF T f m (fun x => EF T f m (fun y => |x - y| * f |x - y| + (f |x - y|)^2)) := by
          have hsplit : ∀ x : ℝ, EF T f m (avgF f (fun a => a^2) x) =
              (x^2 + EF T f m (fun y => y^2)) / 2 +
              EF T f m (fun y => |x - y| * f |x - y| + (f |x - y|)^2) := by
            intro x
            have hfn : avgF f (fun a => a^2) x =
                fun y => (x^2 + y^2) / 2 + (|x - y| * f |x - y| + (f |x - y|)^2) := by
              ext y; rw [avgF_sq_gain]; ring
            rw [hfn, addEF, divEF, addEF, constEF T f hS]
          simp_rw [hsplit]
          rw [addEF, divEF, addEF, constEF T f hS]; ring
        linarith
      rw [hupd]
      refine le_trans (monoEF T f m fun x _ => monoEF T f m fun y _ => hpair_kv x y) ?_
      -- Group ptsF by cellIdx
      have hgroup (g : ℤ → ℝ) : EF T f m (fun x => g (cellIdx x)) =
          ∑ i ∈ S, cellProb T f m i * g i := by
        unfold EF
        rw [← Finset.sum_fiberwise_of_maps_to (g := cellIdx) (t := S)
          (fun x hx => Finset.mem_image_of_mem _ hx)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hp_eq i, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        dsimp only
        rw [(Finset.mem_filter.mp hx).2]
      have hinner : ∀ x : ℝ, EF T f m (fun y => kv (cellIdx y - cellIdx x)) =
          ∑ l ∈ S, cellProb T f m l * kv (l - cellIdx x) :=
        fun x => hgroup (fun l => kv (l - cellIdx x))
      simp_rw [hinner]
      rw [hgroup (fun i => ∑ l ∈ S, cellProb T f m l * kv (l - i))]
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    -- Step 2: ∑_{i, l ∈ S} p_i p_l kv(l-i) ≤ K * ∑_{i ∈ S} p_i^2 (by AM-GM: p_i p_l ≤ (p_i^2 + p_l^2)/2)
    have hK_p2 : ∑ i ∈ S, ∑ l ∈ S, cellProb T f m i * cellProb T f m l * kv (l - i) ≤
        K * ∑ i ∈ S, (cellProb T f m i)^2 := by
      have hamgm : ∀ i l : ℤ,
          cellProb T f m i * cellProb T f m l * kv (l - i) ≤
            ((cellProb T f m i)^2 + (cellProb T f m l)^2) / 2 * kv (l - i) := fun i l =>
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (cellProb T f m i - cellProb T f m l)])
          (hkv_nn _)
      calc ∑ i ∈ S, ∑ l ∈ S, cellProb T f m i * cellProb T f m l * kv (l - i)
          ≤ ∑ i ∈ S, ∑ l ∈ S, (((cellProb T f m i)^2 * kv (l - i)) / 2 +
              ((cellProb T f m l)^2 * kv (l - i)) / 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
            linarith [hamgm i l]
        _ = (∑ i ∈ S, ∑ l ∈ S, (cellProb T f m i)^2 * kv (l - i)) / 2 +
            (∑ l ∈ S, ∑ i ∈ S, (cellProb T f m l)^2 * kv (l - i)) / 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_div]
            congr 1; rw [Finset.sum_comm]
        _ ≤ (K * ∑ i ∈ S, (cellProb T f m i)^2) / 2 + (K * ∑ l ∈ S, (cellProb T f m l)^2) / 2 := by
            refine add_le_add (div_le_div_of_nonneg_right ?_ (by norm_num))
              (div_le_div_of_nonneg_right ?_ (by norm_num))
            · rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← Finset.mul_sum, mul_comm K]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have hle : ∑ l ∈ S, kv (l - i) = ∑ j ∈ S.image (· - i), kv j := by
                rw [Finset.sum_image (fun _ _ _ _ h => sub_left_inj.mp h)]
              rw [hle]
              exact hkv_sum.sum_le_tsum _ (fun j _ => hkv_nn j)
            · rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun l _ => ?_
              rw [← Finset.mul_sum, mul_comm K]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have hle : ∑ i ∈ S, kv (l - i) = ∑ j ∈ S.image (l - ·), kv j := by
                rw [Finset.sum_image (fun _ _ _ _ h => sub_right_inj.mp h)]
              rw [hle]
              exact hkv_sum.sum_le_tsum _ (fun j _ => hkv_nn j)
        _ = K * ∑ i ∈ S, (cellProb T f m i)^2 := by ring
    -- Step 3: Cauchy-Schwarz (∑ p_i^2)^2 ≤ (∑ p_i) * (∑ p_i^3) = ∑ p_i^3
    have hcs_p2 : ∑ i ∈ S, (cellProb T f m i)^2 ≤ Real.sqrt (∑ i ∈ S, (cellProb T f m i)^3) := by
      apply Real.le_sqrt_of_sq_le
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
        (fun i => Real.sqrt (cellProb T f m i))
        (fun i => (cellProb T f m i) * Real.sqrt (cellProb T f m i))
      have hnn (i : ℤ) : 0 ≤ cellProb T f m i := measureReal_nonneg
      have h1 : ∀ i ∈ S, Real.sqrt (cellProb T f m i) *
          (cellProb T f m i * Real.sqrt (cellProb T f m i)) = (cellProb T f m i)^2 := by
        intro i _
        calc Real.sqrt (cellProb T f m i) * (cellProb T f m i * Real.sqrt (cellProb T f m i))
            = cellProb T f m i * (Real.sqrt (cellProb T f m i) * Real.sqrt (cellProb T f m i)) := by ring
          _ = cellProb T f m i * cellProb T f m i := by rw [Real.mul_self_sqrt (hnn i)]
          _ = (cellProb T f m i)^2 := by ring
      have h2 : ∀ i ∈ S, (Real.sqrt (cellProb T f m i))^2 = cellProb T f m i :=
        fun i _ => Real.sq_sqrt (hnn i)
      have h3 : ∀ i ∈ S, (cellProb T f m i * Real.sqrt (cellProb T f m i))^2 = (cellProb T f m i)^3 := by
        intro i _
        rw [mul_pow, Real.sq_sqrt (hnn i)]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3, hp_sum, one_mul] at hcs
      exact hcs
    have hDcells : ∑ i ∈ S, (cellProb T f m i)^3 ≤ (DF T f (m + 1) - DF T f m) / deltaF f := by
      rw [le_div_iff₀ hd]
      linarith [stepDF_cells T f hS m S]
    calc VF T f (m + 1) - VF T f m
        ≤ K * ∑ i ∈ S, (cellProb T f m i)^2 := hVdiff.trans hK_p2
      _ ≤ K * Real.sqrt (∑ i ∈ S, (cellProb T f m i)^3) :=
          mul_le_mul_of_nonneg_left hcs_p2 hK_pos.le
      _ ≤ K * Real.sqrt ((DF T f (m + 1) - DF T f m) / deltaF f) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDcells) hK_pos.le
  -- Sum over time m = 0..n-1 with Cauchy-Schwarz: V_n ≤ K * √(n * D_n / δ)
  have hVn_Dn : ∀ n : ℕ, VF T f n ≤ K * Real.sqrt ((n : ℝ) * DF T f n / deltaF f) := by
    intro n
    have htelV : VF T f n = ∑ m ∈ Finset.range n, (VF T f (m + 1) - VF T f m) := by
      rw [Finset.sum_range_sub (VF T f), VF_zero, sub_zero]
    have htelD : DF T f n = ∑ m ∈ Finset.range n, (DF T f (m + 1) - DF T f m) := by
      rw [Finset.sum_range_sub (DF T f), DF_zero, sub_zero]
    have hd_nn (m : ℕ) : 0 ≤ (DF T f (m + 1) - DF T f m) / deltaF f := by
      have := stepDF_Q T f hS m
      have h3 : 0 ≤ deltaF f * (Qf T f m (wf f))^3 := by have := Qf_nonneg T f m (wf f); positivity
      exact div_nonneg (by linarith) hd.le
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
      (fun _ => (1 : ℝ)) (fun m => Real.sqrt ((DF T f (m + 1) - DF T f m) / deltaF f))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    have hsq : ∑ m ∈ Finset.range n, (Real.sqrt ((DF T f (m + 1) - DF T f m) / deltaF f))^2 =
        DF T f n / deltaF f := by
      rw [Finset.sum_congr rfl (fun m _ => Real.sq_sqrt (hd_nn m)), ← Finset.sum_div, ← htelD]
    rw [hsq] at hcs
    have hsum_sqrt : ∑ m ∈ Finset.range n, Real.sqrt ((DF T f (m + 1) - DF T f m) / deltaF f) ≤
        Real.sqrt ((n : ℝ) * DF T f n / deltaF f) := by
      apply Real.le_sqrt_of_sq_le
      simpa [mul_div_assoc] using hcs
    calc VF T f n
        = ∑ m ∈ Finset.range n, (VF T f (m + 1) - VF T f m) := htelV
      _ ≤ ∑ m ∈ Finset.range n, K * Real.sqrt ((DF T f (m + 1) - DF T f m) / deltaF f) :=
          Finset.sum_le_sum fun m _ => hVstep m
      _ = K * ∑ m ∈ Finset.range n, Real.sqrt ((DF T f (m + 1) - DF T f m) / deltaF f) := by
          rw [← Finset.mul_sum]
      _ ≤ K * Real.sqrt ((n : ℝ) * DF T f n / deltaF f) :=
          mul_le_mul_of_nonneg_left hsum_sqrt hK_pos.le
  -- Combine D_n^2 ≤ 2 V_n and V_n ≤ K √(n D_n / δ) -> D_n^3 ≤ 4 K^2 n / δ and V_n ≤ C_V n^{2/3}
  have hDn_cube : ∀ n : ℕ, (DF T f n)^3 ≤ (4 * K^2 / deltaF f) * (n : ℝ) := by
    intro n
    have h1 := DF_sq_le_two_VF T f hS n
    have h2 := hVn_Dn n
    have h3 : (DF T f n)^2 ≤ 2 * K * Real.sqrt ((n : ℝ) * DF T f n / deltaF f) := by linarith
    have h4 := pow_le_pow_left₀ (sq_nonneg (DF T f n)) h3 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg n) (DF_nonneg T f n)) hd.le)] at h4
    by_cases hD0 : DF T f n = 0
    · rw [hD0, zero_pow (by norm_num)]; positivity
    · have hDpos : 0 < DF T f n := lt_of_le_of_ne (DF_nonneg T f n) (Ne.symm hD0)
      have h5 : (DF T f n)^3 * DF T f n ≤ ((4 * K^2 / deltaF f) * (n : ℝ)) * DF T f n := by
        calc (DF T f n)^3 * DF T f n = ((DF T f n)^2)^2 := by ring
          _ ≤ (2 * K)^2 * ((n : ℝ) * DF T f n / deltaF f) := h4
          _ = ((4 * K^2 / deltaF f) * (n : ℝ)) * DF T f n := by ring
      exact le_of_mul_le_mul_right h5 hDpos
  let C_D := (4 * K^2 / deltaF f) ^ (1 / 3 : ℝ)
  have hC_D_pos : 0 < C_D := by positivity
  have hDn_bound : ∀ n : ℕ, DF T f n ≤ C_D * (n : ℝ) ^ (1 / 3 : ℝ) := by
    intro n
    have h := Real.rpow_le_rpow (pow_nonneg (DF_nonneg T f n) 3) (hDn_cube n) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (DF_nonneg ..),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (by positivity) (Nat.cast_nonneg n)] at h
    exact h
  let C_V := K * Real.sqrt (C_D / deltaF f)
  have hC_V_pos : 0 < C_V := by positivity
  have hVn_bound : ∀ n : ℕ, VF T f n ≤ C_V * (n : ℝ) ^ (2 / 3 : ℝ) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp [VF_zero]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      calc VF T f n
          ≤ K * Real.sqrt ((n : ℝ) * DF T f n / deltaF f) := hVn_Dn n
        _ ≤ K * Real.sqrt ((n : ℝ) * (C_D * (n : ℝ) ^ (1 / 3 : ℝ)) / deltaF f) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hDn_bound n) hn_pos.le) hd.le)) hK_pos.le
        _ = C_V * (n : ℝ) ^ (2 / 3 : ℝ) := by
            unfold C_V
            rw [show (n : ℝ) * (C_D * (n : ℝ) ^ (1 / 3 : ℝ)) / deltaF f =
                (C_D / deltaF f) * ((n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) by ring,
              Real.sqrt_mul (by positivity), ← mul_assoc]
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num),
              ← Real.rpow_mul hn_pos.le]
            norm_num
  refine ⟨⟨C_V, hC_V_pos, hVn_bound⟩, ?_, ?_⟩
  · -- Part 2: exponent 2/9 upper bound for Qf T f n r
    intro r hr
    have hsum : ∀ n : ℕ, (n : ℝ) * deltaF f * (Qf T f n (wf f))^3 ≤ DF T f n := by
      intro n
      induction n with
      | zero => simp [DF_zero]
      | succ n ih =>
        have hmono := QstepF T f hS (wf f) hw n
        have hpow : (Qf T f (n + 1) (wf f))^3 ≤ (Qf T f n (wf f))^3 :=
          pow_le_pow_left₀ (Qf_nonneg ..) hmono 3
        have hstep := stepDF_Q T f hS n
        have hnn : 0 ≤ (n : ℝ) * deltaF f := by positivity
        have h1 : (n : ℝ) * deltaF f * (Qf T f (n + 1) (wf f))^3 ≤
            (n : ℝ) * deltaF f * (Qf T f n (wf f))^3 :=
          mul_le_mul_of_nonneg_left hpow hnn
        push_cast; nlinarith
    let Cw := (C_D / deltaF f) ^ (1 / 3 : ℝ)
    have hCw_pos : 0 < Cw := by positivity
    let k : ℕ := Nat.ceil (r / wf f)
    have hk_pos : 0 < k := Nat.ceil_pos.mpr (div_pos hr hw)
    have hr_le : r ≤ (k : ℝ) * wf f := by
      have := Nat.le_ceil (r / wf f); rwa [div_le_iff₀ hw] at this
    refine ⟨(k : ℝ) * Cw, by positivity, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hQ3 : (Qf T f n (wf f))^3 ≤ (C_D / deltaF f) * (n : ℝ) ^ (-(2 / 3 : ℝ)) := by
      have h1 := (hsum n).trans (hDn_bound n)
      have h2 : (Qf T f n (wf f))^3 ≤ C_D * (n : ℝ) ^ (1 / 3 : ℝ) / ((n : ℝ) * deltaF f) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      refine h2.trans_eq ?_
      rw [Real.rpow_neg hn_pos.le]
      have hn13 : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hne1 : (n : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      have hne2 : deltaF f ≠ 0 := hd.ne'
      have hne3 : (n : ℝ) ≠ 0 := hn_pos.ne'
      calc C_D * (n : ℝ) ^ (1 / 3 : ℝ) / ((n : ℝ) * deltaF f)
          = C_D * (n : ℝ) ^ (1 / 3 : ℝ) / (((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) * deltaF f) := by
              rw [hn13]
        _ = C_D / deltaF f * ((n : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by
              have hne13 : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
              field_simp [hne13, hne1, hne2]
              ring
    have hQw := Real.rpow_le_rpow (pow_nonneg (Qf_nonneg ..) 3) hQ3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Qf_nonneg ..),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hn_pos.le,
      show -(2 / 3 : ℝ) * (1 / 3 : ℝ) = -(2 / 9 : ℝ) by norm_num] at hQw
    calc Qf T f n r
        ≤ Qf T f n ((k : ℝ) * wf f) := Qf_mono_r T f n hr_le
      _ ≤ (k : ℝ) * Qf T f n (wf f) := Qf_nat_mul T f n k (wf f) hw.le
      _ ≤ ((k : ℝ) * Cw) * (n : ℝ) ^ (-(2 / 9 : ℝ)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hQw (Nat.cast_nonneg k)
  · -- Part 3: lower bound Q_n(r) ≥ c_r n^{-1/3} via Chebyshev
    intro r hr
    let L0 := Real.sqrt (2 * C_V)
    have hL0_pos : 0 < L0 := by positivity
    let c := r / (2 * (2 * L0 + 2 * r))
    refine ⟨c, by positivity, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let R := L0 * (n : ℝ) ^ (1 / 3 : ℝ)
    have hR_pos : 0 < R := by positivity
    -- Chebyshev: P(|X_n| > R) ≤ V_n / R^2 ≤ 1/2
    have hcheb : μ.real {z | R < |Xf T f n z|} ≤ 1 / 2 := by
      have h1 : R^2 * μ.real {z | R < |Xf T f n z|} ≤ VF T f n := by
        classical
        have hm : MeasurableSet {x : ℝ | R < |x|} :=
          measurableSet_lt measurable_const continuous_abs.measurable
        have heq := expectF T f hS n {x : ℝ | R < |x|} hm
        rw [show {z | R < |Xf T f n z|} = {z | Xf T f n z ∈ {x : ℝ | R < |x|}} from rfl, heq]
        rw [← mulEF]
        apply monoEF T f n
        intro x _
        by_cases hx : x ∈ {x : ℝ | R < |x|}
        · rw [if_pos hx, mul_one]
          have hlt : R < |x| := hx
          have : R^2 ≤ |x|^2 := sq_le_sq' (by linarith [abs_nonneg x]) hlt.le
          simpa [sq_abs] using this
        · rw [if_neg hx, mul_zero]; exact sq_nonneg x
      have hR2 : R^2 = 2 * C_V * (n : ℝ) ^ (2 / 3 : ℝ) := by
        unfold R L0
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hn_pos.le]
        norm_num
      have h2 := h1.trans (hVn_bound n)
      rw [hR2] at h2
      have hpos2 : 0 < 2 * C_V * (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
      nlinarith
    -- Cover [-R, R] by winF of width 2*R + r/2, then by k = ⌈(2*R + r/2)/r⌉ windows of width r
    have hmass : 1 / 2 ≤ μ.real (winF T f (2 * R + r / 2) n R) := by
      have hsub : {z | R < |Xf T f n z|}ᶜ ⊆ winF T f (2 * R + r / 2) n R := by
        intro z hz
        simp only [mem_compl_iff, mem_setOf_eq, not_lt, abs_le] at hz
        exact ⟨by linarith, hz.2⟩
      have hm : MeasurableSet {z | R < |Xf T f n z|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp (mXf T f hS n))
      have h1 : 1 - μ.real {z | R < |Xf T f n z|} ≤ μ.real (winF T f (2 * R + r / 2) n R) := by
        rw [← measureReal_univ_eq_one (μ := μ), ← measureReal_compl hm]
        exact measureReal_mono hsub
      linarith
    let k : ℕ := Nat.ceil ((2 * R + r / 2) / r)
    have hle_kr : 2 * R + r / 2 ≤ (k : ℝ) * r := by
      have := Nat.le_ceil ((2 * R + r / 2) / r)
      rwa [div_le_iff₀ hr] at this
    have hk_le : (k : ℝ) ≤ (2 * L0 + 2 * r) / r * (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : (k : ℝ) < (2 * R + r / 2) / r + 1 := Nat.ceil_lt_add_one (by positivity)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
      have h2 : (2 * R + r / 2) / r + 1 = (2 * L0 * (n : ℝ) ^ (1 / 3 : ℝ) + (3 / 2 : ℝ) * r) / r := by
        unfold R; field_simp; ring
      rw [h2] at h1
      have h3 : 2 * L0 * (n : ℝ) ^ (1 / 3 : ℝ) + (3 / 2 : ℝ) * r ≤
          (2 * L0 + 2 * r) * (n : ℝ) ^ (1 / 3 : ℝ) := by nlinarith
      calc (k : ℝ) ≤ (2 * L0 * (n : ℝ) ^ (1 / 3 : ℝ) + (3 / 2 : ℝ) * r) / r := h1.le
        _ ≤ ((2 * L0 + 2 * r) * (n : ℝ) ^ (1 / 3 : ℝ)) / r := div_le_div_of_nonneg_right h3 hr.le
        _ = (2 * L0 + 2 * r) / r * (n : ℝ) ^ (1 / 3 : ℝ) := by ring
    have hQ_ge : 1 / 2 ≤ (k : ℝ) * Qf T f n r :=
      hmass.trans ((winF_le_Qf T f n _ R).trans
        ((Qf_mono_r T f n hle_kr).trans (Qf_nat_mul T f n k r hr.le)))
    have hQ_ge2 : 1 / 2 ≤ ((2 * L0 + 2 * r) / r * (n : ℝ) ^ (1 / 3 : ℝ)) * Qf T f n r :=
      hQ_ge.trans (mul_le_mul_of_nonneg_right hk_le (Qf_nonneg ..))
    have hinv : (n : ℝ) ^ (-(1 / 3 : ℝ)) = ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ :=
      Real.rpow_neg hn_pos.le (1 / 3 : ℝ)
    rw [hinv]
    unfold c
    have hpos3 : 0 < (2 * L0 + 2 * r) / r * (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have h3 : 1 / 2 / ((2 * L0 + 2 * r) / r * (n : ℝ) ^ (1 / 3 : ℝ)) ≤ Qf T f n r :=
      (div_le_iff₀ hpos3).mpr (by linarith)
    refine le_trans ?_ h3
    have h4 : r / (2 * (2 * L0 + 2 * r)) * ((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ =
        1 / 2 / ((2 * L0 + 2 * r) / r * (n : ℝ) ^ (1 / 3 : ℝ)) :=
      div_half_eq_aux r (2 * L0 + 2 * r) ((n : ℝ) ^ (1 / 3 : ℝ)) hr.ne'
        (add_pos (mul_pos (by norm_num) hL0_pos) (mul_pos (by norm_num) hr)).ne'
        (Real.rpow_pos_of_pos hn_pos _).ne'
    exact le_of_eq h4

end Process
end
end Critical.General

