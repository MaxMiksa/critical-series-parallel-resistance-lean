import CriticalResistance.General
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Section 4. Thresholds, the difference kernel, and sharp concentration. -/

section
open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Critical.Sharp
open Critical.General
noncomputable section

/-- The two bounds in (hyp) concern positive arguments only. -/
structure Threshold (f ψ : ℝ → ℝ) : Prop where
  pos : ∀ u, 0 < u → 0 < ψ u
  root : ∀ u, 0 < u → Sf f (-ψ u) (-u) = 0
  inv : ∀ u, 0 < u → ψ (ψ u) = u
  bounded : BddAbove (range fun u : Ioi (0 : ℝ) => ψ u - ψ (6 * u))
  lower : ∀ b : ℝ, 0 < b → ∃ c : ℝ, 0 < c ∧
    ∀ u ∈ Ioc 0 b, ∀ v ∈ Ioc 0 b, c * |u - v| ≤ |ψ u - ψ v|

structure ThresholdCond (f : ℝ → ℝ) : Prop extends Standing f where
  pos : ∀ d, 0 ≤ d → 0 < f d
  decreasing : StrictAntiOn f (Ici 0)
  increasing : StrictMonoOn (fun d => d + f d) (Ici 0)
  decay : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ d in atTop, f d ≤ C * Real.exp (-c * d)
  threshold : ∃ ψ, Threshold f ψ

variable {f ψ : ℝ → ℝ}

def B₀ (ψ : ℝ → ℝ) := sSup (range fun u : Ioi (0 : ℝ) => ψ u - ψ (6 * u))

lemma Threshold.jump (h : Threshold f ψ) {u : ℝ} (hu : 0 < u) :
    ψ u - ψ (6 * u) ≤ B₀ ψ :=
  le_csSup h.bounded ⟨⟨u, hu⟩, rfl⟩

lemma ThresholdCond.strict (h : ThresholdCond f) (y : ℝ) :
    StrictMono (fun x => Sf f x y) := by
  intro x z hxz
  change Sf f x y < Sf f z y
  by_cases hz : z ≤ y
  · rw [Sf, Sf, max_eq_right (hxz.le.trans hz), max_eq_right hz,
      abs_of_nonpos (sub_nonpos.mpr (hxz.le.trans hz)), abs_of_nonpos (sub_nonpos.mpr hz)]
    apply add_lt_add_left
    apply h.decreasing <;> simp <;> linarith
  · have hyz := lt_of_not_ge hz
    let w := max x y
    have hw : y ≤ w := le_max_right _ _
    have hwz : w < z := max_lt hxz hyz
    apply lt_of_le_of_lt (Sf_mono_left h.toStanding (le_max_left x y) y)
    change Sf f w y < Sf f z y
    rw [Sf, Sf, max_eq_left hw, max_eq_left hyz.le,
      abs_of_nonneg (sub_nonneg.mpr hw), abs_of_nonneg (sub_nonneg.mpr hyz.le)]
    have hi := h.increasing (mem_Ici.mpr (sub_nonneg.mpr hw))
      (mem_Ici.mpr (sub_nonneg.mpr hyz.le)) (sub_lt_sub_right hwz y)
    dsimp at hi
    linarith

lemma Threshold.anti (h : Threshold f ψ) (hf : ThresholdCond f) :
    StrictAntiOn ψ (Ioi 0) := by
  intro x hx y hy hxy
  by_contra! hn
  have h₁ := Sf_mono_left hf.toStanding (neg_le_neg hn) (-y)
  have h₂ := hf.strict (-ψ x) (neg_lt_neg hxy)
  dsimp at h₂
  rw [Sf_sym f (-y), Sf_sym f (-x), h.root x hx] at h₂
  rw [h.root y hy] at h₁
  exact (not_lt_of_ge h₁) h₂

lemma Threshold.unique (h : Threshold f ψ) (hf : ThresholdCond f)
    {φ : ℝ → ℝ} (hg : Threshold f φ) : EqOn ψ φ (Ioi 0) := by
  intro x hx
  exact neg_injective ((hf.strict (-x)).injective ((h.root x hx).trans (hg.root x hx).symm))

def ψRes (u : ℝ) := -Real.log (1 - Real.exp (-u))

lemma res_gap {u : ℝ} (hu : 0 < u) : 0 < 1 - Real.exp (-u) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu))

lemma ψRes_pos {u : ℝ} (hu : 0 < u) : 0 < ψRes u :=
  neg_pos.mpr (Real.log_neg (res_gap hu) (sub_lt_self _ (Real.exp_pos _)))

lemma exp_neg_ψRes {u : ℝ} (hu : 0 < u) :
    Real.exp (-ψRes u) = 1 - Real.exp (-u) := by
  rw [ψRes, neg_neg, Real.exp_log (res_gap hu)]

lemma ψRes_jump {u : ℝ} (hu : 0 < u) : ψRes u - ψRes (6 * u) ≤ Real.log 6 := by
  have h₁ := res_gap hu
  have h₂ := res_gap (by positivity : 0 < 6 * u)
  have hb := one_add_mul_le_pow (show -2 ≤ Real.exp (-u) - 1 by linarith [Real.exp_pos (-u)]) 6
  rw [show 1 + (Real.exp (-u) - 1) = Real.exp (-u) by ring] at hb
  push_cast at hb
  unfold ψRes
  rw [neg_sub_neg, ← Real.log_div h₂.ne' h₁.ne']
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ h₁, show -(6 * u) = ↑(6 : ℕ) * (-u) by push_cast; ring, Real.exp_nat_mul]
  linarith

lemma B₀_res : B₀ ψRes ≤ Real.log 6 := by
  apply csSup_le
  · exact ⟨_, ⟨⟨1, by simp⟩, rfl⟩⟩
  · rintro _ ⟨u, rfl⟩
    exact ψRes_jump u.property

lemma ψRes_lower (b : ℝ) (u : ℝ) (hu : u ∈ Ioc 0 b) (v : ℝ) (hv : v ∈ Ioc 0 b) :
    Real.exp (-b) * |u - v| ≤ |ψRes u - ψRes v| := by
  wlog h : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm (ψRes u)]
    exact this v hv u hu (le_of_not_ge h)
  have hdiff : Real.exp (-b) * (v - u) ≤ Real.exp (-u) - Real.exp (-v) := by
    have he : Real.exp (-v) * Real.exp (v - u) = Real.exp (-u) := by
      rw [← Real.exp_add]; ring_nf
    have h₁ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hv.2)) (sub_nonneg.mpr h)
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v - u)) (Real.exp_pos (-v)).le
    linarith
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  refine hdiff.trans (le_trans ?_ (le_abs_self _))
  have h₁ := res_gap hu.1
  have h₂ := res_gap hv.1
  have hr := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
  rw [Real.log_div h₁.ne' h₂.ne'] at hr
  have hm : (1 - Real.exp (-u)) / (1 - Real.exp (-v)) ≤
      1 - (Real.exp (-u) - Real.exp (-v)) := by
    rw [div_le_iff₀ h₂]
    nlinarith [mul_nonneg (Real.exp_pos (-v)).le
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h)))]
  unfold ψRes
  linarith

theorem threshold_res : Threshold fRes ψRes where
  pos := fun _ hu => ψRes_pos hu
  root u hu := by
    rw [Sf_res_eq, Critical.S, exp_neg_ψRes hu, sub_add_cancel, Real.log_one]
  inv u hu := by
    unfold ψRes at *
    simp only [neg_neg, Real.exp_log (res_gap hu), sub_sub_cancel, Real.log_exp]
  bounded := by
    refine ⟨Real.log 6, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact ψRes_jump u.property
  lower b _ := ⟨_, Real.exp_pos (-b), ψRes_lower b⟩

theorem fRes_thresholdCond : ThresholdCond fRes where
  toStanding := fRes_firstMoment.toStanding
  pos d _ := Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos _))
  decreasing := fun _ _ _ _ h => Real.log_lt_log (by positivity)
    (add_lt_add_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) _)
  increasing := by
    intro x hx y hy h
    have he (d : ℝ) (hd : 0 ≤ d) : d + fRes d = Critical.S d 0 := by
      rw [← Sf_res_eq, Sf, max_eq_left hd, sub_zero, abs_of_nonneg hd]
    change x + fRes x < y + fRes y
    rw [he x hx, he y hy, Critical.S, Critical.S]
    exact Real.log_lt_log (by positivity) (add_lt_add_right (Real.exp_lt_exp.mpr h) _)
  decay := ⟨1, 1, zero_lt_one, zero_lt_one, Eventually.of_forall fun d => by
    simpa using fRes_le_exp d⟩
  threshold := ⟨ψRes, threshold_res⟩

end
end Critical.Sharp

end

section
/-! Section 4: the difference kernel and its translation specialization.
All measures in the identities may have atoms, including at the evaluation point. -/

open MeasureTheory Set
open scoped ENNReal

namespace Critical.Sharp
open Critical.General
noncomputable section

variable {f ψ : ℝ → ℝ}

def lawCDF (μ : Measure ℝ) (t : ℝ) : ℝ := μ.real (Iic t)

def translateLaw (μ : Measure ℝ) (r : ℝ) : Measure ℝ :=
  μ.map (MeasurableEquiv.addRight r)

def halfSum (μ ν : Measure ℝ) : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (μ + ν)

def oddThreshold (ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u < 0 then -ψ (-u) else if u = 0 then 0 else ψ u

def K (ψ : ℝ → ℝ) (mix : Measure ℝ) (E : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y in ({t} : Set ℝ)ᶜ, E (t + oddThreshold ψ (y - t)) ∂mix

/-- Twice the conditional probability of falling in the closed lower half-line. -/
def cutSum (f : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  (if Sf f x y ≤ t then 1 else 0) + (if Pf f x y ≤ t then 1 else 0)

def stepCDF (f : ℝ → ℝ) (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (∫ y, ∫ x, cutSum f t x y ∂μ ∂μ) / 2

lemma translateLaw_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) :
    IsProbabilityMeasure (translateLaw μ r) :=
  isProbabilityMeasure_map (MeasurableEquiv.addRight r).measurable.aemeasurable

lemma lawCDF_translate (μ : Measure ℝ) (r t : ℝ) :
    lawCDF (translateLaw μ r) t = lawCDF μ (t - r) := by
  unfold lawCDF translateLaw Measure.real
  rw [Measure.map_apply (MeasurableEquiv.addRight r).measurable measurableSet_Iic]
  congr 1
  congr 1
  ext x
  change x + r ≤ t ↔ x ≤ t - r
  exact le_sub_iff_add_le.symm

lemma stepCDF_translate (f : ℝ → ℝ) (μ : Measure ℝ) (r t : ℝ) :
    stepCDF f (translateLaw μ r) t = stepCDF f μ (t - r) := by
  unfold stepCDF translateLaw
  simp_rw [integral_map_equiv]
  simp [cutSum, Sf_shift, Pf_shift, le_sub_iff_add_le]

lemma measurable_branches (hstrict : ∀ y, StrictMono (fun x => Sf f x y)) :
    Measurable (Function.uncurry (Sf f)) ∧ Measurable (Function.uncurry (Pf f)) := by
  have hm : Measurable (fun d : ℝ => f |d|) := by
    simpa [Sf] using (hstrict 0).monotone.measurable.sub
      (measurable_id.max (measurable_const (a := (0 : ℝ))))
  have hd : Measurable (fun p : ℝ × ℝ => f |p.1 - p.2|) :=
    hm.comp (measurable_fst.sub measurable_snd)
  exact ⟨(measurable_fst.max measurable_snd).add hd, (measurable_fst.min measurable_snd).sub hd⟩

private lemma cut_integrable
    (hstrict : ∀ y, StrictMono (fun x => Sf f x y))
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    Integrable (Function.uncurry (cutSum f t)) (μ.prod ν) := by
  obtain ⟨ms, mp⟩ := measurable_branches hstrict
  have hs := measurableSet_le ms (measurable_const (a := t))
  have hp := measurableSet_le mp (measurable_const (a := t))
  simpa only [Function.uncurry, cutSum, indicator, mem_setOf_eq, Pi.add_def] using
    (((integrable_const (μ := μ.prod ν) (1 : ℝ)).indicator hs).add
      ((integrable_const (μ := μ.prod ν) (1 : ℝ)).indicator hp))

/-- Law of a fair choice of the two branches on independent inputs. -/
def stepLaw (f : ℝ → ℝ) (μ : Measure ℝ) : Measure ℝ :=
  halfSum ((μ.prod μ).map (Function.uncurry (Sf f)))
    ((μ.prod μ).map (Function.uncurry (Pf f)))

lemma halfSum_prob (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (halfSum μ ν) := by
  constructor
  simp only [halfSum, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

lemma stepLaw_prob (hstrict : ∀ y, StrictMono (fun x => Sf f x y))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (stepLaw f μ) := by
  obtain ⟨ms, mp⟩ := measurable_branches hstrict
  letI := isProbabilityMeasure_map (μ := μ.prod μ) ms.aemeasurable
  letI := isProbabilityMeasure_map (μ := μ.prod μ) mp.aemeasurable
  exact halfSum_prob _ _

lemma lawCDF_stepLaw (hstrict : ∀ y, StrictMono (fun x => Sf f x y))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    lawCDF (stepLaw f μ) t = stepCDF f μ t := by
  obtain ⟨ms, mp⟩ := measurable_branches hstrict
  have hs := ms (measurableSet_Iic (a := t))
  have hp := mp (measurableSet_Iic (a := t))
  have hi (A : Set (ℝ × ℝ)) (ha : MeasurableSet A) :
      Integrable (A.indicator (1 : ℝ × ℝ → ℝ)) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).indicator ha
  have he : Function.uncurry (cutSum f t) =
      fun p => (Function.uncurry (Sf f) ⁻¹' Iic t).indicator (1 : ℝ × ℝ → ℝ) p +
        (Function.uncurry (Pf f) ⁻¹' Iic t).indicator (1 : ℝ × ℝ → ℝ) p := by
    funext p
    simp [Function.uncurry, cutSum, indicator]
  have hfub := integral_prod_symm _ (cut_integrable hstrict μ μ t)
  change _ = (∫ y, ∫ x, Function.uncurry (cutSum f t) (x,y) ∂μ ∂μ) / 2
  rw [← hfub, he, integral_add (hi _ hs) (hi _ hp), integral_indicator_one hs,
    integral_indicator_one hp]
  unfold lawCDF stepLaw halfSum Measure.real
  rw [Measure.smul_apply, Measure.add_apply, Measure.map_apply ms measurableSet_Iic,
    Measure.map_apply mp measurableSet_Iic, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private lemma above_right (hstrict : ∀ y, StrictMono (fun x => Sf f x y))
    (hn : ∀ d, 0 ≤ d → 0 ≤ f d) (x y : ℝ) : y < Sf f x y := by
  have h : y ≤ Sf f (x - 1) y :=
    (le_max_right _ _).trans (le_add_of_nonneg_right (hn _ (abs_nonneg _)))
  exact h.trans_lt (hstrict y (show x - 1 < x by linarith))

lemma Sf_cut (hstrict : ∀ y, StrictMono (fun x => Sf f x y))
    (hψ : ∀ u, 0 < u → Sf f (-(ψ u)) (-u) = 0)
    {t y : ℝ} (hy : y < t) (x : ℝ) :
    Sf f x y ≤ t ↔ x ≤ t - ψ (t - y) := by
  have h := Sf_shift f (-ψ (t - y)) (-(t - y)) t
  rw [hψ _ (sub_pos.mpr hy), zero_add, show -(t - y) + t = y by ring,
    show -ψ (t - y) + t = t - ψ (t - y) by ring] at h
  exact (iff_of_eq (congrArg (fun z => Sf f x y ≤ z) h.symm)).trans
    (hstrict y).le_iff_le

lemma Pf_cut (hstrict : ∀ y, StrictMono (fun x => Sf f x y))
    (hψ : ∀ u, 0 < u → Sf f (-(ψ u)) (-u) = 0)
    {t y : ℝ} (hy : t < y) (x : ℝ) :
    Pf f x y ≤ t ↔ x ≤ t + ψ (y - t) := by
  have h := Sf_shift f (-ψ (y - t)) (-(y - t)) (-t)
  rw [hψ _ (sub_pos.mpr hy), zero_add, show -(y - t) + -t = -y by ring] at h
  rw [Pf_neg, neg_le, ← h, (hstrict (-y)).le_iff_le]
  constructor <;> intro hx <;> linarith

private lemma cut_integral
    (hstrict : ∀ y, StrictMono (fun x => Sf f x y))
    (hψ : ∀ u, 0 < u → Sf f (-(ψ u)) (-u) = 0)
    (hn : ∀ d, 0 ≤ d → 0 ≤ f d)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (t y : ℝ) :
    (∫ x, cutSum f t x y ∂μ) =
      (if y ≤ t then 1 else 0) +
      ({t} : Set ℝ)ᶜ.indicator (fun z => lawCDF μ (t + oddThreshold ψ (z - t))) y := by
  have hp : ∀ x, Pf f x y < y := by
    intro x
    rw [Pf_neg]
    linarith [above_right hstrict hn (-x) (-y)]
  rcases lt_trichotomy y t with h | h | h
  · have he : (fun x => cutSum f t x y) =
        fun x => (1 : ℝ) + (Iic (t - ψ (t - y))).indicator (1 : ℝ → ℝ) x := by
      funext x
      simp only [cutSum, Sf_cut hstrict hψ h, if_pos ((hp x).trans h).le,
        indicator, mem_Iic, Pi.one_apply, add_comm]
    have hi : Integrable ((Iic (t - ψ (t - y))).indicator (1 : ℝ → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    rw [he, integral_add (integrable_const (1 : ℝ)) hi]
    rw [integral_indicator_one measurableSet_Iic]
    simp [h.le, h.ne, oddThreshold, h, lawCDF, ← sub_eq_add_neg]
  · subst y
    have he : (fun x => cutSum f t x t) = fun _ => (1 : ℝ) := by
      funext x
      simp [cutSum, not_le.mpr (above_right hstrict hn x t), (hp x).le]
    rw [he]
    simp
  · have he : (fun x => cutSum f t x y) =
        (Iic (t + ψ (y - t))).indicator (1 : ℝ → ℝ) := by
      funext x
      simp [cutSum, Pf_cut hstrict hψ h, not_le.mpr (h.trans (above_right hstrict hn x y)),
        indicator]
    rw [he, integral_indicator_one measurableSet_Iic]
    simp [not_le.mpr h, not_lt.mpr h.le, h.ne', oddThreshold, not_lt.mpr (sub_pos.mpr h).le,
      (sub_pos.mpr h).ne', lawCDF]

lemma kernel_integrable (hstrict : ∀ y, StrictMono (fun x => Sf f x y))
    (hψ : ∀ u, 0 < u → Sf f (-(ψ u)) (-u) = 0)
    (hn : ∀ d, 0 ≤ d → 0 ≤ f d)
    (μ ν mix : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure mix] (t : ℝ) :
    IntegrableOn (fun y => (lawCDF μ - lawCDF ν) (t + oddThreshold ψ (y - t)))
      ({t} : Set ℝ)ᶜ mix := by
  rw [← integrable_indicator_iff (measurableSet_singleton t).compl]
  refine ((cut_integrable hstrict μ mix t).integral_prod_right.sub
    (cut_integrable hstrict ν mix t).integral_prod_right).congr ?_
  filter_upwards with y
  simp only [Pi.sub_apply, Function.uncurry_apply_pair, cut_integral hstrict hψ hn,
    add_sub_add_left_eq_sub]
  by_cases h : y = t <;> simp [h]

/-- Polarization by Fubini, before identifying the one-variable cuts. -/
lemma cut_difference (hstrict : ∀ y, StrictMono (fun x => Sf f x y))
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    stepCDF f μ t - stepCDF f ν t =
      ∫ y, ((∫ x, cutSum f t x y ∂μ) - (∫ x, cutSum f t x y ∂ν)) ∂halfSum μ ν := by
  have hi (α β : Measure ℝ) [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
      Integrable (fun y => ∫ x, cutSum f t x y ∂α) β :=
    (cut_integrable hstrict α β t).integral_prod_right
  have hcross : (∫ y, ∫ x, cutSum f t x y ∂ν ∂μ) =
      (∫ y, ∫ x, cutSum f t x y ∂μ ∂ν) := by
    rw [← integral_integral_swap (cut_integrable hstrict ν μ t)]
    have hs : ∀ x y, cutSum f t x y = cutSum f t y x := by
      intro x y
      unfold cutSum
      rw [Sf_sym f x y, Pf_sym f x y]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      integral_congr_ae (Filter.Eventually.of_forall fun y => hs x y))
  unfold halfSum stepCDF
  rw [integral_smul_measure]
  erw [integral_add_measure ((hi μ μ).sub (hi ν μ))
    ((hi μ ν).sub (hi ν ν))]
  simp only [Pi.sub_apply, integral_sub (hi μ μ) (hi ν μ),
    integral_sub (hi μ ν) (hi ν ν), hcross, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul]
  ring

/-- Equation (kernel). Integrability of the difference follows from the cuts;
no regularity assumption on the unused nonpositive branch of ψ is needed. -/
theorem kernel (hstrict : ∀ y, StrictMono (fun x => Sf f x y))
    (hψ : ∀ u, 0 < u → Sf f (-(ψ u)) (-u) = 0)
    (hn : ∀ d, 0 ≤ d → 0 ≤ f d)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    stepCDF f μ t - stepCDF f ν t = K ψ (halfSum μ ν) (lawCDF μ - lawCDF ν) t := by
  rw [cut_difference hstrict, K, ← integral_indicator (measurableSet_singleton t).compl]
  apply integral_congr_ae
  filter_upwards with y
  rw [cut_integral hstrict hψ hn μ, cut_integral hstrict hψ hn ν, add_sub_add_left_eq_sub]
  by_cases h : y = t <;> simp [h]

/-- Equation (update), for every real shift, with no restriction on atoms. -/
theorem update (hstrict : ∀ y, StrictMono (fun x => Sf f x y))
    (hψ : ∀ u, 0 < u → Sf f (-(ψ u)) (-u) = 0)
    (hn : ∀ d, 0 ≤ d → 0 ≤ f d)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (r t : ℝ) :
    stepCDF f μ t - stepCDF f μ (t - r) =
      K ψ (halfSum μ (translateLaw μ r)) (fun x => lawCDF μ x - lawCDF μ (x - r)) t := by
  letI := translateLaw_prob μ r
  simpa only [stepCDF_translate, Pi.sub_def, lawCDF_translate] using
    kernel hstrict hψ hn μ (translateLaw μ r) t

end
end Critical.Sharp

end

section
/-! Deterministic comparison inequalities for §4. -/
namespace Critical.Sharp
noncomputable section
open Real

def m (A ℓ r : ℝ) : ℝ :=
  (A + r + 1 - exp (-r)) / ℓ - r ^ 3 / (16 * ℓ ^ 3)

def windowD (ℓ r : ℝ) : ℝ := (1 + r) / ℓ ^ 3

variable {A ℓ L r s x y B R c ε γ : ℝ}

lemma m_zero (A ℓ : ℝ) : m A ℓ 0 = A / ℓ := by simp [m]

lemma m_upper (A : ℝ) (hl : 0 < ℓ) (hr : 0 ≤ r) :
    m A ℓ r ≤ (A + r + 1) / ℓ := by
  unfold m
  exact (sub_le_self _ (by positivity)).trans
    (div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) hl.le)

lemma m_two (A : ℝ) (hl : 0 < ℓ) : m A ℓ 2 ≤ (A + 3) / ℓ := by
  simpa only [show A + 2 + 1 = A + 3 by ring] using m_upper A hl (by norm_num : (0:ℝ) ≤ 2)

lemma m_scaled (A r : ℝ) (hl : 0 < ℓ) :
    m A ℓ r * ℓ = A + r + 1 - exp (-r) - r ^ 3 / (16 * ℓ ^ 2) := by
  unfold m
  field_simp
  ring

/-- Secant form of the slope estimate, up to 1.3 times the scale. -/
lemma m_slope (A : ℝ) (hl : 0 < ℓ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 13 / 10 * ℓ) :
    3 / 5 * (y - x) / ℓ ≤ m A ℓ y - m A ℓ x := by
  have hsq : y ^ 2 ≤ (13 / 10 * ℓ)^2 := pow_le_pow_left₀ (hx.trans hxy) hy 2
  have hp : y^2 + y*x + x^2 ≤ 32 / 5 * ℓ^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hxy (hx.trans hxy),
      pow_le_pow_left₀ hx hxy 2, sq_nonneg ℓ]
  have hc : (y^3 - x^3) / (16 * ℓ^2) ≤ 2 / 5 * (y-x) := by
    apply (div_le_iff₀ (by positivity : 0 < 16 * ℓ^2)).2
    linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hxy)]
  rw [div_le_iff₀ hl, sub_mul, m_scaled _ _ hl, m_scaled _ _ hl]
  rw [sub_div] at hc
  linarith only [hc, exp_le_exp.mpr (neg_le_neg hxy)]

lemma m_lower (A : ℝ) (hl : 0 < ℓ) (hr : 0 ≤ r) (hb : r ≤ 13 / 10 * ℓ) :
    (A + 3 / 5 * r) / ℓ ≤ m A ℓ r := by
  have h := m_slope A hl (le_refl 0) hr hb
  rw [m_zero, sub_zero] at h
  rw [add_div]
  linarith

lemma m_initial (ha : 0 ≤ A) (hl : 0 < ℓ) (hr : 0 ≤ r) (hb : r ≤ 13 / 10 * ℓ) :
    r / (2 * ℓ) ≤ m A ℓ r := by
  refine le_trans ?_ (m_lower A hl hr hb)
  rw [div_le_div_iff₀ (by positivity) hl]
  nlinarith

lemma m_crossing (ha : 0 ≤ A) (hl : 0 < ℓ) :
    1 ≤ m A ℓ (6 / 5 * ℓ) := by
  rw [← div_self hl.ne', div_le_iff₀ hl, m_scaled _ _ hl]
  have hc : (6 / 5 * ℓ)^3 / (16 * ℓ^2) = 27 / 250 * ℓ := by field_simp; ring
  rw [hc]
  linarith [exp_le_one_iff.mpr (by linarith : -(6 / 5 * ℓ) ≤ 0)]

lemma m_exp_gap (r : ℝ) (hs : 0 ≤ s) :
    exp (-(r+s)) * s^2 ≤ exp (-(r+s)) + exp (-(r-s)) - 2 * exp (-r) := by
  have h : s ≤ exp s - 1 := by linarith [add_one_le_exp s]
  have h₁ : exp (-(r-s)) = exp (-(r+s)) * exp s ^ 2 := by
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  have h₂ : exp (-r) = exp (-(r+s)) * exp s := by rw [← exp_add]; congr 1; ring
  rw [h₁, h₂]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs h 2) (exp_pos (-(r+s))).le]

lemma curve (A r : ℝ) (hl : 0 < ℓ) (hs : 0 ≤ s) :
    m A ℓ (r+s) + m A ℓ (r-s) ≤ 2 * m A ℓ r -
      3*r*s^2 / (8*ℓ^3) - exp (-(r+s))*s^2 / ℓ := by
  have h := div_le_div_of_nonneg_right (m_exp_gap r hs) hl.le
  unfold m
  rw [show 3*r*s^2 / (8*ℓ^3) = (6*r*s^2) / (16*ℓ^3) by ring]
  simp only [div_eq_mul_inv] at *
  linarith only [h]

/-- In the disjoint case the cubic correction actually has favorable sign. -/
lemma m_disjoint (A : ℝ) (hl : 0 < ℓ) (hr : 0 ≤ r) (hs : r ≤ s) (hb : s ≤ B) :
    (A - B - 1) / ℓ ≤ 2 * m A ℓ r - m A ℓ (r+s) := by
  have hc : 2 * (r^3 / (16*ℓ^2)) ≤ (r+s)^3 / (16*ℓ^2) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2*r)
      (by linarith : 2*r ≤ r+s) 3, pow_nonneg hr 3]
  rw [div_le_iff₀ hl, sub_mul, mul_assoc, m_scaled _ _ hl, m_scaled _ _ hl]
  linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hr), exp_pos (-(r+s))]


lemma scale_step (hl : 0 < ℓ) (hg : 0 ≤ γ) (he : L^3 = ℓ^3 + γ) :
    ℓ ≤ L ∧ L - ℓ ≤ γ / ℓ^2 := by
  have h : ℓ ≤ L := by
    by_contra! h
    have hh := (Odd.strictMono_pow (by decide : Odd 3) : StrictMono (fun z : ℝ => z^3)) h
    change L^3 < ℓ^3 at hh
    linarith
  refine ⟨h, (le_div_iff₀ (by positivity : 0 < ℓ^2)).2 ?_⟩
  have hL := hl.trans_le h
  linarith only [he, mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ L^2 + L*ℓ)]

lemma scale_room (hl : 20 ≤ ℓ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (he : L^3 = ℓ^3 + γ) (hr : r ≤ 6 / 5 * L) (hs : s ≤ ℓ / 20) :
    r + s ≤ 13 / 10 * ℓ := by
  have hd := (scale_step (by linarith : 0 < ℓ) hg he).2
  have hd' : γ / ℓ^2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by nlinarith : 0 < ℓ^2)]
    nlinarith
  linarith

lemma reciprocal_step (hl : 0 < ℓ) (hg : 0 ≤ γ) (he : L^3 = ℓ^3 + γ) :
    1 / ℓ - 1 / L ≤ γ / ℓ^4 := by
  obtain ⟨hle, hd⟩ := scale_step hl hg he
  have hL := hl.trans_le hle
  calc
    _ = (L - ℓ) / (ℓ * L) := by field_simp
    _ ≤ (γ / ℓ^2) / (ℓ * ℓ) := by
      exact (div_le_div_of_nonneg_right hd (by positivity : 0 ≤ ℓ*L)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
    _ = _ := by ring

lemma m_step (ha : 0 ≤ A) (hl : 0 < ℓ) (hr : 0 ≤ r)
    (hg : 0 ≤ γ) (he : L^3 = ℓ^3 + γ) :
    m A ℓ r - m A L r ≤ (A+1)*γ*windowD ℓ r / ℓ := by
  have hle := (scale_step hl hg he).1
  have hc : r^3 / (16 * L^3) ≤ r^3 / (16 * ℓ^3) := by gcongr
  have hp : 0 ≤ A + r + 1 - exp (-r) := by
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hr)]
  calc
    _ ≤ (A + r + 1 - exp (-r)) * (1 / ℓ - 1 / L) := by
      unfold m
      simp only [div_eq_mul_inv] at *
      linarith only [hc]
    _ ≤ ((A+1)*(1+r)) * (γ / ℓ^4) := by
      have hu : A + r + 1 - exp (-r) ≤ (A+1)*(1+r) := by
        nlinarith [exp_pos (-r)]
      exact (mul_le_mul_of_nonneg_left (reciprocal_step hl hg he) hp).trans
        (mul_le_mul_of_nonneg_right hu (by positivity))
    _ = _ := by unfold windowD; ring

/-- Uniformly small saturation error; uses only r ≤ 1.3 ℓ. -/
lemma sat_error (hl : 3 ≤ ℓ) (hr : 0 ≤ r) (hb : r ≤ 13 / 10 * ℓ) (he : ε ≤ 1) :
    ε * windowD ℓ r ≤ 1 / ℓ := by
  have hp : 0 < ℓ := by linarith
  have hu : 1 + r ≤ ℓ^2 := by nlinarith
  calc
    _ ≤ 1 * (ℓ^2 / ℓ^3) :=
      mul_le_mul he (div_le_div_of_nonneg_right hu (by positivity))
        (by positivity) (by norm_num)
    _ = _ := by field_simp; ring

lemma sat_mass (ha : 10 ≤ A) (hl : 3 ≤ ℓ) (hr : 0 ≤ r) (hb : r ≤ 13 / 10 * ℓ)
    (he : ε ≤ 1) (hsat : m A ℓ r - ε * windowD ℓ r ≤ x) : 5 / ℓ ≤ x := by
  have hp : 0 < ℓ := by linarith
  have h := (div_le_div_of_nonneg_right (by linarith : 6 ≤ A+3/5*r) hp.le).trans
    (m_lower A hp hr hb)
  linarith only [hsat, sat_error hl hr hb he, h,
    show (6:ℝ)/ℓ = 5/ℓ + 1/ℓ by ring]

lemma sat_width (ha : 10 ≤ A) (hl : 3 ≤ ℓ) (hr : 0 ≤ r) (hb : r ≤ 13 / 10 * ℓ)
    (he : ε ≤ 1) (hsat : m A ℓ r - ε * windowD ℓ r ≤ x) (hx : x ≤ r) :
    1 / ℓ ≤ r :=
  (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 5) (by linarith : 0 ≤ ℓ)).trans
    ((sat_mass ha hl hr hb he hsat).trans hx)


/-- Window comparison up to the working radius, including zero width. -/
def WindowBound (F : ℝ → ℝ) (A ℓ : ℝ) : Prop :=
  ∀ v : ℝ, 0 ≤ v → v ≤ 13 / 10 * ℓ → ∀ t, F t - F (t-v) ≤ m A ℓ v

variable {F : ℝ → ℝ}

lemma window_overlap (h : WindowBound F A ℓ) (hl : 0 < ℓ)
    (hs : |x-y| ≤ r) (hb : r + |x-y| ≤ 13 / 10 * ℓ) :
    (F x - F (x-r)) + (F y - F (y-r)) ≤
      2 * m A ℓ r - 3*r*|x-y|^2 / (8*ℓ^3) - exp (-(r+|x-y|))*|x-y|^2 / ℓ := by
  wlog hxy : x ≤ y generalizing x y
  · rw [add_comm, abs_sub_comm]
    exact this (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) (le_of_not_ge hxy)
  have hp := abs_nonneg (x-y)
  have hu := h (r+|x-y|) (by linarith) hb y
  have hi := h (r-|x-y|) (by linarith) (by linarith) x
  rw [show y-(r+|x-y|) = x-r by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring] at hu
  rw [show x-(r-|x-y|) = y-r by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring] at hi
  exact le_trans (by linarith only [hu,hi]) (curve A r hl hp)

lemma window_disjoint (h : WindowBound F A ℓ) (hf : Monotone F) (hr : 0 ≤ r)
    (hs : r ≤ |x-y|) (hb : r + |x-y| ≤ 13 / 10 * ℓ) :
    (F x - F (x-r)) + (F y - F (y-r)) ≤ m A ℓ (r+|x-y|) := by
  wlog hxy : x ≤ y generalizing x y
  · rw [add_comm, abs_sub_comm]
    exact this (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) (le_of_not_ge hxy)
  have hu := h (r+|x-y|) (by positivity) hb y
  rw [show y-(r+|x-y|) = x-r by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring] at hu
  rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hs
  linarith only [hu, hf (show x ≤ y-r by linarith)]

lemma long_tail (h : WindowBound F A ℓ) (ha : 10 ≤ A) (hl : 3 ≤ ℓ)
    (hr : 10*(A+3) ≤ r) (hb : r ≤ 13 / 10 * ℓ) (he : ε ≤ 1)
    (hsat : m A ℓ r - ε * windowD ℓ r ≤ F x - F (x-r)) :
    4*(A+3) / ℓ ≤ F x - F (x-8*(A+3)) := by
  have hp : 0 < ℓ := by linarith
  have hx : 0 ≤ r-8*(A+3) := by linarith
  have hu := h _ hx (by linarith) (x-8*(A+3))
  rw [show x-8*(A+3)-(r-8*(A+3)) = x-r by ring] at hu
  have hd := m_slope A hp hx (by linarith : r-8*(A+3) ≤ r) hb
  have ht : 4*(A+3)/ℓ + 1/ℓ ≤ 3/5*(r-(r-8*(A+3)))/ℓ := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  linarith only [hu, hd, ht, hsat, sat_error hl (by linarith) hb he]

lemma long_mass (ha : 10 ≤ A) (hl : 0 < ℓ) (hx : 4*(A+3)/ℓ ≤ x)
    (hy : y ≤ m A ℓ 2) : 1 / ℓ ≤ (x-y)/2 := by
  have h : 2 / ℓ ≤ 4*(A+3)/ℓ - (A+3)/ℓ := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hl.le
  linarith only [h, hx, hy.trans (m_two A hl), show (2:ℝ)/ℓ = 2*(1/ℓ) by ring]

/-- Long windows: c is the positive lower bound ψ(R)/2 on separation. -/
def longLoss (c : ℝ) := 3*c^2 / 32

lemma longLoss_pos (hc : 0 < c) : 0 < longLoss c := by unfold longLoss; positivity

lemma long_curve (hl : 0 < ℓ) (hr : 1 ≤ r) (hc : 0 ≤ c) (hs : c ≤ s) :
    2 * longLoss c * windowD ℓ r ≤ 3*r*s^2 / (8*ℓ^3) := by
  have h : (1+r)*c^2 ≤ (2*r)*s^2 := by
    have h₁ : 1+r ≤ 2*r := by linarith
    exact mul_le_mul h₁ (pow_le_pow_left₀ hc hs 2) (sq_nonneg _) (by linarith)
  calc
    _ = (3/2*((1+r)*c^2)) / (8*ℓ^3) := by unfold longLoss windowD; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma long_window (h : WindowBound F A ℓ) (hl : 0 < ℓ) (hr : 1 ≤ r)
    (hc : 0 ≤ c) (hs : c ≤ |x-y|) (hs' : |x-y| ≤ r)
    (hb : r+|x-y| ≤ 13/10*ℓ) (he : ε ≤ longLoss c)
    (hsat : m A ℓ r - ε * windowD ℓ r ≤ F x - F (x-r)) :
    F y - F (y-r) ≤ m A ℓ r - longLoss c * windowD ℓ r := by
  have hd : 0 ≤ windowD ℓ r := div_nonneg (by linarith) (by positivity)
  have ht : 0 ≤ exp (-(r+|x-y|))*|x-y|^2 / ℓ := by positivity
  linarith only [ht, window_overlap h hl hs' hb, long_curve hl hr hc hs,
    mul_le_mul_of_nonneg_right he hd, hsat]


/-- Short windows: c is c_{2R}; this is the loss on one quarter. -/
def shortLoss (R B c : ℝ) := min 1 (exp (-(R+B)) * c^2 / 4) / 2

lemma shortLoss_pos (R B : ℝ) (hc : 0 < c) : 0 < shortLoss R B c := by
  unfold shortLoss
  positivity

lemma short_curve (hl : 0 < ℓ) (hr : r ≤ R) (hc : 0 ≤ c)
    (hs : c / (2*ℓ) ≤ s) (hs' : s ≤ B) :
    2 * (shortLoss R B c / ℓ^3) ≤ exp (-(r+s))*s^2 / ℓ := by
  have he : exp (-(R+B)) ≤ exp (-(r+s)) := exp_le_exp.mpr (by linarith)
  calc
    _ ≤ (exp (-(R+B))*c^2/4) / ℓ^3 := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold shortLoss
      linarith only [min_le_right (1:ℝ) (exp (-(R+B))*c^2/4)]
    _ = exp (-(R+B)) * (c/(2*ℓ))^2 / ℓ := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul he (pow_le_pow_left₀ (by positivity) hs 2)
        (sq_nonneg _) (exp_pos _).le) hl.le

lemma short_disjoint (ha : B + 2 ≤ A) (hl : 1 ≤ ℓ) (hr : 0 ≤ r)
    (hs : r ≤ s) (hs' : s ≤ B) (R c : ℝ) :
    2 * (shortLoss R B c / ℓ^3) ≤ 2 * m A ℓ r - m A ℓ (r+s) := by
  have hp : 0 < ℓ := by linarith
  calc
    _ ≤ 1 / ℓ^3 := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold shortLoss
      linarith only [min_le_left (1:ℝ) (exp (-(R+B))*c^2/4)]
    _ ≤ 1 / ℓ := by
      apply div_le_div_of_nonneg_left (by norm_num) hp
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg ℓ)]
    _ ≤ (A-B-1) / ℓ := div_le_div_of_nonneg_right (by linarith) hp.le
    _ ≤ _ := m_disjoint A hp hr hs hs'

lemma short_pair (h : WindowBound F A ℓ) (hf : Monotone F)
    (ha : B + 2 ≤ A) (hl : 1 ≤ ℓ) (hr : 0 ≤ r) (hr' : r ≤ R)
    (hc : 0 ≤ c) (hs : c/(2*ℓ) ≤ |x-y|) (hs' : |x-y| ≤ B)
    (hb : r+|x-y| ≤ 13/10*ℓ) :
    (F x - F (x-r)) + (F y - F (y-r)) ≤ 2 * (m A ℓ r - shortLoss R B c / ℓ^3) := by
  have hp : 0 < ℓ := by linarith
  rcases le_total |x-y| r with ho | ho
  · have hn : 0 ≤ 3*r*|x-y|^2 / (8*ℓ^3) := by positivity
    linarith only [hn, window_overlap h hp ho hb, short_curve hp hr' hc hs hs']
  · linarith only [window_disjoint h hf hr ho hb, short_disjoint ha hl hr ho hs' R c]

lemma short_quarter {ι : Type*} (u v : Set ι) (shift : ι → ℝ) (t : ℝ)
    (h : WindowBound F A ℓ) (hf : Monotone F)
    (ha : B + 2 ≤ A) (hl : 1 ≤ ℓ) (hr : 0 ≤ r) (hr' : r ≤ R)
    (hc : 0 ≤ c) (hb : r+B ≤ 13/10*ℓ)
    (hsep : ∀ i ∈ u, ∀ j ∈ v, c/(2*ℓ) ≤ |shift i - shift j| ∧ |shift i - shift j| ≤ B) :
    (∀ i ∈ u, F (t+shift i) - F (t+shift i-r) ≤ m A ℓ r - shortLoss R B c / ℓ^3) ∨
    (∀ j ∈ v, F (t+shift j) - F (t+shift j-r) ≤ m A ℓ r - shortLoss R B c / ℓ^3) := by
  by_contra! hn
  obtain ⟨⟨i, hi, hu⟩, j, hj, hv⟩ := hn
  obtain ⟨hs, hs'⟩ := hsep i hi j hj
  rw [← show (t+shift i)-(t+shift j) = shift i - shift j by ring] at hs hs'
  linarith only [hu, hv, short_pair h hf ha hl hr hr' hc hs hs' (by linarith)]

lemma heavy_half (hl : 0 < ℓ) (hm : 5/ℓ ≤ x+y) :
    1/ℓ ≤ x/2 ∨ 1/ℓ ≤ y/2 := by
  have hp : 0 < 1/ℓ := by positivity
  have he : (5:ℝ)/ℓ = 5*(1/ℓ) := by ring
  by_contra! hn
  linarith

lemma quarter_separation (hc : 0 < c)
    (hm : 1/ℓ ≤ x) (hmid : x/2 ≤ s/c) : c/(2*ℓ) ≤ s := by
  rw [le_div_iff₀ hc] at hmid
  calc
    _ = (1/ℓ)/2*c := by ring
    _ ≤ x/2*c := by gcongr
    _ ≤ _ := hmid

lemma small_shift (hl : 3 ≤ ℓ) (hr : 1/ℓ ≤ r) (hx : |x| ≤ 1/ℓ^4) :
    |x| ≤ r/6 := by
  have hp : 0 < ℓ := by linarith
  have h : 6*ℓ ≤ ℓ^4 := by
    have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hl 3
    nlinarith [mul_le_mul_of_nonneg_right h₁ hp.le]
  calc
    _ ≤ 1/ℓ^4 := hx
    _ ≤ 1/(6*ℓ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h
    _ = (1/ℓ)/6 := by ring
    _ ≤ _ := by gcongr

lemma left_half_range (hr : 0 ≤ r) (hx : |x| ≤ r/6)
    (hy : x-r ≤ y) (hy' : y ≤ x-r/2) : -2*r ≤ y ∧ y ≤ -(r/3) := by
  rw [abs_le] at hx
  constructor <;> linarith

lemma right_half_range (hr : 0 ≤ r) (hx : |x| ≤ r/6)
    (hy : x-r/2 ≤ y) (hy' : y ≤ x) : r/3 ≤ y+r ∧ y+r ≤ 2*r := by
  rw [abs_le] at hx
  constructor <;> linarith

lemma image_diameter {ψ : ℝ → ℝ} (hψ : AntitoneOn ψ (Set.Ioi 0))
    (hB : ∀ u, 0 < u → ψ u - ψ (6*u) ≤ B) (hr : 0 < r)
    (hx : r/3 ≤ x) (hx' : x ≤ 2*r) (hy : r/3 ≤ y) (hy' : y ≤ 2*r) :
    |ψ x - ψ y| ≤ B := by
  have hp : 0 < r/3 := by positivity
  have h₁ := hψ hp (hp.trans_le hx) hx
  have h₂ := hψ hp (hp.trans_le hy) hy
  have h₃ := hψ (hp.trans_le hx) (by exact show 0 < 2*r by positivity) hx'
  have h₄ := hψ (hp.trans_le hy) (by exact show 0 < 2*r by positivity) hy'
  have h₅ := hB _ hp
  rw [show 6*(r/3) = 2*r by ring] at h₅
  rw [abs_le]
  constructor <;> linarith


/-- The cap is permanently one after the crossing, not the global minimum
of one and the eventually negative cubic. -/
def mCap (A ℓ r : ℝ) := if r ≤ 6/5*ℓ then min 1 (m A ℓ r) else 1

lemma mCap_le_one (A ℓ r : ℝ) : mCap A ℓ r ≤ 1 := by
  unfold mCap
  split
  · exact min_le_left _ _
  · exact le_rfl

lemma mCap_le_m (ha : 0 ≤ A) (hl : 0 < ℓ) (hb : r ≤ 13/10*ℓ) :
    mCap A ℓ r ≤ m A ℓ r := by
  unfold mCap
  split
  · exact min_le_right _ _
  next h =>
    have hd := m_slope A hl (by positivity : 0 ≤ 6/5*ℓ) (le_of_not_ge h) hb
    have hp : 0 ≤ 3/5*(r-6/5*ℓ)/ℓ :=
      div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (le_of_not_ge h))) hl.le
    linarith only [hd, hp, m_crossing ha hl]

lemma mCap_bound (hx : x ≤ 1) (h : r ≤ 6/5*ℓ → x ≤ m A ℓ r) :
    x ≤ mCap A ℓ r := by
  unfold mCap
  split
  next hb => exact le_min hx (h hb)
  · exact hx

lemma mCap_initial (ha : 0 ≤ A) (hl : 0 < ℓ) (hr : 0 ≤ r)
    (hx : x ≤ 1) (hu : x ≤ r/(2*ℓ)) : x ≤ mCap A ℓ r :=
  mCap_bound hx fun _ => hu.trans (m_initial ha hl hr (by linarith))

lemma mCap_upper (ha : 0 ≤ A) (hl : 0 < ℓ) (hr : 0 ≤ r) :
    mCap A ℓ r ≤ (A+r+1)/ℓ := by
  unfold mCap
  split
  · exact (min_le_right _ _).trans (m_upper A hl hr)
  · rw [le_div_iff₀ hl]
    linarith

lemma windowBound_of_cap (ha : 0 ≤ A) (hl : 0 < ℓ)
    (h : ∀ v : ℝ, 0 < v → ∀ t, F t - F (t-v) ≤ mCap A ℓ v) :
    WindowBound F A ℓ := by
  intro v hv hb t
  rcases hv.eq_or_lt with hzero | hp
  · subst v
    rw [sub_zero, sub_self, m_zero]
    exact div_nonneg ha hl.le
  · exact (h v hp t).trans (mCap_le_m ha hl hb)

lemma center_mass_bound (hl : 0 < ℓ) (hr : 0 ≤ r) (hb : 2*(A+r+1) ≤ ℓ) :
    m A ℓ r ≤ 1/2 := by
  refine (m_upper A hl hr).trans ?_
  rw [div_le_iff₀ hl]
  linarith

lemma long_annulus (ha : 10 ≤ A) (hx : |x| ≤ 1)
    (hy : x-8*(A+3) ≤ y) (hy' : y ≤ x) : |y| ≤ 10*(A+3) := by
  rw [abs_le] at hx ⊢
  constructor <;> linarith

lemma long_separation (ha : B+10 ≤ A) (hr : 10*(A+3) ≤ r)
    (hx : |x| ≤ 1) (hx' : |x| ≤ c) (hy : 2*c ≤ |y|) (hy' : |y| ≤ B) :
    c ≤ |x-y| ∧ |x-y| ≤ B+1 ∧ |x-y| ≤ r := by
  have hu := abs_sub x y
  have hd := abs_abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at hd
  have hh := (le_abs_self _).trans hd
  have hp := abs_nonneg y
  refine ⟨by linarith, by linarith, by linarith⟩

/-- A single scale decrement sufficient for all three average losses. -/
lemma choose_step (ha : 0 ≤ A) (hR : 0 ≤ R) (hc : 0 < c) (hc' : 0 < B) :
    ∃ ε γ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ longLoss c ∧ 0 < γ ∧ γ ≤ 1 ∧
      (A+1)*γ ≤ ε/2 ∧ (A+1)*γ ≤ longLoss c ∧
      (A+1)*γ*(1+R) ≤ B/4 := by
  let e := min 1 (longLoss c)
  have hp := longLoss_pos hc
  have he : 0 < e := by unfold e; positivity
  let d := min (e/2) (B/4/(1+R))
  have hd : 0 < d := by unfold d; positivity
  have h₁ : d ≤ e/2 := min_le_left _ _
  have h₂ : d ≤ B/4/(1+R) := min_le_right _ _
  have h₃ : e ≤ 1 := min_le_left _ _
  have h₄ : e ≤ longLoss c := min_le_right _ _
  have h₅ : 0 < A+1 := by positivity
  refine ⟨e, d/(A+1), he, h₃, h₄, by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ h₅]
    linarith
  · rw [mul_div_cancel₀ _ h₅.ne']
    exact ⟨h₁, by linarith, (le_div_iff₀ (by positivity : 0 < 1+R)).mp h₂⟩

lemma step_far (ha : 0 ≤ A) (hl : 1 ≤ ℓ) (hr : 0 ≤ r)
    (hg : 0 ≤ γ) (he : L^3 = ℓ^3 + γ) (hd : (A+1)*γ ≤ ε/2)
    (hx : x ≤ m A ℓ r - ε*windowD ℓ r / 2) : x ≤ m A L r := by
  have hp : 0 < ℓ := by linarith
  have hD : 0 ≤ windowD ℓ r := by unfold windowD; positivity
  have hu := div_le_self (mul_nonneg (by positivity : 0 ≤ (A+1)*γ) hD) hl
  linarith only [hu, hx, m_step ha hp hr hg he, mul_le_mul_of_nonneg_right hd hD]

lemma step_long (ha : 0 ≤ A) (hl : 0 < ℓ) (hr : 0 ≤ r)
    (hg : 0 ≤ γ) (he : L^3 = ℓ^3 + γ) (hd : (A+1)*γ ≤ longLoss c)
    (hx : x ≤ m A ℓ r - longLoss c * windowD ℓ r * (1/ℓ)) : x ≤ m A L r := by
  have hD : 0 ≤ windowD ℓ r := by unfold windowD; positivity
  have hu := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd hD) hl.le
  have hh := m_step ha hl hr hg he
  simp only [div_eq_mul_inv] at hu hh hx
  linarith only [hu, hh, hx]

lemma step_short (ha : 0 ≤ A) (hl : 0 < ℓ) (hr : 0 ≤ r) (hr' : r ≤ R)
    (hg : 0 ≤ γ) (he : L^3 = ℓ^3 + γ) (hd : (A+1)*γ*(1+R) ≤ B/4)
    (hx : x ≤ m A ℓ r - B / ℓ^3 * (1/(4*ℓ))) : x ≤ m A L r := by
  have hu : (A+1)*γ*(1+r) ≤ B/4 :=
    (mul_le_mul_of_nonneg_left (add_le_add_left hr' 1) (by positivity : 0 ≤ (A+1)*γ)).trans hd
  have ht : (A+1)*γ*windowD ℓ r / ℓ ≤ B / ℓ^3 * (1/(4*ℓ)) := by
    calc
      _ = (A+1)*γ*(1+r) / ℓ^4 := by unfold windowD; ring
      _ ≤ B/4 / ℓ^4 := div_le_div_of_nonneg_right hu (by positivity)
      _ = _ := by ring
  linarith only [ht, hx, m_step ha hl hr hg he]


/-- Scale schedule and the final removal of the uniform leaf width. -/
def curveScale (L γ : ℝ) (n : ℕ) : ℝ := (L^3 + γ * (n:ℝ)) ^ (1/3 : ℝ)

lemma curveScale_cube (hL : 0 ≤ L) (hg : 0 ≤ γ) (n : ℕ) :
    curveScale L γ n ^ 3 = L^3 + γ * (n:ℝ) := by
  unfold curveScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma curveScale_zero (hL : 0 ≤ L) (hg : 0 ≤ γ) : curveScale L γ 0 = L := by
  apply (Odd.strictMono_pow (by decide : Odd 3) : StrictMono (fun z : ℝ => z^3)).injective
  change curveScale L γ 0 ^ 3 = L^3
  simp [curveScale_cube hL hg]

lemma curveScale_succ (hL : 0 ≤ L) (hg : 0 ≤ γ) (n : ℕ) :
    curveScale L γ (n+1) ^ 3 = curveScale L γ n ^ 3 + γ := by
  rw [curveScale_cube hL hg, curveScale_cube hL hg, Nat.cast_succ]
  ring

lemma curveScale_ge (hL : 0 < L) (hg : 0 ≤ γ) (n : ℕ) :
    L ≤ curveScale L γ n :=
  (scale_step hL (by positivity : 0 ≤ γ*(n:ℝ)) (curveScale_cube hL.le hg n)).1

lemma curveScale_lower (hL : 0 ≤ L) (hg : 0 ≤ γ) (n : ℕ) :
    γ^(1/3:ℝ) * (n:ℝ)^(1/3:ℝ) ≤ curveScale L γ n := by
  rw [← Real.mul_rpow hg (Nat.cast_nonneg n)]
  exact Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left (by positivity)) (by norm_num)

lemma mCap_enlarged (ha : 0 ≤ A) (hL : 0 < L) (hg : 0 < γ)
    (hr : 0 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    mCap A (curveScale L γ n) (r+2*L) ≤
      ((A+2*L+1) / γ^(1/3:ℝ)) * (1+r) * (n:ℝ)^(-(1/3:ℝ)) := by
  have hp := hL.trans_le (curveScale_ge hL hg.le n)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  calc
    _ ≤ (A+(r+2*L)+1) / curveScale L γ n := mCap_upper ha hp (by positivity)
    _ ≤ ((A+2*L+1)*(1+r)) / curveScale L γ n :=
      div_le_div_of_nonneg_right (by nlinarith) hp.le
    _ ≤ ((A+2*L+1)*(1+r)) / (γ^(1/3:ℝ) * (n:ℝ)^(1/3:ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (curveScale_lower hL.le hg.le n)
    _ = _ := by rw [Real.rpow_neg hn'.le]; ring

/-- Deterministic induction interface: only the three alternatives for
the next average need to be supplied by the measure argument. -/
theorem curve_induction {H : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 ≤ A) (hL : 1 ≤ L) (hg : 0 ≤ γ)
    (hfar : (A+1)*γ ≤ ε/2) (hlong : (A+1)*γ ≤ longLoss c)
    (hshort : (A+1)*γ*(1+R) ≤ B/4)
    (hone : ∀ n r t, 0 < r → H n r t ≤ 1)
    (hinit : ∀ r t, 0 < r → H 0 r t ≤ r/(2*L))
    (hnext : ∀ (n : ℕ) (ℓ : ℝ), ℓ = curveScale L γ n → L ≤ ℓ →
      (∀ v, 0 < v → v ≤ 13/10*ℓ → ∀ t, H n v t ≤ m A ℓ v) →
      ∀ r t, 0 < r → r ≤ 6/5 * curveScale L γ (n+1) →
      H (n+1) r t ≤ m A ℓ r - ε*windowD ℓ r / 2 ∨
      H (n+1) r t ≤ m A ℓ r - longLoss c * windowD ℓ r * (1/ℓ) ∨
      (r ≤ R ∧ H (n+1) r t ≤ m A ℓ r - B / ℓ^3 * (1/(4*ℓ)))) :
    ∀ n r t, 0 < r → H n r t ≤ mCap A (curveScale L γ n) r := by
  have hp : 0 < L := by linarith
  intro n
  induction n with
  | zero =>
    intro r t hr
    rw [curveScale_zero hp.le hg]
    exact mCap_initial ha hp hr.le (hone 0 r t hr) (hinit r t hr)
  | succ n ih =>
    intro r t hr
    refine mCap_bound (hone _ _ _ hr) fun hb => ?_
    have hl := curveScale_ge hp hg n
    have hpos := hp.trans_le hl
    have he := curveScale_succ hp.le hg n
    have hi := fun v hv hv' t => (ih v t hv).trans (mCap_le_m ha hpos hv')
    rcases hnext n _ rfl hl hi r t hr hb with hf | hlg | ⟨hr', hs⟩
    · exact step_far ha (hL.trans hl) hr.le hg he hfar hf
    · exact step_long ha hpos hr.le hg he hlong hlg
    · exact step_short ha hpos hr.le hr' hg he hshort hs


open Filter

/-- A cutoff of order log ℓ both fits in the comparison range and
forces the central window to have mass at most one half. -/
lemma log_window_eventually (A : ℝ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ ℓ : ℝ in atTop, 0 < C*log ℓ ∧ 2*C*log ℓ ≤ 13/10*ℓ ∧
      m A ℓ (2*C*log ℓ) ≤ 1/2 := by
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_ge_atTop (4*(A+1)),
    Real.isLittleO_log_id_atTop.def (show 0 < 1/(8*C) by positivity)] with ℓ hl ha h
  have hp : 0 < ℓ := by linarith
  have hlog := log_pos hl
  simp only [id_eq, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos hlog] at h
  have hu : 2*C*log ℓ ≤ ℓ/4 := by
    calc
      _ ≤ 2*C*(1/(8*C)*ℓ) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp; ring
  exact ⟨by positivity, by linarith, center_mass_bound hp (by positivity) (by linarith)⟩

lemma exp_cutoff {b M u : ℝ} (hb : 0 < b) (hl : 0 < ℓ)
    (hM : M ≤ ℓ) (hu : 5/b*log ℓ ≤ u) :
    M*exp (-b*u) ≤ 1/ℓ^4 := by
  have hh : -b*u ≤ -(5*log ℓ) := by
    have h := mul_le_mul_of_nonneg_left hu hb.le
    rw [← mul_assoc, mul_div_cancel₀ _ hb.ne'] at h
    linarith
  calc
    _ ≤ ℓ*exp (-(5*log ℓ)) := mul_le_mul hM (exp_le_exp.mpr hh) (exp_pos _).le hl.le
    _ = 1/ℓ^4 := by
      rw [exp_neg, show 5*log ℓ = (5:ℕ)*log ℓ by norm_num, exp_nat_mul, exp_log hl]
      field_simp
      ring

/-- Simultaneous choice of the initial scale. B bounds all separations,
c is the long-window lower separation and b is the tail exponent. -/
lemma choose_curve_scale (A B : ℝ) {b M : ℝ} {ψ : ℝ → ℝ}
    (hc : 0 < c) (hb : 0 < b)
    (htail : ∀ᶠ u : ℝ in atTop, ψ u ≤ M * exp (-b*u)) :
    ∃ L : ℝ, 20 ≤ L ∧ ∀ ℓ : ℝ, L ≤ ℓ →
      B ≤ ℓ/20 ∧ 1/ℓ^4 ≤ 1 ∧ 1/ℓ^4 ≤ c ∧
      0 < 5/b*log ℓ ∧ 2*(5/b)*log ℓ ≤ 13/10*ℓ ∧
      m A ℓ (2*(5/b)*log ℓ) ≤ 1/2 ∧
      ∀ u : ℝ, 5/b*log ℓ ≤ u → ψ u ≤ 1/ℓ^4 := by
  obtain ⟨u₀, h₀⟩ := eventually_atTop.1 htail
  have he : ∀ᶠ ℓ : ℝ in atTop, u₀ ≤ 5/b*log ℓ := by
    exact (Real.tendsto_log_atTop.const_mul_atTop (by positivity : 0 < 5/b)).eventually
      (eventually_ge_atTop u₀)
  obtain ⟨L, hL⟩ := eventually_atTop.1
    ((log_window_eventually A (by positivity : 0 < 5/b)).and he)
  refine ⟨max 20 (max L (max (20*B) (max M (1/c)))), le_max_left _ _, ?_⟩
  intro ℓ hl
  simp only [max_le_iff] at hl
  obtain ⟨hl, hle, hB, hM, hc'⟩ := hl
  obtain ⟨⟨hpos, hfit, hmass⟩, hlog⟩ := hL ℓ hle
  have hp : 0 < ℓ := by linarith
  have hpow : ℓ ≤ ℓ^4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20) hl 3
    nlinarith [mul_le_mul_of_nonneg_right h hp.le]
  have hsmall : 1/ℓ^4 ≤ 1/ℓ := div_le_div_of_nonneg_left (by norm_num) hp hpow
  refine ⟨by linarith, hsmall.trans ?_, hsmall.trans ?_, hpos, hfit, hmass, ?_⟩
  · rw [div_le_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]
    rw [div_le_iff₀ hc] at hc'
    linarith
  · intro u hu
    exact (h₀ u (hlog.trans hu)).trans (exp_cutoff hb hp hM hu)


lemma m_strictMonoOn (A : ℝ) (hl : 0 < ℓ) :
    StrictMonoOn (m A ℓ) (Set.Icc 0 (13/10*ℓ)) := by
  intro x hx y hy hxy
  have hp : 0 < 3/5*(y-x)/ℓ := by
    have := sub_pos.mpr hxy
    positivity
  exact sub_pos.mp (hp.trans_le (m_slope A hl hx.1 hxy.le hy.2))

lemma m_first_crossing (ha : 0 ≤ A) (hl : A < ℓ) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 6/5*ℓ ∧ m A ℓ w = 1 ∧
      (∀ r, 0 ≤ r → r < w → mCap A ℓ r = m A ℓ r ∧ m A ℓ r < 1) ∧
      (∀ r, w ≤ r → mCap A ℓ r = 1) := by
  have hp := ha.trans_lt hl
  have h₀ : m A ℓ 0 < 1 := by
    rw [m_zero, div_lt_iff₀ hp]
    linarith
  have hcont : Continuous (m A ℓ) := by unfold m; fun_prop
  obtain ⟨w, hw, he⟩ := intermediate_value_Icc (by positivity : 0 ≤ 6/5*ℓ)
    hcont.continuousOn (show (1:ℝ) ∈ Set.Icc (m A ℓ 0) (m A ℓ (6/5*ℓ)) from
      ⟨h₀.le, m_crossing ha hp⟩)
  obtain ⟨hw₀, hw₁⟩ := hw
  have hw' : w ∈ Set.Icc 0 (13/10*ℓ) := ⟨hw₀, by linarith⟩
  have hwpos : 0 < w := lt_of_le_of_ne hw₀ (by intro h; rw [← h] at he; linarith)
  refine ⟨w, hwpos, hw₁, he, ?_, ?_⟩
  · intro v hv hvw
    have ht := m_strictMonoOn A hp (show v ∈ Set.Icc 0 (13/10*ℓ) from
      ⟨hv, by linarith⟩) hw' hvw
    rw [he] at ht
    exact ⟨by rw [mCap, if_pos (hvw.le.trans hw₁), min_eq_right ht.le], ht⟩
  · intro v hv
    unfold mCap
    split
    next hb =>
      have ht := (m_strictMonoOn A hp).monotoneOn hw'
        (show v ∈ Set.Icc 0 (13/10*ℓ) from ⟨hw₀.trans hv, by linarith⟩) hv
      rw [he] at ht
      exact min_eq_left ht
    · rfl

lemma uniform_window (hl : 0 < ℓ) (hr : 0 ≤ r) (t : ℝ) :
    min 1 (max 0 (t/(2*ℓ))) - min 1 (max 0 ((t-r)/(2*ℓ))) ≤ r/(2*ℓ) := by
  rw [sub_div]
  have hp : 0 ≤ r/(2*ℓ) := by positivity
  generalize t/(2*ℓ) = a
  generalize h : r/(2*ℓ) = b at *
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- CDF sandwich for X ≤ Y ≤ X + 2L. -/
lemma enlarge_window {G : ℝ → ℝ} (hlo : ∀ t, G t ≤ F t)
    (hhi : ∀ t, F t ≤ G (t+2*L)) (r t : ℝ) :
    F t - F (t-r) ≤ G (t+2*L) - G (t+2*L-(r+2*L)) := by
  rw [show t+2*L-(r+2*L) = t-r by ring]
  exact sub_le_sub (hhi t) (hlo _)

/-- The deterministic long-window conclusion directly in translated
coordinates. Apply to points y in the annulus around t. -/
lemma long_translate {ψ : ℝ → ℝ} (h : WindowBound F A ℓ)
    (ha : ψ 1 + 10 ≤ A) (ha' : 10 ≤ A) (hl : 0 < ℓ)
    (hr : 10*(A+3) ≤ r) (hb : r+(ψ 1+1) ≤ 13/10*ℓ)
    (hψ : AntitoneOn ψ (Set.Ioi 0)) (hpos : 0 < ψ (10*(A+3)))
    (habs : |ψ y| = ψ |y|) (hy : 1 ≤ |y|) (hy' : |y| ≤ 10*(A+3))
    (hx : |x| ≤ 1) (hx' : |x| ≤ ψ (10*(A+3))/2)
    (he : ε ≤ longLoss (ψ (10*(A+3))/2)) (t : ℝ)
    (hsat : m A ℓ r - ε*windowD ℓ r ≤ F (t+x) - F (t+x-r)) :
    F (t+ψ y) - F (t+ψ y-r) ≤
      m A ℓ r - longLoss (ψ (10*(A+3))/2) * windowD ℓ r := by
  have hp : 0 < |y| := by linarith
  have hm : 2*(ψ (10*(A+3))/2) ≤ |ψ y| := by
    rw [habs, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact hψ hp (hp.trans_le hy') hy'
  have hu : |ψ y| ≤ ψ 1 := by
    rw [habs]
    exact hψ (show (0:ℝ) < 1 by norm_num) hp hy
  obtain ⟨hs, hs', hs''⟩ := long_separation ha hr hx hx' hm hu
  rw [← show (t+x)-(t+ψ y) = x-ψ y by ring] at hs hs' hs''
  exact long_window h hl (by linarith) (by positivity) hs hs'' (by linarith) he hsat


/-- Select the heavier half and describe its actual location after
translation. The resulting endpoints are offsets from t. -/
lemma short_half (ha : 10 ≤ A) (hl : 3 ≤ ℓ) (hr : 0 ≤ r) (hb : r ≤ 13/10*ℓ)
    (he : ε ≤ 1) (t : ℝ) (hx : |x| ≤ 1/ℓ^4)
    (hsat : m A ℓ r - ε*windowD ℓ r ≤ F (t+x) - F (t+x-r))
    (hlip : F (t+x) - F (t+x-r) ≤ r) :
    (1/ℓ ≤ (F (t+x-r/2) - F (t+x-r))/2 ∧
      ∀ y ∈ Set.Ioc (t+x-r) (t+x-r/2), -2*r ≤ y-t ∧ y-t ≤ -(r/3)) ∨
    (1/ℓ ≤ (F (t+x) - F (t+x-r/2))/2 ∧
      ∀ y ∈ Set.Ioc (t+x-r/2) (t+x), r/3 ≤ y+r-t ∧ y+r-t ≤ 2*r) := by
  have hm := sat_mass ha hl hr hb he hsat
  have hh := small_shift hl (sat_width ha hl hr hb he hsat hlip) hx
  have hsum : 5/ℓ ≤ (F (t+x-r/2) - F (t+x-r)) + (F (t+x) - F (t+x-r/2)) := by
    linarith only [hm]
  rcases heavy_half (by linarith : 0 < ℓ) hsum with h | h
  · left
    refine ⟨h, ?_⟩
    rintro y ⟨hy, hy'⟩
    exact left_half_range hr hh (by linarith) (by linarith)
  · right
    refine ⟨h, ?_⟩
    rintro y ⟨hy, hy'⟩
    rw [show y+r-t = y-t+r by ring]
    exact right_half_range hr hh (by linarith) (by linarith)

/-- Both signs of the same-side shift estimate, before taking quarters. -/
lemma signed_image_bounds {ψ : ℝ → ℝ} (hψ : AntitoneOn ψ (Set.Ioi 0))
    (hodd : ∀ u, 0 < u → ψ (-u) = -ψ u)
    (hB : ∀ u, 0 < u → ψ u - ψ (6*u) ≤ B)
    (hsep : ∀ u v, 0 < u → u ≤ 2*R → 0 < v → v ≤ 2*R →
      c*|u-v| ≤ |ψ u - ψ v|) (hr : 0 < r) (hr' : r ≤ R)
    (hside : (-2*r ≤ x ∧ x ≤ -(r/3) ∧ -2*r ≤ y ∧ y ≤ -(r/3)) ∨
      (r/3 ≤ x ∧ x ≤ 2*r ∧ r/3 ≤ y ∧ y ≤ 2*r)) :
    c*|x-y| ≤ |ψ x - ψ y| ∧ |ψ x - ψ y| ≤ B := by
  rcases hside with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · have hx : 0 < -x := by linarith
    have hy : 0 < -y := by linarith
    have hd := image_diameter hψ hB hr (x := -x) (y := -y)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hs := hsep (-x) (-y) hx (by linarith) hy (by linarith)
    have h₅ : ψ (-x) = -ψ x := by
      have h := hodd _ hx
      rw [neg_neg] at h
      linarith
    have h₆ : ψ (-y) = -ψ y := by
      have h := hodd _ hy
      rw [neg_neg] at h
      linarith
    rw [h₅, h₆, neg_sub_neg, abs_sub_comm] at hd
    rw [h₅, h₆, neg_sub_neg, neg_sub_neg, abs_sub_comm y x, abs_sub_comm (ψ y) (ψ x)] at hs
    exact ⟨hs,hd⟩
  · exact ⟨hsep _ _ (by linarith) (by linarith) (by linarith) (by linarith),
      image_diameter hψ hB hr h₁ h₂ h₃ h₄⟩

end
end Critical.Sharp

end

section
/-! Section 4: uniform leaves, propagation of CDF bounds, and comparison
with the tree having deterministic zero leaves. -/
open MeasureTheory Set
open scoped ENNReal

namespace Critical.Sharp
open Critical.General
noncomputable section

variable {f : ℝ → ℝ} {L r C : ℝ}

/-- Independent uniform leaves on [0,2L], followed by n fair updates. -/
def smoothLaw (f : ℝ → ℝ) (L : ℝ) : ℕ → Measure ℝ
  | 0 => (ENNReal.ofReal (2 * L))⁻¹ • volume.restrict (Icc 0 (2 * L))
  | n + 1 => stepLaw f (smoothLaw f L n)

lemma smoothLaw_prob (hf : ThresholdCond f) (hL : 0 < L) (n : ℕ) :
    IsProbabilityMeasure (smoothLaw f L n) := by
  induction n with
  | zero =>
    constructor
    rw [smoothLaw, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Icc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top
  | succ n ih =>
    letI := ih
    exact stepLaw_prob hf.strict (smoothLaw f L n)

lemma smoothLaw_succ (hf : ThresholdCond f) (hL : 0 < L) (n : ℕ) (t : ℝ) :
    lawCDF (smoothLaw f L (n+1)) t = stepCDF f (smoothLaw f L n) t := by
  letI := smoothLaw_prob hf hL n
  exact lawCDF_stepLaw hf.strict _ _

lemma lawCDF_sub (ν : Measure ℝ) [IsProbabilityMeasure ν] {a b : ℝ} (h : a ≤ b) :
    lawCDF ν b - lawCDF ν a = ν.real (Ioc a b) := by
  rw [← Iic_diff_Iic, measureReal_diff (Iic_subset_Iic.mpr h) measurableSet_Iic]
  rfl

lemma smoothLaw_zero_window (f : ℝ → ℝ) (hL : 0 < L) (hr : 0 ≤ r) (t : ℝ) :
    (smoothLaw f L 0).real (Ioc (t - r) t) ≤ r / (2 * L) := by
  unfold Measure.real
  rw [smoothLaw, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioc,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm := measure_mono (inter_subset_left (s := Ioc (t-r) t) (t := Icc 0 (2*L)))
    (μ := (volume : Measure ℝ))
  rw [Real.volume_Ioc, sub_sub_cancel] at hm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hr)

/-- One-sided CDF comparison, including the order-preserving case C=0. -/
lemma stepCDF_sub_le (hf : ThresholdCond f) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hC : 0 ≤ C)
    (h : ∀ x, lawCDF μ x - lawCDF ν x ≤ C) (t : ℝ) :
    stepCDF f μ t - stepCDF f ν t ≤ C := by
  obtain ⟨ψ, hψ⟩ := hf.threshold
  letI := halfSum_prob μ ν
  rw [kernel hf.strict hψ.root hf.nonneg, K]
  have hi := kernel_integrable hf.strict hψ.root hf.nonneg μ ν (halfSum μ ν) t
  refine (integral_mono hi (integrable_const C) (fun y => h _)).trans ?_
  rw [integral_const, smul_eq_mul]
  apply mul_le_of_le_one_left hC
  rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measureReal_le_one (μ := halfSum μ ν) (s := ({t} : Set ℝ)ᶜ)

lemma stepCDF_mono (hf : ThresholdCond f) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x, lawCDF μ x ≤ lawCDF ν x) (t : ℝ) :
    stepCDF f μ t ≤ stepCDF f ν t :=
  sub_nonpos.mp (stepCDF_sub_le hf μ ν le_rfl (fun x => sub_nonpos.mpr (h x)) t)

lemma smoothLaw_window (hf : ThresholdCond f) (hL : 0 < L) (n : ℕ)
    (hr : 0 ≤ r) (t : ℝ) :
    lawCDF (smoothLaw f L n) t - lawCDF (smoothLaw f L n) (t-r) ≤ r / (2*L) := by
  induction n generalizing t with
  | zero =>
    letI := smoothLaw_prob hf hL 0
    rw [lawCDF_sub _ (sub_le_self _ hr)]
    exact smoothLaw_zero_window f hL hr t
  | succ n ih =>
    letI := smoothLaw_prob hf hL n
    letI := translateLaw_prob (smoothLaw f L n) r
    rw [smoothLaw_succ hf hL, smoothLaw_succ hf hL, ← stepCDF_translate]
    exact stepCDF_sub_le hf _ _ (by positivity) (fun x => by
      rw [lawCDF_translate]
      exact ih x) t

lemma smoothLaw_window_le (hf : ThresholdCond f) (hL : 1 ≤ L) (n : ℕ)
    (hr : 0 ≤ r) (t : ℝ) :
    lawCDF (smoothLaw f L n) t - lawCDF (smoothLaw f L n) (t-r) ≤ r :=
  (smoothLaw_window hf (by linarith : 0 < L) n hr t).trans
    (div_le_self hr (by linarith))

lemma smoothLaw_lipschitz (hf : ThresholdCond f) (hL : 1 ≤ L) (n : ℕ) :
    LipschitzWith 1 (lawCDF (smoothLaw f L n)) := by
  letI := smoothLaw_prob hf (by linarith : 0 < L) n
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this y x (le_of_not_ge h)
  have hr := sub_nonneg.mpr h
  have hm : lawCDF (smoothLaw f L n) y ≤ lawCDF (smoothLaw f L n) x :=
    measureReal_mono (Iic_subset_Iic.mpr h)
  rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg hr]
  simpa only [sub_sub_cancel] using smoothLaw_window_le hf hL n hr x

lemma smoothLaw_Ioc_le (hf : ThresholdCond f) (hL : 1 ≤ L) (n : ℕ)
    (hr : 0 ≤ r) (t : ℝ) :
    (smoothLaw f L n).real (Ioc (t-r) t) ≤ r := by
  letI := smoothLaw_prob hf (by linarith : 0 < L) n
  rw [← lawCDF_sub _ (sub_le_self _ hr)]
  exact smoothLaw_window_le hf hL n hr t

/-- The averaging law in (update) obeys the same interval bound as the leaves'
descendants, regardless of the translation used in the mixture. -/
lemma smoothLaw_halfSum_Ioc_le (hf : ThresholdCond f) (hL : 1 ≤ L) (n : ℕ)
    (shift : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (halfSum (smoothLaw f L n) (translateLaw (smoothLaw f L n) shift)).real
      (Ioc a b) ≤ b - a := by
  let ν := smoothLaw f L n
  letI : IsProbabilityMeasure ν := smoothLaw_prob hf (by linarith : 0 < L) n
  letI := translateLaw_prob ν shift
  have hi (u v : ℝ) (h : u ≤ v) : lawCDF ν v - lawCDF ν u ≤ v - u := by
    simpa only [sub_sub_cancel] using smoothLaw_window_le hf hL n (sub_nonneg.mpr h) v
  have h₁ := hi a b hab
  have h₂ := hi (a-shift) (b-shift) (sub_le_sub_right hab shift)
  rw [lawCDF_sub ν hab] at h₁
  rw [← lawCDF_translate, ← lawCDF_translate, lawCDF_sub _ hab] at h₂
  change (halfSum ν (translateLaw ν shift)).real (Ioc a b) ≤ _
  have he : (halfSum ν (translateLaw ν shift)).real (Ioc a b) =
      (2 : ℝ)⁻¹ * (ν + translateLaw ν shift).real (Ioc a b) := by
    simp only [halfSum, Measure.real, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [he, measureReal_add_apply]
  linarith

section Tree
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (T : Critical.History μ)

omit [IsProbabilityMeasure μ] in
lemma Xf_lawCDF (hf : Standing f) (n : ℕ) (t : ℝ) :
    lawCDF (μ.map (Xf T f n)) t = Ff T f n t := by
  unfold lawCDF Measure.real
  rw [Measure.map_apply (mXf T f hf n) measurableSet_Iic]
  rfl

lemma Xf_integral (hf : Standing f) (n : ℕ) (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ x, g x ∂μ.map (Xf T f n)) = EF T f n g := by
  rw [integral_map (mXf T f hf n).aemeasurable hg.aestronglyMeasurable]
  exact Critical.History.evalSum (ptsF T f n) (atomF T f n) (matomF T f hf n)
    (uniqF T f n) _ g (fun x z hz => congrArg g (show Xf T f n z = x from hz))

/-- The independent-branch update agrees with the History recursion. -/
lemma Xf_stepCDF (hf : ThresholdCond f) (n : ℕ) (t : ℝ) :
    Ff T f (n+1) t = stepCDF f (μ.map (Xf T f n)) t := by
  letI := isProbabilityMeasure_map (μ := μ) (mXf T f hf.toStanding n).aemeasurable
  have hcut : Measurable (Function.uncurry (cutSum f t)) := by
    obtain ⟨ms, mp⟩ := measurable_branches hf.strict
    exact (Measurable.ite (measurableSet_le ms (measurable_const (a := t)))
      measurable_const measurable_const).add
      (Measurable.ite (measurableSet_le mp (measurable_const (a := t)))
        measurable_const measurable_const)
  have hi (y : ℝ) : Measurable (fun x => cutSum f t x y) :=
    hcut.comp (measurable_id.prodMk measurable_const)
  have ho : Measurable (fun y => ∫ x, cutSum f t x y ∂μ.map (Xf T f n)) :=
    hcut.stronglyMeasurable.integral_prod_left'.measurable
  have e : Ff T f (n+1) t = EF T f (n+1) (fun x => if x ≤ t then 1 else 0) := by
    simpa [Ff] using expectF T f hf.toStanding (n+1) (Iic t) measurableSet_Iic
  rw [e, updateF T f hf.toStanding, stepCDF, Xf_integral T hf.toStanding n _ ho]
  simp_rw [fun y => Xf_integral T hf.toStanding n _ (hi y)]
  rw [swapEF T f n n (avgF f (fun x => if x ≤ t then 1 else 0))]
  simp only [avgF, cutSum, divEF]

private lemma smoothLaw_zero_left (f : ℝ → ℝ) {t : ℝ} (ht : t < 0) :
    lawCDF (smoothLaw f L 0) t = 0 := by
  have he : Iic t ∩ Icc 0 (2*L) = ∅ := by
    exact eq_empty_iff_forall_not_mem.mpr fun x hx =>
      (not_le.mpr ht) (hx.2.1.trans hx.1)
  rw [lawCDF, Measure.real, smoothLaw, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Iic, he]
  simp

private lemma smoothLaw_zero_right (f : ℝ → ℝ) (hL : 0 < L) {t : ℝ} (ht : 2*L ≤ t) :
    lawCDF (smoothLaw f L 0) t = 1 := by
  have he : Iic t ∩ Icc 0 (2*L) = Icc 0 (2*L) :=
    inter_eq_right.mpr (fun _ hx => hx.2.trans ht)
  rw [lawCDF, Measure.real, smoothLaw, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Iic, he, Real.volume_Icc, sub_zero, smul_eq_mul,
    ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, ENNReal.toReal_one]

/-- The smoothed tree lies stochastically between the zero tree and its +2L shift. -/
theorem smoothLaw_sandwich (hf : ThresholdCond f) (hL : 0 < L) (n : ℕ) (t : ℝ) :
    Ff T f n (t - 2*L) ≤ lawCDF (smoothLaw f L n) t ∧
    lawCDF (smoothLaw f L n) t ≤ Ff T f n t := by
  induction n generalizing t with
  | zero =>
    letI := smoothLaw_prob hf hL 0
    constructor
    · by_cases h : 2*L ≤ t
      · rw [smoothLaw_zero_right f hL h]
        exact measureReal_le_one
      · have ht : ¬ (0 : ℝ) ≤ t - 2*L := by linarith
        simp only [Ff, Xf, ht, setOf_false, measureReal_empty]
        exact measureReal_nonneg
    · by_cases h : 0 ≤ t
      · simp only [Ff, Xf, h, setOf_true, measureReal_univ_eq_one]
        exact measureReal_le_one
      · rw [smoothLaw_zero_left f (lt_of_not_ge h)]
        exact measureReal_nonneg
  | succ n ih =>
    letI := smoothLaw_prob hf hL n
    letI := isProbabilityMeasure_map (μ := μ) (mXf T f hf.toStanding n).aemeasurable
    letI := translateLaw_prob (μ.map (Xf T f n)) (2*L)
    rw [Xf_stepCDF T hf, smoothLaw_succ hf hL, Xf_stepCDF T hf, ← stepCDF_translate]
    constructor
    · apply stepCDF_mono hf
      intro x
      rw [lawCDF_translate, Xf_lawCDF T hf.toStanding]
      exact (ih x).1
    · apply stepCDF_mono hf
      intro x
      rw [Xf_lawCDF T hf.toStanding]
      exact (ih x).2

lemma winF_le_smoothLaw (hf : ThresholdCond f) (hL : 0 < L) (n : ℕ)
    (hr : 0 ≤ r) (t : ℝ) :
    μ.real (winF T f r n t) ≤ lawCDF (smoothLaw f L n) (t + 2*L) -
      lawCDF (smoothLaw f L n) (t - r) := by
  have htop := (smoothLaw_sandwich T hf hL n (t + 2*L)).1
  rw [add_sub_cancel_right] at htop
  refine le_trans ?_ (sub_le_sub htop (smoothLaw_sandwich T hf hL n (t-r)).2)
  letI := isProbabilityMeasure_map (μ := μ) (mXf T f hf.toStanding n).aemeasurable
  rw [← Xf_lawCDF T hf.toStanding, ← Xf_lawCDF T hf.toStanding,
    lawCDF_sub _ (sub_le_self _ hr), Measure.real, Measure.real,
    Measure.map_apply (mXf T f hf.toStanding n) measurableSet_Ioc]
  exact le_rfl

/-- Remove the smoothing by enlarging the window exactly once, not at each level. -/
theorem Qf_le_of_smoothLaw (hf : ThresholdCond f) (hL : 0 < L) (n : ℕ)
    (hr : 0 ≤ r)
    (h : ∀ t, lawCDF (smoothLaw f L n) t -
      lawCDF (smoothLaw f L n) (t - (r + 2*L)) ≤ C) :
    Qf T f n r ≤ C := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨t, rfl⟩
  refine (winF_le_smoothLaw T hf hL n hr t).trans ?_
  simpa only [show t + 2*L - (r + 2*L) = t - r by ring] using h (t + 2*L)

theorem Qf_le_of_smoothLaw_Ioc (hf : ThresholdCond f) (hL : 0 < L) (n : ℕ)
    (hr : 0 ≤ r)
    (h : ∀ t, (smoothLaw f L n).real (Ioc (t - (r + 2*L)) t) ≤ C) :
    Qf T f n r ≤ C := by
  letI := smoothLaw_prob hf hL n
  apply Qf_le_of_smoothLaw T hf hL n hr
  intro t
  rw [lawCDF_sub _ (by linarith)]
  exact h t

end Tree
end
end Critical.Sharp

end

section
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace Critical.Sharp
open Critical.General
noncomputable section
variable {f ψ : ℝ → ℝ} {A ℓ r R c ε t a b : ℝ} {μ ν : Measure ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma cdf_inc (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone (lawCDF μ) :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

lemma interval_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : a ≤ b) :
    μ.real (Ioc a b) = lawCDF μ b - lawCDF μ a := by
  rw [← Iic_diff_Iic, measureReal_diff (Iic_subset_Iic.mpr h) measurableSet_Iic]
  rfl

lemma mix_real (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Set ℝ) :
    (halfSum μ ν).real s = (μ.real s + ν.real s) / 2 := by
  simp only [halfSum, Measure.real, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  ring

def mixture (μ : Measure ℝ) (r : ℝ) := halfSum μ (translateLaw μ r)

instance mix_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) :
    IsProbabilityMeasure (mixture μ r) := by
  letI := translateLaw_prob μ r
  exact halfSum_prob _ _

lemma mix_interval (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) (h : a ≤ b) :
    (mixture μ r).real (Ioc a b) = ((lawCDF μ b - lawCDF μ a) +
    (lawCDF μ (b-r) - lawCDF μ (a-r))) / 2 := by
  letI := translateLaw_prob μ r
  rw [mixture, mix_real, interval_cdf _ h, interval_cdf _ h, lawCDF_translate, lawCDF_translate]

lemma mix_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) (s : Set ℝ) :
    μ.real s / 2 ≤ (mixture μ r).real s := by
  letI := translateLaw_prob μ r
  rw [mixture, mix_real]
  gcongr
  exact le_add_of_nonneg_right measureReal_nonneg

lemma avg_loss (hf : ThresholdCond f) (hψ : Threshold f ψ) (hr : 0 < r)
    (h : ∀ x, lawCDF μ x - lawCDF μ (x-r) ≤ b)
    (s : Set ℝ) (hs : MeasurableSet s) (ht : t ∉ s)
    (hloss : ∀ y ∈ s, lawCDF μ (t+oddThreshold ψ (y-t)) -
        lawCDF μ (t+oddThreshold ψ (y-t)-r) ≤ b - c) :
    stepCDF f μ t - stepCDF f μ (t-r) ≤ b - c * (mixture μ r).real s := by
  letI := translateLaw_prob μ r
  have hb : 0 ≤ b := (sub_nonneg.mpr (cdf_inc μ (sub_le_self t hr.le))).trans (h t)
  rw [update hf.strict hψ.root hf.nonneg, K, ← integral_indicator (measurableSet_singleton t).compl]
  let g := fun y => lawCDF μ (t+oddThreshold ψ (y-t)) - lawCDF μ (t+oddThreshold ψ (y-t)-r)
  have hi := (integrable_const (μ := mixture μ r) c).indicator hs
  have hu := (integrable_const (μ := mixture μ r) b).sub hi
  have hle : ∀ y, ({t} : Set ℝ)ᶜ.indicator g y ≤ b - s.indicator (fun _ => c) y := by
    intro y
    by_cases hy : y ∈ s
    · have hn : y ≠ t := by rintro rfl; exact ht hy
      rw [indicator_of_mem (show y ∈ ({t} : Set ℝ)ᶜ from hn), indicator_of_mem hy]
      exact hloss y hy
    rw [indicator_of_not_mem hy, sub_zero]
    by_cases hy' : y ∈ ({t} : Set ℝ)ᶜ
    · rw [indicator_of_mem hy']; exact h _
    · rw [indicator_of_not_mem hy']; exact hb
  have hnn : ∀ y, 0 ≤ ({t} : Set ℝ)ᶜ.indicator g y := by
    intro y
    apply indicator_nonneg
    intro z _
    exact sub_nonneg.mpr (cdf_inc μ (sub_le_self _ hr.le))
  refine (integral_mono_of_nonneg (Eventually.of_forall hnn) hu (Eventually.of_forall hle)).trans_eq ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) hi, integral_indicator_const _ hs, integral_const]
  simp [mul_comm]

lemma Threshold.far (hf : ThresholdCond f) (hψ : Threshold f ψ) :
    ∀ᶠ l : ℝ in atTop, ∀ u, l/10 ≤ u → ψ u ≤ 1/l^4 := by
  obtain ⟨C,d,hC,hd,he⟩ := hf.decay
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  have h := (tendsto_exp_mul_div_rpow_atTop (4:ℝ) (d/20) (by positivity)).eventually
    (eventually_ge_atTop C)
  filter_upwards [h, eventually_ge_atTop (20*ψ 1), eventually_ge_atTop (20*N),
      eventually_ge_atTop (20:ℝ)] with l hl h₁ h₂ h₃
  intro u hu
  have hp : 0 < l := by linarith
  have hu' : 0 < u := by linarith
  have hpu : ψ u ≤ ψ 1 := (hψ.anti hf).antitoneOn (by simp) hu' (by linarith)
  have huψ : ψ u ≤ u := by linarith
  have heq := hψ.root u hu'
  rw [Sf, max_eq_left (neg_le_neg huψ), show -ψ u - -u = u-ψ u by ring,
    abs_of_nonneg (sub_nonneg.mpr huψ)] at heq
  have hle : ψ u ≤ C * Real.exp (-(d/20) * l) := by
    rw [show ψ u = f (u-ψ u) by linarith]
    apply (hN _ (by linarith)).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (show l/20 ≤ u-ψ u by linarith) hd.le]
  rw [show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast,
    le_div_iff₀ (by positivity : 0 < l^4)] at hl
  refine hle.trans ?_
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using hl

lemma odd_abs (hψ : Threshold f ψ) {u : ℝ} (hu : u ≠ 0) :
    |oddThreshold ψ u| = ψ |u| := by
  rcases lt_or_gt_of_ne hu with h|h
  · rw [oddThreshold, if_pos h, abs_neg, abs_of_pos (hψ.pos _ (by linarith)), abs_of_neg h]
  · rw [oddThreshold, if_neg (not_lt.mpr h.le), if_neg hu, abs_of_pos (hψ.pos _ h), abs_of_pos h]

lemma saturation (hf : ThresholdCond f) (hψ : Threshold f ψ) (hr : 0 < r)
    (h : WindowBound (lawCDF μ) A ℓ) (hl : 20 ≤ ℓ) (ha : 2*(A+ℓ/5+1) ≤ ℓ)
    (hb : r ≤ 13/10*ℓ) (he : 0 < ε) (hfar : ∀ u, ℓ/10 ≤ u → ψ u ≤ 1/ℓ^4)
    (hh : m A ℓ r - ε * windowD ℓ r / 2 < stepCDF f μ t - stepCDF f μ (t-r)) :
    ∃ x, |x| ≤ 1/ℓ^4 ∧ m A ℓ r - ε * windowD ℓ r ≤
      lawCDF μ (t+x) - lawCDF μ (t+x-r) := by
  have hp : 0 < ℓ := by linarith
  let s := Ioc (t-ℓ/10) (t+ℓ/10)
  have hm : (mixture μ r).real s ≤ 1/2 := by
    unfold s
    rw [mix_interval μ r (by linarith : t-ℓ/10 ≤ t+ℓ/10)]
    have hc (z : ℝ) := (h (ℓ/5) (by positivity) (by linarith) z).trans
      (center_mass_bound hp (by positivity) ha)
    convert (show (lawCDF μ (t+ℓ/10) - lawCDF μ (t+ℓ/10-ℓ/5) +
      (lawCDF μ (t+ℓ/10-r) - lawCDF μ (t+ℓ/10-r-ℓ/5))) / 2 ≤ 1/2 from
      by linarith [hc (t+ℓ/10), hc (t+ℓ/10-r)]) using 1 <;> ring_nf
  by_contra! hn
  have hs : MeasurableSet s := measurableSet_Ioc
  have ht : t ∉ sᶜ := not_not.mpr ⟨by linarith, by linarith⟩
  have hu := avg_loss hf hψ hr (h r hr.le hb) sᶜ hs.compl ht
    (c := ε * windowD ℓ r) (by
      intro y hy
      have hy' : ℓ/10 ≤ |y-t| := by
        by_contra! hlt
        exact hy (show y ∈ s from ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩)
      exact (hn _ (by rw [odd_abs hψ (abs_pos.mp (by linarith : 0 < |y-t|))]; exact hfar _ hy')).le)
  rw [measureReal_compl hs, measureReal_univ_eq_one] at hu
  have hd : 0 ≤ ε * windowD ℓ r := by unfold windowD; positivity
  linarith only [hh, hu, mul_le_mul_of_nonneg_left hm hd]

lemma long_update (hf : ThresholdCond f) (hψ : Threshold f ψ)
    (h : WindowBound (lawCDF μ) A ℓ) (hl : 20 ≤ ℓ) (ha : 10 ≤ A)
    (hA : ψ 1 + 10 ≤ A) (hr : 10*(A+3) ≤ r) (hb : r+ (ψ 1+1) ≤ 13/10*ℓ)
    (hc : c = ψ (10*(A+3))/2) (he : ε ≤ 1) (he' : ε ≤ longLoss c)
    {x : ℝ} (hx : |x| ≤ 1) (hx' : |x| ≤ c)
    (hsat : m A ℓ r - ε * windowD ℓ r ≤ lawCDF μ (t+x) - lawCDF μ (t+x-r)) :
    stepCDF f μ t - stepCDF f μ (t-r) ≤ m A ℓ r - longLoss c * windowD ℓ r * (1/ℓ) := by
  have hp : 0 < ℓ := by linarith
  have hrp : 0 < r := by linarith
  have hcp : 0 < c := by rw [hc]; exact half_pos (hψ.pos _ (by linarith))
  have hb' : r ≤ 13/10*ℓ := by linarith [hψ.pos 1 zero_lt_one]
  let u := Ioc (t+x-8*(A+3)) (t+x)
  let v := Ioc (t-1) (t+1)
  have hu : 4*(A+3)/ℓ ≤ μ.real u := by
    unfold u
    rw [interval_cdf μ (by linarith : t+x-8*(A+3) ≤ t+x)]
    exact long_tail h ha (by linarith) hr hb' he hsat
  have hv : μ.real v ≤ m A ℓ 2 := by
    unfold v
    rw [interval_cdf μ (by linarith : t-1 ≤ t+1), show t-1 = t+1-2 by ring]
    exact h _ (by norm_num) (by linarith) _
  have hm : 1/ℓ ≤ (mixture μ r).real (u \ v) :=
    (long_mass ha hp hu hv).trans ((div_le_div_of_nonneg_right le_measureReal_diff (by norm_num)).trans
      (mix_left _ _ _))
  have ht : t ∉ u \ v := fun hy => hy.2 ⟨by linarith, by linarith⟩
  refine (avg_loss hf hψ hrp (h r hrp.le hb') (u \ v) (measurableSet_Ioc.diff measurableSet_Ioc)
    ht (c := longLoss c * windowD ℓ r) ?_).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hm
      (mul_nonneg (longLoss_pos hcp).le (by unfold windowD; positivity))) _)
  rintro y ⟨⟨hy, hy'⟩, hv'⟩
  have hlow : 1 ≤ |y-t| := by
    by_contra! hlt
    exact hv' ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  have hhigh : |y-t| ≤ 10*(A+3) := long_annulus ha hx (by linarith) (by linarith)
  have hypos : 0 < |y-t| := by linarith
  have hshift := odd_abs hψ (abs_pos.mp hypos)
  have hb₁ : 2*c ≤ |oddThreshold ψ (y-t)| := by
    rw [hshift, hc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact (hψ.anti hf).antitoneOn hypos (hypos.trans_le hhigh) hhigh
  have hb₂ : |oddThreshold ψ (y-t)| ≤ ψ 1 := by
    rw [hshift]
    exact (hψ.anti hf).antitoneOn (by simp) hypos hlow
  obtain ⟨h₁,h₂,h₃⟩ := long_separation hA hr hx hx' hb₁ hb₂
  rw [← show t+x-(t+oddThreshold ψ (y-t)) = x-oddThreshold ψ (y-t) by ring] at h₁ h₂ h₃
  exact long_window h hp (by linarith) hcp.le h₁ h₃ (by linarith) he' hsat

lemma mix_lip (hlip : LipschitzWith 1 (lawCDF μ)) (r : ℝ) :
    LipschitzWith 1 (lawCDF (mixture μ r)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  wlog h : y ≤ x generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y x (le_of_not_ge h)
  have hu (a b : ℝ) := hlip.dist_le_mul a b
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hu ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr (cdf_inc _ h)), ← interval_cdf _ h, mix_interval μ r h]
  have hv := hu (x-r) (y-r)
  rw [sub_sub_sub_cancel_right] at hv
  linarith [(abs_le.mp hv).2, (abs_le.mp (hu x y)).2]

lemma quarters (hl : 0 < ℓ) (hab : a ≤ b) (hlip : LipschitzWith 1 (lawCDF μ))
    (hm : 1/ℓ ≤ μ.real (Ioc a b)) :
    ∃ p q : ℝ, a ≤ p ∧ p ≤ q ∧ q ≤ b ∧ 1/(2*ℓ) ≤ q-p ∧
      1/(4*ℓ) ≤ μ.real (Ioc a p) ∧ 1/(4*ℓ) ≤ μ.real (Ioc q b) := by
  rw [interval_cdf μ hab] at hm
  have hq : 1/(4*ℓ) = (1/ℓ)/4 := by ring
  have hq' : 1/(2*ℓ) = (1/ℓ)/2 := by ring
  have hp : 0 < 1/ℓ := by positivity
  have hit := intermediate_value_Icc hab hlip.continuous.continuousOn
  obtain ⟨p,⟨hap,hpb⟩,hep⟩ := hit (show lawCDF μ a + 1/(4*ℓ) ∈ Icc (lawCDF μ a)
    (lawCDF μ b) from ⟨by linarith, by linarith⟩)
  obtain ⟨q,⟨haq,hqb⟩,heq⟩ := hit (show lawCDF μ b - 1/(4*ℓ) ∈ Icc (lawCDF μ a)
    (lawCDF μ b) from ⟨by linarith, by linarith⟩)
  have hpq : p ≤ q := by
    by_contra! hlt
    linarith [cdf_inc μ hlt.le]
  have hu := hlip.dist_le_mul q p
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.mpr hpq)] at hu
  rw [abs_of_nonneg (sub_nonneg.mpr (cdf_inc μ hpq))] at hu
  refine ⟨p,q,hap,hpq,hqb,by linarith, ?_, ?_⟩
  · rw [interval_cdf _ hap]; linarith
  · rw [interval_cdf _ hqb]; linarith

def sideBand (a b t r : ℝ) : Prop :=
  (∀ y ∈ Ioc a b, r/3 ≤ -(y-t) ∧ -(y-t) ≤ 2*r) ∨
  (∀ y ∈ Ioc a b, r/3 ≤ y-t ∧ y-t ≤ 2*r)

lemma heavy_band (μ : Measure ℝ) [IsProbabilityMeasure μ] (hl : 0 < ℓ) (hr : 0 < r)
    {x : ℝ} (hx : |x| ≤ r/6) (hm : 5/ℓ ≤ lawCDF μ (t+x) - lawCDF μ (t+x-r)) :
    ∃ a b, a ≤ b ∧ 1/ℓ ≤ (mixture μ r).real (Ioc a b) ∧ sideBand a b t r := by
  rcases heavy_half (x := lawCDF μ (t+x-r/2) - lawCDF μ (t+x-r))
    (y := lawCDF μ (t+x) - lawCDF μ (t+x-r/2)) hl (by linarith) with h|h
  · refine ⟨t+x-r, t+x-r/2, by linarith, ?_, Or.inl ?_⟩
    · apply le_trans _ (mix_left μ r _)
      rw [interval_cdf _ (by linarith)]
      exact h
    · rintro y ⟨hy,hy'⟩
      obtain ⟨h₁,h₂⟩ := left_half_range (y := y-t) hr.le hx (by linarith) (by linarith)
      constructor <;> linarith
  · refine ⟨t+x-r/2+r, t+x+r, by linarith, ?_, Or.inr ?_⟩
    · rw [mix_interval _ _ (by linarith), add_sub_cancel_right, add_sub_cancel_right]
      linarith [cdf_inc μ (show t+x-r/2+r ≤ t+x+r by linarith)]
    · rintro y ⟨hy,hy'⟩
      obtain ⟨h₁,h₂⟩ := right_half_range (y := y-t-r) hr.le hx (by linarith) (by linarith)
      constructor <;> linarith

lemma band_separation (hf : ThresholdCond f) (hψ : Threshold f ψ) (hr : 0 < r) (hr' : r ≤ R)
    (hlow : ∀ u ∈ Ioc 0 (2*R), ∀ v ∈ Ioc 0 (2*R), c * |u-v| ≤ |ψ u-ψ v|)
    (hb : sideBand a b t r) {y z : ℝ} (hy : y ∈ Ioc a b) (hz : z ∈ Ioc a b) :
    c * |y-z| ≤ |oddThreshold ψ (y-t) - oddThreshold ψ (z-t)| ∧
      |oddThreshold ψ (y-t) - oddThreshold ψ (z-t)| ≤ B₀ ψ := by
  have hu {i j : ℝ} (hi : r/3 ≤ i ∧ i ≤ 2*r) (hj : r/3 ≤ j ∧ j ≤ 2*r) :
      c * |i-j| ≤ |ψ i - ψ j| ∧ |ψ i - ψ j| ≤ B₀ ψ :=
    ⟨hlow _ ⟨by linarith [hi.1], by linarith [hi.2]⟩ _ ⟨by linarith [hj.1], by linarith [hj.2]⟩,
      image_diameter (hψ.anti hf).antitoneOn (fun _ h => hψ.jump h) hr hi.1 hi.2 hj.1 hj.2⟩
  rcases hb with h|h
  · have h₁ := h y hy
    have h₂ := h z hz
    have hv := hu h₁ h₂
    rw [neg_sub_neg, sub_sub_sub_cancel_right, abs_sub_comm z y] at hv
    rw [oddThreshold, if_pos (by linarith [h₁.1] : y-t < 0), oddThreshold,
      if_pos (by linarith [h₂.1] : z-t < 0), neg_sub_neg, abs_sub_comm (ψ (-(z-t)))]
    exact hv
  · have h₁ := h y hy
    have h₂ := h z hz
    have hv := hu h₁ h₂
    rw [sub_sub_sub_cancel_right] at hv
    have hy' : 0 < y-t := by linarith [h₁.1]
    have hz' : 0 < z-t := by linarith [h₂.1]
    simp only [oddThreshold, not_lt.mpr hy'.le, not_lt.mpr hz'.le, hy'.ne', hz'.ne', if_false]
    exact hv

lemma short_update (hf : ThresholdCond f) (hψ : Threshold f ψ)
    (h : WindowBound (lawCDF μ) A ℓ) (hlip : LipschitzWith 1 (lawCDF μ))
    (hl : 20 ≤ ℓ) (ha : B₀ ψ + 2 ≤ A)
    (hr : 0 < r) (hr' : r ≤ R) (hb : r+B₀ ψ ≤ 13/10*ℓ) (hb' : r ≤ 13/10*ℓ)
    (hc : 0 < c) (hlow : ∀ u ∈ Ioc 0 (2*R), ∀ v ∈ Ioc 0 (2*R), c * |u-v| ≤ |ψ u-ψ v|)
    {x : ℝ} (hx : |x| ≤ r/6) (hm : 5/ℓ ≤ lawCDF μ (t+x) - lawCDF μ (t+x-r)) :
    stepCDF f μ t - stepCDF f μ (t-r) ≤ m A ℓ r - shortLoss R (B₀ ψ) c / ℓ^3 * (1/(4*ℓ)) := by
  have hp : 0 < ℓ := by linarith
  obtain ⟨a,b,hab,hmass,hs⟩ := heavy_band μ hp hr hx hm
  obtain ⟨p,q,hap,hpq,hqb,hgap,hu,hv⟩ := quarters hp hab (mix_lip hlip r) hmass
  have ht : t ∉ Ioc a b := by
    intro ht
    rcases hs with h₁|h₁ <;> linarith [(h₁ t ht).1]
  have hsub : Ioc a p ⊆ Ioc a b := Ioc_subset_Ioc le_rfl (hpq.trans hqb)
  have hsub' : Ioc q b ⊆ Ioc a b := Ioc_subset_Ioc (hap.trans hpq) le_rfl
  have hsep : ∀ y ∈ Ioc a p, ∀ z ∈ Ioc q b,
      c/(2*ℓ) ≤ |oddThreshold ψ (y-t) - oddThreshold ψ (z-t)| ∧
      |oddThreshold ψ (y-t) - oddThreshold ψ (z-t)| ≤ B₀ ψ := by
    intro y hy z hz
    obtain ⟨h₁,h₂⟩ := band_separation hf hψ hr hr' hlow hs (hsub hy) (hsub' hz)
    refine ⟨le_trans ?_ h₁,h₂⟩
    rw [show c/(2*ℓ) = c*(1/(2*ℓ)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [hy.2,hz.1,neg_le_abs (y-z)]) hc.le
  have hd := div_nonneg (shortLoss_pos R (B₀ ψ) hc).le (by positivity : 0 ≤ ℓ^3)
  rcases short_quarter _ _ (fun y => oddThreshold ψ (y-t)) t h (cdf_inc μ)
    ha (by linarith) hr.le hr' hc.le hb hsep with hu'|hv'
  · exact (avg_loss hf hψ hr (h r hr.le hb') _ measurableSet_Ioc (mt (@hsub t) ht) hu').trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hu hd) _)
  · exact (avg_loss hf hψ hr (h r hr.le hb') _ measurableSet_Ioc (mt (@hsub' t) ht) hv').trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hv hd) _)

lemma scale_ready (hf : ThresholdCond f) (hψ : Threshold f ψ) (A : ℝ) (hc : 0 < c) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ ℓ ≥ L, 20 ≤ ℓ ∧ 2*(A+ℓ/5+1) ≤ ℓ ∧
      ψ 1 + 1 ≤ ℓ/20 ∧ B₀ ψ ≤ ℓ/20 ∧ 1/ℓ^4 ≤ 1 ∧ 1/ℓ^4 ≤ c ∧
      ∀ u, ℓ/10 ≤ u → ψ u ≤ 1/ℓ^4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Threshold.far hf hψ)
  let L := max 20 (max N (max (4*(A+1)) (max (20*(ψ 1+1)) (max (20*B₀ ψ) (1/c)))))
  refine ⟨L, le_trans (by norm_num : (1:ℝ) ≤ 20) (le_max_left _ _), ?_⟩
  intro l hl
  simp only [L, max_le_iff] at hl
  obtain ⟨hl,hN',hA,hp,hb,hc'⟩ := hl
  have hp' : 0 < l := by linarith
  have hq : l ≤ l^4 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ l) (by decide : (1:ℕ) ≤ 4)
  have hs := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) hp' hq
  refine ⟨hl,by linarith,by linarith,by linarith,hs.trans ?_,hs.trans ?_,hN _ hN'⟩
  · rw [div_le_iff₀ hp']; linarith
  · rw [div_le_iff₀ hp']; rw [div_le_iff₀ hc] at hc'; linarith

lemma smooth_induction (hf : ThresholdCond f) (hψ : Threshold f ψ)
    (ha : 10 ≤ A) (hA : ψ 1 + 10 ≤ A) (hB : B₀ ψ + 2 ≤ A) :
    ∃ L γ : ℝ, 0 < L ∧ 0 < γ ∧ ∀ n r t, 0 < r →
      lawCDF (smoothLaw f L n) t - lawCDF (smoothLaw f L n) (t-r) ≤
        mCap A (curveScale L γ n) r := by
  let R := 10*(A+3)
  have hR : 0 < R := by unfold R; linarith
  let d := ψ R / 2
  have hd : 0 < d := half_pos (hψ.pos _ hR)
  obtain ⟨c,hc,hlo⟩ := hψ.lower (2*R) (by positivity)
  obtain ⟨ε,γ,he,he₁,he₂,hg,hg₁,hgf,hgl,hgs⟩ :=
    choose_step (by linarith : 0 ≤ A) hR.le hd (shortLoss_pos R (B₀ ψ) hc)
  obtain ⟨L,hL,hready⟩ := scale_ready hf hψ A hd
  have hLp : 0 < L := by linarith
  let H := fun n r t => lawCDF (smoothLaw f L n) t - lawCDF (smoothLaw f L n) (t-r)
  refine ⟨L,γ,hLp,hg,curve_induction (H := H) (by linarith : 0 ≤ A) hL hg.le hgf hgl hgs
    ?_ (fun r t hr => smoothLaw_window hf hLp 0 hr.le t) ?_⟩
  · intro n r t _
    letI := smoothLaw_prob hf hLp n
    exact (sub_le_self _ measureReal_nonneg).trans measureReal_le_one
  intro n l el hl ih r t hr hr'
  letI := smoothLaw_prob hf hLp n
  obtain ⟨hl₀,ha₀,hp,hb,hx₁,hx₂,hfar⟩ := hready l hl
  have hw : WindowBound (lawCDF (smoothLaw f L n)) A l := by
    intro v hv hv' z
    rcases hv.eq_or_lt with hv|hv
    · subst v
      rw [sub_zero, sub_self, m_zero]
      exact div_nonneg (by linarith) (by linarith)
    · exact ih v hv hv' z
  have hstep : curveScale L γ (n+1) ^ 3 = l^3 + γ := by
    rw [el]; exact curveScale_succ hLp.le hg.le n
  have room := fun {s} (hs : s ≤ l/20) => scale_room hl₀ hg.le hg₁ hstep hr' hs
  have hb' : r ≤ 13/10*l := by simpa using room (by linarith : 0 ≤ l/20)
  simp only [H, smoothLaw_succ hf hLp]
  by_cases h : stepCDF f (smoothLaw f L n) t - stepCDF f (smoothLaw f L n) (t-r) ≤
      m A l r - ε*windowD l r/2
  · exact Or.inl h
  obtain ⟨x,hx,hs⟩ := saturation hf hψ hr hw hl₀ ha₀ hb' he hfar (not_le.mp h)
  right
  rcases le_total R r with hrR|hrR
  · exact Or.inl (long_update hf hψ hw hl₀ ha hA hrR (room hp) rfl he₁ he₂
      (hx.trans hx₁) (hx.trans hx₂) hs)
  · have hl₃ : 3 ≤ l := by linarith
    have hm := sat_mass ha hl₃ hr.le hb' he₁ hs
    have hwidth := sat_width ha hl₃ hr.le hb' he₁ hs (smoothLaw_window_le hf hL n hr.le _)
    exact Or.inr ⟨hrR,short_update hf hψ hw (smoothLaw_lipschitz hf hL n) hl₀ hB hr hrR
      (room hb) hb' hc hlo (small_shift hl₃ hwidth hx) hm⟩

theorem sharpbound {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (T : History ν) [IsProbabilityMeasure ν] (hf : ThresholdCond f) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ n : ℕ, 1 ≤ n →
      Qf T f n r ≤ C * (1+r) * (n : ℝ)^(-(1/3 : ℝ)) := by
  obtain ⟨ψ,hψ⟩ := hf.threshold
  let A := |B₀ ψ| + |ψ 1| + 11
  have ha : 10 ≤ A := by unfold A; linarith [abs_nonneg (B₀ ψ),abs_nonneg (ψ 1)]
  have hA : ψ 1 + 10 ≤ A := by unfold A; linarith [abs_nonneg (B₀ ψ), le_abs_self (ψ 1)]
  have hB : B₀ ψ + 2 ≤ A := by unfold A; linarith [le_abs_self (B₀ ψ), abs_nonneg (ψ 1)]
  obtain ⟨L,γ,hL,hg,h⟩ := smooth_induction hf hψ ha hA hB
  have hAp : 0 ≤ A := by linarith
  refine ⟨(A+2*L+1) / γ^(1/3:ℝ), by positivity, ?_⟩
  intro r hr n hn
  apply Qf_le_of_smoothLaw T hf hL n hr.le
  intro t
  exact (h n _ t (by positivity)).trans (mCap_enlarged hAp hL hg hr.le hn)

end
end Critical.Sharp

end
