import CriticalResistance.Sharp
import CriticalResistance.SharpRank
import CriticalResistance.Scale
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Section 6 and Theorems 1–2. Quantitative beta approximation on the common tree. -/

section
open Filter Set MeasureTheory
open scoped Topology
namespace Critical.Sharp
open Critical.General

lemma ThresholdCond.firstMoment {f : ℝ → ℝ} (hf : ThresholdCond f) : FirstMoment f := by
  obtain ⟨C,c,hC,hc,he⟩ := hf.decay
  have h := (tendsto_exp_mul_div_rpow_atTop 1 (c/2) (by positivity)).eventually
    (eventually_ge_atTop C)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.and (h.and (eventually_gt_atTop 0)))
  have hp : 0 < N := (hN N le_rfl).2.2
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-(c/2)*x)) (Ici 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -(c/2)) (by linarith) 0).congr_set_ae Ioi_ae_eq_Ici.symm
  refine ⟨hf.toStanding, ((hf.integrable.const_mul N).add hi).mono'
    (measurable_id.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  have hx' : 0 ≤ x := hx
  have hx₀ := hf.nonneg _ hx'
  rw [Real.norm_of_nonneg (mul_nonneg hx' hx₀)]
  change x*f x ≤ N*f x + Real.exp (-(c/2)*x)
  rcases le_total x N with h₁|h₁
  · exact (mul_le_mul_of_nonneg_right h₁ hx₀).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  obtain ⟨he₁,he₂,hx₂⟩ := hN x h₁
  rw [Real.rpow_one, le_div_iff₀ hx₂] at he₂
  apply le_add_of_nonneg_of_le (mul_nonneg hp.le hx₀)
  calc
    _ ≤ x * (C * Real.exp (-c*x)) := mul_le_mul_of_nonneg_left he₁ hx'
    _ = C*x * Real.exp (-c*x) := by ring
    _ ≤ Real.exp (c/2*x)*Real.exp (-c*x) := mul_le_mul_of_nonneg_right he₂ (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Critical.Sharp

namespace Critical.Main
open Critical.General Critical.Sharp Critical.SharpRank
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (T : History μ)
  [IsProbabilityMeasure μ] {f : ℝ → ℝ}

def Upper (f : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    Qf T f n r ≤ C * (n : ℝ)^(-α)

def Tracking (f : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᵐ z ∂μ, ∀ᶠ n : ℕ in atTop,
    |Ff T f n (Xf T f n z) - T.U z| ≤ K * ((n : ℝ)^(-α) * Real.log n)

def Escape (f : ℝ → ℝ) : Prop :=
  ∀ᵐ z ∂μ, (Tendsto (fun n => Xf T f n z) atTop atTop ↔ 1/2 < T.U z) ∧
    (Tendsto (fun n => Xf T f n z) atTop atBot ↔ T.U z < 1/2)

def Lower (f : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    c * (n : ℝ)^(-(1/3 : ℝ)) ≤ Qf T f n r

lemma track_of_upper (hf : Standing f) {α : ℝ} (ha : 0 < α) (hb : α < 1)
    (h : Upper T f α) : Tracking T f α ∧ Escape T f := by
  obtain ⟨C,hC,hq⟩ := h 1 zero_lt_one
  exact rank_tracking_of_concentration T f hf ha hb hC hq

theorem sharp_tracking (hf : ThresholdCond f) :
    Upper T f (1/3) ∧ Tracking T f (1/3) ∧ Lower T f := by
  obtain ⟨C,hC,h⟩ := sharpbound T hf
  have hu : Upper T f (1/3) := fun r hr => ⟨C*(1+r),by positivity,h r hr⟩
  exact ⟨hu,(track_of_upper T hf.toStanding (by norm_num) (by norm_num) hu).1,
    (concentration_two_ninths_and_lower T f hf.firstMoment).2.2⟩

/-- All three regimes use the same tree variable, before quantifying over displacements. -/
theorem theorem_general :
    Measurable T.U ∧ (∀ z, T.U z ∈ Icc (0 : ℝ) 1) ∧
    (∀ q ∈ Icc (0 : ℝ) 1, μ.real {z | T.U z ≤ q} = q) ∧
    ∀ f : ℝ → ℝ, Standing f → Escape T f ∧ Upper T f (1/6) ∧ Tracking T f (1/6) ∧
      (FirstMoment f → Upper T f (2/9) ∧ Tracking T f (2/9)) ∧
      (ThresholdCond f → Upper T f (1/3) ∧ Tracking T f (1/3) ∧ Lower T f) := by
  refine ⟨T.mU,T.unitU,T.uniform,?_⟩
  intro g hg
  have h₆ : Upper T g (1/6) := concentration_sixth T g hg
  obtain ⟨ht,he⟩ := track_of_upper T hg (by norm_num) (by norm_num) h₆
  refine ⟨he,h₆,ht,?_,sharp_tracking T⟩
  intro hm
  have h₉ : Upper T g (2/9) := (concentration_two_ninths_and_lower T g hm).2.1
  exact ⟨h₉,(track_of_upper T hg (by norm_num) (by norm_num) h₉).1⟩

end
end Critical.Main

end

section
open MeasureTheory Set Real
namespace Critical.BetaRate
noncomputable section

def D (ψ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ z.2 < ψ z.1}

def I (ψ : ℝ → ℝ) : ℝ := ∫ z in D ψ, z.1 + z.2

private def term (k : ℕ) (u : ℝ) : ℝ :=
  u * (exp (-u) ^ (k + 1) / ((k : ℝ) + 1))

private lemma term_integral (k : ℕ) :
    (∫ u in Ioi (0 : ℝ), term k u) = 1 / ((k : ℝ) + 1)^3 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := (k : ℝ) + 1)
    (by norm_num) (by positivity)
  have hg : Gamma 2 = 1 := by simp
  rw [hg, mul_one, Real.rpow_two] at h
  have he : term k = fun u : ℝ => (u * exp (-(((k : ℝ) + 1) * u))) / ((k : ℝ) + 1) := by
    funext u
    unfold term
    rw [← exp_nat_mul, ← mul_div_assoc, mul_neg]
    push_cast
    rfl
  rw [he, integral_div]
  norm_num at h
  rw [h]
  field_simp
  ring

/-- The positive half-line first moment of the resistance threshold. -/
theorem integral_res :
    (∫ u in Ioi (0 : ℝ), u * -log (1 - exp (-u))) = Critical.Network.zetaThree := by
  have hi (k : ℕ) : Integrable (term k) (volume.restrict (Ioi 0)) := by
    by_contra hn
    have h := term_integral k
    rw [integral_undef hn] at h
    exact (ne_of_gt (by positivity : 0 < 1 / ((k : ℝ) + 1)^3)) h.symm
  have hs : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1)^3) := by
    by_contra hn
    exact Critical.Network.zetaThree_pos.ne' (tsum_eq_zero_of_not_summable hn)
  have hn (k : ℕ) : (∫ u in Ioi (0 : ℝ), ‖term k u‖) = 1 / ((k : ℝ) + 1)^3 := by
    rw [← term_integral]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have : 0 < u := hu
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg]
    unfold term
    positivity
  have ht := integral_tsum_of_summable_integral_norm hi (by simp_rw [hn]; exact hs)
  simp_rw [term_integral] at ht
  refine Eq.trans ?_ ht.symm
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hx : |exp (-u)| < 1 := by
    rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
    exact neg_neg_of_pos (show 0 < u from hu)
  exact ((hasSum_pow_div_log_of_abs_lt_one hx).mul_left u).tsum_eq.symm

private lemma slice (ψ : ℝ → ℝ) (u : ℝ) :
    (fun v : ℝ => (D ψ).indicator Prod.fst (u,v)) =
      if 0 < u then (Ioo 0 (ψ u)).indicator (fun _ => u) else fun _ => 0 := by
  funext v
  by_cases hu : 0 < u <;> simp [indicator, D, hu]

private lemma slice_integral (ψ : ℝ → ℝ) (hp : ∀ u, 0 < u → 0 ≤ ψ u) (u : ℝ) :
    (∫ v : ℝ, (D ψ).indicator Prod.fst (u,v)) =
      (Ioi (0 : ℝ)).indicator (fun x => x * ψ x) u := by
  rw [slice]
  by_cases hu : 0 < u
  · rw [if_pos hu, integral_indicator measurableSet_Ioo, setIntegral_const,
      Real.volume_real_Ioo, sub_zero, max_eq_left (hp u hu),
      indicator_of_mem (mem_Ioi.mpr hu), smul_eq_mul, mul_comm]
  · simp [hu, indicator]

private lemma fst_integrable (ψ : ℝ → ℝ) (hm : MeasurableSet (D ψ))
    (hp : ∀ u, 0 < u → 0 ≤ ψ u)
    (hi : IntegrableOn (fun x => x * ψ x) (Ioi 0)) :
    Integrable ((D ψ).indicator Prod.fst) ((volume : Measure ℝ).prod volume) := by
  apply (integrable_prod_iff (measurable_fst.indicator hm).aestronglyMeasurable).2
  constructor
  · filter_upwards with u
    rw [slice]
    split
    · exact (integrable_indicator_iff measurableSet_Ioo).2
        (integrableOn_const.2 (Or.inr measure_Ioo_lt_top))
    · exact integrable_zero _ _ _
  · have he (u v : ℝ) : ‖(D ψ).indicator Prod.fst (u,v)‖ =
        (D ψ).indicator Prod.fst (u,v) := by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      by_cases h : (u,v) ∈ D ψ
      · rw [indicator_of_mem h]
        exact le_of_lt h.1
      · simp [h]
    simp_rw [he, slice_integral ψ hp]
    exact (integrable_indicator_iff measurableSet_Ioi).2 hi

/-- Fubini and coordinate symmetry reduce the two-dimensional moment
to a single integral, without differentiating the boundary. -/
theorem I_eq_twice_integral (ψ : ℝ → ℝ) (hm : MeasurableSet (D ψ))
    (hp : ∀ u, 0 < u → 0 ≤ ψ u)
    (hs : ∀ z : ℝ × ℝ, z.swap ∈ D ψ ↔ z ∈ D ψ)
    (hi : IntegrableOn (fun x => x * ψ x) (Ioi 0)) :
    I ψ = 2 * ∫ x in Ioi (0 : ℝ), x * ψ x := by
  let g : ℝ × ℝ → ℝ := (D ψ).indicator Prod.fst
  have hg : Integrable g ((volume : Measure ℝ).prod volume) := fst_integrable ψ hm hp hi
  have he : (D ψ).indicator (fun z => z.1 + z.2) =
      fun z => g z + g z.swap := by
    funext z
    by_cases hz : z ∈ D ψ
    · simp [g, hz, (hs z).2 hz]
    · simp [g, hz, mt (hs z).1 hz]
  have hval : (∫ z, g z ∂(volume : Measure ℝ).prod volume) =
      ∫ x in Ioi (0 : ℝ), x * ψ x := by
    rw [integral_prod _ hg]
    simp_rw [g, slice_integral ψ hp]
    exact integral_indicator measurableSet_Ioi
  unfold I
  rw [← integral_indicator hm, he]
  change (∫ z, g z + g z.swap ∂(volume : Measure ℝ).prod volume) = _
  have hswap : Integrable (fun z : ℝ × ℝ => g z.swap)
      ((volume : Measure ℝ).prod volume) := hg.swap
  rw [integral_add hg hswap, integral_prod_swap, hval, two_mul]

private lemma res_lt {u v : ℝ} (hu : 0 < u) :
    v < -log (1 - exp (-u)) ↔ 1 < exp (-u) + exp (-v) := by
  have h : 0 < 1 - exp (-u) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hu))
  rw [lt_neg, log_lt_iff_lt_exp h]
  constructor <;> intro h' <;> linarith

theorem I_res :
    I (fun u => -Real.log (1 - Real.exp (-u))) = 2 * Critical.Network.zetaThree := by
  rw [← integral_res]
  apply I_eq_twice_integral
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (by fun_prop)))
  · intro u hu
    exact le_of_lt ((res_lt hu).2 (by rw [neg_zero, exp_zero]; linarith [exp_pos (-u)]))
  · rintro ⟨u,v⟩
    change (0 < v ∧ 0 < u ∧ u < -log (1 - exp (-v))) ↔
      (0 < u ∧ 0 < v ∧ v < -log (1 - exp (-u)))
    constructor
    · rintro ⟨hv,hu,h⟩
      exact ⟨hu,hv,(res_lt hu).2 (by rw [add_comm]; exact (res_lt hv).1 h)⟩
    · rintro ⟨hu,hv,h⟩
      exact ⟨hv,hu,(res_lt hv).2 (by rw [add_comm]; exact (res_lt hu).1 h)⟩
  · by_contra hn
    exact Critical.Network.zetaThree_pos.ne' (integral_res.symm.trans (integral_undef hn))

end
end Critical.BetaRate

end

section
namespace Critical.BetaRate
noncomputable section

def betaCDF (s : ℝ) := Critical.Network.L (max 0 (min 1 s))
def profile (a t : ℝ) := betaCDF ((1+t/a)/2)
def density (a t : ℝ) := 3 * max (a^2-t^2) 0 / (4*a^3)
def betaLaw (a : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun t => ENNReal.ofReal (density a t))
def a (ψ : ℝ → ℝ) (n : ℕ) : ℝ := (9 * I ψ * (n : ℝ) / 2) ^ (1/3 : ℝ)
def G (ψ : ℝ → ℝ) (n : ℕ) : ℝ → ℝ := profile (a ψ n)
def p (ψ : ℝ → ℝ) (n : ℕ) : ℝ → ℝ := density (a ψ n)
def ρ (f ψ : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  Critical.Sharp.stepCDF f (betaLaw (a ψ n)) t - G ψ (n+1) t

theorem a_res (n : ℕ) :
    a Critical.Sharp.ψRes n = (9 * Critical.Network.zetaThree * n) ^ (1/3 : ℝ) := by
  unfold a Critical.Sharp.ψRes
  rw [I_res]
  congr 1
  ring
end
end Critical.BetaRate

end

section
open Filter MeasureTheory Set Real
open scoped Topology ENNReal
namespace Critical.BetaRate
open Sharp General
noncomputable section

variable {f ψ : ℝ → ℝ}

lemma mem_D_iff (hf : ThresholdCond f) (hψ : Threshold f ψ) (z : ℝ × ℝ) :
    z ∈ D ψ ↔ 0 < z.1 ∧ 0 < z.2 ∧ 0 < Sf f (-z.2) (-z.1) := by
  change (0 < z.1 ∧ 0 < z.2 ∧ z.2 < ψ z.1) ↔ _
  refine and_congr_right fun hu => and_congr_right fun _ => ?_
  calc
    z.2 < ψ z.1 ↔ -ψ z.1 < -z.2 := neg_lt_neg_iff.symm
    _ ↔ Sf f (-ψ z.1) (-z.1) < Sf f (-z.2) (-z.1) := (hf.strict _).lt_iff_lt.symm
    _ ↔ _ := by rw [hψ.root _ hu]

theorem D_meas (hf : ThresholdCond f) (hψ : Threshold f ψ) : MeasurableSet (D ψ) := by
  have hm : Measurable (fun z : ℝ × ℝ => Sf f (-z.2) (-z.1)) :=
    (measurable_branches hf.strict).1.comp (measurable_snd.neg.prodMk measurable_fst.neg)
  rw [show D ψ = {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ 0 < Sf f (-z.2) (-z.1)}
    from Set.ext (mem_D_iff hf hψ)]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_const hm))

lemma D_swap_iff (hf : ThresholdCond f) (hψ : Threshold f ψ) (z : ℝ × ℝ) :
    z.swap ∈ D ψ ↔ z ∈ D ψ := by
  rw [mem_D_iff hf hψ, mem_D_iff hf hψ, Sf_sym f (-z.2) (-z.1)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  tauto

/-- On the half of D where the first coordinate is larger, the vertical
width is exponentially small. Near zero use the diagonal, not ψ. -/
lemma D_width (hf : ThresholdCond f) (hψ : Threshold f ψ) :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ z ∈ D ψ, z.2 ≤ z.1 →
      z.2 < B * exp (-b * z.1) := by
  obtain ⟨C,d,hC,hd,he⟩ := hf.decay
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let R := max 1 (max (2 * ψ 1) (2 * N))
  have h₁ : 1 ≤ R := le_max_left _ _
  have h₂ : 2 * ψ 1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₃ : 2 * N ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  let b := d / 2
  have hb : 0 < b := by unfold b; positivity
  refine ⟨max C (R * exp (b * R)), b, hC.trans_le (le_max_left _ _), hb, ?_⟩
  rintro ⟨u,v⟩ ⟨hu,_,hv⟩ h
  change 0 < u at hu
  change v < ψ u at hv
  change v ≤ u at h
  dsimp only
  rcases lt_or_ge u R with hsmall|hbig
  · rw [neg_mul, exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos _)]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (h.trans_lt hsmall) (exp_pos _))
      ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hsmall.le hb.le)) (by linarith : 0 ≤ R)).trans
          (le_max_right _ _))
  have hpu : ψ u ≤ ψ 1 := (hψ.anti hf).antitoneOn (by simp) hu (by linarith)
  have eq := hψ.root u hu
  rw [Sf, max_eq_left (neg_le_neg (by linarith : ψ u ≤ u)),
    show -ψ u - -u = u-ψ u by ring, abs_of_nonneg (by linarith)] at eq
  refine hv.trans_le ?_
  rw [show ψ u = f (u - ψ u) by linarith]
  apply (hN _ (by linarith)).trans
  refine mul_le_mul (le_max_left _ _) (exp_le_exp.mpr ?_) (exp_pos _).le
    (hC.le.trans (le_max_left _ _))
  unfold b
  nlinarith [mul_le_mul_of_nonneg_left (show u/2 ≤ u-ψ u by linarith) hd.le]

private def momentStrip (B b : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.2 ∈ Ioo 0 (B * exp (-b * z.1))}

private def envelope (B b : ℝ) : ℝ × ℝ → ℝ :=
  (momentStrip B b).indicator (fun z => exp (b/2 * z.1))

private lemma envelope_nonneg (B b : ℝ) (z : ℝ × ℝ) : 0 ≤ envelope B b z := by
  unfold envelope
  exact indicator_nonneg (fun _ _ => (exp_pos _).le) _

private lemma envelope_int {B b : ℝ} (hB : 0 < B) (hb : 0 < b) :
    Integrable (envelope B b) ((volume : Measure ℝ).prod volume) := by
  have ms : MeasurableSet (momentStrip B b) :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd
          (measurable_const.mul (measurable_const.mul measurable_fst).exp)))
  have me : Measurable (envelope B b) :=
    ((measurable_const.mul measurable_fst).exp).indicator ms
  have slice (u : ℝ) : (fun v => envelope B b (u,v)) =
      if 0 < u then (Ioo 0 (B * exp (-b*u))).indicator (fun _ => exp (b/2*u))
      else fun _ => 0 := by
    funext v
    by_cases hu : 0 < u <;> simp [envelope, momentStrip, indicator, hu]
  apply (integrable_prod_iff me.aestronglyMeasurable).2
  constructor
  · filter_upwards with u
    rw [slice]
    split
    · exact (integrable_indicator_iff measurableSet_Ioo).2
        (integrableOn_const.2 (Or.inr measure_Ioo_lt_top))
    · exact integrable_zero _ _ _
  · have he (u : ℝ) : (∫ v : ℝ, ‖envelope B b (u,v)‖) =
        (Ioi (0 : ℝ)).indicator (fun x => B * exp (-(b/2)*x)) u := by
      simp_rw [Real.norm_of_nonneg (envelope_nonneg B b _)]
      rw [slice]
      by_cases hu : 0 < u
      · rw [if_pos hu, integral_indicator measurableSet_Ioo, setIntegral_const,
          Real.volume_real_Ioo, sub_zero, max_eq_left (by positivity),
          indicator_of_mem (mem_Ioi.mpr hu), smul_eq_mul, mul_assoc, ← exp_add]
        congr 2
        ring
      · simp [hu, indicator]
    simp_rw [he]
    exact (integrable_indicator_iff measurableSet_Ioi).2
      ((integrableOn_exp_mul_Ioi (a := -(b/2)) (by linarith) 0).const_mul B)

/-- A positive exponential moment of the larger coordinate, including
finiteness of the mass at the origin. -/
theorem D_exp_integrable (hf : ThresholdCond f) (hψ : Threshold f ψ) :
    ∃ d : ℝ, 0 < d ∧ IntegrableOn
      (fun z : ℝ × ℝ => exp (d * max z.1 z.2)) (D ψ) := by
  obtain ⟨B,b,hB,hb,hw⟩ := D_width hf hψ
  have he := envelope_int hB hb
  have hsum : Integrable (fun z : ℝ × ℝ => envelope B b z + envelope B b z.swap) volume :=
    he.add he.swap
  refine ⟨b/2,by positivity,hsum.integrableOn.mono' (by apply Continuous.aestronglyMeasurable; fun_prop) ?_⟩
  filter_upwards [ae_restrict_mem (D_meas hf hψ)] with z hz
  rw [Real.norm_of_nonneg (exp_pos _).le]
  rcases le_total z.2 z.1 with h|h
  · have hs : z ∈ momentStrip B b := ⟨hz.1,hz.2.1,hw z hz h⟩
    rw [max_eq_left h]
    apply le_trans _ (le_add_of_nonneg_right (envelope_nonneg _ _ _))
    unfold envelope
    rw [indicator_of_mem hs]
  · have hz' := (D_swap_iff hf hψ z).mpr hz
    have hs : z.swap ∈ momentStrip B b := ⟨hz'.1,hz'.2.1,hw _ hz' h⟩
    rw [max_eq_right h,add_comm]
    apply le_trans _ (le_add_of_nonneg_right (envelope_nonneg _ _ _))
    unfold envelope
    rw [indicator_of_mem hs]
    exact le_rfl

private lemma poly_absorb {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    (1+x)^4 * exp (d/2*x) ≤ (1+8/d)^4 * exp (d*x) := by
  have hx' : x ≤ 8/d * exp (d/8*x) := by
    calc
      x = 8/d * (d/8*x) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (d/8*x)])
        (by positivity)
  have h : 1+x ≤ (1+8/d)*exp (d/8*x) := by
    rw [add_mul,one_mul]
    exact add_le_add (one_le_exp (by positivity)) hx'
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 4)
    (exp_pos (d/2*x)).le).trans ?_
  rw [mul_pow, mul_assoc, ← exp_nat_mul, ← exp_add]
  norm_num
  exact le_of_eq (by congr 2; ring)

theorem D_poly_exp (hf : ThresholdCond f) (hψ : Threshold f ψ) :
    ∃ c : ℝ, 0 < c ∧ IntegrableOn (fun z : ℝ × ℝ =>
      (1+max z.1 z.2)^4 * exp (c*max z.1 z.2)) (D ψ) := by
  obtain ⟨d,hd,hi⟩ := D_exp_integrable hf hψ
  refine ⟨d/2,by positivity,(hi.const_mul ((1+8/d)^4)).mono' (by apply Continuous.aestronglyMeasurable; fun_prop) ?_⟩
  filter_upwards [ae_restrict_mem (D_meas hf hψ)] with z hz
  rw [Real.norm_of_nonneg (by positivity)]
  exact poly_absorb hd (le_trans hz.1.le (le_max_left _ _))

theorem D_weighted_integrable (hf : ThresholdCond f) (hψ : Threshold f ψ) :
    ∃ c : ℝ, 0 < c ∧ IntegrableOn (fun z : ℝ × ℝ =>
      18 * (max z.1 z.2)^2 * (1+max z.1 z.2)^2 * exp (c*max z.1 z.2)) (D ψ) := by
  obtain ⟨c,hc,hi⟩ := D_poly_exp hf hψ
  refine ⟨c,hc,(hi.const_mul 18).mono' (by apply Continuous.aestronglyMeasurable; fun_prop) ?_⟩
  filter_upwards [ae_restrict_mem (D_meas hf hψ)] with z hz
  have h : 0 ≤ max z.1 z.2 := hz.1.le.trans (le_max_left _ _)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [mul_assoc, show (1+max z.1 z.2)^4 =
    (1+max z.1 z.2)^2 * (1+max z.1 z.2)^2 by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h (by linarith) 2) (sq_nonneg _)) (by norm_num)

private lemma poly_bound (hf : ThresholdCond f) (hψ : Threshold f ψ) :
    IntegrableOn (fun z : ℝ × ℝ => 2 * (1+max z.1 z.2)^4) (D ψ) := by
  obtain ⟨c,hc,hi⟩ := D_poly_exp hf hψ
  refine (hi.const_mul 2).mono' (by apply Continuous.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem (D_meas hf hψ)] with z hz
  have h : 0 ≤ max z.1 z.2 := hz.1.le.trans (le_max_left _ _)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
    (one_le_exp (by positivity))) (by norm_num)

theorem D_sum_integrable (hf : ThresholdCond f) (hψ : Threshold f ψ) :
    IntegrableOn (fun z : ℝ × ℝ => z.1 + z.2) (D ψ) := by
  refine (poly_bound hf hψ).mono' (by apply Continuous.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem (D_meas hf hψ)] with z hz
  have h : 0 ≤ max z.1 z.2 := hz.1.le.trans (le_max_left _ _)
  rw [Real.norm_of_nonneg (add_nonneg hz.1.le hz.2.1.le)]
  have h₄ := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + max z.1 z.2) (by decide : 1 ≤ 4)
  rw [pow_one] at h₄
  linarith [le_max_left z.1 z.2, le_max_right z.1 z.2]

theorem D_cubic_integrable (hf : ThresholdCond f) (hψ : Threshold f ψ) :
    IntegrableOn (fun z : ℝ × ℝ => z.1*z.2*(z.1+z.2)) (D ψ) := by
  refine (poly_bound hf hψ).mono' (by apply Continuous.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem (D_meas hf hψ)] with z hz
  have hx := hz.1.le
  have hy := hz.2.1.le
  let t := 1 + max z.1 z.2
  have h₁ : z.1 ≤ t := by unfold t; linarith [le_max_left z.1 z.2]
  have h₂ : z.2 ≤ t := by unfold t; linarith [le_max_right z.1 z.2]
  have ht : 1 ≤ t := by unfold t; linarith [le_max_left z.1 z.2]
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ t*t*(2*t) := mul_le_mul (mul_le_mul h₁ h₂ hy (hx.trans h₁))
      (by linarith) (by positivity) (by positivity)
    _ = 2*t^3 := by ring
    _ ≤ 2*t^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) (by norm_num)

/-- A positive rectangle below the threshold gives strict positivity,
without needing any regularity of ψ at the origin. -/
theorem I_pos (hf : ThresholdCond f) (hψ : Threshold f ψ) : 0 < I ψ := by
  have hn : 0 ≤ᶠ[ae (volume.restrict (D ψ))] (fun z : ℝ × ℝ => z.1 + z.2) := by
    filter_upwards [ae_restrict_mem (D_meas hf hψ)] with z hz
    exact (add_pos hz.1 hz.2.1).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hn (D_sum_integrable hf hψ)).mpr
  have hp : 0 < volume (Ioo (0:ℝ) 1 ×ˢ Ioo 0 (ψ 1)) := by
    change 0 < ((volume : Measure ℝ).prod volume) _
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr zero_lt_one).ne'
      (ENNReal.ofReal_pos.mpr (hψ.pos _ zero_lt_one)).ne'
  apply hp.trans_le
  apply measure_mono
  intro z hz
  exact ⟨(add_pos hz.1.1 hz.2.1).ne', hz.1.1, hz.2.1,
    hz.2.2.trans ((hψ.anti hf) hz.1.1 (show (1:ℝ) ∈ Ioi 0 by simp) hz.1.2)⟩

end
end Critical.BetaRate

end

section
open MeasureTheory Set
open scoped ENNReal
namespace Critical.BetaRate
open Critical.General Critical.Sharp
noncomputable section

variable {x : ℝ} {f ψ : ℝ → ℝ}

lemma continuous_beta_density (x : ℝ) : Continuous (density x) := by
  unfold density
  fun_prop

private lemma beta_nn (hx : 0 < x) (s : ℝ) : 0 ≤ density x s :=
  div_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (by positivity)

private lemma beta_support (hx : 0 < x) : Function.support (density x) ⊆ Ioc (-x) x := by
  intro s hs
  by_contra h
  have hsq : x^2 ≤ s^2 := by
    by_cases h₁ : -x < s
    · have h₂ : x < s := not_le.mp fun h₂ => h ⟨h₁,h₂⟩
      nlinarith
    · push_neg at h₁
      nlinarith
  exact hs (by simp [density, max_eq_right (sub_nonpos.mpr hsq)])

lemma integrable_beta_density (hx : 0 < x) : Integrable (density x) := by
  rw [← integrableOn_iff_integrable_of_support_subset (beta_support hx)]
  exact (continuous_beta_density x).integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma beta_primitive (hx : 0 < x) {t : ℝ} (ht : t ∈ Icc (-x) x) :
    (∫ s in Ioc (-x) t, density x s) = (2 + 3*(t/x) - (t/x)^3)/4 := by
  let F := fun s : ℝ => (2 + 3*(s/x) - (s/x)^3)/4
  have hd : ∀ s ∈ uIcc (-x) t, HasDerivAt F (density x s) s := by
    rw [uIcc_of_le ht.1]
    intro s hs
    have hsq : 0 ≤ x^2 - s^2 := by nlinarith [hs.1, hs.2.trans ht.2]
    have h := (hasDerivAt_id' s).div_const x
    unfold F
    convert (((h.const_mul 3).const_add 2).sub (h.pow 3)).div_const 4 using 1
    unfold density
    rw [max_eq_left hsq]
    field_simp
    ring
  rw [← intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_beta_density x).intervalIntegrable _ _)]
  simp only [F, neg_div, div_self hx.ne']
  ring

private lemma beta_mass (hx : 0 < x) : (∫ s, density x s) = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioc (-x) x) (fun s hs => not_not.mp (fun h => hs (beta_support hx h))),
    beta_primitive hx ⟨by linarith,le_rfl⟩, div_self hx.ne']
  norm_num

theorem betaLaw_prob (hx : 0 < x) : IsProbabilityMeasure (betaLaw x) := by
  constructor
  rw [betaLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_beta_density hx)
      (Filter.Eventually.of_forall (beta_nn hx)), beta_mass hx, ENNReal.ofReal_one]

lemma betaLaw_real (hx : 0 < x) {s : Set ℝ} (hs : MeasurableSet s) :
    (betaLaw x).real s = ∫ y in s, density x y := by
  rw [Measure.real, betaLaw, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_beta_density hx).integrableOn
      (Filter.Eventually.of_forall (beta_nn hx)), ENNReal.toReal_ofReal
      (integral_nonneg (beta_nn hx))]

theorem lawCDF_betaLaw (hx : 0 < x) (t : ℝ) :
    lawCDF (betaLaw x) t = profile x t := by
  rw [lawCDF, betaLaw_real hx measurableSet_Iic]
  have he : (∫ s in Iic t, density x s) = ∫ s in Ioc (-x) (min x t), density x s := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := volume.restrict (Iic t)) (f := density x) (s := Ioc (-x) x)
      (fun s hs => not_not.mp (fun h => hs (beta_support hx h))),
      Measure.restrict_restrict measurableSet_Ioc]
    congr 2
    ext s
    simp [and_assoc]
  rw [he, profile, betaCDF]
  rcases le_total t (-x) with h | h
  · have h' : t/x ≤ -1 := (div_le_iff₀ hx).mpr (by linarith)
    rw [Ioc_eq_empty_of_le ((min_le_right x t).trans h), setIntegral_empty,
      max_eq_left (min_le_of_right_le (by linarith)), Network.L_zero]
  rcases le_total x t with h' | h'
  · have ht : 1 ≤ t/x := (le_div_iff₀ hx).mpr (by linarith)
    rw [min_eq_left h', beta_primitive hx ⟨by linarith,le_rfl⟩, div_self hx.ne',
      min_eq_left (by linarith), max_eq_right (by norm_num), Network.L_one]
    norm_num
  have hl : -1 ≤ t/x := (le_div_iff₀ hx).mpr (by linarith)
  have hu : t/x ≤ 1 := (div_le_iff₀ hx).mpr (by linarith)
  rw [min_eq_right h', beta_primitive hx ⟨h,h'⟩, min_eq_right (by linarith),
    max_eq_right (by linarith), Network.L]
  ring

/-- Describe the open threshold region by a strict branch inequality.
This avoids assuming any measurable extension of ψ to the negative axis. -/
lemma beta_region_measurable (hf : ThresholdCond f) (hψ : Threshold f ψ) :
    MeasurableSet (D ψ) := by
  have hm : Measurable (fun z : ℝ × ℝ => Sf f (-z.2) (-z.1)) :=
    (measurable_branches hf.strict).1.comp (measurable_snd.neg.prodMk measurable_fst.neg)
  have he : D ψ = {z : ℝ × ℝ | 0 < z.1} ∩ {z | 0 < z.2} ∩
      {z | 0 < Sf f (-z.2) (-z.1)} := by
    ext z
    by_cases h : 0 < z.1
    · have he' : 0 < Sf f (-z.2) (-z.1) ↔ z.2 < ψ z.1 := by
        have hh := (hf.strict (-z.1)).lt_iff_lt (a := -ψ z.1) (b := -z.2)
        simpa only [hψ.root _ h, neg_lt_neg_iff] using hh
      simp [D, h, he']
    · simp [D, h]
  rw [he]
  exact ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)).inter
      (measurableSet_lt measurable_const hm)

private lemma beta_integral (hx : 0 < x) (g : ℝ → ℝ) :
    (∫ y, g y ∂betaLaw x) = ∫ y, density x y * g y := by
  rw [betaLaw, integral_withDensity_eq_integral_toReal_smul
    (continuous_beta_density x).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (beta_nn hx _), smul_eq_mul]

private def betaBasePair (x t : ℝ) (z : ℝ × ℝ) : ℝ :=
  density x z.1 * (Iic t).indicator (density x) z.2 +
    (Iic t).indicator (density x) z.1 * density x z.2

private lemma betaBasePair_int (hx : 0 < x) (t : ℝ) :
    Integrable (betaBasePair x t) ∧ (∫ z, betaBasePair x t z) = 2 * profile x t := by
  have h := integrable_beta_density hx
  have hi := h.indicator (measurableSet_Iic (a := t))
  have he : (∫ y, (Iic t).indicator (density x) y) = profile x t := by
    rw [integral_indicator measurableSet_Iic, ← betaLaw_real hx measurableSet_Iic]
    exact lawCDF_betaLaw hx t
  constructor
  · exact (h.mul_prod hi).add (hi.mul_prod h)
  · unfold betaBasePair
    change (∫ z, _ ∂(volume : Measure ℝ).prod volume) = _
    rw [integral_add (h.mul_prod hi) (hi.mul_prod h), integral_prod_mul, integral_prod_mul,
      he, beta_mass hx]
    ring

private def betaGain (x t : ℝ) (ψ : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (D ψ).indicator fun z => density x (t + z.1) * density x (t + z.2)

private def betaLoss (x t : ℝ) (ψ : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (D ψ).indicator fun z => density x (t - z.1) * density x (t - z.2)

private def betaDelta (x t : ℝ) (ψ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  betaGain x t ψ (z - (t,t)) - betaLoss x t ψ ((t,t) - z)

private lemma betaDelta_int (hx : 0 < x) (hm : MeasurableSet (D ψ)) (t : ℝ) :
    Integrable (betaDelta x t ψ) ∧
    (∫ z, betaDelta x t ψ z) =
      ∫ z in D ψ, density x (t+z.1) * density x (t+z.2) -
        density x (t-z.1) * density x (t-z.2) := by
  have hp := (integrable_beta_density hx).comp_add_left t
  have hn := (integrable_beta_density hx).comp_sub_left t
  have hg : Integrable (betaGain x t ψ) := (hp.mul_prod hp).indicator hm
  have hl : Integrable (betaLoss x t ψ) := (hn.mul_prod hn).indicator hm
  letI : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
    inferInstanceAs ((volume : Measure ℝ).prod volume).IsAddRightInvariant
  letI : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant :=
    inferInstanceAs ((volume : Measure ℝ).prod volume).IsAddLeftInvariant
  letI : (volume : Measure (ℝ × ℝ)).IsNegInvariant := by
    constructor
    change Measure.map (Prod.map Neg.neg Neg.neg) ((volume : Measure ℝ).prod volume) =
      (volume : Measure ℝ).prod volume
    rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg,
      Measure.map_neg_eq_self]
  have hg' := hg.comp_sub_right (t,t)
  have hl' := hl.comp_sub_left (t,t)
  constructor
  · exact hg'.sub hl'
  · unfold betaDelta
    rw [integral_sub hg' hl', integral_sub_right_eq_self, integral_sub_left_eq_self,
      betaGain, betaLoss, integral_indicator hm, integral_indicator hm]
    exact (integral_sub (hp.mul_prod hp).integrableOn (hn.mul_prod hn).integrableOn).symm

/-- Outside the two axial lines and the upper threshold graph, the excess
over the two unperturbed cuts is exactly gain minus loss. -/
private lemma beta_cut_identity (hf : ThresholdCond f) (hψ : Threshold f ψ)
    (x t y v : ℝ) (hy : y ≠ t) (hv : v ≠ t) (hb : v ≠ t + ψ (y-t)) :
    density x y * (density x v * cutSum f t v y) =
      betaBasePair x t (y,v) + betaDelta x t ψ (y,v) := by
  have hg : betaGain x t ψ ((y,v) - (t,t)) =
      if 0 < y-t ∧ 0 < v-t ∧ v-t < ψ (y-t) then density x y * density x v else 0 := by
    simp [betaGain, indicator, D]
  have hl : betaLoss x t ψ ((t,t) - (y,v)) =
      if 0 < t-y ∧ 0 < t-v ∧ t-v < ψ (t-y) then density x y * density x v else 0 := by
    simp [betaLoss, indicator, D]
  rw [betaDelta, hg, hl]
  simp only [betaBasePair, indicator, mem_Iic, cutSum]
  rcases lt_or_gt_of_ne hy with hy | hy
  · have hp : Pf f v y ≤ t := by
      unfold Pf
      exact (sub_le_self _ (hf.nonneg _ (abs_nonneg _))).trans
        ((min_le_right _ _).trans hy.le)
    have hu := hψ.pos (t-y) (sub_pos.mpr hy)
    simp only [Sf_cut hf.strict hψ.root hy, if_pos hp, if_pos hy.le, sub_pos,
      hy, not_lt.mpr hy.le, false_and, true_and, if_false]
    rcases lt_or_gt_of_ne hv with h | h
    · simp only [h, h.le, true_and, if_true]
      by_cases q : v ≤ t - ψ (t-y)
      · rw [if_pos q, if_neg (show ¬ t-v < ψ (t-y) by linarith)]
        ring
      · rw [if_neg q, if_pos (show t-v < ψ (t-y) by linarith)]
        ring
    · simp [not_lt.mpr h.le, not_le.mpr h, show ¬ v ≤ t - ψ (t-y) by linarith]
  · have hs : ¬ Sf f v y ≤ t := by
      unfold Sf
      exact not_le.mpr (hy.trans_le ((le_max_right _ _).trans
        (le_add_of_nonneg_right (hf.nonneg _ (abs_nonneg _)))))
    have hu := hψ.pos (y-t) (sub_pos.mpr hy)
    simp only [Pf_cut hf.strict hψ.root hy, if_neg hs, if_neg (not_le.mpr hy), sub_pos,
      hy, not_lt.mpr hy.le, false_and, true_and, if_false]
    rcases lt_or_gt_of_ne hv with h | h
    · simp [not_lt.mpr h.le, h.le, show v ≤ t + ψ (y-t) by linarith]
    · simp only [h, not_le.mpr h, true_and, if_false]
      rcases lt_or_gt_of_ne hb with q | q
      · rw [if_pos q.le, if_pos (show v-t < ψ (y-t) by linarith)]
        ring
      · rw [if_neg (not_le.mpr q), if_neg (show ¬ v-t < ψ (y-t) by linarith)]
        ring

private lemma beta_ae_ne (u : ℝ) : ∀ᵐ y : ℝ ∂volume, y ≠ u := by
  rw [ae_iff]
  simp

lemma beta_pair_integrableOn (hx : 0 < x) (ψ : ℝ → ℝ) (t : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ =>
      (density x (t+z.1)*density x (t+z.2) -
       density x (t-z.1)*density x (t-z.2))/2) (D ψ) := by
  have hp := (integrable_beta_density hx).comp_add_left t
  have hn := (integrable_beta_density hx).comp_sub_left t
  exact (((hp.mul_prod hp).sub (hn.mul_prod hn)).div_const 2).integrableOn

/-- Spatial part of the one-step defect, with the exact open region and
the fair-branch factor 1/2. -/
theorem stepCDF_betaLaw_sub_profile (hf : ThresholdCond f) (hψ : Threshold f ψ)
    (hx : 0 < x) (t : ℝ) :
    stepCDF f (betaLaw x) t - profile x t =
      ∫ z in D ψ, (density x (t+z.1)*density x (t+z.2) -
        density x (t-z.1)*density x (t-z.2))/2 := by
  obtain ⟨hi,he⟩ := betaBasePair_int hx t
  obtain ⟨hj,hj'⟩ := betaDelta_int hx (beta_region_measurable hf hψ) t
  have hpair : (∫ y, ∫ v, cutSum f t v y ∂betaLaw x ∂betaLaw x) =
      ∫ z, betaBasePair x t z + betaDelta x t ψ z := by
    rw [beta_integral hx]
    have hint : Integrable (fun z => betaBasePair x t z + betaDelta x t ψ z)
        ((volume : Measure ℝ).prod volume) := hi.add hj
    erw [integral_prod _ hint]
    apply integral_congr_ae
    filter_upwards [beta_ae_ne t] with y hy
    rw [beta_integral hx, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [beta_ae_ne t, beta_ae_ne (t + ψ (y-t))] with v hv hb
    exact beta_cut_identity hf hψ x t y v hy hv hb
  rw [stepCDF, hpair, integral_add hi hj, he, hj', integral_div]
  ring

end
end Critical.BetaRate

end

section
/-! Deterministic estimates for the profile defect in §6. -/
namespace Critical.BetaRate
noncomputable section


def quadratic (a t : ℝ) := 3 * (a^2-t^2) / (4*a^3)
def d (a t : ℝ) := -3*t/(2*a^3)

variable {a b t u v w x y q δ I : ℝ}

lemma profile_left (ha : 0 < a) (ht : t ≤ -a) : profile a t = 0 := by
  have h : t/a ≤ -1 := (div_le_iff₀ ha).mpr (by linarith)
  unfold profile betaCDF
  rw [max_eq_left (min_le_of_right_le (by linarith)), Critical.Network.L_zero]

lemma profile_right (ha : 0 < a) (ht : a ≤ t) : profile a t = 1 := by
  have h : 1 ≤ t/a := (le_div_iff₀ ha).mpr (by linarith)
  unfold profile betaCDF
  rw [min_eq_left (by linarith), max_eq_right (by norm_num), Critical.Network.L_one]

lemma ratio_abs (ha : 0 < a) (ht : |t| ≤ a) : |t/a| ≤ 1 := by
  rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
  linarith

lemma profile_inside (ha : 0 < a) (ht : |t| ≤ a) :
    profile a t = (2 + 3*(t/a) - (t/a)^3)/4 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (ratio_abs ha ht)
  unfold profile betaCDF Critical.Network.L
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

lemma density_inside (ht : |t| ≤ a) : density a t = quadratic a t := by
  have h := pow_le_pow_left₀ (abs_nonneg t) ht 2
  rw [sq_abs] at h
  unfold density quadratic
  rw [max_eq_left (by linarith)]

lemma density_outside (ha : 0 ≤ a) (ht : a ≤ |t|) : density a t = 0 := by
  have h := pow_le_pow_left₀ ha ht 2
  rw [sq_abs] at h
  unfold density
  rw [max_eq_right (by linarith)]
  ring

lemma density_nonneg (ha : 0 ≤ a) (t : ℝ) : 0 ≤ density a t :=
  div_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (by positivity)

lemma density_le (ha : 0 < a) (t : ℝ) : density a t ≤ 3/(4*a) := by
  have h : max (a^2-t^2) 0 ≤ a^2 := max_le (by nlinarith) (sq_nonneg _)
  calc
    _ ≤ 3*a^2/(4*a^3) := by unfold density; gcongr
    _ = _ := by field_simp; ring

lemma density_abs_le (ha : 0 < a) (t : ℝ) : |density a t| ≤ |quadratic a t| := by
  rcases le_total |t| a with h | h
  · rw [density_inside h]
  · rw [density_outside ha.le h, abs_zero]
    exact abs_nonneg _

/-- Exact odd part of the product of the untruncated quadratics. -/
lemma quadratic_expand (a t u v : ℝ) :
    (quadratic a (t+u)*quadratic a (t+v) -
      quadratic a (t-u)*quadratic a (t-v))/2 =
      (u+v)*quadratic a t*d a t + 9*t/(8*a^6)*(u*v*(u+v)) := by
  unfold quadratic d
  ring

def pairTerm (a t u v : ℝ) :=
  (density a (t+u)*density a (t+v) - density a (t-u)*density a (t-v))/2

def comparisonTerm (a t u v : ℝ) :=
  if |t| < a then (quadratic a (t+u)*quadratic a (t+v) -
    quadratic a (t-u)*quadratic a (t-v))/2 else 0

lemma comparison_expand (ha : 0 < a) (t u v : ℝ) :
    comparisonTerm a t u v = (u+v)*density a t*d a t +
      (if |t| < a then 9*t/(8*a^6) else 0)*(u*v*(u+v)) := by
  unfold comparisonTerm
  split
  next h => rw [density_inside h.le, quadratic_expand]
  next h => rw [density_outside ha.le (le_of_not_gt h)]; ring

lemma shifted_distance (t x a : ℝ) :
    |(|t+x| - a)| ≤ |(|t| - a)| + |x| := by
  have h := abs_abs_sub_abs_le_abs_sub (t+x) t
  rw [add_sub_cancel_left] at h
  linarith only [abs_sub_le |t+x| |t| a, h]

lemma truncation_local (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : max u v < |(|t| - a)|) :
    pairTerm a t u v = comparisonTerm a t u v := by
  have hu' := (le_max_left u v).trans_lt h
  have hv' := (le_max_right u v).trans_lt h
  unfold pairTerm comparisonTerm
  split
  next ht =>
    rw [abs_of_neg (sub_neg.mpr ht)] at hu' hv'
    have hin : ∀ z : ℝ, |z| < a - |t| → |t+z| ≤ a := by
      intro z hz
      linarith [abs_add_le t z]
    rw [sub_eq_add_neg t u, sub_eq_add_neg t v,
      density_inside (hin u (by rw [abs_of_nonneg hu]; linarith)),
      density_inside (hin v (by rw [abs_of_nonneg hv]; linarith)),
      density_inside (hin (-u) (by rw [abs_neg, abs_of_nonneg hu]; linarith)),
      density_inside (hin (-v) (by rw [abs_neg, abs_of_nonneg hv]; linarith))]
  next ht =>
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt ht))] at hu' hv'
    have hout : ∀ z : ℝ, |z| < |t| - a → density a (t+z) = 0 := by
      intro z hz
      apply density_outside ha.le
      have hh := abs_abs_sub_abs_le_abs_sub (t+z) t
      rw [add_sub_cancel_left, abs_le] at hh
      linarith
    rw [sub_eq_add_neg t u, hout u (by rwa [abs_of_nonneg hu]),
      hout (-u) (by rwa [abs_neg, abs_of_nonneg hu])]
    ring


lemma quadratic_edge (ha : 1 ≤ a) (hw : 0 ≤ w) (hx : |(|x|-a)| ≤ 2*w) :
    |quadratic a x| ≤ 3*w*(1+w)/a^2 := by
  have hp : 0 < a := by linarith
  have hs : |x|+a ≤ 2*a*(1+w) := by
    nlinarith [(abs_le.mp hx).2]
  have h : |a^2-x^2| ≤ 2*w*(2*a*(1+w)) := by
    rw [show a^2-x^2 = (a-|x|)*(|x|+a) by nlinarith [sq_abs x],
      abs_mul, abs_sub_comm, abs_of_nonneg (by positivity : 0 ≤ |x|+a)]
    exact mul_le_mul hx hs (by positivity) (by positivity)
  unfold quadratic
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3),
    abs_of_pos (by positivity : 0 < 4*a^3)]
  calc
    _ ≤ 3*(2*w*(2*a*(1+w)))/(4*a^3) := by gcongr
    _ = _ := by field_simp; ring

lemma half_diff_bound {A B C D M : ℝ} (ha : |A| ≤ M) (hb : |B| ≤ M)
    (hc : |C| ≤ M) (hd : |D| ≤ M) : |(A*B-C*D)/2| ≤ M^2 := by
  have hm := (abs_nonneg _).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hm
  have h₂ := mul_le_mul hc hd (abs_nonneg _) hm
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  rw [← abs_mul] at h₁ h₂
  linarith only [abs_sub (A*B) (C*D), h₁, h₂]

lemma truncation_edge (ha : 1 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ w) (hv' : v ≤ w) (ht : |(|t|-a)| ≤ w) :
    |pairTerm a t u v - comparisonTerm a t u v| ≤ 18*w^2*(1+w)^2/a^4 := by
  have hw := hu.trans hu'
  let M := 3*w*(1+w)/a^2
  have hq : ∀ z, |z| ≤ w → |quadratic a (t+z)| ≤ M := by
    intro z hz
    exact quadratic_edge ha hw ((shifted_distance t z a).trans (by linarith))
  have hp : ∀ z, |z| ≤ w → |density a (t+z)| ≤ M :=
    fun z hz => (density_abs_le (by linarith : 0 < a) _).trans (hq z hz)
  have h₁ : |u| ≤ w := by rwa [abs_of_nonneg hu]
  have h₂ : |v| ≤ w := by rwa [abs_of_nonneg hv]
  have h₃ : |-u| ≤ w := by rwa [abs_neg]
  have h₄ : |-v| ≤ w := by rwa [abs_neg]
  have hleft : |pairTerm a t u v| ≤ M^2 := by
    unfold pairTerm
    rw [sub_eq_add_neg t u, sub_eq_add_neg t v]
    exact half_diff_bound (hp _ h₁) (hp _ h₂) (hp _ h₃) (hp _ h₄)
  have hright : |comparisonTerm a t u v| ≤ M^2 := by
    unfold comparisonTerm
    split
    · rw [sub_eq_add_neg t u, sub_eq_add_neg t v]
      exact half_diff_bound (hq _ h₁) (hq _ h₂) (hq _ h₃) (hq _ h₄)
    · rw [abs_zero]; exact sq_nonneg _
  calc
    _ ≤ M^2 + M^2 := (abs_sub _ _).trans (add_le_add hleft hright)
    _ = _ := by unfold M; ring

lemma truncation_bound (ha : 1 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (t : ℝ) :
    |pairTerm a t u v - comparisonTerm a t u v| ≤
      if |(|t|-a)| ≤ max u v then 18*(max u v)^2*(1+max u v)^2/a^4 else 0 := by
  split
  next ht => exact truncation_edge ha hu hv (le_max_left _ _) (le_max_right _ _) ht
  next ht => rw [truncation_local (by linarith : 0 < a) hu hv (lt_of_not_ge ht), sub_self, abs_zero]

lemma truncation_exp (ha : 1 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (t : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    |pairTerm a t u v - comparisonTerm a t u v| ≤
      Real.exp (-c*|(|t|-a)|) / a^4 *
        (18*(max u v)^2*(1+max u v)^2 * Real.exp (c*max u v)) := by
  refine (truncation_bound ha hu hv t).trans ?_
  split
  next ht =>
    have h : 1 ≤ Real.exp (-c*|(|t|-a)|) * Real.exp (c*max u v) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    calc
      _ ≤ (18*(max u v)^2*(1+max u v)^2/a^4) *
          (Real.exp (-c*|(|t|-a)|) * Real.exp (c*max u v)) :=
        le_mul_of_one_le_right (by positivity) h
      _ = _ := by ring
  · positivity

lemma comparison_error (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v) (t : ℝ) :
    |comparisonTerm a t u v - (u+v)*density a t*d a t| ≤
      if |t| < a then 9/(8*a^5)*(u*v*(u+v)) else 0 := by
  rw [comparison_expand ha, add_sub_cancel_left]
  split
  next ht =>
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u*v*(u+v)), abs_div,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 9),
      abs_of_pos (by positivity : 0 < 8*a^6)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ 9*a/(8*a^6) := by gcongr
      _ = _ := by field_simp; ring
  · simp


/-! Time differencing. Write q=a/b and δ=(b³-a³)/a³.
The exact algebra below avoids differentiating across a moving edge. -/

lemma ratio_cube (ha : 0 < a) (hb : a ≤ b) (he : b^3 = a^3 + 9*I/2) :
    (1 + 9*I/(2*a^3)) * (a/b)^3 = 1 := by
  have hp := ha.trans_le hb
  field_simp
  rw [he]
  ring

lemma ratio_loss (hq : 0 ≤ q) (hq' : q ≤ 1) (hd : 0 ≤ δ)
    (he : (1+δ)*q^3 = 1) :
    1-q ≤ δ ∧ |1-q^3-δ| ≤ δ^2 ∧ |δ-3*(1-q)| ≤ 4*δ^2 := by
  have h₁ : q^3 ≤ 1 := by simpa using pow_le_pow_left₀ hq hq' 3
  have h₂ : q^3 ≤ q := by nlinarith [mul_nonneg (sub_nonneg.mpr hq') (sq_nonneg q)]
  have h₃ : 1-q^3 ≤ δ := by nlinarith
  have h₄ : 1-q ≤ δ := by linarith
  have h₅ : δ-(1-q^3) ≤ δ^2 := by nlinarith [mul_le_mul_of_nonneg_left h₃ hd]
  have h₆ := pow_le_pow_left₀ (sub_nonneg.mpr hq') h₄ 2
  have h₇ : 3*(1-q)-(1-q^3) = (1-q)^2*(2+q) := by ring
  have h₈ : (1-q)^2*(2+q) ≤ δ^2*3 := by
    exact mul_le_mul h₆ (by linarith) (by positivity) (sq_nonneg _)
  refine ⟨h₄, abs_le.mpr ⟨by linarith, by linarith [sq_nonneg δ]⟩,
    abs_le.mpr ⟨by linarith [sq_nonneg δ], ?_⟩⟩
  linarith [show 0 ≤ (1-q)^2*(2+q) by positivity, sq_nonneg δ]

lemma time_main_normalized (ha : 0 < a) (ht : |t| ≤ a) (I : ℝ) :
    I*density a t*d a t = (9*I/(2*a^3))*((t/a)^3-t/a)/4 := by
  rw [density_inside ht]
  unfold quadratic d
  field_simp
  ring

lemma time_identity (ha : 0 < a) (hb : a ≤ b) (ht : |t| ≤ a) (I : ℝ) :
    profile b t - profile a t - I*density a t*d a t =
      ((t/a)*(9*I/(2*a^3) - 3*(1-a/b)) +
       (t/a)^3*(1-(a/b)^3-9*I/(2*a^3)))/4 := by
  rw [profile_inside ha ht, profile_inside (ha.trans_le hb) (ht.trans hb),
    time_main_normalized ha ht, show t/b = (t/a)*(a/b) by field_simp]
  ring

lemma time_inside (ha : 0 < a) (hb : a ≤ b) (hI : 0 ≤ I)
    (he : b^3 = a^3 + 9*I/2) (ht : |t| ≤ a) :
    |profile b t - profile a t - I*density a t*d a t| ≤ 2*(9*I/(2*a^3))^2 := by
  let z := 9*I/(2*a^3)
  have hp := ha.trans_le hb
  have hq : a/b ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  obtain ⟨_, h₁, h₂⟩ := ratio_loss (by positivity) hq (by positivity) (ratio_cube ha hb he)
  have hx := ratio_abs ha ht
  have hx' : |(t/a)^3| ≤ 1 := by
    rw [abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _) hx 3
  have h₃ := mul_le_mul hx h₂ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have h₄ := mul_le_mul hx' h₁ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  rw [← abs_mul] at h₃ h₄
  rw [time_identity ha hb ht, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4),
    div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  refine (abs_add_le _ _).trans ?_
  linarith only [h₃,h₄,sq_nonneg z]

lemma profile_reflect (ha : 0 < a) (t : ℝ) :
    profile a (-t) = 1 - profile a t := by
  rcases le_total |t| a with h | h
  · rw [profile_inside ha (by rwa [abs_neg] : |-t| ≤ a), profile_inside ha h, neg_div]
    ring
  · rcases le_abs.mp h with h | h
    · rw [profile_left ha (neg_le_neg h), profile_right ha h]; ring
    · rw [profile_right ha h, profile_left ha (by linarith : t ≤ -a)]; ring

lemma profile_edge (ha : 0 < a) (ht : 0 ≤ t) (ht' : t ≤ a) :
    |profile a t - 1| ≤ (1-t/a)^2 := by
  have hx : t/a ≤ 1 := (div_le_iff₀ ha).mpr (by linarith)
  rw [profile_inside ha (by rwa [abs_of_nonneg ht] : |t| ≤ a),
    show (2+3*(t/a)-(t/a)^3)/4-1 = -((1-t/a)^2*((2+t/a)/4)) by ring,
    abs_neg, abs_of_nonneg (by positivity : 0 ≤ (1-t/a)^2*((2+t/a)/4))]
  exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)

lemma time_crossing (ha : 0 < a) (hb : a ≤ b) (hI : 0 ≤ I)
    (he : b^3 = a^3 + 9*I/2) (ht : a ≤ |t|) (ht' : |t| ≤ b) :
    |profile b t - profile a t - I*density a t*d a t| ≤ (9*I/(2*a^3))^2 := by
  have hp := ha.trans_le hb
  have hq : a/b ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have h := (ratio_loss (by positivity) hq (by positivity) (ratio_cube ha hb he)).1
  have hu : 1-|t|/b ≤ 9*I/(2*a^3) :=
    (sub_le_sub_left (div_le_div_of_nonneg_right ht hp.le) 1).trans h
  have hv : 0 ≤ 1-|t|/b := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have hw := (profile_edge hp (abs_nonneg t) ht').trans (pow_le_pow_left₀ hv hu 2)
  rw [density_outside ha.le ht, mul_zero, zero_mul, sub_zero]
  rcases le_total 0 t with hs | hs
  · rw [abs_of_nonneg hs] at ht hw
    rwa [profile_right ha ht]
  · rw [abs_of_nonpos hs] at ht hw
    rw [profile_reflect hp, show 1-profile b t-1 = -(profile b t) by ring, abs_neg] at hw
    rwa [profile_left ha (by linarith : t ≤ -a), sub_zero]

lemma time_outside (ha : 0 < a) (hb : a ≤ b) (ht : b ≤ |t|) (I : ℝ) :
    profile b t - profile a t - I*density a t*d a t = 0 := by
  rw [density_outside ha.le (hb.trans ht), mul_zero, zero_mul, sub_zero]
  rcases le_abs.mp ht with h | h
  · rw [profile_right (ha.trans_le hb) h, profile_right ha (hb.trans h), sub_self]
  · rw [profile_left (ha.trans_le hb) (by linarith : t ≤ -b),
      profile_left ha (by linarith : t ≤ -a), sub_self]

theorem time_defect (ha : 0 < a) (hb : a ≤ b) (hI : 0 ≤ I)
    (he : b^3 = a^3 + 9*I/2) (t : ℝ) :
    |profile b t - profile a t - I*density a t*d a t| ≤
      if |t| ≤ b then 81*I^2/(2*a^6) else 0 := by
  split
  next ht =>
    rw [show 81*I^2/(2*a^6) = 2*(9*I/(2*a^3))^2 by ring]
    rcases le_total |t| a with h | h
    · exact time_inside ha hb hI he h
    · exact (time_crossing ha hb hI he h ht).trans (by linarith [sq_nonneg (9*I/(2*a^3))])
  next ht => rw [time_outside ha hb (le_of_not_ge ht), abs_zero]


open Set Filter
open scoped Topology

lemma density_continuous (a : ℝ) : Continuous (density a) := by
  unfold density
  fun_prop

lemma profile_poly_deriv (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun z : ℝ => (2+3*(z/a)-(z/a)^3)/4) (quadratic a t) t := by
  have hz := (hasDerivAt_id' t).div_const a
  convert (((hz.const_mul 3).const_add 2).sub (hz.pow 3)).div_const 4 using 1
  unfold quadratic
  push_cast
  field_simp
  ring

lemma profile_deriv_inner (ha : 0 < a) (ht : |t| ≤ a) :
    HasDerivWithinAt (profile a) (density a t) (Icc (-a) a) t := by
  rw [density_inside ht]
  exact (profile_poly_deriv ha t).hasDerivWithinAt.congr
    (fun _ hz => profile_inside ha (abs_le.mpr hz)) (profile_inside ha ht)

lemma profile_deriv_left (ha : 0 < a) (ht : t ≤ -a) :
    HasDerivWithinAt (profile a) (density a t) (Iic (-a)) t := by
  rw [density_outside ha.le (le_abs.mpr (Or.inr (by linarith : a ≤ -t)))]
  exact (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr
    (fun _ hz => profile_left ha hz) (profile_left ha ht)

lemma profile_deriv_right (ha : 0 < a) (ht : a ≤ t) :
    HasDerivWithinAt (profile a) (density a t) (Ici a) t := by
  rw [density_outside ha.le (ht.trans (le_abs_self t))]
  exact (hasDerivAt_const t (1:ℝ)).hasDerivWithinAt.congr
    (fun _ hz => profile_right ha hz) (profile_right ha ht)

theorem profile_deriv (ha : 0 < a) (t : ℝ) :
    HasDerivAt (profile a) (density a t) t := by
  rcases lt_trichotomy t (-a) with h | h | h
  · exact (profile_deriv_left ha h.le).hasDerivAt (Iic_mem_nhds h)
  · subst t
    have hi := profile_deriv_inner ha (show |-a| ≤ a by rw [abs_neg, abs_of_pos ha])
    apply ((profile_deriv_left ha le_rfl).union hi).hasDerivAt
    refine mem_of_superset (Iic_mem_nhds (show -a < a by linarith)) ?_
    intro z hz
    rcases le_total z (-a) with hl | hl
    · exact Or.inl hl
    · exact Or.inr ⟨hl,hz⟩
  · rcases lt_trichotomy t a with h' | h' | h'
    · exact (profile_deriv_inner ha (abs_le.mpr ⟨h.le,h'.le⟩)).hasDerivAt
        (Icc_mem_nhds h h')
    · subst t
      have hi := profile_deriv_inner ha (show |a| ≤ a by rw [abs_of_pos ha])
      apply (hi.union (profile_deriv_right ha le_rfl)).hasDerivAt
      refine mem_of_superset (Ici_mem_nhds (show -a < a by linarith)) ?_
      intro z hz
      rcases le_total z a with hl | hl
      · exact Or.inl ⟨hz,hl⟩
      · exact Or.inr hl
    · exact (profile_deriv_right ha h'.le).hasDerivAt (Ici_mem_nhds h')

lemma profile_continuous (ha : 0 < a) : Continuous (profile a) :=
  continuous_iff_continuousAt.mpr fun t => (profile_deriv ha t).continuousAt

lemma density_deriv (ht : |t| < a) :
    HasDerivAt (density a) (d a t) t := by
  have hq : HasDerivAt (quadratic a) (d a t) t := by
    convert ((((hasDerivAt_id' t).pow 2).const_sub (a^2)).const_mul 3).div_const (4*a^3) using 1
    unfold d
    push_cast
    ring
  apply hq.congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with z hz
  exact density_inside (le_of_lt hz)


lemma profile_rescale (ha : 0 < a) (b t : ℝ) :
    profile b t = profile a (a*(t/b)) := by
  unfold profile
  rw [mul_div_cancel_left₀ _ ha.ne']

lemma profile_time_deriv {scale : ℝ → ℝ} {n : ℝ} (ha : 0 < scale n)
    (hs : HasDerivAt scale (3*I/(2*(scale n)^2)) n) (t : ℝ) :
    HasDerivAt (fun z => profile (scale z) t)
      (I*density (scale n) t*d (scale n) t) n := by
  have ht := ((hasDerivAt_const n t).div hs ha.ne').const_mul (scale n)
  have hc := (profile_deriv ha (scale n*(t/scale n))).comp n ht
  rw [show scale n*(t/scale n) = t by field_simp] at hc
  have hf : (fun z => profile (scale z) t) =
      profile (scale n) ∘ (fun z => scale n*(t/scale z)) :=
    funext fun z => profile_rescale ha (scale z) t
  rw [hf]
  convert hc using 1
  unfold d
  field_simp
  ring

lemma next_scale_bound (ha : 0 < a)
    (he : b^3 = a^3 + 9*I/2) (hi : 9*I/2 ≤ a^3) : b ≤ 2*a := by
  by_contra! h
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ 2*a) h.le 3
  linarith [pow_pos ha 3]

lemma pair_defect (ha : 1 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (t : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    |pairTerm a t u v - (u+v)*density a t*d a t| ≤
      Real.exp (-c*|(|t|-a)|) / a^4 *
        (18*(max u v)^2*(1+max u v)^2 * Real.exp (c*max u v)) +
      (if |t| < a then 9/(8*a^5)*(u*v*(u+v)) else 0) :=
  (abs_sub_le _ (comparisonTerm a t u v) _).trans
    (add_le_add (truncation_exp ha hu hv t hc)
      (comparison_error (by linarith : 0 < a) hu hv t))

/-- Deterministic combination after integrating the two spatial bounds.
J is the cubic moment and K the exponential weighted edge moment. -/
theorem defect_envelope (ha : 1 ≤ a) (hb : a ≤ b) (hI : 0 ≤ I)
    (he : b^3 = a^3 + 9*I/2) (hi : 9*I/2 ≤ a^3)
    {J K c T : ℝ} (hJ : 0 ≤ J)
    (hspace : |T - profile a t - I*density a t*d a t| ≤
      Real.exp (-c*|(|t|-a)|)/a^4*K + (if |t| < a then 9/(8*a^5)*J else 0)) :
    |T - profile b t| ≤ Real.exp (-c*|(|t|-a)|)/a^4*K +
      (if |t| ≤ 2*a then (9*J/8+81*I^2/2)/a^5 else 0) := by
  have hp : 0 < a := by linarith
  have ht := time_defect hp hb hI he t
  have hu := next_scale_bound hp he hi
  have hm : 81*I^2/(2*a^6) ≤ 81*I^2/(2*a^5) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by decide : 5 ≤ 6)) (by norm_num)
  have hw : (9*J/8+81*I^2/2)/a^5 = 9/(8*a^5)*J + 81*I^2/(2*a^5) := by ring
  have hdiff : T - profile b t =
      (T - profile a t - I*density a t*d a t) -
      (profile b t - profile a t - I*density a t*d a t) := by ring
  rw [hdiff]
  refine (abs_sub _ _).trans ((add_le_add hspace ht).trans ?_)
  rw [add_assoc, hw]
  apply add_le_add le_rfl
  by_cases h : |t| ≤ 2*a
  · rw [if_pos h]
    apply add_le_add
    · split
      · exact le_rfl
      · positivity
    · split
      · exact hm
      · positivity
  · rw [if_neg h, if_neg (by linarith : ¬ |t| < a), if_neg (by linarith : ¬ |t| ≤ b)]
    norm_num

open MeasureTheory

lemma density_compact (ha : 0 < a) : HasCompactSupport (density a) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -a) (b := a))
  intro z hz
  by_contra hn
  have h : ¬ |z| ≤ a := fun hh => hn (abs_le.mp hh)
  exact hz (density_outside ha.le (le_of_not_ge h))

lemma density_integrable (ha : 0 < a) : Integrable (density a) volume :=
  (density_continuous a).integrable_of_hasCompactSupport (density_compact ha)

lemma density_interval (ha : 0 < a) (hxy : x ≤ y) :
    ∫ z in Ioc x y, density a z = profile a y - profile a x := by
  rw [← intervalIntegral.integral_of_le hxy]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => profile_deriv ha z)
    ((density_continuous a).intervalIntegrable _ _)


lemma density_integral (ha : 0 < a) : ∫ z, density a z = 1 := by
  have h : ∀ z, z ∉ Ioc (-a) a → density a z = 0 := by
    intro z hz
    exact density_outside ha.le (le_of_not_gt (fun h => hz ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h, density_interval ha (by linarith),
    profile_left ha le_rfl, profile_right ha le_rfl, sub_zero]

lemma density_cdf (ha : 0 < a) (t : ℝ) :
    ∫ z in Iic t, density a z = profile a t := by
  let x := min (-a) t
  have hx : x ≤ t := min_le_right _ _
  have h : x ≤ -a := min_le_left _ _
  have hs : Ioc x t ⊆ Iic t := fun _ hz => hz.2
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Iic hs,
    density_interval ha hx, profile_left ha h, sub_zero]
  rintro z ⟨hz,hz'⟩
  have hz₁ : z ≤ x := le_of_not_gt fun hlt => hz' ⟨hlt,hz⟩
  exact density_outside ha.le (le_abs.mpr (Or.inr (by linarith : a ≤ -z)))


/-! A polynomial alternative to using the exponential tail: integrate
the moving edge strips in t before integrating in (u,v). -/

def strip (z w M t : ℝ) := (Icc (z-w) (z+w)).indicator (fun _ => M) t

lemma strip_integrable (z w M : ℝ) : Integrable (strip z w M) volume := by
  exact (show IntegrableOn (fun _ : ℝ => M) (Icc (z-w) (z+w)) volume from
    integrableOn_const.mpr (Or.inr measure_Icc_lt_top)).integrable_indicator measurableSet_Icc

lemma strip_integral (z M : ℝ) (hw : 0 ≤ w) :
    ∫ t, strip z w M t = 2*w*M := by
  unfold strip
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by linarith : z-w ≤ z+w)]
  ring

lemma strip_nonneg (z w t : ℝ) {M : ℝ} (hm : 0 ≤ M) : 0 ≤ strip z w M t := by
  unfold strip
  exact indicator_nonneg (fun _ _ => hm) _

lemma strip_mem {z M : ℝ} (ht : |t-z| ≤ w) : strip z w M t = M := by
  rw [abs_le] at ht
  exact indicator_of_mem (show t ∈ Icc (z-w) (z+w) from ⟨by linarith,by linarith⟩) _

lemma edge_strip_bound {M : ℝ} (hm : 0 ≤ M) (t a w : ℝ) :
    (if |(|t|-a)| ≤ w then M else 0) ≤ strip a w M t + strip (-a) w M t := by
  have h₁ := strip_nonneg a w t hm
  have h₂ := strip_nonneg (-a) w t hm
  split
  next h =>
    rcases le_total 0 t with hs | hs
    · rw [abs_of_nonneg hs] at h
      rw [strip_mem h]
      linarith
    · rw [abs_of_nonpos hs, show -t-a = -(t- -a) by ring, abs_neg] at h
      rw [strip_mem h]
      linarith
  · exact add_nonneg h₁ h₂

lemma central_strip_bound {M : ℝ} (hm : 0 ≤ M) (t a : ℝ) :
    (if |t| < a then M else 0) ≤ strip 0 a M t := by
  split
  next h => rw [strip_mem (by simpa using h.le : |t-0| ≤ a)]
  · exact strip_nonneg _ _ _ hm

def pairError (a u v t : ℝ) := pairTerm a t u v - (u+v)*density a t*d a t

lemma pairError_continuous (a u v : ℝ) : Continuous (pairError a u v) := by
  unfold pairError pairTerm density d
  fun_prop

lemma pairError_strips (ha : 1 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (t : ℝ) :
    |pairError a u v t| ≤
      strip a (max u v) (18*(max u v)^2*(1+max u v)^2/a^4) t +
      strip (-a) (max u v) (18*(max u v)^2*(1+max u v)^2/a^4) t +
      strip 0 a (9/(8*a^5)*(u*v*(u+v))) t := by
  have hp : 0 < a := by linarith
  exact (abs_sub_le _ (comparisonTerm a t u v) _).trans (add_le_add
    ((truncation_bound ha hu hv t).trans (edge_strip_bound (by positivity) _ _ _))
    ((comparison_error hp hu hv t).trans (central_strip_bound (by positivity) _ _)))

lemma pairError_uniform (ha : 1 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (t : ℝ) :
    |pairError a u v t| ≤
      (18*(max u v)^2*(1+max u v)^2 + 9/8*(u*v*(u+v)))/a^4 := by
  have hp : 0 < a := by linarith
  rw [add_div]
  refine (abs_sub_le _ (comparisonTerm a t u v) _).trans (add_le_add
    ((truncation_bound ha hu hv t).trans ?_) ((comparison_error hp hu hv t).trans ?_))
  · split
    · exact le_rfl
    · positivity
  · split
    · rw [show 9/(8*a^5)*(u*v*(u+v)) = 9/8*(u*v*(u+v))/a^5 by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ ha (by decide : 4 ≤ 5))
    · positivity

theorem pairError_L1 (ha : 1 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Integrable (pairError a u v) volume ∧
    (∫ t, |pairError a u v t|) ≤
      (72*(max u v)^3*(1+max u v)^2 + 9/4*(u*v*(u+v)))/a^4 := by
  let w := max u v
  let M := 18*w^2*(1+w)^2/a^4
  let N := 9/(8*a^5)*(u*v*(u+v))
  have hw : 0 ≤ w := hu.trans (le_max_left _ _)
  have hp : 0 < a := by linarith
  have h₁ := strip_integrable a w M
  have h₂ := strip_integrable (-a) w M
  have h₃ := strip_integrable 0 a N
  have hi := (h₁.add h₂).add h₃
  have h : Integrable (pairError a u v) volume := hi.mono'
    (pairError_continuous a u v).aestronglyMeasurable (Eventually.of_forall fun t =>
      by rw [Real.norm_eq_abs]; exact pairError_strips ha hu hv t)
  refine ⟨h, (integral_mono h.abs hi (pairError_strips ha hu hv)).trans ?_⟩
  rw [integral_add' (h₁.add h₂) h₃, integral_add' h₁ h₂, strip_integral _ _ hw,
    strip_integral _ _ hw, strip_integral _ _ hp.le]
  unfold M N w
  apply le_of_eq
  field_simp
  ring


def timeError (a b I t : ℝ) := profile b t - profile a t - I*density a t*d a t

lemma timeError_uniform (ha : 1 ≤ a) (hb : a ≤ b) (hI : 0 ≤ I)
    (he : b^3 = a^3 + 9*I/2) (t : ℝ) :
    |timeError a b I t| ≤ 81*I^2/2/a^4 := by
  have hp : 0 < a := by linarith
  refine (time_defect hp hb hI he t).trans ?_
  split
  · rw [show 81*I^2/(2*a^6) = 81*I^2/2/a^6 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ ha (by decide : 4 ≤ 6))
  · positivity

theorem timeError_L1 (ha : 0 < a) (hb : a ≤ b) (hI : 0 ≤ I)
    (he : b^3 = a^3 + 9*I/2) (hi : 9*I/2 ≤ a^3) :
    Integrable (timeError a b I) volume ∧
    (∫ t, |timeError a b I t|) ≤ 162*I^2/a^5 := by
  have hp := ha.trans_le hb
  have hc : Continuous (timeError a b I) := by
    unfold timeError
    exact ((profile_continuous hp).sub (profile_continuous ha)).sub
      ((continuous_const.mul (density_continuous a)).mul (by unfold d; fun_prop))
  let M := 81*I^2/(2*a^6)
  have hs := strip_integrable 0 b M
  have hbound : ∀ t, |timeError a b I t| ≤ strip 0 b M t := by
    intro t
    refine (time_defect ha hb hI he t).trans ?_
    split
    next ht => rw [strip_mem (by simpa using ht : |t-0| ≤ b)]
    · exact strip_nonneg _ _ _ (by unfold M; positivity)
  have h : Integrable (timeError a b I) volume := hs.mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hbound t)
  refine ⟨h, (integral_mono h.abs hs hbound).trans ?_⟩
  rw [strip_integral _ _ hp.le]
  calc
    _ ≤ 2*(2*a)*M := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (next_scale_bound ha he hi) (by norm_num)) (by unfold M; positivity)
    _ = _ := by unfold M; field_simp; ring


/-- Concrete real-time scale. -/
def defectScale (I n : ℝ) := (9*I*n/2)^(1/3:ℝ)

lemma defectScale_cube (hI : 0 ≤ I) {n : ℝ} (hn : 0 ≤ n) :
    defectScale I n ^ 3 = 9*I*n/2 := by
  unfold defectScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma defectScale_step (hI : 0 ≤ I) {n : ℝ} (hn : 1 ≤ n) :
    defectScale I n ≤ defectScale I (n+1) ∧
    defectScale I (n+1)^3 = defectScale I n ^ 3 + 9*I/2 ∧
    9*I/2 ≤ defectScale I n ^ 3 := by
  have hp : 0 ≤ n := by linarith
  rw [defectScale_cube hI hp, defectScale_cube hI (by linarith : 0 ≤ n+1)]
  refine ⟨?_, by ring, by nlinarith⟩
  unfold defectScale
  exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)

lemma defectScale_deriv (hI : 0 < I) {n : ℝ} (hn : 0 < n) :
    HasDerivAt (defectScale I) (3*I/(2*defectScale I n ^ 2)) n := by
  have hp : 0 < defectScale I n := by unfold defectScale; positivity
  have hc : ContinuousAt (defectScale I) n := by unfold defectScale; fun_prop (disch := norm_num)
  have hd : HasDerivAt (fun z : ℝ => 2*z^3/(9*I))
      (2*(defectScale I n)^2/(3*I)) (defectScale I n) := by
    convert (((hasDerivAt_id' (defectScale I n)).pow 3).const_mul 2).div_const (9*I) using 1
    push_cast
    ring
  rw [← inv_div]
  apply HasDerivAt.of_local_left_inverse hc hd (by positivity)
  filter_upwards [lt_mem_nhds hn] with z hz
  rw [defectScale_cube hI.le (le_of_lt hz)]
  field_simp

theorem profile_real_time (hI : 0 < I) {n : ℝ} (hn : 0 < n) (t : ℝ) :
    HasDerivAt (fun z => profile (defectScale I z) t)
      (I*density (defectScale I n) t*d (defectScale I n) t) n :=
  profile_time_deriv (by unfold defectScale; positivity) (defectScale_deriv hI hn) t

end
end Critical.BetaRate

end

section
open MeasureTheory Set
open scoped ENNReal

namespace Critical.BetaRate
open Critical.General

noncomputable section

/-- The value at t = y is immaterial for the column measure. -/
def columnMap (ψ : ℝ → ℝ) (y t : ℝ) : ℝ :=
  if y < t then t - ψ (t - y) else t + ψ (y - t)

variable {f ψ : ℝ → ℝ}
  (hstrict : ∀ y, StrictMono (fun x => Sf f x y))
  (hψ : ∀ u, 0 < u → Sf f (-(ψ u)) (-u) = 0)
  (hp : ∀ u, 0 < u → 0 < ψ u)

include hstrict in
private lemma col_P_strict (y : ℝ) : StrictMono (fun x => Pf f x y) := by
  intro a b hab
  simp only [Pf_neg]
  exact neg_lt_neg (hstrict (-y) (neg_lt_neg hab))

include hstrict hψ hp in
private lemma col_S_gt (x y : ℝ) : y < Sf f x y := by
  let u := |x - y| + 1
  have hu : 0 < u := by unfold u; positivity
  have hz : Sf f (-u) (-(ψ u)) = 0 := (Sf_sym _ _ _).trans (hψ u hu)
  have hx : -u < x - y := by unfold u; linarith [neg_le_abs (x - y)]
  have h₁ : Sf f (-u) (-(ψ u)) < Sf f (x - y) (-(ψ u)) := hstrict _ hx
  have h₂ : Sf f (-(ψ u)) (x - y) < Sf f 0 (x - y) := hstrict _ (neg_lt_zero.mpr (hp u hu))
  rw [Sf_sym f (-(ψ u)), Sf_sym f 0] at h₂
  have hs := Sf_shift f (x - y) 0 y
  rw [sub_add_cancel, zero_add] at hs
  linarith

include hstrict hψ hp in
private lemma col_P_lt (x y : ℝ) : Pf f x y < y := by
  rw [Pf_neg]
  linarith [col_S_gt hstrict hψ hp (-x) (-y)]

include hstrict hψ in
private lemma col_upper {y t : ℝ} (h : y < t) (x : ℝ) :
    columnMap ψ y t ≤ x ↔ t ≤ Sf f x y := by
  have he := Sf_shift f (-(ψ (t-y))) (-(t-y)) t
  rw [hψ _ (sub_pos.mpr h), zero_add, show -(t-y)+t = y by ring,
    show -(ψ (t-y))+t = t-ψ (t-y) by ring] at he
  rw [columnMap, if_pos h]
  exact (hstrict y).le_iff_le.symm.trans (by simp only [he])

include hstrict hψ in
private lemma col_lower {y t : ℝ} (h : t < y) (x : ℝ) :
    columnMap ψ y t ≤ x ↔ t ≤ Pf f x y := by
  have he := Pf_shift f (ψ (y-t)) (y-t) t
  rw [Pf_neg f (ψ (y-t)), hψ _ (sub_pos.mpr h), neg_zero, zero_add, sub_add_cancel,
    add_comm (ψ (y-t)) t] at he
  rw [columnMap, if_neg (not_lt.mpr h.le)]
  exact (col_P_strict hstrict y).le_iff_le.symm.trans (by simp only [he])

include hstrict hψ in
theorem measurable_columnMap {α : Type*} [MeasurableSpace α] {y t : α → ℝ}
    (hy : Measurable y) (ht : Measurable t) :
    Measurable (fun z => columnMap ψ (y z) (t z)) := by
  apply measurable_of_Iic
  intro x
  have hs : Measurable (fun z => Sf f x (y z)) := by
    simpa only [Function.comp_def, Sf_sym f x] using
      ((hstrict x).monotone.measurable.comp hy)
  have hp' : Measurable (fun z => Pf f x (y z)) := by
    simpa only [Function.comp_def, Pf_sym f x] using
      ((col_P_strict hstrict x).monotone.measurable.comp hy)
  have he : (fun z => columnMap ψ (y z) (t z)) ⁻¹' Iic x =
      ({z | y z < t z} ∩ {z | t z ≤ Sf f x (y z)}) ∪
      ({z | t z < y z} ∩ {z | t z ≤ Pf f x (y z)}) ∪
      ({z | t z = y z} ∩ {z | t z + ψ 0 ≤ x}) := by
    ext z
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_setOf_eq]
    rcases lt_trichotomy (t z) (y z) with h | h | h
    · simp [h, (not_lt.mpr h.le), h.ne, col_lower hstrict hψ h]
    · simp [h, columnMap]
    · simp [h, (not_lt.mpr h.le), h.ne', col_upper hstrict hψ h]
  rw [he]
  exact (((measurableSet_lt hy ht).inter (measurableSet_le ht hs)).union
    ((measurableSet_lt ht hy).inter (measurableSet_le ht hp'))).union
    ((measurableSet_eq_fun ht hy).inter (measurableSet_le (ht.add measurable_const) measurable_const))

include hstrict hψ hp in
theorem column_preimage_Ioc (y a b : ℝ) :
    (columnMap ψ y ⁻¹' Ioc a b) \ {y} =
      Ioc (Pf f a y) (Pf f b y) ∪ Ioc (Sf f a y) (Sf f b y) := by
  ext t
  simp only [mem_diff, mem_singleton_iff, mem_preimage, mem_Ioc, mem_union]
  have hP := col_P_lt hstrict hψ hp b y
  have hS := col_S_gt hstrict hψ hp a y
  rcases lt_trichotomy t y with h | h | h
  · simp [h.ne, not_lt.mpr (h.trans hS).le, ← not_le, col_lower hstrict hψ h]
  · subst t
    simp [not_le.mpr hP, not_lt.mpr hS.le]
  · simp [h.ne', not_le.mpr (hP.trans h), ← not_le, col_upper hstrict hψ h]

include hstrict hψ hp in
theorem column_measurePreserving (y : ℝ) :
    MeasurePreserving (columnMap ψ y) volume volume := by
  have hm : Measurable (columnMap ψ y) :=
    measurable_columnMap hstrict hψ measurable_const measurable_id
  refine ⟨hm, Eq.symm (Measure.ext_of_Ioc _ _ ?_)⟩
  intro a b hab
  have hd : Disjoint (Ioc (Pf f a y) (Pf f b y)) (Ioc (Sf f a y) (Sf f b y)) := by
    refine Set.disjoint_left.mpr fun t ht ht' => ?_
    exact (ht.2.trans_lt (col_P_lt hstrict hψ hp b y)).asymm
      ((col_S_gt hstrict hψ hp a y).trans ht'.1)
  rw [Measure.map_apply hm measurableSet_Ioc,
    ← measure_diff_null (s := columnMap ψ y ⁻¹' Ioc a b) (measure_singleton y),
    column_preimage_Ioc hstrict hψ hp, measure_union hd measurableSet_Ioc,
    Real.volume_Ioc, Real.volume_Ioc, Real.volume_Ioc,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (col_P_strict hstrict y hab).le)
      (sub_nonneg.mpr (hstrict y hab).le)]
  congr 1
  simp only [Pf, Sf]
  linarith [max_add_min a y, max_add_min b y]

include hstrict hψ hp in
/-- Conservation with the diagonal excluded, even for atomic mixing laws. -/
theorem kernel_lintegral_conserve (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t, ∫⁻ y, if t = y then 0 else g (columnMap ψ y t) ∂ν) = ∫⁻ t, g t := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      if p.1 = p.2 then (0 : ℝ≥0∞) else g (columnMap ψ p.2 p.1)) :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
      (hg.comp (measurable_columnMap hstrict hψ measurable_snd measurable_fst))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have he (y : ℝ) :
      (∫⁻ t, if t = y then 0 else g (columnMap ψ y t)) = ∫⁻ t, g t := by
    refine Eq.trans ?_ ((column_measurePreserving hstrict hψ hp y).lintegral_comp hg)
    apply lintegral_congr_ae
    have hn : ∀ᵐ t : ℝ, t ≠ y := by
      simp [ae_iff]
    filter_upwards [hn] with t ht using if_neg ht
  simp_rw [he]
  simp

end
end Critical.BetaRate

end

section
open MeasureTheory Set
open scoped ENNReal

namespace Critical.BetaRate
open Critical.General Critical.Sharp
noncomputable section

variable {f ψ : ℝ → ℝ}
  (hstrict : ∀ y, StrictMono (fun x => Sf f x y))
  (hψ : ∀ u, 0 < u → Sf f (-(ψ u)) (-u) = 0)
  (hp : ∀ u, 0 < u → 0 < ψ u)
  (ν : Measure ℝ) [IsProbabilityMeasure ν]

def rowValue (ψ E : ℝ → ℝ) (t y : ℝ) : ℝ :=
  if t = y then 0 else E (columnMap ψ y t)

omit [IsProbabilityMeasure ν] in
lemma K_eq_row (ψ E : ℝ → ℝ) (t : ℝ) :
    K ψ ν E t = ∫ y, rowValue ψ E t y ∂ν := by
  rw [K, ← integral_indicator (measurableSet_singleton t).compl]
  apply integral_congr_ae
  filter_upwards with y
  rcases lt_trichotomy y t with h | h | h
  · simp [rowValue, columnMap, oddThreshold, h, h.ne, h.ne', sub_neg.mpr h, sub_eq_add_neg]
  · simp [h, rowValue]
  · simp [rowValue, columnMap, oddThreshold, h.ne, h.ne', not_lt.mpr h.le,
      not_lt.mpr (sub_nonneg.mpr h.le), (sub_pos.mpr h).ne']

include hstrict hψ in
lemma measurable_rowValue {E : ℝ → ℝ} (hm : Measurable E) :
    Measurable (Function.uncurry (rowValue ψ E)) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
    (hm.comp (measurable_columnMap hstrict hψ measurable_snd measurable_fst))

include hstrict hψ hp in
lemma integrable_rowValue_prod {E : ℝ → ℝ} (hm : Measurable E) (hi : Integrable E) :
    Integrable (Function.uncurry (rowValue ψ E)) (volume.prod ν) := by
  have hr := measurable_rowValue hstrict hψ hm
  refine ⟨hr.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hr.enorm.aemeasurable]
  have he := kernel_lintegral_conserve hstrict hψ hp ν hm.enorm
  simp only [Function.uncurry_apply_pair, rowValue, apply_ite (fun x : ℝ => ‖x‖ₑ), enorm_zero]
  rw [he]
  exact hi.hasFiniteIntegral

include hstrict hψ hp in
lemma K_integrable {E : ℝ → ℝ} (hm : Measurable E) (hi : Integrable E) :
    Integrable (K ψ ν E) := by
  have he : K ψ ν E = fun t => ∫ y, rowValue ψ E t y ∂ν := funext (K_eq_row ν ψ E)
  rw [he]
  exact (integrable_rowValue_prod hstrict hψ hp ν hm hi).integral_prod_left

include hstrict hψ hp in
lemma K_integral {E : ℝ → ℝ} (hm : Measurable E) (hi : Integrable E) :
    (∫ t, K ψ ν E t) = ∫ t, E t := by
  simp_rw [K_eq_row]
  rw [integral_integral_swap (integrable_rowValue_prod hstrict hψ hp ν hm hi)]
  have he (y : ℝ) : (∫ t, rowValue ψ E t y) = ∫ t, E t := by
    have hc := column_measurePreserving hstrict hψ hp y
    calc
      _ = ∫ t, E (columnMap ψ y t) := by
        apply integral_congr_ae
        have hn : ∀ᵐ t : ℝ, t ≠ y := by simp [ae_iff]
        filter_upwards [hn] with t ht using if_neg ht
      _ = ∫ t, E t ∂(volume.map (columnMap ψ y)) :=
        (integral_map hc.measurable.aemeasurable hm.aestronglyMeasurable).symm
      _ = _ := by rw [hc.map_eq]
  simp_rw [he]
  simp

private lemma row_bound {E : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |E t| ≤ M) (ψ : ℝ → ℝ)
    (t y : ℝ) : ‖rowValue ψ E t y‖ ≤ M := by
  rw [Real.norm_eq_abs, rowValue]
  split
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hM 0)
  · exact hM _

lemma K_bound {E : ℝ → ℝ} {M : ℝ} (hM : ∀ t, |E t| ≤ M) (ψ : ℝ → ℝ)
    (t : ℝ) : |K ψ ν E t| ≤ M := by
  rw [K_eq_row, ← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := ν)
    (Filter.Eventually.of_forall (row_bound hM ψ t))

private lemma energy_sq_int {μ : Measure ℝ} {g : ℝ → ℝ} {M : ℝ}
    (hi : Integrable g μ) (hb : ∀ x, |g x| ≤ M) :
    Integrable (fun x => g x ^ 2) μ := by
  simp only [sq]
  exact hi.bdd_mul hi.aestronglyMeasurable ⟨M, by simpa only [Real.norm_eq_abs] using hb⟩

/-- Row variance, with zero assigned to the omitted atom. -/
def varianceRow (ψ : ℝ → ℝ) (ν : Measure ℝ) (E : ℝ → ℝ) (t : ℝ) : ℝ :=
  K ψ ν (fun x => E x ^ 2) t - K ψ ν E t ^ 2

def dissipation (ψ : ℝ → ℝ) (ν : Measure ℝ) (E : ℝ → ℝ) : ℝ :=
  ∫ t, varianceRow ψ ν E t

include hstrict hψ in
lemma varianceRow_nonneg {E : ℝ → ℝ} {M : ℝ} (hm : Measurable E) (hM : ∀ t, |E t| ≤ M)
    (t : ℝ) : 0 ≤ varianceRow ψ ν E t := by
  let X := rowValue ψ E t
  let m := ∫ y, X y ∂ν
  have hx : Measurable X :=
    (measurable_rowValue hstrict hψ hm).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable X ν :=
    (integrable_const M).mono' hx.aestronglyMeasurable
      (Filter.Eventually.of_forall (row_bound hM ψ t))
  have hi2 := energy_sq_int hi (M := M) (by
    intro y
    exact (Real.norm_eq_abs _).symm.le.trans (row_bound hM ψ t y))
  have he : rowValue ψ (fun x => E x ^ 2) t = fun y => X y ^ 2 := by
    funext y
    by_cases h : t = y <;> simp [X, rowValue, h]
  have hv := integral_mono ((hi.const_mul (2*m)).sub (integrable_const (m^2))) hi2
    (by intro y; dsimp; nlinarith [sq_nonneg (X y - m)])
  simp only [Pi.sub_apply] at hv
  rw [integral_sub (hi.const_mul (2*m)) (integrable_const (m^2)),
    integral_const_mul, integral_const] at hv
  simp [Measure.real] at hv
  rw [varianceRow, K_eq_row, K_eq_row, he]
  change 0 ≤ (∫ y, X y ^ 2 ∂ν) - m ^ 2
  change 2*m*m ≤ _ at hv
  linarith

include hstrict hψ hp in
lemma varianceRow_integrable {E : ℝ → ℝ} {M : ℝ}
    (hm : Measurable E) (hi : Integrable E) (hM : ∀ t, |E t| ≤ M) :
    Integrable (varianceRow ψ ν E) :=
  (K_integrable hstrict hψ hp ν (hm.pow_const 2) (energy_sq_int hi hM)).sub
    (energy_sq_int (K_integrable hstrict hψ hp ν hm hi) (K_bound ν hM ψ))

include hstrict hψ in
lemma dissipation_nonneg {E : ℝ → ℝ} {M : ℝ} (hm : Measurable E)
    (hM : ∀ t, |E t| ≤ M) : 0 ≤ dissipation ψ ν E :=
  integral_nonneg (varianceRow_nonneg hstrict hψ ν hm hM)

include hstrict hψ hp in
lemma K_energy_identity {E : ℝ → ℝ} {M : ℝ}
    (hm : Measurable E) (hi : Integrable E) (hM : ∀ t, |E t| ≤ M) :
    (∫ t, K ψ ν E t ^ 2) = (∫ t, E t ^ 2) - dissipation ψ ν E := by
  unfold dissipation varianceRow
  rw [integral_sub (K_integrable hstrict hψ hp ν (hm.pow_const 2) (energy_sq_int hi hM))
      (energy_sq_int (K_integrable hstrict hψ hp ν hm hi) (K_bound ν hM ψ)),
    K_integral hstrict hψ hp ν (hm.pow_const 2) (energy_sq_int hi hM)]
  ring

private lemma perturbed_square_le {x r M R : ℝ} (hx : |x| ≤ M) (hr : |r| ≤ R) :
    (x + r)^2 ≤ x^2 + (2*M + R) * |r| := by
  have hc : x*r ≤ M*|r| := by
    calc
      _ ≤ |x*r| := le_abs_self _
      _ = |x| * |r| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hs : r^2 ≤ R*|r| := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  linarith

include hstrict hψ hp in
/-- Both sides of the energy comparison are genuine finite integrals.
The defect bound and the recursion need only hold almost everywhere. -/
theorem energy_integrable {E ρ E' : ℝ → ℝ} {M R : ℝ}
    (hm : Measurable E) (hi : Integrable E) (hM : ∀ t, |E t| ≤ M)
    (hρ : Integrable ρ) (hR : ∀ᵐ t, |ρ t| ≤ R)
    (hrec : ∀ᵐ t, E' t = K ψ ν E t + ρ t) :
    Integrable E' ∧ Integrable (fun t => E' t ^ 2) ∧
      Integrable (fun t => E t ^ 2) ∧ Integrable (fun t => ρ t ^ 2) ∧
      Integrable (fun t => K ψ ν E t * ρ t) ∧
      Integrable (K ψ ν (fun t => E t ^ 2)) ∧
      Integrable (fun t => K ψ ν E t ^ 2) ∧ Integrable (varianceRow ψ ν E) := by
  have hk := K_integrable hstrict hψ hp ν hm hi
  have hk2 := energy_sq_int hk (K_bound ν hM ψ)
  have he : Integrable E' := (hk.add hρ).congr (Filter.EventuallyEq.symm hrec)
  refine ⟨he, ?_, energy_sq_int hi hM, ?_, ?_,
    K_integrable hstrict hψ hp ν (hm.pow_const 2) (energy_sq_int hi hM), hk2,
    varianceRow_integrable hstrict hψ hp ν hm hi hM⟩
  · refine (hk2.add (hρ.abs.const_mul (2*M+R))).mono'
      (he.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hR, hrec] with t ht heq
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), heq]
    exact perturbed_square_le (K_bound ν hM ψ t) ht
  · refine (hρ.abs.const_mul R).mono' (hρ.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hR] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  · exact hρ.bdd_mul hk.aestronglyMeasurable
      ⟨M, fun t => by simpa using K_bound ν hM ψ t⟩

include hstrict hψ hp in
/-- Sharp defect bookkeeping before imposing a scale. -/
theorem energy_bound {E ρ E' : ℝ → ℝ} {M R B : ℝ}
    (hm : Measurable E) (hi : Integrable E) (hM : ∀ t, |E t| ≤ M)
    (hρ : Integrable ρ) (hR : ∀ᵐ t, |ρ t| ≤ R) (hB : (∫ t, |ρ t|) ≤ B)
    (hrec : ∀ᵐ t, E' t = K ψ ν E t + ρ t) :
    (∫ t, E' t ^ 2) ≤ (∫ t, E t ^ 2) - dissipation ψ ν E + (2*M + R)*B := by
  obtain ⟨_, he2, _, _, _, _, hk2, _⟩ :=
    energy_integrable hstrict hψ hp ν hm hi hM hρ hR hrec
  have hR0 : 0 ≤ R := by
    obtain ⟨t, ht⟩ := hR.exists
    exact (abs_nonneg _).trans ht
  have hM0 := (abs_nonneg _).trans (hM 0)
  calc
    _ ≤ ∫ t, K ψ ν E t ^ 2 + (2*M+R)*|ρ t| := by
      apply integral_mono_ae he2 (hk2.add (hρ.abs.const_mul (2*M+R)))
      filter_upwards [hR, hrec] with t ht heq
      rw [heq]
      exact perturbed_square_le (K_bound ν hM ψ t) ht
    _ = (∫ t, E t ^ 2) - dissipation ψ ν E + (2*M+R)*(∫ t, |ρ t|) := by
      rw [integral_add hk2 (hρ.abs.const_mul (2*M+R)), integral_const_mul,
        K_energy_identity hstrict hψ hp ν hm hi hM]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hB (by linarith))

include hstrict hψ hp in
/-- Section 6, (energy), with explicit uniform constant 2C + C². -/
theorem energy {E ρ E' : ℝ → ℝ} {M C a : ℝ}
    (hm : Measurable E) (hi : Integrable E) (hM : ∀ t, |E t| ≤ M)
    (hρ : Integrable ρ) (hC : 0 ≤ C) (ha : 0 < a)
    (hR : ∀ᵐ t, |ρ t| ≤ C * a ^ (-4 : ℤ))
    (hB : (∫ t, |ρ t|) ≤ C * a ^ (-4 : ℤ))
    (hrec : ∀ᵐ t, E' t = K ψ ν E t + ρ t) :
    (∫ t, E' t ^ 2) ≤ (∫ t, E t ^ 2) - dissipation ψ ν E +
      (2*C+C^2) * (a ^ (-4 : ℤ) * M + a ^ (-8 : ℤ)) := by
  refine (energy_bound hstrict hψ hp ν hm hi hM hρ hR hB hrec).trans ?_
  have hM0 := (abs_nonneg _).trans (hM 0)
  rw [show (-8 : ℤ) = -4 + -4 by decide, zpow_add₀ ha.ne']
  have h1 : 0 ≤ C^2 * a ^ (-4 : ℤ) * M := by positivity
  have h2 : 0 ≤ 2*C * a ^ (-4 : ℤ) * a ^ (-4 : ℤ) := by positivity
  linarith

end
end Critical.BetaRate

end

section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Critical.BetaRate
open Critical.General Critical.Sharp
noncomputable section

variable {f ψ E : ℝ → ℝ} {t a M : ℝ}

/-- Compare outer volumes via interval covers, without differentiating the threshold. -/
private lemma volume_expand {J : Set ℝ} {g : ℝ → ℝ} {k : ℝ}
    (hk : 0 < k) (hg : ∀ x ∈ J, ∀ y ∈ J, k * |x-y| ≤ |g x-g y|)
    {S T : Set ℝ} (hs : S ⊆ J) (ht : MapsTo g S T) :
    ENNReal.ofReal k * volume S ≤ volume T := by
  rw [Real.volume_val T, StieltjesFunction.measure]
  change _ ≤ StieltjesFunction.id.outer T
  rw [StieltjesFunction.outer, OuterMeasure.ofFunction_apply]
  refine le_iInf fun V => le_iInf fun hV => ?_
  let W := fun i : ℕ => S ∩ g ⁻¹' V i
  have hW : S ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hV (ht hx))
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  refine (mul_le_mul_of_nonneg_left ((measure_mono (μ := volume) hW).trans (measure_iUnion_le W)) (zero_le _)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [StieltjesFunction.length]
  refine le_iInf fun l => le_iInf fun r => le_iInf fun hlr => ?_
  rw [ENNReal.mul_le_iff_le_inv (by positivity) ENNReal.ofReal_ne_top]
  refine (Real.volume_le_diam _).trans (EMetric.diam_le ?_)
  intro x hx y hy
  rw [← ENNReal.mul_le_iff_le_inv (by positivity) ENNReal.ofReal_ne_top,
    edist_dist, Real.dist_eq, ← ENNReal.ofReal_mul hk.le]
  have hx' : g x ∈ Ioc l r := hlr hx.2
  have hy' : g y ∈ Ioc l r := hlr hy.2
  apply ENNReal.ofReal_le_ofReal
  refine (hg x (hs hx.1) y (hs hy.1)).trans ?_
  simp only [StieltjesFunction.id_apply, id_eq]
  exact abs_le.mpr ⟨by linarith [hx'.1, hy'.2], by linarith [hy'.1, hx'.2]⟩

private lemma beta_mass_lower (μ : Measure ℝ) {S : Set ℝ} (hs : MeasurableSet S)
    {d : ℝ} :
    (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal d * volume (S ∩ {y | d ≤ density a y})) ≤
      halfSum μ (betaLaw a) S := by
  have hm : Measurable (density a) := by unfold density; fun_prop
  have hj : MeasurableSet (S ∩ {y | d ≤ density a y}) := hs.inter (measurableSet_le measurable_const hm)
  rw [halfSum, Measure.smul_apply, smul_eq_mul, Measure.add_apply]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le _)
  refine le_trans ?_ (le_add_self)
  refine le_trans ?_ (measure_mono (inter_subset_left (t := {y | d ≤ density a y})))
  rw [betaLaw, withDensity_apply _ hj, ← setLIntegral_const]
  exact setLIntegral_mono hm.ennreal_ofReal (fun y hy => ENNReal.ofReal_le_ofReal hy.2)


private lemma dom_map (μ : Measure ℝ) {X g : ℝ → ℝ} {J : Set ℝ} {d k : ℝ}
    (hm : Measurable E) (hX : Measurable X) (hd : 0 ≤ d) (hk : 0 < k)
    (hg : ∀ x ∈ J, ∀ y ∈ J, k * |x-y| ≤ |g x-g y|)
    (hi : ∀ x ∈ J, X (g x) = E x) (hb : ∀ x ∈ J, d ≤ density a (g x)) :
    ENNReal.ofReal (d*k/2) • (volume.restrict J).map E ≤ (halfSum μ (betaLaw a)).map X := by
  apply Measure.le_iff.mpr
  intro S hs
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm hs,
    Measure.restrict_apply (hm hs), Measure.map_apply hX hs]
  refine le_trans ?_ (beta_mass_lower (a := a) μ (hX hs) (d := d))
  have ht : MapsTo g (E ⁻¹' S ∩ J) (X ⁻¹' S ∩ {y | d ≤ density a y}) := by
    intro x hx
    exact ⟨show X (g x) ∈ S by rw [hi x hx.2]; exact hx.1, hb x hx.2⟩
  have hv := volume_expand hk hg inter_subset_right ht
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_mul hd,
    ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm _ (2 : ℝ≥0∞)⁻¹, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (zero_le _)) (zero_le _)

private lemma row_variance_eq (ν : Measure ℝ) [IsProbabilityMeasure ν] (hX : Measurable (rowValue ψ E t))
    (hM : ∀ x, |E x| ≤ M) :
    ∃ z : ℝ, Integrable (fun u => (u-z)^2) (ν.map (rowValue ψ E t)) ∧
      (∫ u, (u-z)^2 ∂(ν.map (rowValue ψ E t))) = varianceRow ψ ν E t := by
  let X := rowValue ψ E t
  let z := ∫ y, X y ∂ν
  have hb (y) : ‖X y‖ ≤ M := by
    rw [Real.norm_eq_abs]
    unfold X rowValue
    split
    · rw [abs_zero]; exact (abs_nonneg _).trans (hM 0)
    · exact hM _
  have hi : Integrable X ν := (integrable_const M).mono' hX.aestronglyMeasurable
    (Eventually.of_forall hb)
  have hi2 : Integrable (fun y => X y ^ 2) ν := by
    simp only [sq]
    exact hi.bdd_mul hi.aestronglyMeasurable ⟨M,hb⟩
  have he : (fun y => (X y - z)^2) = fun y => X y ^ 2 - 2*z*X y + z^2 := by
    funext y; ring
  have hm : Measurable (fun u : ℝ => (u-z)^2) := by fun_prop
  refine ⟨z, (integrable_map_measure hm.aestronglyMeasurable hX.aemeasurable).mpr ?_, ?_⟩
  · change Integrable (fun y => (X y - z)^2) ν
    rw [he]
    exact (hi2.sub (hi.const_mul (2*z))).add (integrable_const _)
  · have he' : rowValue ψ (fun x => E x ^ 2) t = fun y => X y ^ 2 := by
      funext y
      by_cases h : t = y <;> simp [X, rowValue,h]
    rw [integral_map hX.aemeasurable hm.aestronglyMeasurable, varianceRow,
      K_eq_row, K_eq_row, he']
    change (∫ y, (X y - z)^2 ∂ν) = (∫ y, X y ^ 2 ∂ν) - z^2
    have hj : Integrable (fun y => X y ^ 2 - 2*z*X y) ν := hi2.sub (hi.const_mul (2*z))
    rw [he, integral_add hj (integrable_const (z^2)),
      integral_sub hi2 (hi.const_mul (2*z)), integral_const_mul, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    unfold z
    ring

private lemma dom_aux (hf : ThresholdCond f) (hψ : Threshold f ψ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure (betaLaw a)]
    {J : Set ℝ} {g : ℝ → ℝ} {d k : ℝ} (hm : Measurable E) (hM : ∀ x, |E x| ≤ M)
    (hd : 0 ≤ d) (hk : 0 < k)
    (hg : ∀ x ∈ J, ∀ y ∈ J, k * |x-y| ≤ |g x-g y|)
    (hi : ∀ x ∈ J, rowValue ψ E t (g x) = E x) (hb : ∀ x ∈ J, d ≤ density a (g x)) :
    ∃ z : ℝ, d*k/2 * (∫ x in J, (E x-z)^2) ≤ varianceRow ψ (halfSum μ (betaLaw a)) E t := by
  let ν := halfSum μ (betaLaw a)
  letI : IsProbabilityMeasure ν := halfSum_prob _ _
  have hx : Measurable (rowValue ψ E t) :=
    (measurable_rowValue hf.strict hψ.root hm).comp (measurable_const.prodMk measurable_id)
  obtain ⟨z,hz,he⟩ := row_variance_eq ν hx hM
  refine ⟨z, ?_⟩
  have hv := integral_mono_measure (dom_map μ hm hx hd hk hg hi hb)
    (Eventually.of_forall (fun u => sq_nonneg (u-z))) hz
  have hzm : Measurable (fun u : ℝ => (u-z)^2) := by fun_prop
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_map hm.aemeasurable hzm.aestronglyMeasurable] at hv
  exact hv.trans_eq he

private lemma dom_density {m u : ℝ} (ha : 0 < a) (ht : t ∈ Icc (-a) 0)
    (hm : 0 < m) (hm' : m ≤ 1) (hu : m ≤ u) (hu' : 2*u ≤ a) :
    m/4 * (1+a+t) / a^2 ≤ density a (t+u) := by
  have hl : m*(1+a+t) ≤ a + (t+u) := by
    nlinarith [ht.1, mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ a+t by linarith [ht.1])]
  have hr : a ≤ 2*(a-(t+u)) := by linarith [ht.2]
  have h0 : 0 ≤ m*(1+a+t) := mul_nonneg hm.le (by linarith [ht.1])
  have hh := mul_le_mul hl hr ha.le (h0.trans hl)
  have hc : m*(1+a+t)*a ≤ 3 * max (a^2-(t+u)^2) 0 := by
    nlinarith [le_max_left (a^2-(t+u)^2) 0, le_max_right (a^2-(t+u)^2) 0]
  unfold density
  rw [show m / 4 * (1 + a + t) / a ^ 2 = m*(1+a+t)*a / (4*a^3) by
    field_simp; ring]
  exact div_le_div_of_nonneg_right hc (by positivity)

private lemma dom_offsets (hf : ThresholdCond f) (hψ : Threshold f ψ)
    (ha : 2 * ψ 1 ≤ a) {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 4) :
    min 1 (ψ 4) ≤ ψ s ∧ 2 * ψ s ≤ a := by
  have hs' : s ∈ Ioi (0 : ℝ) := by exact lt_of_lt_of_le zero_lt_one hs.1
  have h := (hψ.anti hf).antitoneOn
  exact ⟨(min_le_right _ _).trans (h hs' (by norm_num) hs.2),
    by linarith [h (show (1 : ℝ) ∈ Ioi 0 by norm_num) hs' hs.1]⟩

private lemma dom_left (hf : ThresholdCond f) (hψ : Threshold f ψ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure (betaLaw a)]
    (hm : Measurable E) (hM : ∀ x, |E x| ≤ M) (ha : 0 < a) (ha' : 2 * ψ 1 ≤ a)
    {k : ℝ} (hk : 0 < k)
    (hl : ∀ u ∈ Ioc (0 : ℝ) 4, ∀ v ∈ Ioc (0 : ℝ) 4, k * |u-v| ≤ |ψ u-ψ v|)
    (ht : t ∈ Icc (-a) 0) :
    ∃ z : ℝ, (min 1 (ψ 4)*k/8)*(1+a-|t|)/a^2 *
      (∫ x in Ioc (t+1) (t+4), (E x-z)^2) ≤ varianceRow ψ (halfSum μ (betaLaw a)) E t := by
  let m := min 1 (ψ 4)
  have hm0 : 0 < m := lt_min zero_lt_one (hψ.pos _ (by norm_num))
  have he : (min 1 (ψ 4)*k/8)*(1+a-|t|)/a^2 = m/4*(1+a+t)/a^2*k/2 := by
    rw [abs_of_nonpos ht.2]; unfold m; ring
  rw [he]
  have hs (x : ℝ) (hx : x ∈ Ioc (t+1) (t+4)) : x-t ∈ Icc (1 : ℝ) 4 :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hs' (x : ℝ) (hx : x ∈ Ioc (t+1) (t+4)) : x-t ∈ Ioc (0 : ℝ) 4 :=
    ⟨by linarith [hx.1], (hs x hx).2⟩
  refine dom_aux hf hψ μ (g := fun x => t + ψ (x-t)) hm hM ?_ hk ?_ ?_ ?_
  · have : 0 < 1+a+t := by linarith [ht.1]
    positivity
  · intro x hx y hy
    simpa only [sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using
      hl _ (hs' x hx) _ (hs' y hy)
  · intro x hx
    have hp := hψ.pos _ (hs' x hx).1
    have hy : t < t + ψ (x-t) := by linarith
    rw [rowValue, if_neg hy.ne, columnMap, if_neg (not_lt.mpr hy.le),
      add_sub_cancel_left, hψ.inv _ (hs' x hx).1, add_sub_cancel]
  · intro x hx
    obtain ⟨hu,hu'⟩ := dom_offsets hf hψ ha' (hs x hx)
    exact dom_density ha ht hm0 (min_le_left _ _) hu hu'

private lemma dom_right (hf : ThresholdCond f) (hψ : Threshold f ψ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure (betaLaw a)]
    (hm : Measurable E) (hM : ∀ x, |E x| ≤ M) (ha : 0 < a) (ha' : 2 * ψ 1 ≤ a)
    {k : ℝ} (hk : 0 < k)
    (hl : ∀ u ∈ Ioc (0 : ℝ) 4, ∀ v ∈ Ioc (0 : ℝ) 4, k * |u-v| ≤ |ψ u-ψ v|)
    (ht : t ∈ Icc 0 a) :
    ∃ z : ℝ, (min 1 (ψ 4)*k/8)*(1+a-|t|)/a^2 *
      (∫ x in Ioc (t-4) (t-1), (E x-z)^2) ≤ varianceRow ψ (halfSum μ (betaLaw a)) E t := by
  let m := min 1 (ψ 4)
  have hm0 : 0 < m := lt_min zero_lt_one (hψ.pos _ (by norm_num))
  have he : (min 1 (ψ 4)*k/8)*(1+a-|t|)/a^2 = m/4*(1+a+ -t)/a^2*k/2 := by
    rw [abs_of_nonneg ht.1]; unfold m; ring
  rw [he]
  have hs (x : ℝ) (hx : x ∈ Ioc (t-4) (t-1)) : t-x ∈ Icc (1 : ℝ) 4 :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hs' (x : ℝ) (hx : x ∈ Ioc (t-4) (t-1)) : t-x ∈ Ioc (0 : ℝ) 4 :=
    ⟨by linarith [hx.2], (hs x hx).2⟩
  refine dom_aux hf hψ μ (g := fun x => t - ψ (t-x)) hm hM ?_ hk ?_ ?_ ?_
  · have : 0 < 1+a+ -t := by linarith [ht.2]
    positivity
  · intro x hx y hy
    have hl' := hl _ (hs' x hx) _ (hs' y hy)
    rw [sub_sub_sub_cancel_left, abs_sub_comm y x] at hl'
    rw [sub_sub_sub_cancel_left, abs_sub_comm (ψ (t-y)) (ψ (t-x))]
    exact hl'
  · intro x hx
    have hp := hψ.pos _ (hs' x hx).1
    have hy : t - ψ (t-x) < t := by linarith
    rw [rowValue, if_neg hy.ne', columnMap, if_pos hy,
      sub_sub_cancel, hψ.inv _ (hs' x hx).1, sub_sub_cancel]
  · intro x hx
    obtain ⟨hu,hu'⟩ := dom_offsets hf hψ ha' (hs x hx)
    have ht' : -t ∈ Icc (-a) 0 := ⟨neg_le_neg ht.2, neg_nonpos.mpr ht.1⟩
    have hh := dom_density ha ht' hm0 (min_le_left _ _) hu hu'
    rw [show -t + ψ (t-x) = -(t-ψ (t-x)) by ring, density, neg_sq] at hh
    exact hh

/-- Both halves share one constant, independent of the law and the error. -/
theorem osc_row_domination (hf : ThresholdCond f) (hψ : Threshold f ψ)
    (hprob : ∀ {b : ℝ}, 0 < b → IsProbabilityMeasure (betaLaw b)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℝ in atTop,
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ → ℝ), Measurable E →
      (∃ M : ℝ, ∀ x, |E x| ≤ M) →
      (∀ t ∈ Icc (-a) 0, ∃ z : ℝ, c*(1+a-|t|)/a^2 *
        (∫ x in Ioc (t+1) (t+4), (E x-z)^2) ≤ varianceRow ψ (halfSum μ (betaLaw a)) E t) ∧
      (∀ t ∈ Icc 0 a, ∃ z : ℝ, c*(1+a-|t|)/a^2 *
        (∫ x in Ioc (t-4) (t-1), (E x-z)^2) ≤ varianceRow ψ (halfSum μ (betaLaw a)) E t) := by
  obtain ⟨k,hk,hl⟩ := hψ.lower 4 (by norm_num)
  have hm : 0 < min 1 (ψ 4) := lt_min zero_lt_one (hψ.pos _ (by norm_num))
  refine ⟨min 1 (ψ 4)*k/8, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2*ψ 1)] with a ha ha'
  intro μ hμ E hE hb
  obtain ⟨M,hM⟩ := hb
  letI := hprob ha
  exact ⟨fun _ ht => dom_left hf hψ μ hE hM ha ha' hk hl ht,
    fun _ ht => dom_right hf hψ μ hE hM ha ha' hk hl ht⟩

end
end Critical.BetaRate

end

section
open Filter MeasureTheory Set
open scoped ENNReal

namespace Critical.BetaRate
noncomputable section

private lemma osc_const (b z : ℝ) :
    (∫ _ : ℝ in Ioc b (b+1), z) = z := by
  rw [setIntegral_const, Real.volume_real_Ioc, add_sub_cancel_left,
    max_eq_left zero_le_one, one_smul]

private lemma osc_const_int (b d z : ℝ) :
    IntegrableOn (fun _ : ℝ => z) (Ioc b d) := by
  apply integrableOn_const.mpr
  right
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

private lemma osc_partition {F : ℝ → ℝ} (hi : Integrable F) (b : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∫ x in Ioc (b+i) (b+i+1), F x) =
      ∫ x in Ioc b (b+n), F x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← setIntegral_union
      (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi.integrableOn hi.integrableOn,
      Ioc_union_Ioc_eq_Ioc (by simp) (by linarith)]
    push_cast
    rw [add_assoc]

private lemma osc_total {F : ℝ → ℝ} (hi : Integrable F) (hn : ∀ x, 0 ≤ F x)
    (b : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∫ x in Ioc (b+i) (b+i+1), F x) ≤ ∫ x, F x := by
  rw [osc_partition hi]
  exact setIntegral_le_integral hi (Eventually.of_forall hn)

private lemma osc_jensen {E : ℝ → ℝ} (hi : Integrable E)
    (hb : ∃ B : ℝ, ∀ x, |E x| ≤ B) (z b l r : ℝ)
    (sub : Ioc b (b+1) ⊆ Ioc l r) :
    ((∫ x in Ioc b (b+1), E x) - z)^2 ≤ ∫ x in Ioc l r, (E x-z)^2 := by
  obtain ⟨B,hB⟩ := hb
  have hs : IntegrableOn (fun x => (E x-z)^2) (Ioc l r) := by
    have hg : Integrable (fun x => E x-z) (volume.restrict (Ioc l r)) :=
      hi.integrableOn.sub (osc_const_int l r z)
    simp only [sq]
    apply hg.bdd_mul hg.aestronglyMeasurable
    exact ⟨B+|z|, fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (hB x) le_rfl)⟩
  refine le_trans ?_ (setIntegral_mono_set (s := Ioc b (b+1)) hs
    (Eventually.of_forall fun x => sq_nonneg (E x-z)) (Eventually.of_forall sub))
  let m := (∫ x in Ioc b (b+1), E x) - z
  have hg : Integrable (fun x => E x-z) (volume.restrict (Ioc b (b+1))) :=
    hi.integrableOn.sub (osc_const_int b (b+1) z)
  have h := integral_mono ((hg.const_mul (2*m)).sub (osc_const_int b (b+1) (m^2)))
    (hs.mono_set sub) (fun x => by
      change 2*m*(E x-z)-m^2 ≤ (E x-z)^2
      linarith [sq_nonneg (E x-z-m)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hg.const_mul (2*m)) (osc_const_int b (b+1) (m^2)),
    integral_const_mul, integral_sub hi.integrableOn (osc_const_int b (b+1) z),
    osc_const, osc_const] at h
  unfold m at h
  linarith

private def oscAvg (E : ℝ → ℝ) (a : ℝ) (i : ℕ) : ℝ :=
  ∫ x in Ioc (-a+2+i) (-a+2+i+1), E x

private lemma osc_edge {E V : ℝ → ℝ} {c a : ℝ} (hc : 0 < c) (ha : 10 ≤ a)
    (hi : Integrable E) (hb : ∃ B : ℝ, ∀ x, |E x| ≤ B) (hv : Integrable V)
    (row : ∀ t ∈ Icc (-a) 0, ∃ z : ℝ,
      c*(1+a-|t|)/a^2 * (∫ x in Ioc (t+1) (t+4), (E x-z)^2) ≤ V t)
    (i : ℕ) (hi' : (i : ℝ)+1 ≤ a) :
    ((i : ℝ)+1)*(oscAvg E a (i+1) - oscAvg E a i)^2 ≤
      (4*a^2/c) * (∫ t in Ioc (-a+i) (-a+i+1), V t) := by
  let d := oscAvg E a (i+1) - oscAvg E a i
  have hp : 0 < a := by linarith
  have hpoint : ∀ t ∈ Ioc (-a+i) (-a+i+1), ((i : ℝ)+1)*d^2 ≤ 4*a^2/c * V t := by
    intro t ht
    obtain ⟨ht₁,ht₂⟩ := ht
    have ht0 : t ≤ 0 := by linarith
    obtain ⟨z,hz⟩ := row t ⟨by linarith [Nat.cast_nonneg (α := ℝ) i],ht0⟩
    let Q := ∫ x in Ioc (t+1) (t+4), (E x-z)^2
    have h₁ : (oscAvg E a i-z)^2 ≤ Q := by
      apply osc_jensen hi hb
      rintro x ⟨hx,hy⟩
      exact ⟨by linarith, by linarith⟩
    have h₂ : (oscAvg E a (i+1)-z)^2 ≤ Q := by
      apply osc_jensen hi hb
      rintro x ⟨hx,hy⟩
      push_cast at hx hy
      exact ⟨by linarith, by linarith⟩
    have hd : d^2 ≤ 4*Q := by
      unfold d
      linarith [sq_nonneg (oscAvg E a (i+1) + oscAvg E a i - 2*z)]
    have hQ := (sq_nonneg _).trans h₁
    rw [abs_of_nonpos ht0, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hz
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    change c*(1+a- -t)*Q ≤ V t*a^2 at hz
    have hw : (i : ℝ)+1 ≤ 1+a- -t := by linarith
    linarith only [hz, mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ c*Q),
      mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ ((i : ℝ)+1)*c)]
  have h := setIntegral_mono_on (osc_const_int _ _ _) (hv.integrableOn.const_mul _)
    measurableSet_Ioc hpoint
  rw [osc_const, integral_const_mul] at h
  exact h

private lemma osc_harmonic {a : ℝ} (ha : 10 ≤ a) {n : ℕ} (hn : (n : ℝ) ≤ a) :
    (∑ i ∈ Finset.range n, 1 / ((i : ℝ)+1)) ≤ 4*Real.log a := by
  let L (i : ℕ) := 2*Real.log ((i : ℝ)+1)
  have hp : 0 < a := by linarith
  calc
    _ ≤ ∑ i ∈ Finset.range n, (L (i+1) - L i) := by
      apply Finset.sum_le_sum
      intro i _
      unfold L
      push_cast
      have h := Real.log_le_sub_one_of_pos
        (by positivity : 0 < ((i : ℝ)+1)/(i+1+1))
      rw [Real.log_div (by positivity) (by positivity)] at h
      have h' : 1/((i : ℝ)+1) ≤ 2*(1-((i : ℝ)+1)/(i+1+1)) := by
        field_simp
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) i]
      linarith
    _ = 2*Real.log ((n : ℝ)+1) := by rw [Finset.sum_range_sub]; simp [L]
    _ ≤ _ := by
      have h := Real.log_le_log (by positivity : 0 < (n : ℝ)+1)
        (by nlinarith : (n : ℝ)+1 ≤ a*a)
      rw [Real.log_mul hp.ne' hp.ne'] at h
      linarith

private lemma osc_cs (d : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, d i)^2 ≤
      (∑ i ∈ Finset.range n, 1 / ((i : ℝ)+1)) *
      ∑ i ∈ Finset.range n, ((i : ℝ)+1)*(d i)^2 := by
  let f (i : ℕ) := 1 / Real.sqrt ((i : ℝ)+1)
  let g (i : ℕ) := Real.sqrt ((i : ℝ)+1)*d i
  have fg (i : ℕ) : f i * g i = d i := by unfold f g; field_simp
  have ff (i : ℕ) : f i ^ 2 = 1 / ((i : ℝ)+1) := by
    unfold f
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have gg (i : ℕ) : g i ^ 2 = ((i : ℝ)+1)*(d i)^2 := by
    unfold g
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  simpa only [fg, ff, gg] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) f g

private lemma osc_diff {A : ℕ → ℝ} {V : ℝ → ℝ} {a c : ℝ} (ha : 10 ≤ a)
    (hc : 0 < c) (hv : Integrable V) (hnn : ∀ x, 0 ≤ V x)
    (edge : ∀ i : ℕ, (i : ℝ)+1 ≤ a → ((i : ℝ)+1)*(A (i+1) - A i)^2 ≤
      (4*a^2/c) * (∫ t in Ioc (-a+i) (-a+i+1), V t))
    (n : ℕ) (hn : (n : ℝ) ≤ a) :
    |A n - A 0| ≤ Real.sqrt (16/c)*a*Real.sqrt (Real.log a * ∫ x, V x) := by
  have hp : 0 < a := by linarith
  have hlog := Real.log_nonneg (by linarith : 1 ≤ a)
  have hV : 0 ≤ ∫ x, V x := integral_nonneg hnn
  have hsum : (∑ i ∈ Finset.range n, ((i : ℝ)+1)*(A (i+1) - A i)^2) ≤
      (4*a^2/c) * (∫ x, V x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (osc_total hv hnn (-a) n)
      (by positivity : 0 ≤ 4*a^2/c))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact edge i ((show (i : ℝ)+1 ≤ n by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)).trans hn)
  have h := osc_cs (fun i => A (i+1)-A i) n
  rw [Finset.sum_range_sub] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  refine h.trans ((mul_le_mul (osc_harmonic ha hn) hsum
    (Finset.sum_nonneg fun i _ => by positivity) (by positivity)).trans_eq ?_)
  ring

private lemma osc_small {E : ℝ → ℝ} {a C R : ℝ} (ha : 10 ≤ a) (hi : Integrable E)
    (mass : (∫ x, |E x|) ≤ C)
    (diff : ∀ n : ℕ, (n : ℝ) ≤ a → |oscAvg E a n - oscAvg E a 0| ≤ R) :
    |oscAvg E a 0| ≤ 2*C/a + R := by
  let n := ⌊a⌋₊
  have hp : 0 < a := by linarith
  have hn : (n : ℝ) ≤ a := Nat.floor_le hp.le
  have hsize : a ≤ 2*(n : ℝ) := by
    have h : a < (n : ℝ)+1 := Nat.lt_floor_add_one a
    linarith
  have hsum : (∑ _ ∈ Finset.range n, (|oscAvg E a 0| - R)) ≤ C := by
    refine le_trans ?_ ((osc_total hi.abs (fun x => abs_nonneg (E x)) (-a+2) n).trans mass)
    apply Finset.sum_le_sum
    intro i hi'
    have hh := diff i ((show (i : ℝ) ≤ n by exact_mod_cast (Finset.mem_range.mp hi').le).trans hn)
    rw [abs_sub_comm] at hh
    refine le_trans ?_ abs_integral_le_integral_abs
    change |oscAvg E a 0|-R ≤ |oscAvg E a i|
    linarith [abs_sub_abs_le_abs_sub (oscAvg E a 0) (oscAvg E a i)]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hC := (integral_nonneg (fun x => abs_nonneg (E x))).trans mass
  rw [← sub_le_iff_le_add, le_div_iff₀ hp]
  rcases le_total (|oscAvg E a 0|-R) 0 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hp.le).trans (by positivity)
  · linarith [mul_le_mul_of_nonneg_left hsize h]

private lemma osc_local {E : ℝ → ℝ} {a C : ℝ} (hi : Integrable E)
    (loc : ∀ x y : ℝ, |x-y| ≤ 4 → |E x-E y| ≤ C/a)
    (t : ℝ) (ht : t ∈ Icc (-a) 0) :
    ∃ n : ℕ, (n : ℝ) ≤ a ∧ |E t - oscAvg E a n| ≤ C/a := by
  let n := ⌊t+a⌋₊
  have hn : (n : ℝ) ≤ t+a := Nat.floor_le (by linarith [ht.1])
  have hn' : t+a < (n : ℝ)+1 := Nat.lt_floor_add_one _
  let b := -a+2+n
  refine ⟨n,by linarith [ht.2],?_⟩
  have h : ∀ x ∈ Ioc b (b+1), |E t-E x| ≤ C/a := by
    rintro x ⟨hx,hy⟩
    apply loc
    unfold b at hx hy
    rw [abs_le]
    constructor <;> linarith
  have hi' : IntegrableOn (fun x => E t-E x) (Ioc b (b+1)) :=
    (osc_const_int b (b+1) (E t)).sub hi.integrableOn
  have h' := setIntegral_mono_on hi'.abs (osc_const_int b (b+1) (C/a)) measurableSet_Ioc h
  rw [osc_const] at h'
  have h'' := abs_integral_le_integral_abs.trans h'
  rw [integral_sub (osc_const_int b (b+1) (E t)) hi.integrableOn, osc_const] at h''
  exact h''

/-- Left half of the oscillation bound in §6. The row centers need not
be selected measurably: the two adjacent unit averages are fixed on each row block. -/
theorem osc_left {E V : ℝ → ℝ} {a C c : ℝ} (ha : 10 ≤ a) (hc : 0 < c)
    (hi : Integrable E) (hb : ∃ B : ℝ, ∀ x, |E x| ≤ B)
    (mass : (∫ x, |E x|) ≤ C)
    (loc : ∀ x y : ℝ, |x-y| ≤ 4 → |E x-E y| ≤ C/a)
    (hv : Integrable V) (hnn : ∀ x, 0 ≤ V x)
    (row : ∀ t ∈ Icc (-a) 0, ∃ z : ℝ,
      c*(1+a-|t|)/a^2 * (∫ x in Ioc (t+1) (t+4), (E x-z)^2) ≤ V t) :
    ∀ t ∈ Icc (-a) 0, |E t| ≤ 3*C/a +
      2*Real.sqrt (16/c)*a*Real.sqrt (Real.log a * ∫ x, V x) := by
  have diff := osc_diff ha hc hv hnn (osc_edge hc ha hi hb hv row)
  have hsmall := osc_small ha hi mass diff
  intro t ht
  obtain ⟨n,hn,htn⟩ := osc_local hi loc t ht
  have h₁ := abs_sub_abs_le_abs_sub (E t) (oscAvg E a n)
  have h₂ := abs_sub_abs_le_abs_sub (oscAvg E a n) (oscAvg E a 0)
  rw [show 3*C/a = C/a + 2*C/a by ring]
  linarith only [h₁,h₂,htn,hsmall,diff n hn]

/-- A common constant, uniform in the scale and both functions. -/
theorem osc_left_uniform (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : ℝ), 10 ≤ a → ∀ E V : ℝ → ℝ,
      Integrable E → (∃ B : ℝ, ∀ x, |E x| ≤ B) → (∫ x, |E x|) ≤ C →
      (∀ x y : ℝ, |x-y| ≤ 4 → |E x-E y| ≤ C/a) →
      Integrable V → (∀ x, 0 ≤ V x) →
      (∀ t ∈ Icc (-a) 0, ∃ z : ℝ,
        c*(1+a-|t|)/a^2 * (∫ x in Ioc (t+1) (t+4), (E x-z)^2) ≤ V t) →
      ∀ t ∈ Icc (-a) 0, |E t| ≤ K/a + K*a*Real.sqrt (Real.log a * ∫ x, V x) := by
  refine ⟨max (3*C) (2*Real.sqrt (16/c)), lt_max_of_lt_right (by positivity), ?_⟩
  intro a ha E V hi hb mass loc hv hnn row t ht
  have hp : 0 ≤ a := by linarith
  refine (osc_left ha hc hi hb mass loc hv hnn row t ht).trans (add_le_add
    (div_le_div_of_nonneg_right (le_max_left _ _) hp) ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hp) (Real.sqrt_nonneg _)

end
end Critical.BetaRate

namespace Critical.BetaRate
noncomputable section

/-- Reflection of the left estimate. Interval integrals handle the change
of half-open endpoints under negation without any regularity of E. -/
theorem osc_right {E V : ℝ → ℝ} {a C c : ℝ} (ha : 10 ≤ a) (hc : 0 < c)
    (hi : Integrable E) (hb : ∃ B : ℝ, ∀ x, |E x| ≤ B)
    (mass : (∫ x, |E x|) ≤ C)
    (loc : ∀ x y : ℝ, |x-y| ≤ 4 → |E x-E y| ≤ C/a)
    (hv : Integrable V) (hnn : ∀ x, 0 ≤ V x)
    (row : ∀ t ∈ Icc 0 a, ∃ z : ℝ,
      c*(1+a-|t|)/a^2 * (∫ x in Ioc (t-4) (t-1), (E x-z)^2) ≤ V t) :
    ∀ t ∈ Icc 0 a, |E t| ≤ 3*C/a +
      2*Real.sqrt (16/c)*a*Real.sqrt (Real.log a * ∫ x, V x) := by
  have hneg : MeasurePreserving (fun x : ℝ => -x) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    simpa using Real.map_volume_mul_left (show (-1 : ℝ) ≠ 0 by norm_num)
  have reflect (f : ℝ → ℝ) : (∫ x, f (-x)) = ∫ x, f x :=
    hneg.integral_comp (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding f
  have rows : ∀ s ∈ Icc (-a) 0, ∃ z : ℝ,
      c*(1+a-|s|)/a^2 * (∫ x in Ioc (s+1) (s+4), (E (-x)-z)^2) ≤ V (-s) := by
    intro s hs
    obtain ⟨z,hz⟩ := row (-s) ⟨neg_nonneg.mpr hs.2, neg_le.mp hs.1⟩
    refine ⟨z, ?_⟩
    have h := intervalIntegral.integral_comp_neg (a := s+1) (b := s+4)
      (fun x => (E x-z)^2)
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      show -(s+4) = -s-4 by ring, show -(s+1) = -s-1 by ring] at h
    rw [abs_neg] at hz
    rw [h]
    exact hz
  obtain ⟨B,hB⟩ := hb
  have hloc (x y : ℝ) (h : |x-y| ≤ 4) : |E (-x)-E (-y)| ≤ C/a := by
    apply loc
    rwa [show -x - -y = -(x-y) by ring, abs_neg]
  intro t ht
  have h := osc_left (E := fun x => E (-x)) (V := fun x => V (-x)) ha hc
    ((hneg.integrable_comp hi.aestronglyMeasurable).mpr hi) ⟨B,fun x => hB (-x)⟩
    ((reflect (fun x => |E x|)).trans_le mass) hloc
    ((hneg.integrable_comp hv.aestronglyMeasurable).mpr hv) (fun x => hnn (-x))
    rows (-t) ⟨neg_le_neg ht.2, neg_nonpos.mpr ht.1⟩
  simpa only [neg_neg, reflect V] using h

/-- A single constant for the two row bounds of osc_row_domination. -/
theorem osc_both_uniform (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : ℝ), 10 ≤ a → ∀ E V : ℝ → ℝ,
      Integrable E → (∃ B : ℝ, ∀ x, |E x| ≤ B) → (∫ x, |E x|) ≤ C →
      (∀ x y : ℝ, |x-y| ≤ 4 → |E x-E y| ≤ C/a) →
      Integrable V → (∀ x, 0 ≤ V x) →
      ((∀ t ∈ Icc (-a) 0, ∃ z : ℝ,
        c*(1+a-|t|)/a^2 * (∫ x in Ioc (t+1) (t+4), (E x-z)^2) ≤ V t) ∧
       (∀ t ∈ Icc 0 a, ∃ z : ℝ,
        c*(1+a-|t|)/a^2 * (∫ x in Ioc (t-4) (t-1), (E x-z)^2) ≤ V t)) →
      ∀ t ∈ Icc (-a) a, |E t| ≤ K/a + K*a*Real.sqrt (Real.log a * ∫ x, V x) := by
  refine ⟨max (3*C) (2*Real.sqrt (16/c)), lt_max_of_lt_right (by positivity), ?_⟩
  intro a ha E V hi hb mass loc hv hnn rows t ht
  have h : |E t| ≤ 3*C/a + 2*Real.sqrt (16/c)*a*Real.sqrt (Real.log a * ∫ x, V x) := by
    rcases le_total t 0 with h|h
    · exact osc_left ha hc hi hb mass loc hv hnn rows.1 t ⟨ht.1,h⟩
    · exact osc_right ha hc hi hb mass loc hv hnn rows.2 t ⟨h,ht.2⟩
  have hp : 0 ≤ a := by linarith
  exact h.trans (add_le_add (div_le_div_of_nonneg_right (le_max_left _ _) hp)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hp) (Real.sqrt_nonneg _)))

end
end Critical.BetaRate

end

section
open Filter Asymptotics
open scoped Topology

namespace Critical.BetaRate
noncomputable section

private lemma telescope_le {f : ℕ → ℝ} {N n : ℕ} {d : ℝ} (h : N ≤ n)
    (step : ∀ j, N ≤ j → j < n → f (j+1) ≤ f j + d) :
    f n ≤ f N + ((n : ℝ) - N) * d := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hi := ih (fun j hj hjn => step j hj (by omega))
    push_cast
    linarith [step n hn (by omega)]

private lemma block_growth {a M : ℕ → ℝ} {c C A : ℝ} {N n : ℕ}
    (hc : 0 < c) (hC : 0 ≤ C) (ha : 1 ≤ A) (cube : A^3 = c*N)
    (hn : n ≤ 3*N) (low : ∀ j, N ≤ j → A ≤ a j)
    (step : ∀ j, N ≤ j → M (j+1) ≤ M j + C / a j ^ 4)
    {i k : ℕ} (hi : N ≤ i) (hik : i ≤ k) (hk : k ≤ n) :
    A * M k ≤ A * M i + 3*C/c := by
  have hp : 0 < A := by linarith
  have hs : M k ≤ M i + ((k : ℝ) - i) * (C / A^4) := by
    apply telescope_le hik
    intro j hj _
    exact (step j (hi.trans hj)).trans (add_le_add_left
      (div_le_div_of_nonneg_left hC (by positivity)
        (pow_le_pow_left₀ hp.le (low j (hi.trans hj)) 4)) _)
  have hkn : (k : ℝ) - i ≤ 3 * N := by
    have h : (k : ℝ) ≤ 3 * N := by exact_mod_cast hk.trans hn
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have eq : A * (3 * N * (C / A^4)) = 3*C/c := by
    field_simp
    linear_combination -3*A*C * cube
  linarith [mul_le_mul_of_nonneg_left hs hp.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkn
      (by positivity : 0 ≤ C / A^4)) hp.le]

private lemma scaled_error {A a M X : ℝ} (ha : 1 ≤ A) (hle : A ≤ a)
    (hm : 0 ≤ M) (hx : A*M ≤ 2*X) (hX : 1 ≤ X) :
    A^4 * (M/a^4 + 1/a^8) ≤ 3*X := by
  have hp : 0 < A := by linarith
  have hp' : 0 < a := hp.trans_le hle
  have h4 := pow_le_pow_left₀ hp.le hle 4
  have h8 : A^4 ≤ a^8 := by
    rw [show 8 = 4 + 4 from rfl, pow_add]
    exact h4.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (ha.trans hle)))
  have h₁ : A^4 * (M/a^4) ≤ M := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right h4 hm
  have h₂ : A^4 * (1/a^8) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    simpa using h8
  rw [mul_add]
  linarith [le_mul_of_one_le_left hm ha]

/-- A term below the block energy budget, obtained by telescoping against
the contrary lower bound on every dissipation. -/
private lemma block_good {a M D E : ℕ → ℝ} {c C A X : ℝ} {N n : ℕ}
    (hc : 0 < c) (hC : 0 ≤ C) (ha : 1 ≤ A) (cube : A^3 = c*N)
    (hn : 2*N ≤ n) (hN : 0 < N) (low : ∀ j, N ≤ j → A ≤ a j)
    (hm : ∀ j, 0 ≤ M j) (he : 0 ≤ E n) (hi : E N ≤ C * M N)
    (hX : 1 ≤ X) (hx : A * M N ≤ X)
    (bound : ∀ j, N ≤ j → j ≤ n → A*M j ≤ 2*X)
    (step : ∀ j, N ≤ j → E (j+1) ≤ E j - D j + C*(M j/a j^4 + 1/a j^8)) :
    ∃ j, N ≤ j ∧ j < n ∧ A^4 * D j ≤ (c*C+3*C+1)*X := by
  by_contra! hbad
  have hp : 0 < A := by linarith
  have hs : ∀ j, N ≤ j → j < n →
      A^4 * E (j+1) ≤ A^4 * E j + -((c*C+1)*X) := by
    intro j hj hjn
    have herr := scaled_error ha (low j hj) (hm j) (bound j hj hjn.le) hX
    linarith only [hbad j hj hjn, mul_le_mul_of_nonneg_left herr hC,
      mul_le_mul_of_nonneg_left (step j hj) (by positivity : 0 ≤ A^4)]
  have ht := telescope_le (f := fun j => A^4 * E j) (show N ≤ n by omega) hs
  dsimp only at ht
  have hstart : A^4 * E N ≤ N * (c*C*X) := by
    calc
      _ = A^3 * (A * E N) := by ring
      _ ≤ A^3 * (C*X) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [mul_le_mul_of_nonneg_left hi hp.le, mul_le_mul_of_nonneg_left hx hC]
      _ = _ := by rw [cube]; ring
  have hlen : (N : ℝ) ≤ n - (N : ℝ) := by
    have h : 2 * (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpos : 0 < X := by linarith
  linarith only [ht, hstart, mul_le_mul_of_nonneg_right hlen
    (by positivity : 0 ≤ (c*C+1)*X), show 0 ≤ A^4 * E n by positivity,
    show 0 < (N : ℝ) * X by positivity]

private lemma block_osc {A a C L D M B K : ℝ}
    (ha : 1 ≤ A) (hlo : A ≤ a) (hhi : a ≤ 2*A)
    (hC : 0 ≤ C) (hd : 0 ≤ D) (hl : Real.log a ≤ L) (hl1 : 1 ≤ L)
    (hk : 1 ≤ K) (hb : 64*C^2*B ≤ K)
    (good : A^4 * D ≤ B*(K*L))
    (osc : M ≤ C/a + C*a*Real.sqrt (Real.log a * D)) :
    A*M ≤ C + K*L/4 := by
  have hp : 0 < A := by linarith
  have hp' := hp.trans_le hlo
  have hlog := Real.log_nonneg (ha.trans hlo)
  have hl0 : 0 < L := by linarith
  have hk0 : 0 < K := by linarith
  have hmain : 2*C*A^2*Real.sqrt (Real.log a * D) ≤ K*L/4 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hd)
      (by positivity : 0 ≤ (2*C*A^2)^2)
    have h₂ := mul_le_mul_of_nonneg_left good (by positivity : 0 ≤ 4*C^2*L)
    have h₃ := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ K*L^2)
    linarith only [h₁,h₂,h₃]
  have hconst : A * (C/a) ≤ C := by
    rw [← mul_div_assoc, div_le_iff₀ hp']
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hlo hC
  linarith only [hconst, hmain, mul_le_mul_of_nonneg_left osc hp.le,
    mul_le_mul_of_nonneg_left hhi
      (by positivity : 0 ≤ A*C*Real.sqrt (Real.log a * D))]

private lemma dyadic_induction {a M D E : ℕ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (cube : ∀ n, a n ^ 3 = c*n) (mono : Monotone a)
    (hm : ∀ j, 0 ≤ M j) (hd : ∀ j, 0 ≤ D j) (he : ∀ j, 0 ≤ E j)
    {m : ℕ} (hm0 : 0 < m)
    (hyp : ∀ j, m ≤ j → 1 ≤ a j ∧ 1 ≤ Real.log (a j) ∧ E j ≤ C*M j ∧
      M (j+1) ≤ M j + C/a j^4 ∧
      E (j+1) ≤ E j - D j + C*(M j/a j^4 + 1/a j^8) ∧
      M j ≤ C/a j + C*a j*Real.sqrt (Real.log (a j)*D j)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n, m ≤ n → a n*M n ≤ K*Real.log (a n) := by
  obtain ⟨R,hR⟩ := ((Set.finite_Iic (2*m)).image (fun j => a j*M j)).bddAbove
  let K := max (max R 1) (max (4*(C+3*C/c)) (64*C^2*(c*C+3*C+1)))
  have hK : 1 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hKb : 4*(C+3*C/c) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKc : 64*C^2*(c*C+3*C+1) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hK,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hmn
    let L := Real.log (a n)
    have hl : 1 ≤ L := (hyp n hmn).2.1
    have hkl : K ≤ K*L := le_mul_of_one_le_right hK0 hl
    by_cases hsmall : n ≤ 2*m
    · have hr : a n*M n ≤ R := hR ⟨n, hsmall, rfl⟩
      exact hr.trans (((le_max_left _ _).trans (le_max_left _ _)).trans hkl)
    let N := n/2
    have hmN : m ≤ N := by unfold N; omega
    have hN := hm0.trans_le hmN
    have hNn : N < n := by unfold N; omega
    have hn : n ≤ 3*N := by unfold N; omega
    have h2 : 2*N ≤ n := by unfold N; omega
    have ha := (hyp N hmN).1
    have hp : 0 < a N := zero_lt_one.trans_le ha
    have hupper : a n ≤ 2*a N := by
      apply le_of_not_gt
      intro h
      have hh := pow_lt_pow_left₀ h (by positivity) (by decide : (3:ℕ) ≠ 0)
      rw [mul_pow, cube, cube] at hh
      have hcast : (n : ℝ) ≤ 3*N := by exact_mod_cast hn
      linarith [mul_le_mul_of_nonneg_left hcast hc.le, show 0 ≤ c*N by positivity]
    have hx : a N*M N ≤ K*L := (ih N hNn hmN).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log hp (mono hNn.le)) hK0)
    have growth := @block_growth a M c C (a N) N n hc hC ha (cube N) hn
      (fun _ h => mono h) (fun j hj => (hyp j (hmN.trans hj)).2.2.2.1)
    have bound : ∀ j, N ≤ j → j ≤ n → a N*M j ≤ 2*(K*L) := by
      intro j hj hjn
      linarith only [growth le_rfl hj hjn, hx, hKb, hkl, hC, hK0]
    obtain ⟨j,hj,hjn,good⟩ := block_good hc hC ha (cube N) h2 hN
      (fun _ h => mono h) hm (he n) (hyp N hmN).2.2.1 (hK.trans hkl) hx bound
      (fun i hi => (hyp i (hmN.trans hi)).2.2.2.2.1)
    have hjh := mono hjn.le
    have hosc := block_osc ha (mono hj) (hjh.trans hupper) hC (hd j)
      (Real.log_le_log (hp.trans_le (mono hj)) hjh) hl hK hKc good
      (hyp j (hmN.trans hj)).2.2.2.2.2
    change a n*M n ≤ K*L
    linarith only [hosc, growth hj hjn.le le_rfl, hKb, hkl,
      mul_le_mul_of_nonneg_right hupper (hm n)]

/-- Section 6: the dyadic bootstrap. All four analytic estimates need
only hold eventually, with no bound assumed on the finite initial segment. -/
theorem dyadic_rate {a M D E : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (scale : ∀ n, a n = (c * n) ^ (1/3 : ℝ))
    (hm : ∀ j, 0 ≤ M j) (hd : ∀ j, 0 ≤ D j) (he : ∀ j, 0 ≤ E j)
    (init : ∀ᶠ j in atTop, E j ≤ C*M j)
    (propagate : ∀ᶠ j in atTop, M (j+1) ≤ M j + C/a j^4)
    (energy : ∀ᶠ j in atTop, E (j+1) ≤ E j - D j + C*(M j/a j^4 + 1/a j^8))
    (osc : ∀ᶠ j in atTop, M j ≤ C/a j + C*a j*Real.sqrt (Real.log (a j)*D j)) :
    M =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1/3 : ℝ)) * Real.log n) := by
  have cube (n : ℕ) : a n ^ 3 = c*n := by
    rw [scale, ← Real.rpow_mul_natCast (by positivity),
      show (1/3 : ℝ)*↑(3:ℕ) = 1 by norm_num, Real.rpow_one]
  have mono : Monotone a := by
    intro i j hij
    rw [scale, scale]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hc.le) (by norm_num)
  have large : ∀ᶠ j in atTop, 1 ≤ a j ∧ 1 ≤ Real.log (a j) := by
    obtain ⟨m, hm'⟩ := exists_nat_ge (Real.exp 1 ^ 3 / c)
    filter_upwards [eventually_ge_atTop m] with j hj
    have hcube := (div_le_iff₀ hc).mp
      (hm'.trans (show (m : ℝ) ≤ j by exact_mod_cast hj))
    have hpos : 0 ≤ a j := by rw [scale]; positivity
    have h : Real.exp 1 ≤ a j := by
      by_contra! hlt
      have ht := pow_lt_pow_left₀ hlt hpos (by decide : (3:ℕ) ≠ 0)
      rw [cube] at ht
      linarith
    exact ⟨(Real.one_le_exp_iff.mpr zero_le_one).trans h,
      by simpa using Real.log_le_log (Real.exp_pos 1) h⟩
  obtain ⟨m,hyp⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1:ℕ)).and (large.and (init.and (propagate.and (energy.and osc)))))
  have hC : 0 ≤ C := by
    have h := hyp m le_rfl
    have hp : 0 < a m := zero_lt_one.trans_le h.2.1.1
    by_contra! hn
    have hneg := div_neg_of_neg_of_pos hn hp
    exact (not_lt_of_ge (hm m)) (h.2.2.2.2.2.trans_lt
      (add_neg_of_neg_of_nonpos hneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hn.le hp.le) (Real.sqrt_nonneg _))))
  obtain ⟨K,hK,bound⟩ := dyadic_induction hc hC cube mono hm hd he (m := m)
    (hyp m le_rfl).1 (fun j hj => ⟨(hyp j hj).2.1.1, (hyp j hj).2.1.2, (hyp j hj).2.2⟩)
  refine IsBigO.of_bound (K / c ^ (1/3 : ℝ)) ?_
  obtain ⟨k,hk⟩ := exists_nat_ge c
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop k] with n hn hkn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hyp n hn).1
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have hcn : c ≤ (n : ℝ) := hk.trans (by exact_mod_cast hkn)
  have hp : 0 < a n := zero_lt_one.trans_le (hyp n hn).2.1.1
  have hle : a n ≤ n := by
    by_contra! hlt
    have ht := pow_lt_pow_left₀ hlt hn0.le (by decide : (3:ℕ) ≠ 0)
    rw [cube] at ht
    have hsq : c ≤ (n : ℝ)^2 := hcn.trans (by nlinarith)
    linarith [mul_le_mul_of_nonneg_right hsq hn0.le]
  have hfinal := (bound n hn).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log hp hle) (zero_le_one.trans hK))
  rw [Real.norm_of_nonneg (hm n), Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hn0.le _) (Real.log_nonneg hn1)), Real.rpow_neg hn0.le]
  apply le_of_mul_le_mul_left _ hp
  refine hfinal.trans (le_of_eq ?_)
  rw [scale, Real.mul_rpow hc.le hn0.le]
  field_simp

end
end Critical.BetaRate

end

section
open Filter MeasureTheory Set Asymptotics
open scoped Topology
namespace Critical.BetaRate
open Critical.General Critical.Sharp Critical.Network
noncomputable section

variable {f ψ : ℝ → ℝ} {n : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (T : History μ) [IsProbabilityMeasure μ]

def E (f ψ : ℝ → ℝ) (n : ℕ) (x : ℝ) := Ff T f n x - G ψ n x
def M (f ψ : ℝ → ℝ) (n : ℕ) := sSup (range fun x => |E T f ψ n x|)
def mixing (f ψ : ℝ → ℝ) (n : ℕ) := halfSum (μ.map (Xf T f n)) (betaLaw (a ψ n))
def diss (f ψ : ℝ → ℝ) (n : ℕ) := dissipation ψ (mixing T f ψ n) (E T f ψ n)

lemma a_scale (ψ : ℝ → ℝ) (n : ℕ) : a ψ n = (9 * I ψ / 2 * n) ^ (1/3 : ℝ) := by
  rw [a]; congr 1; ring

lemma a_pos (hI : 0 < I ψ) (hn : 0 < n) : 0 < a ψ n := by unfold a; positivity

lemma a_cube (hI : 0 < I ψ) (n : ℕ) : (a ψ n)^3 = 9 * I ψ / 2 * n := by
  rw [a_scale, ← Real.rpow_mul_natCast (by positivity), show (1/3 : ℝ)*↑(3:ℕ) = 1 by norm_num,
    Real.rpow_one]

lemma a_large (hI : 0 < I ψ) : Tendsto (a ψ) atTop atTop := by
  rw [show a ψ = fun n : ℕ => (9 * I ψ / 2 * n) ^ (1/3 : ℝ) from funext (a_scale ψ)]
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))

lemma inv_scale_step (hI : 0 < I ψ) (hn : 0 < n) :
    1 / (a ψ n)^4 ≤ 14 / (9*I ψ/2) * (1 / a ψ n - 1 / a ψ (n+1)) := by
  have h₁ := a_pos hI hn
  have h₂ := a_pos hI (Nat.succ_pos n)
  have he : (a ψ (n+1))^3 = (a ψ n)^3 + 9*I ψ/2 := by
    rw [a_cube hI, a_cube hI]; push_cast; ring
  have hc : 0 < 9*I ψ/2 := by positivity
  have hlo : a ψ n ≤ a ψ (n+1) :=
    (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp (by linarith)
  have hhi : a ψ (n+1) ≤ 2*a ψ n := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
    dsimp
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith only [he, a_cube hI n, le_mul_of_one_le_right hc.le hn', hc]
  generalize hx : a ψ n = x, hy : a ψ (n+1) = y at *
  have hb : y^2 + x*y + x^2 ≤ 7*x^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hhi h₁.le, pow_le_pow_left₀ h₂.le hhi 2]
  have hb' : (9*I ψ/2) * y ≤ 14 * (y-x) * x^3 := by
    calc
      _ = (y-x)*(y^2+x*y+x^2)*y := by rw [← sub_eq_iff_eq_add'.mpr he]; ring
      _ ≤ (y-x)*(7*x^2)*(2*x) := by have := sub_nonneg.mpr hlo; gcongr
      _ = _ := by ring
  rw [← div_mul_eq_mul_div]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb' h₁.le]

lemma profile_unit (x t : ℝ) : profile x t ∈ Icc (0:ℝ) 1 := by
  let u := max 0 (min 1 ((1+t/x)/2))
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  change L u ∈ Icc (0:ℝ) 1
  exact ⟨L_zero ▸ strictL.monotoneOn (left_mem_Icc.mpr zero_le_one) hu hu.1,
    L_one ▸ strictL.monotoneOn hu (right_mem_Icc.mpr zero_le_one) hu.2⟩

lemma E_bound (f ψ : ℝ → ℝ) (n : ℕ) (x : ℝ) : |E T f ψ n x| ≤ 1 := by
  have h : Ff T f n x ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  obtain ⟨hl,hu⟩ := profile_unit (a ψ n) x
  rw [E, G, abs_le]
  constructor <;> linarith [h.1,h.2]

lemma E_le_M (f ψ : ℝ → ℝ) (n : ℕ) (x : ℝ) : |E T f ψ n x| ≤ M T f ψ n :=
  le_csSup (show BddAbove (range fun z => |E T f ψ n z|) from
    ⟨1,by rintro _ ⟨z,rfl⟩; exact E_bound T f ψ n z⟩) (mem_range_self x)

lemma M_nn (f ψ : ℝ → ℝ) (n : ℕ) : 0 ≤ M T f ψ n :=
  (abs_nonneg _).trans (E_le_M T f ψ n 0)

lemma E_meas (f ψ : ℝ → ℝ) (n : ℕ) : Measurable (E T f ψ n) := by
  have hm : Monotone (Ff T f n) := fun _ _ h => measureReal_mono fun z hz =>
    (show Xf T f n z ≤ _ from hz).trans h
  exact hm.measurable.sub (by unfold G profile betaCDF L; fun_prop)

lemma E_int (f : ℝ → ℝ) (hI : 0 < I ψ) (hn : 0 < n) : Integrable (E T f ψ n) := by
  obtain ⟨l,hl⟩ := (supportF T f n).bddBelow
  obtain ⟨u,hu⟩ := (supportF T f n).bddAbove
  let s := Icc (min l (-a ψ n)) (max u (a ψ n))
  have hs : MeasurableSet s := measurableSet_Icc
  have hp := a_pos hI hn
  have hi : Integrable (s.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hs).mpr (integrableOn_const.mpr (Or.inr measure_Icc_lt_top))
  refine hi.mono' (E_meas T f ψ n).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs]
  by_cases ht : t ∈ s
  · rw [indicator_of_mem ht]; exact E_bound T f ψ n t
  rw [indicator_of_not_mem ht, E, G, Ff, profile, betaCDF]
  simp only [s,mem_Icc,not_and_or,not_le,lt_min_iff,max_lt_iff] at ht
  rcases ht with ht|ht
  · have h₀ : {z | Xf T f n z ≤ t} = ∅ :=
      eq_empty_iff_forall_not_mem.mpr fun z hz => not_le.mpr ht.1
        (le_trans (hl (mem_range_self z)) hz)
    have ht' : t / a ψ n ≤ -1 := (div_le_iff₀ hp).mpr (by linarith [ht.2])
    rw [h₀, measureReal_empty, max_eq_left (min_le_of_right_le (by linarith)), L_zero]
    simp
  · have h₀ : {z | Xf T f n z ≤ t} = univ :=
      eq_univ_of_forall fun z => (hu (mem_range_self z)).trans ht.1.le
    have ht' : 1 ≤ t / a ψ n := (le_div_iff₀ hp).mpr (by linarith [ht.2])
    rw [h₀, measureReal_univ_eq_one, min_eq_left (by linarith), max_eq_right zero_le_one, L_one]
    simp

lemma error_step (hf : ThresholdCond f) (hψ : Threshold f ψ)
    (hb : IsProbabilityMeasure (betaLaw (a ψ n)))
    (hg : ∀ x, lawCDF (betaLaw (a ψ n)) x = G ψ n x) (t : ℝ) :
    E T f ψ (n+1) t = K ψ (mixing T f ψ n) (E T f ψ n) t + ρ f ψ n t := by
  letI := isProbabilityMeasure_map (μ := μ) (mXf T f hf.toStanding n).aemeasurable
  have h := kernel hf.strict hψ.root hf.nonneg (μ.map (Xf T f n)) (betaLaw (a ψ n)) t
  have he : lawCDF (μ.map (Xf T f n)) - lawCDF (betaLaw (a ψ n)) = E T f ψ n := by
    funext x; rw [Pi.sub_apply, Xf_lawCDF T hf.toStanding,hg]; rfl
  rw [he] at h
  rw [E, Xf_stepCDF T hf, ρ, mixing, ← h]
  ring

def DefectEstimate (f ψ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Integrable (ρ f ψ n) ∧
    (∫ t, |ρ f ψ n t|) ≤ C / (a ψ n)^4 ∧ (∀ t, |ρ f ψ n t| ≤ C / (a ψ n)^4)

lemma K_abs_le (ν : Measure ℝ) (E ψ : ℝ → ℝ) (t : ℝ) :
    |K ψ ν E t| ≤ K ψ ν (fun x => |E x|) t := by
  simpa only [K, Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := ν.restrict ({t} : Set ℝ)ᶜ)
      (fun y => E (t+oddThreshold ψ (y-t))))

lemma error_L1_step (hf : ThresholdCond f) (hψ : Threshold f ψ)
    (hI : 0 < I ψ) (hn : 0 < n)
    (hb : IsProbabilityMeasure (mixing T f ψ n))
    (hrec : ∀ x, E T f ψ (n+1) x = K ψ (mixing T f ψ n) (E T f ψ n) x + ρ f ψ n x)
    (hi : Integrable (ρ f ψ n)) :
    (∫ x, |E T f ψ (n+1) x|) ≤ (∫ x, |E T f ψ n x|) + ∫ x, |ρ f ψ n x| := by
  have h₁ : Measurable (fun x => |E T f ψ n x|) := continuous_abs.measurable.comp (E_meas T f ψ n)
  have h₂ := (E_int T f hI hn).abs
  have hk := K_integrable hf.strict hψ.root hψ.pos (mixing T f ψ n) h₁ h₂
  rw [← K_integral hf.strict hψ.root hψ.pos (mixing T f ψ n) h₁ h₂, ← integral_add hk hi.abs]
  apply integral_mono (E_int T f hI (Nat.succ_pos n)).abs (hk.add hi.abs)
  intro x
  simp only [Nat.succ_eq_add_one, Pi.add_apply, hrec]
  exact (abs_add_le _ _).trans (add_le_add (K_abs_le _ _ _ _) le_rfl)

lemma L1_uniform (hI : 0 < I ψ) {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ n in atTop, (∫ x, |E T f ψ (n+1) x|) ≤ (∫ x, |E T f ψ n x|) + C/(a ψ n)^4) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, (∫ x, |E T f ψ n x|) ≤ B := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  let J := fun n => ∫ x, |E T f ψ n x|
  let P := fun n => C * (14 / (9*I ψ/2)) * (1/a ψ n)
  have hp (n : ℕ) (hn : 0 < n) : 0 < P n := by have := a_pos hI hn; unfold P; positivity
  have hj : 0 ≤ J N := integral_nonneg fun _ => abs_nonneg _
  refine ⟨J N + P N,add_pos_of_nonneg_of_pos hj (hp _ (hN _ le_rfl).2),?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hb : J n + P n ≤ J N + P N := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hs : J (n+1) ≤ J n + C/(a ψ n)^4 := (hN _ hn).1
      have ht := mul_le_mul_of_nonneg_left (inv_scale_step hI (hN _ hn).2) hC.le
      unfold P at *
      simp only [div_eq_mul_inv] at hs ht ih ⊢
      linarith only [hs,ht,ih]
  exact (le_add_of_nonneg_right (hp _ (hN _ hn).2).le).trans hb

lemma energy_initial (f : ℝ → ℝ) (hI : 0 < I ψ) (hn : 0 < n)
    {B : ℝ} (hb : (∫ x, |E T f ψ n x|) ≤ B) :
    (∫ x, (E T f ψ n x)^2) ≤ B*M T f ψ n := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (M_nn T f ψ n))
  rw [← integral_mul_const]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((E_int T f hI hn).abs.mul_const _)
  filter_upwards with x
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (E_le_M T f ψ n x) (abs_nonneg _)

lemma energy_step (hf : ThresholdCond f) (hψ : Threshold f ψ) (hI : 0 < I ψ) (hn : 0 < n)
    (hb : IsProbabilityMeasure (mixing T f ψ n))
    (hrec : ∀ x, E T f ψ (n+1) x = K ψ (mixing T f ψ n) (E T f ψ n) x + ρ f ψ n x)
    {C : ℝ} (hC : 0 < C) (hi : Integrable (ρ f ψ n)) (hj : (∫ t, |ρ f ψ n t|) ≤ C/(a ψ n)^4)
    (hk : ∀ t, |ρ f ψ n t| ≤ C/(a ψ n)^4) :
    M T f ψ (n+1) ≤ M T f ψ n + C/(a ψ n)^4 ∧
    (∫ x, (E T f ψ (n+1) x)^2) ≤ (∫ x, (E T f ψ n x)^2) - diss T f ψ n +
      (2*C+C^2)*(M T f ψ n/(a ψ n)^4 + 1/(a ψ n)^8) := by
  constructor
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨t,rfl⟩
    simp only [hrec]
    exact (abs_add_le _ _).trans
      (add_le_add (K_bound _ (E_le_M T f ψ n) _ _) (hk _))
  have H := energy hf.strict hψ.root hψ.pos (mixing T f ψ n)
    (E_meas T f ψ n) (E_int T f hI hn) (E_le_M T f ψ n)
    hi hC.le (a_pos hI hn)
    (by filter_upwards with t; simpa [div_eq_mul_inv] using hk t)
    (by simpa [div_eq_mul_inv] using hj) (Eventually.of_forall hrec)
  simpa [diss, div_eq_mul_inv, mul_comm] using H

def OscEstimate (f ψ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    M T f ψ n ≤ C/a ψ n + C*a ψ n * Real.sqrt (Real.log (a ψ n)*diss T f ψ n)

def BetaInput (ψ : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → IsProbabilityMeasure (betaLaw (a ψ n)) ∧
    ∀ x, lawCDF (betaLaw (a ψ n)) x = G ψ n x

lemma mix_isProb (hf : ThresholdCond f) (hi : BetaInput ψ) (hn : 0 < n) :
    IsProbabilityMeasure (mixing T f ψ n) := by
  letI := isProbabilityMeasure_map (μ := μ) (mXf T f hf.toStanding n).aemeasurable
  letI := (hi n hn).1
  exact halfSum_prob _ _

lemma mass_estimate (hf : ThresholdCond f) (hψ : Threshold f ψ) (hI : 0 < I ψ)
    (hi : BetaInput ψ) (hd : DefectEstimate f ψ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, (∫ x, |E T f ψ n x|) ≤ B := by
  obtain ⟨C,hC,h⟩ := hd
  apply L1_uniform T hI hC
  filter_upwards [h,eventually_gt_atTop 0] with n he hn
  exact (error_L1_step T hf hψ hI hn (mix_isProb T hf hi hn)
    (error_step T hf hψ (hi n hn).1 (hi n hn).2) he.1).trans
    (add_le_add le_rfl he.2.1)

lemma diss_nn (hf : ThresholdCond f) (hψ : Threshold f ψ) (hi : BetaInput ψ) (n : ℕ) :
    0 ≤ diss T f ψ n := by
  rcases n.eq_zero_or_pos with h|h
  · subst n
    have h₀ : betaLaw (a ψ 0) = 0 := by
      simp [a, Real.zero_rpow (by norm_num : (1/3 : ℝ) ≠ 0), betaLaw, density]
    have hm : mixing T f ψ 0 = (2 : ENNReal)⁻¹ • μ.map (Xf T f 0) := by
      simp [mixing, halfSum, h₀]
    let ν := μ.map (Xf T f 0)
    letI := isProbabilityMeasure_map (μ := μ) (mXf T f hf.toStanding 0).aemeasurable
    apply integral_nonneg
    intro t
    have h := varianceRow_nonneg hf.strict hψ.root ν (E_meas T f ψ 0) (E_bound T f ψ 0) t
    unfold varianceRow at *
    rw [hm]
    change 0 ≤ K ψ ((2 : ENNReal)⁻¹ • ν) _ t - K ψ ((2 : ENNReal)⁻¹ • ν) _ t ^ 2
    simp only [K, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, smul_eq_mul] at *
    nlinarith
  · letI := mix_isProb T hf hi h
    exact dissipation_nonneg hf.strict hψ.root _ (E_meas T f ψ n) (E_bound T f ψ n)

theorem kolmogorov_of_estimates (hf : ThresholdCond f) (hψ : Threshold f ψ)
    (hI : 0 < I ψ) (hi : BetaInput ψ) (hd : DefectEstimate f ψ) (ho : OscEstimate T f ψ) :
    M T f ψ =O[atTop] (fun n : ℕ => (n : ℝ)^(-(1/3 : ℝ))*Real.log n) := by
  obtain ⟨B,hB,hj⟩ := mass_estimate T hf hψ hI hi hd
  obtain ⟨C,hC,h⟩ := hd
  obtain ⟨L,hL,hl⟩ := ho
  let W := B + C + (2*C+C^2) + L
  have hstep := fun n (hn : 0 < n) => energy_step T hf hψ hI hn (mix_isProb T hf hi hn)
    (error_step T hf hψ (hi n hn).1 (hi n hn).2) hC
  apply dyadic_rate (C := W) (E := fun n => ∫ x, (E T f ψ n x)^2)
    (by positivity : 0 < 9*I ψ/2) (a_scale ψ) (M_nn T f ψ) (diss_nn T hf hψ hi)
    (fun n => integral_nonneg fun x => sq_nonneg _)
  · filter_upwards [hj, eventually_gt_atTop 0] with n h₁ hn
    exact (energy_initial T f hI hn h₁).trans
      (mul_le_mul_of_nonneg_right (by unfold W; nlinarith) (M_nn T f ψ n))
  · filter_upwards [h,eventually_gt_atTop 0] with n h₁ hn
    exact (hstep n hn h₁.1 h₁.2.1 h₁.2.2).1.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (by unfold W; nlinarith) (by positivity)))
  · filter_upwards [h,eventually_gt_atTop 0] with n h₁ hn
    have := M_nn T f ψ n
    exact (hstep n hn h₁.1 h₁.2.1 h₁.2.2).2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by unfold W; linarith) (by positivity)))
  · filter_upwards [hl,eventually_gt_atTop 0] with n h₁ hn
    have := a_pos hI hn
    have hw : L ≤ W := by unfold W; nlinarith
    exact h₁.trans (by gcongr)

end
end Critical.BetaRate

end

section
open Filter Set MeasureTheory
namespace Critical.BetaRate
open Critical.Sharp
noncomputable section
variable {f ψ : ℝ → ℝ} {x : ℝ}

def edgeWeight (z : ℝ × ℝ) :=
  18*(max z.1 z.2)^2*(1+max z.1 z.2)^2 * (1+4*max z.1 z.2) +
    9/4*(z.1*z.2*(z.1+z.2))

lemma edgeWeight_int (hf : ThresholdCond f) (hψ : Threshold f ψ) :
    IntegrableOn edgeWeight (D ψ) := by
  obtain ⟨c,hc,h⟩ := D_weighted_integrable hf hψ
  have hj : IntegrableOn (fun z : ℝ × ℝ =>
      18*(max z.1 z.2)^2*(1+max z.1 z.2)^2 * (1+4*max z.1 z.2)) (D ψ) := by
    refine (h.const_mul (1+4/c)).mono' (by apply Continuous.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem (D_meas hf hψ)] with z hz
    have hw := hz.1.le.trans (le_max_left z.1 z.2)
    rw [Real.norm_of_nonneg (by positivity)]
    generalize max z.1 z.2 = w at *
    have h₁ : 4*w ≤ 4/c * Real.exp (c*w) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith [Real.add_one_le_exp (c*w)]
    have h₂ : 1+4*w ≤ (1+4/c) * Real.exp (c*w) := by
      rw [add_mul,one_mul]; exact add_le_add (Real.one_le_exp (by positivity)) h₁
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 18*w^2*(1+w)^2)).trans_eq (by ring)
  exact hj.add ((D_cubic_integrable hf hψ).const_mul (9/4))

lemma pointwise_pair (hx : 1 ≤ x) {z : ℝ × ℝ} (hz : z ∈ D ψ) :
    (∀ t, |pairError x z.1 z.2 t| ≤ edgeWeight z/x^4) ∧
    Integrable (pairError x z.1 z.2) ∧
    (∫ t, |pairError x z.1 z.2 t|) ≤ edgeWeight z/x^4 := by
  have hu := hz.1.le
  have hv := hz.2.1.le
  have hm := hu.trans (le_max_left _ z.2)
  have hp : 0 < x := by linarith
  have h₁ : 0 ≤ 18*(max z.1 z.2)^2*(1+max z.1 z.2)^2 := by positivity
  have h₂ : 0 ≤ 72*(max z.1 z.2)^3*(1+max z.1 z.2)^2 := by positivity
  have h₃ : 0 ≤ z.1*z.2*(z.1+z.2) := by positivity
  obtain ⟨hi,he⟩ := pairError_L1 hx hu hv
  refine ⟨fun t => (pairError_uniform hx hu hv t).trans ?_,hi,he.trans ?_⟩ <;>
    apply div_le_div_of_nonneg_right _ (by positivity) <;> unfold edgeWeight <;>
    linarith only [h₁,h₂,h₃]

def spaceError (ψ : ℝ → ℝ) (x t : ℝ) :=
  ∫ z in D ψ, pairError x z.1 z.2 t

lemma space_bounds (hf : ThresholdCond f) (hψ : Threshold f ψ) (hx : 1 ≤ x) :
    Integrable (spaceError ψ x) ∧
    (∫ t, |spaceError ψ x t|) ≤ (∫ z in D ψ, edgeWeight z) / x^4 ∧
    ∀ t, |spaceError ψ x t| ≤ (∫ z in D ψ, edgeWeight z) / x^4 := by
  let ν := (volume : Measure (ℝ × ℝ)).restrict (D ψ)
  let g := fun (z : ℝ × ℝ) t => pairError x z.1 z.2 t
  have hm : AEStronglyMeasurable (Function.uncurry g) (ν.prod volume) := by
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry g pairError pairTerm d density
    fun_prop
  have hr : Integrable (fun z => edgeWeight z/x^4) ν := (edgeWeight_int hf hψ).div_const _
  have he : ∀ᵐ z ∂ν, (∫ t, ‖g z t‖) ≤ edgeWeight z/x^4 := by
    filter_upwards [ae_restrict_mem (D_meas hf hψ)] with z hz
    simp only [Real.norm_eq_abs]
    exact (pointwise_pair hx hz).2.2
  have hi : Integrable (Function.uncurry g) (ν.prod volume) := by
    refine (integrable_prod_iff hm).mpr ⟨?_,hr.mono' hm.norm.integral_prod_right' ?_⟩
    · filter_upwards [ae_restrict_mem (D_meas hf hψ)] with z hz
      exact (pointwise_pair hx hz).2.1
    · filter_upwards [he] with z hz
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hz
  have hi' : Integrable (spaceError ψ x) := hi.integral_prod_right
  refine ⟨hi',?_,?_⟩
  · rw [← integral_div]
    calc
      _ ≤ ∫ t, ∫ z, ‖g z t‖ ∂ν := by
        apply integral_mono hi'.abs hi.norm.integral_prod_right
        intro t
        change |∫ z, g z t ∂ν| ≤ ∫ z, ‖g z t‖ ∂ν
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      _ = ∫ z, (∫ t, ‖g z t‖) ∂ν := (integral_integral_swap hi.norm).symm
      _ ≤ _ := integral_mono_ae hi.norm.integral_prod_left hr he
  · intro t
    rw [spaceError, ← integral_div, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) hr ?_)
    filter_upwards [ae_restrict_mem (D_meas hf hψ)] with z hz
    rw [Real.norm_eq_abs]
    exact (pointwise_pair hx hz).1 t

lemma defect_split (hf : ThresholdCond f) (hψ : Threshold f ψ) {n : ℕ} (hn : 0 < n) :
    ρ f ψ n = fun t => spaceError ψ (a ψ n) t -
      timeError (a ψ n) (a ψ (n+1)) (I ψ) t := by
  funext t
  have hp := a_pos (I_pos hf hψ) hn
  have h₁ := beta_pair_integrableOn hp ψ t
  have h₂ := ((D_sum_integrable hf hψ).mul_const (density (a ψ n) t)).mul_const (d (a ψ n) t)
  unfold ρ G spaceError pairError pairTerm timeError
  rw [integral_sub h₁ h₂, integral_mul_const, integral_mul_const,
    ← stepCDF_betaLaw_sub_profile hf hψ hp]
  unfold I
  ring

theorem defect (hf : ThresholdCond f) (hψ : Threshold f ψ) : DefectEstimate f ψ := by
  have hI := I_pos hf hψ
  let B := ∫ z in D ψ, edgeWeight z
  refine ⟨|B| + 162*(I ψ)^2,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), (a_large hI).eventually (eventually_ge_atTop 1)]
    with n hn ha
  have hp := a_pos hI hn
  have hs : a ψ n ≤ a ψ (n+1) ∧ a ψ (n+1)^3 = a ψ n ^ 3 + 9*I ψ/2 ∧
      9*I ψ/2 ≤ a ψ n ^ 3 := by
    simpa only [a,defectScale,Nat.cast_add,Nat.cast_one] using
      defectScale_step hI.le (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  obtain ⟨hb,he,hi⟩ := hs
  obtain ⟨h₁,h₂,h₃⟩ := space_bounds hf hψ ha
  obtain ⟨ht,hj⟩ := timeError_L1 hp hb hI.le he hi
  rw [defect_split hf hψ hn]
  refine ⟨h₁.sub ht, ?_, ?_⟩
  · rw [add_div]
    refine (integral_mono (h₁.sub ht).abs (h₁.abs.add ht.abs)
      (fun t => abs_sub _ _)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add h₁.abs ht.abs]
    exact add_le_add (h₂.trans (div_le_div_of_nonneg_right (le_abs_self B) (by positivity)))
      (hj.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ ha (by decide))))
  · intro t
    rw [add_div]
    exact (abs_sub _ _).trans (add_le_add
      ((h₃ t).trans (div_le_div_of_nonneg_right (le_abs_self B) (by positivity)))
      ((timeError_uniform ha hb hI.le he t).trans
        (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (I ψ)]) (by positivity))))

end
end Critical.BetaRate

end

section
open Filter MeasureTheory Set
namespace Critical.BetaRate
open Critical.General Critical.Sharp Critical.Network
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (T : History μ)
  [IsProbabilityMeasure μ] {f ψ : ℝ → ℝ} {n : ℕ}

/-- A beta window of width at most four has mass at most 3/a. -/
private lemma osc_beta_window {b x y : ℝ} (hb : 0 < b) (hxy : x ≤ y) (h : y-x ≤ 4) :
    (betaLaw b).real (Ioc x y) ≤ 3/b := by
  have hd (z : ℝ) : density b z ≤ 3 / (4*b) := by
    have hm : max (b^2-z^2) 0 ≤ b^2 := max_le (by nlinarith [sq_nonneg z]) (sq_nonneg _)
    calc
      _ ≤ 3*b^2/(4*b^3) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity)
      _ = _ := by field_simp; ring
  rw [betaLaw_real hb measurableSet_Ioc]
  have hi : IntegrableOn (fun _ : ℝ => 3 / (4*b)) (Ioc x y) :=
    integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  calc
    _ ≤ ∫ _ in Ioc x y, 3 / (4*b) :=
      integral_mono (integrable_beta_density hb).integrableOn hi hd
    _ = (y-x)*(3/(4*b)) := by
      rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hxy), smul_eq_mul]
    _ ≤ 4*(3/(4*b)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

private lemma osc_F_mono (f : ℝ → ℝ) (n : ℕ) : Monotone (Ff T f n) :=
  fun _ _ h => measureReal_mono fun z hz => (show Xf T f n z ≤ _ from hz).trans h

private lemma osc_F_window {x y : ℝ} (h : y-x ≤ 4) :
    Ff T f n y - Ff T f n x ≤ Qf T f n 4 := by
  have hs : {z | Xf T f n z ≤ y} ⊆ {z | Xf T f n z ≤ x} ∪ winF T f 4 n y := by
    intro z hz
    by_cases hx : Xf T f n z ≤ x
    · exact Or.inl hx
    · exact Or.inr ⟨by linarith [not_le.mp hx], hz⟩
  have hw := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)
  unfold Ff
  linarith [winF_le_Qf T f n 4 y]

private lemma osc_E_window (hi : BetaInput ψ) (hn : 0 < n) (ha : 0 < a ψ n)
    (x y : ℝ) (h : |x-y| ≤ 4) :
    |E T f ψ n x - E T f ψ n y| ≤ Qf T f n 4 + 3/a ψ n := by
  letI := (hi n hn).1
  have hg := (hi n hn).2
  have hb (u v : ℝ) (h1 : u ≤ v) (h2 : v-u ≤ 4) :
      |E T f ψ n v - E T f ψ n u| ≤ Qf T f n 4 + 3/a ψ n := by
    have hG := osc_beta_window ha h1 h2
    rw [interval_cdf _ h1, hg, hg] at hG
    have hG' := cdf_inc (betaLaw (a ψ n)) h1
    rw [hg, hg] at hG'
    rw [E, E, abs_le]
    have hQ := Qf_nonneg T f n 4
    have hp : 0 < 3/a ψ n := by positivity
    constructor <;> linarith [osc_F_mono T f n h1, osc_F_window (f := f) (n := n) T h2]
  rcases le_total y x with hxy | hxy
  · exact hb y x hxy ((le_abs_self _).trans h)
  · rw [abs_sub_comm] at h ⊢
    exact hb x y hxy ((le_abs_self _).trans h)

private lemma osc_error_local (hf : ThresholdCond f) (hI : 0 < I ψ) (hi : BetaInput ψ) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ x y : ℝ, |x-y| ≤ 4 →
      |E T f ψ n x - E T f ψ n y| ≤ C/a ψ n := by
  obtain ⟨B, _, hB⟩ := sharpbound T hf
  let D := (9*I ψ/2)^(1/3 : ℝ)
  refine ⟨B*(1+4)*D+3, ?_⟩
  intro n hn x y h
  have ha := a_pos hI hn
  refine (osc_E_window T hi hn ha x y h).trans ?_
  rw [add_div]
  refine add_le_add ((hB 4 (by norm_num) n hn).trans ?_) le_rfl
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ ha, a_scale, Real.mul_rpow (by positivity) hn'.le,
    Real.rpow_neg hn'.le]
  change B * (1+4) * ((n : ℝ) ^ (1/3 : ℝ))⁻¹ * (D * (n : ℝ) ^ (1/3 : ℝ)) ≤ _
  have hpow : 0 < (n : ℝ) ^ (1/3 : ℝ) := by positivity
  exact le_of_eq (by field_simp; ring)

private lemma osc_tail (ha : 0 < a ψ n) {R : ℝ}
    (h : ∀ t ∈ Icc (-a ψ n) (a ψ n), |E T f ψ n t| ≤ R) : M T f ψ n ≤ R := by
  have hl (x : ℝ) (hx : x ≤ -a ψ n) : G ψ n x = 0 := by
    have hu : x / a ψ n ≤ -1 := (div_le_iff₀ ha).mpr (by linarith)
    rw [G, profile, betaCDF, max_eq_left (min_le_of_right_le (by linarith)), L_zero]
  have hr (x : ℝ) (hx : a ψ n ≤ x) : G ψ n x = 1 := by
    have hu : 1 ≤ x / a ψ n := (le_div_iff₀ ha).mpr (by linarith)
    rw [G, profile, betaCDF, min_eq_left (by linarith), max_eq_right zero_le_one, L_one]
  apply csSup_le (range_nonempty _)
  rintro _ ⟨t,rfl⟩
  change |E T f ψ n t| ≤ R
  by_cases ht : t ∈ Icc (-a ψ n) (a ψ n)
  · exact h t ht
  have hends : -a ψ n ≤ a ψ n := by linarith
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with ht|ht
  · refine le_trans ?_ (h _ (left_mem_Icc.mpr hends))
    rw [E, E, hl _ ht.le, hl _ le_rfl, sub_zero, sub_zero,
      abs_of_nonneg (show 0 ≤ Ff T f n t from measureReal_nonneg)]
    exact (osc_F_mono T f n ht.le).trans (le_abs_self _)
  · refine le_trans ?_ (h _ (right_mem_Icc.mpr hends))
    have hu : Ff T f n t ≤ 1 := measureReal_le_one
    rw [E, E, hr _ ht.le, hr _ le_rfl, abs_of_nonpos (sub_nonpos.mpr hu)]
    exact le_trans (by linarith [osc_F_mono T f n ht.le] :
      -(Ff T f n t - 1) ≤ -(Ff T f n (a ψ n) - 1)) (neg_le_abs _)

/-- Section 6, oscillation: combine sharp concentration, bounded error mass,
and the two beta row lower bounds; the tails are controlled by the endpoints. -/
theorem osc (hf : ThresholdCond f) (hψ : Threshold f ψ) (hI : 0 < I ψ)
    (hi : BetaInput ψ) (hd : DefectEstimate f ψ) : OscEstimate T f ψ := by
  obtain ⟨B, _, hmass⟩ := mass_estimate T hf hψ hI hi hd
  obtain ⟨L, hloc⟩ := osc_error_local T hf hI hi
  obtain ⟨c, hc, hrow⟩ := osc_row_domination hf hψ betaLaw_prob
  obtain ⟨K₀, hK₀, hosc⟩ := osc_both_uniform (max B L) hc
  refine ⟨K₀, hK₀, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hmass, (a_large hI).eventually hrow,
    (a_large hI).eventually (eventually_ge_atTop 10)] with n hn hm hr ha
  have hp := a_pos hI hn
  have he := E_int T f hI hn
  have hme := E_meas T f ψ n
  have hb := E_bound T f ψ n
  letI := isProbabilityMeasure_map (μ := μ) (mXf T f hf.toStanding n).aemeasurable
  letI := mix_isProb T hf hi hn
  have hv := varianceRow_integrable hf.strict hψ.root hψ.pos (mixing T f ψ n) hme he hb
  have hv0 := varianceRow_nonneg hf.strict hψ.root (mixing T f ψ n) hme hb
  have hrows := hr (μ.map (Xf T f n)) (E T f ψ n) hme ⟨1, hb⟩
  apply osc_tail T hp
  exact hosc _ ha _ _ he ⟨1, hb⟩ (hm.trans (le_max_left _ _))
    (fun x y h => (hloc n hn x y h).trans (div_le_div_of_nonneg_right (le_max_right _ _) hp.le))
    hv hv0 hrows

end
end Critical.BetaRate

end

section
open Filter Set MeasureTheory Asymptotics
open scoped Topology
namespace Critical.BetaRate
open Critical.General Critical.Sharp Critical.Network
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (T : History μ)
  [IsProbabilityMeasure μ] {f ψ : ℝ → ℝ}

def rateFactor (n : ℕ) := (n : ℝ)^(-(1/3 : ℝ)) * Real.log n

lemma rateFactor_zero : Tendsto rateFactor atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).tendsto_div_nhds_zero
  refine (h.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp [rateFactor, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv, mul_comm]

lemma rateFactor_nn (n : ℕ) : 0 ≤ rateFactor n := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h,rateFactor]
  · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast h))

lemma scale_factor (hI : 0 < I ψ) {n : ℕ} (hn : 0 < n) :
    a ψ n * rateFactor n = (9*I ψ/2)^(1/3:ℝ) * Real.log n := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [a_scale, Real.mul_rpow (by positivity) hp.le, rateFactor, Real.rpow_neg hp.le]
  field_simp; ring

lemma beta_unclip {u y : ℝ}
    (h : |betaCDF y - u| < min u (1-u)) : y ∈ Icc (0:ℝ) 1 := by
  obtain ⟨h₀,h₁⟩ := abs_lt.mp h
  have he : 0 < betaCDF y := by linarith [min_le_left u (1-u)]
  have he' : betaCDF y < 1 := by linarith [min_le_right u (1-u)]
  constructor
  · by_contra! hlt
    rw [betaCDF, max_eq_left (min_le_of_right_le hlt.le), L_zero] at he
    exact (lt_irrefl _) he
  · by_contra! hgt
    rw [betaCDF, min_eq_left hgt.le, max_eq_right zero_le_one, L_one] at he'
    exact (lt_irrefl _) he'

lemma invL_interior {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : invL u ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨h,e⟩ := invL_spec (Ioo_subset_Icc_self hu)
  constructor
  · refine lt_of_le_of_ne h.1 ?_
    intro he
    rw [← he, L_zero] at e
    exact hu.1.ne e
  · refine lt_of_le_of_ne h.2 ?_
    intro he
    rw [he, L_one] at e
    exact hu.2.ne e.symm

lemma beta_inverse_bound {u y : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    |y-invL u| * (2*invL u*(1-invL u)) ≤ |betaCDF y-u| := by
  obtain ⟨hz,he⟩ := invL_spec (Ioo_subset_Icc_self hu)
  let z := invL u
  have hd : 0 ≤ y := hy.1
  have hd' : 0 ≤ 1-y := sub_nonneg.mpr hy.2
  have hz₀ : 0 ≤ z := hz.1
  have hz₁ : 0 ≤ 1-z := sub_nonneg.mpr hz.2
  rw [betaCDF, min_eq_right hy.2, max_eq_right hy.1, ← he, invL_left hz]
  change |y-z| * (2*z*(1-z)) ≤ |L y - L z|
  rw [show L y - L z = (y-z)*(2*z*(1-z)+2*y*(1-y)+y*(1-z)+z*(1-y)) by unfold L; ring, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply le_trans _ (le_abs_self _)
  linarith [mul_nonneg hd hd',mul_nonneg hd hz₁,mul_nonneg hz₀ hd']

def PathRate (f ψ : ℝ → ℝ) : Prop :=
  ∀ᵐ z ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    |Xf T f n z - a ψ n * (2*invL (T.U z)-1)| ≤ C * Real.log n

def Kolmogorov (f ψ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ t, |Ff T f n t - G ψ n t| ≤ C * rateFactor n

lemma kolmogorov_bound (h : M T f ψ =O[atTop] rateFactor) : Kolmogorov T f ψ := by
  obtain ⟨C,hC,he⟩ := h.exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [he.bound] with n hn
  intro t
  rw [Real.norm_of_nonneg (M_nn T f ψ n),Real.norm_of_nonneg (rateFactor_nn n)] at hn
  exact (E_le_M T f ψ n t).trans hn

lemma invert_path (hI : 0 < I ψ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    {X : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ n in atTop, |G ψ n (X n) - u| ≤ C * rateFactor n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      |X n - a ψ n * (2*invL u-1)| ≤ K * Real.log n := by
  let s := 2*invL u*(1-invL u)
  obtain ⟨hz₀,hz₁⟩ := invL_interior hu
  have hs : 0 < s := by unfold s; have := sub_pos.mpr hz₁; positivity
  have ht := rateFactor_zero.const_mul C
  rw [mul_zero] at ht
  refine ⟨2*C*(9*I ψ/2)^(1/3:ℝ)/s, by positivity, ?_⟩
  filter_upwards [h,ht.eventually (gt_mem_nhds (lt_min hu.1 (sub_pos.mpr hu.2))),
    eventually_gt_atTop 0] with n hn he hn₀
  let y := (1+X n / a ψ n)/2
  have hy : y ∈ Icc (0:ℝ) 1 := beta_unclip (hn.trans_lt he)
  have hle : |y-invL u| * s ≤ C*rateFactor n := (beta_inverse_bound hu hy).trans hn
  have hp := a_pos hI hn₀
  have hx : X n - a ψ n * (2*invL u-1) = 2*a ψ n*(y-invL u) := by
    unfold y; field_simp; ring
  rw [hx, abs_mul, abs_of_pos (by positivity : 0 < 2*a ψ n)]
  calc
    _ = 2*a ψ n*(|y-invL u| * s)/s := by field_simp; ring
    _ ≤ 2*a ψ n*(C*rateFactor n)/s := by gcongr
    _ = 2*C*(a ψ n*rateFactor n)/s := by ring
    _ = _ := by rw [scale_factor hI hn₀]; ring

theorem path_of_kolmogorov (hf : ThresholdCond f) (hI : 0 < I ψ)
    (hk : Kolmogorov T f ψ) : PathRate T f ψ := by
  obtain ⟨C,hC,h⟩ := hk
  obtain ⟨K,hK,hr⟩ := (Critical.Main.sharp_tracking T hf).2.1
  filter_upwards [hr,uniformInterior T.mU T.uniform] with z hz hu
  apply invert_path hI hu (X := fun n => Xf T f n z) (add_pos hC hK)
  filter_upwards [h,hz] with n hn he
  rw [add_mul]
  apply le_trans (abs_sub_le _ (Ff T f n (Xf T f n z)) _)
  rw [abs_sub_comm (G ψ n _)]
  exact add_le_add (hn _) he

end
end Critical.BetaRate

end

section
/-! Theorem 1 on the original labelled graph. Transfer the rates from the canonical law. -/
open Filter MeasureTheory Set
open scoped Topology

namespace Critical.Main
open Critical.Canonical Critical.Network Critical.General Critical.Sharp Critical.BetaRate
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def graphF (μ : Measure Ω) (labels : Ω → Lab) (n : ℕ) (t : ℝ) : ℝ :=
  μ.real {z | Real.log (minimum n (labels z)) ≤ t}

def graphQ (μ : Measure Ω) (labels : Ω → Lab) (n : ℕ) (r : ℝ) : ℝ :=
  sSup (range fun t => graphF μ labels n t - graphF μ labels n (t-r))

/-- The rank constant is deterministic. Only the starting depth and the
constant in the logarithmic path error may depend on the realization.
The same history-measurable U is used throughout. -/
def GraphResults (μ : Measure Ω) (labels : Ω → Lab) : Prop :=
  ∃ U : Lab → ℝ, Measurable U ∧ (∀ z, U z ∈ Icc (0 : ℝ) 1) ∧
    (∀ q ∈ Icc (0 : ℝ) 1, μ.real {z | U (labels z) ≤ q} = q) ∧
    (∀ᵐ z ∂μ,
      (Tendsto (fun n => minimum n (labels z)) atTop atTop ↔ 1/2 < U (labels z)) ∧
      (Tendsto (fun n => minimum n (labels z)) atTop (𝓝 0) ↔ U (labels z) < 1/2)) ∧
    μ.real {z | Tendsto (fun n => minimum n (labels z)) atTop atTop} = 1/2 ∧
    μ.real {z | Tendsto (fun n => minimum n (labels z)) atTop (𝓝 0)} = 1/2 ∧
    (∃ K : ℝ, 0 < K ∧ ∀ᵐ z ∂μ, ∀ᶠ n : ℕ in atTop,
      |μ.real {y | Real.log (minimum n (labels y)) ≤ Real.log (minimum n (labels z))} -
        U (labels z)| ≤ K * ((n : ℝ)^(-(1/3 : ℝ)) * Real.log n)) ∧
    (∀ r : ℝ, 0 < r → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
      c * (n : ℝ)^(-(1/3 : ℝ)) ≤ graphQ μ labels n r ∧
      graphQ μ labels n r ≤ C * (n : ℝ)^(-(1/3 : ℝ))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
      |closedY μ labels n s - betaCDF s| ≤ C * ((n : ℝ)^(-(1/3 : ℝ)) * Real.log n)) ∧
    (∀ᵐ z ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      |Real.log (minimum n (labels z)) -
        (9 * zetaThree * (n : ℝ))^(1/3 : ℝ) * (2 * invL (U (labels z)) - 1)| ≤
          C * Real.log n)

lemma normalizer_eq_twice_a (n : ℕ) : normalizer n = 2 * a ψRes n := by
  have hz := zetaThree_pos
  rw [normalizer, a_res, show 72 * zetaThree * (n : ℝ) =
    (2 : ℝ)^3 * (9 * zetaThree * n) by ring, Real.mul_rpow (by positivity) (by positivity)]
  have he : ((2 : ℝ)^3)^(1/3 : ℝ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [he]

lemma closedY_graphF (μ : Measure Ω) (labels : Ω → Lab) {n : ℕ} (hn : 0 < n) (s : ℝ) :
    closedY μ labels n s = graphF μ labels n (a ψRes n * (2*s-1)) := by
  unfold closedY graphF
  congr 1
  ext z
  simp only [mem_setOf_eq, Y]
  rw [← le_sub_iff_add_le', div_le_iff₀ (normalizer_pos hn), normalizer_eq_twice_a]
  ring_nf

lemma G_res_scaled {n : ℕ} (hn : 0 < n) (s : ℝ) :
    G ψRes n (a ψRes n * (2*s-1)) = betaCDF s := by
  have ha : 0 < a ψRes n := by
    have h := normalizer_pos hn
    rw [normalizer_eq_twice_a] at h
    linarith
  rw [G, profile, mul_div_cancel_left₀ _ ha.ne']
  congr 1
  ring

lemma log_minimum_Xf (ν : Measure Lab) [IsProbabilityMeasure ν] (law : Fair ν)
    (n : ℕ) (z : Lab) :
    Real.log (minimum n z) = Xf (model ν law) fRes n z := by
  rw [value, original ν law, History.R, Real.log_exp, Xf_res]

lemma graphF_eq_Ff (labels : Ω → Lab) (ml : Measurable labels)
    [IsProbabilityMeasure (μ.map labels)] (law : Fair (μ.map labels)) (n : ℕ) (t : ℝ) :
    graphF μ labels n t = Ff (model (μ.map labels) law) fRes n t := by
  simp only [graphF, log_minimum_Xf _ law, Ff, Measure.real]
  rw [Measure.map_apply ml (measurableSet_le
    (mXf _ _ fRes_firstMoment.toStanding n) measurable_const)]
  rfl

lemma graphQ_eq_Qf (labels : Ω → Lab) (ml : Measurable labels)
    [IsProbabilityMeasure (μ.map labels)] (law : Fair (μ.map labels))
    (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    graphQ μ labels n r = Qf (model (μ.map labels) law) fRes n r := by
  let T := model (μ.map labels) law
  letI := isProbabilityMeasure_map (μ := μ.map labels)
    (mXf T fRes fRes_firstMoment.toStanding n).aemeasurable
  unfold graphQ Qf
  apply congrArg sSup
  apply congrArg Set.range
  funext t
  rw [graphF_eq_Ff labels ml law, graphF_eq_Ff labels ml law,
    ← Xf_lawCDF T fRes_firstMoment.toStanding, ← Xf_lawCDF T fRes_firstMoment.toStanding,
    lawCDF_sub _ (sub_le_self _ hr), Measure.real, Measure.real,
    Measure.map_apply (mXf T fRes fRes_firstMoment.toStanding n) measurableSet_Ioc]
  rfl

/-- Transfer the canonical rate to any probability space carrying all finite
fair independent label patterns. No assumption on the rest of Ω is used. -/
theorem graph_of_rate
    (rateRes : ∀ (ν : Measure Lab) [IsProbabilityMeasure ν] (law : Fair ν),
      Kolmogorov (model ν law) fRes ψRes ∧ PathRate (model ν law) fRes ψRes)
    [IsProbabilityMeasure μ] (labels : Ω → Lab) (ml : Measurable labels)
    (iid : ∀ (u : Finset V) (b : Lab),
      μ.real {z | ∀ v ∈ u, labels z v = b v} = (1/2 : ℝ)^u.card) :
    GraphResults μ labels := by
  letI : IsProbabilityMeasure (μ.map labels) := isProbabilityMeasure_map ml.aemeasurable
  have pull (A : Set Lab) (ma : MeasurableSet A) :
      μ.real (labels ⁻¹' A) = (μ.map labels).real A := by
    rw [Measure.real, Measure.real, Measure.map_apply ml ma]
  have law : Fair (μ.map labels) := fun s b => (pull _ (mcyl s b)).symm.trans (iid s b)
  let T := model (μ.map labels) law
  have graph (n : ℕ) (z : Lab) : minimum n z = T.R n z := by
    rw [value, original _ law]
  obtain ⟨upper, ⟨K,hK,rank⟩, lower⟩ := sharp_tracking T fRes_thresholdCond
  obtain ⟨⟨C,hC,kol⟩,path⟩ := rateRes (μ.map labels) law
  obtain ⟨_,pinf,pzero⟩ := Network.paths labels ml iid
  refine ⟨T.U,T.mU,T.unitU,?_,?_,pinf,pzero,⟨K,hK,?_⟩,?_,⟨C,hC,?_⟩,?_⟩
  · intro q hq
    exact (pull _ (measurableSet_le T.mU measurable_const)).trans (T.uniform q hq)
  · filter_upwards [ae_of_ae_map ml.aemeasurable T.dichotomy] with z hz
    simp only [graph]
    exact hz
  · filter_upwards [ae_of_ae_map ml.aemeasurable rank] with z hz
    filter_upwards [hz] with n hn
    change |graphF μ labels n (Real.log (minimum n (labels z))) - T.U (labels z)| ≤ _
    rw [graphF_eq_Ff labels ml law, log_minimum_Xf _ law]
    exact hn
  · intro r hr
    obtain ⟨c,hc,lo⟩ := lower r hr
    obtain ⟨B,hB,up⟩ := upper r hr
    refine ⟨c,B,hc,hB,?_⟩
    intro n hn
    rw [graphQ_eq_Qf labels ml law n hr.le]
    exact ⟨lo n hn,up n hn⟩
  · filter_upwards [kol,eventually_gt_atTop (0 : ℕ)] with n hn hn'
    intro s
    rw [closedY_graphF μ labels hn', graphF_eq_Ff labels ml law, ← G_res_scaled hn' s]
    exact hn _
  · filter_upwards [ae_of_ae_map ml.aemeasurable path] with z hz
    obtain ⟨B,hB,he⟩ := hz
    refine ⟨B,hB,?_⟩
    filter_upwards [he] with n hn
    rw [log_minimum_Xf _ law, ← a_res]
    exact hn

end
end Critical.Main

end

section
open Filter Set MeasureTheory
open scoped Topology
namespace Critical.BetaRate
open Critical.Sharp
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (T : History μ)
  [IsProbabilityMeasure μ] {f ψ : ℝ → ℝ}

/-- Quantitative comparison on the original tree. The boundary may be
chosen arbitrarily among the (necessarily equal on Ioi 0) witnesses. -/
theorem rate (hf : ThresholdCond f) (hψ : Threshold f ψ) :
    Kolmogorov T f ψ ∧ PathRate T f ψ := by
  have hI := I_pos hf hψ
  have hi : BetaInput ψ := fun n hn =>
    ⟨betaLaw_prob (a_pos hI hn), lawCDF_betaLaw (a_pos hI hn)⟩
  have hd := defect hf hψ
  have ho := osc T hf hψ hI hi hd
  have hk := kolmogorov_bound T (kolmogorov_of_estimates T hf hψ hI hi hd ho)
  exact ⟨hk,path_of_kolmogorov T hf hI hk⟩

theorem rate_of_thresholdCond (hf : ThresholdCond f) :
    ∃ ψ, Threshold f ψ ∧ 0 < I ψ ∧ Kolmogorov T f ψ ∧ PathRate T f ψ := by
  obtain ⟨ψ,hψ⟩ := hf.threshold
  exact ⟨ψ,hψ,I_pos hf hψ,rate T hf hψ⟩

end Critical.BetaRate

namespace Critical.Main
open Critical.Canonical Critical.Sharp Critical.BetaRate

/-- Theorem 1. No input of a marginal limit theorem. -/
theorem theorem_main {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (labels : Ω → Lab) (ml : Measurable labels)
    (iid : ∀ (s : Finset V) (b : Lab),
      μ.real {z | ∀ v ∈ s, labels z v = b v} = (1/2 : ℝ)^s.card) :
    GraphResults μ labels :=
  graph_of_rate (fun ν _ law => rate (model ν law) fRes_thresholdCond threshold_res)
    labels ml iid

end Critical.Main

end
