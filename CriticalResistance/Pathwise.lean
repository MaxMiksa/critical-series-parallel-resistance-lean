import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Critical replacement resistance, Theorem 1

Entry points: Critical.Canonical.main, onOriginalSpace, concrete and unitFlow.
The finite cylinder law is instantiated below; U and the concentration
bound are derived, not parameters. No independence across depths is used.
-/
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace Critical

noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def c := Real.log 2
def w := Real.log (5/4)
lemma cpos : 0 < c := Real.log_pos (by norm_num)
lemma wpos : 0 < w := Real.log_pos (by norm_num)

def S (x y : ℝ) := Real.log (Real.exp x + Real.exp y)
def node (b : Bool) (x y : ℝ) := if b then S x y else -S (-x) (-y)
def sign (d : Bool) (x : ℝ) := if d then x else -x

lemma bounds (x y : ℝ) : max x y ≤ S x y ∧ S x y ≤ max x y + c := by
  have a := Real.exp_pos x
  have b := Real.exp_pos y
  have u := Real.exp_le_exp.mpr (le_max_left x y)
  have v := Real.exp_le_exp.mpr (le_max_right x y)
  unfold S c
  constructor
  · apply max_le
    · simpa using Real.log_le_log a (le_add_of_nonneg_right b.le)
    · simpa using Real.log_le_log b (le_add_of_nonneg_left a.le)
  · rw [← Real.exp_le_exp, Real.exp_log (by positivity), Real.exp_add,
        Real.exp_log (by norm_num : (0:ℝ) < 2)]
    linarith

lemma strong (d : Bool) (x y : ℝ) :
    max (sign d x) (sign d y) ≤ sign d (node d x y) := by
  cases d
  · simpa [sign,node] using (bounds (-x) (-y)).1
  · exact (bounds x y).1

lemma weak (d : Bool) (x y : ℝ) :
    min (sign d x) (sign d y) - c ≤ sign d (node (!d) x y) := by
  cases d
  · simp [sign,node]
    have h := (bounds x y).2
    simp only [min_def, max_def] at *
    split_ifs at * <;> linarith
  · simp [sign,node]
    have h := (bounds (-x) (-y)).2
    simp only [min_def, max_def] at *
    split_ifs at * <;> linarith

/-- Recursive access to *one* history. Rectangles separate the two
entire subtrees, not different statistics of one subtree. The canonical
instance derives both the rectangle and flip laws from finite cylinders. -/
structure History (μ : Measure Ω) where
  label : Ω → Bool
  left : Ω → Ω
  right : Ω → Ω
  ml : Measurable left
  mr : Measurable right
  mb : Measurable label
  rect : ∀ b A B, MeasurableSet A → MeasurableSet B →
    μ.real {z | label z = b ∧ left z ∈ A ∧ right z ∈ B} = μ.real A * μ.real B / 2
  flip : Ω → Ω
  law : ∀ A, MeasurableSet A → μ.real (flip ⁻¹' A) = μ.real A
  fb : ∀ z, label (flip z) = !(label z)
  fl : ∀ z, left (flip z) = flip (left z)
  fr : ∀ z, right (flip z) = flip (right z)

namespace History
variable (T : History μ) [IsProbabilityMeasure μ]

/-! ## Boolean polarization
Use the same finite-depth polynomials as the paper. The cross moment
at depths i and i+j gives a direct subsequence construction without a
martingale library. Only the auxiliary threshold uses this subsequence. -/
def gate (b : Bool) (x y : ℝ) := if b then x*y else 1-(1-x)*(1-y)
def H (q : ℝ) : ℕ → Ω → ℝ
  | 0, _ => q
  | n+1,z => gate (T.label z) (H q n (T.left z)) (H q n (T.right z))

section
omit [IsProbabilityMeasure μ]

lemma mH (q n) : Measurable (T.H q n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have a := ih.comp T.ml
    have b := ih.comp T.mr
    exact Measurable.ite (T.mb (measurableSet_singleton true))
      (a.mul b) (measurable_const.sub ((measurable_const.sub a).mul (measurable_const.sub b)))

lemma fH (q n) : (range (T.H q n)).Finite := by
  induction n with
  | zero =>
    apply (finite_singleton q).subset
    rintro _ ⟨z,rfl⟩; rfl
  | succ n ih =>
    apply ((ih.image2 (gate true) ih).union (ih.image2 (gate false) ih)).subset
    rintro _ ⟨z,rfl⟩
    cases h : T.label z
    · right; exact ⟨_,mem_range_self (T.left z),_,mem_range_self (T.right z),by simp [H,h]⟩
    · left; exact ⟨_,mem_range_self (T.left z),_,mem_range_self (T.right z),by simp [H,h]⟩

lemma unitH {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (n z) : T.H q n z ∈ Icc (0:ℝ) 1 := by
  induction n generalizing z with
  | zero => exact hq
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (T.left z)
    obtain ⟨u,v⟩ := ih (T.right z)
    cases e : T.label z <;> simp only [H,gate,e,Bool.false_eq_true,if_false,if_true,mem_Icc] <;>
      constructor <;> nlinarith

lemma increasing {q r : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (h : q ≤ r) (n z) : T.H q n z ≤ T.H r n z := by
  induction n generalizing z with
  | zero => exact h
  | succ n ih =>
    cases e : T.label z
    · simp only [H,gate,e,Bool.false_eq_true,if_false]
      exact sub_le_sub_left (mul_le_mul (sub_le_sub_left (ih _) _) (sub_le_sub_left (ih _) _)
        (sub_nonneg.mpr (T.unitH hr ..).2) (sub_nonneg.mpr (T.unitH hq ..).2)) _
    · exact (by rw [H,H,e]; exact mul_le_mul (ih _) (ih _) (T.unitH hq ..).1 (T.unitH hr ..).1)
end

lemma evalSum {ι : Type*} (s : Finset ι) (A : ι → Set Ω)
    (ma : ∀ i, MeasurableSet (A i)) (uniq : ∀ z, ∃! i, i ∈ s ∧ z ∈ A i)
    (f : Ω → ℝ) (v : ι → ℝ) (hv : ∀ i z, z ∈ A i → f z = v i) :
    (∫ z, f z ∂μ) = ∑ i ∈ s, μ.real (A i) * v i := by
  classical
  let k := fun i => (A i).indicator (fun _ => v i)
  have e : f = fun z => ∑ i ∈ s, k i z := by
    ext z
    obtain ⟨i,⟨hi,hz⟩,u⟩ := uniq z
    rw [Finset.sum_eq_single_of_mem i hi, hv i z hz]
    · simp [k,hz]
    · intro j hj h
      have e : z ∉ A j := fun g => h (u j ⟨hj,g⟩)
      simp [k,e]
  rw [e,integral_finset_sum _ (fun i _ => (integrable_const (v i)).indicator (ma i))]
  simp [k,integral_indicator_const _ (ma _)]

def err (q : ℝ) : ℕ → ℝ
  | 0 => q*(1-q)
  | n+1 => err q n - err q n ^ 2

def law2 (q : ℝ) (i j : ℕ) (f : ℝ → ℝ → ℝ) :=
  ∫ z, f (T.H q i z) (T.H q j z) ∂μ

def lawNext (f : ℝ → ℝ → ℝ) (x y a b : ℝ) :=
  (f (x*a) (y*b) + f (1-(1-x)*(1-a)) (1-(1-y)*(1-b)))/2

lemma update2 (q i j f) :
    T.law2 q (i+1) (j+1) f = T.law2 q i j (fun x y => T.law2 q i j (lawNext f x y)) := by
  let s := (T.fH q i).toFinset ×ˢ (T.fH q j).toFinset
  let p := fun z => (T.H q i z,T.H q j z)
  let A := fun u : ℝ × ℝ => {z | p z = u}
  have ma (u) : MeasurableSet (A u) :=
    ((T.mH q i).prodMk (T.mH q j)) (measurableSet_singleton u)
  have hp (z) : p z ∈ s := by simp [p,s,mem_range_self]
  have uniq (z) : ∃! u, u ∈ s ∧ z ∈ A u := ⟨_,⟨hp z,rfl⟩,fun _ h => Eq.symm h.2⟩
  have e (g) : T.law2 q i j g = ∑ u ∈ s, μ.real (A u) * g u.1 u.2 :=
    evalSum s A ma uniq _ (fun u => g u.1 u.2)
      (fun u z hz => congrArg (fun v : ℝ × ℝ => g v.1 v.2) (show p z = u from hz))
  let B := fun r : Bool × (ℝ × ℝ) × (ℝ × ℝ) =>
    {z | T.label z = r.1 ∧ T.left z ∈ A r.2.1 ∧ T.right z ∈ A r.2.2}
  let v := fun r : Bool × (ℝ × ℝ) × (ℝ × ℝ) =>
    f (gate r.1 r.2.1.1 r.2.2.1) (gate r.1 r.2.1.2 r.2.2.2)
  have mb' (r) : MeasurableSet (B r) :=
    (T.mb (measurableSet_singleton r.1)).inter ((T.ml (ma _)).inter (T.mr (ma _)))
  have u (z) : ∃! r, r ∈ (Finset.univ ×ˢ (s ×ˢ s)) ∧ z ∈ B r := by
    refine ⟨(T.label z,p (T.left z),p (T.right z)),⟨by simp [hp],rfl,rfl,rfl⟩,?_⟩
    rintro ⟨b,x,y⟩ ⟨_,h,l,r⟩
    exact Prod.ext h.symm (Prod.ext (Eq.symm l) (Eq.symm r))
  have hv (r z) (h : z ∈ B r) : f (T.H q (i+1) z) (T.H q (j+1) z) = v r := by
    obtain ⟨b,x,y⟩ := r
    obtain ⟨rfl,rfl,rfl⟩ := (show T.label z = b ∧ p (T.left z) = x ∧ p (T.right z) = y from h)
    rfl
  have a : T.law2 q (i+1) (j+1) f = _ := evalSum _ B mb' u _ v hv
  have b (r) : μ.real (B r) = μ.real (A r.2.1) * μ.real (A r.2.2)/2 := T.rect _ _ _ (ma _) (ma _)
  rw [a]
  simp_rw [b,e]
  simp only [Finset.sum_product,Fintype.sum_bool,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp [v,gate,lawNext]
  ring

variable {q : ℝ}
lemma intH (hq : q ∈ Icc (0:ℝ) 1) (i) : Integrable (T.H q i) μ :=
  (integrable_const (1:ℝ)).mono' (T.mH q i).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (T.unitH hq i z).1]
      exact (T.unitH hq i z).2)

lemma intHH (hq : q ∈ Icc (0:ℝ) 1) (i j) :
    Integrable (fun z => T.H q i z * T.H q j z) μ :=
  (T.intH hq i).mono' ((T.mH q i).mul (T.mH q j)).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      obtain ⟨a,b⟩ := T.unitH hq i z
      obtain ⟨u,v⟩ := T.unitH hq j z
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg a u)]
      nlinarith)

lemma mean (hq : q ∈ Icc (0:ℝ) 1) (i) : (∫ z, T.H q i z ∂μ) = q := by
  induction i with
  | zero => simp [H]
  | succ i ih =>
    change T.law2 q (i+1) (i+1) (fun x _ => x) = _
    rw [T.update2]
    have a (x y) : lawNext (fun x _ => x) x y = fun u _ => (x+u)/2 := by
      ext; unfold lawNext; ring
    simp only [a,law2,integral_div,integral_add (integrable_const _) (T.intH hq i),ih]
    simp [integral_add (T.intH hq i) (integrable_const _),ih,integral_div]

lemma poly (hq : q ∈ Icc (0:ℝ) 1) (i j) (a b c d : ℝ) :
    T.law2 q i j (fun x y => a + b*x + c*y + d*(x*y)) =
      a + b*q + c*q + d*T.law2 q i j (fun x y => x*y) := by
  have s := (integrable_const a).add ((T.intH hq i).const_mul b)
  have u := s.add ((T.intH hq j).const_mul c)
  simp only [Pi.add_def] at s u
  simp only [law2]
  rw [integral_add u ((T.intHH hq i j).const_mul d),
    integral_add s ((T.intH hq j).const_mul c),
    integral_add (integrable_const a) ((T.intH hq i).const_mul b)]
  simp [integral_const_mul,T.mean hq]

lemma mixed (hq : q ∈ Icc (0:ℝ) 1) (i j : ℕ) :
    T.law2 q i (i+j) (fun x y => x*y) = q - err q i := by
  induction i with
  | zero => simp [law2,H,integral_const_mul,T.mean hq,err]; ring
  | succ i ih =>
    rw [show i+1+j = i+j+1 by omega,T.update2]
    have e (x y : ℝ) : T.law2 q i (i+j) (lawNext (fun a b => a*b) x y) =
        (q-err q i)/2 + (err q i/2)*x + (err q i/2)*y + (1/2-err q i)*(x*y) := by
      have a : lawNext (fun a b => a*b) x y = fun a b =>
          x*y/2 + ((1-x)*y/2)*a + (x*(1-y)/2)*b + ((x*y+(1-x)*(1-y))/2)*(a*b) := by
        ext; unfold lawNext; ring
      rw [a,T.poly hq,ih]
      ring
    simp_rw [e]
    rw [T.poly hq,ih,err]
    ring

lemma errBound (hq : q ∈ Icc (0:ℝ) 1) (n : ℕ) :
    0 ≤ err q n ∧ err q n ≤ 1/((n:ℝ)+1) := by
  induction n with
  | zero =>
    obtain ⟨a,b⟩ := hq
    simp [err]
    constructor <;> nlinarith
  | succ n ih =>
    obtain ⟨a,b⟩ := ih
    rw [le_div_iff₀ (by positivity)] at b
    rw [err]
    push_cast
    have c : err q n ≤ 1 := by nlinarith [show (0:ℝ) ≤ n by positivity]
    constructor
    · nlinarith
    rw [le_div_iff₀ (by positivity)]
    have k := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr c)
    nlinarith [sq_nonneg (err q n)]

/-- Conditional mismatch for two Bernoulli parameters; its integral
is twice the uncertainty at the shallower depth. -/
def delta (q : ℝ) (i j : ℕ) (z : Ω) :=
  T.H q i z + T.H q j z - 2*(T.H q i z*T.H q j z)

omit [IsProbabilityMeasure μ] in
lemma dpos (hq : q ∈ Icc (0:ℝ) 1) (i j z) : 0 ≤ T.delta q i j z := by
  obtain ⟨a,b⟩ := T.unitH hq i z
  obtain ⟨u,v⟩ := T.unitH hq j z
  unfold delta
  nlinarith

lemma vanish (hq : q ∈ Icc (0:ℝ) 1) (j : ℕ → ℕ) :
    ∀ᵐ z ∂μ, Tendsto (fun k : ℕ => T.delta q (2^k) (2^k+j k) z) atTop (𝓝 0) := by
  let F := fun k : ℕ => T.delta q (2^k) (2^k+j k)
  have a (k) : Measurable (F k) :=
    ((T.mH ..).add (T.mH ..)).sub (measurable_const.mul ((T.mH ..).mul (T.mH ..)))
  have b (k) : Integrable (F k) μ :=
    ((T.intH hq _).add (T.intH hq _)).sub ((T.intHH hq _ _).const_mul _)
  have e (k) : (∫ z, F k z ∂μ) = 2 * err q (2^k) := by
    have u := (T.intH hq (2^k)).add (T.intH hq (2^k+j k))
    simp only [Pi.add_def] at u
    unfold F delta
    rw [integral_sub u ((T.intHH hq _ _).const_mul 2),
      integral_add (T.intH hq _) (T.intH hq _),integral_const_mul,T.mean hq,T.mean hq]
    have m := T.mixed hq (2^k) (j k)
    simp only [law2] at m
    linarith
  have u : Summable (fun k => ∫ z, F k z ∂μ) := by
    simp_rw [e]
    apply Summable.mul_left
    apply Summable.of_nonneg_of_le (fun k => (errBound hq _).1) _
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    intro k
    apply (errBound hq _).2.trans
    push_cast
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have pos (k z) : 0 ≤ F k z := T.dpos hq ..
  have m (k) : Measurable (fun z => ENNReal.ofReal (F k z)) := (a k).ennreal_ofReal
  have l : (∫⁻ z, ∑' k, ENNReal.ofReal (F k z) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun k => (m k).aemeasurable)]
    simp_rw [← fun k => ofReal_integral_eq_lintegral_ofReal (b k) (Eventually.of_forall (pos k))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg (pos k)) u]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum m) l] with z hz
  have h := ENNReal.summable_toReal hz.ne
  simp only [ENNReal.toReal_ofReal (pos _ z)] at h
  exact h.tendsto_atTop_zero

def hit (q : ℝ) := {z | Tendsto (fun k : ℕ => T.H q (2^k) z) atTop (𝓝 1)}

omit [IsProbabilityMeasure μ] in
lemma mhit (q) : MeasurableSet (T.hit q) :=
  measurableSet_tendsto (𝓝 1) (fun k => T.mH q (2^k))

lemma polar (hq : q ∈ Icc (0:ℝ) 1) :
    ∀ᵐ z ∂μ, Tendsto (fun k : ℕ => T.H q (2^k) z) atTop
      (𝓝 ((T.hit q).indicator 1 z)) := by
  filter_upwards [T.vanish hq (fun k => 2^k)] with z hz
  let f := fun k : ℕ => T.H q (2^k) z
  have e : Tendsto (fun k => f k + f (k+1) - 2*(f k*f (k+1))) atTop (𝓝 0) := by
    simpa only [f,pow_succ,mul_two,delta] using hz
  have u (k) : 0 ≤ f k ∧ f k ≤ 1 := T.unitH hq _ _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (e.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  have s (k) (h : N ≤ k) : 1/2 < f k ↔ 1/2 < f (k+1) := by
    have a : f k + f (k+1) - 2*(f k*f (k+1)) < 1/2 := hN k h
    constructor <;> intro g <;> apply lt_of_not_ge <;> intro b <;> nlinarith
  have v (k) (hk : N ≤ k) : 1/2 < f N ↔ 1/2 < f k := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact ih.trans (s k hk)
  by_cases h : 1/2 < f N
  · have a : Tendsto f atTop (𝓝 1) := by
      have p := tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))
      have b := p.sub e
      rw [sub_zero] at b
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b p ?_ (Eventually.of_forall fun k => (u k).2)
      filter_upwards [eventually_ge_atTop N] with k hk
      nlinarith [(v k hk).mp h,(u (k+1)).2]
    rw [indicator_of_mem (show z ∈ T.hit q from a)]
    exact a
  · have a : Tendsto f atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
        (Eventually.of_forall fun k => (u k).1) ?_
      filter_upwards [eventually_ge_atTop N] with k hk
      nlinarith [le_of_not_gt (mt (v k hk).mpr h),(u (k+1)).1]
    have b : z ∉ T.hit q := fun g => zero_ne_one (tendsto_nhds_unique a g)
    simp only [indicator_of_not_mem b]
    exact a

lemma hitMass (hq : q ∈ Icc (0:ℝ) 1) : μ.real (T.hit q) = q := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1:ℝ))
    (fun k : ℕ => (T.mH q (2^k)).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (T.unitH hq _ _).1]
      exact (T.unitH hq _ _).2) (T.polar hq)
  simp only [T.mean hq,integral_indicator_one (T.mhit q)] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

lemma shifted (hq : q ∈ Icc (0:ℝ) 1) :
    ∀ᵐ z ∂μ, Tendsto (fun k : ℕ => T.H q (2^k+1) z) atTop
      (𝓝 ((T.hit q).indicator 1 z)) := by
  filter_upwards [T.polar hq,T.vanish hq (fun _ => 1)] with z a b
  have l := a.sub b
  have u := a.add b
  rw [sub_zero] at l
  rw [add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l u
  · intro k
    obtain ⟨h,g⟩ := T.unitH hq (2^k) z
    obtain ⟨r,s⟩ := T.unitH hq (2^k+1) z
    dsimp [delta]; nlinarith
  · intro k
    obtain ⟨h,g⟩ := T.unitH hq (2^k) z
    obtain ⟨r,s⟩ := T.unitH hq (2^k+1) z
    dsimp [delta]; nlinarith

lemma liftAE {p : Ω → Prop} (hp : ∀ᵐ z ∂μ, p z) :
    ∀ᵐ z ∂μ, p (T.left z) ∧ p (T.right z) := by
  obtain ⟨A,ha,ma,za⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let L := fun b => {z | T.label z = b ∧ T.left z ∈ A ∧ T.right z ∈ (univ : Set Ω)}
  let R := fun b => {z | T.label z = b ∧ T.left z ∈ (univ : Set Ω) ∧ T.right z ∈ A}
  have a (b) : μ (L b) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    unfold L
    rw [T.rect _ _ _ ma MeasurableSet.univ,(measureReal_eq_zero_iff (measure_ne_top μ A)).mpr za]
    ring
  have r (b) : μ (R b) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    unfold R
    rw [T.rect _ _ _ MeasurableSet.univ ma,(measureReal_eq_zero_iff (measure_ne_top μ A)).mpr za]
    ring
  have e : μ (⋃ b, L b ∪ R b) = 0 := measure_iUnion_null fun b => measure_union_null (a b) (r b)
  apply ae_iff.mpr
  apply measure_mono_null _ e
  intro z hz
  apply mem_iUnion.mpr
  refine ⟨T.label z,?_⟩
  by_cases l : p (T.left z)
  · exact .inr ⟨rfl,mem_univ _,ha (fun h => hz ⟨l,h⟩)⟩
  · exact .inl ⟨rfl,ha l,mem_univ _⟩

lemma hitRule (hq : q ∈ Icc (0:ℝ) 1) :
    ∀ᵐ z ∂μ, z ∈ T.hit q ↔ if T.label z then T.left z ∈ T.hit q ∧ T.right z ∈ T.hit q
      else T.left z ∈ T.hit q ∨ T.right z ∈ T.hit q := by
  filter_upwards [T.shifted hq,T.liftAE (T.polar hq)] with z h g
  have p := tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))
  have e : (T.hit q).indicator 1 z =
      gate (T.label z) ((T.hit q).indicator 1 (T.left z)) ((T.hit q).indicator 1 (T.right z)) := by
    apply tendsto_nhds_unique h
    simp only [H,gate]
    cases t : T.label z
    · exact p.sub ((p.sub g.1).mul (p.sub g.2))
    · exact g.1.mul g.2
  cases b : T.label z <;> by_cases u : z ∈ T.hit q <;> by_cases l : T.left z ∈ T.hit q <;>
    by_cases r : T.right z ∈ T.hit q <;> norm_num [gate,b,u,l,r] at e ⊢

section
omit [IsProbabilityMeasure μ]

lemma nested {r : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1)
    (h : q ≤ r) : T.hit q ⊆ T.hit r := by
  intro z hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hz tendsto_const_nhds
    (fun _ => T.increasing hq hr h _ z) (fun _ => (T.unitH hr _ z).2)

def cuts (z : Ω) : Set ℝ := {a | ∃ r : ℚ, a = r ∧ a ∈ Icc (0:ℝ) 1 ∧ z ∈ T.hit a}
def U (z : Ω) := sInf (T.cuts z)
lemma cutsOne (z : Ω) : (1:ℝ) ∈ T.cuts z := by
  have a (n z) : T.H 1 n z = 1 := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih => simp [H,gate,ih]
  refine ⟨1,by norm_num,by norm_num,?_⟩
  unfold hit
  simp [a,tendsto_const_nhds]
lemma cutsBdd (z) : (0:ℝ) ∈ lowerBounds (T.cuts z) := by
  rintro _ ⟨_,_,h,_⟩; exact h.1
lemma unitU (z) : T.U z ∈ Icc (0:ℝ) 1 :=
  ⟨le_csInf ⟨_,T.cutsOne z⟩ (T.cutsBdd z),csInf_le ⟨_,T.cutsBdd z⟩ (T.cutsOne z)⟩

lemma cutLt (z) (t : ℝ) : T.U z < t ↔
    ∃ r : ℚ, (r:ℝ) ∈ Icc (0:ℝ) 1 ∧ r < t ∧ z ∈ T.hit r := by
  rw [U,csInf_lt_iff ⟨_,T.cutsBdd z⟩ ⟨_,T.cutsOne z⟩]
  constructor
  · rintro ⟨_,⟨r,rfl,h,g⟩,e⟩; exact ⟨r,h,e,g⟩
  · rintro ⟨r,h,e,g⟩; exact ⟨_,⟨r,rfl,h,g⟩,e⟩

lemma mU : Measurable T.U := by
  apply measurable_of_Iio
  intro t
  have e : T.U ⁻¹' Iio t =
      ⋃ r : ℚ, ⋃ (_ : (r:ℝ) ∈ Icc (0:ℝ) 1), ⋃ (_ : (r:ℝ) < t), T.hit r := by
    ext z
    simp [T.cutLt,and_left_comm]
  rw [e]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => T.mhit _
end

omit [IsProbabilityMeasure μ] in
lemma ltHit (hq : q ∈ Icc (0:ℝ) 1) {z} (h : T.U z < q) : z ∈ T.hit q := by
  obtain ⟨r,a,b,c⟩ := (T.cutLt z q).mp h
  exact T.nested a hq b.le c

omit [IsProbabilityMeasure μ] in
lemma hitLe (r : ℚ) (hr : (r:ℝ) ∈ Icc (0:ℝ) 1) {z} (h : z ∈ T.hit r) :
    T.U z ≤ r :=
  csInf_le ⟨_,T.cutsBdd z⟩ (show (r:ℝ) ∈ T.cuts z from ⟨r,rfl,hr,h⟩)

lemma uniform (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : μ.real {z | T.U z ≤ q} = q := by
  apply le_antisymm
  · apply le_of_not_gt
    intro g
    obtain ⟨t,a,b⟩ := exists_between g
    have h : t ∈ Icc (0:ℝ) 1 := ⟨hq.1.trans a.le,b.le.trans measureReal_le_one⟩
    have u : {z | T.U z ≤ q} ⊆ T.hit t := fun z hz =>
      T.ltHit h (lt_of_le_of_lt (show T.U z ≤ q from hz) a)
    exact (not_le.mpr b) ((measureReal_mono u).trans (T.hitMass h).le)
  · apply le_of_not_gt
    intro g
    obtain ⟨r,a,b⟩ := exists_rat_btwn g
    have h : (r:ℝ) ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg.trans a.le,b.le.trans hq.2⟩
    have u : T.hit r ⊆ {z | T.U z ≤ q} := fun _ hz => (T.hitLe r h hz).trans b.le
    exact (not_le.mpr a) ((T.hitMass h).ge.trans (measureReal_mono u))

lemma ratOrder {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : ∀ r : ℚ, (r:ℝ) ∈ Icc (0:ℝ) 1 → a < r → b ≤ r) : b ≤ a := by
  apply le_of_not_gt
  intro p
  obtain ⟨r,l,u⟩ := exists_rat_btwn p
  exact (not_le.mpr u) (h r ⟨ha.trans l.le,u.le.trans hb⟩ l)

lemma rootRule : ∀ᵐ z ∂μ, T.U z = if T.label z then max (T.U (T.left z)) (T.U (T.right z))
    else min (T.U (T.left z)) (T.U (T.right z)) := by
  have h : ∀ᵐ z ∂μ, ∀ r : ℚ, (r:ℝ) ∈ Icc (0:ℝ) 1 →
      (z ∈ T.hit r ↔ if T.label z then T.left z ∈ T.hit r ∧ T.right z ∈ T.hit r
        else T.left z ∈ T.hit r ∨ T.right z ∈ T.hit r) := by
    simp only [ae_all_iff]
    exact fun _ hr => T.hitRule hr
  filter_upwards [h] with z hz
  have a := T.unitU z
  have b := T.unitU (T.left z)
  have c := T.unitU (T.right z)
  cases e : T.label z <;> simp only [e,Bool.false_eq_true,if_false,if_true] at hz ⊢
  · apply le_antisymm
    · apply ratOrder (le_min b.1 c.1) a.2
      intro r hr l
      exact T.hitLe r hr ((hz r hr).mpr ((min_lt_iff.mp l).imp (T.ltHit hr) (T.ltHit hr)))
    · apply ratOrder a.1 ((min_le_left _ _).trans b.2)
      intro r hr l
      exact min_le_iff.mpr (((hz r hr).mp (T.ltHit hr l)).imp (T.hitLe r hr) (T.hitLe r hr))
  · apply le_antisymm
    · apply ratOrder (b.1.trans (le_max_left _ _)) a.2
      intro r hr l
      exact T.hitLe r hr ((hz r hr).mpr ⟨T.ltHit hr (max_lt_iff.mp l).1,
        T.ltHit hr (max_lt_iff.mp l).2⟩)
    · apply ratOrder a.1 (max_le b.2 c.2)
      intro r hr l
      obtain ⟨u,v⟩ := (hz r hr).mp (T.ltHit hr l)
      exact max_le (T.hitLe r hr u) (T.hitLe r hr v)
end History

namespace History
variable (T : History μ)
/-! ## Electrical recursion and the two one-sided events
Direction true uses X ≤ t, U > q. False reflects X, but uses U ≤ q,
including equality. The unreflected statement is AB. -/
def X : ℕ → Ω → ℝ
  | 0, _ => 0
  | n+1, z => node (T.label z) (X n (T.left z)) (X n (T.right z))

def R (n : ℕ) (z : Ω) := Real.exp (T.X n z)

lemma circuit (n : ℕ) (z : Ω) :
    T.R (n+1) z = if T.label z then T.R n (T.left z) + T.R n (T.right z)
    else ((T.R n (T.left z))⁻¹ + (T.R n (T.right z))⁻¹)⁻¹ := by
  cases h : T.label z <;> simp [R,X,h,node,S,Real.exp_neg,Real.exp_log (by positivity :
    0 < Real.exp (T.X n (T.left z)) + Real.exp (T.X n (T.right z)))]
  rw [Real.exp_log (by positivity)]

lemma mx (n : ℕ) : Measurable (T.X n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have a := ih.comp T.ml
    have b := ih.comp T.mr
    exact Measurable.ite (T.mb (measurableSet_singleton true))
      (a.exp.add b.exp).log (a.neg.exp.add b.neg.exp).log.neg

lemma negX (n : ℕ) (z : Ω) : T.X n (T.flip z) = -T.X n z := by
  induction n generalizing z with
  | zero => simp [X]
  | succ n ih => cases h : T.label z <;> simp [X,T.fb,T.fl,T.fr,ih,node,h]

def low (d : Bool) (n : ℕ) (t : ℝ) := {z | sign d (T.X n z) ≤ t}
def side (d : Bool) (q : ℝ) := {z | if d then q < T.U z else T.U z ≤ q}
def bad (d : Bool) (n : ℕ) (t q : ℝ) := T.low d n t ∩ T.side d q

lemma mlow (d n t) : MeasurableSet (T.low d n t) := by
  cases d
  · exact measurableSet_le (T.mx n).neg measurable_const
  · exact measurableSet_le (T.mx n) measurable_const

lemma mside (d q) : MeasurableSet (T.side d q) := by
  cases d
  · exact measurableSet_le T.mU measurable_const
  · exact measurableSet_lt measurable_const T.mU

variable [IsProbabilityMeasure μ]

lemma sideMass (d q) (hq : q ∈ Icc (0:ℝ) 1) :
    μ.real (T.side d q) = if d then 1-q else q := by
  cases d
  · exact T.uniform q hq
  · have e : T.side true q = (T.side false q)ᶜ := by ext; simp [side]
    rw [e, measureReal_compl (T.mside ..), measureReal_univ_eq_one]
    simp [side,T.uniform q hq]

def pair (b : Bool) (A B : Set Ω) :=
  {z | T.label z = b ∧ T.left z ∈ A ∧ T.right z ∈ B}

def eitherPair (b : Bool) (A B : Set Ω) := T.pair b A B ∪ T.pair b B A

omit [IsProbabilityMeasure μ] in
lemma pairBound (b A B) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    μ.real (T.eitherPair b A B) ≤ μ.real A * μ.real B := by
  apply (measureReal_union_le ..).trans
  unfold pair
  rw [T.rect b A B ha hb,T.rect b B A hb ha]
  exact le_of_eq (by ring)

lemma cover (d n t q) :
    T.bad d (n+1) t q ≤ᶠ[ae μ]
      (T.eitherPair d (T.low d n t) (T.bad d n (t+c) q) ∪
      T.eitherPair (!d) (T.side d q) (T.bad d n (t+c) q) : Set Ω) := by
  filter_upwards [T.rootRule] with z hz
  rintro ⟨hx,hu⟩
  change sign d (node (T.label z) (T.X n (T.left z)) (T.X n (T.right z))) ≤ t at hx
  by_cases h : T.label z = d
  · rw [h] at hx hz
    have a := max_le_iff.mp ((strong d _ _).trans hx)
    have b : T.left z ∈ T.side d q ∨ T.right z ∈ T.side d q := by
      cases d <;> simp [side,hz] at hu ⊢ <;> exact hu
    left
    rcases b with l|r
    · exact Or.inr ⟨h,⟨a.1.trans (le_add_of_nonneg_right cpos.le),l⟩,a.2⟩
    · exact Or.inl ⟨h,a.1,⟨a.2.trans (le_add_of_nonneg_right cpos.le),r⟩⟩
  · have g : T.label z = !d := by cases d <;> cases e : T.label z <;> simp_all
    rw [g] at hx hz
    have a := min_le_iff.mp (sub_le_iff_le_add.mp ((weak d _ _).trans hx))
    have b : T.left z ∈ T.side d q ∧ T.right z ∈ T.side d q := by
      cases d <;> simp [side,hz] at hu ⊢ <;> exact hu
    right
    rcases a with l|r
    · exact Or.inr ⟨g,⟨l,b.1⟩,b.2⟩
    · exact Or.inl ⟨g,b.1,⟨r,b.2⟩⟩

theorem comparison (d n t q) :
    μ.real (T.bad d (n+1) t q) ≤
      (μ.real (T.low d n t) + μ.real (T.side d q)) * μ.real (T.bad d n (t+c) q) := by
  have m := (T.mlow d n (t+c)).inter (T.mside d q)
  rw [add_mul]
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae (T.cover d n t q))).trans
    ((measureReal_union_le ..).trans (add_le_add (T.pairBound d _ _ (T.mlow ..) m)
      (T.pairBound (!d) _ _ (T.mside ..) m)))

theorem AB (n : ℕ) (t q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    μ.real {z | T.X (n+1) z ≤ t ∧ q < T.U z} ≤
     (μ.real {z | T.X n z ≤ t} + 1 - q) * μ.real {z | T.X n z ≤ t+c ∧ q < T.U z} ∧
    μ.real {z | t ≤ T.X (n+1) z ∧ T.U z ≤ q} ≤
     (μ.real {z | t ≤ T.X n z} + q) * μ.real {z | t-c ≤ T.X n z ∧ T.U z ≤ q} := by
  have a := T.comparison true n t q
  have b := T.comparison false n (-t) q
  rw [T.sideMass true q hq] at a
  rw [T.sideMass false q hq] at b
  constructor
  · rw [add_sub_assoc]
    exact a
  · rw [show -t+c = -(t-c) by ring] at b
    simpa [bad,low,side,sign,Set.setOf_and,add_comm] using b

omit [IsProbabilityMeasure μ] in
lemma symmetry (d n t) :
    μ.real (T.low d n t) = μ.real (T.low true n t) := by
  cases d
  · rw [← T.law _ (T.mlow true n t)]
    simp [low,sign,Set.preimage,T.negX]
  · rfl

lemma start (n) : μ.real (T.low true n (-w)) ≤ 1/2 := by
  have h := measureReal_union_add_inter (μ := μ) (s := T.low true n (-w))
    (T.mlow false n (-w))
  have e : T.low true n (-w) ∩ T.low false n (-w) = ∅ := by
    ext z
    simp [low,sign]
    intro h₁
    linarith [wpos]
  have a : μ.real (T.low true n (-w) ∪ T.low false n (-w)) ≤ 1 := measureReal_le_one
  rw [e, measureReal_empty,T.symmetry false] at h
  linarith

/-! ## From the window estimate to uniform contraction
Mass is the sixth-power form of the estimate, discharged by sixth below. -/
def window (n : ℕ) (t : ℝ) := {z | t-w < T.X n z ∧ T.X n z ≤ t}

def Mass (C : ℝ) := ∀ (n : ℕ), 1 ≤ n → ∀ t, (n:ℝ) * μ.real (T.window n t) ^ 6 ≤ C ^ 6

lemma sweep (n : ℕ) (b : ℝ) (hb : ∀ t, μ.real (T.window n t) ≤ b)
    (j : ℕ) : μ.real (T.low true n (-w+j*w)) ≤ 1/2 + j*b := by
  induction j with
  | zero => simpa using T.start n
  | succ j ih =>
    have h : T.low true n (-w+↑(j+1)*w) ⊆
        T.low true n (-w+j*w) ∪ T.window n (-w+↑(j+1)*w) := by
      intro z hz
      simp only [low,sign,window,mem_setOf_eq,mem_union,if_true] at *
      by_cases p : T.X n z ≤ -w+j*w
      · exact .inl p
      · exact .inr ⟨by push_cast; linarith, hz⟩
    refine (measureReal_mono h).trans ((measureReal_union_le ..).trans ?_)
    apply (add_le_add ih (hb _)).trans
    push_cast
    exact le_of_eq (by ring)

omit [IsProbabilityMeasure μ] in
lemma smallWindow {C : ℝ} (hc : 0 ≤ C) (hm : T.Mass C)
    (k m : ℕ) (hk : 2 ≤ k) (h : k^12 ≤ m+k) (t : ℝ) :
    μ.real (T.window m t) ≤ 2*C/(k:ℝ)^2 := by
  have p : 2*k ≤ k^12 := calc
    _ ≤ k^2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have a : (k:ℝ)^12 ≤ 2*m := by exact_mod_cast (by omega : k^12 ≤ 2*m)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by positivity)
  calc
    _ = (k:ℝ)^12 * μ.real (T.window m t)^6 := by ring
    _ ≤ 2*m * μ.real (T.window m t)^6 := mul_le_mul_of_nonneg_right a (by positivity)
    _ ≤ (2*C)^6 := by nlinarith [hm m (by omega) t,show 0 ≤ C^6 by positivity]

lemma uniformLow {C : ℝ} (hc : 0 ≤ C) (hm : T.Mass C)
    (M : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, k^12 ≤ m+k → ∀ d t, t ≤ M+k*c →
      μ.real (T.low d m t) ≤ 1/2 + δ := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (((M:ℝ)+w+c)/w)
  rw [div_lt_iff₀ wpos] at hJ
  obtain ⟨K,hK⟩ := exists_nat_gt ((J:ℝ)*2*C/δ)
  rw [div_lt_iff₀ hδ] at hK
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop K] with k hk hk'
  intro m h d t ht
  have p : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have kp : 0 < (k:ℝ) := by linarith
  have q : (K:ℝ) ≤ k := by exact_mod_cast hk'
  have a : t ≤ -w+↑(J*k)*w := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hJ.le kp.le,
      mul_le_mul_of_nonneg_right p (show 0 ≤ (M:ℝ)+w from add_nonneg (by positivity) wpos.le)]
  rw [T.symmetry]
  have l : T.low true m t ⊆ T.low true m (-w+↑(J*k)*w) := fun _ hz => le_trans hz a
  refine (measureReal_mono l).trans ((T.sweep m _ (T.smallWindow hc hm k m hk h) (J*k)).trans ?_)
  apply add_le_add_left
  push_cast
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right
    (hK.le.trans (mul_le_mul_of_nonneg_right q hδ.le)) kp.le]

theorem iterate (d : Bool) (q ρ : ℝ) (hr : 0 ≤ ρ) (m k : ℕ) (t : ℝ)
    (h : ∀ i : ℕ, m ≤ i → ∀ s, s ≤ t+k*c →
      μ.real (T.low d i s) + μ.real (T.side d q) ≤ ρ) :
    μ.real (T.bad d (m+k) t q) ≤ ρ^k := by
  induction k generalizing t with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ k ih =>
    rw [pow_succ']
    apply (T.comparison d (m+k) t q).trans
    refine mul_le_mul (h _ (by omega) t (le_add_of_nonneg_right
      (mul_nonneg (by positivity) cpos.le))) (ih (t+c) ?_) measureReal_nonneg hr
    intro i hi s hs
    apply h i hi s
    push_cast
    linarith

theorem contraction {C : ℝ} (hc : 0 ≤ C) (hm : T.Mass C)
    (d : Bool) (M : ℕ) (q : ℝ) (h : μ.real (T.side d q) < 1/2) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k^12 ≤ n →
      μ.real (T.bad d n M q) ≤ (1-(1/2-μ.real (T.side d q))/2)^k := by
  filter_upwards [T.uniformLow hc hm M ((1/2-μ.real (T.side d q))/2)
    (by linarith)] with k hk
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_self_pow (by decide : 12 ≠ 0) k).trans hn)
  rw [Nat.add_comm k m]
  apply T.iterate
  · linarith [show 0 ≤ μ.real (T.side d q) from measureReal_nonneg]
  intro i hi s hs
  linarith [hk i (by omega) d s hs]

end History

/-- Integer twelfth root, characterized by blockSpec. -/
def block (n : ℕ) := Nat.findGreatest (fun k => k^12 ≤ n) n

lemma blockSpec (n : ℕ) : block n ^ 12 ≤ n ∧ n < (block n + 1)^12 := by
  constructor
  · exact Nat.findGreatest_spec (P := fun k => k^12 ≤ n) (Nat.zero_le n) (by simp : (0:ℕ)^12 ≤ n)
  · apply lt_of_not_ge
    intro h
    exact Nat.findGreatest_is_greatest (P := fun k => k^12 ≤ n)
      (Nat.lt_succ_self (block n)) ((Nat.le_self_pow (by decide : 12 ≠ 0) _).trans h) h

lemma blockTop : Tendsto block atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (k^12)] with n hn
  exact Nat.le_findGreatest ((Nat.le_self_pow (by decide : 12 ≠ 0) k).trans hn) hn

lemma sumBlocks (b L : ℕ → ℕ) (hb : ∀ n, n < L (b n)) (g : ℕ → ℝ)
    (hg : ∀ k, 0 ≤ g k) (hs : Summable fun k => (L k:ℝ) * g k) :
    Summable (fun n => g (b n)) := by
  let f : (Σ k : ℕ, Fin (L k)) → ℝ := fun p => g p.1
  let i : ℕ → (Σ k : ℕ, Fin (L k)) := fun n => ⟨b n,⟨n,hb n⟩⟩
  have hi : Function.Injective i := fun _ _ h => congrArg (fun p => p.2.val) h
  have hf : Summable f := by
    refine (summable_sigma_of_nonneg (fun p => hg p.1)).2 ⟨fun k =>
      (hasSum_fintype _).summable, ?_⟩
    simpa only [f,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      using hs
  exact hf.comp_injective hi

theorem stretched {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable (fun n : ℕ => ρ ^ block n) := by
  refine sumBlocks block (fun k => (k+1)^12) (fun n => (blockSpec n).2) (fun k => ρ^k)
    (pow_nonneg h0) ?_
  have s := (summable_pow_mul_geometric_of_norm_lt_one 12
    (show ‖ρ‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg h0])).mul_left (2^12)
  apply Summable.of_norm_bounded_eventually_nat _ s
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  push_cast
  have a : (1:ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ ≤ (2*(k:ℝ))^12 * ρ^k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
    _ = _ := by ring

namespace History
variable (T : History μ) [IsProbabilityMeasure μ]

/-! ## All depths on the same sample point -/
theorem summableBad {C : ℝ} (hc : 0 ≤ C) (hm : T.Mass C)
    (d : Bool) (M : ℕ) (q : ℝ) (h : μ.real (T.side d q) < 1/2) :
    Summable (fun n => μ.real (T.bad d n M q)) := by
  have p : 0 ≤ μ.real (T.side d q) := measureReal_nonneg
  let ρ := 1-(1/2-μ.real (T.side d q))/2
  apply Summable.of_norm_bounded_eventually_nat _
    (stretched (ρ := ρ) (by unfold ρ; linarith) (by unfold ρ; linarith))
  filter_upwards [blockTop.eventually (T.contraction hc hm d M q h)] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact hn n (blockSpec n).1

theorem rare {C : ℝ} (hc : 0 ≤ C) (hm : T.Mass C)
    (d : Bool) (M : ℕ) (q : ℝ) (h : μ.real (T.side d q) < 1/2) :
    ∀ᵐ z ∂μ, ∀ᶠ n in atTop, z ∉ T.bad d n M q := by
  apply ae_eventually_not_mem
  have e := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg)
    (T.summableBad hc hm d M q h)
  simp only [ofReal_measureReal (measure_ne_top μ _)] at e
  rw [← e]
  exact ENNReal.ofReal_ne_top

lemma below : μ.real {z | T.U z < 1/2} = 1/2 := by
  have h := T.uniform (1/2) (by norm_num)
  apply le_antisymm
  · exact (measureReal_mono (show {z | T.U z < 1/2} ⊆ {z | T.U z ≤ 1/2}
      from fun z hz => (show T.U z < 1/2 from hz).le)).trans h.le
  · apply le_of_not_gt
    intro a
    have b : 0 ≤ μ.real {z | T.U z < 1/2} := measureReal_nonneg
    obtain ⟨q,hq,g⟩ := exists_between a
    have p := T.uniform q ⟨by linarith,by linarith⟩
    exact (not_le.mpr hq) (p.ge.trans (measureReal_mono
      (show {z | T.U z ≤ q} ⊆ {z | T.U z < 1/2} from fun z hz => lt_of_le_of_lt (show T.U z ≤ q from hz) g)))

lemma noTie : ∀ᵐ z ∂μ, T.U z ≠ 1/2 := by
  have e : {z | T.U z ≤ 1/2} \ {z | T.U z < 1/2} = {z | T.U z = 1/2} := by
    ext z
    simp [le_antisymm_iff]
  rw [ae_iff]
  simp only [not_not,← e]
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  rw [measureReal_diff (show {z | T.U z < 1/2} ⊆ {z | T.U z ≤ 1/2} from
      fun z hz => (show T.U z < 1/2 from hz).le) (measurableSet_lt T.mU measurable_const),
    T.below,T.uniform _ (by norm_num)]
  norm_num

theorem paths {C : ℝ} (hc : 0 ≤ C) (hm : T.Mass C) :
    ∀ᵐ z ∂μ, (Tendsto (fun n => T.R n z) atTop atTop ↔ 1/2 < T.U z) ∧
      (Tendsto (fun n => T.R n z) atTop (𝓝 0) ↔ T.U z < 1/2) := by
  have allCuts : ∀ᵐ z ∂μ, ∀ (d : Bool) (M : ℕ) (q : ℚ),
      μ.real (T.side d q) < 1/2 → ∀ᶠ n in atTop, z ∉ T.bad d n M q := by
    simp only [ae_all_iff]
    intro d M q h
    exact T.rare hc hm d M q h
  filter_upwards [allCuts,T.noTie] with z hz hz'
  rcases lt_or_gt_of_ne hz' with l|r
  · obtain ⟨q,hq,g⟩ := exists_rat_btwn (show max (T.U z) 0 < 1/2 by
      rw [max_lt_iff]; exact ⟨l,by norm_num⟩)
    obtain ⟨a,b⟩ := max_lt_iff.mp hq
    have p : μ.real (T.side false q) < 1/2 := by
      rw [T.sideMass false q ⟨b.le,by linarith⟩]; exact g
    have u : Tendsto (fun n => T.X n z) atTop atBot := by
      apply tendsto_atBot.2
      intro t
      obtain ⟨M,hM⟩ := exists_nat_gt (-t)
      filter_upwards [hz false M q p] with n hn
      apply le_of_not_gt
      intro h
      exact hn ⟨show -T.X n z ≤ M by linarith,a.le⟩
    have v : Tendsto (fun n => T.R n z) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp u
    simp only [and_self,iff_true,iff_false,false_iff,true_iff,v,not_tendsto_atTop_of_tendsto_nhds v,l,not_lt.mpr l.le]
  · obtain ⟨q,g,hq⟩ := exists_rat_btwn (show 1/2 < min (T.U z) 1 by
      rw [lt_min_iff]; exact ⟨r,by norm_num⟩)
    obtain ⟨a,b⟩ := lt_min_iff.mp hq
    have p : μ.real (T.side true q) < 1/2 := by
      rw [T.sideMass true q ⟨by linarith,b.le⟩]; simp; linarith
    have u : Tendsto (fun n => T.X n z) atTop atTop := by
      apply tendsto_atTop.2
      intro t
      obtain ⟨M,hM⟩ := exists_nat_gt t
      filter_upwards [hz true M q p] with n hn
      apply le_of_not_gt
      intro h
      exact hn ⟨show T.X n z ≤ M by linarith,a⟩
    have v : Tendsto (fun n => T.R n z) atTop atTop := Real.tendsto_exp_atTop.comp u
    have nv : ¬ Tendsto (fun n => T.R n z) atTop (𝓝 0) :=
      fun h => not_tendsto_atTop_of_tendsto_nhds h v
    simp only [and_self,iff_true,iff_false,false_iff,true_iff,v,nv,r,not_lt.mpr r.le]

theorem escape {C : ℝ} (hc : 0 ≤ C) (hm : T.Mass C) :
    μ.real {z | Tendsto (fun n => T.R n z) atTop atTop} = 1/2 ∧
    μ.real {z | Tendsto (fun n => T.R n z) atTop (𝓝 0)} = 1/2 := by
  constructor
  · refine (measureReal_congr (t := T.side true (1/2))
      (eventuallyEq_set.mpr ((T.paths hc hm).mono fun _ h => h.1))).trans ?_
    rw [T.sideMass _ _ (by norm_num)]
    norm_num
  · exact (measureReal_congr
      (eventuallyEq_set.mpr ((T.paths hc hm).mono fun _ h => h.2))).trans T.below

theorem midpoint (n : ℕ) :
    1 ≤ μ.real {z | T.X n z ≤ 0} + 1 - (1/2:ℝ) ∧
    1 ≤ μ.real {z | 0 ≤ T.X n z} + 1/2 := by
  have e : T.low true n 0 ∪ T.low false n 0 = univ := by
    ext z
    simp [low,sign,le_total]
  have h := measureReal_union_le (μ := μ) (T.low true n 0) (T.low false n 0)
  rw [e,measureReal_univ_eq_one] at h
  have a := T.symmetry false n 0
  simp [low,sign] at h a
  constructor <;> linarith

theorem leafCheck (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    μ.real (T.bad true 0 0 q) = 1-q ∧ μ.real (T.bad false 0 0 q) = q ∧
    T.bad true 0 (-c) q = ∅ ∧ T.bad false 0 (-c) q = ∅ := by
  have a (d) : T.low d 0 0 = univ := by cases d <;> ext <;> simp [low,sign,X]
  have b (d) : T.low d 0 (-c) = ∅ := by cases d <;> ext <;> simp [low,sign,X,cpos]
  simp [bad,a,b,T.sideMass _ q hq]

/-! ## Finite support and elementary double sums for the marginal law -/
omit [IsProbabilityMeasure μ] in
lemma support (n : ℕ) : (range (T.X n)).Finite := by
  induction n with
  | zero =>
    apply (finite_singleton (0:ℝ)).subset
    rintro _ ⟨z,rfl⟩; rfl
  | succ n ih =>
    apply ((ih.image2 (node true) ih).union (ih.image2 (node false) ih)).subset
    rintro _ ⟨z,rfl⟩
    cases h : T.label z
    · right; exact ⟨_,mem_range_self (T.left z),_,mem_range_self (T.right z),by simp [X,h]⟩
    · left; exact ⟨_,mem_range_self (T.left z),_,mem_range_self (T.right z),by simp [X,h]⟩

def pts (n : ℕ) := (T.support n).toFinset
omit [IsProbabilityMeasure μ] in
lemma mem (n) (z : Ω) : T.X n z ∈ T.pts n := by simp [pts,mem_range_self]
def atom (n : ℕ) (x : ℝ) := {z | T.X n z = x}
def E (n : ℕ) (f : ℝ → ℝ) := ∑ x ∈ T.pts n, μ.real (T.atom n x) * f x

lemma partition {ι : Type*} (s : Finset ι) (A : ι → Set Ω)
    (ma : ∀ i, MeasurableSet (A i)) (uniq : ∀ z, ∃! i, i ∈ s ∧ z ∈ A i)
    (p : Set Ω) (mp : MeasurableSet p) :
    μ.real p = ∑ i ∈ s, μ.real (A i ∩ p) := by
  have he : p = ⋃ i ∈ s, A i ∩ p := by
    ext z
    simp only [mem_iUnion,mem_inter_iff]
    constructor
    · intro h
      obtain ⟨i,⟨hi,hz⟩,_⟩ := uniq z
      exact ⟨i,hi,hz,h⟩
    · rintro ⟨_,_,_,h⟩; exact h
  rw [he] -- rewrite only the left side below
  conv_rhs => rw [← he]
  apply measureReal_biUnion_finset _ (fun i _ => (ma i).inter mp)
  intro i hi j hj hij
  exact disjoint_left.mpr fun z hz h => hij ((uniq z).unique ⟨hi,hz.1⟩ ⟨hj,h.1⟩)

omit [IsProbabilityMeasure μ] in
lemma matom (n x) : MeasurableSet (T.atom n x) :=
  (T.mx n) (measurableSet_singleton x)

omit [IsProbabilityMeasure μ] in
lemma uniq (n z) : ∃! x, x ∈ T.pts n ∧ z ∈ T.atom n x :=
  ⟨_,⟨T.mem n z,rfl⟩,fun _ h => Eq.symm h.2⟩

lemma expect (n) (A : Set ℝ) [DecidablePred (· ∈ A)] (ma : MeasurableSet A) :
    μ.real {z | T.X n z ∈ A} = T.E n (fun x => if x ∈ A then 1 else 0) := by
  change μ.real (T.X n ⁻¹' A) = _
  rw [partition (T.pts n) (T.atom n) (T.matom n) (T.uniq n) _ (T.mx n ma)]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  by_cases h : x ∈ A
  · rw [if_pos h,mul_one,inter_eq_left.mpr]
    intro z hz
    change T.X n z ∈ A
    rwa [show T.X n z = x from hz]
  · rw [if_neg h,mul_zero,← measureReal_empty (μ := μ)]
    congr 1
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro z hz
    exact h ((show T.X n z = x from hz.1) ▸ (show T.X n z ∈ A from hz.2))

omit [IsProbabilityMeasure μ] in
lemma coeff (n) (f : ℝ → ℝ) (p : Set Ω) (v : ℝ) (hp : ∀ z ∈ p, T.X n z = v) :
    (∑ x ∈ T.pts n, μ.real (p ∩ T.atom n x) * f x) = μ.real p * f v := by
  rcases p.eq_empty_or_nonempty with he|⟨z,hz⟩
  · simp [he]
  rw [Finset.sum_eq_single_of_mem v (hp z hz ▸ T.mem n z)]
  · rw [inter_eq_left.mpr (show p ⊆ T.atom n v from fun y hy => hp y hy)]
  · intro x _ h
    have g : p ∩ T.atom n x = ∅ := Set.eq_empty_iff_forall_not_mem.mpr fun y hy =>
      h ((show T.X n y = x from hy.2).symm.trans (hp y hy.1))
    simp [g]

def avg (f : ℝ → ℝ) (x y : ℝ) := (f (S x y) + f (-S (-x) (-y)))/2

lemma update (n) (f : ℝ → ℝ) :
    T.E (n+1) f = T.E n (fun x => T.E n (avg f x)) := by
  let A := fun p : Bool × ℝ × ℝ => T.pair p.1 (T.atom n p.2.1) (T.atom n p.2.2)
  let s := (Finset.univ : Finset Bool) ×ˢ (T.pts n ×ˢ T.pts n)
  have ma : ∀ p, MeasurableSet (A p) := fun p =>
    (T.mb (measurableSet_singleton p.1)).inter
      ((T.ml (T.matom n p.2.1)).inter (T.mr (T.matom n p.2.2)))
  have u : ∀ z, ∃! p, p ∈ s ∧ z ∈ A p := by
    intro z
    refine ⟨(T.label z,T.X n (T.left z),T.X n (T.right z)),
      ⟨by simp [s,T.mem],rfl,rfl,rfl⟩,?_⟩
    rintro ⟨b,x,y⟩ ⟨_,e,l,r⟩
    exact Prod.ext e.symm (Prod.ext (Eq.symm l) (Eq.symm r))
  have g (p : Bool × ℝ × ℝ) (z) (hz : z ∈ A p) :
      T.X (n+1) z = node p.1 p.2.1 p.2.2 := by
    rw [X,hz.1,show T.X n (T.left z) = _ from hz.2.1,show T.X n (T.right z) = _ from hz.2.2]
  have e (x : ℝ) := partition (μ := μ) s A ma u _ (T.matom (n+1) x)
  unfold E
  simp_rw [e,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [fun p => T.coeff (n+1) f (A p) _ (g p)]
  have eq (p : Bool × ℝ × ℝ) : μ.real (A p) =
      μ.real (T.atom n p.2.1) * μ.real (T.atom n p.2.2) / 2 :=
    T.rect _ _ _ (T.matom ..) (T.matom ..)
  simp_rw [eq]
  simp only [s,Finset.sum_product,Fintype.sum_bool,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp [node,avg]
  ring

lemma constE (n) (a : ℝ) : T.E n (fun _ => a) = a := by
  have h := partition (μ := μ) (T.pts n) (T.atom n) (T.matom n) (T.uniq n) _ MeasurableSet.univ
  simp only [inter_univ,measureReal_univ_eq_one] at h
  rw [E,← Finset.sum_mul,← h,one_mul]

omit [IsProbabilityMeasure μ] in
lemma monoE (n) {f g : ℝ → ℝ} (h : ∀ x ∈ T.pts n, f x ≤ g x) :
    T.E n f ≤ T.E n g :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) measureReal_nonneg

omit [IsProbabilityMeasure μ] in
lemma swap (m n) (f : ℝ → ℝ → ℝ) :
    T.E m (fun x => T.E n (f x)) = T.E n (fun y => T.E m (fun x => f x y)) := by
  simp only [E,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

omit [IsProbabilityMeasure μ] in
lemma addE (n) (f g : ℝ → ℝ) :
    T.E n (fun x => f x + g x) = T.E n f + T.E n g := by
  simp [E,mul_add,Finset.sum_add_distrib]
omit [IsProbabilityMeasure μ] in
lemma subE (n) (f g : ℝ → ℝ) :
    T.E n (fun x => f x - g x) = T.E n f - T.E n g := by
  simp [E,mul_sub,Finset.sum_sub_distrib]
omit [IsProbabilityMeasure μ] in
lemma mulE (n) (a : ℝ) (f : ℝ → ℝ) :
    T.E n (fun x => a * f x) = a * T.E n f := by
  simp [E,Finset.mul_sum,mul_left_comm]
omit [IsProbabilityMeasure μ] in
lemma divE (n) (f : ℝ → ℝ) (a : ℝ) :
    T.E n (fun x => f x / a) = T.E n f / a := by
  simp [E,Finset.sum_div,mul_div_assoc]

/-! ## Nonexpansion via translation of one input at a time -/
def W (t x : ℝ) : ℝ := if t-w < x ∧ x ≤ t then 1 else 0
lemma winE (n t) : μ.real (T.window n t) = T.E n (W t) := by
  classical
  simpa [window,W,Ioc] using T.expect n (Ioc (t-w) t) measurableSet_Ioc

def Q (n : ℕ) := sSup (range (fun t => μ.real (T.window n t)))
lemma winQ (n t) : μ.real (T.window n t) ≤ T.Q n := by
  apply le_csSup _ (mem_range_self t)
  exact ⟨1,by rintro _ ⟨x,rfl⟩; exact measureReal_le_one⟩
lemma Qpos (n) : 0 ≤ T.Q n := measureReal_nonneg.trans (T.winQ n 0)

def I (t x : ℝ) : ℝ := if x ≤ t then 1 else 0
def K (t x y : ℝ) := avg (I t) x y

lemma shift (x y r : ℝ) : S (x+r) (y+r) = S x y + r := by
  unfold S
  rw [Real.exp_add,Real.exp_add,← add_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_exp]

lemma Kshift (t x y : ℝ) : K (t-w) x y = K t (x+w) (y+w) := by
  simp only [K,avg,shift,neg_add,show S (-x + -w) (-y + -w) = S (-x) (-y) + -w from shift ..,I]
  split_ifs <;> linarith

lemma Ksym (t x y) : K t x y = K t y x := by simp [K,avg,S,add_comm]

lemma incS (x y z : ℝ) (h : x ≤ z) : S x y ≤ S z y :=
  Real.log_le_log (by positivity) (add_le_add_right (Real.exp_le_exp.mpr h) _)

lemma nodeShift (b x y r) : node b (x+r) (y+r) = node b x y + r := by
  cases b
  · simp only [node,Bool.false_eq_true,if_false,neg_add,shift]
    ring
  · exact shift ..

lemma nodeMono (b) {x y a d} (u : x ≤ a) (v : y ≤ d) : node b x y ≤ node b a d := by
  have p : ∀ x y a d : ℝ, x ≤ a → y ≤ d → S x y ≤ S a d := fun x y a d h g =>
    Real.log_le_log (by positivity) (add_le_add (Real.exp_le_exp.mpr h) (Real.exp_le_exp.mpr g))
  cases b
  · exact neg_le_neg (p _ _ _ _ (neg_le_neg u) (neg_le_neg v))
  · exact p _ _ _ _ u v

omit [IsProbabilityMeasure μ] in
theorem oneLayer (n z) : |T.X (n+1) z - T.X n z| ≤ c := by
  induction n generalizing z with
  | zero =>
    cases h : T.label z <;> simp [X,node,h,S,one_add_one_eq_two,← show c = Real.log 2 from rfl,abs_of_pos cpos]
  | succ n ih =>
    have a := abs_le.mp (ih (T.left z))
    have b := abs_le.mp (ih (T.right z))
    change |node (T.label z) (T.X (n+1) (T.left z)) (T.X (n+1) (T.right z)) -
      node (T.label z) (T.X n (T.left z)) (T.X n (T.right z))| ≤ c
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,add_comm,← nodeShift]
      exact nodeMono _ (by linarith) (by linarith)
    · rw [sub_le_iff_le_add,add_comm c,← nodeShift]
      exact nodeMono _ (by linarith) (by linarith)

lemma cut (n) (f : ℝ → ℝ) (hf : Monotone f) (t : ℝ) :
    T.E n (fun x => I t (f x) - I t (f (x+w))) ≤ T.Q n := by
  let s := (T.pts n).filter (fun x => f x ≤ t)
  by_cases h : s.Nonempty
  · obtain ⟨a,ha,hm⟩ := s.exists_max_image id h
    have fa := (Finset.mem_filter.mp ha).2
    apply le_trans _ (T.winQ n a)
    rw [T.winE]
    apply T.monoE
    intro x hx
    have p (g : f x ≤ t) : x ≤ a := hm x (Finset.mem_filter.mpr ⟨hx,g⟩)
    have b (g : x+w ≤ a) := (hf g).trans fa
    unfold W I
    by_cases g : f x ≤ t
    · rw [if_pos g]
      by_cases e : f (x+w) ≤ t
      · rw [if_pos e]; split <;> norm_num
      · have r := lt_of_not_ge (mt b e)
        rw [if_neg e, if_pos (And.intro (by linarith : a-w < x) (p g))]
        norm_num
    · rw [if_neg g]; split_ifs <;> norm_num
  · apply le_trans _ (T.Qpos n)
    rw [← T.constE n 0]
    apply T.monoE
    intro x hx
    have g : ¬ f x ≤ t := fun u => h ⟨x,Finset.mem_filter.mpr ⟨hx,u⟩⟩
    unfold I
    split_ifs <;> linarith

lemma cutK (n) (t y : ℝ) :
    T.E n (fun x => K t x y - K t (x+w) y) ≤ T.Q n / 2 := by
  rcases le_total y t with h|h
  · have e (x : ℝ) : I t (-S (-x) (-y)) = 1 := by
      apply if_pos
      linarith [(le_max_right (-x) (-y)).trans (bounds (-x) (-y)).1]
    simp only [K,avg,e,← sub_div,add_sub_add_right_eq_sub,divE]
    exact div_le_div_of_nonneg_right (T.cut n (fun x => S x y)
      (fun x z hx => incS x y z hx) t) (by norm_num)
  · have e (x : ℝ) : I t (S x y) = 0 := by
      apply if_neg
      have a : y < S x y := by
        rw [← Real.exp_lt_exp,S,Real.exp_log (by positivity)]
        exact lt_add_of_pos_left _ (Real.exp_pos x)
      linarith
    simp only [K,avg,e,zero_add,← sub_div,divE]
    exact div_le_div_of_nonneg_right (T.cut n (fun x => -S (-x) (-y))
      (fun x z hx => neg_le_neg (incS _ _ _ (neg_le_neg hx))) t) (by norm_num)

lemma Qstep (n) : T.Q (n+1) ≤ T.Q n := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨t,rfl⟩
  have e : W t = fun x => I t x - I (t-w) x := by
    ext x
    have p := wpos
    unfold W I
    by_cases h : x ≤ t-w
    · rw [if_neg (fun g => (not_lt.mpr h) g.1),if_pos (show x ≤ t by linarith),if_pos h]
      norm_num
    · simp [not_le.mp h,h]
  have a : T.E n (fun x => T.E n (fun y => K t x y - K t (x+w) y)) ≤ T.Q n / 2 := by
    rw [T.swap,← T.constE n (T.Q n / 2)]
    exact T.monoE n (fun y _ => T.cutK n t y)
  have b : T.E n (fun x => T.E n (fun y => K t (x+w) y - K t (x+w) (y+w))) ≤ T.Q n / 2 := by
    rw [← T.constE n (T.Q n / 2)]
    apply T.monoE
    intro x _
    simp_rw [Ksym t (x+w)]
    exact T.cutK n t (x+w)
  dsimp only
  rw [T.winE,e,T.subE,T.update,T.update]
  change T.E n (fun x => T.E n (fun y => K t x y)) -
    T.E n (fun x => T.E n (fun y => K (t-w) x y)) ≤ _
  simp only [Kshift,T.subE] at a b ⊢
  linarith

/-! ## Moment upper bound and growth forced by a crowded window -/
def g (d : ℝ) := S 0 (-d)
def gap := g w - w

lemma gapPos : 0 < gap := by
  unfold gap g S w
  apply sub_pos.mpr
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<5/4),Real.exp_zero]
  exact Real.log_lt_log (by norm_num) (by norm_num)

lemma gpos (d : ℝ) : 0 ≤ g d := by
  exact (le_max_left _ _).trans (bounds 0 (-d)).1

lemma gg {d : ℝ} (h : 0 ≤ d) : d*g d + (g d)^2 ≤ 2 := by
  have a : g d ≤ Real.exp (-d) := by
    unfold g S
    rw [Real.exp_zero]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-d) by positivity)]
  have b : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)
  have u : d * Real.exp (-d) ≤ 1 := by
    rw [Real.exp_neg,mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp d]
  nlinarith [gpos d,mul_le_mul_of_nonneg_left a h]

lemma ordered (f : ℝ → ℝ) (x y : ℝ) :
    avg f x y = (f (y+g (y-x)) + f (x-g (y-x)))/2 := by
  have a : S x y = y + g (y-x) := by
    have b := shift 0 (-(y-x)) y
    rw [zero_add,show -(y-x)+y = x by ring] at b
    rw [add_comm,g,← b]
    simp [S,add_comm]
  have b : -S (-x) (-y) = x - g (y-x) := by
    have h := shift 0 (-(y-x)) (-x)
    rw [zero_add,show -(y-x)+ -x = -y by ring] at h
    unfold g; linarith
  rw [avg,a,b]

lemma avgSym (f : ℝ → ℝ) (x y : ℝ) : avg f x y = avg f y x := by
  simp [avg,S,add_comm]

lemma squareStep (x y : ℝ) :
    avg (fun a => a^2) x y ≤ (x^2+y^2)/2+2 := by
  wlog h : x ≤ y generalizing x y
  · rw [avgSym,add_comm (x^2)]
    exact this y x (le_of_not_ge h)
  rw [ordered]
  nlinarith [gg (sub_nonneg.mpr h)]

lemma moment (n) : T.E n (fun x => x^2) ≤ 2*n := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,mul_zero]
    rw [← T.constE 0 0]
    apply T.monoE
    intro x hx
    simp only [pts,Finite.mem_toFinset] at hx
    obtain ⟨z,rfl⟩ := hx
    simp [X]
  | succ n ih =>
    rw [T.update]
    apply le_trans (b := T.E n fun x => T.E n fun y => (x^2+y^2)/2+2)
    · exact T.monoE n fun x _ => T.monoE n fun y _ => squareStep x y
    simp only [T.addE,T.divE,T.constE]
    push_cast
    linarith

def D (n : ℕ) := T.E n fun x => T.E n fun y => |x-y|

lemma spread (n) : (T.D n)^2 ≤ 8*n := by
  have a (x y : ℝ) : (2*T.D n)*|x-y| ≤ (T.D n)^2 + 2*(x^2+y^2) := by
    nlinarith [sq_nonneg (T.D n - |x-y|),sq_abs (x-y),sq_nonneg (x+y)]
  have h : (T.E n fun x => T.E n fun y => (2*T.D n)*|x-y|) ≤
      T.E n fun x => T.E n fun y => (T.D n)^2 + 2*(x^2+y^2) :=
    T.monoE n fun x _ => T.monoE n fun y _ => a x y
  simp only [T.mulE,T.constE,T.addE] at h
  unfold D at *
  nlinarith [T.moment n]

def distZ (z x : ℝ) := |x-z|

lemma distance (x y z : ℝ) :
    (|x-z|+|y-z|)/2 ≤ avg (distZ z) x y := by
  wlog h : x ≤ y generalizing x y
  · rw [avgSym,add_comm |x-z|]
    exact this y x (le_of_not_ge h)
  rw [ordered]
  unfold distZ
  have a := gpos (y-x)
  have b := le_abs_self (y+g (y-x)-z)
  have d := neg_le_abs (x-g (y-x)-z)
  rw [abs_eq_max_neg,abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith [neg_le_abs (y+g (y-x)-z),le_abs_self (x-g (y-x)-z)]

lemma gain (t x y z : ℝ) :
    (|x-z|+|y-z|)/2 + W t z * (W t x * (gap * W t y)) ≤ avg (distZ z) x y := by
  unfold W
  split_ifs with a b d <;> first | simpa using distance x y z | skip
  simp only [one_mul,mul_one]
  wlog h : x ≤ y generalizing x y
  · rw [avgSym,add_comm |x-z|]
    exact this y x d b (le_of_not_ge h)
  have u : |x-z| ≤ w := abs_le.mpr ⟨by linarith,by linarith⟩
  have v : |y-z| ≤ w := abs_le.mpr ⟨by linarith,by linarith⟩
  have e : g w ≤ g (y-x) :=
    Real.log_le_log (by positivity) (add_le_add_left (Real.exp_le_exp.mpr (by linarith)) _)
  rw [ordered]
  unfold distZ gap
  linarith [le_abs_self (y+g (y-x)-z),neg_le_abs (x-g (y-x)-z)]

lemma move (n) (z : ℝ) :
    T.E n (distZ z) ≤ T.E (n+1) (distZ z) := by
  rw [T.update]
  apply le_trans (b := T.E n fun x => T.E n fun y => (|x-z|+|y-z|)/2)
  · simp only [T.divE,T.addE,T.constE,distZ]
    unfold distZ
    linarith
  exact T.monoE n fun x _ => T.monoE n fun y _ => distance x y z

lemma stepD (n) (t : ℝ) :
    T.D n + gap * μ.real (T.window n t)^3 ≤ T.D (n+1) := by
  have h (z : ℝ) :
      T.E n (distZ z) + W t z * (T.E n (W t) * (gap * T.E n (W t))) ≤
      T.E (n+1) (distZ z) := by
    rw [T.update]
    apply le_trans (b := T.E n fun x => T.E n fun y =>
      (|x-z|+|y-z|)/2 + W t z * (W t x * (gap * W t y)))
    · simp only [T.addE,T.divE,T.constE,T.mulE,distZ]
      rw [show (fun x => W t x * (gap * T.E n (W t))) =
        (fun x => (gap * T.E n (W t)) * W t x) by ext; ring,T.mulE]
      unfold distZ
      exact le_of_eq (by ring)
    exact T.monoE n fun x _ => T.monoE n fun y _ => gain t x y z
  have r := T.monoE n fun z _ => h z
  rw [T.addE,show (fun z => W t z * (T.E n (W t) * (gap * T.E n (W t)))) =
    (fun z => (T.E n (W t) * (gap * T.E n (W t))) * W t z) by ext; ring,T.mulE] at r
  unfold distZ at r
  rw [T.swap n n (fun z x => |x-z|),T.swap n (n+1) (fun z x => |x-z|)] at r
  rw [T.winE,D,D]
  apply le_trans _ (r.trans (T.monoE (n+1) fun x _ => ?_))
  · exact le_of_eq (by ring)
  · simp_rw [abs_sub_comm x]
    exact T.move n x

lemma massLower (n : ℕ) : (n:ℝ) * gap * T.Q n ^ 3 ≤ T.D n := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    apply le_trans (b := T.E 0 fun _ => T.E 0 fun _ => 0)
    · rw [T.constE,T.constE]
    exact T.monoE 0 fun x _ => T.monoE 0 fun y _ => abs_nonneg _
  | succ n ih =>
    have hu : T.D n + gap * T.Q n ^ 3 ≤ T.D (n+1) := by
      have a : T.Q n ∈ closure (range fun t => μ.real (T.window n t)) :=
        csSup_mem_closure (range_nonempty _) ⟨1,by rintro _ ⟨t,rfl⟩; exact measureReal_le_one⟩
      exact closure_minimal (show range (fun t => μ.real (T.window n t)) ⊆
        {x : ℝ | T.D n + gap * x^3 ≤ T.D (n+1)} by
          rintro _ ⟨t,rfl⟩; exact T.stepD n t)
          (isClosed_le (by fun_prop) continuous_const) a
    have g0 := gapPos
    apply le_trans (b := (↑(n+1):ℝ) * gap * T.Q n ^ 3)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (T.Qpos _) (T.Qstep n) _) (by positivity)
    push_cast
    linarith

lemma exactGap : gap = Real.log (36/25) := by
  unfold gap g S w
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<5/4),Real.exp_zero,
    ← Real.log_div (by norm_num) (by norm_num)]
  norm_num

theorem sixth (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n:ℝ) * μ.real (T.window n t)^6 ≤ 8 / Real.log (36/25)^2 := by
  rw [← exactGap]
  have gp := gapPos
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have a : (n:ℝ)*gap*μ.real (T.window n t)^3 ≤ T.D n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg
      (T.winQ n t) 3) (by positivity)).trans (T.massLower n)
  have b := (pow_le_pow_left₀ (by positivity) a 2).trans (T.spread n)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ np
  linarith

theorem antiConcentration : ∃ C : ℝ, 0 ≤ C ∧ T.Mass C := by
  have gp := gapPos
  let C := 1 + 8 / gap^2
  have h : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,by linarith,?_⟩
  intro n hn t
  apply (T.sixth n hn t).trans
  rw [← exactGap]
  apply le_trans (b := C)
  · unfold C; linarith
  · simpa using pow_le_pow_right₀ h (show (1:ℕ) ≤ 6 by decide)

theorem answer :
    μ.real {z | Tendsto (fun n => T.R n z) atTop atTop} = 1/2 ∧
    μ.real {z | Tendsto (fun n => T.R n z) atTop (𝓝 0)} = 1/2 := by
  obtain ⟨_,hc,hm⟩ := T.antiConcentration
  exact T.escape hc hm

theorem dichotomy :
    ∀ᵐ z ∂μ, (Tendsto (fun n => T.R n z) atTop atTop ↔ 1/2 < T.U z) ∧
      (Tendsto (fun n => T.R n z) atTop (𝓝 0) ↔ T.U z < 1/2) := by
  obtain ⟨_,hc,hm⟩ := T.antiConcentration
  exact T.paths hc hm

end History

/-! ## Canonical tree
Vertices are finite binary words; true is series and false is parallel.
Fair specifies every finite pattern, including non-initial sets of vertices. -/
namespace Canonical
abbrev V := List Bool
abbrev Lab := V → Bool
def sub (i : Bool) (z : Lab) : Lab := fun v => z (i :: v)
def flip (z : Lab) : Lab := fun v => !(z v)
def cyl (s : Finset V) (a : Lab) := {z : Lab | ∀ v ∈ s, z v = a v}
def C := {A : Set Lab | ∃ s a, cyl s a = A}
variable (ν : Measure Lab) [IsProbabilityMeasure ν]
def Fair := ∀ s a, ν.real (cyl s a) = (1/2:ℝ)^s.card

lemma mcyl (s a) : MeasurableSet (cyl s a) := by
  simp only [cyl,setOf_forall]
  exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
    (show Measurable (fun z : Lab => z v) from measurable_pi_apply v) (measurableSet_singleton (a v))

lemma piSys : IsPiSystem C := by
  rintro _ ⟨s,a,rfl⟩ _ ⟨t,b,rfl⟩ ⟨z,h,k⟩
  refine ⟨s ∪ t,z,?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨fun v hv => (hx v (Finset.mem_union_left _ hv)).trans (h v hv),
      fun v hv => (hx v (Finset.mem_union_right _ hv)).trans (k v hv)⟩
  · rintro ⟨u,v⟩ w hw
    rcases Finset.mem_union.mp hw with p|p
    · exact (u w p).trans (h w p).symm
    · exact (v w p).trans (k w p).symm

open MeasurableSpace in
lemma gen : (inferInstance : MeasurableSpace Lab) = generateFrom C := by
  apply le_antisymm
  · change MeasurableSpace.pi ≤ _
    rw [pi_eq_generateFrom_projections]
    apply generateFrom_le
    rintro _ ⟨v,A,_,rfl⟩
    have e : Function.eval v ⁻¹' A = ⋃ b ∈ A, cyl {v} (fun _ => b) := by
      ext z
      simp [Function.eval,cyl]
    rw [e]
    exact MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ =>
      measurableSet_generateFrom ⟨_,_,rfl⟩
  · apply generateFrom_le
    rintro _ ⟨s,a,rfl⟩; exact mcyl s a

lemma subMeas (i) : Measurable (sub i) :=
  measurable_pi_iff.mpr fun v => measurable_pi_apply (i::v)

lemma flipMeas : Measurable flip :=
  measurable_pi_iff.mpr fun v => (measurable_of_countable Bool.not).comp (measurable_pi_apply v)

omit [IsProbabilityMeasure ν] in
lemma both (h : Fair ν) (b) (s t : Finset V) (a d : Lab) :
    ν.real {z | z [] = b ∧ sub false z ∈ cyl s a ∧ sub true z ∈ cyl t d} =
      ν.real (cyl s a) * ν.real (cyl t d) / 2 := by
  let L := s.image (List.cons false)
  let R := t.image (List.cons true)
  let x : Lab := fun v => match v with
    | [] => b
    | false::w => a w
    | true::w => d w
  have e : {z | z [] = b ∧ sub false z ∈ cyl s a ∧ sub true z ∈ cyl t d} =
      cyl (insert [] (L ∪ R)) x := by
    ext z
    simp [cyl,L,R,x,sub,Finset.mem_union,or_imp,forall_and]
  have dj : Disjoint L R := by
    simp [Finset.disjoint_left,L,R]
  have u (i : Bool) : Function.Injective (List.cons i : V → V) :=
    fun _ _ he => (List.cons.inj he).2
  rw [e,h,h,h,Finset.card_insert_of_not_mem (by simp [L,R]),Finset.card_union_of_disjoint dj,
    pow_succ,pow_add]
  unfold L R
  rw [Finset.card_image_of_injective s (u false),Finset.card_image_of_injective t (u true)]
  ring

open scoped NNReal

lemma extend (f : Lab → Lab) (mf : Measurable f) (B : Set Lab)
    (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ s a, ν.real (f ⁻¹' cyl s a ∩ B) = r * ν.real (cyl s a))
    (A : Set Lab) (ma : MeasurableSet A) :
    ν.real (f ⁻¹' A ∩ B) = r * ν.real A := by
  let ρ : ℝ≥0 := ⟨r,hr⟩
  have l (D : Set Lab) (md : MeasurableSet D) :
      ((ν.restrict B).map f).real D = ν.real (f ⁻¹' D ∩ B) := by
    simp only [measureReal_def,Measure.map_apply mf md,Measure.restrict_apply (mf md)]
  have u (D : Set Lab) : (ρ • ν).real D = r * ν.real D := by
    simp [measureReal_def,Measure.smul_apply,ENNReal.toReal_mul,ρ]
  have e (D : Set Lab) (hd : D ∈ C) : (ν.restrict B).map f D = (ρ • ν) D := by
    obtain ⟨s,a,rfl⟩ := hd
    apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact (l _ (mcyl s a)).trans ((h s a).trans (u _).symm)
  have d : (ν.restrict B).map f = ρ • ν :=
    ext_of_generate_finite C gen piSys e (e univ ⟨∅,fun _ => true,by simp [cyl]⟩)
  rw [← l A ma,d,u]

lemma rect (h : Fair ν) (b : Bool) (A B : Set Lab) (ma : MeasurableSet A) (mb : MeasurableSet B) :
    ν.real {z | z [] = b ∧ sub false z ∈ A ∧ sub true z ∈ B} =
      ν.real A * ν.real B / 2 := by
  have l (s a) : ν.real {z | z [] = b ∧ sub false z ∈ cyl s a ∧ sub true z ∈ B} =
      ν.real (cyl s a) / 2 * ν.real B := by
    have e (D : Set Lab) : {z | z [] = b ∧ sub false z ∈ cyl s a ∧ sub true z ∈ D} =
        sub true ⁻¹' D ∩ {z | z [] = b ∧ sub false z ∈ cyl s a} := by ext; simp; tauto
    rw [e]
    apply extend ν _ (subMeas true) _ _ (by positivity) _ _ mb
    intro t d
    rw [← e,both ν h]; ring
  have e (D : Set Lab) : {z | z [] = b ∧ sub false z ∈ D ∧ sub true z ∈ B} =
      sub false ⁻¹' D ∩ {z | z [] = b ∧ sub true z ∈ B} := by ext; simp; tauto
  rw [e,show ν.real A * ν.real B / 2 = ν.real B / 2 * ν.real A by ring]
  apply extend ν _ (subMeas false) _ _ (by positivity) _ _ ma
  intro s a
  rw [← e,l]; ring

lemma flipLaw (h : Fair ν) (A) (ma : MeasurableSet A) :
    ν.real (flip ⁻¹' A) = ν.real A := by
  rw [← inter_univ (flip ⁻¹' A),← one_mul (ν.real A)]
  apply extend ν _ flipMeas _ _ zero_le_one _ _ ma
  intro s a
  have e : flip ⁻¹' cyl s a = cyl s (flip a) := by
    ext z; simp [cyl,flip,Bool.not_eq_eq_eq_not]
  rw [inter_univ,e,h,h,one_mul]

def model (h : Fair ν) : History ν where
  label z := z []
  left := sub false
  right := sub true
  ml := subMeas _
  mr := subMeas _
  mb := measurable_pi_apply _
  rect := rect ν h
  flip := flip
  law := flipLaw ν h
  fb _ := rfl
  fl _ := rfl
  fr _ := rfl

/-! ## Existence: encode the vertices by distinct binary places
of a single Lebesgue sample in [0,1). The half-open convention fixes ties. -/
def digit (x : ℝ) : Bool := if x < 1/2 then false else true
def rest (x : ℝ) := if x < 1/2 then 2*x else 2*x + -1
def bit : ℕ → ℝ → Bool
  | 0,x => digit x
  | n+1,x => bit n (rest x)

lemma mbit (n) : Measurable (bit n) := by
  have m : MeasurableSet {x : ℝ | x < 1/2} := measurableSet_lt measurable_id measurable_const
  induction n with
  | zero => exact Measurable.ite m measurable_const measurable_const
  | succ n ih =>
    have a : Measurable (fun x : ℝ => 2*x) := measurable_const.mul measurable_id
    exact ih.comp (Measurable.ite m a (a.add measurable_const))

def ev (s : Finset ℕ) (a : ℕ → Bool) : Set ℝ :=
  {x | x ∈ Ico (0:ℝ) 1 ∧ ∀ n ∈ s, bit n x = a n}
lemma mev (s a) : MeasurableSet (ev s a) := by
  simp only [ev,setOf_and,setOf_forall]
  exact measurableSet_Ico.inter (MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => mbit n (measurableSet_singleton _))

def pref (b : Bool) (A : Set ℝ) := {x | x ∈ Ico (0:ℝ) 1 ∧ digit x = b ∧ rest x ∈ A}

lemma prefEq (b : Bool) (A : Set ℝ) (h : A ⊆ Ico (0:ℝ) 1) :
    pref b A = (fun x : ℝ => 2*x) ⁻¹' ((fun y => y + (if b then -1 else 0)) ⁻¹' A) := by
  ext x
  cases b
  · simp only [pref,mem_setOf_eq,mem_preimage,Bool.false_eq_true,if_false,add_zero]
    constructor
    · rintro ⟨_,g,u⟩
      have e : x < 1/2 := by simpa [digit] using g
      simpa only [rest,e,if_false,if_true] using u
    · intro u
      obtain ⟨l,r⟩ := h u
      have e : x < 1/2 := by linarith
      exact ⟨⟨by linarith,by linarith⟩,by simp only [digit,e,if_true,if_false],by simpa only [rest,e,if_true,if_false] using u⟩
  · simp only [pref,mem_setOf_eq,mem_preimage,if_true]
    constructor
    · rintro ⟨_,g,u⟩
      have e : ¬x < 1/2 := by intro p; simp only [digit,p,if_true,Bool.false_eq_true] at g
      simpa only [rest,e,if_false,if_true] using u
    · intro u
      obtain ⟨l,r⟩ := h u
      have e : ¬x < 1/2 := by linarith
      exact ⟨⟨by linarith,by linarith⟩,by simp only [digit,e,if_true,if_false],by simpa only [rest,e,if_true,if_false] using u⟩

lemma shrink (b : Bool) (A : Set ℝ) (h : A ⊆ Ico (0:ℝ) 1) :
    volume.real (pref b A) = (1/2)*volume.real A := by
  rw [prefEq b A h,measureReal_def,Real.volume_preimage_mul_left (by norm_num),
    measure_preimage_add_right,ENNReal.toReal_mul]
  norm_num [measureReal_def]

lemma tailEq (s : Finset ℕ) (a : ℕ → Bool) (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
    (∀ n ∈ s.image Nat.succ, bit n x = a n) ↔ rest x ∈ ev s (fun n => a (n+1)) := by
  have g : rest x ∈ Ico (0:ℝ) 1 := by
    obtain ⟨l,r⟩ := hx
    unfold rest; split <;> constructor <;> linarith
  simp [ev,g.1,g.2,bit]

lemma evMass (s : Finset ℕ) (a : ℕ → Bool) :
    volume.real (ev s a) = (1/2:ℝ)^s.card := by
  suffices ∀ N : ℕ, ∀ t : Finset ℕ, (∀ i ∈ t, i < N) → ∀ d : ℕ → Bool,
      volume.real (ev t d) = (1/2:ℝ)^t.card from
    this (s.sup id + 1) s (fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) a
  intro N
  induction N with
  | zero =>
    intro t ht d
    have u : t = ∅ := Finset.eq_empty_of_forall_not_mem (fun i hi => Nat.not_lt_zero _ (ht i hi))
    have g : ev ∅ d = Ico (0:ℝ) 1 := by ext; simp [ev]
    rw [u,g,Real.volume_real_Ico_of_le zero_le_one]
    norm_num
  | succ N ih =>
    intro t ht d
    let u := (Finset.range N).filter fun i => i+1 ∈ t
    let A := ev u (fun n => d (n+1))
    have hu (i) (hi : i ∈ u) : i < N := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have g : volume.real A = (1/2:ℝ)^u.card := ih u hu _
    have m : MeasurableSet A := mev ..
    have a0 : A ⊆ Ico (0:ℝ) 1 := fun _ hz => hz.1
    have e (i : ℕ) : i ∈ u ↔ i+1 ∈ t := by
      simp only [u,Finset.mem_filter,Finset.mem_range]
      exact ⟨And.right,fun h => ⟨Nat.lt_of_succ_lt_succ (ht _ h),h⟩⟩
    have c := Finset.card_image_of_injective u Nat.succ_injective
    by_cases h : 0 ∈ t
    · have p : t = insert 0 (u.image Nat.succ) := by
        ext i; cases i <;> simp [h,e]
      have l : ev t d = pref (d 0) A := by
        rw [p]
        ext x
        simp only [ev,pref,mem_setOf_eq,Finset.forall_mem_insert,bit]
        exact and_congr_right fun hx => and_congr_right fun _ => tailEq u d x hx
      rw [l,shrink _ _ a0,g,p,Finset.card_insert_of_not_mem (by simp),c,pow_succ,mul_comm]
    · have p : t = u.image Nat.succ := by
        ext i; cases i <;> simp [h,e]
      have l : ev t d = pref false A ∪ pref true A := by
        rw [p]
        ext x
        by_cases hx : x ∈ Ico (0:ℝ) 1
        · change (x ∈ Ico (0:ℝ) 1 ∧ _) ↔ _
          rw [tailEq u d x hx]
          cases hd : digit x <;> simp only [pref,mem_union,mem_setOf_eq,hx,hd] <;> simp [A]
        · simp only [ev,pref,mem_union,mem_setOf_eq,hx,false_and,or_self]
      have dj : Disjoint (pref false A) (pref true A) :=
        disjoint_left.mpr fun _ x y => Bool.false_ne_true (x.2.1.symm.trans y.2.1)
      have mp : MeasurableSet (pref true A) := by rw [prefEq _ _ a0]; exact m.preimage (by fun_prop) |>.preimage (by fun_prop)
      have fin (b) : volume (pref b A) ≠ ⊤ :=
        ne_of_lt ((measure_mono (show pref b A ⊆ Ico (0:ℝ) 1 from fun _ hz => hz.1)).trans_lt
          (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top))
      rw [l,measureReal_union dj mp (fin _) (fin _),shrink _ _ a0,shrink _ _ a0,g,p,c]
      ring

def draw (x : ℝ) : Lab := fun v => bit (Encodable.encode v) x
lemma mDraw : Measurable draw := measurable_pi_iff.mpr fun v => mbit (Encodable.encode v)
def base : Measure ℝ := volume.restrict (Ico (0:ℝ) 1)
instance baseProb : IsProbabilityMeasure base := by
  constructor
  simp [base,Real.volume_Ico]

def coins : Measure Lab := base.map draw
instance coinsProb : IsProbabilityMeasure coins := isProbabilityMeasure_map mDraw.aemeasurable

theorem fairCoins : Fair coins := by
  intro s a
  let f : V → ℕ := Encodable.encode
  have u : Function.Injective f := Encodable.encode_injective
  let d := fun i => a (Function.invFun f i)
  have he : draw ⁻¹' cyl s a ∩ Ico (0:ℝ) 1 = ev (s.image f) d := by
    ext x
    have l : Function.LeftInverse (Function.invFun f) f := Function.leftInverse_invFun u
    change ((∀ v ∈ s, bit (f v) x = a v) ∧ x ∈ Ico (0:ℝ) 1) ↔
      x ∈ Ico (0:ℝ) 1 ∧ ∀ i ∈ s.image f, bit i x = d i
    rw [and_comm,Finset.forall_mem_image]
    simp only [d,l _]
  rw [coins,measureReal_def,Measure.map_apply mDraw (mcyl s a),base,
    Measure.restrict_apply (mDraw (mcyl s a)),he,← measureReal_def,evMass,
    Finset.card_image_of_injective s u]

/-! ## The original recursion and path events -/
def resistance : ℕ → Lab → ℝ
  | 0, _ => 1
  | n+1,z =>
    let x := resistance n (sub false z)
    let y := resistance n (sub true z)
    if z [] then x+y else (x⁻¹+y⁻¹)⁻¹

theorem original (h : Fair ν) (n) : resistance n = (model ν h).R n := by
  induction n with
  | zero => ext z; simp [resistance,History.R,History.X]
  | succ n ih =>
    ext z
    rw [resistance,ih,(model ν h).circuit]
    rfl

def up : Set Lab := {z | Tendsto (fun n => resistance n z) atTop atTop}
def down : Set Lab := {z | Tendsto (fun n => resistance n z) atTop (𝓝 0)}
lemma measR (n) : Measurable (resistance n) := by
  rw [original coins fairCoins]
  exact ((model coins fairCoins).mx n).exp
lemma mup : MeasurableSet up := measurableSet_tendsto atTop measR
lemma mdown : MeasurableSet down := measurableSet_tendsto (𝓝 0) measR

theorem main (h : Fair ν) :
    (∃ U : Lab → ℝ, Measurable U ∧ (∀ z, U z ∈ Icc (0:ℝ) 1) ∧
      (∀ q ∈ Icc (0:ℝ) 1, ν.real {z | U z ≤ q} = q) ∧
      ∀ᵐ z ∂ν, (Tendsto (fun n => resistance n z) atTop atTop ↔ 1/2 < U z) ∧
        (Tendsto (fun n => resistance n z) atTop (𝓝 0) ↔ U z < 1/2)) ∧
    ν.real {z | Tendsto (fun n => resistance n z) atTop atTop} = 1/2 ∧
    ν.real {z | Tendsto (fun n => resistance n z) atTop (𝓝 0)} = 1/2 := by
  simp_rw [original ν h]
  let T := model ν h
  exact ⟨⟨T.U,T.mU,T.unitU,T.uniform,T.dichotomy⟩,T.answer⟩

theorem concrete : coins.real up = 1/2 ∧ coins.real down = 1/2 :=
  (main coins fairCoins).2

theorem onOriginalSpace [IsProbabilityMeasure μ] (labels : Ω → Lab)
    (ml : Measurable labels)
    (iid : ∀ (s : Finset V) (a : Lab),
      μ.real {z | ∀ v ∈ s, labels z v = a v} = (1/2:ℝ)^s.card) :
    (∃ U : Lab → ℝ, Measurable U ∧ (∀ z, U z ∈ Icc (0:ℝ) 1) ∧
      (∀ q ∈ Icc (0:ℝ) 1, μ.real {z | U (labels z) ≤ q} = q) ∧
      ∀ᵐ z ∂μ, (Tendsto (fun n => resistance n (labels z)) atTop atTop ↔
        1/2 < U (labels z)) ∧
        (Tendsto (fun n => resistance n (labels z)) atTop (𝓝 0) ↔ U (labels z) < 1/2)) ∧
    μ.real {z | Tendsto (fun n => resistance n (labels z)) atTop atTop} = 1/2 ∧
    μ.real {z | Tendsto (fun n => resistance n (labels z)) atTop (𝓝 0)} = 1/2 := by
  haveI : IsProbabilityMeasure (μ.map labels) := isProbabilityMeasure_map ml.aemeasurable
  have p (A : Set Lab) (ma : MeasurableSet A) :
      μ.real (labels ⁻¹' A) = (μ.map labels).real A := by
    rw [measureReal_def,measureReal_def,Measure.map_apply ml ma]
  have h : Fair (μ.map labels) := fun s a => (p _ (mcyl s a)).symm.trans (iid s a)
  obtain ⟨⟨U,m,r,u,e⟩,a,b⟩ := main _ h
  refine ⟨⟨U,m,r,?_,?_⟩,(p _ mup).trans a,(p _ mdown).trans b⟩
  · intro q hq
    exact (p _ (measurableSet_le m measurable_const)).trans (u q hq)
  · exact ae_of_ae_map ml.aemeasurable e

/-- Checks at the first split: the cut and the electrical label are not independent. -/
theorem firstSplit (h : Fair ν) :
    ν.real ({z : Lab | z [] = true} ∩ up) = 3/8 ∧
    ν.real ({z : Lab | z [] = false} ∩ up) = 1/8 := by
  let T := model ν h
  let D := T.side false (1/2)
  let E := T.side true (1/2)
  have hd : ν.real D = 1/2 := T.sideMass false _ (by norm_num)
  have he : ν.real E = 1/2 := by
    unfold E; rw [T.sideMass true _ (by norm_num)]; norm_num
  have md : MeasurableSet D := T.mside ..
  have me : MeasurableSet E := T.mside ..
  have p : ∀ᵐ z ∂ν, z ∈ up ↔ 1/2 < T.U z := by
    unfold up
    simp_rw [original ν h]
    exact T.dichotomy.mono fun _ hz => hz.1
  have root (b) : ν.real {z : Lab | z [] = b} = 1/2 := by
    simpa using rect ν h b univ univ MeasurableSet.univ MeasurableSet.univ
  have a : ν.real ({z : Lab | z [] = true} ∩ upᶜ) = 1/8 := by
    apply (measureReal_congr (t := T.pair true D D) ?_).trans
    · unfold History.pair
      rw [T.rect _ _ _ md md,hd]; norm_num
    · apply eventuallyEq_set.mpr
      filter_upwards [p,T.rootRule] with z u g
      change (T.label z = true ∧ z ∉ up) ↔ T.label z = true ∧
        T.left z ∈ D ∧ T.right z ∈ D
      rw [u]
      apply and_congr_right
      intro r
      simp only [r,if_true] at g
      rw [not_lt,g,max_le_iff]
      rfl
  constructor
  · have u := measureReal_diff (μ := ν) (s₁ := {z : Lab | z [] = true})
      (s₂ := {z : Lab | z [] = true} ∩ up) inter_subset_left
      ((show MeasurableSet {z : Lab | z [] = true} from T.mb (measurableSet_singleton true)).inter mup)
    rw [show {z : Lab | z [] = true} \ ({z : Lab | z [] = true} ∩ up) =
        {z : Lab | z [] = true} ∩ upᶜ by ext; simp,a,root] at u
    linarith
  · apply (measureReal_congr (t := T.pair false E E) ?_).trans
    · unfold History.pair
      rw [T.rect _ _ _ me me,he]; norm_num
    · apply eventuallyEq_set.mpr
      filter_upwards [p,T.rootRule] with z u g
      change (T.label z = false ∧ z ∈ up) ↔ T.label z = false ∧
        T.left z ∈ E ∧ T.right z ∈ E
      rw [u]
      apply and_congr_right
      intro r
      simp only [r,Bool.false_eq_true,if_false] at g
      rw [g,lt_min_iff]
      rfl

/-- Attainable dissipations for a prescribed terminal current. At a leaf
the resistor is one ohm. Series joins conserve the common current, while
parallel joins permit every real split. The energies always add. -/
def power : ℕ → Lab → ℝ → Set ℝ
  | 0,_,i => {i^2}
  | n+1,z,i => {e | ∃ l r a b : ℝ,
      (if z [] then l = i ∧ r = i else l+r = i) ∧
      a ∈ power n (sub false z) l ∧ b ∈ power n (sub true z) r ∧ e = a+b}

lemma posR (n z) : 0 < resistance n z := by
  rw [original coins fairCoins]
  exact Real.exp_pos _

lemma splitCost {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (l r : ℝ) :
    x*l^2 + y*r^2 - (x⁻¹+y⁻¹)⁻¹*(l+r)^2 = (x*l-y*r)^2/(x+y) := by
  field_simp
  ring

theorem energy (n z i) : IsLeast (power n z i) (resistance n z * i^2) := by
  induction n generalizing z i with
  | zero => simp [power,resistance]
  | succ n ih =>
    let x := resistance n (sub false z)
    let y := resistance n (sub true z)
    have hx : 0 < x := posR ..
    have hy : 0 < y := posR ..
    have u (l) := ih (sub false z) l
    have v (r) := ih (sub true z) r
    cases h : z []
    · simp only [power,resistance,h,Bool.false_eq_true,if_false]
      constructor
      · let l := y*i/(x+y)
        let r := x*i/(x+y)
        have e : l+r=i := by unfold l r; field_simp; ring
        have p : x*l-y*r=0 := by unfold l r; ring
        refine ⟨l,r,x*l^2,y*r^2,e,(u l).1,(v r).1,?_⟩
        have k := splitCost hx hy l r
        rw [e,p,zero_pow (by decide : 2 ≠ 0),zero_div] at k
        exact (sub_eq_zero.mp k).symm
      · rintro e ⟨l,r,a,b,g,ha,hb,rfl⟩
        rw [← g]
        have k := splitCost hx hy l r
        apply le_trans _ (add_le_add ((u l).2 ha) ((v r).2 hb))
        exact sub_nonneg.mp (k.ge.trans' (by positivity))
    · simp only [power,resistance,h,if_true]
      constructor
      · exact ⟨i,i,x*i^2,y*i^2,⟨rfl,rfl⟩,(u i).1,(v i).1,add_mul _ _ _⟩
      · rintro e ⟨l,r,a,b,⟨rfl,rfl⟩,ha,hb,rfl⟩
        rw [add_mul]
        exact add_le_add ((u _).2 ha) ((v _).2 hb)

theorem unitFlow (n z) : sInf (power n z 1) = resistance n z := by
  simpa using (energy n z 1).csInf_eq

end Canonical
end
end Critical
