import CriticalResistance.General
import CriticalResistance.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section 5: From concentration to pathwise rank and escape

Formalizes Section 5 of the paper in full generality for any `f` satisfying `Standing f`
and any concentration exponent `0 < α < 1` with `Q_m(1) ≤ C_Q m^{-α}`:
* Eq. (integral): uniform convolution bound `E_m[f(|x - Y|)] ≤ 2 S_f Q_m(1)`.
* Eq. (drift): fixed-cut drift via the piecewise-linear ramp `J_m = B^{-1} ∫_{t+B}^{t+2B} F_m`.
* Eq. (cut): truncated exponential recursion `W_{m+1} ≤ (F_m(t+B) + 1 - q + C b) W_m + e^{-B}`.
* Flip symmetry `U (flip z) = 1 - U z` a.e.
* Grid union bound + Borel–Cantelli yielding a.s. `|F_n(X_n) - U| = O(n^{-α} log n)`
  and a.s. escape `X_n → +∞` on `{U > 1/2}`, `X_n → -∞` on `{U < 1/2}`.
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Critical.SharpRank

open Critical.General

noncomputable section

section FlipU
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (T : Critical.History μ) [IsProbabilityMeasure μ]

lemma H_flip (q : ℝ) (n : ℕ) (z : Ω) :
    T.H q n (T.flip z) = 1 - T.H (1 - q) n z := by
  induction n generalizing z with
  | zero => simp [Critical.History.H]
  | succ n ih =>
    simp only [Critical.History.H, T.fb, T.fl, T.fr, ih]
    cases T.label z <;> simp [Critical.History.gate] <;> ring

lemma U_flip : ∀ᵐ z ∂μ, T.U (T.flip z) = 1 - T.U z := by
  -- For each rational r ∈ [0, 1], a.e. z has (flip z ∈ hit r ↔ z ∉ hit (1 - r))
  have hrat : ∀ r : ℚ, (r : ℝ) ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ z ∂μ, T.flip z ∈ T.hit (r : ℝ) ↔ z ∉ T.hit (1 - (r : ℝ)) := by
    intro r hr
    have hr' : 1 - (r : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    filter_upwards [T.polar hr'] with z hz
    -- hz : Tendsto (fun n => T.H (1 - r) n z) atTop (𝓝 ((T.hit (1 - r)).indicator 1 z))
    have hflip_tend : Tendsto (fun k => T.H (r : ℝ) (2 ^ k) (T.flip z)) atTop
        (𝓝 (1 - (T.hit (1 - (r : ℝ))).indicator (1 : Ω → ℝ) z)) := by
      have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hz
      refine h1.congr fun k => (H_flip T (r : ℝ) (2 ^ k) z).symm
    by_cases hmem : z ∈ T.hit (1 - (r : ℝ))
    · simp only [indicator_of_mem hmem, Pi.one_apply, sub_self] at hflip_tend
      constructor
      · intro hhit
        have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique hhit hflip_tend
        norm_num at h01
      · intro hnot; exact absurd hmem hnot
    · simp only [indicator_of_not_mem hmem, sub_zero] at hflip_tend
      constructor
      · intro _; exact hmem
      · intro _; exact hflip_tend
  have hall : ∀ᵐ z ∂μ, ∀ r : ℚ, (r : ℝ) ∈ Icc (0 : ℝ) 1 →
      (T.flip z ∈ T.hit (r : ℝ) ↔ z ∉ T.hit (1 - (r : ℝ))) := by
    rw [ae_all_iff]
    intro r
    by_cases hr : (r : ℝ) ∈ Icc (0 : ℝ) 1
    · filter_upwards [hrat r hr] with z hz _
      exact hz
    · exact Eventually.of_forall fun _ h => absurd h hr
  -- Also a.e. U z ∉ ℚ and U (flip z) ∉ ℚ
  have hno_rat : ∀ r : ℚ, ∀ᵐ z ∂μ, T.U z ≠ (r : ℝ) := by
    intro r
    rw [ae_iff]
    simp only [not_not]
    by_cases hr : (r : ℝ) ∈ Icc (0 : ℝ) 1
    · have hle : μ.real {z | T.U z = (r : ℝ)} = 0 := by
        apply le_antisymm _ measureReal_nonneg
        apply le_of_not_gt
        intro hpos
        by_cases hr0 : (r : ℝ) = 0
        · rw [hr0] at hpos
          have hsub : {z | T.U z = 0} ⊆ {z | T.U z ≤ 0} := fun z hz => le_of_eq hz
          have h1 := (measureReal_mono (μ := μ) hsub).trans_eq (T.uniform 0 (by norm_num))
          linarith
        · have hrpos : 0 < (r : ℝ) := lt_of_le_of_ne hr.1 (Ne.symm hr0)
          let ε := min ((r : ℝ) / 2) (μ.real {z | T.U z = (r : ℝ)} / 2)
          have hε : 0 < ε := lt_min (by linarith) (by linarith)
          have hq : (r : ℝ) - ε ∈ Icc (0 : ℝ) 1 := ⟨by linarith [min_le_left ((r : ℝ) / 2) (μ.real {z | T.U z = (r : ℝ)} / 2)], by linarith [hr.2]⟩
          have hdisj : Disjoint {z | T.U z ≤ (r : ℝ) - ε} {z | T.U z = (r : ℝ)} :=
            disjoint_left.mpr fun z h1 h2 => by
              change T.U z ≤ (r : ℝ) - ε at h1
              change T.U z = (r : ℝ) at h2
              linarith
          have hsub : {z | T.U z ≤ (r : ℝ) - ε} ∪ {z | T.U z = (r : ℝ)} ⊆ {z | T.U z ≤ (r : ℝ)} := by
            rintro z (h1 | h2)
            · change T.U z ≤ (r : ℝ); change T.U z ≤ (r : ℝ) - ε at h1; linarith
            · change T.U z ≤ (r : ℝ); exact le_of_eq h2
          have hsum := measureReal_union (μ := μ) hdisj (T.mU (measurableSet_singleton _))
          have hle1 := (measureReal_mono (μ := μ) hsub).trans_eq (T.uniform (r : ℝ) hr)
          rw [hsum, T.uniform _ hq] at hle1
          linarith [min_le_right ((r : ℝ) / 2) (μ.real {z | T.U z = (r : ℝ)} / 2)]
      exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hle
    · have hemp : {z | T.U z = (r : ℝ)} = ∅ := Set.eq_empty_iff_forall_not_mem.mpr fun z hz =>
        hr (hz ▸ T.unitU z)
      simp [hemp]
  have hno_rat_all : ∀ᵐ z ∂μ, ∀ r : ℚ, T.U z ≠ (r : ℝ) := ae_all_iff.mpr hno_rat
  filter_upwards [hall, hno_rat_all] with z hz hnr
  apply le_antisymm
  · -- U (flip z) ≤ 1 - U z
    apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn ht
    rcases le_or_gt (r : ℝ) 1 with hle1 | hgt1
    · have hr0 : (0 : ℝ) ≤ (r : ℝ) := by linarith [(T.unitU z).2]
      have hrIcc : (r : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hr0, hle1⟩
      have h1r : 1 - (r : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hnot : z ∉ T.hit (1 - (r : ℝ)) := by
        intro hhit
        have hle := T.hitLe (1 - r) (by push_cast; exact h1r) (by push_cast; exact hhit)
        push_cast at hle
        linarith
      have hhit : T.flip z ∈ T.hit (r : ℝ) := (hz r hrIcc).mpr hnot
      exact (T.hitLe r hrIcc hhit).trans hr2.le
    · exact (T.unitU (T.flip z)).2.trans (hgt1.le.trans hr2.le)
  · -- 1 - U z ≤ U (flip z)
    apply le_of_forall_lt_imp_le_of_dense
    intro t ht
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn ht
    rcases le_or_gt (0 : ℝ) (r : ℝ) with hge0 | hlt0
    · have hr1' : (r : ℝ) ≤ 1 := by linarith [(T.unitU z).1]
      have hrIcc : (r : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hge0, hr1'⟩
      have h1r : 1 - (r : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hhit : z ∈ T.hit (1 - (r : ℝ)) := T.ltHit h1r (by linarith)
      have hnot : T.flip z ∉ T.hit (r : ℝ) := fun h => ((hz r hrIcc).mp h) hhit
      have hge : (r : ℝ) ≤ T.U (T.flip z) :=
        Classical.byContradiction fun hc => hnot (T.ltHit hrIcc (not_le.mp hc))
      exact hr1.le.trans hge
    · exact (hr1.le.trans hlt0.le).trans (T.unitU (T.flip z)).1

end FlipU

section RankSection
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (T : Critical.History μ) (f : ℝ → ℝ) [IsProbabilityMeasure μ]

/-! ### Step 1: Eq. (integral) — uniform convolution bound -/

/-- Sum of `f(k)` over `k : ℕ`, finite under `Standing f`. -/
def SfSum (f : ℝ → ℝ) : ℝ := ∑' k : ℕ, f (k : ℝ)

lemma SfSum_pos {f : ℝ → ℝ} (hf : Standing f) : 0 < SfSum f := by
  have hs : Summable (fun k : ℕ => f (k : ℝ)) := by
    simpa using hf.summable_scaled (by norm_num : (0 : ℝ) < 1)
  exact hs.tsum_pos (fun k => hf.nonneg _ (Nat.cast_nonneg k)) 0 (by simpa using hf.pos0)

/-- Eq. (integral): uniformly in `m` and `x`, `E_m[f(|x - Y|)] ≤ 2 * SfSum f * Q_m(1)`. -/
lemma integral_bound (hf : Standing f) (m : ℕ) (x : ℝ) :
    EF T f m (fun y => f |x - y|) ≤ 2 * SfSum f * Qf T f m 1 := by
  let cellIdx : ℝ → ℤ := fun y => Int.ceil (y - x) - 1
  have hcell_mem (y : ℝ) : (cellIdx y : ℝ) < y - x ∧ y - x ≤ (cellIdx y : ℝ) + 1 := by
    unfold cellIdx
    push_cast
    constructor
    · linarith [Int.ceil_lt_add_one (y - x)]
    · linarith [Int.le_ceil (y - x)]
  let S : Finset ℤ := (ptsF T f m).image cellIdx
  -- Cell upper bound: for y in cell j, |x - y| ≥ max(|j|, 0) if j ≥ 0 else (-j - 1)
  let g : ℤ → ℝ := fun j => if 0 ≤ j then f (j : ℝ) else f ((-j - 1 : ℤ) : ℝ)
  have hpt (y : ℝ) : f |x - y| ≤ g (cellIdx y) := by
    have hm := hcell_mem y
    set j := cellIdx y
    unfold g
    split_ifs with hj
    · apply hf.anti (mem_Ici.mpr (by exact_mod_cast hj)) (mem_Ici.mpr (abs_nonneg _))
      have h1 : (j : ℝ) ≤ y - x := hm.1.le
      exact h1.trans ((le_abs_self (y - x)).trans_eq (abs_sub_comm y x))
    · have hjlt : j ≤ -1 := by omega
      have hnn : (0 : ℝ) ≤ ((-j - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ -j - 1)
      apply hf.anti (mem_Ici.mpr hnn) (mem_Ici.mpr (abs_nonneg _))
      have h1 : ((-j - 1 : ℤ) : ℝ) ≤ x - y := by push_cast; linarith [hm.2]
      exact h1.trans (le_abs_self (x - y))
  have hprob (j : ℤ) :
      ∑ y ∈ (ptsF T f m).filter (fun y => cellIdx y = j), μ.real (atomF T f m y) ≤ Qf T f m 1 := by
    refine le_trans ?_ (winF_le_Qf T f m 1 (x + (j : ℝ) + 1))
    rw [winF_eq_EF T f hf, EF]
    have hite : ∀ y : ℝ, μ.real (atomF T f m y) *
        (if x + (j : ℝ) + 1 - 1 < y ∧ y ≤ x + (j : ℝ) + 1 then 1 else 0) =
        if x + (j : ℝ) < y ∧ y ≤ x + (j : ℝ) + 1 then μ.real (atomF T f m y) else 0 := by
      intro y
      have : (x + (j : ℝ) + 1 - 1 < y ∧ y ≤ x + (j : ℝ) + 1) ↔
          (x + (j : ℝ) < y ∧ y ≤ x + (j : ℝ) + 1) := by constructor <;> intro h <;> constructor <;> linarith
      rw [if_congr this rfl rfl]; split_ifs <;> ring
    simp_rw [hite, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => measureReal_nonneg)
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    refine ⟨hy.1, ?_⟩
    have hm := hcell_mem y
    rw [hy.2] at hm
    constructor <;> linarith
  have hgroup : EF T f m (fun y => g (cellIdx y)) ≤ (∑ j ∈ S, g j) * Qf T f m 1 := by
    unfold EF
    rw [← Finset.sum_fiberwise_of_maps_to (g := cellIdx) (t := S)
      (fun y hy => Finset.mem_image_of_mem _ hy), Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have heq : ∑ y ∈ (ptsF T f m).filter (fun y => cellIdx y = j),
        μ.real (atomF T f m y) * g (cellIdx y) =
        (∑ y ∈ (ptsF T f m).filter (fun y => cellIdx y = j), μ.real (atomF T f m y)) * g j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [(Finset.mem_filter.mp hy).2]
    rw [heq, mul_comm _ (g j)]
    have hgnn : 0 ≤ g j := by
      unfold g; split_ifs with hj
      · exact hf.nonneg _ (by exact_mod_cast hj)
      · exact hf.nonneg _ (by exact_mod_cast (by omega : (0 : ℤ) ≤ -j - 1))
    exact mul_le_mul_of_nonneg_left (hprob j) hgnn
  have hsum_g : ∑ j ∈ S, g j ≤ 2 * SfSum f := by
    have hs : Summable (fun k : ℕ => f (k : ℝ)) := by
      simpa using hf.summable_scaled (by norm_num : (0 : ℝ) < 1)
    let Spos := S.filter (fun j => 0 ≤ j)
    let Sneg := S.filter (fun j => ¬ 0 ≤ j)
    have hsplit : ∑ j ∈ S, g j = (∑ j ∈ Spos, g j) + (∑ j ∈ Sneg, g j) :=
      (Finset.sum_filter_add_sum_filter_not S (fun j => 0 ≤ j) g).symm
    have h1 : ∑ j ∈ Spos, g j ≤ SfSum f := by
      have heq : ∑ j ∈ Spos, g j = ∑ k ∈ Spos.image Int.toNat, f (k : ℝ) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have h0 : 0 ≤ j := (Finset.mem_filter.mp hj).2
          simp only [g, if_pos h0]
          congr 1; exact_mod_cast (Int.toNat_of_nonneg h0).symm
        · intro a ha b hb hab
          have ha0 : 0 ≤ a := (Finset.mem_filter.mp ha).2
          have hb0 : 0 ≤ b := (Finset.mem_filter.mp hb).2
          omega
      rw [heq]
      exact hs.sum_le_tsum _ (fun k _ => hf.nonneg _ (Nat.cast_nonneg k))
    have h2 : ∑ j ∈ Sneg, g j ≤ SfSum f := by
      let idx : ℤ → ℕ := fun j => (-j - 1).toNat
      have heq : ∑ j ∈ Sneg, g j = ∑ k ∈ Sneg.image idx, f (k : ℝ) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have h0 : ¬ 0 ≤ j := (Finset.mem_filter.mp hj).2
          simp only [g, if_neg h0, idx]
          congr 1; exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ -j - 1)).symm
        · intro a ha b hb hab
          have ha0 : ¬ 0 ≤ a := (Finset.mem_filter.mp ha).2
          have hb0 : ¬ 0 ≤ b := (Finset.mem_filter.mp hb).2
          have h1 : ((idx a : ℤ)) = -a - 1 := Int.toNat_of_nonneg (by omega)
          have h2 : ((idx b : ℤ)) = -b - 1 := Int.toNat_of_nonneg (by omega)
          have h3 : ((idx a : ℤ)) = ((idx b : ℤ)) := congrArg Int.ofNat hab
          omega
      rw [heq]
      exact hs.sum_le_tsum _ (fun k _ => hf.nonneg _ (Nat.cast_nonneg k))
    linarith
  exact (monoEF T f m fun y _ => hpt y).trans
    (hgroup.trans (mul_le_mul_of_nonneg_right hsum_g (Qf_nonneg T f m 1)))

/-! ### Step 2: Eq. (drift) — fixed-cut drift via piecewise-linear ramp -/

/-- Piecewise-linear ramp `φ(t, B, x) = B^{-1} ∫_{t+B}^{t+2B} 1_{x ≤ s} ds`. -/
def ramp (t B x : ℝ) : ℝ := max 0 (min 1 ((t + 2 * B - x) / B))

lemma ramp_nonneg (t B x : ℝ) : 0 ≤ ramp t B x := le_max_left _ _
lemma ramp_le_one (t B x : ℝ) : ramp t B x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma ramp_eq_one {t B x : ℝ} (hB : 0 < B) (hx : x ≤ t + B) : ramp t B x = 1 := by
  unfold ramp
  have h1 : 1 ≤ (t + 2 * B - x) / B := by rw [le_div_iff₀ hB]; linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma ramp_eq_zero {t B x : ℝ} (hB : 0 < B) (hx : t + 2 * B ≤ x) : ramp t B x = 0 := by
  unfold ramp
  have h1 : (t + 2 * B - x) / B ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hB.le
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

lemma ramp_anti {t B : ℝ} (hB : 0 < B) {x y : ℝ} (h : x ≤ y) : ramp t B y ≤ ramp t B x := by
  unfold ramp
  apply max_le_max_left 0
  apply min_le_min_left 1
  exact div_le_div_of_nonneg_right (by linarith) hB.le

lemma ramp_lip {t B : ℝ} (hB : 0 < B) {x y : ℝ} (h : x ≤ y) :
    ramp t B x - ramp t B y ≤ (y - x) / B := by
  unfold ramp
  have hsub : (t + 2 * B - x) / B - (t + 2 * B - y) / B = (y - x) / B := by ring
  have hnn : 0 ≤ (y - x) / B := div_nonneg (sub_nonneg.mpr h) hB.le
  simp only [max_def, min_def]
  split_ifs <;> linarith

lemma ramp_step_loss (hf : Standing f) {t B : ℝ} (hB : 0 < B) (x y : ℝ) :
    (ramp t B x + ramp t B y) / 2 - avgF f (ramp t B) x y ≤
      ((if t + B - f 0 < x ∧ x ≤ t + 2 * B then f |x - y| else 0) +
       (if t + B - f 0 < y ∧ y ≤ t + 2 * B then f |x - y| else 0)) / (2 * B) := by
  wlog hxy : x ≤ y generalizing x y
  · rw [add_comm (ramp t B x), avgF_sym, abs_sub_comm, add_comm (if t + B - f 0 < x ∧ _ then _ else 0)]
    exact this y x (le_of_not_ge hxy)
  have hnn : 0 ≤ f |x - y| := hf.nonneg _ (abs_nonneg _)
  have hf0 : f |x - y| ≤ f 0 := hf.anti (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr (abs_nonneg _)) (abs_nonneg _)
  have hP : ramp t B x ≤ ramp t B (Pf f x y) := by
    apply ramp_anti hB
    unfold Pf; rw [min_eq_left hxy]; linarith
  have hS : ramp t B y - ramp t B (Sf f x y) ≤
      (if t + B - f 0 < y ∧ y ≤ t + 2 * B then f |x - y| else 0) / B := by
    have hSf : Sf f x y = y + f |x - y| := by unfold Sf; rw [max_eq_right hxy]
    rw [hSf]
    by_cases hy1 : t + B - f 0 < y ∧ y ≤ t + 2 * B
    · rw [if_pos hy1]
      simpa [add_sub_cancel_left] using ramp_lip hB (le_add_of_nonneg_right hnn : y ≤ y + f |x - y|)
    · rw [if_neg hy1, zero_div]
      rcases le_or_gt y (t + B - f 0) with hlo | hhi
      · rw [ramp_eq_one hB (by linarith [hf.pos0]), ramp_eq_one hB (by linarith)]; norm_num
      · have hhi2 : t + 2 * B < y := by
          by_contra hc; exact hy1 ⟨hhi, not_lt.mp hc⟩
        rw [ramp_eq_zero hB hhi2.le, ramp_eq_zero hB (by linarith)]; norm_num
  have hite_nn : 0 ≤ if t + B - f 0 < x ∧ x ≤ t + 2 * B then f |x - y| else 0 := by
    split_ifs <;> linarith
  unfold avgF
  have hdiv : ((if t + B - f 0 < y ∧ y ≤ t + 2 * B then f |x - y| else 0) / B) / 2 ≤
      ((if t + B - f 0 < x ∧ x ≤ t + 2 * B then f |x - y| else 0) +
       (if t + B - f 0 < y ∧ y ≤ t + 2 * B then f |x - y| else 0)) / (2 * B) := by
    rw [div_div, mul_comm B 2]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- One-step drift bound on `J_m = EF m (ramp t B)`. -/
lemma drift_step (hf : Standing f) {t B : ℝ} (hB : 1 ≤ B) (m : ℕ) :
    EF T f m (ramp t B) - EF T f (m + 1) (ramp t B) ≤
      (2 * SfSum f * (2 + f 0)) * (Qf T f m 1)^2 := by
  have hBpos : 0 < B := by linarith
  rw [updateF T f hf]
  have hsub : EF T f m (ramp t B) - EF T f m (fun x => EF T f m (avgF f (ramp t B) x)) =
      EF T f m (fun x => EF T f m (fun y => (ramp t B x + ramp t B y) / 2 - avgF f (ramp t B) x y)) := by
    have h1 : ∀ x : ℝ, EF T f m (fun y => (ramp t B x + ramp t B y) / 2 - avgF f (ramp t B) x y) =
        (ramp t B x + EF T f m (ramp t B)) / 2 - EF T f m (avgF f (ramp t B) x) := fun x => by
      rw [subEF, divEF, addEF, constEF T f hf]
    simp_rw [h1]
    rw [subEF, divEF, addEF, constEF T f hf]; ring
  rw [hsub]
  refine (monoEF T f m fun x _ => monoEF T f m fun y _ => ramp_step_loss f hf hBpos x y).trans ?_
  let ind : ℝ → ℝ := fun u => if t + B - f 0 < u ∧ u ≤ t + 2 * B then 1 else 0
  have hrewrite : ∀ x y : ℝ,
      ((if t + B - f 0 < x ∧ x ≤ t + 2 * B then f |x - y| else 0) +
       (if t + B - f 0 < y ∧ y ≤ t + 2 * B then f |x - y| else 0)) / (2 * B) =
      (ind x * f |x - y| + ind y * f |x - y|) / (2 * B) := fun x y => by
    unfold ind; split_ifs <;> ring
  simp_rw [hrewrite]
  have hsym : EF T f m (fun x => EF T f m (fun y => (ind x * f |x - y| + ind y * f |x - y|) / (2 * B))) =
      EF T f m (fun x => ind x * EF T f m (fun y => f |x - y|)) / B := by
    have h1 : ∀ x : ℝ, EF T f m (fun y => (ind x * f |x - y| + ind y * f |x - y|) / (2 * B)) =
        (ind x * EF T f m (fun y => f |x - y|) + EF T f m (fun y => ind y * f |x - y|)) / (2 * B) := fun x => by
      rw [divEF, addEF, mulEF]
    simp_rw [h1]
    rw [divEF, addEF]
    have h2 : EF T f m (fun x => EF T f m (fun y => ind y * f |x - y|)) =
        EF T f m (fun x => ind x * EF T f m (fun y => f |x - y|)) := by
      rw [swapEF]
      unfold EF
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [abs_sub_comm]; ring
    rw [h2]; ring
  rw [hsym]
  have hinner : EF T f m (fun x => ind x * EF T f m (fun y => f |x - y|)) ≤
      EF T f m ind * (2 * SfSum f * Qf T f m 1) := by
    have hle : EF T f m (fun x => ind x * EF T f m (fun y => f |x - y|)) ≤
        EF T f m (fun x => ind x * (2 * SfSum f * Qf T f m 1)) := by
      refine monoEF T f m fun x _ => mul_le_mul_of_nonneg_left (integral_bound T f hf m x) ?_
      unfold ind; split_ifs <;> norm_num
    refine hle.trans_eq ?_
    have : (fun x => ind x * (2 * SfSum f * Qf T f m 1)) =
        fun x => (2 * SfSum f * Qf T f m 1) * ind x := funext fun x => mul_comm _ _
    rw [this, mulEF, mul_comm]
  have hind_mass : EF T f m ind ≤ (B + f 0 + 1) * Qf T f m 1 := by
    have heq : EF T f m ind = μ.real (winF T f (B + f 0) m (t + 2 * B)) := by
      rw [winF_eq_EF T f hf]
      congr 1; ext x; unfold ind
      have : (t + B - f 0 < x ∧ x ≤ t + 2 * B) ↔ (t + 2 * B - (B + f 0) < x ∧ x ≤ t + 2 * B) := by
        constructor <;> intro h <;> constructor <;> linarith
      rw [if_congr this rfl rfl]
    rw [heq]
    let k : ℕ := Nat.ceil (B + f 0)
    have hle_k : B + f 0 ≤ (k : ℝ) * 1 := by simpa using Nat.le_ceil (B + f 0)
    have hk_le : (k : ℝ) ≤ B + f 0 + 1 :=
      (Nat.ceil_lt_add_one (by linarith [hf.pos0])).le
    calc μ.real (winF T f (B + f 0) m (t + 2 * B))
        ≤ Qf T f m (B + f 0) := winF_le_Qf ..
      _ ≤ Qf T f m ((k : ℝ) * 1) := Qf_mono_r T f m hle_k
      _ ≤ (k : ℝ) * Qf T f m 1 := Qf_nat_mul T f m k 1 zero_le_one
      _ ≤ (B + f 0 + 1) * Qf T f m 1 := mul_le_mul_of_nonneg_right hk_le (Qf_nonneg ..)
  have hratio : (B + f 0 + 1) / B ≤ 2 + f 0 := by
    rw [div_le_iff₀ hBpos]
    nlinarith [hf.pos0]
  have hSpos := SfSum_pos hf
  calc EF T f m (fun x => ind x * EF T f m (fun y => f |x - y|)) / B
      ≤ (EF T f m ind * (2 * SfSum f * Qf T f m 1)) / B :=
          div_le_div_of_nonneg_right hinner hBpos.le
    _ ≤ ((B + f 0 + 1) * Qf T f m 1 * (2 * SfSum f * Qf T f m 1)) / B :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hind_mass (by have := Qf_nonneg T f m 1; positivity)) hBpos.le
    _ = 2 * SfSum f * ((B + f 0 + 1) / B) * (Qf T f m 1)^2 := by ring
    _ ≤ 2 * SfSum f * (2 + f 0) * (Qf T f m 1)^2 := by
          have hnn : 0 ≤ 2 * SfSum f * (Qf T f m 1)^2 := by positivity
          nlinarith

/-- Eq. (drift): for `m ≤ n` and `B ≥ 1`, `F_m(t + B) ≤ F_n(t) + (2 B + 1) Q_n(1) + (n - m) C_J Q_m(1)^2`. -/
lemma drift_bound (hf : Standing f) {t B : ℝ} (hB : 1 ≤ B) {m n : ℕ} (hmn : m ≤ n) :
    Ff T f m (t + B) ≤ Ff T f n t + (2 * B + 1) * Qf T f n 1 +
      ((n - m : ℕ) : ℝ) * (2 * SfSum f * (2 + f 0)) * (Qf T f m 1)^2 := by
  have hBpos : 0 < B := by linarith
  have hFm_le : Ff T f m (t + B) ≤ EF T f m (ramp t B) := by
    classical
    unfold Ff
    rw [show {z | Xf T f m z ≤ t + B} = {z | Xf T f m z ∈ Iic (t + B)} from rfl,
      expectF T f hf m (Iic (t + B)) measurableSet_Iic]
    refine monoEF T f m fun x _ => ?_
    by_cases hx : x ∈ Iic (t + B)
    · rw [if_pos hx, ramp_eq_one hBpos hx]
    · rw [if_neg hx]; exact ramp_nonneg t B x
  have hJn_le : EF T f n (ramp t B) ≤ Ff T f n t + (2 * B + 1) * Qf T f n 1 := by
    have h1 : EF T f n (ramp t B) ≤ Ff T f n (t + 2 * B) := by
      classical
      unfold Ff
      rw [show {z | Xf T f n z ≤ t + 2 * B} = {z | Xf T f n z ∈ Iic (t + 2 * B)} from rfl,
        expectF T f hf n (Iic (t + 2 * B)) measurableSet_Iic]
      refine monoEF T f n fun x _ => ?_
      by_cases hx : x ∈ Iic (t + 2 * B)
      · rw [if_pos hx]; exact ramp_le_one t B x
      · rw [if_neg hx, ramp_eq_zero hBpos (le_of_not_ge hx)]
    have h2 : Ff T f n (t + 2 * B) ≤ Ff T f n t + μ.real (winF T f (2 * B) n (t + 2 * B)) := by
      unfold Ff
      have hsub : {z | Xf T f n z ≤ t + 2 * B} ⊆ {z | Xf T f n z ≤ t} ∪ winF T f (2 * B) n (t + 2 * B) := by
        intro z hz
        by_cases h : Xf T f n z ≤ t
        · left; exact h
        · right; exact ⟨by linarith [not_le.mp h], hz⟩
      exact (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
    let k : ℕ := Nat.ceil (2 * B)
    have hle_k : 2 * B ≤ (k : ℝ) * 1 := by simpa using Nat.le_ceil (2 * B)
    have hk_le : (k : ℝ) ≤ 2 * B + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have h3 : μ.real (winF T f (2 * B) n (t + 2 * B)) ≤ (2 * B + 1) * Qf T f n 1 :=
      (winF_le_Qf ..).trans ((Qf_mono_r T f n hle_k).trans
        ((Qf_nat_mul T f n k 1 zero_le_one).trans (mul_le_mul_of_nonneg_right hk_le (Qf_nonneg ..))))
    linarith
  have htel : EF T f m (ramp t B) - EF T f n (ramp t B) ≤
      ((n - m : ℕ) : ℝ) * (2 * SfSum f * (2 + f 0)) * (Qf T f m 1)^2 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [Nat.add_sub_cancel_left]
    clear hmn hJn_le
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := drift_step T f hf (t := t) hB (m + d)
      have hQmono : Qf T f (m + d) 1 ≤ Qf T f m 1 := QmonoF T f hf 1 zero_lt_one (Nat.le_add_right m d)
      have hsq : (Qf T f (m + d) 1)^2 ≤ (Qf T f m 1)^2 :=
        pow_le_pow_left₀ (Qf_nonneg ..) hQmono 2
      have hCnn : 0 ≤ 2 * SfSum f * (2 + f 0) := by
        have := SfSum_pos hf; have := hf.pos0; positivity
      push_cast
      rw [← Nat.add_assoc]
      linarith only [ih, hstep, mul_le_mul_of_nonneg_left hsq hCnn]
  linarith

/-! ### Step 3: Eq. (cut) — truncated exponential recursion -/

def wExp (t x : ℝ) : ℝ := min 1 (Real.exp (t - x))

lemma wExp_nonneg (t x : ℝ) : 0 ≤ wExp t x := le_min zero_le_one (Real.exp_pos _).le
lemma wExp_le_one (t x : ℝ) : wExp t x ≤ 1 := min_le_left _ _
lemma wExp_eq_one {t x : ℝ} (h : x ≤ t) : wExp t x = 1 :=
  min_eq_left (Real.one_le_exp (sub_nonneg.mpr h))
lemma wExp_anti (t : ℝ) {x y : ℝ} (h : x ≤ y) : wExp t y ≤ wExp t x :=
  min_le_min_left 1 (Real.exp_le_exp.mpr (by linarith))
lemma wExp_le_exp (t x : ℝ) : wExp t x ≤ Real.exp (t - x) := min_le_right _ _

lemma wExp_shift_le (t x d : ℝ) (hd : 0 ≤ d) :
    wExp t (x - d) ≤ Real.exp d * wExp t x := by
  unfold wExp
  rw [mul_min_of_nonneg _ _ (Real.exp_pos d).le]
  apply min_le_min
  · simpa using Real.one_le_exp hd
  · rw [← Real.exp_add, show d + (t - x) = t - (x - d) by ring]

lemma exp_le_one_add_mul {M d : ℝ} (hM : 0 ≤ M) (hd0 : 0 ≤ d) (hdM : d ≤ M) :
    Real.exp d ≤ 1 + Real.exp M * d := by
  -- By mean value theorem on exp over [0, d], exp d - 1 = exp c * d ≤ exp M * d
  by_cases h0 : d = 0
  · subst h0; simp
  · have hpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h0)
    obtain ⟨c, ⟨hc0, hcd⟩, hderiv⟩ := exists_hasDerivAt_eq_slope Real.exp (fun u => Real.exp u)
      hpos Real.continuous_exp.continuousOn (fun u _ => Real.hasDerivAt_exp u)
    rw [Real.exp_zero, sub_zero] at hderiv
    have hmul : Real.exp d - 1 = Real.exp c * d := by
      have := (eq_div_iff hpos.ne').mp hderiv; linarith
    have hle : Real.exp c ≤ Real.exp M := Real.exp_le_exp.mpr (hcd.le.trans hdM)
    nlinarith

/-- Joint weighted tail expectation `W_m = E[w_t(X_m) 1_{U > q}]` using finite support of `X_m`. -/
def Wm (t q : ℝ) (m : ℕ) : ℝ :=
  ∑ x ∈ ptsF T f m, wExp t x * μ.real (atomF T f m x ∩ {z | q < T.U z})

lemma Wm_nonneg (t q : ℝ) (m : ℕ) : 0 ≤ Wm T f t q m :=
  Finset.sum_nonneg fun x _ => mul_nonneg (wExp_nonneg t x) measureReal_nonneg

lemma Wm_le_one (hf : Standing f) (t q : ℝ) (m : ℕ) : Wm T f t q m ≤ 1 := by
  calc Wm T f t q m
      ≤ ∑ x ∈ ptsF T f m, 1 * μ.real (atomF T f m x) := by
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul (wExp_le_one t x) (measureReal_mono inter_subset_left) measureReal_nonneg zero_le_one
    _ = EF T f m (fun _ => 1) := by unfold EF; refine Finset.sum_congr rfl fun x _ => by ring
    _ = 1 := constEF T f hf m 1

lemma prob_le_Wm (hf : Standing f) (t q : ℝ) (m : ℕ) :
    μ.real ({z | Xf T f m z ≤ t} ∩ {z | q < T.U z}) ≤ Wm T f t q m := by
  have hm : MeasurableSet ({z | Xf T f m z ≤ t} ∩ {z | q < T.U z}) :=
    (measurableSet_le (mXf T f hf m) measurable_const).inter
      (measurableSet_lt measurable_const T.mU)
  rw [Critical.History.partition (ptsF T f m) (atomF T f m) (matomF T f hf m) (uniqF T f m) _ hm]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ≤ t
  · rw [wExp_eq_one hx, one_mul]
    exact measureReal_mono fun z hz => ⟨hz.1, hz.2.2⟩
  · have hemp : atomF T f m x ∩ ({z | Xf T f m z ≤ t} ∩ {z | q < T.U z}) = ∅ :=
      Set.eq_empty_iff_forall_not_mem.mpr fun z hz =>
        hx ((show Xf T f m z = x from hz.1) ▸ hz.2.1)
    rw [hemp, measureReal_empty]
    exact mul_nonneg (wExp_nonneg t x) measureReal_nonneg

/-- Eq. (cut): one-step recursion for `Wm T f t q m`. -/
lemma trunc_exp_step (hf : Standing f) {t q B : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hB : 0 ≤ B) (m : ℕ) :
    Wm T f t q (m + 1) ≤
      (Ff T f m (t + B) + (1 - q) + Real.exp (f 0) * (2 * SfSum f) * Qf T f m 1) *
        Wm T f t q m + Real.exp (-B) := by
  -- Express Wm(m+1) by partitioning on (label z, X_m(left z), X_m(right z))
  let Ugt : Set Ω := {z | q < T.U z}
  have mUgt : MeasurableSet Ugt := measurableSet_lt measurable_const T.mU
  have hUgt_mass : μ.real Ugt = 1 - q := by
    have hcompl : Ugt = {z | T.U z ≤ q}ᶜ := by ext z; simp [Ugt]
    rw [hcompl, measureReal_compl (measurableSet_le T.mU measurable_const),
      measureReal_univ_eq_one, T.uniform q hq]
  -- Helper: measure of {label = b, X_m(left) = x, X_m(right) = y, U > q}
  have hS_cell (x y : ℝ) :
      μ.real (T.pair true (atomF T f m x) (atomF T f m y) ∩ Ugt) ≤
        (μ.real (atomF T f m x ∩ Ugt) * μ.real (atomF T f m y) +
         μ.real (atomF T f m x) * μ.real (atomF T f m y ∩ Ugt)) / 2 := by
    -- By rootRule, a.e. on label = true: U z = max (U (left z)) (U (right z)),
    -- so U z > q ↔ U (left z) > q ∨ U (right z) > q.
    have hae : ∀ᵐ z ∂μ, z ∈ T.pair true (atomF T f m x) (atomF T f m y) ∩ Ugt →
        z ∈ T.pair true (atomF T f m x ∩ Ugt) (atomF T f m y) ∪
            T.pair true (atomF T f m x) (atomF T f m y ∩ Ugt) := by
      filter_upwards [T.rootRule] with z hz ⟨⟨hb, hl, hr⟩, hu⟩
      change q < T.U z at hu
      rw [hz, hb] at hu
      simp only [if_true] at hu
      rcases lt_max_iff.mp hu with hul | hur
      · left; exact ⟨hb, ⟨hl, hul⟩, hr⟩
      · right; exact ⟨hb, hl, ⟨hr, hur⟩⟩
    have hle : μ.real (T.pair true (atomF T f m x) (atomF T f m y) ∩ Ugt) ≤
        μ.real (T.pair true (atomF T f m x ∩ Ugt) (atomF T f m y) ∪
                T.pair true (atomF T f m x) (atomF T f m y ∩ Ugt)) := by
      exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae)
    refine hle.trans ((measureReal_union_le _ _).trans_eq ?_)
    dsimp only [Critical.History.pair]
    rw [T.rect true _ _ ((matomF T f hf m x).inter mUgt) (matomF T f hf m y),
      T.rect true _ _ (matomF T f hf m x) ((matomF T f hf m y).inter mUgt)]
    ring
  have hP_cell (x y : ℝ) :
      μ.real (T.pair false (atomF T f m x) (atomF T f m y) ∩ Ugt) =
        μ.real (atomF T f m x ∩ Ugt) * μ.real (atomF T f m y ∩ Ugt) / 2 := by
    have hae : (T.pair false (atomF T f m x) (atomF T f m y) ∩ Ugt : Set Ω) =ᵐ[μ]
        (T.pair false (atomF T f m x ∩ Ugt) (atomF T f m y ∩ Ugt) : Set Ω) := by
      filter_upwards [T.rootRule] with z hz
      apply propext
      constructor
      · rintro ⟨⟨hb, hl, hr⟩, hu⟩
        change q < T.U z at hu
        rw [hz, hb] at hu
        simp only [Bool.false_eq_true, if_false, lt_min_iff] at hu
        exact ⟨hb, ⟨hl, hu.1⟩, ⟨hr, hu.2⟩⟩
      · rintro ⟨hb, ⟨hl, hul⟩, ⟨hr, hur⟩⟩
        refine ⟨⟨hb, hl, hr⟩, ?_⟩
        change q < T.U z
        rw [hz, hb]
        simp only [Bool.false_eq_true, if_false, lt_min_iff]
        exact ⟨hul, hur⟩
    have heq : μ.real (T.pair false (atomF T f m x) (atomF T f m y) ∩ Ugt) =
        μ.real (T.pair false (atomF T f m x ∩ Ugt) (atomF T f m y ∩ Ugt)) :=
      congrArg ENNReal.toReal (measure_congr hae)
    rw [heq]
    exact T.rect false _ _ ((matomF T f hf m x).inter mUgt) ((matomF T f hf m y).inter mUgt)
  -- Partition Wm(m+1) over (b, x, y) ∈ Bool × ptsF m × ptsF m
  let A := fun p : Bool × ℝ × ℝ => T.pair p.1 (atomF T f m p.2.1) (atomF T f m p.2.2)
  let s := (Finset.univ : Finset Bool) ×ˢ (ptsF T f m ×ˢ ptsF T f m)
  have ma : ∀ p, MeasurableSet (A p) := fun p =>
    (T.mb (measurableSet_singleton p.1)).inter
      ((T.ml (matomF T f hf m p.2.1)).inter (T.mr (matomF T f hf m p.2.2)))
  have u : ∀ z, ∃! p, p ∈ s ∧ z ∈ A p := by
    intro z
    refine ⟨(T.label z, Xf T f m (T.left z), Xf T f m (T.right z)),
      ⟨by simp [s, memF], rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨b, x, y⟩ ⟨_, e, l, r⟩
    exact Prod.ext e.symm (Prod.ext (Eq.symm l) (Eq.symm r))
  have gval (p : Bool × ℝ × ℝ) (z) (hz : z ∈ A p) :
      Xf T f (m + 1) z = nodef f p.1 p.2.1 p.2.2 := by
    rw [Xf, hz.1, show Xf T f m (T.left z) = _ from hz.2.1,
      show Xf T f m (T.right z) = _ from hz.2.2]
  have hWm_decomp : Wm T f t q (m + 1) =
      ∑ x ∈ ptsF T f m, ∑ y ∈ ptsF T f m,
        (wExp t (Sf f x y) * μ.real (T.pair true (atomF T f m x) (atomF T f m y) ∩ Ugt) +
         wExp t (Pf f x y) * μ.real (T.pair false (atomF T f m x) (atomF T f m y) ∩ Ugt)) := by
    unfold Wm
    have hpart (v : ℝ) : μ.real (atomF T f (m + 1) v ∩ Ugt) =
        ∑ p ∈ s, μ.real (A p ∩ (atomF T f (m + 1) v ∩ Ugt)) :=
      Critical.History.partition s A ma u _ ((matomF T f hf (m + 1) v).inter mUgt)
    change (∑ v ∈ ptsF T f (m + 1), wExp t v * μ.real (atomF T f (m + 1) v ∩ Ugt)) = _
    simp_rw [hpart, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoll (p : Bool × ℝ × ℝ) :
        ∑ v ∈ ptsF T f (m + 1), wExp t v * μ.real (A p ∩ (atomF T f (m + 1) v ∩ Ugt)) =
          wExp t (nodef f p.1 p.2.1 p.2.2) * μ.real (A p ∩ Ugt) := by
      have hcomm : ∀ v, wExp t v * μ.real (A p ∩ (atomF T f (m + 1) v ∩ Ugt)) =
          μ.real ((A p ∩ Ugt) ∩ atomF T f (m + 1) v) * wExp t v := fun v => by
        rw [mul_comm]; congr 2; ext z; simp only [mem_inter_iff]; tauto
      simp_rw [hcomm]
      rw [coeffF T f (m + 1) (wExp t) (A p ∩ Ugt) (nodef f p.1 p.2.1 p.2.2) (fun z hz => gval p z hz.1),
        mul_comm]
    simp_rw [hcoll]
    dsimp only [s, A]
    rw [Finset.sum_product, Fintype.sum_bool]
    rw [Finset.sum_product, Finset.sum_product, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [nodef, if_true, Bool.false_eq_true, if_false]
  -- Bound S-term for each (x, y)
  have hS_term (x y : ℝ) :
      wExp t (Sf f x y) * μ.real (T.pair true (atomF T f m x) (atomF T f m y) ∩ Ugt) ≤
        ((wExp t x * μ.real (atomF T f m x ∩ Ugt)) *
            (if y ≤ t + B then μ.real (atomF T f m y) else 0) +
         (if x ≤ t + B then μ.real (atomF T f m x) else 0) *
            (wExp t y * μ.real (atomF T f m y ∩ Ugt))) / 2 +
        Real.exp (-B) * (μ.real (atomF T f m x) * μ.real (atomF T f m y) / 2) := by
    by_cases hxy : x ≤ t + B ∧ y ≤ t + B
    · rw [if_pos hxy.2, if_pos hxy.1]
      have hSx : wExp t (Sf f x y) ≤ wExp t x :=
        wExp_anti t ((le_max_left x y).trans (le_add_of_nonneg_right (hf.nonneg _ (abs_nonneg _))))
      have hSy : wExp t (Sf f x y) ≤ wExp t y :=
        wExp_anti t ((le_max_right x y).trans (le_add_of_nonneg_right (hf.nonneg _ (abs_nonneg _))))
      have h1 := mul_le_mul_of_nonneg_left (hS_cell x y) (wExp_nonneg t (Sf f x y))
      have hnn : 0 ≤ Real.exp (-B) * (μ.real (atomF T f m x) * μ.real (atomF T f m y) / 2) := by
        have := Real.exp_pos (-B); positivity
      have h2 : wExp t (Sf f x y) * (μ.real (atomF T f m x ∩ Ugt) * μ.real (atomF T f m y)) ≤
          wExp t x * μ.real (atomF T f m x ∩ Ugt) * μ.real (atomF T f m y) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSx measureReal_nonneg) measureReal_nonneg
      have h3 : wExp t (Sf f x y) * (μ.real (atomF T f m x) * μ.real (atomF T f m y ∩ Ugt)) ≤
          μ.real (atomF T f m x) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) := by
        calc wExp t (Sf f x y) * (μ.real (atomF T f m x) * μ.real (atomF T f m y ∩ Ugt))
            = μ.real (atomF T f m x) * (wExp t (Sf f x y) * μ.real (atomF T f m y ∩ Ugt)) := by ring
          _ ≤ μ.real (atomF T f m x) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSy measureReal_nonneg) measureReal_nonneg
      linarith
    · -- Either x > t + B or y > t + B, so Sf x y ≥ max x y > t + B, hence wExp t (Sf x y) ≤ exp (-B)
      have hmax : t + B < max x y := Classical.byContradiction fun hc =>
        hxy ⟨(le_max_left x y).trans (not_lt.mp hc), (le_max_right x y).trans (not_lt.mp hc)⟩
      have hSf : t + B < Sf f x y := lt_of_lt_of_le hmax (le_add_of_nonneg_right (hf.nonneg _ (abs_nonneg _)))
      have hwB : wExp t (Sf f x y) ≤ Real.exp (-B) :=
        (wExp_le_exp t (Sf f x y)).trans (Real.exp_le_exp.mpr (by linarith))
      have hmeas : μ.real (T.pair true (atomF T f m x) (atomF T f m y) ∩ Ugt) ≤
          μ.real (atomF T f m x) * μ.real (atomF T f m y) / 2 :=
        (measureReal_mono inter_subset_left).trans_eq
          (T.rect true _ _ (matomF T f hf m x) (matomF T f hf m y))
      have hmain := mul_le_mul hwB hmeas measureReal_nonneg (Real.exp_pos (-B)).le
      have hnonneg : 0 ≤ ((wExp t x * μ.real (atomF T f m x ∩ Ugt)) *
            (if y ≤ t + B then μ.real (atomF T f m y) else 0) +
         (if x ≤ t + B then μ.real (atomF T f m x) else 0) *
            (wExp t y * μ.real (atomF T f m y ∩ Ugt))) / 2 := by
        have h1 : 0 ≤ if y ≤ t + B then μ.real (atomF T f m y) else 0 := by split_ifs <;> [exact measureReal_nonneg; norm_num]
        have h2 : 0 ≤ if x ≤ t + B then μ.real (atomF T f m x) else 0 := by split_ifs <;> [exact measureReal_nonneg; norm_num]
        have := wExp_nonneg t x; have := wExp_nonneg t y
        positivity
      linarith
  -- Bound P-term for each (x, y)
  have hP_term (x y : ℝ) :
      wExp t (Pf f x y) * μ.real (T.pair false (atomF T f m x) (atomF T f m y) ∩ Ugt) ≤
        ((wExp t x * μ.real (atomF T f m x ∩ Ugt)) * μ.real (atomF T f m y ∩ Ugt) +
         μ.real (atomF T f m x ∩ Ugt) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) +
         Real.exp (f 0) * f |x - y| * (wExp t x * μ.real (atomF T f m x ∩ Ugt)) * μ.real (atomF T f m y) +
         Real.exp (f 0) * f |x - y| * μ.real (atomF T f m x) * (wExp t y * μ.real (atomF T f m y ∩ Ugt))) / 2 := by
    rw [hP_cell x y]
    have hnn := hf.nonneg _ (abs_nonneg (x - y))
    have hf0 : f |x - y| ≤ f 0 := hf.anti (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr (abs_nonneg _)) (abs_nonneg _)
    have hexp : Real.exp (f |x - y|) ≤ 1 + Real.exp (f 0) * f |x - y| :=
      exp_le_one_add_mul hf.pos0.le hnn hf0
    have hsub1 : μ.real (atomF T f m x ∩ Ugt) ≤ μ.real (atomF T f m x) := measureReal_mono inter_subset_left
    have hsub2 : μ.real (atomF T f m y ∩ Ugt) ≤ μ.real (atomF T f m y) := measureReal_mono inter_subset_left
    have hprod : 0 ≤ μ.real (atomF T f m x ∩ Ugt) * μ.real (atomF T f m y ∩ Ugt) :=
      mul_nonneg measureReal_nonneg measureReal_nonneg
    rcases le_total x y with hle | hle
    · have hwP : wExp t (Pf f x y) ≤ (1 + Real.exp (f 0) * f |x - y|) * wExp t x := by
        have h1 : Pf f x y = x - f |x - y| := by unfold Pf; rw [min_eq_left hle]
        rw [h1]
        exact (wExp_shift_le t x (f |x - y|) hnn).trans (mul_le_mul_of_nonneg_right hexp (wExp_nonneg t x))
      have h1 : wExp t (Pf f x y) * (μ.real (atomF T f m x ∩ Ugt) * μ.real (atomF T f m y ∩ Ugt)) ≤
          (wExp t x * μ.real (atomF T f m x ∩ Ugt)) * μ.real (atomF T f m y ∩ Ugt) +
          Real.exp (f 0) * f |x - y| * (wExp t x * μ.real (atomF T f m x ∩ Ugt)) * μ.real (atomF T f m y) := by
        have ha := mul_le_mul_of_nonneg_right hwP hprod
        have hb : Real.exp (f 0) * f |x - y| * (wExp t x * μ.real (atomF T f m x ∩ Ugt)) *
            μ.real (atomF T f m y ∩ Ugt) ≤
            Real.exp (f 0) * f |x - y| * (wExp t x * μ.real (atomF T f m x ∩ Ugt)) * μ.real (atomF T f m y) :=
          mul_le_mul_of_nonneg_left hsub2 (by have := wExp_nonneg t x; have := Real.exp_pos (f 0); positivity)
        linarith
      have h2 : 0 ≤ μ.real (atomF T f m x ∩ Ugt) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) +
          Real.exp (f 0) * f |x - y| * μ.real (atomF T f m x) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) := by
        have := wExp_nonneg t y; have := Real.exp_pos (f 0); positivity
      linarith
    · have hwP : wExp t (Pf f x y) ≤ (1 + Real.exp (f 0) * f |x - y|) * wExp t y := by
        have h1 : Pf f x y = y - f |x - y| := by unfold Pf; rw [min_eq_right hle]
        rw [h1]
        exact (wExp_shift_le t y (f |x - y|) hnn).trans (mul_le_mul_of_nonneg_right hexp (wExp_nonneg t y))
      have h1 : wExp t (Pf f x y) * (μ.real (atomF T f m x ∩ Ugt) * μ.real (atomF T f m y ∩ Ugt)) ≤
          μ.real (atomF T f m x ∩ Ugt) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) +
          Real.exp (f 0) * f |x - y| * μ.real (atomF T f m x) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) := by
        have ha := mul_le_mul_of_nonneg_right hwP hprod
        have hb : Real.exp (f 0) * f |x - y| * μ.real (atomF T f m x ∩ Ugt) *
            (wExp t y * μ.real (atomF T f m y ∩ Ugt)) ≤
            Real.exp (f 0) * f |x - y| * μ.real (atomF T f m x) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) := by
          have hnn' : 0 ≤ Real.exp (f 0) * f |x - y| := by have := Real.exp_pos (f 0); positivity
          have hnn2 : 0 ≤ wExp t y * μ.real (atomF T f m y ∩ Ugt) := mul_nonneg (wExp_nonneg t y) measureReal_nonneg
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub1 hnn') hnn2
        linarith
      have h2 : 0 ≤ (wExp t x * μ.real (atomF T f m x ∩ Ugt)) * μ.real (atomF T f m y ∩ Ugt) +
          Real.exp (f 0) * f |x - y| * (wExp t x * μ.real (atomF T f m x ∩ Ugt)) * μ.real (atomF T f m y) := by
        have := wExp_nonneg t x; have := Real.exp_pos (f 0); positivity
      linarith
  -- Sum over x, y ∈ ptsF m
  have hsum_F : ∑ y ∈ ptsF T f m, (if y ≤ t + B then μ.real (atomF T f m y) else 0) = Ff T f m (t + B) := by
    classical
    unfold Ff
    rw [show {z | Xf T f m z ≤ t + B} = {z | Xf T f m z ∈ Iic (t + B)} from rfl,
      expectF T f hf m (Iic (t + B)) measurableSet_Iic, EF]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ≤ t + B
    · simp [hy]
    · simp [hy]
  have hsum_U : ∑ y ∈ ptsF T f m, μ.real (atomF T f m y ∩ Ugt) = 1 - q := by
    rw [← hUgt_mass, Critical.History.partition (ptsF T f m) (atomF T f m) (matomF T f hf m) (uniqF T f m) _ mUgt]
  have hsum_1 : ∑ x ∈ ptsF T f m, μ.real (atomF T f m x) = 1 := by
    simpa [EF] using constEF T f hf m 1
  have hsum_conv (x : ℝ) : ∑ y ∈ ptsF T f m, f |x - y| * μ.real (atomF T f m y) ≤
      2 * SfSum f * Qf T f m 1 := by
    have heq : ∑ y ∈ ptsF T f m, f |x - y| * μ.real (atomF T f m y) = EF T f m (fun y => f |x - y|) := by
      unfold EF; refine Finset.sum_congr rfl fun y _ => mul_comm _ _
    rw [heq]; exact integral_bound T f hf m x
  rw [hWm_decomp]
  have hbound := Finset.sum_le_sum (s := ptsF T f m) fun x _ =>
    Finset.sum_le_sum (s := ptsF T f m) fun y _ =>
    add_le_add (hS_term x y) (hP_term x y)
  -- Evaluate each summed piece explicitly
  have hA : ∑ x ∈ ptsF T f m, ∑ y ∈ ptsF T f m,
      (wExp t x * μ.real (atomF T f m x ∩ Ugt)) * (if y ≤ t + B then μ.real (atomF T f m y) else 0) =
      Wm T f t q m * Ff T f m (t + B) := by
    simp_rw [← Finset.mul_sum, hsum_F, ← Finset.sum_mul]; rfl
  have hB' : ∑ x ∈ ptsF T f m, ∑ y ∈ ptsF T f m,
      (if x ≤ t + B then μ.real (atomF T f m x) else 0) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) =
      Ff T f m (t + B) * Wm T f t q m := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_F]; rfl
  have hC : ∑ x ∈ ptsF T f m, ∑ y ∈ ptsF T f m,
      Real.exp (-B) * (μ.real (atomF T f m x) * μ.real (atomF T f m y) / 2) =
      Real.exp (-B) / 2 := by
    have h1 : ∀ x, ∑ y ∈ ptsF T f m, Real.exp (-B) * (μ.real (atomF T f m x) * μ.real (atomF T f m y) / 2) =
        Real.exp (-B) * μ.real (atomF T f m x) / 2 * (∑ y ∈ ptsF T f m, μ.real (atomF T f m y)) := fun x => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [h1, hsum_1, mul_one]
    have h2 : ∑ x ∈ ptsF T f m, Real.exp (-B) * μ.real (atomF T f m x) / 2 =
        Real.exp (-B) / 2 * (∑ x ∈ ptsF T f m, μ.real (atomF T f m x)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [h2, hsum_1, mul_one]
  have hD : ∑ x ∈ ptsF T f m, ∑ y ∈ ptsF T f m,
      (wExp t x * μ.real (atomF T f m x ∩ Ugt)) * μ.real (atomF T f m y ∩ Ugt) =
      Wm T f t q m * (1 - q) := by
    simp_rw [← Finset.mul_sum, hsum_U, ← Finset.sum_mul]; rfl
  have hE : ∑ x ∈ ptsF T f m, ∑ y ∈ ptsF T f m,
      μ.real (atomF T f m x ∩ Ugt) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) =
      (1 - q) * Wm T f t q m := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_U]; rfl
  have hF1 : ∑ x ∈ ptsF T f m, ∑ y ∈ ptsF T f m,
      Real.exp (f 0) * f |x - y| * (wExp t x * μ.real (atomF T f m x ∩ Ugt)) * μ.real (atomF T f m y) ≤
      Real.exp (f 0) * (2 * SfSum f * Qf T f m 1) * Wm T f t q m := by
    have h1 : ∀ x, ∑ y ∈ ptsF T f m,
        Real.exp (f 0) * f |x - y| * (wExp t x * μ.real (atomF T f m x ∩ Ugt)) * μ.real (atomF T f m y) ≤
        Real.exp (f 0) * (2 * SfSum f * Qf T f m 1) * (wExp t x * μ.real (atomF T f m x ∩ Ugt)) := fun x => by
      have heq : ∑ y ∈ ptsF T f m,
          Real.exp (f 0) * f |x - y| * (wExp t x * μ.real (atomF T f m x ∩ Ugt)) * μ.real (atomF T f m y) =
          Real.exp (f 0) * (wExp t x * μ.real (atomF T f m x ∩ Ugt)) *
            (∑ y ∈ ptsF T f m, f |x - y| * μ.real (atomF T f m y)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [heq]
      have hnn : 0 ≤ Real.exp (f 0) * (wExp t x * μ.real (atomF T f m x ∩ Ugt)) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (wExp_nonneg t x) measureReal_nonneg)
      calc Real.exp (f 0) * (wExp t x * μ.real (atomF T f m x ∩ Ugt)) *
              (∑ y ∈ ptsF T f m, f |x - y| * μ.real (atomF T f m y))
          ≤ Real.exp (f 0) * (wExp t x * μ.real (atomF T f m x ∩ Ugt)) * (2 * SfSum f * Qf T f m 1) :=
              mul_le_mul_of_nonneg_left (hsum_conv x) hnn
        _ = Real.exp (f 0) * (2 * SfSum f * Qf T f m 1) * (wExp t x * μ.real (atomF T f m x ∩ Ugt)) := by ring
    exact (Finset.sum_le_sum fun x _ => h1 x).trans_eq (by rw [← Finset.mul_sum]; rfl)
  have hF2 : ∑ x ∈ ptsF T f m, ∑ y ∈ ptsF T f m,
      Real.exp (f 0) * f |x - y| * μ.real (atomF T f m x) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) ≤
      Real.exp (f 0) * (2 * SfSum f * Qf T f m 1) * Wm T f t q m := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun y _ => ?_).trans_eq (by rw [← Finset.mul_sum]; rfl)
    have heq : ∑ x ∈ ptsF T f m,
        Real.exp (f 0) * f |x - y| * μ.real (atomF T f m x) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) =
        Real.exp (f 0) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) *
          (∑ x ∈ ptsF T f m, f |y - x| * μ.real (atomF T f m x)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by rw [abs_sub_comm]; ring
    rw [heq]
    have hnn : 0 ≤ Real.exp (f 0) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (wExp_nonneg t y) measureReal_nonneg)
    calc Real.exp (f 0) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) *
            (∑ x ∈ ptsF T f m, f |y - x| * μ.real (atomF T f m x))
        ≤ Real.exp (f 0) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) * (2 * SfSum f * Qf T f m 1) :=
            mul_le_mul_of_nonneg_left (hsum_conv y) hnn
      _ = Real.exp (f 0) * (2 * SfSum f * Qf T f m 1) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) := by ring
  -- Combine all summed pieces
  have hrhs_split : ∑ x ∈ ptsF T f m, ∑ y ∈ ptsF T f m,
      ((((wExp t x * μ.real (atomF T f m x ∩ Ugt)) * (if y ≤ t + B then μ.real (atomF T f m y) else 0) +
         (if x ≤ t + B then μ.real (atomF T f m x) else 0) * (wExp t y * μ.real (atomF T f m y ∩ Ugt))) / 2 +
        Real.exp (-B) * (μ.real (atomF T f m x) * μ.real (atomF T f m y) / 2)) +
       ((wExp t x * μ.real (atomF T f m x ∩ Ugt)) * μ.real (atomF T f m y ∩ Ugt) +
        μ.real (atomF T f m x ∩ Ugt) * (wExp t y * μ.real (atomF T f m y ∩ Ugt)) +
        Real.exp (f 0) * f |x - y| * (wExp t x * μ.real (atomF T f m x ∩ Ugt)) * μ.real (atomF T f m y) +
        Real.exp (f 0) * f |x - y| * μ.real (atomF T f m x) * (wExp t y * μ.real (atomF T f m y ∩ Ugt))) / 2) ≤
      (Ff T f m (t + B) + (1 - q) + Real.exp (f 0) * (2 * SfSum f) * Qf T f m 1) * Wm T f t q m +
        Real.exp (-B) := by
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, hA, hB', hC, hD, hE]
    have hexp_pos : 0 < Real.exp (-B) := Real.exp_pos (-B)
    linarith [hF1, hF2]
  exact hbound.trans hrhs_split

/-! ### Step 4: Iteration, flip symmetry, grid union bound, and Borel–Cantelli -/

lemma iter_linear {W : ℕ → ℝ} {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ : 0 ≤ δ)
    (hstep : ∀ j < k, W (j + 1) ≤ ρ * W j + δ) :
    ∀ j ≤ k, W j ≤ ρ ^ j * W 0 + (j : ℝ) * δ := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := hstep j (Nat.lt_of_succ_le hj)
    have h2 := ih (Nat.le_of_succ_le hj)
    have h3 : ρ * W j ≤ ρ * (ρ ^ j * W 0 + (j : ℝ) * δ) := mul_le_mul_of_nonneg_left h2 hρ0
    have h4 : ρ * ((j : ℝ) * δ) ≤ (j : ℝ) * δ :=
      mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg j) hδ) hρ1
    push_cast
    rw [pow_succ']
    linarith

lemma one_sub_pow_le_exp {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) :
    (1 - ε) ^ k ≤ Real.exp (-(k : ℝ) * ε) := by
  have h1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  calc (1 - ε) ^ k
      ≤ (Real.exp (-ε)) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    _ = Real.exp ((k : ℝ) * (-ε)) := (Real.exp_nat_mul (-ε) k).symm
    _ = Real.exp (-(k : ℝ) * ε) := by ring_nf

set_option maxHeartbeats 1200000 in
/-- Main Section 5 theorem: any concentration exponent `0 < α < 1` with `Q_m(1) ≤ C_Q m^{-α}`
    implies a.s. right-rank tracking `|F_n(X_n) - U| = O(n^{-α} log n)` and a.s. escape. -/
theorem rank_tracking_of_concentration (hf : Standing f) {α C_Q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hCQ : 0 < C_Q)
    (hQ : ∀ m : ℕ, 0 < m → Qf T f m 1 ≤ C_Q * (m : ℝ) ^ (-α)) :
    (∃ K : ℝ, 0 < K ∧ ∀ᵐ z ∂μ, ∀ᶠ n : ℕ in atTop,
      |Ff T f n (Xf T f n z) - T.U z| ≤ K * ((n : ℝ) ^ (-α) * Real.log n)) ∧
    (∀ᵐ z ∂μ,
      (Tendsto (fun n => Xf T f n z) atTop atTop ↔ 1 / 2 < T.U z) ∧
      (Tendsto (fun n => Xf T f n z) atTop atBot ↔ T.U z < 1 / 2)) := by
  -- Constants for drift and truncated exponential
  have hSf := SfSum_pos hf
  let C1 : ℝ := 2 * C_Q * (2 : ℝ) ^ α
  have hC1_pos : 0 < C1 := by positivity
  -- Pick C_eps large enough to absorb all error terms for large n
  let C_drift : ℝ := 2 * SfSum f * (2 + f 0)
  let C_cut : ℝ := Real.exp (f 0) * (2 * SfSum f)
  let C_eps : ℝ := max 10 (30 * C1 + 3 * C_drift * C1^2 + C_cut * C1 + 2 * C1)
  have hC_eps_ge10 : 10 ≤ C_eps := le_max_left _ _
  have hC_eps_pos : 0 < C_eps := by linarith
  -- Auxiliary: for large n, b = n^{-α}, k = ⌈1/b⌉, B = 10 log n satisfy n/2 ≤ n - k and ε = C_eps * b * log n ≤ 1/4
  have hlog_o : Tendsto (fun n : ℕ => (n : ℝ) ^ (-α) * Real.log n) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop hα0).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [Function.comp_apply, Real.rpow_neg hnpos.le, div_eq_mul_inv, mul_comm]
  have hpow_o : Tendsto (fun n : ℕ => (n : ℝ) ^ (α - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 - α)).comp tendsto_natCast_atTop_atTop
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, show -(1 - α) = α - 1 by ring]
  -- Pick N₀ large enough so that for all n ≥ N₀:
  -- (1) n ≥ 16, (2) log n ≥ 1, (3) ⌈n^α⌉ ≤ n / 2, (4) C_eps * n^{-α} * log n ≤ 1/4
  have hev_N0 : ∀ᶠ n : ℕ in atTop,
      16 ≤ n ∧ (1 : ℝ) ≤ Real.log n ∧
      (Nat.ceil ((n : ℝ) ^ α) : ℕ) ≤ n / 2 ∧
      C_eps * ((n : ℝ) ^ (-α) * Real.log n) ≤ 1 / 4 := by
    have h1 : ∀ᶠ n : ℕ in atTop, 16 ≤ n := eventually_ge_atTop 16
    have h2 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log n := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1) + 1)] with n hn
      have : Real.exp 1 ≤ (n : ℝ) := (Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp 1) ≤ n))
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) this)
    have h3 : ∀ᶠ n : ℕ in atTop, (Nat.ceil ((n : ℝ) ^ α) : ℕ) ≤ n / 2 := by
      filter_upwards [hpow_o.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        eventually_ge_atTop 16] with n hn h16
      have hnpos : (0 : ℝ) < n := by positivity
      have hpow : (n : ℝ) ^ α < (n : ℝ) / 4 := by
        have hmul : (n : ℝ) ^ (α - 1) * (n : ℝ) = (n : ℝ) ^ α := by
          rw [← Real.rpow_add_one hnpos.ne']; ring_nf
        nlinarith
      have hceil : (Nat.ceil ((n : ℝ) ^ α) : ℝ) < (n : ℝ) / 4 + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).trans (by linarith)
      have hdiv : (n : ℝ) / 4 + 1 ≤ ((n / 2 : ℕ) : ℝ) := by
        have hnat : n - 1 ≤ 2 * (n / 2) := by omega
        have hnatr : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
          have : ((n - 1 : ℕ) : ℝ) ≤ ((2 * (n / 2) : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at this
          exact this
        have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast h16
        linarith
      exact_mod_cast (hceil.trans_le hdiv).le
    have h4 : ∀ᶠ n : ℕ in atTop, C_eps * ((n : ℝ) ^ (-α) * Real.log n) ≤ 1 / 4 := by
      filter_upwards [hlog_o.eventually (gt_mem_nhds (div_pos (by norm_num : (0 : ℝ) < 1 / 4) hC_eps_pos))] with n hn
      exact (mul_le_mul_of_nonneg_left hn.le hC_eps_pos.le).trans_eq (mul_div_cancel₀ _ hC_eps_pos.ne')
    filter_upwards [h1, h2, h3, h4] with n h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_N0
  -- Core one-depth tail bound for any n ≥ N₀
  have hbad_bound : ∀ n : ℕ, N₀ ≤ n →
      μ.real {z | 4 * (C_eps * ((n : ℝ) ^ (-α) * Real.log n)) < |Ff T f n (Xf T f n z) - T.U z|} ≤
        4 * (n : ℝ) ^ (-(6 : ℝ)) := by
    intro n hn
    obtain ⟨h16, hlog1, hceil_half, heps_le⟩ := hN₀ n hn
    have hnpos : (0 : ℝ) < n := by positivity
    let b : ℝ := (n : ℝ) ^ (-α)
    have hb_pos : 0 < b := Real.rpow_pos_of_pos hnpos _
    let k : ℕ := Nat.ceil ((n : ℝ) ^ α)
    have hk_pos : 0 < k := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hnpos α)
    have hk_ge : (n : ℝ) ^ α ≤ k := Nat.le_ceil _
    have hk_le : (k : ℝ) ≤ (n : ℝ) ^ α + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hkb_ge : 1 ≤ (k : ℝ) * b := by
      calc (1 : ℝ) = (n : ℝ) ^ α * (n : ℝ) ^ (-α) := by rw [← Real.rpow_add hnpos]; simp
        _ ≤ (k : ℝ) * b := mul_le_mul_of_nonneg_right hk_ge hb_pos.le
    have hkb_le : (k : ℝ) * b ≤ 2 := by
      have hb1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      calc (k : ℝ) * b ≤ ((n : ℝ) ^ α + 1) * b := mul_le_mul_of_nonneg_right hk_le hb_pos.le
        _ = (n : ℝ) ^ α * (n : ℝ) ^ (-α) + b := by ring
        _ = 1 + b := by rw [← Real.rpow_add hnpos]; simp
        _ ≤ 2 := by linarith
    let B : ℝ := 10 * Real.log n
    have hB1 : 1 ≤ B := by unfold B; linarith
    let ε : ℝ := C_eps * (b * Real.log n)
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ 1 / 4 := heps_le
    -- For all m with n - k ≤ m ≤ n, Q_m(1) ≤ C1 * b
    have hQm : ∀ m : ℕ, n - k ≤ m → m ≤ n → Qf T f m 1 ≤ C1 * b := by
      intro m hlo _
      have hm_ge : (n : ℝ) / 2 ≤ m := by
        have hnat : n ≤ 2 * (n - n / 2) := by omega
        have h2 : (n : ℝ) / 2 ≤ ((n - n / 2 : ℕ) : ℝ) := by
          have h2' : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        have hm' : n - n / 2 ≤ m := by omega
        exact h2.trans (by exact_mod_cast hm')
      have hm_pos : 0 < m := by omega
      have hpow : (m : ℝ) ^ (-α) ≤ (2 : ℝ) ^ α * b := by
        have h1 : (n / 2 : ℝ) ^ (-α) = (2 : ℝ) ^ α * (n : ℝ) ^ (-α) := by
          rw [div_eq_mul_inv, Real.mul_rpow hnpos.le (by norm_num),
            Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            inv_inv, mul_comm]
        have h2 : (m : ℝ) ^ (-α) ≤ (n / 2 : ℝ) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hm_ge (by linarith)
        exact h2.trans_eq h1
      calc Qf T f m 1 ≤ C_Q * (m : ℝ) ^ (-α) := hQ m hm_pos
        _ ≤ C_Q * ((2 : ℝ) ^ α * b) := mul_le_mul_of_nonneg_left hpow hCQ.le
        _ ≤ C1 * b := by
            unfold C1
            have : 0 ≤ C_Q * ((2 : ℝ) ^ α * b) := by positivity
            linarith
    -- Upper one-sided tail: if F_n(t) ≤ q - 2ε, then P(X_n ≤ t, U > q) ≤ 2 n^{-9}
    have hupper : ∀ (t q : ℝ), q ∈ Icc (0 : ℝ) 1 → Ff T f n t ≤ q - 2 * ε →
        μ.real ({z | Xf T f n z ≤ t} ∩ {z | q < T.U z}) ≤ 2 * (n : ℝ) ^ (-(9 : ℝ)) := by
      intro t q hq hFt
      -- For n - k ≤ m ≤ n, F_m(t + B) + (1 - q) + C_cut * Q_m(1) ≤ 1 - ε
      have hcoef : ∀ j < k, Ff T f (n - k + j) (t + B) + (1 - q) + C_cut * Qf T f (n - k + j) 1 ≤ 1 - ε := by
        intro j hj
        have hm_lo : n - k ≤ n - k + j := Nat.le_add_right _ _
        have hm_hi : n - k + j ≤ n := by omega
        have hdrift := drift_bound T f hf (t := t) hB1 hm_hi
        have hQm_b := hQm (n - k + j) hm_lo hm_hi
        have hQn_b := hQm n (Nat.sub_le n k) (le_refl n)
        have hdiff_le : ((n - (n - k + j) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : n - (n - k + j) ≤ k)
        have hC_drift_nn : 0 ≤ C_drift := by unfold C_drift; have := hf.pos0; positivity
        have hC_cut_nn : 0 ≤ C_cut := by unfold C_cut; have := Real.exp_pos (f 0); positivity
        have h2B1 : (2 * B + 1) * Qf T f n 1 ≤ 21 * C1 * (b * Real.log n) := by
          have h1 : 2 * B + 1 ≤ 21 * Real.log n := by unfold B; linarith
          calc (2 * B + 1) * Qf T f n 1
              ≤ (21 * Real.log n) * (C1 * b) :=
                  mul_le_mul h1 hQn_b (Qf_nonneg ..) (by positivity)
            _ = 21 * C1 * (b * Real.log n) := by ring
        have hd_term : ((n - (n - k + j) : ℕ) : ℝ) * C_drift * (Qf T f (n - k + j) 1)^2 ≤
            2 * C_drift * C1^2 * (b * Real.log n) := by
          have hsq : (Qf T f (n - k + j) 1)^2 ≤ (C1 * b)^2 :=
            pow_le_pow_left₀ (Qf_nonneg ..) hQm_b 2
          calc ((n - (n - k + j) : ℕ) : ℝ) * C_drift * (Qf T f (n - k + j) 1)^2
              ≤ (k : ℝ) * C_drift * (C1 * b)^2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hdiff_le hC_drift_nn) hsq
                    (sq_nonneg _) (by positivity)
            _ = ((k : ℝ) * b) * (C_drift * C1^2 * b) := by ring
            _ ≤ 2 * (C_drift * C1^2 * b) :=
                  mul_le_mul_of_nonneg_right hkb_le (by positivity)
            _ ≤ 2 * (C_drift * C1^2 * (b * Real.log n)) := by
                  have : b ≤ b * Real.log n := le_mul_of_one_le_right hb_pos.le hlog1
                  have hnn : 0 ≤ 2 * (C_drift * C1^2) := by positivity
                  nlinarith
            _ = 2 * C_drift * C1^2 * (b * Real.log n) := by ring
        have hc_term : C_cut * Qf T f (n - k + j) 1 ≤ C_cut * C1 * (b * Real.log n) := by
          have : b ≤ b * Real.log n := le_mul_of_one_le_right hb_pos.le hlog1
          calc C_cut * Qf T f (n - k + j) 1
              ≤ C_cut * (C1 * b) := mul_le_mul_of_nonneg_left hQm_b hC_cut_nn
            _ ≤ C_cut * (C1 * (b * Real.log n)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hC1_pos.le) hC_cut_nn
            _ = C_cut * C1 * (b * Real.log n) := by ring
        have hC_eps_ge : 21 * C1 + 2 * C_drift * C1^2 + C_cut * C1 ≤ C_eps := by
          have hmax := le_max_right (10 : ℝ) (30 * C1 + 3 * C_drift * C1^2 + C_cut * C1 + 2 * C1)
          have hnn1 : 0 ≤ C1 := hC1_pos.le
          have hnn2 : 0 ≤ C_drift * C1^2 := by positivity
          linarith
        have herr : 21 * C1 * (b * Real.log n) + 2 * C_drift * C1^2 * (b * Real.log n) +
            C_cut * C1 * (b * Real.log n) ≤ ε := by
          unfold ε
          have hbl : 0 ≤ b * Real.log n := by positivity
          nlinarith
        dsimp only [C_drift, C_cut] at hdrift h2B1 hd_term hc_term herr ⊢
        linarith
      -- Iterate Wm from n - k to n
      have hWstep : ∀ j < k, Wm T f t q (n - k + (j + 1)) ≤
          (1 - ε) * Wm T f t q (n - k + j) + Real.exp (-B) := by
        intro j hj
        have h1 := trunc_exp_step T f hf (t := t) hq (by linarith : 0 ≤ B) (n - k + j)
        have h2 := hcoef j hj
        have hWnn := Wm_nonneg T f t q (n - k + j)
        rw [show n - k + (j + 1) = (n - k + j) + 1 by omega]
        dsimp only [C_cut] at h2
        nlinarith
      have hiter := iter_linear (W := fun j => Wm T f t q (n - k + j))
        (ρ := 1 - ε) (δ := Real.exp (-B)) (by linarith) (by linarith) (Real.exp_pos _).le hWstep k (le_refl k)
      dsimp only at hiter
      rw [show n - k + k = n by omega] at hiter
      have hW0 : Wm T f t q (n - k) ≤ 1 := Wm_le_one T f hf t q (n - k)
      have h1 : (1 - ε) ^ k * Wm T f t q (n - k) ≤ (n : ℝ) ^ (-(10 : ℝ)) := by
        have ha : (1 - ε) ^ k * Wm T f t q (n - k) ≤ Real.exp (-(k : ℝ) * ε) :=
          (mul_le_of_le_one_right (pow_nonneg (by linarith) k) hW0).trans
            (one_sub_pow_le_exp hε_pos.le (by linarith) k)
        have hb : 10 * Real.log n ≤ (k : ℝ) * ε := by
          unfold ε
          calc 10 * Real.log n ≤ C_eps * Real.log n := by nlinarith
            _ = 1 * (C_eps * Real.log n) := by ring
            _ ≤ ((k : ℝ) * b) * (C_eps * Real.log n) := mul_le_mul_of_nonneg_right hkb_ge (by positivity)
            _ = (k : ℝ) * (C_eps * (b * Real.log n)) := by ring
        have hc : Real.exp (-(k : ℝ) * ε) ≤ Real.exp (-10 * Real.log n) :=
          Real.exp_le_exp.mpr (by linarith)
        have hd : Real.exp (-10 * Real.log n) = (n : ℝ) ^ (-(10 : ℝ)) := by
          rw [Real.rpow_def_of_pos hnpos]; congr 1; ring
        linarith
      have h2 : (k : ℝ) * Real.exp (-B) ≤ (n : ℝ) ^ (-(9 : ℝ)) := by
        have heB : Real.exp (-B) = (n : ℝ) ^ (-(10 : ℝ)) := by
          unfold B; rw [Real.rpow_def_of_pos hnpos]; congr 1; ring
        have hk_n : (k : ℝ) ≤ (n : ℝ) := by
          have : k ≤ n := by omega
          exact_mod_cast this
        rw [heB]
        calc (k : ℝ) * (n : ℝ) ^ (-(10 : ℝ))
            ≤ (n : ℝ) * (n : ℝ) ^ (-(10 : ℝ)) := mul_le_mul_of_nonneg_right hk_n (by positivity)
          _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(10 : ℝ)) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (1 + -(10 : ℝ)) := by rw [← Real.rpow_add hnpos]
          _ = (n : ℝ) ^ (-(9 : ℝ)) := by norm_num
      have h10_9 : (n : ℝ) ^ (-(10 : ℝ)) ≤ (n : ℝ) ^ (-(9 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      exact (prob_le_Wm T f hf t q n).trans (hiter.trans (by simp only [Nat.add_zero]; linarith))
    -- Lower one-sided tail via flip symmetry: if F_n(t) ≥ q + 3ε, then P(X_n ≥ t, U < q) ≤ 2 n^{-9}
    have hlower : ∀ (t q : ℝ), q ∈ Icc (0 : ℝ) 1 → q + 3 * ε ≤ Ff T f n t →
        μ.real ({z | t ≤ Xf T f n z} ∩ {z | T.U z < q}) ≤ 2 * (n : ℝ) ^ (-(9 : ℝ)) := by
      intro t q hq hFt
      have h1q : 1 - q ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
      -- F_n(-t) = P(X_n ≤ -t) = P(X_n ≥ t) = 1 - F_n(t) + P(X_n = t) ≤ 1 - F_n(t) + Q_n(1) ≤ (1 - q) - 2ε
      have hFneg : Ff T f n (-t) ≤ (1 - q) - 2 * ε := by
        have hflip_eq : Ff T f n (-t) = μ.real {z | t ≤ Xf T f n z} := by
          unfold Ff
          rw [← T.law _ (measurableSet_le (mXf T f hf n) measurable_const)]
          congr 1; ext z; simp only [mem_preimage, mem_setOf_eq, Xf_neg, neg_le_neg_iff]
        have hatom : μ.real {z | Xf T f n z = t} ≤ Qf T f n 1 := by
          refine (measureReal_mono ?_).trans (winF_le_Qf T f n 1 t)
          intro z hz; change Xf T f n z = t at hz
          exact ⟨by linarith, le_of_eq hz⟩
        have hge : μ.real {z | t ≤ Xf T f n z} ≤ 1 - Ff T f n t + μ.real {z | Xf T f n z = t} := by
          have hsub : {z | t ≤ Xf T f n z} ⊆ {z | Xf T f n z ≤ t}ᶜ ∪ {z | Xf T f n z = t} := by
            intro z hz
            change t ≤ Xf T f n z at hz
            rcases lt_or_eq_of_le hz with hlt | heq
            · left; exact not_le.mpr hlt
            · right; exact heq.symm
          have h1 := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
          rw [measureReal_compl (measurableSet_le (mXf T f hf n) measurable_const),
            measureReal_univ_eq_one] at h1
          exact h1
        have hQn_le : Qf T f n 1 ≤ ε := by
          have h1 := hQm n (Nat.sub_le n k) (le_refl n)
          have hC1_le : C1 ≤ C_eps := by
            have := le_max_right (10 : ℝ) (30 * C1 + 3 * C_drift * C1^2 + C_cut * C1 + 2 * C1)
            have : 0 ≤ C_drift * C1^2 := by unfold C_drift; have := hf.pos0; positivity
            have : 0 ≤ C_cut * C1 := by unfold C_cut; have := Real.exp_pos (f 0); positivity
            linarith
          have hb_bl : b ≤ b * Real.log n := le_mul_of_one_le_right hb_pos.le hlog1
          unfold ε; nlinarith
        linarith
      have hflip_set : μ.real ({z | t ≤ Xf T f n z} ∩ {z | T.U z < q}) =
          μ.real ({z | Xf T f n z ≤ -t} ∩ {z | 1 - q < T.U z}) := by
        rw [← T.law _ ((measurableSet_le (mXf T f hf n) measurable_const).inter
          (measurableSet_lt measurable_const T.mU))]
        apply congrArg ENNReal.toReal
        apply measure_congr
        filter_upwards [U_flip T] with z hz
        apply propext
        change (t ≤ Xf T f n z ∧ T.U z < q) ↔ (Xf T f n (T.flip z) ≤ -t ∧ 1 - q < T.U (T.flip z))
        rw [Xf_neg, hz, neg_le_neg_iff]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
      have h1 : μ.real ({z | t ≤ Xf T f n z} ∩ {z | T.U z < q}) =
          μ.real ({z | Xf T f n z ≤ -t} ∩ {z | 1 - q < T.U z}) := hflip_set
      rw [h1]
      exact hupper (-t) (1 - q) h1q hFneg
    -- Grid union bound: J = ⌈1 / ε⌉, grid points q_i = i / J for 0 ≤ i ≤ J
    let J : ℕ := Nat.ceil (1 / ε)
    have hJ_pos : 0 < J := Nat.ceil_pos.mpr (div_pos zero_lt_one hε_pos)
    have hJ_ge : 1 / ε ≤ (J : ℝ) := Nat.le_ceil _
    have hinvJ : (1 : ℝ) / (J : ℝ) ≤ ε := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hJ_pos)]
      have := (div_le_iff₀ hε_pos).mp hJ_ge
      linarith
    have hJ_le : (J : ℝ) + 1 ≤ (n : ℝ) ^ (3 : ℝ) := by
      have h1 : (J : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have hinv_eps : 1 / ε ≤ (n : ℝ) ^ α := by
        rw [div_le_iff₀ hε_pos]
        unfold ε b
        calc (1 : ℝ) = (n : ℝ) ^ α * (n : ℝ) ^ (-α) := by rw [← Real.rpow_add hnpos]; simp
          _ ≤ (n : ℝ) ^ α * (C_eps * ((n : ℝ) ^ (-α) * Real.log n)) := by
              have hle : (n : ℝ) ^ (-α) ≤ C_eps * ((n : ℝ) ^ (-α) * Real.log n) := by
                have : 1 ≤ C_eps * Real.log n := by nlinarith
                nlinarith [Real.rpow_pos_of_pos hnpos (-α)]
              exact mul_le_mul_of_nonneg_left hle (by positivity)
      have hn_a : (n : ℝ) ^ α ≤ (n : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h := Real.rpow_le_rpow_of_exponent_le hn1 hα1.le
        simpa using h
      have hn3 : (n : ℝ) + 2 ≤ (n : ℝ) ^ (3 : ℝ) := by
        have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast h16
        rw [show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) by norm_cast]
        nlinarith [sq_nonneg (n : ℝ)]
      linarith
    -- For each grid index i ∈ range (J+1), define the bad upper/lower events via finite support extrema
    let qg : ℕ → ℝ := fun i => (i : ℝ) / (J : ℝ)
    let badU : ℕ → Set Ω := fun i =>
      let s := (ptsF T f n).filter (fun x => Ff T f n x ≤ qg i - 2 * ε)
      if h : s.Nonempty then {z | Xf T f n z ≤ s.max' h} ∩ {z | qg i < T.U z} else ∅
    let badL : ℕ → Set Ω := fun i =>
      let s := (ptsF T f n).filter (fun x => qg i + 3 * ε ≤ Ff T f n x)
      if h : s.Nonempty then {z | s.min' h ≤ Xf T f n z} ∩ {z | T.U z < qg i} else ∅
    have hcov : {z | 4 * ε < |Ff T f n (Xf T f n z) - T.U z|} ⊆
        (⋃ i ∈ Finset.range (J + 1), badU i) ∪ (⋃ i ∈ Finset.range (J + 1), badL i) := by
      intro z hz
      change 4 * ε < |Ff T f n (Xf T f n z) - T.U z| at hz
      have hU := T.unitU z
      have hF0 : 0 ≤ Ff T f n (Xf T f n z) := measureReal_nonneg
      have hF1 : Ff T f n (Xf T f n z) ≤ 1 := measureReal_le_one
      rcases lt_or_ge (Ff T f n (Xf T f n z)) (T.U z) with hlt | hge
      · -- U z - F_n(X_n z) > 4ε: pick i = ⌊(U z) * J⌋ - ... actually pick i = ⌈(F_n + 2ε) * J⌉
        left
        have hgap : 4 * ε < T.U z - Ff T f n (Xf T f n z) := by
          rw [abs_of_neg (sub_neg.mpr hlt)] at hz; linarith
        let i : ℕ := Nat.ceil ((Ff T f n (Xf T f n z) + 2 * ε) * (J : ℝ))
        have hi_ge : Ff T f n (Xf T f n z) + 2 * ε ≤ qg i := by
          unfold qg i
          rw [le_div_iff₀ (Nat.cast_pos.mpr hJ_pos)]
          exact Nat.le_ceil _
        have hi_lt : qg i < T.U z := by
          unfold qg i
          have h1 : (Nat.ceil ((Ff T f n (Xf T f n z) + 2 * ε) * (J : ℝ)) : ℝ) <
              (Ff T f n (Xf T f n z) + 2 * ε) * (J : ℝ) + 1 :=
            Nat.ceil_lt_add_one (by positivity)
          rw [div_lt_iff₀ (Nat.cast_pos.mpr hJ_pos)]
          have hJε : 1 ≤ ε * (J : ℝ) := by
            have := (div_le_iff₀ hε_pos).mp hJ_ge; linarith
          nlinarith
        have hi_range : i ∈ Finset.range (J + 1) := by
          rw [Finset.mem_range]
          have : (i : ℝ) < (J : ℝ) + 1 := by
            have : qg i < 1 := hi_lt.trans_le hU.2
            unfold qg at this
            have := (div_lt_one (Nat.cast_pos.mpr hJ_pos)).mp this
            linarith
          exact_mod_cast this
        rw [mem_iUnion₂]
        refine ⟨i, hi_range, ?_⟩
        unfold badU
        have hne : ((ptsF T f n).filter (fun x => Ff T f n x ≤ qg i - 2 * ε)).Nonempty :=
          ⟨Xf T f n z, Finset.mem_filter.mpr ⟨memF T f n z, by linarith⟩⟩
        rw [dif_pos hne]
        exact ⟨Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨memF T f n z, by linarith⟩), hi_lt⟩
      · -- F_n(X_n z) - U z > 4ε: pick i = ⌊(F_n - 3ε) * J⌋
        right
        have hgap : 4 * ε < Ff T f n (Xf T f n z) - T.U z := by
          rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hz; linarith
        let i : ℕ := Nat.floor ((Ff T f n (Xf T f n z) - 3 * ε) * (J : ℝ))
        have hpos_arg : 0 ≤ (Ff T f n (Xf T f n z) - 3 * ε) * (J : ℝ) := by
          have : 0 ≤ Ff T f n (Xf T f n z) - 3 * ε := by linarith [hU.1]
          positivity
        have hi_le : qg i ≤ Ff T f n (Xf T f n z) - 3 * ε := by
          unfold qg i
          rw [div_le_iff₀ (Nat.cast_pos.mpr hJ_pos)]
          exact Nat.floor_le hpos_arg
        have hi_gt : T.U z < qg i := by
          unfold qg i
          have h1 : (Ff T f n (Xf T f n z) - 3 * ε) * (J : ℝ) - 1 <
              (Nat.floor ((Ff T f n (Xf T f n z) - 3 * ε) * (J : ℝ)) : ℝ) := by
            linarith [Nat.lt_floor_add_one ((Ff T f n (Xf T f n z) - 3 * ε) * (J : ℝ))]
          rw [lt_div_iff₀ (Nat.cast_pos.mpr hJ_pos)]
          have hJε : 1 ≤ ε * (J : ℝ) := by
            have := (div_le_iff₀ hε_pos).mp hJ_ge; linarith
          nlinarith
        have hi_range : i ∈ Finset.range (J + 1) := by
          rw [Finset.mem_range]
          have : (i : ℝ) ≤ (J : ℝ) := by
            have : qg i ≤ 1 := hi_le.trans (by linarith)
            unfold qg at this
            exact (div_le_one (Nat.cast_pos.mpr hJ_pos)).mp this
          have : i ≤ J := by exact_mod_cast this
          omega
        rw [mem_iUnion₂]
        refine ⟨i, hi_range, ?_⟩
        unfold badL
        have hne : ((ptsF T f n).filter (fun x => qg i + 3 * ε ≤ Ff T f n x)).Nonempty :=
          ⟨Xf T f n z, Finset.mem_filter.mpr ⟨memF T f n z, by linarith⟩⟩
        rw [dif_pos hne]
        exact ⟨Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨memF T f n z, by linarith⟩), hi_gt⟩
    have hbadU_le : ∀ i ∈ Finset.range (J + 1), μ.real (badU i) ≤ 2 * (n : ℝ) ^ (-(9 : ℝ)) := by
      intro i hi
      have hiJ : i ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hqi : qg i ∈ Icc (0 : ℝ) 1 := ⟨by unfold qg; positivity,
        (div_le_one (Nat.cast_pos.mpr hJ_pos)).mpr (by exact_mod_cast hiJ)⟩
      dsimp only [badU]
      split_ifs with hne
      · exact hupper _ (qg i) hqi (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      · rw [measureReal_empty]; positivity
    have hbadL_le : ∀ i ∈ Finset.range (J + 1), μ.real (badL i) ≤ 2 * (n : ℝ) ^ (-(9 : ℝ)) := by
      intro i hi
      have hiJ : i ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hqi : qg i ∈ Icc (0 : ℝ) 1 := ⟨by unfold qg; positivity,
        (div_le_one (Nat.cast_pos.mpr hJ_pos)).mpr (by exact_mod_cast hiJ)⟩
      dsimp only [badL]
      split_ifs with hne
      · exact hlower _ (qg i) hqi (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      · rw [measureReal_empty]; positivity
    calc μ.real {z | 4 * ε < |Ff T f n (Xf T f n z) - T.U z|}
        ≤ μ.real ((⋃ i ∈ Finset.range (J + 1), badU i) ∪ (⋃ i ∈ Finset.range (J + 1), badL i)) :=
            measureReal_mono hcov
      _ ≤ μ.real (⋃ i ∈ Finset.range (J + 1), badU i) + μ.real (⋃ i ∈ Finset.range (J + 1), badL i) :=
            measureReal_union_le _ _
      _ ≤ (∑ i ∈ Finset.range (J + 1), μ.real (badU i)) +
          (∑ i ∈ Finset.range (J + 1), μ.real (badL i)) :=
            add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
      _ ≤ ((J + 1 : ℕ) : ℝ) * (2 * (n : ℝ) ^ (-(9 : ℝ))) +
          ((J + 1 : ℕ) : ℝ) * (2 * (n : ℝ) ^ (-(9 : ℝ))) := by
            refine add_le_add ?_ ?_
            · exact (Finset.sum_le_sum hbadU_le).trans_eq (by simp)
            · exact (Finset.sum_le_sum hbadL_le).trans_eq (by simp)
      _ = 4 * ((J : ℝ) + 1) * (n : ℝ) ^ (-(9 : ℝ)) := by push_cast; ring
      _ ≤ 4 * (n : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (-(9 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) (by positivity)
      _ = 4 * (n : ℝ) ^ (-(6 : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add hnpos]; norm_num
  -- Borel–Cantelli on the summable tail 4 * n^{-6}
  have hrank : ∀ᵐ z ∂μ, ∀ᶠ n : ℕ in atTop,
      |Ff T f n (Xf T f n z) - T.U z| ≤ (4 * C_eps) * ((n : ℝ) ^ (-α) * Real.log n) := by
    let E : ℕ → Set Ω := fun n =>
      {z | (4 * C_eps) * ((n : ℝ) ^ (-α) * Real.log n) < |Ff T f n (Xf T f n z) - T.U z|}
    have hsum' : ∑' n : ℕ, μ (E n) ≠ ⊤ := by
      have hreal : Summable (fun n : ℕ => μ.real (E n)) := by
        refine Summable.of_norm_bounded_eventually_nat _ majorant ?_
        filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 1] with n hn hn1
        rw [Real.norm_of_nonneg measureReal_nonneg]
        have np : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        apply le_trans _ (compareSeries n np)
        apply le_trans (b := 4 * (n : ℝ) ^ (-(6 : ℝ)))
        · simpa [E, mul_assoc] using hbad_bound n hn
        have hp : (0 : ℝ) < n := by linarith
        rw [Real.rpow_neg hp.le, show (6 : ℝ) = ↑(6 : ℕ) by norm_num, Real.rpow_natCast]
        have hi := one_div_le_one_div_of_le (by positivity : 0 < (n : ℝ)^4)
          (pow_le_pow_right₀ np (by decide : (4:ℕ) ≤ 6))
        rw [← one_div]
        linarith only [hi, mul_le_mul_of_nonneg_right
          (show (2:ℝ) ≤ n + 1 by linarith) (by positivity : 0 ≤ 2 * (1 / (n : ℝ)^4))]
      have hconv : ∀ n, μ (E n) = ENNReal.ofReal (μ.real (E n)) :=
        fun n => (ENNReal.ofReal_toReal (measure_ne_top μ (E n))).symm
      simp_rw [hconv, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hreal]
      exact ENNReal.ofReal_ne_top
    have hbc := ae_eventually_not_mem hsum'
    filter_upwards [hbc] with z hz
    filter_upwards [hz] with n hn
    exact not_lt.mp hn
  refine ⟨⟨4 * C_eps, by positivity, hrank⟩, ?_⟩
  -- Part 2: almost sure escape from rank tracking and F_n(±M) → 1/2
  have hFn_half : ∀ M : ℕ, Tendsto (fun n => Ff T f n (M : ℝ)) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n => Ff T f n (-(M : ℝ))) atTop (𝓝 (1 / 2)) := by
    intro M
    -- By flip symmetry: F_n(M) + F_n(-M) ≥ 1 and F_n(M) - F_n(-M) ≤ (2M + 1) Q_n(1) → 0
    have hsym_sum : ∀ n, 1 ≤ Ff T f n (M : ℝ) + Ff T f n (-(M : ℝ)) := by
      intro n
      have hflip : Ff T f n (-(M : ℝ)) = μ.real {z | (M : ℝ) ≤ Xf T f n z} := by
        unfold Ff
        rw [← T.law _ (measurableSet_le (mXf T f hf n) measurable_const)]
        congr 1; ext z; simp only [mem_preimage, mem_setOf_eq, Xf_neg, neg_le_neg_iff]
      rw [hflip]
      have huniv : (Set.univ : Set Ω) ⊆ {z | Xf T f n z ≤ (M : ℝ)} ∪ {z | (M : ℝ) ≤ Xf T f n z} :=
        fun z _ => le_total (Xf T f n z) (M : ℝ)
      calc (1 : ℝ) = μ.real Set.univ := measureReal_univ_eq_one.symm
        _ ≤ μ.real ({z | Xf T f n z ≤ (M : ℝ)} ∪ {z | (M : ℝ) ≤ Xf T f n z}) := measureReal_mono (μ := μ) huniv
        _ ≤ Ff T f n (M : ℝ) + μ.real {z | (M : ℝ) ≤ Xf T f n z} := measureReal_union_le _ _
    have hdiff : ∀ n, 0 < n → |Ff T f n (M : ℝ) - 1 / 2| ≤ (2 * (M : ℝ) + 1) * C_Q * (n : ℝ) ^ (-α) ∧
        |Ff T f n (-(M : ℝ)) - 1 / 2| ≤ (2 * (M : ℝ) + 1) * C_Q * (n : ℝ) ^ (-α) := by
      intro n hn
      have hle : Ff T f n (-(M : ℝ)) ≤ Ff T f n (M : ℝ) :=
        measureReal_mono fun z (hz : Xf T f n z ≤ -(M : ℝ)) => hz.trans (by linarith [Nat.cast_nonneg (α := ℝ) M])
      have hgap : Ff T f n (M : ℝ) - Ff T f n (-(M : ℝ)) ≤ (2 * (M : ℝ) + 1) * Qf T f n 1 := by
        have hsub : {z | Xf T f n z ≤ (M : ℝ)} ⊆
            {z | Xf T f n z ≤ -(M : ℝ)} ∪ winF T f (2 * (M : ℝ) + 1) n (M : ℝ) := by
          intro z hz
          by_cases h : Xf T f n z ≤ -(M : ℝ)
          · left; exact h
          · right; exact ⟨by linarith [not_le.mp h], hz⟩
        have h1 := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
        have h2 : μ.real (winF T f (2 * (M : ℝ) + 1) n (M : ℝ)) ≤ (2 * (M : ℝ) + 1) * Qf T f n 1 := by
          have := Qf_nat_mul T f n (2 * M + 1) 1 zero_le_one
          push_cast at this
          simpa using (winF_le_Qf ..).trans this
        unfold Ff; linarith
      have hgap2 : Ff T f n (M : ℝ) - Ff T f n (-(M : ℝ)) ≤ (2 * (M : ℝ) + 1) * C_Q * (n : ℝ) ^ (-α) := by
        calc Ff T f n (M : ℝ) - Ff T f n (-(M : ℝ))
            ≤ (2 * (M : ℝ) + 1) * Qf T f n 1 := hgap
          _ ≤ (2 * (M : ℝ) + 1) * (C_Q * (n : ℝ) ^ (-α)) :=
              mul_le_mul_of_nonneg_left (hQ n hn) (by positivity)
          _ = (2 * (M : ℝ) + 1) * C_Q * (n : ℝ) ^ (-α) := by ring
      have hsum_le : Ff T f n (M : ℝ) + Ff T f n (-(M : ℝ)) ≤ 1 + (2 * (M : ℝ) + 1) * Qf T f n 1 := by
        have hflip : Ff T f n (-(M : ℝ)) = μ.real {z | (M : ℝ) ≤ Xf T f n z} := by
          unfold Ff
          rw [← T.law _ (measurableSet_le (mXf T f hf n) measurable_const)]
          congr 1; ext z; simp only [mem_preimage, mem_setOf_eq, Xf_neg, neg_le_neg_iff]
        rw [hflip]
        have hinter : μ.real ({z | Xf T f n z ≤ (M : ℝ)} ∩ {z | (M : ℝ) ≤ Xf T f n z}) ≤ Qf T f n 1 := by
          refine (measureReal_mono (μ := μ) ?_).trans (winF_le_Qf T f n 1 (M : ℝ))
          intro z ⟨h1, h2⟩
          change Xf T f n z ≤ (M : ℝ) at h1
          change (M : ℝ) ≤ Xf T f n z at h2
          exact ⟨by linarith, h1⟩
        have hunion := measureReal_union_add_inter (μ := μ)
          (s := {z | Xf T f n z ≤ (M : ℝ)}) (t := {z | (M : ℝ) ≤ Xf T f n z})
          (measurableSet_le measurable_const (mXf T f hf n))
        have h1 : μ.real ({z | Xf T f n z ≤ (M : ℝ)} ∪ {z | (M : ℝ) ≤ Xf T f n z}) ≤ 1 := measureReal_le_one
        have hM1 : (1 : ℝ) ≤ 2 * (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
        have hQnn := Qf_nonneg T f n 1
        unfold Ff at *; nlinarith
      have hsum_le2 : Ff T f n (M : ℝ) + Ff T f n (-(M : ℝ)) ≤ 1 + (2 * (M : ℝ) + 1) * C_Q * (n : ℝ) ^ (-α) := by
        have h1 := mul_le_mul_of_nonneg_left (hQ n hn) (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ) + 1)
        linarith
      have h1 := hsym_sum n
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    have hzero : Tendsto (fun n : ℕ => (2 * (M : ℝ) + 1) * C_Q * (n : ℝ) ^ (-α)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop
      simpa using h.const_mul ((2 * (M : ℝ) + 1) * C_Q)
    constructor
    · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero)
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (hdiff n hn).1
    · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero)
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (hdiff n hn).2
  -- Combine rank tracking + F_n(±M) → 1/2 + U ≠ 1/2 a.e.
  have hU_ne_half : ∀ᵐ z ∂μ, T.U z ≠ 1 / 2 := by
    rw [ae_iff]; simp only [not_not]
    have h0 : μ.real {z | T.U z = 1 / 2} = 0 := by
      apply le_antisymm _ measureReal_nonneg
      apply le_of_not_gt; intro hp
      let ε := min (1 / 4 : ℝ) (μ.real {z | T.U z = 1 / 2} / 2)
      have hε : 0 < ε := lt_min (by norm_num) (by linarith)
      have hq : 1 / 2 - ε ∈ Icc (0 : ℝ) 1 := ⟨by linarith [min_le_left (1 / 4 : ℝ) (μ.real {z | T.U z = 1 / 2} / 2)], by linarith⟩
      have hdisj : Disjoint {z | T.U z ≤ 1 / 2 - ε} {z | T.U z = 1 / 2} :=
        disjoint_left.mpr fun z h1 h2 => by
          change T.U z ≤ 1 / 2 - ε at h1; change T.U z = 1 / 2 at h2; linarith
      have hsub : {z | T.U z ≤ 1 / 2 - ε} ∪ {z | T.U z = 1 / 2} ⊆ {z | T.U z ≤ 1 / 2} := by
        rintro z (h1 | h2)
        · change T.U z ≤ 1 / 2; change T.U z ≤ 1 / 2 - ε at h1; linarith
        · change T.U z ≤ 1 / 2; exact le_of_eq h2
      have hle := (measureReal_mono hsub).trans_eq (T.uniform (1 / 2) (by norm_num))
      rw [measureReal_union hdisj (T.mU (measurableSet_singleton _)), T.uniform _ hq] at hle
      linarith [min_le_right (1 / 4 : ℝ) (μ.real {z | T.U z = 1 / 2} / 2)]
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp h0
  filter_upwards [hrank, hU_ne_half] with z hrz hne
  have hF_tend : Tendsto (fun n => Ff T f n (Xf T f n z)) atTop (𝓝 (T.U z)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hrz ?_)
    simpa using hlog_o.const_mul (4 * C_eps)
  have hgt : 1 / 2 < T.U z → Tendsto (fun n => Xf T f n z) atTop atTop := by
    intro hu
    rw [tendsto_atTop]
    intro b
    let M : ℕ := Nat.ceil (max b 0)
    have hM_ge : b ≤ (M : ℝ) := (le_max_left b 0).trans (Nat.le_ceil _)
    have hev := (hFn_half M).1.eventually_lt hF_tend hu
    filter_upwards [hev] with n hn
    exact Classical.byContradiction fun hc => by
      have hle : Xf T f n z ≤ b := not_le.mp hc |>.le
      have hmono : Ff T f n (Xf T f n z) ≤ Ff T f n (M : ℝ) :=
        measureReal_mono fun y (hy : Xf T f n y ≤ Xf T f n z) => hy.trans (hle.trans hM_ge)
      linarith
  have hlt : T.U z < 1 / 2 → Tendsto (fun n => Xf T f n z) atTop atBot := by
    intro hu
    rw [tendsto_atBot]
    intro b
    let M : ℕ := Nat.ceil (max (-b) 0)
    have hM_le : -(M : ℝ) ≤ b := by
      have : -b ≤ (M : ℝ) := (le_max_left (-b) 0).trans (Nat.le_ceil _)
      linarith
    have hev := hF_tend.eventually_lt (hFn_half M).2 hu
    filter_upwards [hev] with n hn
    exact Classical.byContradiction fun hc => by
      have hge : b ≤ Xf T f n z := not_le.mp hc |>.le
      have hmono : Ff T f n (-(M : ℝ)) ≤ Ff T f n (Xf T f n z) :=
        measureReal_mono fun y (hy : Xf T f n y ≤ -(M : ℝ)) => hy.trans (hM_le.trans hge)
      linarith
  constructor
  · constructor
    · intro htop
      rcases lt_or_gt_of_ne hne with h | h
      · exfalso
        have hbot := hlt h
        have h1 := (tendsto_atTop.mp htop 1).and (tendsto_atBot.mp hbot 0)
        obtain ⟨n, hn1, hn0⟩ := h1.exists
        linarith
      · exact h
    · exact hgt
  · constructor
    · intro hbot
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exfalso
        have htop := hgt h
        have h1 := (tendsto_atTop.mp htop 1).and (tendsto_atBot.mp hbot 0)
        obtain ⟨n, hn1, hn0⟩ := h1.exists
        linarith
    · exact hlt

end RankSection
end
end Critical.SharpRank
