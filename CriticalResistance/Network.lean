import CriticalResistance.Pathwise

/-!
Theorem 1. The graph grows by simultaneous leaf replacement.
splitGraph relates the two traversals *as lists*, including row identities.
Current and Potential are total maps; only their finite restrictions are used.
exactPower compares sets, not just optimal values. conductance obtains the
unit-voltage semantics without assuming a variational principle.
-/
open Filter MeasureTheory Set
open scoped Topology
namespace Critical.Network
open Canonical
noncomputable section

inductive Node
  | s | t | mid (w : V)
  deriving DecidableEq
open Node

structure Edge where
  id : V
  a : Node
  b : Node

abbrev Table := List Edge

def vertices (g : Table) : Finset Node :=
  (g.map Edge.a).toFinset ∪ (g.map Edge.b).toFinset

/-- An old edge is discarded; its word names its junction only for a series gate. -/
def replace (z : Lab) (e : Edge) : Table :=
  [⟨e.id ++ [false], e.a, if z e.id then mid e.id else e.b⟩,
   ⟨e.id ++ [true], if z e.id then mid e.id else e.a, e.b⟩]

def graph : ℕ → Lab → Table
  | 0, _ => [⟨[],s,t⟩]
  | n+1,z => (graph n z).flatMap (replace z)

/-- Prefix internal names. In series identify just left.t and right.s;
in parallel identify both sources and both sinks. -/
def embed (gate side : Bool) : Node → Node
  | s => if gate && side then mid [] else s
  | t => if gate && !side then mid [] else t
  | mid w => mid (side :: w)

def liftE (gate side : Bool) (e : Edge) : Edge :=
  ⟨side :: e.id, embed gate side e.a, embed gate side e.b⟩

lemma natural (g : Table) (z : Lab) (d b : Bool) :
    (g.map (liftE d b)).flatMap (replace z) =
      (g.flatMap (replace (sub b z))).map (liftE d b) := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
    cases h : z (b :: e.id) <;> simp [replace,liftE,sub,h,embed]

theorem splitGraph (n : ℕ) (z : Lab) :
    graph (n+1) z =
    (graph n (sub false z)).map (liftE (z []) false) ++
    (graph n (sub true z)).map (liftE (z []) true) := by
  induction n with
  | zero => cases h : z [] <;> simp [graph,replace,liftE,embed,h]
  | succ n ih =>
    rw [graph, ih, List.flatMap_append, natural, natural, graph, graph]

def words : ℕ → List V
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem ids (n : ℕ) (z : Lab) : (graph n z).map Edge.id = words n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [splitGraph,List.map_append,words]
    congr 1
    · rw [← ih (sub false z),List.map_map,List.map_map]; rfl
    · rw [← ih (sub true z),List.map_map,List.map_map]; rfl

theorem distinct (n : ℕ) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.nodup_append]
    refine ⟨ih.map List.cons_injective, ih.map List.cons_injective, ?_⟩
    intro v h k
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    simp at k

theorem generation (n : ℕ) (w : V) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words,ih]

lemma ends (g : Table) (x : Node) :
    x ∈ vertices g ↔ ∃ e ∈ g, e.a = x ∨ e.b = x := by
  simp [vertices,or_and_right,← exists_or, and_or_left]

theorem nodes (n : ℕ) (z : Lab) (w : V) :
    mid w ∈ vertices (graph n z) ↔ w.length < n ∧ z w = true := by
  induction n with
  | zero => simp [vertices,graph]
  | succ n ih =>
    rw [graph,ends]
    constructor
    · rintro ⟨e,h,k⟩
      obtain ⟨f,hf,h⟩ := List.mem_flatMap.mp h
      have len := (generation n f.id).mp (by rw [← ids n z]; exact List.mem_map_of_mem hf)
      have old (p : f.a = mid w ∨ f.b = mid w) :=
        (ih.mp ((ends _ _).mpr ⟨f,hf,p⟩)).imp_left Nat.lt_succ_of_lt
      cases u : z f.id <;> simp [replace,u] at h <;>
        rcases h with rfl|rfl <;> simp at k
      · exact old k
      · exact old k
      · rcases k with p|p
        · exact old (.inl p)
        · subst w; exact ⟨by omega,u⟩
      · rcases k with p|p
        · subst w; exact ⟨by omega,u⟩
        · exact old (.inr p)
    · rintro ⟨l,u⟩
      by_cases c : w.length < n
      · obtain ⟨f,hf,h⟩ := (ends _ _).mp (ih.mpr ⟨c,u⟩)
        rcases h with h|h
        · exact ⟨_, List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_self⟩, Or.inl h⟩
        · exact ⟨_, List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_of_mem _ List.mem_cons_self⟩, Or.inr h⟩
      · have m : w ∈ (graph n z).map Edge.id := by rw [ids,generation]; omega
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp m
        exact ⟨_,List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_self⟩,Or.inr (by simp [u])⟩


theorem terminals (n z) : s ∈ vertices (graph n z) ∧ t ∈ vertices (graph n z) := by
  suffices h : (∃ e ∈ graph n z, e.a = s) ∧ (∃ e ∈ graph n z, e.b = t) by
    obtain ⟨⟨e,he,a⟩,⟨f,hf,b⟩⟩ := h
    exact ⟨(ends _ _).mpr ⟨e,he,.inl a⟩,(ends _ _).mpr ⟨f,hf,.inr b⟩⟩
  induction n with
  | zero => simp [graph]
  | succ n ih =>
    obtain ⟨⟨e,he,a⟩,⟨f,hf,b⟩⟩ := ih
    rw [graph]
    exact ⟨⟨_,List.mem_flatMap.mpr ⟨e,he,List.mem_cons_self⟩,a⟩,
      ⟨_,List.mem_flatMap.mpr ⟨f,hf,List.mem_cons_of_mem _ List.mem_cons_self⟩,b⟩⟩

theorem noLoops (n z) (e : Edge) (he : e ∈ graph n z) : e.a ≠ e.b := by
  induction n generalizing e with
  | zero =>
    simp [graph] at he
    subst e; simp
  | succ n ih =>
    rw [graph] at he
    obtain ⟨f,hf,h⟩ := List.mem_flatMap.mp he
    have l := (generation n f.id).mp (by rw [← ids n z]; exact List.mem_map_of_mem hf)
    have k : mid f.id ∉ vertices (graph n z) := by simp [nodes,l]
    have a : f.a ≠ mid f.id := fun eq => k ((ends _ _).mpr ⟨f,hf,.inl eq⟩)
    have b : f.b ≠ mid f.id := fun eq => k ((ends _ _).mpr ⟨f,hf,.inr eq⟩)
    cases u : z f.id <;> simp [replace,u] at h <;>
      rcases h with rfl|rfl <;> simp [ih f hf,a,b.symm]

theorem edgeCount (n z) : (graph n z).length = 2^n := by
  have h : (words n).length = 2^n := by
    induction n with
    | zero => simp [words]
    | succ n ih => simp [words,ih,pow_succ,mul_two]
  simpa only [List.length_map] using (congrArg List.length (ids n z)).trans h

abbrev Current := V → ℝ
abbrev Potential := Node → ℝ

def cost (g : Table) (f : Current) : ℝ := (g.map fun e => f e.id ^ 2).sum

def work (g : Table) (f : Current) (p : Potential) : ℝ :=
  (g.map fun e => f e.id * (p e.a - p e.b)).sum

def delta (x : Node) : Potential := fun y => if y = x then 1 else 0

/-- Net outward current: each oriented row contributes +f at a and -f at b. -/
def net (g : Table) (f : Current) (x : Node) := work g f (delta x)

def Flow (g : Table) (f : Current) (i : ℝ) : Prop :=
  ∀ x, net g f x = i * (delta x s - delta x t)

theorem offTable (g : Table) (f : Current) (v : Node) (hv : v ∉ vertices g) :
    net g f v = 0 := by
  have h : (g.map fun e => f e.id * (delta v e.a - delta v e.b)) = g.map (fun _ => (0:ℝ)) := by
    apply List.map_congr_left
    intro e he
    have a : e.a ≠ v := fun eq => hv ((ends _ _).mpr ⟨e,he,.inl eq⟩)
    have b : e.b ≠ v := fun eq => hv ((ends _ _).mpr ⟨e,he,.inr eq⟩)
    simp [delta,a,b]
  unfold net work
  rw [h]; simp

def attainable (g : Table) (i : ℝ) : Set ℝ :=
  {a | ∃ f, Flow g f i ∧ a = cost g f}

lemma pairSum (g : Table) (f : Current) (p : Potential) (u : Finset Node)
    (h : ∀ e ∈ g, e.a ∈ u ∧ e.b ∈ u) :
    ∑ x ∈ u, net g f x * p x = work g f p := by
  induction g with
  | nil => simp [net,work]
  | cons e g ih =>
    have k (x) : net (e :: g) f x =
        f e.id * (delta x e.a - delta x e.b) + net g f x := by simp [net,work]
    have a := h e List.mem_cons_self
    simp only [k,add_mul,Finset.sum_add_distrib,ih (fun d hd => h d (List.mem_cons_of_mem e hd))]
    simp only [mul_sub,sub_mul,Finset.sum_sub_distrib]
    simp [delta,a.1,a.2,work,mul_sub]

theorem tests (g : Table) (f : Current) (i : ℝ) :
    Flow g f i ↔ ∀ p, work g f p = i * (p s - p t) := by
  constructor
  · intro h p
    let u := insert s (insert t (vertices g))
    have a : s ∈ u := by simp [u]
    have b : t ∈ u := by simp [u]
    have hu (e) (he : e ∈ g) : e.a ∈ u ∧ e.b ∈ u := by
      have ha := (ends g e.a).mpr ⟨e,he,.inl rfl⟩
      have hb := (ends g e.b).mpr ⟨e,he,.inr rfl⟩
      simp [u,ha,hb]
    rw [← pairSum g f p u hu]
    unfold Flow at h
    simp only [h,mul_sub,sub_mul,Finset.sum_sub_distrib]
    simp [delta,a,b]
  · exact fun h x => h (delta x)

/-- Internal conservation alone fixes the sink once the source is read. -/
lemma internal (g : Table) (f : Current)
    (h : ∀ w, net g f (mid w) = 0) : Flow g f (net g f s) := by
  have hz : work g f (fun _ => 1) = 0 := by simp [work]
  let u := insert s (insert t (vertices g))
  have hu (e) (he : e ∈ g) : e.a ∈ u ∧ e.b ∈ u := by
    have ha := (ends g e.a).mpr ⟨e,he,.inl rfl⟩
    have hb := (ends g e.b).mpr ⟨e,he,.inr rfl⟩
    simp [u,ha,hb]
  have k (x) : net g f x = net g f s * delta x s + net g f t * delta x t := by
    cases x <;> simp [delta,h]
  rw [← pairSum g f _ u hu] at hz
  simp only [mul_one] at hz
  conv at hz => lhs; arg 2; ext x; rw [k x]
  simp [Finset.sum_add_distrib,delta,u] at hz
  intro x
  cases x <;> simp [delta,h]
  linarith

theorem finiteKCL (n z f i) :
    Flow (graph n z) f i ↔ net (graph n z) f s = i ∧
      ∀ w, mid w ∈ vertices (graph n z) → net (graph n z) f (mid w) = 0 := by
  constructor
  · intro h
    constructor
    · rw [h]; simp [delta]
    · intro w _; rw [h]; simp [delta]
  · rintro ⟨a,b⟩
    rw [← a]
    apply internal
    intro w
    by_cases h : mid w ∈ vertices (graph n z)
    · exact b w h
    · exact offTable _ _ _ h

def branch (b : Bool) (f : Current) : Current := fun w => f (b :: w)
def glue (l r : Current) : Current
  | [] => 0
  | false :: w => l w
  | true :: w => r w

def join (d : Bool) (g k : Table) :=
  g.map (liftE d false) ++ k.map (liftE d true)

lemma costs (d g k f) : cost (join d g k) f =
    cost g (branch false f) + cost k (branch true f) := by
  simp [cost,join,liftE,branch,Function.comp_def]

lemma works (d g k f p) : work (join d g k) f p =
    work g (branch false f) (p ∘ embed d false) +
    work k (branch true f) (p ∘ embed d true) := by
  simp [work,join,liftE,branch,Function.comp_def]

lemma inside (d g k f w) :
    net (join d g k) f (mid (false :: w)) = net g (branch false f) (mid w) ∧
    net (join d g k) f (mid (true :: w)) = net k (branch true f) (mid w) := by
  have a (b c : Bool) : delta (mid (b :: w)) ∘ embed d c =
      if c = b then delta (mid w) else fun _ => 0 := by
    funext x
    cases x <;> cases d <;> cases b <;> cases c <;> simp [delta,embed]
  simp only [net,works,a]
  simp [work]


lemma flowJoin (d g k f i) : Flow (join d g k) f i ↔
    ∃ l r : ℝ, (if d then l = i ∧ r = i else l+r = i) ∧
      Flow g (branch false f) l ∧ Flow k (branch true f) r := by
  constructor
  · intro h
    have zero (w) : net (join d g k) f (mid w) = 0 := by rw [h]; simp [delta]
    have L := internal g (branch false f) (fun w => (inside d g k f w).1.symm.trans (zero _))
    have R := internal k (branch true f) (fun w => (inside d g k f w).2.symm.trans (zero _))
    refine ⟨_,_,?_,L,R⟩
    have eqn (p) := (tests _ _ _).mp h p
    simp only [works,(tests _ _ _).mp L,(tests _ _ _).mp R] at eqn
    have a := eqn (delta s)
    have b := eqn (delta t)
    cases d <;> simp [embed,delta] at a b ⊢
    · exact a
    · exact ⟨a,b⟩
  · rintro ⟨l,r,c,L,R⟩
    apply (tests _ _ _).mpr
    intro p
    rw [works,(tests _ _ _).mp L,(tests _ _ _).mp R]
    cases d <;> simp [embed] at c ⊢
    · rw [← c,add_mul]
    · rw [c.1,c.2]; ring

/-- Restrict one current, or glue two currents (no positivity condition). -/
theorem exactPower (n : ℕ) (z : Lab) (i : ℝ) :
    attainable (graph n z) i = power n z i := by
  induction n generalizing z i with
  | zero =>
    ext a
    rw [graph,power]
    constructor
    · rintro ⟨f,h,rfl⟩
      have c := h s
      simp [net,work,delta] at c
      simp [cost,c]
    · intro h
      refine ⟨fun _ => i,?_,?_⟩
      · intro x; simp [net,work]
      · simpa [cost] using h
  | succ n ih =>
    ext e
    rw [splitGraph,power]
    change (∃ f, Flow (join _ _ _) f i ∧ e = cost (join _ _ _) f) ↔ _
    constructor
    · rintro ⟨f,h,rfl⟩
      obtain ⟨l,r,c,L,R⟩ := (flowJoin _ _ _ _ _).mp h
      refine ⟨l,r,_,_,c,?_,?_,costs _ _ _ _⟩
      · rw [← ih]; exact ⟨_,L,rfl⟩
      · rw [← ih]; exact ⟨_,R,rfl⟩
    · rintro ⟨l,r,a,b,c,L,R,rfl⟩
      rw [← ih] at L R
      obtain ⟨f,hf,rfl⟩ := L
      obtain ⟨g,hg,rfl⟩ := R
      refine ⟨glue f g,(flowJoin _ _ _ _ _).mpr ⟨l,r,c,hf,hg⟩,?_⟩
      rw [costs]; rfl

def minimum (n : ℕ) (z : Lab) := sInf (attainable (graph n z) 1)

theorem least (n z i) :
    IsLeast (attainable (graph n z) i) (resistance n z * i^2) := by
  rw [exactPower]; exact energy n z i

theorem value (n z) : minimum n z = resistance n z := by
  rw [minimum,exactPower,unitFlow]


/- Unit resistors, one orientation per row. -/
def Ohm (g : Table) (f : Current) (p : Potential) : Prop :=
  ∀ e ∈ g, f e.id = p e.a - p e.b

def voltage (g : Table) (i : ℝ) : Prop :=
  ∃ f p, Flow g f i ∧ Ohm g f p ∧ p s = 1 ∧ p t = 0

def combine (A B M : ℝ) (p q : Potential) : Potential
  | s => A
  | t => B
  | mid [] => M
  | mid (false :: w) => p (mid w)
  | mid (true :: w) => q (mid w)

lemma ohmJoin {d g k f p q P}
    (L : Ohm g (branch false f) p) (R : Ohm k (branch true f) q)
    (a : P ∘ embed d false = p) (b : P ∘ embed d true = q) :
    Ohm (join d g k) f P := by
  intro e he
  rcases List.mem_append.mp he with h|h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    rw [← a] at L
    exact L x hx
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    rw [← b] at R
    exact R x hx

/-- Existence for prescribed current and sink potential. -/
theorem potential (n : ℕ) (z : Lab) (i B : ℝ) :
    ∃ f p, Flow (graph n z) f i ∧ Ohm (graph n z) f p ∧
      p s = B + resistance n z * i ∧ p t = B := by
  induction n generalizing z i B with
  | zero =>
    refine ⟨fun _ => i,fun x => B + i * delta s x,?_,?_,?_,?_⟩
    · intro x; simp [graph,net,work]
    · intro e he
      simp [graph] at he
      subst e
      simp [delta]
    · simp [resistance,delta]
    · simp [delta]
  | succ n ih =>
    let x := resistance n (sub false z)
    let y := resistance n (sub true z)
    have hx : 0 < x := posR _ _
    have hy : 0 < y := posR _ _
    rw [splitGraph,resistance]
    cases h : z []
    · let l := y*i/(x+y)
      let r := x*i/(x+y)
      have c : l+r = i := by unfold l r; field_simp; ring
      let A := B + (x⁻¹+y⁻¹)⁻¹*i
      obtain ⟨f,p,hf,ofl,ps,pt⟩ := ih (sub false z) l B
      obtain ⟨g,q,hg,ofr,qs,qt⟩ := ih (sub true z) r B
      have a : p s = A := by rw [ps]; change B + x*l = A; unfold A l; field_simp; ring
      have b : q s = A := by rw [qs]; change B + y*r = A; unfold A r; field_simp; ring
      refine ⟨glue f g,combine A B 0 p q,?_,?_,rfl,rfl⟩
      · exact (flowJoin false _ _ _ _).mpr ⟨l,r,c,hf,hg⟩
      · apply ohmJoin (f := glue f g) (d := false) (g := graph n (sub false z))
          (k := graph n (sub true z)) (p := p) (q := q) ofl ofr
        · funext v; cases v <;> simp [embed,combine,a,pt]
        · funext v; cases v <;> simp [embed,combine,b,qt]
    · let M := B + y*i
      let A := B + (x+y)*i
      obtain ⟨f,p,hf,ofl,ps,pt⟩ := ih (sub false z) i M
      obtain ⟨g,q,hg,ofr,qs,qt⟩ := ih (sub true z) i B
      have a : p s = A := by rw [ps]; change M + x*i = A; unfold M A; ring
      have b : q s = M := qs
      refine ⟨glue f g,combine A B M p q,?_,?_,rfl,rfl⟩
      · exact (flowJoin true _ _ _ _).mpr ⟨i,i,⟨rfl,rfl⟩,hf,hg⟩
      · apply ohmJoin (f := glue f g) (d := true) (g := graph n (sub false z))
          (k := graph n (sub true z)) (p := p) (q := q) ofl ofr
        · funext v; cases v <;> simp [embed,combine,a,pt]
        · funext v; cases v <;> simp [embed,combine,b,qt]

/-- Pairing each current against the other voltage uses each edge once. -/
lemma reciprocity {g f k p q i j} (F : Flow g f i) (K : Flow g k j)
    (P : Ohm g f p) (Q : Ohm g k q) :
    i * (q s - q t) = j * (p s - p t) := by
  rw [← (tests _ _ _).mp F,← (tests _ _ _).mp K]
  unfold work
  congr 1
  apply List.map_congr_left
  intro e he
  rw [P e he,Q e he,mul_comm]

theorem conductance (n z i) : voltage (graph n z) i ↔ i = (minimum n z)⁻¹ := by
  rw [value]
  have h := posR n z
  obtain ⟨f,p,F,P,a,b⟩ := potential n z (resistance n z)⁻¹ 0
  rw [zero_add,mul_inv_cancel₀ h.ne'] at a
  constructor
  · rintro ⟨k,q,K,Q,c,d⟩
    simpa [a,b,c,d] using reciprocity K F Q P
  · rintro rfl; exact ⟨f,p,F,P,a,b⟩

theorem voltageResistance (n z) :
    {r : ℝ | ∃ i, voltage (graph n z) i ∧ r = i⁻¹} = {minimum n z} := by
  ext r
  simp [conductance]

theorem ohmicCost {n z f p i} (F : Flow (graph n z) f i) (P : Ohm (graph n z) f p) :
    cost (graph n z) f = minimum n z * i^2 := by
  obtain ⟨k,q,K,Q,c,d⟩ := potential n z 1 0
  have r := reciprocity K F Q P
  simp [c,d] at r
  have w : cost (graph n z) f = work (graph n z) f p := by
    unfold cost work
    congr 1
    apply List.map_congr_left
    intro e he
    rw [P e he,sq]
  rw [w,(tests _ _ _).mp F,r,value]
  ring


theorem prefixGraph (n : ℕ) (z y : Lab) (h : ∀ v : V, v.length < n → z v = y v) :
    graph n z = graph n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [graph,graph,ih (fun v hv => h v (by omega))]
    have eq : (graph n y).map (replace z) = (graph n y).map (replace y) := by
      apply List.map_congr_left
      intro e he
      have l := (generation n e.id).mp (by rw [← ids n y]; exact List.mem_map_of_mem he)
      simp [replace,h e.id (by omega)]
    rw [List.flatMap_def,List.flatMap_def,eq]

/-- A specified past pattern and a new pattern on current edge IDs.
The two assignments need not agree outside the respective finite sets. -/
theorem fresh (ν : Measure Lab) [IsProbabilityMeasure ν] (law : Fair ν)
    (n : ℕ) (past now : Finset V) (a b : Lab)
    (hp : ∀ v ∈ past, v.length < n) (hn : ∀ v ∈ now, v ∈ words n) :
    ν.real (cyl past a ∩ cyl now b) = ν.real (cyl past a) * (1/2:ℝ)^now.card := by
  have hd : Disjoint past now := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact (hp v hv).ne ((generation n v).mp (hn v hw))
  let c : Lab := fun v => if v ∈ past then a v else b v
  have E : cyl past a ∩ cyl now b = cyl (past ∪ now) c := by
    ext z
    constructor
    · rintro ⟨ha,hb⟩ v hv
      rcases Finset.mem_union.mp hv with h|h
      · simpa [c,h] using ha v h
      · have k := Finset.disjoint_right.mp hd h
        simpa [c,k] using hb v h
    · intro u
      constructor
      · intro v h; simpa [c,h] using u v (Finset.mem_union_left _ h)
      · intro v h
        have k := Finset.disjoint_right.mp hd h
        simpa [c,k] using u v (Finset.mem_union_right _ h)
  rw [E,law,law,Finset.card_union_of_disjoint hd,pow_add]

theorem paths {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (labels : Ω → Lab) (ml : Measurable labels)
    (iid : ∀ (u : Finset V) (a : Lab),
      μ.real {z | ∀ v ∈ u, labels z v = a v} = (1/2:ℝ)^u.card) :
    (∃ U : Lab → ℝ, Measurable U ∧ (∀ z, U z ∈ Icc (0:ℝ) 1) ∧
      (∀ q ∈ Icc (0:ℝ) 1, μ.real {z | U (labels z) ≤ q} = q) ∧
      ∀ᵐ z ∂μ, (Tendsto (fun n => minimum n (labels z)) atTop atTop ↔
        1/2 < U (labels z)) ∧
        (Tendsto (fun n => minimum n (labels z)) atTop (𝓝 0) ↔ U (labels z) < 1/2)) ∧
    μ.real {z | Tendsto (fun n => minimum n (labels z)) atTop atTop} = 1/2 ∧
    μ.real {z | Tendsto (fun n => minimum n (labels z)) atTop (𝓝 0)} = 1/2 := by
  simp only [value]
  exact onOriginalSpace labels ml iid

theorem exampleCoins :
    coins.real {z | Tendsto (fun n => minimum n z) atTop atTop} = 1/2 ∧
    coins.real {z | Tendsto (fun n => minimum n z) atTop (𝓝 0)} = 1/2 := by
  simp only [value]
  exact concrete

end
end Critical.Network
