import AdS4CFT3.ThermalHairJostSlabSolution

/-!
# The Jost seed on the whole open black-hole exterior

Finite-slab solutions agree before the first cutoff, including the
singular horizon. Taking a locally consistent exhaustion gives a
single continuous field on [R,∞). This is an actual infinite-exterior
construction, not a family of profiles with unrelated IR data.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter MeasureTheory
open scoped Topology Interval

variable {R u b c M : ℝ} {w V : ℝ→ℂ} {p : ℝ→ℝ} {a : ℂ} {h : ℝ→ℂ}

lemma trim_agrees {f : ℝ→ℂ} (ub : u≤b) {x : ℝ} (xu : x≤u) : trim R u f x=trim R b f x := by
  by_cases E:R<x
  · simp [trim,show x∈Ioc R u from ⟨E,xu⟩,show x∈Ioc R b from ⟨E,xu.trans ub⟩]
  · simp [trim,show x∉Ioc R u from fun j=>E j.1,show x∉Ioc R b from fun j=>E j.1]

lemma inner_agrees (ub : u≤b) {y : ℝ} (e : y∈Icc R u) :
    inner R u w V h y=inner R b w V h y := by
  apply intervalIntegral.integral_congr
  intro x v; rw [uIcc_of_le e.1] at v
  exact trim_agrees ub (v.2.trans e.2)

lemma integral_agrees (ub : u≤b) {r : ℝ} (e : r∈Icc R u) :
    integral R u w V p h r=integral R b w V p h r := by
  apply intervalIntegral.integral_congr
  intro x v; rw [uIcc_of_le e.1] at v
  have xu:=v.2.trans e.2
  unfold flux; rw [trim_agrees ub xu]
  unfold trim; split_ifs with hx
  · dsimp only; rw [inner_agrees ub (show x∈Icc R u from ⟨v.1,xu⟩)]
  · rfl

lemma Solves.shorten (H : Solves R b w V p a h) (ub : u≤b) : Solves R u w V p a h := by
  refine ⟨H.continuous,?_⟩
  intro r e; rw [integral_agrees ub e]; exact H.equation r ⟨e.1,e.2.trans ub⟩

def Admissible (R : ℝ) (w V : ℝ→ℂ) (p : ℝ→ℝ) : Prop :=
  ∀ b,R<b → ∃ c M : ℝ,Patch R b c M w V p

lemma overlap (Q : Admissible R w V p) {f g : ℝ→ℂ}
    (ub : R<u) (bb : R<b) (F : Solves R u w V p a f) (G : Solves R b w V p a g)
    {x : ℝ} (xr : R≤x) (xu : x≤u) (xb : x≤b) : f x=g x := by
  obtain ⟨_,_,A⟩:=Q (min u b) (lt_min ub bb)
  exact A.unique_on_slab (F.shorten (min_le_left ..)) (G.shorten (min_le_right ..)) ⟨xr,le_min xu xb⟩

structure ExteriorSeed (R : ℝ) (w V : ℝ→ℂ) (p : ℝ→ℝ) (a : ℂ) (h : ℝ→ℂ) : Prop where
  continuous : Continuous h
  horizon : h R=a
  slab : ∀ b,R<b → Solves R b w V p a h

theorem global_seed (Q : Admissible R w V p) (a : ℂ) : ∃ h,ExteriorSeed R w V p a h := by
  classical
  have finite (t : ℝ) (ht : R<t) : ∃ f,Solves R t w V p a f:=by
    obtain ⟨_,_,A⟩:=Q t ht; exact A.exists_slab a
  choose f F using finite
  let q (x : ℝ):=max R x
  have qC:Continuous q:=continuous_const.max continuous_id
  have qb (x : ℝ):R<q x+1:=(le_max_left R x).trans_lt (lt_add_one _)
  let h (x : ℝ):=f (q x+1) (qb x) (q x)
  have coincide (t : ℝ) (ht : R<t) (x : ℝ) (e : q x≤t) : h x=f t ht (q x):=
    overlap Q (qb x) ht (F _ _) (F _ _) (le_max_left ..) (le_of_lt (lt_add_one _)) e
  have hc:Continuous h:=by
    apply continuous_iff_continuousAt.mpr; intro x
    let t:=q x+1
    have xl:q x<t:=lt_add_one _
    have ht:R<t:=qb x
    apply ((F t ht).continuous.comp qC).continuousAt.congr_of_eventuallyEq
    filter_upwards [qC.continuousAt (x:=x) (Iio_mem_nhds xl)] with y v
    exact coincide t ht y (show q y<t from v).le
  have slab (t : ℝ) (j : R<t) : Solves R t w V p a h:=by
    have eq:EqOn h (f t j) (Icc R t):=by
      intro x e; simpa only [q,max_eq_right e.1] using coincide t j x (by simpa only [q,max_eq_right e.1] using e.2)
    refine ⟨hc,?_⟩
    intro x ex
    rw [integral_local (w:=w) (V:=V) (p:=p) (eq.mono Ioc_subset_Icc_self),eq ex]
    exact (F t j).equation x ex
  exact ⟨h,hc,(slab (R+1) (lt_add_one _)).horizon (le_of_lt (lt_add_one _)),slab⟩

theorem exterior_seed_unique (Q : Admissible R w V p) {f g : ℝ→ℂ}
    (F : ExteriorSeed R w V p a f) (G : ExteriorSeed R w V p a g) : EqOn f g (Ici R) := by
  intro x hx
  have j:R<x+1:=(show R≤x from hx).trans_lt (lt_add_one _)
  obtain ⟨_,_,A⟩:=Q _ j
  exact A.unique_on_slab (F.slab _ j) (G.slab _ j) ⟨hx,(lt_add_one _).le⟩

#print axioms global_seed
#print axioms exterior_seed_unique
end AdS4CFT3.Scalar.Thermal.Jost
