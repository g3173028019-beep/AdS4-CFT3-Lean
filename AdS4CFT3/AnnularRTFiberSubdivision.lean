import AdS4CFT3.AnnularRTFiberChains

/-!
# Attaining and cutting at a real peak in a finite-sheet meridian

A glued interval component need not arrive with a marked waist. The
maximum is attained on an actual compact smooth piece. Subdivision at
that point preserves its exact pullback Gram area. This removes the
common-waist hypothesis from network inputs.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def FiberChain.append {p q r : FiberEnd} (C : FiberChain p q) (D : FiberChain q r) : FiberChain p r := by
  induction C with
  | nil => exact D
  | cons e c ih => exact .cons e (ih D)

theorem FiberChain.append_mass {p q r : FiberEnd} (C : FiberChain p q) (D : FiberChain q r) :
    (C.append D).mass=C.mass+D.mass := by
  induction C with
  | nil => simp [append,mass]
  | cons e c ih =>
    change e.mass+(c.append D).mass=(e.mass+c.mass)+D.mass
    rw [ih]; ring

theorem FiberChain.append_bound {p q r : FiberEnd} (C : FiberChain p q) (D : FiberChain q r) (a : ℝ) :
    (C.append D).heightBound a ↔ C.heightBound a ∧ D.heightBound a := by
  induction C with
  | nil => simp [append,heightBound]
  | cons e c ih =>
    change (_ ∧ (c.append D).heightBound a) ↔ (_ ∧ c.heightBound a) ∧ D.heightBound a
    rw [ih,and_assoc]

theorem FiberChain.weaken_bound {p q : FiberEnd} {a b : ℝ} (C : FiberChain p q) (H : C.heightBound a)
    (ab : a≤b) : C.heightBound b := by
  induction C with
  | nil => trivial
  | cons e c ih => exact ⟨fun s S=>(H.1 s S).trans ab,ih H.2⟩

def fiberPoint (c : MeridianCurve) (s : ℝ) : FiberEnd := ⟨c.height s,c.logScale s⟩

def FiberArc.slice {p q : FiberEnd} (e : FiberArc p q) (l r : ℝ) (le : e.l≤l) (lr : l≤r) (re : r≤e.r) :
    FiberArc (fiberPoint e.c l) (fiberPoint e.c r) where
  c := e.c
  l := l
  r := r
  ordered := lr
  smooth := MeridianCurve.smooth_mono e.smooth (Icc_subset_Icc le re)
  positive := fun s S=>e.positive s (Icc_subset_Icc le re S)
  interiorHeight := fun s S=>e.interiorHeight s ⟨le.trans_lt S.1,S.2.trans_le re⟩
  startHeight := rfl
  endHeight := rfl
  startLog := rfl
  endLog := rfl
  heightAngle := e.heightAngle
  scaleAngle := e.scaleAngle
  θ := e.θ
  gramIntegrable := e.gramIntegrable.mono_set (by rw [uIcc_of_le lr,uIcc_of_le e.ordered]; exact Icc_subset_Icc le re)

def FiberArc.relabel {p q x y : FiberEnd} (e : FiberArc p q) (P : p=x) (Q : q=y) : FiberArc x y :=
  { e with
    startHeight := e.startHeight.trans (congrArg FiberEnd.height P)
    endHeight := e.endHeight.trans (congrArg FiberEnd.height Q)
    startLog := e.startLog.trans (congrArg FiberEnd.scale P)
    endLog := e.endLog.trans (congrArg FiberEnd.scale Q) }

theorem FiberArc.split_peak {p q : FiberEnd} (e : FiberArc p q) :
    ∃(m : FiberEnd) (L : FiberArc p m) (R : FiberArc m q),
      m.height∈Ioc (0:ℝ) 1 ∧ L.mass+R.mass=e.mass ∧ p.height≤m.height ∧ q.height≤m.height ∧
      (∀s∈Icc e.l e.r,e.c.height s≤m.height) ∧
      (∀s∈Icc L.l L.r,L.c.height s≤m.height) ∧ (∀s∈Icc R.l R.r,R.c.height s≤m.height) := by
  have HC : ContinuousOn e.c.height (Icc e.l e.r) := fun s S=>(e.smooth.1 s S).1.continuousAt.continuousWithinAt
  obtain ⟨b,B,K⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr e.ordered) HC
  have P : fiberPoint e.c e.l=p := by cases p; simp [fiberPoint,e.startHeight,e.startLog]
  have Q : fiberPoint e.c e.r=q := by cases q; simp [fiberPoint,e.endHeight,e.endLog]
  let m := fiberPoint e.c b
  let L := e.slice e.l b le_rfl B.1 B.2
  let R := e.slice b e.r B.1 B.2 le_rfl
  have left : ∃T:FiberArc p m,T.mass=L.mass ∧ ∀s∈Icc T.l T.r,T.c.height s≤m.height := by
    exact ⟨L.relabel P rfl,rfl,fun _ S=>K (Icc_subset_Icc_right B.2 S)⟩
  have right : ∃T:FiberArc m q,T.mass=R.mass ∧ ∀s∈Icc T.l T.r,T.c.height s≤m.height := by
    exact ⟨R.relabel rfl Q,rfl,fun _ S=>K (Icc_subset_Icc_left B.1 S)⟩
  obtain ⟨l,lm,lmax⟩ := left; obtain ⟨r,rm,rmax⟩ := right
  refine ⟨m,l,r,e.positive b B,?_,?_,?_,fun _ S=>K S,lmax,rmax⟩
  · rw [lm,rm]; exact intervalIntegral.integral_add_adjacent_intervals L.gramIntegrable R.gramIntegrable
  · rw [←e.startHeight]; exact K (left_mem_Icc.mpr e.ordered)
  · rw [←e.endHeight]; exact K (right_mem_Icc.mpr e.ordered)

#print axioms FiberArc.split_peak
end AdS4CFT3.AnnularRT
