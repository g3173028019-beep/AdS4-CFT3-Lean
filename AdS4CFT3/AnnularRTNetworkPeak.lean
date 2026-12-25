import AdS4CFT3.AnnularRTFiberSubdivision

/-!
# Every finite regular interval component admits a sharp support

A peak may occur at a seam, inside a chart, or at the rotation axis.
Compactness and finite induction mark it constructively. We also allow
either orientation of the interval: both signs of scale momentum support
the same unsigned area. Interval data need not be supplied presorted.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def FiberChain.single {p q : FiberEnd} (e : FiberArc p q) : FiberChain p q := .cons e (.nil q)

structure PeakSplit {p q : FiberEnd} (C : FiberChain p q) where
  top : FiberEnd
  L : FiberChain p top
  R : FiberChain top q
  range : top.height∈Ioc (0:ℝ) 1
  split : L.mass+R.mass=C.mass
  wholeBound : C.heightBound top.height
  leftBound : L.heightBound top.height
  rightBound : R.heightBound top.height

theorem real_global_peak {p q : FiberEnd} (C : FiberChain p q) (P : p.height∈Ioc (0:ℝ) 1) : Nonempty (PeakSplit C) := by
  induction C with
  | nil p => exact ⟨⟨p,.nil p,.nil p,P,by simp [FiberChain.mass],trivial,trivial,trivial⟩⟩
  | @cons p q r e c ih =>
    have Q : q.height∈Ioc (0:ℝ) 1 := e.endHeight ▸ e.positive e.r (right_mem_Icc.mpr e.ordered)
    obtain ⟨Z⟩ := ih Q
    obtain ⟨m,L,R,h,split,_,_,bound,bl,br⟩ := e.split_peak
    rcases le_total Z.top.height m.height with z|y
    · refine ⟨⟨m,.single L,.cons R c,h,?_,⟨bound,c.weaken_bound Z.wholeBound z⟩,⟨bl,trivial⟩,
        ⟨br,c.weaken_bound Z.wholeBound z⟩⟩⟩
      change (L.mass+0)+(R.mass+c.mass)=e.mass+c.mass; linarith
    · refine ⟨⟨Z.top,.cons e Z.L,Z.R,Z.range,?_,⟨fun s S=>(bound s S).trans y,Z.wholeBound⟩,
        ⟨fun s S=>(bound s S).trans y,Z.leftBound⟩,Z.rightBound⟩⟩
      change e.mass+Z.L.mass+Z.R.mass=e.mass+c.mass; linarith only [Z.split]

def orientedPotential (a η σ : ℝ) (p : FiberEnd) := waistCharge a*(η*p.scale)+σ*chargePrimitive (waistCharge a) p.height

theorem FiberArc.oriented_bound {p q : FiberEnd} (e : FiberArc p q) {a η σ : ℝ} (A : a∈Ioo (0:ℝ) 1)
    (fits : ∀s∈Icc e.l e.r,e.c.height s≤a) (angleSign : η=1 ∨ η= -1) (riseSign : σ=1 ∨ σ= -1) :
    orientedPotential a η σ q-orientedPotential a η σ p≤e.mass := by
  let d := e.c.stretch η
  have D : d.smoothOn (Icc e.l e.r) :=
    ⟨fun s S=>⟨(e.smooth.1 s S).1,(e.smooth.1 s S).2.const_mul η⟩,e.smooth.2.1,continuousOn_const.mul e.smooth.2.2⟩
  have H := charged_leg A e.ordered d D (fun s S=>⟨(e.positive s S).1,fits s S⟩) riseSign
  have same : d.cost=e.c.cost := by
    funext s; unfold MeridianCurve.cost d MeridianCurve.stretch meridianLength
    rcases angleSign with E|E <;> simp [E]
  rw [same] at H
  change waistCharge a*(η*e.c.logScale e.r-η*e.c.logScale e.l)+σ*(chargePrimitive (waistCharge a) (e.c.height e.r)-chargePrimitive (waistCharge a) (e.c.height e.l))≤_ at H
  rw [e.endLog,e.startLog,e.endHeight,e.startHeight] at H
  unfold orientedPotential; linarith only [H,e.length_le_mass]

theorem FiberChain.oriented_bound {p q : FiberEnd} (C : FiberChain p q) {a η σ : ℝ} (A : a∈Ioo (0:ℝ) 1)
    (fits : C.heightBound a) (angleSign : η=1 ∨ η= -1) (riseSign : σ=1 ∨ σ= -1) :
    orientedPotential a η σ q-orientedPotential a η σ p≤C.mass := by
  induction C with
  | nil => simp [mass]
  | cons e c ih => change _≤e.mass+c.mass; linarith only [e.oriented_bound A fits.1 angleSign riseSign,ih fits.2]

theorem FiberChain.bilateral_radial {p q : FiberEnd} (C : FiberChain p q) : |1/p.height-1/q.height|≤C.mass := by
  induction C with
  | nil => simp [mass]
  | @cons p q r e c ih =>
    have H := (radial_arm_bound e.ordered e.c e.smooth e.positive).trans e.length_le_mass
    rw [e.startHeight,e.endHeight] at H
    calc _ = |(1/p.height-1/q.height)+(1/q.height-1/r.height)| := by congr 1; ring
         _ ≤ _ := abs_add_le _ _
         _ ≤ e.mass+c.mass := add_le_add H ih

#print axioms real_global_peak
#print axioms FiberChain.oriented_bound
end AdS4CFT3.AnnularRT
