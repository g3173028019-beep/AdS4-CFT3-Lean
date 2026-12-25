import AdS4CFT3.AnnularRTFiberChains

/-!
# Coarea assemblies with through, axis and closed components

The regular part of a polar-angle slice consists of intervals and closed
components. An interval through both rims can switch height and scale
directions arbitrarily; all internal seams telescope at its highest
point. If the distinguished intervals instead end on the axis, the
two radial supports suffice. Positive extra closed components and any
angular-critical area cannot make a winning surface cheaper.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

inductive DistinguishedFiber (p q : FiberEnd) : Type where
  | through (b : FiberEnd) (L : FiberChain p b) (R : FiberChain b q)
      (openWaist : b.height∈Ioo (0:ℝ) 1) (leftMax : L.heightBound b.height) (rightMax : R.heightBound b.height) : DistinguishedFiber p q
  | axis (i j : FiberEnd) (L : FiberChain p i) (R : FiberChain q j)
      (firstAxis : i.height=1) (secondAxis : j.height=1) : DistinguishedFiber p q

def DistinguishedFiber.mass {p q : FiberEnd} : DistinguishedFiber p q→ℝ
  | .through _ L R _ _ _ => L.mass+R.mass
  | .axis _ _ L R _ _ => L.mass+R.mass

theorem distinguished_lower {p q : FiberEnd} (P : p.height∈Ioo (0:ℝ) 1) (Q : q.height∈Ioo (0:ℝ) 1)
    {w : ℝ} (wp : 0<w) (W : q.scale-p.scale=2*w) (f : DistinguishedFiber p q) :
    2*optimizedHalf w+1/p.height+1/q.height≤f.mass := by
  cases f with
  | through b L R A l r =>
    have H := L.charge_bound A (Or.inl (rfl : (1:ℝ)=1)) l
    have K := R.charge_bound A (Or.inr (rfl : (-1:ℝ)= -1)) r
    have sl := residual_lower A P
    have sr := residual_lower A Q
    have u := optimized_le_support (a:=b.height) wp A
    have width := congrArg (fun z=>waistCharge b.height*z) W
    unfold vertexPotential at H K; unfold residual at sl sr; unfold supportingAction at u
    change _≤L.mass+R.mass; linarith
  | axis i j L R ei ej =>
    have l := L.radial_bound; have r := R.radial_bound
    rw [ei,div_one] at l; rw [ej,div_one] at r
    change _≤L.mass+R.mass; linarith only [l,r,optimized_le_caps w]

abbrev ClosedFiber := (x : FiberEnd) × FiberChain x x

structure SliceDecomposition (p q : FiberEnd) where
  distinguished : DistinguishedFiber p q
  closed : List ClosedFiber
  /-- Additional components cost nonnegative area; components with both ends on the axis are allowed. -/
  other : List ((x : FiberEnd) × (y : FiberEnd) × FiberChain x y)

def SliceDecomposition.mass {p q : FiberEnd} (f : SliceDecomposition p q) :=
  f.distinguished.mass+(f.closed.map (fun z=>z.2.mass)).sum+(f.other.map (fun z=>z.2.2.mass)).sum

theorem SliceDecomposition.bound {p q : FiberEnd} (P : p.height∈Ioo (0:ℝ) 1) (Q : q.height∈Ioo (0:ℝ) 1)
    {w : ℝ} (wp : 0<w) (W : q.scale-p.scale=2*w) (f : SliceDecomposition p q) :
    2*optimizedHalf w+1/p.height+1/q.height≤f.mass := by
  have looppos (l : List ClosedFiber) : 0≤(l.map (fun z=>z.2.mass)).sum := by
    induction l with
    | nil => simp
    | cons e _ ih => simpa only [List.map_cons,List.sum_cons] using add_nonneg e.2.mass_nonneg ih
  have otherpos (l : List ((x : FiberEnd) × (y : FiberEnd) × FiberChain x y)) : 0≤(l.map (fun z=>z.2.2.mass)).sum := by
    induction l with
    | nil => simp
    | cons e _ ih => simpa only [List.map_cons,List.sum_cons] using add_nonneg e.2.2.mass_nonneg ih
  unfold mass; linarith only [distinguished_lower P Q wp W f.distinguished,looppos f.closed,otherpos f.other]

structure CoareaAssembly (p q : FiberEnd) where
  regularMass : ℝ→ℝ
  slices : ∀ᵐ θ∂volume.restrict (Icc (0:ℝ) (2*π)),∃f:SliceDecomposition p q,regularMass θ=f.mass
  integrable : IntervalIntegrable regularMass volume 0 (2*π)
  criticalMass : ℝ
  criticalNonneg : 0≤criticalMass

def CoareaAssembly.area {p q : FiberEnd} (S : CoareaAssembly p q) := (∫θ in 0..2*π,S.regularMass θ)+S.criticalMass

theorem coarea_assembly_bound {p q : FiberEnd} (P : p.height∈Ioo (0:ℝ) 1) (Q : q.height∈Ioo (0:ℝ) 1)
    {w : ℝ} (wp : 0<w) (W : q.scale-p.scale=2*w) (S : CoareaAssembly p q) :
    2*optimizedHalf w≤S.area/(2*π)-1/p.height-1/q.height := by
  let B := 2*optimizedHalf w+1/p.height+1/q.height
  have O : (0:ℝ)<2*π := by positivity
  have ae : (fun _=>B) ≤ᵐ[volume.restrict (Icc 0 (2*π))] S.regularMass := S.slices.mono (fun _ ⟨f,e⟩=>e ▸ f.bound P Q wp W)
  have h := intervalIntegral.integral_mono_ae_restrict O.le intervalIntegrable_const S.integrable ae
  rw [intervalIntegral.integral_const] at h; simp only [sub_zero,smul_eq_mul] at h
  have H : B≤S.area/(2*π) := (le_div_iff₀ O).mpr (by unfold CoareaAssembly.area; linarith only [h,S.criticalNonneg,mul_comm B (2*π)])
  unfold B at H; linarith

#print axioms coarea_assembly_bound
end AdS4CFT3.AnnularRT
