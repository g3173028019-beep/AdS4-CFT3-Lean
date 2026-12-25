import AdS4CFT3.DiskQESAngularRegularInverseDirectPhysicalEntropy

/-! # Local exact nonlinear physical momenta of a regular inverse graph

The physical flux pair J=p R/Γ, K=w A/Γ, where Γ is the
actual exact Gram root, is C³ in the open disk whenever the two
unweighted inverse slopes are C³. A radial compact collar cutoff
extends these fields to genuine C³ functions on the whole chart.
This is a local tool for deriving the interior strong Euler
equation from full physical weak balance, without requiring flux
regularity at the singular conformal and axial endpoints.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def regularInverseRadialMomentum (R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  radialMomentum x.1 (R x) (A x)

def regularInverseAngularMomentum (R A : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  angularMomentum x.1 (R x) (A x)

theorem regular_inverse_momenta_contDiffAt {R A : ℝ×ℝ→ℝ}
    (CR : ContDiff ℝ 3 R) (CA : ContDiff ℝ 3 A)
    {x : ℝ×ℝ} (T : x.1∈Ioo (0:ℝ) 1):
    ContDiffAt ℝ 3 (regularInverseRadialMomentum R A) x ∧
    ContDiffAt ℝ 3 (regularInverseAngularMomentum R A) x := by
  have P:ContDiffAt ℝ 3 (fun y:ℝ×ℝ=>radialWeight y.1) x:=by
    unfold radialWeight ang
    fun_prop (disch:=exact pow_ne_zero _ T.1.ne')
  have W:ContDiffAt ℝ 3 (fun y:ℝ×ℝ=>angularWeight y.1) x:=by
    unfold angularWeight ang
    fun_prop (disch:=exact (mul_pos (sq_pos_of_pos T.1) (ang_pos T)).ne')
  have N:ContDiffAt ℝ 3 (fun y:ℝ×ℝ=>1+y.1^2*(radialWeight y.1*(R y)^2+
      angularWeight y.1*(A y)^2)) x:=
    contDiffAt_const.add ((contDiffAt_fst.pow 2).mul ((P.mul (CR.contDiffAt.pow 2)).add (W.mul (CA.contDiffAt.pow 2))))
  have Q:0<1+x.1^2*(radialWeight x.1*(R x)^2+angularWeight x.1*(A x)^2):=by
    have P0:0<radialWeight x.1:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
    have W0:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))
    positivity
  have D:=N.sqrt Q.ne'
  have D0:(sqrt (1+x.1^2*(radialWeight x.1*(R x)^2+angularWeight x.1*(A x)^2)))≠0:=(sqrt_pos.mpr Q).ne'
  constructor
  · apply ((P.mul CR.contDiffAt).div D D0).congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds T] with y Y
    change y.1∈Ioo (0:ℝ) 1 at Y
    unfold regularInverseRadialMomentum radialMomentum
    rw [actual_nonradial_gram_root_weight_pair Y]
    rfl
  · apply ((W.mul CA.contDiffAt).div D D0).congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds T] with y Y
    change y.1∈Ioo (0:ℝ) 1 at Y
    unfold regularInverseAngularMomentum angularMomentum
    rw [actual_nonradial_gram_root_weight_pair Y]
    rfl

theorem regular_inverse_momentum_collar_contDiff {J : ℝ×ℝ→ℝ}
    (C : ∀x:ℝ×ℝ,x.1∈Ioo (0:ℝ) 1→ContDiffAt ℝ 3 J x)
    {b : ℝ→ℝ} (B : ContDiff ℝ 3 b) {a d : ℝ} (L : 0<a) (T : d<1)
    (K : ∀t∉Icc a d,b t=0):
    ContDiff ℝ 3 (fun x:ℝ×ℝ=>b x.1*J x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases X:x.1∈Ioo (0:ℝ) 1
  · exact ((B.comp contDiff_fst).contDiffAt).mul (C x X)
  · have U:x.1∉Icc a d:=fun V=>X ⟨L.trans_le V.1,V.2.trans_lt T⟩
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_Icc.isOpen_compl.preimage continuous_fst).mem_nhds U] with y Y
    change y.1∉Icc a d at Y
    rw [K _ Y,zero_mul]

theorem regular_inverse_momenta_periodic {R A : ℝ×ℝ→ℝ}
    (PR : CirclePeriodicGraph (compactChartGraph R)) (PA : CirclePeriodicGraph (compactChartGraph A)):
    CirclePeriodicGraph (compactChartGraph (regularInverseRadialMomentum R A)) ∧
      CirclePeriodicGraph (compactChartGraph (regularInverseAngularMomentum R A)) := by
  constructor
  · intro t φ
    unfold compactChartGraph regularInverseRadialMomentum
    rw [show R (t,φ+2*π)=R (t,φ) from PR t φ,show A (t,φ+2*π)=A (t,φ) from PA t φ]
  · intro t φ
    unfold compactChartGraph regularInverseAngularMomentum
    rw [show R (t,φ+2*π)=R (t,φ) from PR t φ,show A (t,φ+2*π)=A (t,φ) from PA t φ]

#print axioms regular_inverse_momenta_contDiffAt
end AdS4CFT3.DiskQES.Angular
