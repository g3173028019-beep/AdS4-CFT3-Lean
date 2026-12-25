import AdS4CFT3.ThermalHairShearFourierDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Fourier gauge reconstruction, global in radial coordinate

The time component is an actual radial primitive, not an assumed
choice of gauge field. Taking A_t=0 at an arbitrary reference radius
fixes the integration constant for z≠0. All other reconstructions
differ only by the Fourier residual gauge. This does not impose a flat
translation gauge on a compact hyperbolic quotient.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter MeasureTheory
open scoped Topology Interval

variable {R q c : ℝ} {z : ℂ} {D S : ℝ→ℝ} {ψ : ℝ→ℂ}
def shearPrimitive (q c : ℝ) (D : ℝ→ℝ) (ψ : ℝ→ℂ) (r : ℝ) :=
  ∫x in c..r,(D x:ℂ)/(x:ℂ)^4*(iq q*ψ x)

lemma Master.primitive_jet (H : Master R q z D S ψ) (d : ContinuousOn D (Ioi R)) (R0 : 0<R)
    (c0 : R<c) {r : ℝ} (e : R<r) :
    HasDerivAt (shearPrimitive q c D ψ) ((D r:ℂ)/(r:ℂ)^4*(iq q*ψ r)) r := by
  have dim:ContinuousOn (fun r : ℝ=>(D r:ℂ)/(r:ℂ)^4*(iq q*ψ r)) (Ioi R):=by
    refine ((Complex.continuous_ofReal.comp_continuousOn d).div (Complex.continuous_ofReal.continuousOn.pow 4)
      (fun x p=>pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr (R0.trans p).ne'))).mul ?_
    exact continuousOn_const.mul (fun x p=>(H.field x p).continuousAt.continuousWithinAt)
  apply intervalIntegral.integral_hasDerivAt_right _ _ (dim.continuousAt (Ioi_mem_nhds e))
  · apply (dim.mono ?_).intervalIntegrable
    intro y h; exact (lt_min c0 e).trans_le h.1
  · exact ⟨Ioi R,Ioi_mem_nhds e,dim.aestronglyMeasurable measurableSet_Ioi⟩

theorem Master.metric_gauge (H : Master R q z D S ψ) (nz : z≠0) (R0 : 0<R)
    (s : ∀ r,R<r → 0<S r) (d : ContinuousOn D (Ioi R)) (c0 : R<c) :
    ∃ At Ax : ℝ→ℂ,At c=0 ∧
      Currents R q z D S At Ax (fun r=>iq q*ψ r) (fun r=>z*ψ r) ∧
      ∀ r,electric z q At Ax r=flux S ψ r := by
  let At:=shearPrimitive q c D ψ
  refine ⟨At,reconstructedX z q S ψ At,?_,H.reconstruct nz R0 s (fun _ e=>H.primitive_jet d R0 c0 e),?_⟩
  · simp [At,shearPrimitive]
  · exact reconstructed_electric nz S ψ At q

lemma same_time_primitive {At Bt : ℝ→ℂ} {c : ℝ} (hc : R<c)
    (H : ∀ r,R<r → HasDerivAt At ((D r:ℂ)/(r:ℂ)^4*(iq q*ψ r)) r)
    (J : ∀ r,R<r → HasDerivAt Bt ((D r:ℂ)/(r:ℂ)^4*(iq q*ψ r)) r)
    {r : ℝ} (e : R<r) : At r-Bt r=At c-Bt c := by
  let f:=fun x=>At x-Bt x
  have df (x : ℝ) (p : R<x) : HasDerivAt f 0 x:=by simpa only [sub_self] using (H x p).fun_sub (J x p)
  exact (convex_Ioi R).is_const_of_fderivWithin_eq_zero
    (fun x p=>(df x p).differentiableAt.differentiableWithinAt)
    (fun x p=>by rw [(df x p).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi R x p)]; simp) e hc

theorem shear_gauge_equivalence {At Ax Bt Bx : ℝ→ℂ} (nz : z≠0) (hz : R<c)
    (A : Currents R q z D S At Ax (fun r=>iq q*ψ r) (fun r=>z*ψ r))
    (B : Currents R q z D S Bt Bx (fun r=>iq q*ψ r) (fun r=>z*ψ r))
    (E : ∀ r,R<r → electric z q At Ax r=electric z q Bt Bx r) :
    ∃ χ : ℂ,∀ r,R<r → At r=Bt r+z*χ ∧ Ax r=Bx r+iq q*χ := by
  refine ⟨(At c-Bt c)/z,?_⟩
  intro r e
  have d:=same_time_primitive hz A.timeGauge B.timeGauge e
  have p:=E r e; unfold electric at p
  constructor
  · field_simp [nz]; linear_combination d
  · field_simp [nz]; linear_combination p+iq q*d

#print axioms Master.metric_gauge
#print axioms shear_gauge_equivalence
end AdS4CFT3.Scalar.Thermal.Shear
