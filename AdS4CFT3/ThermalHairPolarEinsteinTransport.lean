import AdS4CFT3.ThermalHairPolarCurrentJacobian
import AdS4CFT3.ThermalHairPolarTransportBackground
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global preservation of the Einstein constraint on the true finite-hair flow

Along the five-component evolution the polynomial current solves a scalar
homogeneous ODE, even at zero or imaginary frequency. An integrating factor
on the connected open exterior proves zero at any single reference radius
is equivalent to zero everywhere. This statement requires no boundary
condition at the optical horizon and no stability/spectral assumption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Hamilton
open Set Filter MeasureTheory
open scoped Interval Topology

def coeffOn (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (r : ℝ) :=
  covector r (D r) (S r) (qOrbitSlope D S r) (deriv φ r : ℝ) (qPotentialD g (φ r)) γ lam z

def dyn (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (r : ℝ) :=
  vectorField r (D r) (S r) (qOrbitSlope D S r) (deriv φ r : ℝ) (qPotentialD g (φ r))
    (profileMass g (φ r)) γ lam z

def rateOn (γ : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (r : ℝ) :=
  transportRate r (D r) (S r) (qOrbitSlope D S r) (deriv φ r : ℝ) γ z

def einsteinCurrent (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (w : ℝ→Vec) (r : ℝ) :=
  contracted (coeffOn g γ lam D S φ z r) (w r)

theorem actual_current_jet {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (e : R<r) (Z : 0<qOrbitSlope D S r) (P : DifferentiableAt ℝ φ r)
    (PP : DifferentiableAt ℝ (deriv φ) r) {z : ℂ} {w : ℝ→Vec}
    (W : HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) :
    HasDerivAt (einsteinCurrent g γ lam D S φ z w)
      (rateOn γ D S φ z r*einsteinCurrent g γ lam D S φ z w r) r := by
  have B:=actual_background_jet A e P PP
  have jr:HasDerivAt (fun x : ℝ=>(x:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have h:=coeff_jets jr B.lapse B.speed B.redshift B.scalar B.potential (γ:ℂ) (lam:ℂ) z
  apply (contraction_jet h W).congr_deriv
  exact adjoint_transport (Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne')
    (Complex.ofReal_ne_zero.mpr (A.speed r e).ne') (Complex.ofReal_ne_zero.mpr Z.ne') _ _ _ _ _ _ _ _

theorem rate_continuous {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (Z : ∀ r,R<r → 0<qOrbitSlope D S r) (P : ∀ r,R<r → DifferentiableAt ℝ φ r)
    (PP : ∀ r,R<r → DifferentiableAt ℝ (deriv φ) r) (z : ℂ) :
    ContinuousOn (rateOn γ D S φ z) (Ioi R) := by
  intro r e
  have B:=actual_background_jet A e (P r e) (PP r e)
  have d:=B.lapse.continuousAt
  have s:=B.speed.continuousAt
  have p:=B.scalar.continuousAt
  have j:=B.redshift.continuousAt
  have x:ContinuousAt (fun t : ℝ=>(t:ℂ)) r:=Complex.continuous_ofReal.continuousAt
  have rn:=Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne'
  have sn:=Complex.ofReal_ne_zero.mpr (A.speed r e).ne'
  have en:=Complex.ofReal_ne_zero.mpr (Z r e).ne'
  apply ContinuousAt.continuousWithinAt
  exact ((((d.add s).const_mul 2).div (x.pow 2) (pow_ne_zero 2 rn)).sub
    (((p.pow 2).const_mul (2*(γ:ℂ))).mul s)).add (continuousAt_const.div s sn) |>.div j en

def exponent (c : ℝ) (a : ℝ→ℂ) (r : ℝ) := ∫ t in c..r, a t

theorem homogeneous_transport {R c : ℝ} {a F : ℝ→ℂ} (c0 : R<c)
    (C : ContinuousOn a (Ioi R)) (J : ∀ r,R<r → HasDerivAt F (a r*F r) r) {r : ℝ} (e : R<r) :
    F r = Complex.exp (exponent c a r)*F c := by
  have prim (x : ℝ) (ex : R<x) : HasDerivAt (exponent c a) (a x) x:=by
    apply intervalIntegral.integral_hasDerivAt_right _ _ (C.continuousAt (Ioi_mem_nhds ex))
    · apply (C.mono ?_).intervalIntegrable
      intro y p;exact (lt_min c0 ex).trans_le p.1
    · exact ⟨Ioi R,Ioi_mem_nhds ex,C.aestronglyMeasurable measurableSet_Ioi⟩
  let f:=fun x=>Complex.exp (-(exponent c a x))*F x
  have df (x : ℝ) (ex : R<x) : HasDerivAt f 0 x:=by
    apply (((prim x ex).neg.cexp).fun_mul (J x ex)).congr_deriv
    ring
  have h:= (convex_Ioi R).is_const_of_fderivWithin_eq_zero
    (fun x p=>(df x p).differentiableAt.differentiableWithinAt)
    (fun x p=>by rw [(df x p).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi R x p)];simp) e c0
  change Complex.exp (-(exponent c a r))*F r=Complex.exp (-(exponent c a c))*F c at h
  rw [show exponent c a c=0 by simp [exponent],neg_zero,Complex.exp_zero,one_mul,Complex.exp_neg] at h
  exact (inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)).mp h

theorem current_transport {g γ R lam c : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (Z : ∀ r,R<r → 0<qOrbitSlope D S r) (P : ∀ r,R<r → DifferentiableAt ℝ φ r)
    (PP : ∀ r,R<r → DifferentiableAt ℝ (deriv φ) r) {z : ℂ} {w : ℝ→Vec}
    (W : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) (hc : R<c) {r : ℝ} (e : R<r) :
    einsteinCurrent g γ lam D S φ z w r =
      Complex.exp (exponent c (rateOn γ D S φ z) r)*einsteinCurrent g γ lam D S φ z w c :=
  homogeneous_transport hc (rate_continuous A Z P PP z)
    (fun x h=>actual_current_jet A h (Z x h) (P x h) (PP x h) (W x h)) e

#print axioms current_transport
end AdS4CFT3.Scalar.Thermal.Polar.Hamilton
