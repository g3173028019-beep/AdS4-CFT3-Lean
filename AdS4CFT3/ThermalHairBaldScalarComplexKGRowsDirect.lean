import AdS4CFT3.ThermalHairBaldPolarStaticMaster

/-! # Exact original bald scalar rows at real growth frequency

On the unit massless hyperbolic saddle the literal complex
KG components in both the original dynamical equations
and the undivided static equations have the same real
coefficient master rows, with f=r²−1. This narrow adapter
uses the original old row definitions, independent of the
large physical BF exclusion theorem importing it later.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Filter Set Complex Real
open Polar.Flux
open scoped Topology

structure DirectBaldComplexScalarRows (lam z:ℝ) (w:ℝ→Cell):Prop where
  field : ∀r>1,HasDerivAt (fun r=>w r 3) (((1/(r^2*(r^2-1)):ℝ):ℂ)*w r 4) r
  normal : ∀r>1,HasDerivAt (fun r=>w r 4) (((z^2*r^2/(r^2-1)+lam-9*r^2/4:ℝ):ℂ)*w r 3) r

theorem direct_bald_dynamic_complex_scalar_rows {lam z:ℝ} {γ:ℂ} {w:ℝ→Cell}
    (E:Bald.Einstein (fun _=> -(9/4:ℂ)) γ lam z w):
    DirectBaldComplexScalarRows lam z w:=by
  constructor
  · intro r hr
    apply (E.wave r hr 3).congr_deriv
    dsimp [velocity,pack,Bald.speed,Bald.f]
    push_cast
    ring
  · intro r hr
    apply (E.wave r hr 4).congr_deriv
    dsimp [velocity,pack,Bald.speed,Bald.f]
    push_cast
    ring

theorem direct_bald_static_complex_scalar_rows {lam:ℝ} {γ:ℂ} {w:ℝ→Cell}
    (E:Bald.Static.Equations lam γ (fun _=> -(9/4:ℂ)) w):
    DirectBaldComplexScalarRows lam 0 w:=by
  constructor
  · intro r hr
    apply (E.radial r hr 3).congr_deriv
    dsimp [polynomialVelocity,pack,Bald.f]
    push_cast
    ring
  · intro r hr
    apply (E.radial r hr 4).congr_deriv
    dsimp [polynomialVelocity,pack,Bald.f]
    push_cast
    ring

#print axioms direct_bald_dynamic_complex_scalar_rows
#print axioms direct_bald_static_complex_scalar_rows
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
