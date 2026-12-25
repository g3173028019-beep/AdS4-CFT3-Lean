import AdS4CFT3.ThermalHairPolarSimpleZeroJet
import AdS4CFT3.ThermalHairPolarTipCoefficients

/-!
# The actual second normal scalar derivative at the finite-hair horizon

The regular indicial coupling of the even waves contains φ″_H, not
merely Fφ″_H. This derives its finite value on the archived branch
from the original EKG equations using a simple-zero quotient. It
does not require the perturbed fields to have already been solved.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter
open scoped Topology

theorem physical_tip_second {g γ R k d v p : ℝ} {D S φ τ : ℝ→ℝ}
    (A : QPolarBackData g γ R D S φ) (G : Shear.ArealData R k d D S τ)
    (P : ∀ r,R<r → DifferentiableAt ℝ φ r)
    (hv : Tendsto φ (𝓝[>]R) (𝓝 v)) (hp : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p)) :
    Tendsto (deriv (deriv φ)) (𝓝[>]R) (𝓝 (secondTip g γ R k d v p)) := by
  let L:=qPolarMultiplier g γ φ
  let V:=fun r=>qPotentialD g (φ r)
  let V2:=fun r=>profileMass g (φ r)
  let dp:=d*(γ*R*p^2);let ell:= -3+2*γ*qPotential g v
  let idlim:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have hd:=G.optical.tip
  have hd':Tendsto (deriv D) (𝓝[>]R) (𝓝 dp):=lapse_tip A hd hp
  have hs:=G.tip_zero;have hs':=G.radialTip
  have hl:Tendsto L (𝓝[>]R) (𝓝 ell):=
    (((qPotential_jet g v).continuousAt.tendsto.comp hv).const_mul (2*γ)).const_add (-3)
  have hV:Tendsto V (𝓝[>]R) (𝓝 (qPotentialD g v)):= (actual_potential_mass g v).continuousAt.tendsto.comp hv
  have hV2:Tendsto V2 (𝓝[>]R) (𝓝 (profileMass g v)):=
    (show Continuous (profileMass g) by unfold profileMass;fun_prop).continuousAt.tendsto.comp hv
  let A2:=fun r=>nextA r (S r) (deriv S r) (D r) (deriv D r) (L r) (2*γ*V r*deriv φ r)
  let B1:=fun r=>nextB r (D r) (deriv D r) (V r) (V2 r) (deriv φ r)
  have a0:Tendsto (Jost.principal S) (𝓝[>]R) (𝓝 0):=by
    change Tendsto (fun r=>r^2*S r) _ _
    simpa using (idlim.pow 2).mul hs
  have a1:Tendsto (deriv (Jost.principal S)) (𝓝[>]R) (𝓝 (R^2*k)):=by
    have h:=((idlim.const_mul 2).mul hs).add ((idlim.pow 2).mul hs')
    simp only [mul_zero,zero_add] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with r e using (principal_product (A.speedSmooth r e)).deriv.symm
  have a2:Tendsto A2 (𝓝[>]R) (𝓝 (nextA R 0 k d dp ell (2*γ*qPotentialD g v*p))):=by
    have m:=((hs.add (idlim.mul hs')).sub hd).sub (idlim.mul hd')
    have n:=((hd'.mul (idlim.pow 3)).add ((hd.const_mul 3).mul (idlim.pow 2))).mul hl
    exact (m.sub n).sub ((hd.mul (idlim.pow 3)).mul ((hV.const_mul (2*γ)).mul hp))
  have b0:Tendsto (fun r=>loadB r (D r) (V r)) (𝓝[>]R) (𝓝 (loadB R d (qPotentialD g v))) :=
    (hd.mul (idlim.pow 2)).mul hV
  have b1:Tendsto B1 (𝓝[>]R) (𝓝 (nextB R d dp (qPotentialD g v) (profileMass g v) p)):=
    (((hd'.mul (idlim.pow 2)).add ((hd.const_mul 2).mul idlim)).mul hV).add
    (((hd.mul (idlim.pow 2)).mul hV2).mul hp)
  apply simple_zero_second_jet (A:=Jost.principal S) (A2:=A2) (B1:=B1)
    (B:=fun r=>loadB r (D r) (V r)) (A1:=deriv (Jost.principal S))
    (mul_ne_zero (pow_ne_zero _ A.radius.ne') G.optical.nonextreme.ne')
    (fun r e=>(mul_pos (sq_pos_of_pos (A.radius.trans e)) (A.speed r e)).ne')
    (fun r e=>(principal_product (A.speedSmooth r e)).differentiableAt.hasDerivAt)
    (fun r e=>principal_second A e (P r e)) (fun r e=>load_jet A e (P r e))
    (fun r e=>A.kg r e) a0 a1 a2 b0 b1 hp

end AdS4CFT3.Scalar.Thermal.Polar

namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology
open Polar

theorem actual_ordered_polar_second_normal (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
      let R:=qTR g γ a;let v:=qPVC id (qTY g γ) a 1
      let p:=qVUC id (qTY g γ) a 1*(-2/R)
      let k:=4*Real.pi*qMatchedTemperature g γ a;let d:=qOrderedHorizonLapse g γ a
      Tendsto (deriv (deriv (qThermalHessianPhi g γ a))) (𝓝[>]R) (𝓝 (secondTip g γ R k d v p)) := by
  filter_upwards [actual_ordered_shear_geometry g γ,actual_ordered_polar_background g γ,qThermal_path g γ] with a G A path
  exact physical_tip_second A G (fun r e=>path.2.self_of_nhds.scalar r e)
    (qWPV_value_limitH (a:=id) (qTY g γ) path.1.radius)
    (qWPV_deriv_limitH (a:=id) (qTY g γ) path.1.radius)

#print axioms actual_ordered_polar_second_normal
end AdS4CFT3.Scalar.Thermal
