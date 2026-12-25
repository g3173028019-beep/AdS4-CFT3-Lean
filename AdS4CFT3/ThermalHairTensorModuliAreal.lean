import AdS4CFT3.ThermalHairTensorModuliTransfer
import AdS4CFT3.ThermalHairPolarArealConstraints

/-!
# The radial Einstein tensor equation in the actual areal coordinates

For g_tt=−DS, g_rr=D/S the orbit time-time Hessian includes Γʳ_tt,
and the radial Hessian includes Γʳ_rr. Their lapse derivatives cancel
in the traced Hessian. The final radial equation is consequently in
divergence form with momentum r²S H′, not r²F H′.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open Set Filter
open scoped Topology

def coordinateLoad (d s dp sp r : ℝ) (z H Hp Hpp : ℂ) :=
  (r:ℂ)^2*(-(z^2*H-(Polar.orbitGamma d s dp sp 1 0 0:ℂ)*Hp)/((d:ℂ)*(s:ℂ))+
    (s:ℂ)/(d:ℂ)*(Hpp-(Polar.orbitGamma d s dp sp 1 1 1:ℂ)*Hp))+
    2*(r:ℂ)*(s:ℂ)/(d:ℂ)*Hp

theorem areal_contraction {d s : ℝ} (dn : d≠0) (sn : s≠0) (dp sp r : ℝ)
    (z H Hp Hpp : ℂ) :
    (d:ℂ)*coordinateLoad d s dp sp r z H Hp Hpp =
      (r:ℂ)^2*(s:ℂ)*Hpp+(2*(r:ℂ)*(s:ℂ)+(r:ℂ)^2*(sp:ℂ))*Hp-
      z^2*(r:ℂ)^2/(s:ℂ)*H := by
  simp [coordinateLoad,Polar.orbitGamma]
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr dn,Complex.ofReal_ne_zero.mpr sn];ring

lemma momentum_product {h : ℝ→ℂ} {S : ℝ→ℝ} {r sp : ℝ}
    (s : HasDerivAt S sp r) (a : DifferentiableAt ℝ (deriv h) r) :
    HasDerivAt (momentum S h) ((r:ℂ)^2*(S r:ℂ)*deriv (deriv h) r+
      (2*(r:ℂ)*(S r:ℂ)+(r:ℂ)^2*(sp:ℂ))*deriv h r) r := by
  have d:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  apply (((d.fun_pow 2).fun_mul s.ofReal_comp).fun_mul a.hasDerivAt).congr_deriv
  simp <;> ring

theorem Wave.second {R : ℝ} {S : ℝ→ℝ} {z : ℂ} {h : ℝ→ℂ} (W : Wave R S z h)
    (R0 : 0<R) {r : ℝ} (p : R<r) (sd : DifferentiableAt ℝ S r)
    (pos : ∀ x,R<x → 0<S x) : DifferentiableAt ℝ (deriv h) r := by
  have d:=(((hasDerivAt_id' r).fun_pow 2).fun_mul sd.hasDerivAt).ofReal_comp
  apply (((W.eom r p).div d (Complex.ofReal_ne_zero.mpr (mul_pos (sq_pos_of_pos (R0.trans p)) (pos r p)).ne')).differentiableAt).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds p] with x e
  change deriv h x=momentum S h x/((x^2*S x:ℝ):ℂ)
  unfold momentum;push_cast;field_simp [Complex.ofReal_ne_zero.mpr (R0.trans e).ne',Complex.ofReal_ne_zero.mpr (pos x e).ne']

theorem coordinates_solve_einstein {R k D0 : ℝ} {D S τ : ℝ→ℝ} {h : ℝ→ℂ} {z : ℂ}
    (G : Shear.ArealData R k D0 D S τ) (W : Wave R S z h)
    (lapse : ∀ r,R<r → D r≠0) {r : ℝ} (p : R<r) :
    coordinateLoad (D r) (S r) (deriv D r) (deriv S r) r z (h r) (deriv h r) (deriv (deriv h) r)=0 := by
  have w:=W.second G.optical.radius p (G.radial r p) G.optical.positive
  have d0:=Complex.ofReal_ne_zero.mpr (lapse r p)
  apply (mul_eq_zero.mp (show (D r:ℂ)*_=0 from ?_)).resolve_left d0
  rw [areal_contraction (lapse r p) (G.optical.positive r p).ne']
  have e:=(momentum_product (G.radial r p).hasDerivAt w).unique (W.eom r p)
  linear_combination e

#print axioms coordinates_solve_einstein
end AdS4CFT3.Scalar.Thermal.TensorModuli
