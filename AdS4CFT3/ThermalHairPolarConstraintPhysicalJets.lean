import AdS4CFT3.ThermalHairPolarConstraintJacobiLift
import AdS4CFT3.ThermalHairPolarPhysicalAxis
import AdS4CFT3.ThermalHairPolarSpectralMomentumLimit
import AdS4CFT3.ThermalHairPolarUVRealInputs

/-!
# Recover the physical background derivatives entering constraint tangency

The adjoint hyperplane uses five ordinary jets. Instead of assuming
potentially delicate second derivatives of the lapse or an asymptotic
surrogate metric, get Z' from the exact enthalpy primitive and p' from
the exact scalar density primitive; the remaining two jets are the
areal Einstein first equations. Differentiating the quartic potential
provides the last jet. This supplies the frame for finite scalar hair
and not only for a vacuum reference geometry.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.ConstraintLift
open Set Filter Complex Window
open scoped Topology

theorem recover_weighted_jet {r : ℝ} {v a : ℝ→ℂ} {l u : ℂ} (n : a r≠0)
    (A : HasDerivAt a u r) (J : HasDerivAt (fun t=>a t*v t) l r) :
    HasDerivAt v ((l-u*v r)/a r) r :=by
  have k:=J.fun_div A n
  have E:v=ᶠ[𝓝 r](fun t=>a t*v t/a t):=by
    filter_upwards [A.continuousAt.eventually_ne n] with t d
    apply (eq_div_iff d).mpr;ring
  apply (k.congr_of_eventuallyEq E).congr_deriv;field_simp [n] <;> ring

theorem quartic_jet {g r : ℝ} {φ : ℝ→ℝ} {p : ℝ} (s : HasDerivAt φ p r) :
    HasDerivAt (reField (fun t=>quarticPrime g (φ t))) ((quarticHessian g (φ r):ℂ)*(p:ℂ)) r :=by
  have k:HasDerivAt (fun t=>quarticPrime g (φ t)) (quarticHessian g (φ r)*p) r:=by
    apply ((s.const_mul (-(9/4:ℝ))).fun_add ((s.fun_pow 3).const_mul g)).congr_deriv
    dsimp [quarticHessian];ring
  apply k.ofReal_comp.congr_deriv
  exact Complex.ofReal_mul _ _

theorem genuine_geometry {R γ g : ℝ} {d s Z φ p : ℝ→ℝ}
    (D : ArealDensity R γ d s Z p)
    (B : Background R (reField d) (reField s) (reField Z) (reField p) (reField (fun r=>quarticPrime g (φ r))))
    {r : ℝ} (er : R<r) (φj : HasDerivAt φ (p r) r) :
    GeometricJet r (reField d) (reField s) (reField Z) (reField p) (reField (fun t=>quarticPrime g (φ t)))
      (reField (fun t=>quarticHessian g (φ t))) γ :=by
  let d₁:=reField d;let s₁:=reField s;let z₁:=reField Z;let p₁:=reField p
  let b₁:=reField (fun t=>quarticPrime g (φ t))
  have rr:0<r:=B.radius.trans er
  have rn: (r:ℂ)≠0:=ofReal_ne_zero.mpr rr.ne'
  have sn:s₁ r≠0:=ofReal_ne_zero.mpr (D.speed r er).ne'
  have J:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=(radJet r).derivative
  have ld:HasDerivAt d₁ (d₁ r*γ*r*(p₁ r)^2) r:=by
    apply (D.lapseJet r er).hasDerivAt.ofReal_comp.congr_deriv
    rw [D.einstein r er];dsimp [d₁,p₁,reField];push_cast;ring
  have ss:deriv s r=Z r-γ*r*(p r)^2*s r:=by
    rw [D.redshift r er,D.einstein r er];field_simp [(D.lapse r er).ne'] <;> ring
  have sd:HasDerivAt s₁ (z₁ r-γ*r*(p₁ r)^2*s₁ r) r:=by
    apply (D.speedJet r er).hasDerivAt.ofReal_comp.congr_deriv
    rw [ss];push_cast;rfl
  let sp:=z₁ r-(γ:ℂ)*r*(p₁ r)^2*s₁ r
  have j:HasDerivAt (fun t : ℝ=>(t:ℂ)^2*z₁ t) (2*(d₁ r+(s₁ r+r*sp))) r:=by
    have k:=((B.enthalpy r er).fun_add (J.fun_mul sd)).const_mul 2
    apply (k.congr_of_eventuallyEq (Eventually.of_forall (fun t=>by dsimp [s₁,z₁];ring))).congr_deriv
    dsimp only [sp,d₁];ring
  have z' :=recover_weighted_jet (a:=fun t : ℝ=>(t:ℂ)^2) (v:=z₁) (pow_ne_zero 2 rn) (J.fun_pow 2) j
  have a:HasDerivAt (fun t : ℝ=>(t:ℂ)^2*s₁ t) (2*(r:ℂ)*s₁ r+(r:ℂ)^2*sp) r:=by
    apply ((J.fun_pow 2).fun_mul sd).congr_deriv;dsimp only [sp];ring
  have p':=recover_weighted_jet (a:=fun t : ℝ=>(t:ℂ)^2*s₁ t) (v:=p₁) (mul_ne_zero (pow_ne_zero 2 rn) sn) a (B.scalar r er)
  refine ⟨ld,sd,z'.congr_deriv ?_,p'.congr_deriv ?_,quartic_jet φj⟩
  · dsimp only [sp,d₁,s₁,z₁,p₁];field_simp [rn] <;> ring
  · dsimp only [sp,d₁,s₁,z₁,p₁] at sn ⊢;field_simp [rn,sn] <;> ring

#print axioms genuine_geometry
end AdS4CFT3.Scalar.Thermal.Polar.Flux.ConstraintLift
