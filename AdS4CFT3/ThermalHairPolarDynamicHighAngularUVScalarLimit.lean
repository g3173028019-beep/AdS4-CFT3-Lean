import AdS4CFT3.ThermalHairPolarDynamicHighAngularUVSmooth
import AdS4CFT3.ThermalHairPolarDynamicHighAngularLimits

/-!
# Actual joint BF scalar quotient limit 2γ

At the exact finite-hair BF face the scalar numerator is
zero for every n>0, and at n=0 it is exactly 2dγρ in all
physical variables. Strict C¹ face control therefore
proves the normalized scalar limit even if the inverse
angular harmonic and the radial AdS coordinate approach
zero at unrelated rates.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set
open scoped Topology

theorem UV_joint {ι:Type*} {l:Filter ι} {x:ι→AngularFaceCoordinates} (g:ℝ)
    (X:Tendsto x l (𝓝 angularUVOrigin)):
    JointLimit l (fun i=>uvBackground g (x i)) (uvBackground g angularUVOrigin)
      (fun i=>uvAngle (x i)):=by
  rw [angularUVOrigin,nhds_prod_eq,nhds_prod_eq] at X
  have J:Tendsto (fun i=>(x i).1.1) l (𝓝 (uvOrigin 0)):=X.fst.fst
  have P:=tendsto_pi_nhds.mp J
  exact ⟨P 0,P 1,P 2,P 3,P 4,P 5,tendsto_const_nhds,P 6,X.snd⟩

theorem UV_d_origin (g:ℝ):(uvBackground g angularUVOrigin).d=1:=rfl
theorem UV_F_origin (g:ℝ):(uvBackground g angularUVOrigin).F=1:=rfl
theorem UV_g_origin (g:ℝ):(uvBackground g angularUVOrigin).g=g:=rfl
theorem UV_rho_origin (g:ℝ):(uvBackground g angularUVOrigin).rho=0:=rfl

theorem high_angular_BF_scalar_quotient {ι:Type*} {l:Filter ι} {x:ι→AngularFaceCoordinates}
    {g C:ℝ} (gp:0<g) (X:Tendsto x l (𝓝 angularUVOrigin))
    (P:∀ᶠ i in l,0<(x i).1.1 5) (N:∀ᶠ i in l,0≤uvAngle (x i))
    (C1:1≤C)
    (F:∀ᶠ i in l,|(x i).1.1 1-(x i).1.1 0|≤C*(x i).1.1 5)
    (M:∀ᶠ i in l,|(x i).1.1 6+9/4|≤C*(x i).1.1 5):
    Tendsto (fun i=>angularScalar g (x i)/(x i).1.1 5) l (𝓝 (2*g)):=by
  let y:=fun i=>angularBFProjection (x i)
  let U:=uvBackground g angularUVOrigin
  have Y:Tendsto y l (𝓝 angularUVOrigin):=angularBF_projection_limit X
  have J:=UV_joint g X
  have K:=UV_joint g Y
  have D0:0<U.d:=by norm_num [U,UV_d_origin]
  have T0:0<U.F:=by norm_num [U,UV_F_origin]
  have G0:0<U.g:=gp
  have e0:0<ellBar U 0:=by simpa [ellBar] using D0
  have t0:0<totalBar U 0:=by simpa [totalBar,ellBar] using D0
  have Z:∀ᶠ i in l,angularScalarRemainder g (y i)=0:=by
    filter_upwards [N,J.d.eventually (Ioi_mem_nhds D0),(joint_ell J).eventually (Ioi_mem_nhds e0),
      (joint_total K).eventually (Ioi_mem_nhds t0)] with i n d e t
    apply angular_BF_remainder_exact g (x i) n d gp e
    rw [←angularBF_projection_background]
    exact t
  have B:∀ᶠ i in l,‖x i-y i‖≤C*(x i).1.1 5:=by
    filter_upwards [P,F,M] with i p f m
    exact angularBF_projection_distance (x i) C C1 p.le f m
  have dg:Tendsto (fun i=>(uvBackground g (x i)).d) l (𝓝 1):=J.d
  have gg:Tendsto (fun i=>g) l (𝓝 g):=tendsto_const_nhds
  have S:ContDiffAt ℝ 1 (angularScalarRemainder g) angularUVOrigin:=(angular_UV_smooth g gp).1
  have decomp:∀ᶠ i in l,angularScalar g (x i)=2*(uvBackground g (x i)).d*g*(x i).1.1 5+
      angularScalarRemainder g (x i):=by
    filter_upwards with i
    unfold angularScalarRemainder
    change _=2*(uvBackground g (x i)).d*g*(uvBackground g (x i)).rho+
      (angularScalar g (x i)-2*(uvBackground g (x i)).d*g*(uvBackground g (x i)).rho)
    ring
  have q:=scalar_high_angular_quotient_limit (f:=angularScalar g) (rem:=angularScalarRemainder g)
      (x:=x) (y:=y) (rho:=fun i=>(x i).1.1 5)
      (d:=fun i=>(uvBackground g (x i)).d) (g:=fun _=>g) decomp
      S (angular_slice_scalar_remainder_eventually_zero g) X Y Z
      (Eventually.of_forall (fun _=>rfl)) P B (le_trans (by norm_num) C1) dg gg
  simpa only [mul_one] using q

#print axioms high_angular_BF_scalar_quotient
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
