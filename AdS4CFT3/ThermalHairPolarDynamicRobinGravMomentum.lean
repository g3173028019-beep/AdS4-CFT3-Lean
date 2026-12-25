import AdS4CFT3.ThermalHairPolarDynamicRobinScaledNormal
import AdS4CFT3.ThermalHairPolarDynamicUVFaceBounds
import AdS4CFT3.ThermalHairPolarDynamicUVBackgroundRates

/-!
# Original gravity momentum is negligible at the BF Robin end

The original Darboux gravitation momentum is a combination
of raw area, invariant scalar and the shifted scalar normal.
Its compactified coefficients have finite limits, while
C→0, r W→0 and P̃/r²→0 under the physical normalizable metric
and strong BF data, even with nonzero logarithmic source.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Complex Filter Set
open scoped Topology

def Ahat (q:Data):ℝ:=
  q.d*q.lam*(2*q.gamma*q.P^2*(2*q.F+E q*q.rho)-2*q.Q*q.d*q.gamma*q.P+
    q.d*q.lam+2*q.d+4*q.gamma*q.P^2*q.F)/T q

def Chat (q:Data):ℝ:=2*q.d*q.gamma*q.lam*q.P/T q

theorem original_formA_scaled (r:ℝ) (q:Data) (rn:r≠0)
    (tn:T q≠0) (h:q.rho=(r⁻¹)^2):
    formA r q.d (originalS r q) (originalZ r q) (originalP r q) (originalB r q)
      q.gamma q.lam=(Ahat q:ℂ):=by
  unfold formA Ahat
  rw [original_total r q rn,h]
  dsimp [originalS,originalZ,originalP,originalB]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn,Complex.ofReal_ne_zero.mpr tn] <;> ring

theorem original_formC_scaled (r:ℝ) (q:Data) (rn:r≠0) (tn:T q≠0):
    formC r q.d (originalS r q) (originalZ r q) (originalP r q) q.gamma q.lam=(Chat q:ℂ)/(r:ℂ)^2:=by
  unfold formC Chat
  rw [original_total r q rn]
  dsimp [originalP]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn,Complex.ofReal_ne_zero.mpr tn] <;> ring

def originalRobinGravMomentum (q:Data) (r:ℝ) (z:ℂ) (u:Quad):ℂ:=
  gravMomentum r q.d (originalS r q) (originalZ r q) (originalP r q) (originalB r q)
    q.gamma q.lam 0 ⟨u.grav,u.scalar,u.area,u.normal-
      z^2*normalFreqShift r q.d (originalS r q) (originalZ r q) (originalP r q) q.lam*u.grav⟩

theorem original_Robin_grav_momentum_exact (q:Data) (r:ℝ) (z:ℂ) (u:Quad)
    (rn:r≠0) (tn:T q≠0) (h:q.rho=(r⁻¹)^2):
    originalRobinGravMomentum q r z u=
      (Ahat q:ℂ)*u.area+(Bhat q:ℂ)*((r:ℂ)*u.scalar)+
      (Chat q:ℂ)*(u.normal/(r:ℂ)^2-
        z^2*(2*(q.P:ℂ)/(q.L:ℂ))*u.grav/(r:ℂ)):=by
  unfold originalRobinGravMomentum gravMomentum
  dsimp only
  rw [original_formA_scaled r q rn tn h,original_formB_zero r q rn h,
    original_formC_scaled r q rn tn,original_normal_frequency_scale r q rn]
  field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

theorem original_grav_coefficients_finite {g l:ℝ}{x:ℝ → Coordinates}
    (l2:l+2≠0) (H:Tendsto x atTop (𝓝 (uvOrigin l))):
    let q:=fun r=>fromCoordinates g l (x r)
    let q0:=fromCoordinates g l (uvOrigin l)
    Tendsto (fun r=>Ahat (q r)) atTop (𝓝 (Ahat q0)) ∧
    Tendsto (fun r=>Bhat (q r)) atTop (𝓝 (Bhat q0)) ∧
    Tendsto (fun r=>Chat (q r)) atTop (𝓝 (Chat q0)):=by
  let q:ℝ→Data:=fun r=>fromCoordinates g l (x r)
  let q0:=fromCoordinates g l (uvOrigin l)
  have J:=tendsto_pi_nhds.mp H
  have d:Tendsto (fun r=>(q r).d) atTop (𝓝 q0.d):=J 0
  have f:Tendsto (fun r=>(q r).F) atTop (𝓝 q0.F):=J 1
  have l':Tendsto (fun r=>(q r).L) atTop (𝓝 q0.L):=J 2
  have p:Tendsto (fun r=>(q r).P) atTop (𝓝 q0.P):=J 3
  have b:Tendsto (fun r=>(q r).Q) atTop (𝓝 q0.Q):=J 4
  have ρ:Tendsto (fun r=>(q r).rho) atTop (𝓝 q0.rho):=J 5
  have t:Tendsto (fun r=>T (q r)) atTop (𝓝 (T q0)):=l'.add ((f.const_mul (2*g)).mul (p.pow 2))
  have tn:T q0≠0:=by simpa [q0,T,fromCoordinates,uvOrigin] using l2
  have E':Tendsto (fun r=>E (q r)) atTop (𝓝 (E q0)):=l'.sub (d.mul_const l)
  have A1:=((p.pow 2).const_mul (2*g)).mul ((f.const_mul 2).add (E'.mul ρ))
  have A2:=(((b.mul d).mul_const (2*g)).mul p)
  have A3:=d.mul_const l
  have A4:=d.const_mul 2
  have A5:=((p.pow 2).const_mul (4*g)).mul f
  have A:Tendsto (fun r=>Ahat (q r)) atTop (𝓝 (Ahat q0)):=by
    convert (d.mul_const l).mul ((((A1.sub A2).add A3).add A4).add A5) |>.div t tn using 1 <;>
      first | rfl | (funext r;dsimp [Ahat,q,fromCoordinates];ring) |
        (dsimp [Ahat,q0,fromCoordinates];ring)
  have Bb:Tendsto (fun r=>Bhat (q r)) atTop (𝓝 (Bhat q0)):=by
    convert ((d.const_mul (2*g)).mul_const l).mul
      ((p.mul ((f.const_mul 4).add (E'.mul ρ))).sub (d.mul b)) |>.div t tn using 1 <;>
      first | rfl | (funext r;dsimp [Bhat,q,fromCoordinates];ring) |
        (dsimp [Bhat,q0,fromCoordinates];ring)
  have C:Tendsto (fun r=>Chat (q r)) atTop (𝓝 (Chat q0)):=by
    convert ((d.const_mul (2*g*l)).mul p).div t tn using 1 <;>
      first | rfl | (funext r;dsimp [Chat,q,fromCoordinates];ring) | (dsimp [Chat,q0,fromCoordinates];ring)
  exact ⟨A,Bb,C⟩

set_option maxHeartbeats 400000 in
theorem original_robin_grav_momentum_zero {g l:ℝ}{x:ℝ → Coordinates} {u:ℝ→Quad}
    {z X0:ℂ} (gn:g≠0) (ln:l≠0) (l2:l+2≠0)
    (H:Tendsto x atTop (𝓝 (uvOrigin l)))
    (rho:∀ᶠ r in atTop,x r 5=(r⁻¹)^2)
    (C:Tendsto (fun r=>(u r).area) atTop (𝓝 0))
    (W:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).scalar) atTop (𝓝 0))
    (N:Tendsto (fun r=>(u r).normal/(r:ℂ)^2) atTop (𝓝 0))
    (X:Tendsto (fun r=>(u r).grav) atTop (𝓝 X0)):
    Tendsto (fun r=>originalRobinGravMomentum (fromCoordinates g l (x r)) r z (u r))
      atTop (𝓝 0):=by
  let q:ℝ→Data:=fun r=>fromCoordinates g l (x r)
  obtain ⟨A,B,C'⟩:=original_grav_coefficients_finite l2 H
  have a:=Complex.continuous_ofReal.continuousAt.tendsto.comp A
  have b:=Complex.continuous_ofReal.continuousAt.tendsto.comp B
  have c:=Complex.continuous_ofReal.continuousAt.tendsto.comp C'
  have p:Tendsto (fun r=>x r 3) atTop (𝓝 0):=by simpa [uvOrigin] using (tendsto_pi_nhds.mp H) 3
  have e:Tendsto (fun r=>x r 2) atTop (𝓝 (l+2)):=by simpa [uvOrigin] using (tendsto_pi_nhds.mp H) 2
  have pC:Tendsto (fun r=>(x r 3:ℂ)) atTop (𝓝 0):=by
    exact (Complex.continuous_ofReal.tendsto (0:ℝ)).comp p
  have eC:Tendsto (fun r=>(x r 2:ℂ)) atTop (𝓝 ((l+2:ℝ):ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp e
  have k:Tendsto (fun r=>2*(x r 3:ℂ)/(x r 2:ℂ)) atTop (𝓝 0):=by
    convert (pC.const_mul (2:ℂ)).div eC (Complex.ofReal_ne_zero.mpr l2) using 1 <;> first | rfl | norm_num
  have iv:Tendsto (fun r:ℝ=>(r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa [Function.comp_def,Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have F:Tendsto (fun r=>z^2*(2*(x r 3:ℂ)/(x r 2:ℂ))*(u r).grav/(r:ℂ)) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,zero_mul] using (((k.const_mul (z^2)).mul X).mul iv)
  have H':Tendsto (fun r=>(Ahat (q r):ℂ)*(u r).area+(Bhat (q r):ℂ)*((r:ℂ)*(u r).scalar)+
      (Chat (q r):ℂ)*((u r).normal/(r:ℂ)^2-z^2*(2*(x r 3:ℂ)/(x r 2:ℂ))*(u r).grav/(r:ℂ)))
        atTop (𝓝 0):=by
    simpa only [Function.comp_apply,zero_mul,mul_zero,add_zero,sub_zero] using
      ((a.mul C).add (b.mul W)).add (c.mul (N.sub F))
  have chart:=coordinates_eventually_nondegenerate gn ln l2 H
  apply H'.congr'
  filter_upwards [rho,chart,eventually_gt_atTop (0:ℝ)] with r h nd rp
  change _=originalRobinGravMomentum (q r) r z (u r)
  rw [original_Robin_grav_momentum_exact (q r) r z (u r) rp.ne' nd.total h]
  rfl

#print axioms original_robin_grav_momentum_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
