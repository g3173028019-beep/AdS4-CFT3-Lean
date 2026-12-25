import AdS4CFT3.DiskQESCovariantRadialJacobiAllModeUV

/-! # True compensating chart tangent at fixed physical Poincaré depth

For any actual differentiable normal perturbation, the
original geometric mapping (t,h,τ) ↦ (z,ρ,τ) is varied
along a genuine real curve. The unique radial chart
tangent that makes the physical depth first derivative
zero is the exact compensator −t·δh/(1+t h′).
The resulting literal physical radius and time derivatives
are computed, retaining the background time slope.
This is a differential fixed-depth readout, not an
assertion about finite global inversion of arbitrary
nonlinear competitors.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def SmallActualCovariantRadialSolution.fixedDepthCompensator {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (v:ℝ→ℝ) (t:ℝ):ℝ :=
  -(t*v t)/(1+t*radialClosedHeightExtension S.spaceSlope t)

def SmallActualCovariantRadialSolution.fixedDepthRadiusVariation {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (v:ℝ→ℝ) (t:ℝ):ℝ :=
  exp (S.height t)*v t/(sqrt (ang t)*(1+t*radialClosedHeightExtension S.spaceSlope t))

def SmallActualCovariantRadialSolution.fixedDepthTimeVariation {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) (v w:ℝ→ℝ) (t:ℝ):ℝ :=
  w t-t*radialClosedHeightExtension S.timeSlope t*v t/(1+t*radialClosedHeightExtension S.spaceSlope t)

theorem SmallActualCovariantRadialSolution.fixed_depth_denominator_positive {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {t:ℝ} (T:t∈Ioo (0:ℝ) 1):
    0<1+t*radialClosedHeightExtension S.spaceSlope t:=by
  have L:=S.depth_derivative_lower T
  rw [(S.depth_derivative T).deriv] at L
  by_contra! N
  exact (not_lt_of_ge L) (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le N) (by norm_num))

theorem SmallActualCovariantRadialSolution.actual_fixed_depth_tangent {Fs Ft : RadialClosedHeight}
    (S : SmallActualCovariantRadialSolution Fs Ft) {v w:ℝ→ℝ} {t:ℝ} (T:t∈Ioo (0:ℝ) 1)
    (V:DifferentiableAt ℝ v t) (W:DifferentiableAt ℝ w t):
    let ξ:=S.fixedDepthCompensator v t
    let r:=fun s=>t+s*ξ
    let h:=fun s=>S.height (r s)+s*v (r s)
    let τ:=fun s=>S.time (r s)+s*w (r s)
    HasDerivAt (fun s=>depth (r s) (h s)) 0 0 ∧
      HasDerivAt (fun s=>rho (r s) (h s)) (S.fixedDepthRadiusVariation v t) 0 ∧
      HasDerivAt τ (S.fixedDepthTimeVariation v w t) 0 := by
  dsimp only
  let ξ:=S.fixedDepthCompensator v t
  let r:=fun s=>t+s*ξ
  let h:=fun s=>S.height (r s)+s*v (r s)
  let τ:=fun s=>S.time (r s)+s*w (r s)
  let p:=radialClosedHeightExtension S.spaceSlope t
  let a:=radialClosedHeightExtension S.timeSlope t
  have R:HasDerivAt r ξ 0:=by
    convert ((hasDerivAt_id' (0:ℝ)).mul_const ξ).const_add t using 1
    ring
  have rt:r 0=t:=by simp [r]
  have H0:HasDerivAt S.height p (r 0):=by rw [rt];exact (S.height_derivatives T).1
  have U0:HasDerivAt S.time a (r 0):=by rw [rt];exact (S.height_derivatives T).2
  have V0:HasDerivAt v (deriv v t) (r 0):=by rw [rt];exact V.hasDerivAt
  have W0:HasDerivAt w (deriv w t) (r 0):=by rw [rt];exact W.hasDerivAt
  have MV:HasDerivAt (fun s:ℝ=>s*v (r s)) (v t) 0:=by
    simpa [rt,Function.comp_def] using ((hasDerivAt_id' (0:ℝ)).fun_mul (V0.comp 0 R))
  have MW:HasDerivAt (fun s:ℝ=>s*w (r s)) (w t) 0:=by
    simpa [rt,Function.comp_def] using ((hasDerivAt_id' (0:ℝ)).fun_mul (W0.comp 0 R))
  have A:HasDerivAt h (p*ξ+v t) 0:=(H0.comp 0 R).add MV
  have B:HasDerivAt τ (a*ξ+w t) 0:=(U0.comp 0 R).add MW
  have ht:h 0=S.height t:=by simp [h,rt]
  have T0:r 0∈Ioo (0:ℝ) 1:=by rwa [rt]
  have Z:=param_depth_d R A
  have Y:=param_rho_d T0 R A
  have N:1+t*p≠0:=(S.fixed_depth_denominator_positive T).ne'
  have N':1+p*t≠0:=by simpa only [mul_comm p t] using N
  have A0:=ang_pos T
  have Q0:0<sqrt (ang t):=sqrt_pos.mpr A0
  change HasDerivAt (fun s=>depth (r s) (h s)) 0 0 ∧
      HasDerivAt (fun s=>rho (r s) (h s)) (S.fixedDepthRadiusVariation v t) 0 ∧
      HasDerivAt τ (S.fixedDepthTimeVariation v w t) 0
  constructor
  · apply Z.congr_deriv
    rw [rt,ht]
    unfold paramDepthV ξ SmallActualCovariantRadialSolution.fixedDepthCompensator
    change exp (S.height t)*(-(t*v t)/(1+t*p)+t*(p*(-(t*v t)/(1+t*p))+v t))=0
    field_simp [N]
    ring
  · constructor
    · apply Y.congr_deriv
      rw [rt,ht]
      unfold paramRhoV
      have E:p*ξ+v t=v t/(1+t*p):=by
        change p*(-(t*v t)/(1+t*p))+v t=v t/(1+t*p)
        field_simp [N,N']
        ring
      have C:ang t*(p*ξ+v t)-t*ξ=v t/(1+t*p):=by
        rw [E]
        change ang t*(v t/(1+t*p))-t*(-(t*v t)/(1+t*p))=v t/(1+t*p)
        rw [show ang t*(v t/(1+t*p))-t*(-(t*v t)/(1+t*p))=
          (ang t*v t+t^2*v t)/(1+t*p) by ring]
        unfold ang
        congr 1
        ring
      rw [C]
      unfold SmallActualCovariantRadialSolution.fixedDepthRadiusVariation
      change exp (S.height t)*(v t/(1+t*p))/sqrt (ang t)=exp (S.height t)*v t/(sqrt (ang t)*(1+t*p))
      rw [mul_comm (sqrt (ang t)) (1+t*p),←div_div]
      ring
    · apply B.congr_deriv
      unfold ξ SmallActualCovariantRadialSolution.fixedDepthCompensator SmallActualCovariantRadialSolution.fixedDepthTimeVariation
      change a*(-(t*v t)/(1+t*p))+w t=w t-t*a*v t/(1+t*p)
      ring

#print axioms SmallActualCovariantRadialSolution.actual_fixed_depth_tangent
end AdS4CFT3.DiskQES.Covariant
