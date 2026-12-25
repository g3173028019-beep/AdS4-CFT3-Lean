import AdS4CFT3.ThermalHairHomogeneousStateCoercivity

/-! # Strict local minimum of a genuine nonlinear thermodynamic potential

A positive definite derivative of the true thermodynamic gradient
at one equilibrium gives a uniform quadratic bound in all state
directions. Differentiability gives a uniform gradient remainder
bound, not merely fixed-direction second derivatives. Along every
short straight state segment the Legendre-adjusted true energy
then has positive derivative away from its base. Thus that energy
has a strict local state minimum at fixed intensive data. This
result is a finite-dimensional equilibrium thermodynamic statement;
it does not assert nonlinear bulk evolution stability.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

def statePairCovector (a:ℝ×ℝ):(ℝ×ℝ)→L[ℝ] ℝ:=
  a.1 • ContinuousLinearMap.fst ℝ ℝ ℝ+a.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem state_pair_covector_apply (a b:ℝ×ℝ):
    statePairCovector a b=statePairing a b:=by
  simp [statePairCovector,statePairing,smul_eq_mul]

theorem local_positive_gradient_alignment
    {F:(ℝ×ℝ)→(ℝ×ℝ)} {x:ℝ×ℝ} {H:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)}
    (D:HasFDerivAt F H x) (pos:∀v:ℝ×ℝ,v≠0→0<statePairing (H v) v):
    ∀ᶠ y in 𝓝 x,y≠x→0<statePairing (F y-F x) (y-x):=by
  obtain ⟨c,cp,co⟩:=actual_positive_quadratic_coercivity H pos
  filter_upwards [D.isLittleO.bound (show 0<c/4 by linarith)] with y ey
  intro ne
  let v:=y-x
  let e:=F y-F x-H v
  have vn:v≠0:=sub_ne_zero.mpr ne
  have vp:0<‖v‖:=norm_pos_iff.mpr vn
  have err:‖e‖≤c/4*‖v‖:=ey
  have err2:2*‖e‖*‖v‖≤c*‖v‖^2/2:=by
    have B:=mul_le_mul_of_nonneg_right err (norm_nonneg v)
    nlinarith only [B]
  have B:=state_pairing_abs_bound e v
  have err3:-(c*‖v‖^2/2)≤statePairing e v:=by
    have Q:= (abs_le.mp (B.trans err2)).1
    exact Q
  have Pe:statePairing e v=statePairing (F y-F x) v-statePairing (H v) v:=
    state_pairing_sub_left _ _ _
  have L:=co v
  have P:0<c*‖v‖^2:=mul_pos cp (sq_pos_of_pos vp)
  change 0<statePairing (F y-F x) v
  rw [Pe] at err3
  linarith

theorem actual_nonlinear_state_strict_local_minimum
    {E:(ℝ×ℝ)→ℝ} {F:(ℝ×ℝ)→(ℝ×ℝ)} {x:ℝ×ℝ} {H:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)}
    (D:HasFDerivAt F H x) (pos:∀v:ℝ×ℝ,v≠0→0<statePairing (H v) v)
    (Law:∀ᶠ y in 𝓝 x,HasFDerivAt E (statePairCovector (F y)) y):
    ∀ᶠ y in 𝓝 x,y≠x→E x<E y-statePairing (F x) (y-x):=by
  obtain ⟨ε,ep,hε⟩:=Metric.eventually_nhds_iff_ball.mp ((local_positive_gradient_alignment D pos).and Law)
  filter_upwards [Metric.ball_mem_nhds x ep] with y hy
  intro ne
  let v:=y-x
  have vn:v≠0:=sub_ne_zero.mpr ne
  have len:‖v‖<ε:=by simpa [v,Metric.mem_ball,dist_eq_norm] using hy
  let f:=fun s:ℝ=>E (x+s • v)-s*statePairing (F x) v
  have near (s:ℝ) (hs:s∈Icc 0 1):x+s • v∈Metric.ball x ε:=by
    rw [Metric.mem_ball,dist_eq_norm]
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) hs.2).trans_lt len
  have dj(s:ℝ)(hs:s∈Icc 0 1):
      HasDerivAt f (statePairing (F (x+s • v)) v-statePairing (F x) v) s:=by
    have dline:HasDerivAt (fun r:ℝ=>x+r • v) v s:=by
      have D := (hasDerivAt_const s x).fun_add ((hasDerivAt_id' s).smul_const v)
      exact D.congr_deriv (by simp)
    have nearlaw:HasFDerivAt E (statePairCovector (F (x+s • v))) (x+s • v):=(hε _ (near s hs)).2
    have h1:=nearlaw.comp_hasDerivAt s dline
    have h2:HasDerivAt (fun r:ℝ=>r*statePairing (F x) v) (statePairing (F x) v) s:=by
      simpa using (hasDerivAt_id' s).mul_const (statePairing (F x) v)
    simp only [state_pair_covector_apply] at h1
    exact h1.fun_sub h2
  have fc:ContinuousOn f (Icc 0 1):=fun s hs=>(dj s hs).continuousAt.continuousWithinAt
  have fp(s:ℝ)(hs:s∈interior (Icc (0:ℝ) 1)):0<deriv f s:=by
    rw [interior_Icc] at hs
    have hs':s∈Icc (0:ℝ) 1:=⟨hs.1.le,hs.2.le⟩
    rw [(dj s hs').deriv,←state_pairing_sub_left]
    have wne:x+s • v≠x:=by
      intro eq
      have Z:s • v=0:=by
        have E:=congrArg (fun z:ℝ×ℝ=>z-x) eq
        simpa using E
      exact (smul_ne_zero hs.1.ne' vn) Z
    have align:0<statePairing (F (x+s • v)-F x) ((x+s • v)-x):=
      (hε _ (near s hs')).1 wne
    rw [add_sub_cancel_left,state_pairing_smul_right] at align
    exact pos_of_mul_pos_right align hs.1.le
  have fm:=strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) 1) fc fp
  have e:=fm (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) zero_lt_one
  have xy:x+v=y:=by dsimp [v];abel
  simpa [f,xy,v] using e

#print axioms actual_nonlinear_state_strict_local_minimum
end AdS4CFT3.Scalar.Thermal.Homogeneous
