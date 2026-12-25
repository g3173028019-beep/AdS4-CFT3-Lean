import AdS4CFT3.ThermalHairBaldBFExactRobinSpectrum

/-!
# Completeness of the real unit-radius BF regular master branch

For equal real exponents the exact Weyl Wronskian is constant.
Any radial solution whose stationary master pair vanishes at the
future tip (as for a regular advanced amplitude and positive growth)
is proportional to the explicitly constructed positive solution.
Thus there are no other BF scalar master eigenfunctions with a
different real exponent hidden by the normalization of the series.
The result concerns the scalar channel on the fixed bald R=1
background, not the metric channels or finite-hair stability.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

theorem same_growth_wronskian_conserved {lam z : ℝ} {Y P U Q : ℝ→ℝ}
    (A : RealWeyl.Mode 1 lam z Y P) (B : RealWeyl.Mode 1 lam z U Q)
    {r s : ℝ} (hr : 1<r) (hs : 1<s):
    RealWeyl.wronskian Y P U Q r=RealWeyl.wronskian Y P U Q s:=by
  have D(x : ℝ)(h : 1<x):HasDerivAt (RealWeyl.wronskian Y P U Q) 0 x:=by
    simpa using RealWeyl.exact_weyl_jet A B h
  exact (convex_Ioi (1:ℝ)).is_const_of_fderivWithin_eq_zero
    (fun x h=>(D x h).differentiableAt.differentiableWithinAt)
    (fun x h=>by rw [(D x h).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi 1 x h)];simp) hr hs

theorem regular_same_growth_wronskian_zero {lam z : ℝ} {Y P : ℝ→ℝ}
    (lp : 0<lam) (zp : 0<z) (A : RealWeyl.Mode 1 lam z Y P)
    (HY : Tendsto Y (𝓝[>]1) (𝓝 0)) (HP : Tendsto P (𝓝[>]1) (𝓝 0))
    {r : ℝ} (hr : 1<r):RealWeyl.wronskian (field lam z) (momentum lam z) Y P r=0:=by
  have H:=growth_master_tip lp zp
  have j:Tendsto (RealWeyl.wronskian (field lam z) (momentum lam z) Y P) (𝓝[>]1) (𝓝 0):=by
    unfold RealWeyl.wronskian
    simpa using (H.1.mul HP).sub (H.2.mul HY)
  have eq:∀ᶠ s in 𝓝[>](1:ℝ),
      RealWeyl.wronskian (field lam z) (momentum lam z) Y P s=
      RealWeyl.wronskian (field lam z) (momentum lam z) Y P r:=by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ)) (a:=1)] with s h
    exact same_growth_wronskian_conserved (actual_scalar_mode lp zp.le) A h hr
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (eq.mono fun x h=>h.symm)) j

theorem regular_growth_field_multiple {lam z : ℝ} {Y P : ℝ→ℝ}
    (lp : 0<lam) (zp : 0<z) (A : RealWeyl.Mode 1 lam z Y P)
    (HY : Tendsto Y (𝓝[>]1) (𝓝 0)) (HP : Tendsto P (𝓝[>]1) (𝓝 0)):
    ∃ c : ℝ,∀r>1,Y r=c*field lam z r ∧ P r=c*momentum lam z r:=by
  let c:=Y 2/field lam z 2
  have pos(r : ℝ)(h : 1<r):0<field lam z r:=(actual_branch_positive lp zp.le r h).1
  have W(r : ℝ)(h : 1<r):field lam z r*P r-momentum lam z r*Y r=0:=
    regular_same_growth_wronskian_zero lp zp A HY HP h
  have D(r : ℝ)(h : 1<r):HasDerivAt (fun x=>Y x/field lam z x) 0 r:=by
    apply ((A.y r h).fun_div ((actual_scalar_mode lp zp.le).y r h) (pos r h).ne').congr_deriv
    have N:RealWeyl.kinetic 1 r*P r*field lam z r-Y r*(RealWeyl.kinetic 1 r*momentum lam z r)=0:=by
      linear_combination RealWeyl.kinetic 1 r*W r h
    rw [N,zero_div]
  refine ⟨c,fun r h=>?_⟩
  have e:Y r/field lam z r=c:= (convex_Ioi (1:ℝ)).is_const_of_fderivWithin_eq_zero
    (fun x hx=>(D x hx).differentiableAt.differentiableWithinAt)
    (fun x hx=>by rw [(D x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi 1 x hx)];simp)
    h (by norm_num)
  have y: Y r=c*field lam z r:=(div_eq_iff (pos r h).ne').mp e
  have w:=W r h
  rw [y] at w
  have N:field lam z r*(P r-c*momentum lam z r)=0:=by linear_combination w
  exact ⟨y,sub_eq_zero.mp ((mul_eq_zero.mp N).resolve_left (pos r h).ne')⟩

theorem real_growth_BF_coefficients {lam z μ : ℝ} {Y P : ℝ→ℝ} {a b : ℝ}
    (lp : 0<lam) (zp : 0<z) (mp : 0<μ)
    (A : RealWeyl.Mode 1 lam z Y P)
    (HY : Tendsto Y (𝓝[>]1) (𝓝 0)) (HP : Tendsto P (𝓝[>]1) (𝓝 0))
    (B : RealWeyl.StrongBF (fun r=>log (r/μ)) Y P a b):
    ∃ c : ℝ,(∀r>1,Y r=c*field lam z r ∧ P r=c*momentum lam z r) ∧
      a=c*α lam z ∧ b=c*β lam z μ:=by
  obtain ⟨c,F⟩:=regular_growth_field_multiple lp zp A HY HP
  have S:=RealWeyl.physical_log_limit mp
  have C:=physical_BF_trace lp zp.le mp
  have source:Tendsto P atTop (𝓝 (c*α lam z)):=by
    apply ((C.momentum_limit S).const_mul c).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r h
    exact (F r h).2.symm
  have ea:=tendsto_nhds_unique (B.momentum_limit S) source
  have response:Tendsto (fun r=>Y r-log (r/μ)*a) atTop (𝓝 (c*β lam z μ)):=by
    apply (C.finite.const_mul c).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r h
    rw [ea,(F r h).1];ring
  exact ⟨c,F,ea,tendsto_nhds_unique B.finite response⟩

theorem arbitrary_real_growth_requires_threshold {lam z μ κ : ℝ} {Y P : ℝ→ℝ} {a b : ℝ}
    (lp : 0<lam) (zp : 0<z) (mp : 0<μ)
    (A : RealWeyl.Mode 1 lam z Y P)
    (HY : Tendsto Y (𝓝[>]1) (𝓝 0)) (HP : Tendsto P (𝓝[>]1) (𝓝 0))
    (B : RealWeyl.StrongBF (fun r=>log (r/μ)) Y P a b)
    (N : ∃r>1,Y r≠0 ∨ P r≠0)
    (robin : κ*a=b):
    couplingRatio lam μ z=κ ∧ κ<couplingRatio lam μ 0:=by
  obtain ⟨c,F,ea,eb⟩:=real_growth_BF_coefficients lp zp mp A HY HP B
  have nc:c≠0:=by
    intro e;obtain ⟨r,h,n⟩:=N
    rcases F r h with ⟨y,p⟩
    rw [e,zero_mul] at y p
    exact n.elim (fun g=>g y) (fun g=>g p)
  rw [ea,eb] at robin
  have j:κ*α lam z=β lam z μ:=by
    apply mul_left_cancel₀ nc
    linear_combination robin
  have E:couplingRatio lam μ z=κ:=by
    rw [←ratio_matches_physical lp zp.le μ,div_eq_iff (α_positive lp zp.le).ne'];linarith
  exact ⟨E,by rw [←E];exact ratio_strictly_descending lp mp (show (0:ℝ)∈Ici 0 by simp) zp.le zp⟩

#print axioms regular_growth_field_multiple
#print axioms real_growth_BF_coefficients
#print axioms arbitrary_real_growth_requires_threshold
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
