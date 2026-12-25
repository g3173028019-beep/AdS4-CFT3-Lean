import AdS4CFT3.ThermalHairBaldRealGeneralStrongBF

/-!
# Arbitrary-radius equal-frequency master uniqueness

Any two actual real Weyl solutions at the same growth exponent
have conserved Lagrange bracket. If the horizon bracket vanishes,
a globally positive reference has a constant ratio to any competing
solution, whether or not the latter is positive. Thus strong BF
coefficients of an arbitrary regular mode are the same constant
times those of the normalized solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

variable {R lam z : ℝ} {Y P U Q : ℝ→ℝ}

theorem equal_frequency_conserved (A : RealWeyl.Mode R lam z Y P)
    (B : RealWeyl.Mode R lam z U Q) {r s : ℝ} (hr : R<r) (hs : R<s):
    RealWeyl.wronskian Y P U Q r=RealWeyl.wronskian Y P U Q s:=by
  have D(t : ℝ)(h : R<t):HasDerivAt (RealWeyl.wronskian Y P U Q) 0 t:=by
    simpa using RealWeyl.exact_weyl_jet A B h
  exact (convex_Ioi R).is_const_of_fderivWithin_eq_zero
    (fun x h=>(D x h).differentiableAt.differentiableWithinAt)
    (fun x h=>by rw [(D x h).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi R x h)];simp) hr hs

theorem equal_frequency_zero_wronskian (A : RealWeyl.Mode R lam z Y P)
    (B : RealWeyl.Mode R lam z U Q)
    (H : Tendsto (RealWeyl.wronskian Y P U Q) (𝓝[>]R) (𝓝 0))
    {r : ℝ} (hr : R<r):RealWeyl.wronskian Y P U Q r=0:=by
  have eq:∀ᶠ s in 𝓝[>]R,RealWeyl.wronskian Y P U Q s=RealWeyl.wronskian Y P U Q r:=by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi R)] with s h
    exact equal_frequency_conserved A B h hr
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (eq.mono fun x h=>h.symm)) H

theorem equal_frequency_multiple_of_reference (A : RealWeyl.Mode R lam z Y P)
    (B : RealWeyl.Mode R lam z U Q) (pos : ∀r>R,0<Y r)
    (H : Tendsto (RealWeyl.wronskian Y P U Q) (𝓝[>]R) (𝓝 0)):
    ∃ c : ℝ,∀r>R,U r=c*Y r ∧ Q r=c*P r:=by
  let r₀:=R+1
  have r0:R<r₀:=lt_add_one _
  let c:=U r₀/Y r₀
  have W(r : ℝ)(h : R<r):Y r*Q r-P r*U r=0:=equal_frequency_zero_wronskian A B H h
  have D(r : ℝ)(h : R<r):HasDerivAt (fun t=>U t/Y t) 0 r:=by
    apply ((B.y r h).fun_div (A.y r h) (pos r h).ne').congr_deriv
    have e:RealWeyl.kinetic R r*Q r*Y r-U r*(RealWeyl.kinetic R r*P r)=0:=by
      linear_combination RealWeyl.kinetic R r*W r h
    rw [e,zero_div]
  refine ⟨c,fun r h=>?_⟩
  have e:U r/Y r=c:=(convex_Ioi R).is_const_of_fderivWithin_eq_zero
    (fun x hx=>(D x hx).differentiableAt.differentiableWithinAt)
    (fun x hx=>by rw [(D x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi R x hx)];simp) h r0
  have u:U r=c*Y r:=(div_eq_iff (pos r h).ne').mp e
  have w:=W r h
  rw [u] at w
  have e:Y r*(Q r-c*P r)=0:=by linear_combination w
  exact ⟨u,sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pos r h).ne')⟩

theorem proportional_strong_BF {μ α β a b c : ℝ} (mp : 0<μ)
    (F : RealWeyl.StrongBF (fun r=>log (r/μ)) Y P α β)
    (G : RealWeyl.StrongBF (fun r=>log (r/μ)) U Q a b)
    (E : ∀r>R,U r=c*Y r ∧ Q r=c*P r):
    a=c*α ∧ b=c*β:=by
  have L:=RealWeyl.physical_log_limit mp
  have A:Tendsto Q atTop (𝓝 (c*α)):=by
    apply ((F.momentum_limit L).const_mul c).congr'
    filter_upwards [eventually_gt_atTop R] with r h
    exact (E r h).2.symm
  have ea:=tendsto_nhds_unique (G.momentum_limit L) A
  have B:Tendsto (fun r=>U r-log (r/μ)*a) atTop (𝓝 (c*β)):=by
    apply (F.finite.const_mul c).congr'
    filter_upwards [eventually_gt_atTop R] with r h
    rw [ea,(E r h).1];ring
  exact ⟨ea,tendsto_nhds_unique G.finite B⟩

theorem arbitrary_robin_root_of_zero_wronskian {μ κ α β a b : ℝ} (mp : 0<μ)
    (A : RealWeyl.Mode R lam z Y P) (B : RealWeyl.Mode R lam z U Q)
    (pos : ∀r>R,0<Y r) (ap : 0<α)
    (F : RealWeyl.StrongBF (fun r=>log (r/μ)) Y P α β)
    (G : RealWeyl.StrongBF (fun r=>log (r/μ)) U Q a b)
    (H : Tendsto (RealWeyl.wronskian Y P U Q) (𝓝[>]R) (𝓝 0))
    (N : ∃r>R,U r≠0 ∨ Q r≠0) (robin : κ*a=b):
    β/α=κ:=by
  obtain ⟨c,E⟩:=equal_frequency_multiple_of_reference A B pos H
  have nc:c≠0:=by
    intro e;obtain ⟨r,h,n⟩:=N
    have j:=E r h;rw [e,zero_mul,zero_mul] at j
    exact n.elim (fun k=>k j.1) (fun k=>k j.2)
  obtain ⟨ea,eb⟩:=proportional_strong_BF mp F G E
  rw [ea,eb] at robin
  have j:κ*α=β:=by
    apply mul_left_cancel₀ nc
    linear_combination robin
  exact (div_eq_iff ap.ne').mpr j.symm

#print axioms equal_frequency_multiple_of_reference
#print axioms arbitrary_robin_root_of_zero_wronskian
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
