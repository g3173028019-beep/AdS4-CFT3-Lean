import AdS4CFT3.ThermalHairBaldBFStaticPhysicalThreshold

/-!
# Static zero mode uniqueness and exact mixed criticality

At z=0 the stationary master field need not vanish at the future
tip, whereas its normal momentum does vanish. Using these actual
static limits, the conserved equal-frequency Wronskian still fixes
the full exterior solution up to a constant. Hence the static Robin
mode exists precisely at the unique critical coupling.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

theorem regular_static_master_multiple {lam y₀ : ℝ} {Y P : ℝ→ℝ}
    (lp : 0<lam) (A : RealWeyl.Mode 1 lam 0 Y P)
    (HY : Tendsto Y (𝓝[>]1) (𝓝 y₀)) (HP : Tendsto P (𝓝[>]1) (𝓝 0)):
    ∀r>1,Y r=y₀*field lam 0 r ∧ P r=y₀*momentum lam 0 r:=by
  have H:=static_master_tip lp
  have Wlim:Tendsto (RealWeyl.wronskian (field lam 0) (momentum lam 0) Y P) (𝓝[>]1) (𝓝 0):=by
    unfold RealWeyl.wronskian
    simpa using (H.1.mul HP).sub (H.2.mul HY)
  have W(r : ℝ)(h : 1<r):field lam 0 r*P r-momentum lam 0 r*Y r=0:=by
    have eq:∀ᶠ s in 𝓝[>](1:ℝ),
        RealWeyl.wronskian (field lam 0) (momentum lam 0) Y P s=
        RealWeyl.wronskian (field lam 0) (momentum lam 0) Y P r:=by
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ)) (a:=1)] with s e
      exact same_growth_wronskian_conserved (actual_scalar_mode lp le_rfl) A e h
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (eq.mono fun x j=>j.symm)) Wlim
  have pos(r : ℝ)(h : 1<r):0<field lam 0 r:=(actual_branch_positive lp le_rfl r h).1
  have D(r : ℝ)(h : 1<r):HasDerivAt (fun x=>Y x/field lam 0 x) 0 r:=by
    apply ((A.y r h).fun_div ((actual_scalar_mode lp le_rfl).y r h) (pos r h).ne').congr_deriv
    have N:RealWeyl.kinetic 1 r*P r*field lam 0 r-Y r*(RealWeyl.kinetic 1 r*momentum lam 0 r)=0:=by
      linear_combination RealWeyl.kinetic 1 r*W r h
    rw [N,zero_div]
  have ratio_lim:Tendsto (fun r=>Y r/field lam 0 r) (𝓝[>]1) (𝓝 y₀):=by
    have e:=HY.div H.1 one_ne_zero
    change Tendsto (fun r=>Y r/field lam 0 r) (𝓝[>]1) (𝓝 (y₀/1)) at e
    simpa using e
  intro r h
  have eq:∀ᶠ s in 𝓝[>](1:ℝ),Y s/field lam 0 s=Y r/field lam 0 r:=by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ)) (a:=1)] with s e
    exact (convex_Ioi (1:ℝ)).is_const_of_fderivWithin_eq_zero
      (fun x hx=>(D x hx).differentiableAt.differentiableWithinAt)
      (fun x hx=>by rw [(D x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi 1 x hx)];simp) e h
  have e:Y r/field lam 0 r=y₀:=tendsto_nhds_unique
    (tendsto_const_nhds.congr' (eq.mono fun x j=>j.symm)) ratio_lim
  have y: Y r=y₀*field lam 0 r:=(div_eq_iff (pos r h).ne').mp e
  have w:=W r h
  rw [y] at w
  have N:field lam 0 r*(P r-y₀*momentum lam 0 r)=0:=by linear_combination w
  exact ⟨y,sub_eq_zero.mp ((mul_eq_zero.mp N).resolve_left (pos r h).ne')⟩

theorem static_master_robin_critical {lam μ κ y₀ a b : ℝ} {Y P : ℝ→ℝ}
    (lp : 0<lam) (mp : 0<μ) (A : RealWeyl.Mode 1 lam 0 Y P)
    (HY : Tendsto Y (𝓝[>]1) (𝓝 y₀)) (HP : Tendsto P (𝓝[>]1) (𝓝 0))
    (B : RealWeyl.StrongBF (fun r=>log (r/μ)) Y P a b)
    (N : ∃r>1,Y r≠0 ∨ P r≠0) (robin : κ*a=b):
    κ=couplingRatio lam μ 0:=by
  have F:=regular_static_master_multiple lp A HY HP
  have S:=RealWeyl.physical_log_limit mp
  have C:=physical_BF_trace lp le_rfl mp
  have nz:y₀≠0:=by
    intro e;obtain ⟨r,h,n⟩:=N
    have f:=F r h;rw [e,zero_mul,zero_mul] at f
    exact n.elim (fun g=>g f.1) (fun g=>g f.2)
  have source:Tendsto P atTop (𝓝 (y₀*α lam 0)):=by
    apply ((C.momentum_limit S).const_mul y₀).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r h;exact (F r h).2.symm
  have ea:=tendsto_nhds_unique (B.momentum_limit S) source
  have response:Tendsto (fun r=>Y r-log (r/μ)*a) atTop (𝓝 (y₀*β lam 0 μ)):=by
    apply (C.finite.const_mul y₀).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r h
    rw [ea,(F r h).1];ring
  have eb:=tendsto_nhds_unique B.finite response
  rw [ea,eb] at robin
  have j:κ*α lam 0=β lam 0 μ:=by
    apply mul_left_cancel₀ nz
    linear_combination robin
  rw [←ratio_matches_physical lp le_rfl μ]
  apply (eq_div_iff (α_positive lp le_rfl).ne').mpr
  exact j

#print axioms regular_static_master_multiple
#print axioms static_master_robin_critical
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
