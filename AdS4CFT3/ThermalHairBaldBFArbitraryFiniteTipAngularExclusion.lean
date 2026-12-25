import AdS4CFT3.ThermalHairBaldBFPositiveAngularPhysicalReferenceGap

/-! # Arbitrary genuine finite-tip BF master and strict angular exclusion

The scalar gap must apply to an arbitrary incoming
column, rather than only the explicit series. A solution
with any finite field limit at the tip and vanishing
normal momentum has zero cross-Wronskian with the
positive reference series at the same λ,z. This unifies
the regular static and positive-growth boundary conditions,
and implies vanishing of every such real master with
Robin κ≥the actual homogeneous marginal threshold.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Filter Set Real
open scoped Topology

theorem arbitrary_finite_tip_bald_BF_proportional
    {lam z y0:ℝ} {Y P:ℝ→ℝ} (lp:0<lam) (zp:0≤z)
    (A:RealWeyl.Mode 1 lam z Y P)
    (HY:Tendsto Y (𝓝[>](1:ℝ)) (𝓝 y0))
    (HP:Tendsto P (𝓝[>](1:ℝ)) (𝓝 0)):
    ∃c:ℝ,∀r>1,Y r=c*field lam z r∧P r=c*momentum lam z r:=by
  let c:=Y 2/field lam z 2
  let W:=RealWeyl.wronskian (field lam z) (momentum lam z) Y P
  have WJ(r:ℝ)(hr:1<r):HasDerivAt W 0 r:=by
    simpa [W] using RealWeyl.exact_weyl_jet (actual_scalar_mode lp zp) A hr
  have Wlim:Tendsto W (𝓝[>](1:ℝ)) (𝓝 0):=by
    unfold W RealWeyl.wronskian
    rcases eq_or_lt_of_le zp with Z | Z
    · subst z
      have H:=static_master_tip lp
      simpa using (H.1.mul HP).sub (H.2.mul HY)
    · have H:=growth_master_tip lp Z
      simpa using (H.1.mul HP).sub (H.2.mul HY)
  have W0(r:ℝ)(hr:1<r):W r=0:=by
    have E:∀ᶠ s in 𝓝[>](1:ℝ),W s=W r:=by
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (1:ℝ)) (a:=1)] with s hs
      exact (convex_Ioi (1:ℝ)).is_const_of_fderivWithin_eq_zero
        (fun t ht=>(WJ t ht).differentiableAt.differentiableWithinAt)
        (fun t ht=>by rw [(WJ t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi 1 t ht)];simp)
        hs hr
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (E.mono fun _ h=>h.symm)) Wlim
  have pos(r:ℝ)(hr:1<r):0<field lam z r:=(actual_branch_positive lp zp r hr).1
  have DJ(r:ℝ)(hr:1<r):HasDerivAt (fun r=>Y r/field lam z r) 0 r:=by
    apply ((A.y r hr).fun_div ((actual_scalar_mode lp zp).y r hr) (pos r hr).ne').congr_deriv
    have K:=W0 r hr
    change field lam z r*P r-momentum lam z r*Y r=0 at K
    have e:RealWeyl.kinetic 1 r*P r*field lam z r-Y r*(RealWeyl.kinetic 1 r*momentum lam z r)=0:=by
      linear_combination RealWeyl.kinetic 1 r*K
    rw [e,zero_div]
  refine ⟨c,?_⟩
  intro r hr
  have Q:Y r/field lam z r=c:=(convex_Ioi (1:ℝ)).is_const_of_fderivWithin_eq_zero
    (fun t ht=>(DJ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht=>by rw [(DJ t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi 1 t ht)];simp)
    hr (by norm_num)
  have y: Y r=c*field lam z r:=(div_eq_iff (pos r hr).ne').mp Q
  have K:=W0 r hr
  change field lam z r*P r-momentum lam z r*Y r=0 at K
  rw [y] at K
  have e:field lam z r*(P r-c*momentum lam z r)=0:=by linear_combination K
  exact ⟨y,sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pos r hr).ne')⟩

theorem arbitrary_finite_tip_bald_BF_no_Robin
    {red flux:ℝ→ℝ} (Ref:UnitConstantBFReference red flux)
    {lam z y0 μ κ a b:ℝ} {Y P:ℝ→ℝ}
    (lp:0<lam) (zp:0≤z) (mp:0<μ)
    (κp:3*Real.log 2+Real.log μ≤κ)
    (A:RealWeyl.Mode 1 lam z Y P)
    (HY:Tendsto Y (𝓝[>](1:ℝ)) (𝓝 y0)) (HP:Tendsto P (𝓝[>](1:ℝ)) (𝓝 0))
    (B:RealWeyl.StrongBF (fun r=>Real.log (r/μ)) Y P a b)
    (Robin:κ*a=b):
    ∀r>1,Y r=0∧P r=0:=by
  obtain ⟨c,C⟩:=arbitrary_finite_tip_bald_BF_proportional lp zp A HY HP
  have S:=constant_reference_log_limit mp
  have F:=physical_BF_trace lp zp mp
  have PL:Tendsto P atTop (𝓝 (c*α lam z)):=by
    apply ((F.momentum_limit S).const_mul c).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    exact (C r hr).2.symm
  have ea:a=c*α lam z:=tendsto_nhds_unique (B.momentum_limit S) PL
  have YL:Tendsto (fun r=>Y r-Real.log (r/μ)*a) atTop (𝓝 (c*β lam z μ)):=by
    apply (F.finite.const_mul c).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    rw [ea,(C r hr).1]
    ring
  have eb:b=c*β lam z μ:=tendsto_nhds_unique B.finite YL
  have nz:=actual_positive_harmonic_no_regular_scalar_robin_root Ref lp zp mp κp
  have c0:c=0:=by
    have e:c*(κ*α lam z-β lam z μ)=0:=by rw [←sub_eq_zero] at Robin;rw [ea,eb] at Robin;linear_combination Robin
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr nz)
  intro r hr
  simpa [c0] using C r hr

#print axioms arbitrary_finite_tip_bald_BF_no_Robin
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced

