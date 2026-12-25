import AdS4CFT3.ThermalHairBaldBFExactRobinSpectrum

/-!
# Angular ordering of the exact compact-hyperbolic Robin thresholds

The pointwise positive unit-radius BF scalar equation also obeys a
strict Weyl comparison in the positive angular eigenvalue λ itself.
The static mixed threshold decreases with λ, and at any fixed real
growth exponent z≥0 the exact finite response decreases with λ.
Consequently among positive harmonics, higher angular eigenvalues
cannot be unstable at a coupling for which a lower harmonic is stable;
when two such modes grow at the same coupling, the lower angular
harmonic grows strictly faster. The geometric eigenvalue is that of
a compact hyperbolic harmonic, not a planar wave vector.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

theorem angular_weyl_jet {lam k z : ℝ} {Y P U Q : ℝ→ℝ}
    (A : RealWeyl.Mode 1 lam z Y P) (B : RealWeyl.Mode 1 k z U Q)
    {r : ℝ} (h : 1<r):
    HasDerivAt (RealWeyl.wronskian Y P U Q) ((k-lam)/r^3*Y r*U r) r:=by
  convert ((A.y r h).fun_mul (B.p r h)).fun_sub ((A.p r h).fun_mul (B.y r h)) using 1
  · rfl
  · dsimp [RealWeyl.potential,RealWeyl.kinetic,RealWeyl.angular];ring

theorem angular_weyl_strict {lam k z : ℝ} (lp : 0<lam) (lk : lam<k) (zp : 0≤z):
    StrictMonoOn (RealWeyl.wronskian (field lam z) (momentum lam z) (field k z) (momentum k z)) (Ioi 1):=by
  have A:=actual_scalar_mode lp zp
  have B:=actual_scalar_mode (lp.trans lk) zp
  apply strictMonoOn_of_deriv_pos (convex_Ioi (1:ℝ))
    (fun r h=>(angular_weyl_jet A B h).continuousAt.continuousWithinAt)
  intro r hr
  rw [interior_Ioi] at hr
  change 1<r at hr
  rw [(angular_weyl_jet A B hr).deriv]
  have p:0<r:=by linarith
  exact mul_pos (mul_pos (div_pos (sub_pos.mpr lk) (pow_pos p 3))
    (actual_branch_positive lp zp r hr).1) (actual_branch_positive (lp.trans lk) zp r hr).1

theorem angular_weyl_horizon {lam k z : ℝ} (lp : 0<lam) (kp : 0<k) (zp : 0≤z):
    Tendsto (RealWeyl.wronskian (field lam z) (momentum lam z) (field k z) (momentum k z))
      (𝓝[>](1:ℝ)) (𝓝 0):=by
  unfold RealWeyl.wronskian
  rcases eq_or_lt_of_le zp with e|e
  · subst z
    have A:=static_master_tip lp
    have B:=static_master_tip kp
    simpa using (A.1.mul B.2).sub (A.2.mul B.1)
  · have A:=growth_master_tip lp e
    have B:=growth_master_tip kp e
    simpa using (A.1.mul B.2).sub (A.2.mul B.1)

theorem exact_angular_response_order {μ z : ℝ} (mp : 0<μ) (zp : 0≤z):
    StrictAntiOn (fun lam=>couplingRatio lam μ z) (Ioi 0):=by
  intro lam lp k kp lk
  have E:=physical_BF_trace lp zp mp
  have F:=physical_BF_trace kp zp mp
  have G:=RealWeyl.strict_endpoint_gap (angular_weyl_strict lp lk zp)
    (angular_weyl_horizon lp kp zp) (E.weyl_limit (RealWeyl.physical_log_limit mp) F)
  change couplingRatio k μ z<couplingRatio lam μ z
  rw [←ratio_matches_physical kp zp μ,←ratio_matches_physical lp zp μ]
  apply (div_lt_div_iff₀ (α_positive kp zp) (α_positive lp zp)).mpr
  linarith

theorem static_threshold_angular_order {μ : ℝ} (mp : 0<μ):
    StrictAntiOn (fun lam=>couplingRatio lam μ 0) (Ioi 0):=
  exact_angular_response_order mp le_rfl

theorem higher_harmonic_growth_implies_lower {lam k μ κ : ℝ}
    (lp : 0<lam) (lk : lam<k) (mp : 0<μ)
    (higher : ∃ z>0,κ*α k z=β k z μ):
    ∃! z : ℝ,0<z ∧ κ*α lam z=β lam z μ:=by
  have kp:=lp.trans lk
  obtain ⟨z,zp,h⟩:=higher
  have eq:couplingRatio k μ z=κ:=by
    rw [←ratio_matches_physical kp zp.le μ,div_eq_iff (α_positive kp zp.le).ne'];linarith
  have e:κ<couplingRatio k μ 0:=by
    rw [←eq]
    exact ratio_strictly_descending kp mp (show (0:ℝ)∈Ici 0 by simp) zp.le zp
  exact (one_positive_robin_growth_iff lp mp).mpr (e.trans (static_threshold_angular_order mp lp kp lk))

theorem lower_harmonic_grows_faster {lam k μ κ z t : ℝ}
    (lp : 0<lam) (lk : lam<k) (mp : 0<μ)
    (zp : 0<z) (tp : 0<t)
    (a : κ*α lam z=β lam z μ) (b : κ*α k t=β k t μ):
    t<z:=by
  have kp:=lp.trans lk
  have Az:couplingRatio lam μ z=κ:=by
    rw [←ratio_matches_physical lp zp.le μ,div_eq_iff (α_positive lp zp.le).ne'];linarith
  have Bt:couplingRatio k μ t=κ:=by
    rw [←ratio_matches_physical kp tp.le μ,div_eq_iff (α_positive kp tp.le).ne'];linarith
  have gt:κ<couplingRatio lam μ t:=by
    rw [←Bt]
    exact exact_angular_response_order mp tp.le lp kp lk
  by_contra! e
  have mono : AntitoneOn (couplingRatio lam μ) (Ici 0):=(ratio_strictly_descending lp mp).antitoneOn
  have h:=mono zp.le tp.le e
  linarith

#print axioms exact_angular_response_order
#print axioms higher_harmonic_growth_implies_lower
#print axioms lower_harmonic_grows_faster
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
