import AdS4CFT3.DiskQESAngularScaledSlopeClosedLimit
import AdS4CFT3.DiskQESAngularExactFiniteGalerkinExistence

/-!
# A uniform Galerkin slope-ball premise is much stronger than density
If a dense family of finite-dimensional physical trial
spaces shared a fixed positive radius on which EVERY
trial had scaled physical slope ≤1, the AE closed-bound
argument would force the same bound for the entire
open physical energy ball. Homogeneity would further
give a global physical L²-to-essential-scaled-slope
bound. This is not a consequence of the Galerkin
density theorem. The physically relevant missing
a priori estimate concerns the actual stationary
solutions, not all trial vectors in dense balls.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_uniform_galerkin_slope_ball_transfers_to_full_ball {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (W : ℕ→Submodule ℝ (periodicPhysicalClosure H P))
    (D : Dense (⋃n:ℕ,(W n:Set (periodicPhysicalClosure H P))))
    {r : ℝ} (B : ∀n,PhysicalGalerkinScaledSlopeBall H P (W n) r)
    (u : periodicPhysicalClosure H P) (U : ‖u‖<r):
    ∀ᵐx ∂diskMeasure,x.1^2*((u.1 0 x)^2+(u.1 1 x)^2)≤1 := by
  obtain ⟨v,V,L⟩:=mem_closure_iff_seq_limit.mp (D u)
  have C:Tendsto (fun n=>‖v n‖) atTop (𝓝 ‖u‖):=L.norm
  have B0:∀ᶠn in atTop,‖v n‖<r:=C.eventually (gt_mem_nhds U)
  obtain ⟨N,N0⟩:=eventually_atTop.mp B0
  have L0:Tendsto (fun n=>(v (n+N)).1) atTop (𝓝 u.1):=
    continuous_subtype_val.continuousAt.tendsto.comp (L.comp (tendsto_add_atTop_nat N))
  apply actual_scaled_slope_bound_strong_limit L0
  intro n
  obtain ⟨k,K⟩:=mem_iUnion.mp (V (n+N))
  let w:W k:=⟨v (n+N),K⟩
  have W:‖w‖≤r:=(N0 (n+N) (by omega)).le
  exact B k w W

theorem actual_uniform_galerkin_slope_ball_implies_global_scaled_slope_bound {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h)
    (W : ℕ→Submodule ℝ (periodicPhysicalClosure H P))
    (D : Dense (⋃n:ℕ,(W n:Set (periodicPhysicalClosure H P))))
    {r : ℝ} (R : 0<r) (B : ∀n,PhysicalGalerkinScaledSlopeBall H P (W n) r)
    (u : periodicPhysicalClosure H P):
    ∀ᵐx ∂diskMeasure,x.1^2*((u.1 0 x)^2+(u.1 1 x)^2)≤4*‖u‖^2/r^2 := by
  by_cases U:u=0
  · subst u
    filter_upwards [Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=diskMeasure)] with x Z
    change x.1^2*(((0:DiskGradientL2) x)^2+((0:DiskGradientL2) x)^2)≤4*‖(0:periodicPhysicalClosure H P)‖^2/r^2
    change (0:DiskGradientL2) x=0 at Z
    rw [Z,norm_zero]
    norm_num
  · let c:=r/(2*‖u‖)
    have N:0<‖u‖:=norm_pos_iff.mpr U
    have C:0<c:=div_pos R (mul_pos (by norm_num) N)
    have E:‖c • u‖<r:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos C]
      have J:c*‖u‖=r/2:=by unfold c;field_simp [N.ne']
      rw [J]
      linarith only [R]
    have A:=actual_uniform_galerkin_slope_ball_transfers_to_full_ball H P W D B (c • u) E
    filter_upwards [A,Lp.coeFn_smul c (u.1 0),Lp.coeFn_smul c (u.1 1)] with x A0 B0 C0
    change x.1^2*(((c • u.1 0:DiskGradientL2) x)^2+((c • u.1 1:DiskGradientL2) x)^2)≤1 at A0
    rw [B0,C0,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_pow,mul_pow] at A0
    let a:=x.1^2*((u.1 0 x)^2+(u.1 1 x)^2)
    have K:c^2*a≤1:=by unfold a;nlinarith only [A0]
    have P:a≤1/c^2:=(le_div_iff₀ (sq_pos_of_pos C)).mpr (by nlinarith only [K])
    change a≤_
    convert P using 1
    unfold c
    field_simp [N.ne',R.ne'] <;> norm_num

#print axioms actual_uniform_galerkin_slope_ball_transfers_to_full_ball
#print axioms actual_uniform_galerkin_slope_ball_implies_global_scaled_slope_bound
end AdS4CFT3.DiskQES.Angular
