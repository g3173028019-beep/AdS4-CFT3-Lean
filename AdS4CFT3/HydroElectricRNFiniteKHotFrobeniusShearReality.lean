import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusShearQNM
import AdS4CFT3.HydroElectricRNFiniteKSchwarzReality
import Mathlib.Analysis.Calculus.Deriv.Star
/-!
# Reality of the genuine continued shear pole
Analytic continuation preserves Schwarz reflection because
on the causal open overlap the original real coefficient
ODE and horizon uniqueness imply reflection of the actual
source. The identity principle extends it to a symmetric
complex-ratio disk. The unique root there is consequently
fixed by conjugation, so its Laplace frequency is real and
strictly negative.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter Metric
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro

lemma shear_continued_causal_reflection {a K:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ}
    (S:s∈closedRight)
    (P:shearPhysicalP a K s∈shearJointDomain a ha hot)
    (Q:shearPhysicalP a K (conj s)∈shearJointDomain a ha hot):
    shearContinuedU a K ha hot (conj s)=conj (shearContinuedU a K ha hot s):=by
  obtain ⟨A,H,U,_⟩:=actual_shear_joint_regular ha hot P
  obtain ⟨B,G,V,_⟩:=actual_shear_joint_regular ha hot Q
  have S':conj s∈closedRight:=by
    change 0≤s.re at S
    change 0≤(conj s).re
    simpa using S
  have C:=regular_reflection A
  have E:=horizon_unique ha hot S' B C (by rw [G,H,map_one])
  have E0:=E (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  unfold shearContinuedU
  rw [←V,←U]
  exact E0

lemma complex_reflect_ball_zero {R:ℝ} {z:ℂ} (Z:z∈ball (0:ℂ) R):conj z∈ball (0:ℂ) R:=by
  simpa only [mem_ball,dist_zero_right,norm_conj] using Z

theorem actual_shear_scaled_reflection_disk {a:ℝ} (ha:0≤a) (hot:a<3) {R:ℝ} (R0:0<R):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∀z∈ball (0:ℂ) R,
      shearScaledU a ha hot K (conj z)=conj (shearScaledU a ha hot K z):=by
  filter_upwards [actual_shear_scaled_analytic_disk ha hot 0 R,
    shear_physical_disk_eventual ha hot (shearJointDomain_mem_nhds ha hot) 0 R,
    self_mem_nhdsWithin] with K A P Kp
  have KP:0<K:=Kp
  let F:=shearScaledU a ha hot K
  let G:=fun z=>conj (F (conj z))
  have FA:AnalyticOnNhd ℂ F (ball 0 R):=fun z Z=>A z (ball_subset_closedBall Z)
  have GD:DifferentiableOn ℂ G (ball 0 R):=by
    intro z Z
    have D:HasDerivAt F (deriv F (conj z)) (conj z):=
      (FA _ (complex_reflect_ball_zero Z)).differentiableAt.hasDerivAt
    have e:=D.conj_conj
    rw [conj_conj] at e
    exact e.differentiableAt.differentiableWithinAt
  have GA:=GD.analyticOnNhd isOpen_ball
  let t:ℂ:=(R/2:ℝ)
  have T:t∈ball (0:ℂ) R:=by
    dsimp [t];rw [mem_ball,dist_zero_right,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  have Tp:0<t.re:=by simp [t];positivity
  have B:∀ᶠ z in 𝓝 t,z∈ball (0:ℂ) R∧0<z.re:=by
    filter_upwards [isOpen_ball.mem_nhds T,
      (continuous_re.tendsto t).eventually (Ioi_mem_nhds Tp)] with z Z H
    exact ⟨Z,H⟩
  have EF:F=ᶠ[𝓝 t]G:=by
    filter_upwards [B] with z ⟨Z,Hz⟩
    have Zc:=complex_reflect_ball_zero Z
    let s:=z*(K:ℂ)
    have S:s∈closedRight:=by
      change 0≤s.re
      simp [s,mul_re]
      exact mul_nonneg Hz.le KP.le
    have P0:=P z (ball_subset_closedBall Z)
    have Pc:=P (conj z) (ball_subset_closedBall Zc)
    have Q:shearPhysicalP a K (conj s)∈shearJointDomain a ha hot:=by
      simpa only [s,map_mul,conj_ofReal] using Pc
    have H:=shear_continued_causal_reflection ha hot S P0 Q
    change shearContinuedU a K ha hot s/(K:ℂ)=
      conj (shearContinuedU a K ha hot (conj z*(K:ℂ))/(K:ℂ))
    rw [←show conj s=conj z*(K:ℂ) by simp [s],H]
    simp only [map_div₀,conj_conj,conj_ofReal]
  have EQ:=FA.eqOn_of_preconnected_of_eventuallyEq GA (convex_ball (0:ℂ) R).isPreconnected T EF
  intro z Z
  have E:=EQ (complex_reflect_ball_zero Z)
  simpa only [G,conj_conj] using E

lemma shear_QNM_ratio_conj_ball {a r:ℝ} {z:ℂ} (Z:z∈ball (shearQNMCenter a) r):
    conj z∈ball (shearQNMCenter a) r:=by
  rw [mem_ball,dist_eq_norm]
  have C:conj (shearQNMCenter a)=shearQNMCenter a:=by simp [shearQNMCenter]
  rw [←C,←map_sub,norm_conj]
  simpa only [mem_ball,dist_eq_norm] using Z

theorem actual_hot_shear_QNM_real_ratio {a r:ℝ} (ha:0≤a) (hot:a<3) (r0:0<r) (rh:r<shearD a):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∃ell∈ball (shearQNMCenter a) r,
      ell.im=0∧(ell*(K:ℂ)).re<0∧
      shearContinuedU a K ha hot (ell*(K:ℂ))=0∧
      meromorphicOrderAt (shearContinuedGreen a K ha hot) (ell*(K:ℂ))=(-1):=by
  let R:=shearD a+r+1
  have R0:0<R:=by dsimp [R];linarith [shearD_pos ha]
  filter_upwards [actual_hot_shear_QNM ha hot r0 rh,actual_shear_scaled_reflection_disk ha hot R0,
    self_mem_nhdsWithin] with K E Ref K0
  obtain ⟨ell,L,hn,PD,U0,Field,M,O,I⟩:=E
  have KP:0<K:=K0
  have D:‖ell-shearQNMCenter a‖<r:=by simpa only [mem_ball,dist_eq_norm] using L
  have C:‖shearQNMCenter a‖=shearD a:=by
    simp [shearQNMCenter,abs_of_pos (shearD_pos ha)]
  have E1:ell∈ball (0:ℂ) R:=by
    rw [mem_ball,dist_zero_right]
    have B:=norm_le_norm_add_norm_sub (shearQNMCenter a) ell
    rw [norm_sub_rev (shearQNMCenter a) ell,C] at B
    dsimp [R];linarith
  have Rf:=Ref ell E1
  unfold shearScaledU at Rf
  rw [U0,zero_div,map_zero] at Rf
  have UC:shearContinuedU a K ha hot (conj ell*(K:ℂ))=0:=
    (div_eq_zero_iff.mp Rf).resolve_right (ofReal_ne_zero.mpr KP.ne')
  have Q:=I _ (shear_QNM_ratio_conj_ball L) UC
  have Eim:=congrArg Complex.im Q
  rw [Complex.conj_im] at Eim
  exact ⟨ell,L,by linarith,hn,U0,O⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
