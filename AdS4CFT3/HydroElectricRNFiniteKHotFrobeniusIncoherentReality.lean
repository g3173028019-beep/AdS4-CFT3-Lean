import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusIncoherentQNM
import AdS4CFT3.HydroElectricRNFiniteKSchwarzReality
import AdS4CFT3.HydroElectricRNComplexReflectionDisk
/-!
# Reality of the actual incoherent diffusion pole
The original real-coefficient optical master is unit-source
normalized. Its causal Schwarz reflection, obtained from
true Dirichlet uniqueness, analytically extends across the
common crossing disk. The true negative polar determinant
and its unique small negative ratio root are thus reflected;
that root is purely real in Laplace frequency.
-/
noncomputable section
set_option maxHeartbeats 155000
open Real Complex Set Filter Metric
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotPhotonHydro HotDarboux

lemma photon_continued_causal_eq {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) {s:ℂ}
    (S:0 ≤ s.re) (P:photonContinuedP a K s∈photonJointDomain a ha.le hot):
    photonContinuedG a K ha.le hot s=
      AdS4CFT3.Planar.Hydro.FiniteKStability.response (K:=K) (c:=rootM a K) ha.le hot S:=by
  obtain ⟨R,U,C⟩:=actual_photon_joint_regular ha.le hot P
  have E:=physical_response ha.le hot K0 (roots ha.le K0.le).2 S _ _ R
  have C':canonical s (photonJointY a ha.le hot (photonContinuedP a K s))
      (photonJointD a ha.le hot (photonContinuedP a K s))=photonContinuedG a K ha.le hot s:=C
  rw [U,one_mul,C'] at E
  exact E

lemma photon_continued_causal_reflection {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) {s:ℂ}
    (S:0 ≤ s.re) (P:photonContinuedP a K s∈photonJointDomain a ha.le hot)
    (Q:photonContinuedP a K (conj s)∈photonJointDomain a ha.le hot):
    photonContinuedG a K ha.le hot (conj s)=conj (photonContinuedG a K ha.le hot s):=by
  have S':0≤(conj s).re:=by simpa using S
  rw [photon_continued_causal_eq ha hot K0 S' Q,photon_continued_causal_eq ha hot K0 S P]
  exact named_reality ha.le hot K0 (roots ha.le K0.le).2 S

theorem actual_incoherent_source_reflection_disk {a:ℝ} (ha:0<a) (hot:a<3) {R:ℝ} (R0:0<R):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∀ell∈ball (0:ℂ) R,
      incoherentRobinSource a K ha.le hot (conj ell*(K:ℂ))=
        conj (incoherentRobinSource a K ha.le hot (ell*(K:ℂ))):=by
  filter_upwards [photon_physical_disk_eventual ha.le (photon_joint_domain_mem_nhds ha.le hot) 0 R,
    self_mem_nhdsWithin] with K P KP
  have K0:0<K:=KP
  let F:=fun ell=>photonContinuedG a K ha.le hot (ell*(K:ℂ))
  have A:AnalyticOnNhd ℂ F (ball (0:ℂ) R):=by
    intro z Z
    have G:AnalyticAt ℂ (photonContinuedG a K ha.le hot) (z*(K:ℂ)):=
      photon_joint_green_analytic ha.le hot (P z (ball_subset_closedBall Z))
    exact G.comp (f:=fun z:ℂ=>z*(K:ℂ)) (analyticAt_id.mul analyticAt_const)
  have Ref:∀z∈ball (0:ℂ) R,0<z.re→F (conj z)=conj (F z):=by
    intro z Z H
    have Zc:conj z∈ball (0:ℂ) R:=by
      simpa only [mem_ball,dist_zero_right,norm_conj] using Z
    let s:ℂ:=z*(K:ℂ)
    have S:0 ≤ s.re:=by
      simp [s,mul_re]
      exact mul_nonneg H.le K0.le
    have Q:photonContinuedP a K (conj s)∈photonJointDomain a ha.le hot:=by
      simpa only [s,map_mul,conj_ofReal] using P (conj z) (ball_subset_closedBall Zc)
    have T:=photon_continued_causal_reflection ha hot K0 S (P z (ball_subset_closedBall Z)) Q
    simpa only [F,s,map_mul,conj_ofReal] using T
  have E:=analytic_reflection_crossing_disk R0 A Ref
  intro ell L
  unfold incoherentRobinSource
  simp only [map_sub,map_mul,map_div₀,map_pow,conj_ofReal,map_ofNat]
  rw [show photonContinuedG a K ha.le hot (conj ell*(K:ℂ))=
    conj (photonContinuedG a K ha.le hot (ell*(K:ℂ))) from E ell L]

theorem actual_incoherent_QNM_real_ratio {a r:ℝ} (ha:0<a) (hot:a<3) (r0:0<r) (rh:r < incoherentD a):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∃ell∈ball (incoherentQNMCenter a) r,ell.im=0∧
      let s:=ell*(K:ℂ)
      s.re<0∧incoherentRobinSource a K ha.le hot s=0∧
      meromorphicOrderAt (incoherentContinuedPolar a K ha.le hot) s=(-1):=by
  let R:=incoherentD a+r+1
  have R0:0<R:=by dsimp [R];linarith [incoherentD_pos ha hot]
  filter_upwards [actual_hot_incoherent_QNM ha hot r0 rh,
    actual_incoherent_source_reflection_disk ha hot R0] with K E Ref
  obtain ⟨ell,L,H,Z,_,_,O,I⟩:=E
  have D:‖ell-incoherentQNMCenter a‖<r:=by simpa only [mem_ball,dist_eq_norm] using L
  have C:‖incoherentQNMCenter a‖=incoherentD a:=by simp [incoherentQNMCenter,abs_of_pos (incoherentD_pos ha hot)]
  have B:ell∈ball (0:ℂ) R:=by
    rw [mem_ball,dist_zero_right]
    have T:=norm_le_norm_add_norm_sub (incoherentQNMCenter a) ell
    rw [norm_sub_rev (incoherentQNMCenter a) ell,C] at T
    dsimp [R];linarith
  have Rc:=Ref ell B
  rw [Z,map_zero] at Rc
  have E':conj ell∈ball (incoherentQNMCenter a) r:=by
    rw [mem_ball,dist_eq_norm]
    have X:conj (incoherentQNMCenter a)=incoherentQNMCenter a:=by simp [incoherentQNMCenter]
    rw [←X,←map_sub,norm_conj]
    exact D
  have T:=congrArg Complex.im (I (conj ell) E' Rc)
  rw [Complex.conj_im] at T
  exact ⟨ell,L,by linarith,H,Z,O⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
