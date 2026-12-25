import AdS4CFT3.TwistedABJMActualAdditiveDensityHandlePressure
/-! # Conditional realization of the true selected-handle pressure from fixed labels

At fixed physical angles and level, suppose actual microscopic
log candidates have strict signs, compact clearance, true finite
radial-shell population O(√N), spacing s≳N^(-1/2), and their
actual additive Bethe integer residual is O(N^(-5/2)) with the
explicit Newton constants verified. Then the additive solver
constructs an original active Weyl vacuum at each specified
label. Its full actual handle pressure differs from the original
candidate by o(N√N), hence any independently established
candidate pressure limit is realized by the genuine selected
vacuum. No inverse or actual root is assumed. This does not
prove the residual estimate for the continuum ansatz, and does
not assert signed all-sector dominance.
-/
noncomputable section
open scoped Classical Topology NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Metric Set Filter
variable {k:ℕ}

theorem actual_additive_fixed_label_pressure_family(hk:0<k)
    (η:ℂ)(θ:Fin 4→ℝ)(l:(N:ℕ)→CoeffPoint N)(n:(N:ℕ)→CoeffIndex N→ℤ)
    (B s:ℕ→ℝ){Bstar s0 σ d H E C:ℝ}
    (B0:0≤Bstar)(s0p:0<s0)(σ0:0<σ)(d0:0<d)(d38:d≤3/8)
    (H0:0≤H)(H16:H≤1/16)(E0:0≤E)
    (qCh:16*H≤d)(qWh:16*H≤s0)
    (Bp:∀N,0<N→0≤B N∧B N≤Bstar*Real.sqrt N)
    (sp:∀N,0<s N)(s1:∀N,0<N→s N≤1)(sRate:∀N,0<N→s0≤s N*Real.sqrt N)
    (P:∀N,0<N→actualCompactRadialClearance (actualPhysicalAngleFugacity θ) (l N)
      (d+8*actualAdditiveDensityRadius N H))
    (L:∀N,∀i j:Fin N,i≠j→s N≤|((l N) (.inl i)).re-((l N) (.inl j)).re|)
    (R:∀N,∀i j:Fin N,i≠j→s N≤|((l N) (.inr i)).re-((l N) (.inr j)).re|)
    (Count:∀N,0<N→actualRadialRowShellPopulationBound (l N) (B N))
    (Strip:∀N,0<N→∀w∈closedBall (l N) (actualAdditiveDensityRadius N H),actualPrincipalCartanStrip θ w)
    (Sig:∀N,0<N→∀i j,actualFourSinOrientedMargin (actualPhysicalAngleFugacity θ)
      (actualLogChartRatio (l N) (.inl i) (.inr j)) σ)
    (Err:∀N,0<N→‖actualPrincipalAdditiveResidual k η θ (n N) (l N)‖≤actualAdditiveDensityResidual N E)
    {c:ℝ≥0}(c1:c<1)
    (Q:actualUniformAdmittanceInverseFactor k Bstar σ*(2*actualShellChangeSumBudget Bstar 1 d)*H≤(c:ℝ))
    (D:actualUniformAdmittanceInverseFactor k Bstar σ*E≤(1-(c:ℝ))*H)
    (Pressure:Tendsto (fun N:ℕ=>actualPrincipalHandleLog k η θ (l N)/((N:ℝ)*Real.sqrt N)) atTop (𝓝 C)):
    ∃w:(N:ℕ)→CoeffPoint N,
      (∀N,0<N→ActiveOriginalVacuum k (Complex.exp η) (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint (w N))∧
        actualPrincipalIntegerLabel k η θ (w N) (n N)∧
        ‖w N-l N‖≤actualAdditiveDensityRadius N H)∧
      Tendsto (fun N:ℕ=>actualPrincipalHandleLog k η θ (w N)/((N:ℝ)*Real.sqrt N)) atTop (𝓝 C):=by
  let a:=actualUniformAdmittanceInverseFactor k Bstar σ
  let b:=2*actualShellChangeSumBudget Bstar 1 d
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  have a0:0≤a:=by unfold a actualUniformAdmittanceInverseFactor actualShellAdmittanceSumBudget;positivity
  have Ex(N:ℕ):∃w:CoeffPoint N,0<N→
      ActiveOriginalVacuum k (Complex.exp η) (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w)∧
      actualPrincipalIntegerLabel k η θ w (n N)∧
      ‖w-l N‖≤actualAdditiveDensityRadius N H∧
      |actualPrincipalHandleLog k η θ w-actualPrincipalHandleLog k η θ (l N)|≤
        actualAdditiveHandleCorrectionBudget N (actualAdditiveDensityRadius N H) d (s N) (actualAdditiveDensityResidual N E) c:=by
    by_cases hN:0<N
    · let h:=actualAdditiveDensityRadius N H
      let ε:=actualAdditiveDensityResidual N E
      let A:=actualPrincipalAdditiveInverseConstant N k (B N) σ
      let T:=2*actualShellChangeSumBudget (B N) h d
      let r:=Real.sqrt (N:ℝ)
      have N0:0<(N:ℝ):=by exact_mod_cast hN
      have N1:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by omega)
      have r0:0<r:=Real.sqrt_pos_of_pos N0
      have h0:0≤h:=by unfold h actualAdditiveDensityRadius;positivity
      have h16:h≤1/16:=(actual_additive_density_radius_bound hN H0).trans H16
      have ε0:0≤ε:=by unfold ε actualAdditiveDensityResidual;positivity
      have T0:0≤T:=by
        have B_N:0≤B N:=(Bp N hN).1
        unfold T actualShellChangeSumBudget;positivity
      have AB:A≤a*(N:ℝ):=actual_principal_additive_inverse_density_bound hN k B0 (Bp N hN).1 σ0 (Bp N hN).2
      have TB:T≤b*h*r:=by
        calc
          _≤2*(h*actualShellChangeSumBudget Bstar 1 d*r):=mul_le_mul_of_nonneg_left
            (actual_shell_change_population_scale d0 h0 (Bp N hN).2) (by norm_num)
          _=_:=by unfold b r;ring
      have Q':A*T≤(c:ℝ):=by
        calc
          _≤(a*(N:ℝ))*(b*h*r):=mul_le_mul AB TB T0 (mul_nonneg a0 N0.le)
          _=a*b*H:=by
            change (a*(N:ℝ))*(b*(H/((N:ℝ)*r))*r)=_
            field_simp [N0.ne',r0.ne'] <;>ring
          _≤_:=Q
      have D':A*ε≤(1-(c:ℝ))*h:=by
        calc
          _≤a*(N:ℝ)*ε:=mul_le_mul_of_nonneg_right AB ε0
          _=a*E/((N:ℝ)*r):=by
            change a*(N:ℝ)*(E/((N:ℝ)^2*r))=_
            field_simp [N0.ne',r0.ne'] <;>ring
          _≤((1-(c:ℝ))*H)/((N:ℝ)*r):=div_le_div_of_nonneg_right D (mul_nonneg N0.le r0.le)
          _=_:=by unfold h actualAdditiveDensityRadius r;ring
      have qC':8*h/d≤1/2:=by
        rw [div_le_iff₀ d0]
        linarith [actual_additive_density_radius_bound hN H0]
      have qW':8*h/(s N)≤1/2:=by
        have L':s0/r≤s N:=(div_le_iff₀ r0).mpr (sRate N hN)
        have M:h≤H/r:=by
          change H/((N:ℝ)*r)≤H/r
          exact div_le_div_of_nonneg_left H0 r0 (by simpa using mul_le_mul_of_nonneg_right N1 r0.le)
        have G:8*h≤s N/2:=by
          calc
            _≤8*(H/r):=mul_le_mul_of_nonneg_left M (by norm_num)
            _≤(s0/2)/r:=by
              rw [←mul_div_assoc]
              exact div_le_div_of_nonneg_right (by linarith [qWh]) r0.le
            _=(s0/r)/2:=by ring
            _≤s N/2:=div_le_div_of_nonneg_right L' (by norm_num)
        exact (div_le_iff₀ (sp N)).mpr (by linarith)
      obtain ⟨w,hw,V,Lw,Dist,Log⟩:=actual_principal_additive_candidate_handle hk η θ (n N) (l N)
        h0 h16 d0 d38 (sp N) (s1 N hN) (Bp N hN).1 σ0 ε0 (P N hN) (L N) (R N)
        qC' qW' (Count N hN) (Strip N hN) (Sig N hN) (Err N hN) c1 Q' D'
      exact ⟨w,fun _=>⟨V,Lw,by rwa [←dist_eq_norm],Log⟩⟩
    · exact ⟨l N,fun h=>False.elim (hN h)⟩
  choose w W using Ex
  refine ⟨w,fun N hN=>⟨(W N hN).1,(W N hN).2.1,(W N hN).2.2.1⟩,?_⟩
  have L:=actual_additive_density_handle_budget_subleading d0 s0p H0 E0 s sp sRate c1
  have Abs:Tendsto (fun N:ℕ=>|actualPrincipalHandleLog k η θ (w N)-actualPrincipalHandleLog k η θ (l N)|/
      ((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
    apply squeeze_zero' (.of_forall fun _=>div_nonneg (abs_nonneg _) (by positivity)) _ L
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    exact div_le_div_of_nonneg_right (W N hN).2.2.2 (by positivity)
  have Diff:Tendsto (fun N:ℕ=>actualPrincipalHandleLog k η θ (w N)/((N:ℝ)*Real.sqrt N)-
      actualPrincipalHandleLog k η θ (l N)/((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    convert Abs using 1
    funext N
    rw [Real.norm_eq_abs,←sub_div,abs_div,abs_of_nonneg (show 0≤(N:ℝ)*Real.sqrt N by positivity)]
  have Sum:=Diff.add Pressure
  simpa only [sub_add_cancel,zero_add] using Sum

#print axioms actual_additive_fixed_label_pressure_family
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
