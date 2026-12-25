import AdS4CFT3.ThermalHairArealSourceTangent

/-!
# Finite Schur complement: the independent radial operator matches thermodynamics

The constant-entropy susceptibility is computed in two ways: from
the physical coupled neutral master equation with unit mixed drive,
and by eliminating the temperature variation in the full Gibbs
matrix at constant horizon area. They agree at every sufficiently
small nonzero ordered amplitude, not just in their critical residues.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

lemma qPhysical_control_chain {g γ b a t j : ℝ} {h : QControl→QControl} {p : ℝ→QControl}
    {F : QControl→ℝ} {θ : QControl}
    (D : DifferentiableAt ℝ (F ∘ h) θ) (X : qEOSReadouts g γ b (p a)=θ)
    (L : ∀ᶠ u : QControl in 𝓝 (p a), h (qEOSReadouts g γ b u)=u)
    (P : ContinuousAt p a) (T : HasDerivAt (qEOST g γ b ∘ p) t a)
    (J : HasDerivAt (qEOSJ g γ b ∘ p) j a) :
    deriv (F ∘ p) a=t*qGradS (F ∘ h) θ+j*qGradC (F ∘ h) θ := by
  have K : HasDerivAt (qEOSReadouts g γ b ∘ p) (t,j) a := T.prodMk J
  have V := D.hasFDerivAt.comp_hasDerivAt_of_eq a K X.symm
  have E : F ∘ p=ᶠ[𝓝 a] (F ∘ h) ∘ (qEOSReadouts g γ b ∘ p) :=
    (P.tendsto.eventually L).mono fun s Y=>(congrArg F Y).symm
  exact (V.congr_of_eventuallyEq E).deriv.trans (qGrad_apply _ _ _ _)

/-- The Schur identity holds before any limiting operation. In
particular the radial susceptibility is not identified with the
isothermal susceptibility, even though both respond to the same
boundary drive at the same initial saddle. -/
theorem actual_area_isothermal_schur {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, qOrderedST g γ a*(qIsothermalSusceptibility g γ a-qOrderedSusceptibility μ g γ a)=
        (qOrderedCross g γ a)^2 ∧
      qOrderedSusceptibility μ g γ a=qThermodynamicDet g γ a/qOrderedST g γ a := by
  let b:=qFixBase g γ
  have P:=(qFixedControls_tendsto g γ).eventually (qTh_chart_points g γ b)
  filter_upwards [actual_ordered_gibbs_negative_definite M G Y,actual_radial_area_source_jets M g γ,
    actual_radial_area_nonlinear_slope M G Y,actual_thermodynamic_response_positive G Y,
    qEOS_fixed_source_germ g γ,eventually_nhdsWithin_of_eventually_nhds P,self_mem_nhdsWithin] with a H V W K O S n
  let p:=qAreaControlPath g γ a
  let θ:QControl:=(qMatchedTemperature g γ a,0)
  have A : a≠0 := n
  obtain ⟨h,C,Z,I,L,ST,Sj,αT,αj,_⟩:=H
  change h θ=qEOSBase g γ a at Z
  have center : p a=qEOSBase g γ a := qAreaControl_center A g γ
  have X : qEOSReadouts g γ b (p a)=θ := center ▸ O.self_of_nhds
  obtain ⟨RD,α,U,_,_⟩:=qEOS_C1 (z:=qEOSBase g γ a) S
  rw [←Z] at α U
  rw [←center] at L RD
  have pp : DifferentiableAt ℝ p a := qAreaControl_diff A g γ
  have Tf : DifferentiableAt ℝ (qEOST g γ b) (p a) := RD.fst.differentiableAt one_ne_zero
  have Tj:=(Tf.comp a pp).hasDerivAt
  let u:=deriv (qEOST g γ b ∘ p) a; let v:=deriv (qEOSJ g γ b ∘ p) a
  have Jj : HasDerivAt (qEOSJ g γ b ∘ p) v a := V.2.1.differentiableAt.hasDerivAt
  have HS:=qPhysical_control_chain ((U.comp θ C).differentiableAt one_ne_zero) X L pp.continuousAt Tj Jj
  have HA:=qPhysical_control_chain ((α.comp θ C).differentiableAt one_ne_zero) X L pp.continuousAt Tj Jj
  have S₀:=V.2.2.deriv
  change deriv (qEOSS γ ∘ p) a=0 at S₀
  change qGradS (qEOSS γ ∘ h) θ=_ at ST
  change qGradC (qEOSS γ ∘ h) θ=_ at Sj
  change qGradS (qEOSA ∘ h) θ=_ at αT
  change qGradC (qEOSA ∘ h) θ=_ at αj
  rw [S₀,ST,Sj] at HS; rw [αT,αj] at HA
  have vp : 0<v := W.1
  have D : deriv (qEOSA ∘ p) a=qOrderedSusceptibility μ g γ a*v := (div_eq_iff vp.ne').mp W.2
  rw [D] at HA
  change 0=u*qOrderedST g γ a+v*qOrderedCross g γ a at HS
  change qOrderedSusceptibility μ g γ a*v=u*qOrderedCross g γ a+v*qIsothermalSusceptibility g γ a at HA
  have C₀ : v*(qOrderedST g γ a*(qIsothermalSusceptibility g γ a-qOrderedSusceptibility μ g γ a)-
      (qOrderedCross g γ a)^2)=0 := by linear_combination (qOrderedCross g γ a)*HS-(qOrderedST g γ a)*HA
  have eq:=sub_eq_zero.mp ((mul_eq_zero.mp C₀).resolve_left vp.ne')
  have tp : 0<qOrderedST g γ a := by simpa using K.2 1 0 (Or.inl one_ne_zero)
  refine ⟨eq,(eq_div_iff tp.ne').mpr ?_⟩
  unfold qThermodynamicDet; linarith only [eq]

/-- The canonical/area inequality is strict at finite amplitude,
because the independently measured entropy/order-parameter
cross derivative is nonzero near the transition. -/
theorem actual_isothermal_strictly_exceeds_area {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, qOrderedSusceptibility μ g γ a<qIsothermalSusceptibility g γ a := by
  have N:=(actual_ordered_cross_pole G Y).eventually (Iio_mem_nhds
    (div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos)) (qThermalSteep_positive G Y)))
  filter_upwards [actual_area_isothermal_schur M G Y,actual_thermodynamic_response_positive G Y,N] with a E P C
  have K : qOrderedCross g γ a≠0 := by
    intro Z; have n : a*qOrderedCross g γ a<0 := C; simp [Z] at n
  have T : 0<qOrderedST g γ a := by simpa using P.2 1 0 (Or.inl one_ne_zero)
  exact sub_pos.mp (pos_of_mul_pos_right (E.1 ▸ sq_pos_of_ne_zero K) T.le)

#print axioms actual_area_isothermal_schur
#print axioms actual_isothermal_strictly_exceeds_area
end
end AdS4CFT3.Scalar.Thermal
