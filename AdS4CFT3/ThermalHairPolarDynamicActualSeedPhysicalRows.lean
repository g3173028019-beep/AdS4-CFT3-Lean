import AdS4CFT3.ThermalHairPolarDynamicAdvancedProjectedPhysicalJets
import AdS4CFT3.ThermalHairPolarDynamicStaticPositiveGeometry
import AdS4CFT3.ThermalHairPolarDynamicNormalizedFrequencyCenter

/-!
# The actual normalized analytic seed supplies genuine complete physical field rows

Use the true archived SeedODE primitive, normal and
mixed/Hamiltonian rows on its actual geometric chart.
The sampled advanced variables are read directly from
the original seed at its clamped domain, not a new
incoming family. The physical KG background identity
fixes its metric mixing coefficient. The four projected
jet theorem and the true constraint derivative then
close all five stationary equations for positive
Laplace real part.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
open Set Filter Complex Frequency FiniteTransfer UVScale
open scoped Topology

theorem actual_seed_metric_mix_from_background {R γ:ℝ} {d s Z p b M:ℝ→ℝ}
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) γ)
    {r:ℝ} (hr:R<r) (dn:d r≠0) (sn:s r≠0):
    r^2*p r*(deriv d r/d r)-r^2*deriv p r-2*r*p r=r^2*(p r*Z r-d r*b r)/s r:=by
  have D:HasDerivAt d (d r*γ*r*(p r)^2) r:=by
    simpa [realLift,lapseJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.lapse r hr)
  have P:HasDerivAt p (d r*b r/s r-2*p r/r-Z r*p r/s r+γ*r*(p r)^3) r:=by
    simpa [realLift,scalarGradientJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow,
      ←Complex.ofReal_sub,←Complex.ofReal_add,←Complex.ofReal_div] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.gradient r hr)
  rw [D.deriv,P.deriv]
  field_simp [dn,sn,(G.radius.trans hr).ne'] <;> ring

theorem actual_closed_seed_complete_original_rows_on_slab
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g l:ℝ} {d s Z p b M τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b M)
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) g)
    (clock:∀r>R,HasDerivAt τ (1/s r) r) (gp:0≤g) (lp:0<l)
    {outer endR:ℝ} (metric:HorizonMetric R outer k d s) (rt:R<endR) (sub:endR≤outer)
    {C V z:ℂ} {P:Seed R endR}
    (zp:0≤z.re) (zn:z≠0)
    (S:SeedODE rt (restrictChart sub (canonicalSlab T metric)) d s k g l z C V P):
    let a:=fun r:ℝ=>advancedAt P (projIcc R endR rt.le r)
    let w:=fun r:ℝ=>stationary r (s r) z (Complex.exp (z*(τ r:ℂ))) (a r)
    ∀r∈Ioo R endR,
      HasDerivAt w (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) g l z (w r)) r ∧
      diagonal r (d r) (s r) (Z r) (p r) (b r) g l z (w r)=0 ∧
      offSlope r (d r) (s r) (Z r) (p r) g l z (w r)=
        sizeNormal (s r) z (Complex.exp (z*(τ r:ℂ))) (a r):=by
  let H:=restrictChart sub (canonicalSlab T metric)
  let a:=fun r:ℝ=>advancedAt P (projIcc R endR rt.le r)
  let h:=fun r:ℝ=>Complex.exp (z*(τ r:ℂ))
  let w:=fun r:ℝ=>stationary r (s r) z (h r) (a r)
  have coeff(t:ℝ)(et:t∈Ioo R endR):
      let x:Domain R endR:=⟨t,Ioo_subset_Icc_self et⟩
      H.radius x=(t:ℂ)∧H.invRadius x=(t:ℂ)⁻¹∧H.lapse x=(d t:ℂ)∧
      H.speed x=(s t:ℂ)∧H.redshift x=(Z t:ℂ)∧H.profile x=(p t:ℂ)∧
      H.potentialSlope x=(b t:ℂ)∧H.mass x=(M t:ℂ)∧
      H.metricMix x=(t:ℂ)^2*((p t:ℂ)*(Z t:ℂ)-(d t:ℂ)*(b t:ℂ))/(s t:ℂ):=by
    let x:Domain R endR:=⟨t,Ioo_subset_Icc_self et⟩
    obtain ⟨R0,I,D,F,Z0,P0,B0,M0,J0⟩:=true_exterior_coefficients T metric (restrictPoint sub x) et.1
    have red:=real_redshift_from_constraint_geometry G et.1 (T.lapse t et.1).ne'
    have Z1:H.redshift x=(Z t:ℂ):=by
      change H.redshift x=(Z t:ℂ)
      rw [show H.redshift x=((deriv s t+s t*(deriv d t/d t):ℝ):ℂ) from Z0,←red]
    have mix:=actual_seed_metric_mix_from_background G et.1 (T.lapse t et.1).ne' (T.speed t et.1).ne'
    have J1:H.metricMix x=(t:ℂ)^2*((p t:ℂ)*(Z t:ℂ)-(d t:ℂ)*(b t:ℂ))/(s t:ℂ):=by
      change H.metricMix x=_
      rw [show H.metricMix x=((t^2*p t*(deriv d t/d t)-t^2*deriv p t-2*t*p t:ℝ):ℂ) from J0,mix]
      push_cast <;> rfl
    exact ⟨R0,I,D,F,Z1,P0,B0,M0,J1⟩
  have Aeq(t:ℝ)(et:t∈Ioo R endR):
      a t=advancedAt P ⟨t,Ioo_subset_Icc_self et⟩:=by
    simp only [a,projIcc_of_mem _ (Ioo_subset_Icc_self et)]
  have rows(t:ℝ)(et:t∈Ioo R endR):
      advancedMixedResidual t (d t) (s t) (Z t) (p t) g l z (a t)=0∧
      advancedHamiltonianResidual t (d t) (s t) (Z t) (p t) (b t) g l z (a t)=0:=by
    let x:Domain R endR:=⟨t,Ioo_subset_Icc_self et⟩
    obtain ⟨_,I,D,F,Z0,P0,B0,_,_⟩:=coeff t et
    rw [Aeq t et]
    exact evaluated_seed_advanced_rows S x I D F Z0 P0 B0 (Complex.ofReal_ne_zero.mpr (T.radius.trans et.1).ne')
  have constr(t:ℝ)(et:t∈Ioo R endR):
      diagonal t (d t) (s t) (Z t) (p t) (b t) g l z (w t)=0:=
    advanced_center_original_constraint (Complex.ofReal_ne_zero.mpr (T.radius.trans et.1).ne')
      (Complex.ofReal_ne_zero.mpr (T.speed t et.1).ne') zn (d t) (Z t) (p t) (b t) g l (h t) (a t)
      (rows t et).1 (rows t et).2
  obtain ⟨_,Zpos,ellpos⟩:=true_exterior_enthalpy_redshift_positive T G
  change ∀ r∈ Ioo R endR,HasDerivAt w (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) g l z (w r)) r ∧
    diagonal r (d r) (s r) (Z r) (p r) (b r) g l z (w r)=0 ∧
      offSlope r (d r) (s r) (Z r) (p r) g l z (w r)=sizeNormal (s r) z (h r) (a r)
  intro r er
  let x:Domain R endR:=⟨r,Ioo_subset_Icc_self er⟩
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (T.radius.trans er.1).ne'
  have sn:(s r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (T.speed r er.1).ne'
  obtain ⟨R0,_,D,F,Z0,P0,B0,M0,J0⟩:=coeff r er
  have cj:HasDerivAt (fun t=>(a t).size) (a r).volumeJet r:=S.areaPrimitive.2 r er
  have vj:HasDerivAt (fun t=>(a t).matter) (a r).normal r:=S.scalarPrimitive.2 r er
  obtain ⟨dv,dvj,J⟩:=S.kleinGordon.exterior r er
  obtain ⟨dy,dyj,Y⟩:=S.longitudinalShift.exterior r er
  change (r:ℂ)^2*(s r:ℂ)*dv+(2*(r:ℂ)*(s r:ℂ)+(r:ℂ)^2*((deriv s r:ℝ):ℂ)+z*(2*((r:ℂ)^2)))*P.scalarNormal x=
    (H.lapse x*(l+H.radius x^2*H.mass x)+4*g*H.radius x^2*H.speed x*H.profile x^2-2*z*H.radius x)*P.scalar x-H.metricMix x*P.metric x at J
  change (s r:ℂ)*dy+(2*((deriv s r:ℝ):ℂ)+(s r:ℂ)*((deriv d r:ℝ):ℂ)/(d r:ℂ)+z*2)*P.shift x=
    -2*P.areaNormal x-4*g*H.profile x*P.scalar x at Y
  rw [D,F,P0,M0,R0,J0] at J
  rw [P0] at Y
  have Y':(s r:ℂ)*dy+(2*((deriv s r:ℝ):ℂ)+(s r:ℂ)*(((deriv d r:ℝ):ℂ)/(d r:ℂ))+2*z)*(a r).shift=
        -2*(a r).volumeJet-4*g*(p r:ℂ)*(a r).matter:=by
    rw [Aeq r er];dsimp [advancedAt];linear_combination (norm:=ring) Y
  have J':(r:ℂ)^2*(s r:ℂ)*dv+(2*(r:ℂ)*(s r:ℂ)+(r:ℂ)^2*((deriv s r:ℝ):ℂ)+2*z*(r:ℂ)^2)*(a r).normal=
      ((d r:ℂ)*(l+(r:ℂ)^2*(M r:ℂ))+4*g*(r:ℂ)^2*(s r:ℂ)*(p r:ℂ)^2-2*z*r)*(a r).matter-
      (r:ℂ)^2*((p r:ℂ)*(Z r:ℂ)-(d r:ℂ)*(b r:ℂ))/(s r:ℂ)*(a r).lapse:=by
    rw [Aeq r er];dsimp [advancedAt];linear_combination (norm:=ring) J
  have sj:HasDerivAt s (Z r-g*r*(p r)^2*s r) r:=by
    simpa [realLift,speedJet,Function.comp_def,←Complex.ofReal_mul,←Complex.ofReal_pow,←Complex.ofReal_sub] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (G.speed r er.1)
  have sj' := sj.differentiableAt.hasDerivAt.ofReal_comp
  have hj:HasDerivAt h (z/(s r:ℂ)*h r) r:=by
    apply (((clock r er.1).ofReal_comp.const_mul z).cexp).congr_deriv
    push_cast
    dsimp [h]
    ring
  have red:(Z r:ℂ)=((deriv s r:ℝ):ℂ)+(s r:ℂ)*(((deriv d r:ℝ):ℂ)/(d r:ℂ)):=by
    exact_mod_cast real_redshift_from_constraint_geometry G er.1 (T.lapse r er.1).ne'
  have Q:=physical_advanced_projected_jets (a:=a) rn sn zn sj' hj red
    cj vj dyj dvj Y' J' (rows r er).1
  have cst:∀ᶠ t:ℝ in 𝓝 r,diagonal t (d t) (s t) (Z t) (p t) (b t) g l z (w t)=0:=by
    filter_upwards [Ioo_mem_nhds er.1 er.2] with t et using constr t et
  have gap0:=projected_constraint_gap_closed_frequency (p:=p r) (T.radius.trans er.1) (T.lapse r er.1) (T.speed r er.1)
    (Zpos r er.1) lp gp (ellpos l lp r er.1) zp zn
  have gap:diagonalCovector r (d r) (s r) (Z r) (p r) (b r) g l z 0+
      diagonalCovector r (d r) (s r) (Z r) (p r) (b r) g l z 1≠0:=by
    intro e
    change 0<(diagonalCovector r (d r) (s r) (Z r) (p r) 0 g l z 0+
      diagonalCovector r (d r) (s r) (Z r) (p r) 0 g l z 1).re at gap0
    have E:(diagonalCovector r (d r) (s r) (Z r) (p r) 0 g l z 0+
      diagonalCovector r (d r) (s r) (Z r) (p r) 0 g l z 1)=0:=e
    rw [E,Complex.zero_re] at gap0
    exact lt_irrefl _ gap0
  have M:=advanced_mixed_residual_lift rn sn zn (d r) (Z r) (p r) g l (h r) (a r)
  rw [(rows r er).1,mul_zero] at M
  have off:offSlope r (d r) (s r) (Z r) (p r) g l z (w r)=
      sizeNormal (s r) z (h r) (a r):=sub_eq_zero.mp M
  exact ⟨all_five_from_actual_projected G zn er.1 cst gap Q,constr r er,off⟩

theorem actual_closed_frequency_seed_complete_original_rows
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g l:ℝ} {d s Z p b M τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b M)
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) g)
    (clock:∀r>R,HasDerivAt τ (1/s r) r) (gp:0≤g) (lp:0<l)
    {C V z z₀:ℂ} (K:NormalizedFrequencyCenterGerm (Z:=Z) (τ:=τ) T g l C V z₀)
    (zp:0≤z.re) (zn:z≠0)
    (S:SeedODE K.tipOrdinary (restrictChart K.tipContained (canonicalSlab T K.metric)) d s k g l z C V (K.seeds z)):
    let P:=K.seeds z
    let a:=fun r:ℝ=>advancedAt P (projIcc R K.tipSlab K.tipOrdinary.le r)
    let w:=fun r:ℝ=>stationary r (s r) z (Complex.exp (z*(τ r:ℂ))) (a r)
    ∀r∈Ioo R K.tipSlab,
      HasDerivAt w (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) g l z (w r)) r ∧
      diagonal r (d r) (s r) (Z r) (p r) (b r) g l z (w r)=0 ∧
      offSlope r (d r) (s r) (Z r) (p r) g l z (w r)=
        sizeNormal (s r) z (Complex.exp (z*(τ r:ℂ))) (a r):=by
  exact actual_closed_seed_complete_original_rows_on_slab T G clock gp lp K.metric K.tipOrdinary K.tipContained zp zn S

theorem actual_frequency_seed_complete_original_rows
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g l:ℝ} {d s Z p b M τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b M)
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) g)
    (clock:∀r>R,HasDerivAt τ (1/s r) r) (gp:0≤g) (lp:0<l)
    {C V z z₀:ℂ} (K:NormalizedFrequencyCenterGerm (Z:=Z) (τ:=τ) T g l C V z₀)
    (zp:0<z.re)
    (S:SeedODE K.tipOrdinary (restrictChart K.tipContained (canonicalSlab T K.metric)) d s k g l z C V (K.seeds z)):
    let P:=K.seeds z
    let a:=fun r:ℝ=>advancedAt P (projIcc R K.tipSlab K.tipOrdinary.le r)
    let w:=fun r:ℝ=>stationary r (s r) z (Complex.exp (z*(τ r:ℂ))) (a r)
    ∀r∈Ioo R K.tipSlab,
      HasDerivAt w (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) g l z (w r)) r ∧
      diagonal r (d r) (s r) (Z r) (p r) (b r) g l z (w r)=0:=by
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact lt_irrefl _ zp
  have H:=actual_closed_frequency_seed_complete_original_rows T G clock gp lp K zp.le zn S
  dsimp only at H ⊢
  intro r hr
  exact ⟨(H r hr).1,(H r hr).2.1⟩


theorem actual_seed_complete_original_rows
    {R k d₀ p₀ p₁ l₀ B₀ U₀ g l:ℝ} {d s Z p b M τ:ℝ→ℝ}
    (T:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ d s p b M)
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z)
      (realLift p) (realLift b) (realLift M) g)
    (clock:∀r>R,HasDerivAt τ (1/s r) r) (gp:0≤g) (lp:0<l)
    {C V z:ℂ} (K:NormalizedStaticCenterGerm (Z:=Z) (τ:=τ) T g l C V)
    (zp:0<z.re)
    (S:SeedODE K.tipOrdinary (restrictChart K.tipContained (canonicalSlab T K.metric)) d s k g l z C V (K.seeds z)):
    let P:=K.seeds z
    let a:=fun r:ℝ=>advancedAt P (projIcc R K.tipSlab K.tipOrdinary.le r)
    let w:=fun r:ℝ=>stationary r (s r) z (Complex.exp (z*(τ r:ℂ))) (a r)
    ∀r∈Ioo R K.tipSlab,
      HasDerivAt w (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) g l z (w r)) r ∧
      diagonal r (d r) (s r) (Z r) (p r) (b r) g l z (w r)=0:=by
  exact actual_frequency_seed_complete_original_rows T G clock gp lp K.asFrequency zp S

#print axioms actual_closed_seed_complete_original_rows_on_slab
#print axioms actual_closed_frequency_seed_complete_original_rows
#print axioms actual_frequency_seed_complete_original_rows
#print axioms actual_seed_complete_original_rows
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.StaticFrequency
