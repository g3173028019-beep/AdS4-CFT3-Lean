import AdS4CFT3.ThermalQuotientMassCounterterm

/-! A finite gravitational mass functional on the full exterior in the
zero-mode counterterm scheme. The local subtraction is a scalar value
squared times a fixed function of depth, never a subtraction using a
derivative of the source profile or an assumed renormalized boundary mass. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qRenMass (g γ t:ℝ)(h p:ℝ→ℝ):ℝ:=γ*∫x in (0:ℝ)..1,qRemWeight g γ t h p x
lemma counterterm_local (h:ℝ→ℝ){u:ℝ}(U:0<u):qCounter h u=(1-u)*qLogSlope u*(qFromRatio h u/u^(3/4:ℝ))^2:=by
  rw[qCounter,qMass_independent U,qFromRatio,qStatic];field_simp[(Real.rpow_pos_of_pos U (3/4:ℝ)).ne'] <;> ring
lemma qAreaMass_slab (g γ t:ℝ){v:ℝ→ℝ}(V:QGravitySeed v){u:ℝ}(U:u∈Ioc (0:ℝ) 1):ContinuousOn (qAreaMass g γ t v) (Icc u 1):=by
  have M:Icc u 1⊆Ioc (0:ℝ) 1:=fun _ X=>⟨U.1.trans_le X.1,X.2⟩
  have L:ContinuousOn (qSolvedLapse γ v) (Icc u 1):=(qSolvedLapse_cont V γ).mono (M.trans Ioc_subset_Icc_self)
  have A:ContinuousOn (qAreaA t) (Icc u 1):=fun x X=>(qAreaA_jet t (M X).1).continuousAt.continuousWithinAt
  exact (A.sub ((Real.continuous_exp.comp_continuousOn L).mul (qTailSlab (qAreaDensity_cont g γ t V) U))).div_const _
theorem qMassSubtracted_at_cutoff {h p:ℝ→ℝ}(H:QSourceRatio h p)(g γ t:ℝ){u:ℝ}(U:u∈Ioc (0:ℝ) 1):
    qMassSubtracted g γ t h u=γ*Real.exp (qSolvedLapse γ (qFromRatio h) u)*(∫x in u..1,qRemWeight g γ t h p x):=by
  have V:=qFromRatio_seed H;have M:Icc u 1⊆Ioc (0:ℝ) 1:=fun _ X=>⟨U.1.trans_le X.1,X.2⟩
  have L:ContinuousOn (qSolvedLapse γ (qFromRatio h)) (Icc u 1):=(qSolvedLapse_cont V γ).mono (M.trans Ioc_subset_Icc_self)
  have A:ContinuousOn (qCounter h) (Icc u 1):=by
    have P:ContinuousOn qP (Icc u 1):=fun x X=>(qP_jet (M X).1).continuousAt.continuousWithinAt
    exact (((P.mul (qSeed_static.regular.mono M)).mul (qStatic_cont.mono (M.trans Ioc_subset_Icc_self))).mul ((H.hcont.mono (M.trans Ioc_subset_Icc_self)).pow 2))
  have C:ContinuousOn (qMassSubtracted g γ t h) (Icc u 1):=(qAreaMass_slab g γ t V U).add (continuousOn_const.mul A)
  have I:IntervalIntegrable (qRemWeight g γ t h p) volume u 1:=by
    apply (qRem_integrable H g γ t).mono_set;rw[uIcc_of_le U.2,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left U.1.le
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le U.2 ((Real.continuous_exp.comp_continuousOn L.neg).mul C) (fun x X=>qMassSubtracted_flux H g γ t ⟨U.1.trans X.1,X.2⟩) (I.const_mul (-γ))
  have Z:qMassSubtracted g γ t h 1=0:=by simp[qMassSubtracted,qAreaMass_horizon,qCounter,qP]
  simp only[Pi.mul_apply,Function.comp_apply,Pi.neg_apply] at F
  rw[intervalIntegral.integral_const_mul,Z,mul_zero,Real.exp_neg] at F;field_simp[Real.exp_ne_zero _] at F;linear_combination F
theorem full_exterior_mass_limit {h p:ℝ→ℝ}(H:QSourceRatio h p)(g γ t:ℝ):
    Tendsto (fun u=>qAreaMass g γ t (qFromRatio h) u+γ*(1-u)*qLogSlope u*(qFromRatio h u/u^(3/4:ℝ))^2) (𝓝[>]0) (𝓝 (qRenMass g γ t h p)):=by
  have V:=qFromRatio_seed H;have Z:0∈Icc (0:ℝ) 1:=left_mem_Icc.mpr zero_le_one
  have L:=qSolvedLapse_cont V γ 0 Z;rw[ContinuousWithinAt,nhdsWithin_Icc_eq_nhdsGE zero_lt_one,show qSolvedLapse γ (qFromRatio h) 0=0 by simp[qSolvedLapse] ] at L
  have C:ContinuousOn (fun u=>∫x in (1:ℝ)..u,qRemWeight g γ t h p x) (Icc 0 1):=by simpa only[uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval' (qRem_integrable H g γ t) (right_mem_uIcc (a:=(0:ℝ)) (b:=1))
  have J:=C 0 Z;rw[ContinuousWithinAt,nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at J
  have K:Tendsto (fun u:ℝ=>∫x in u..1,qRemWeight g γ t h p x) (𝓝[>]0) (𝓝 (∫x in (0:ℝ)..1,qRemWeight g γ t h p x)):=by
    convert (J.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).neg using 1
    · ext x;rw[intervalIntegral.integral_symm]
    · rw[intervalIntegral.integral_symm]
  have F:=(((Real.continuous_exp.tendsto 0).comp (L.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))).const_mul γ).mul K
  apply (show Tendsto (fun u:ℝ=>γ*Real.exp (qSolvedLapse γ (qFromRatio h) u)*(∫x in u..1,qRemWeight g γ t h p x)) (𝓝[>]0) (𝓝 (qRenMass g γ t h p)) by simpa[qRenMass] using F).congr'
  filter_upwards[Ioo_mem_nhdsGT zero_lt_one] with u U;rw[←qMassSubtracted_at_cutoff H g γ t ⟨U.1,U.2.le⟩,qMassSubtracted,counterterm_local h U.1];ring
theorem canonical_mass_limit (g γ a:ℝ):
    let t:=qShapeShift (qCanR g γ (a^2))
    Tendsto (fun u=>qAreaMass g γ t (qCanonicalField g γ a) u+γ*(1-u)*qLogSlope u*(qCanonicalField g γ a u/u^(3/4:ℝ))^2) (𝓝[>]0) (𝓝 (qRenMass g γ t (qCanRatio g γ a) (qCanScaledD g γ a))):=by
  rw[qCanonical_as_ratio];exact full_exterior_mass_limit (qCanRatio_regular g γ a) g γ _
#print axioms full_exterior_mass_limit
#print axioms canonical_mass_limit
end
end AdS4CFT3.Scalar.Thermal
