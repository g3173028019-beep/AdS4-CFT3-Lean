import AdS4CFT3.TwistedABJMActualSplitContinuumDualLower
/-! # Strict continuum price completion in the original radial gauge

Keep the nonnegative quadratic term suppressed by the earlier
weak dual floor. This tracks the occupancy of actual microscopic
cells; it is not a priori regularity of their empirical density.
-/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Real MeasureTheory
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.FlavorCertificate

def actualSplitContinuumKernelMass (D:Charges)(v:ℝ):ℝ:=bethePoly D v/(2*Real.pi)

def actualSplitContinuumDensityGap (D:Charges)(k t r:ℝ):ℝ:=
  actualSplitContinuumKernelMass D (actualSplitUncenteredVoltage D k t)*
    (r-actualSplitUncenteredRho D k t)^2

theorem actual_split_continuum_kernel_mass_nonneg{D:Charges}(H:D.positive)(O:D.ordered)
    (Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k)(t:ℝ):
    0≤actualSplitContinuumKernelMass D (actualSplitUncenteredVoltage D k t):=by
  unfold actualSplitContinuumKernelMass
  exact div_nonneg (actual_split_bethe_poly_nonneg H O Bal
    (actual_split_uncentered_profile_angle H K t).2) (by positivity)

theorem actual_split_continuum_density_gap_nonneg{D:Charges}(H:D.positive)(O:D.ordered)
    (Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k)(t r:ℝ):
    0≤actualSplitContinuumDensityGap D k t r:=
  mul_nonneg (actual_split_continuum_kernel_mass_nonneg H O Bal K t) (sq_nonneg _)

theorem actual_split_uncentered_local_radial_strict_floor{D:Charges}(H:D.positive)
    (Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k)(t r:ℝ)(R:0≤r):
    actualSplitContinuumLocal D k t (actualSplitUncenteredRho D k t) (actualSplitUncenteredVoltage D k t)+
      actualSplitContinuumDualPrice D k*(r-actualSplitUncenteredRho D k t)+
      actualSplitContinuumDensityGap D k t r≤
      actualSplitContinuumLocal D k t r (actualSplitUncenteredVoltage D k t):=by
  let κ:=Real.sqrt k
  let u:= -κ*t
  let s:=rho D (price D) u
  let v:=phase D (price D) u
  have K0:0<κ:=Real.sqrt_pos.mpr K
  have J:=site_kkt H (price_pos H) u
  have A:=density_floor J (show 0≤r/κ from div_nonneg R K0.le)
  have M:=mul_le_mul_of_nonneg_left A (show 0≤κ^2/(2*Real.pi) by positivity)
  simp only [actual_split_uncentered_local_scale D Bal K]
  change κ^2/(2*Real.pi)*loss D u ((κ*s)/κ) v+
    κ*price D/(2*Real.pi)*(r-κ*s)+bethePoly D v/(2*Real.pi)*(r-κ*s)^2≤
      κ^2/(2*Real.pi)*loss D u (r/κ) v
  rw [mul_div_cancel_left₀ _ K0.ne',physical_poly Bal]
  have E:κ*price D/(2*Real.pi)*(r-κ*s)+AdS4CFT3.Twisted.FlavorCertificate.P D v/(2*Real.pi)*(r-κ*s)^2=
      κ^2/(2*Real.pi)*(price D*(r/κ-s)+AdS4CFT3.Twisted.FlavorCertificate.P D v*(r/κ-s)^2):=by
    field_simp [K0.ne',Real.pi_ne_zero]
  linarith only [M,E]

theorem actual_split_continuum_trim_dual_strict_lower{D:Charges}(H:D.positive)(O:D.ordered)
    (Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k){ε:ℝ}(E:ε∈Icc 0 1)(t r:ℝ)(R:0≤r):
    (1-ε)*(actualSplitContinuumDualPrice D k*r-actualSplitContinuumDualPenalty D k t+
      actualSplitContinuumDensityGap D k t r)≤
      actualSplitContinuumLocal D k t r ((1-ε)*actualSplitUncenteredVoltage D k t):=by
  let v:=actualSplitUncenteredVoltage D k t
  let s:=actualSplitUncenteredRho D k t
  have F:=actual_split_uncentered_local_radial_strict_floor H Bal K t r R
  have Q:=actual_split_continuum_vacuum_identity H Bal K t
  rw [Q] at F
  have L:actualSplitContinuumDualPrice D k*r-actualSplitContinuumDualPenalty D k t+
      actualSplitContinuumDensityGap D k t r≤actualSplitContinuumLocal D k t r v:=by
    linarith only [F]
  refine (mul_le_mul_of_nonneg_left L (sub_nonneg.mpr E.2)).trans ?_
  have B:=mul_le_mul_of_nonneg_left (actual_split_continuum_trim_poly_lower H O Bal E v) (sq_nonneg r)
  unfold actualSplitContinuumLocal
  have U:0<2*Real.pi:=by positivity
  apply (le_div_iff₀ U).mpr
  rw [show (1-ε)*((r^2*bethePoly D v-k*t*r*v)/(2*Real.pi))*(2*Real.pi)=
    (1-ε)*(r^2*bethePoly D v-k*t*r*v) by field_simp [Real.pi_ne_zero]]
  linarith only [B]

theorem actual_split_continuum_kernel_mass_strict_uniform{D:Charges}(H:D.positive)(O:D.ordered)
    (Bal:D.sum=2*Real.pi)(ab:D.a<D.b)(cd:D.c<D.d){k:ℝ}(K:0<k):
    ∃m:ℝ,0<m∧∀t,m≤actualSplitContinuumKernelMass D (actualSplitUncenteredVoltage D k t):=by
  let m:=min (AdS4CFT3.Twisted.FlavorCertificate.P D (-D.c))
    (AdS4CFT3.Twisted.FlavorCertificate.P D D.a)/(2*Real.pi)
  have L:=leftP D
  have U:=rightP D
  have A:0<D.a+D.c:=add_pos H.1 H.2.2.1
  have B:0<D.b+D.c:=add_pos H.2.1 H.2.2.1
  have C:0<D.a+D.d:=add_pos H.1 H.2.2.2
  have L0:0<AdS4CFT3.Twisted.FlavorCertificate.P D (-D.c):=by
    nlinarith only [L,mul_pos (mul_pos A B) (sub_pos.mpr cd)]
  have U0:0<AdS4CFT3.Twisted.FlavorCertificate.P D D.a:=by
    nlinarith only [U,mul_pos (mul_pos A C) (sub_pos.mpr ab)]
  refine ⟨m,div_pos (lt_min L0 U0) (by positivity),?_⟩
  intro t
  unfold actualSplitContinuumKernelMass
  rw [physical_poly Bal]
  exact div_le_div_of_nonneg_right (P_floor H O (actual_split_uncentered_profile_angle H K t).2)
    (by positivity)

#print axioms actual_split_continuum_trim_dual_strict_lower
#print axioms actual_split_continuum_kernel_mass_strict_uniform
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
