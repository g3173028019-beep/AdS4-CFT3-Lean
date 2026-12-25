import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularDarbouxIdentity
/-!
# The true algebraically special extremal causal frequency

For the negative root c<0, s=−K²/(2c)>0 is in the
interior retarded domain. The unit axial EF solution is
exactly (K+c u)/K with constant ordinary derivative.
The Darboux image vanishes, not the independently
source-normalized polar response. Differentiating the
checked division-free analytic identity determines the
actual polar Green value there and proves the cancelled
denominator has a simple zero.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar Polar.Extremal

def specialFrequency (K c:ℝ):ℂ:=-(b K c:ℂ)
def specialAxialField (K c:ℝ) (u:ℝ):ℂ:=1+(c/K:ℝ)*(u:ℂ)
def specialAxialSlope (K c:ℝ) (_:ℝ):ℂ:=(c/K:ℝ)

lemma special_axial_regular {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c):
    RegularEF 3 K c (specialFrequency K c) (specialAxialField K c) (specialAxialSlope K c):=by
  have C:c≠0:=extremal_root_nonzero K0 rt
  have D:HasDerivAt (specialAxialField K c) ((c/K:ℝ):ℂ) 0:=by
    unfold specialAxialField
    apply (((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul ((c/K:ℝ):ℂ)).const_add 1).congr_deriv
    simp [Complex.real_smul]
  refine ⟨?_,continuousOn_const,?_⟩
  · exact (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  · intro u U
    have h:denom K c u≠0:=
      ((denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt ⟨U.1.le,U.2.le⟩).1.trans_le
       (denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt ⟨U.1.le,U.2.le⟩).2).ne'
    refine ⟨0,?_,hasDerivAt_const u _,?_⟩
    · unfold specialAxialField specialAxialSlope
      apply (((hasDerivAt_id' u).ofReal_comp.const_mul ((c/K:ℝ):ℂ)).const_add 1).congr_deriv
      simp [Complex.real_smul]
    · have E:(V 3 K c u:ℂ)*(denom K c u:ℂ)=(K^2+c*fp 3 u:ℝ):=by
        exact_mod_cast (eq_div_iff h).mp (axial_identity rt h)
      have B:(2:ℂ)*(c:ℂ)*(b K c:ℂ)=(K:ℂ)^2:=by exact_mod_cast b_identity (K:=K) C
      unfold specialAxialField specialAxialSlope specialFrequency
      have k:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0.ne'
      push_cast at E ⊢
      unfold denom at E
      push_cast at E
      field_simp [k]
      linear_combination (norm:=ring) B-E

lemma special_frequency_open {K c:ℝ} (K0:0<K) (C:c<0):specialFrequency K c∈openRight:=by
  unfold specialFrequency openRight b
  simp only [mem_setOf_eq,neg_re,ofReal_re]
  exact neg_pos.mpr (div_neg_of_pos_of_neg (sq_pos_of_pos K0) (mul_neg_of_pos_of_neg (by norm_num) C))

theorem actual_special_axial_green {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c) (C:c<0):
    extAxialAnnularGreen K c (specialFrequency K c)=(b K c:ℂ)+(c/K:ℝ):=by
  have R:=actual_axial_annular_value K0.le rt (openRight_punctured (special_frequency_open K0 C))
    (special_axial_regular K0 rt) (show specialAxialField K c 0=1 by simp [specialAxialField])
  rw [←R]
  simp [canonical,specialAxialSlope,specialAxialField,specialFrequency]
  ring

theorem actual_special_polar_den_simple {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c) (C:c<0):
    let t:=specialFrequency K c
    let d:=deriv (extAxialAnnularGreen K c) t
    annularPartnerDenominator K c t=0∧annularPartnerNumerator K c t=0∧
      HasDerivAt (annularPartnerDenominator K c) ((b K c:ℂ)*(d+2)) t∧
      (b K c:ℂ)*(d+2)≠0∧
      extPolarAnnularGreen K0 rt t= -d/((b K c:ℂ)*(d+2)):=by
  let t:=specialFrequency K c
  let d:=deriv (extAxialAnnularGreen K c) t
  let β:ℂ:=(b K c:ℂ)
  have T:t∈openRight:=special_frequency_open K0 C
  have GA:HasDerivAt (extAxialAnnularGreen K c) d t:=
    (((ext_axial_annular_green_regular K0.le rt).1 t T).differentiableAt
      (openRight_open.mem_nhds T)).hasDerivAt
  have GP:HasDerivAt (extPolarAnnularGreen K0 rt) (deriv (extPolarAnnularGreen K0 rt) t) t:=
    (((ext_polar_annular_green_regular K0 rt).1 t T).differentiableAt
      (openRight_open.mem_nhds T)).hasDerivAt
  have den0:annularPartnerDenominator K c t=0:=by
    unfold annularPartnerDenominator t
    rw [actual_special_axial_green K0 rt C]
    unfold specialFrequency
    ring
  have num0:annularPartnerNumerator K c t=0:=by
    unfold annularPartnerNumerator t
    rw [actual_special_axial_green K0 rt C]
    ring
  have D:HasDerivAt (annularPartnerDenominator K c) (β*(d+2)) t:=by
    unfold annularPartnerDenominator
    apply (((GA.sub_const ((c/K:ℝ):ℂ)).const_mul β).fun_sub ((hasDerivAt_id' t).fun_pow 2)).congr_deriv
    unfold t specialFrequency β
    ring
  have N:HasDerivAt (annularPartnerNumerator K c) (-d) t:=by
    unfold annularPartnerNumerator
    exact GA.const_sub _
  have E:(fun s=>annularPartnerDenominator K c s*extPolarAnnularGreen K0 rt s)=ᶠ[nhds t]annularPartnerNumerator K c:=by
    filter_upwards [openRight_open.mem_nhds T] with s S
    exact actual_annular_Darboux_identity K0 rt (openRight_punctured S)
  have H:=((D.fun_mul GP).congr_of_eventuallyEq E.symm).unique N
  rw [den0,zero_mul,add_zero] at H
  have β0:β≠0:=ofReal_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 K0.ne') (mul_ne_zero (by norm_num) (ne_of_lt C)))
  have nz:β*(d+2)≠0:=by
    intro z
    rw [z,zero_mul] at H
    have dd:d=0:=by linear_combination (norm:=ring) H
    rw [dd,zero_add] at z
    exact (mul_ne_zero β0 (by norm_num)) z
  exact ⟨den0,num0,D,nz,(eq_div_iff nz).mpr (by rw [mul_comm];exact H)⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
