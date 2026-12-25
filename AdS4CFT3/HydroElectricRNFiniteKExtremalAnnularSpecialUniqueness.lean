import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularSpecialFrequency
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialSpectrum
/-!
# Exact domain of the extremal Darboux denominator zero

A source-zero Darboux image of the actual axial Dirichlet
unit must vanish even at the physical horizon. Its horizon
value is (b+s)Y(1), and the actual normalized axial horizon
amplitude does not vanish. Consequently s=+b never gives
a zero transformed source in the causal domain. The only
cancellation on that domain occurs for c<0, s=−b>0, where
the exact polynomial axial field and simple removable
polar normalization were checked separately.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar Polar.Extremal

lemma partner_horizon_formula {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    (s:ℂ) (Y D:ℝ→ℂ):
    EFPartnerY K c s Y D 1=((b K c:ℂ)+s)*Y 1:=by
  have h:denom K c 1≠0:=
    ((denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt (show (1:ℝ)∈Icc 0 1 by norm_num)).1.trans_le
      (denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt (show (1:ℝ)∈Icc 0 1 by norm_num)).2).ne'
  unfold EFPartnerY staticW
  rw [tip_shift h]
  norm_num [f]

theorem actual_annular_partner_zero_iff {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {s:ℂ} (S:s∈closedPuncturedRight):
    annularPartnerDenominator K c s=0 ↔ c<0∧s=specialFrequency K c:=by
  constructor
  · intro z
    obtain ⟨Y,D,A,Y0,G⟩:=actual_axial_annular_unit K0.le rt S
    obtain ⟨P,Q,B,P0,_⟩:=actual_polar_annular_unit K0 rt S
    let U:=EFPartnerY K c s Y D
    let V:=EFPartnerD K c s Y D
    have H:Polar.Regular 3 K c s U V:=actual_extremal_dynamic_partner K0 rt A
    have d0:D 0=extAxialAnnularGreen K c s+s:=by
      unfold canonical at G
      rw [Y0,mul_one] at G
      exact eq_add_of_sub_eq G
    have h:robin K c s U V=0:=by
      change robin K c s (EFPartnerY K c s Y D) (EFPartnerD K c s Y D)=0
      rw [(actual_EFPartner_UV K0 rt s Y D).2,Y0,d0]
      unfold annularPartnerDenominator at z
      linear_combination (norm:=ring) z
    have q:robin K c s (fun u=>0*P u) (fun u=>0*Q u)=0:=by rw [robin_scale,P0,zero_mul]
    have F:=arbitrary_extremal_regular_unique K0 rt S.1 (by simpa using S.2) H (B.scale 0)
      (h.trans q.symm) (show (1:ℝ)∈Icc 0 1 by norm_num)
    change EFPartnerY K c s Y D 1=0*P 1 at F
    rw [partner_horizon_formula K0 rt,zero_mul] at F
    have tip:Y 1≠0:=fun e=>one_ne_zero (Y0.symm.trans (ext_axial_zero_tip S.1 (by simpa using S.2) A e))
    have r:(b K c:ℂ)+s=0:=(mul_eq_zero.mp F).resolve_right tip
    have s':s=specialFrequency K c:=by unfold specialFrequency;linear_combination (norm:=ring) r
    have c0:=extremal_root_nonzero K0 rt
    refine ⟨?_,s'⟩
    by_contra! cpos
    have bpos:0<b K c:=div_pos (sq_pos_of_pos K0) (mul_pos (by norm_num) (lt_of_le_of_ne cpos c0.symm))
    have X:=S.1
    rw [s'] at X
    change 0≤(-(b K c:ℂ)).re at X
    simp only [neg_re,ofReal_re] at X
    linarith
  · rintro ⟨C,rfl⟩
    exact (actual_special_polar_den_simple K0 rt C).1

theorem actual_annular_partner_fraction_except_cancel {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {s:ℂ} (S:s∈closedPuncturedRight) (N:¬(c<0∧s=specialFrequency K c)):
    extPolarAnnularGreen K0 rt s=annularPartnerNumerator K c s/annularPartnerDenominator K c s:=by
  have d:annularPartnerDenominator K c s≠0:=fun z=>N ((actual_annular_partner_zero_iff K0 rt S).mp z)
  apply (eq_div_iff d).mpr
  rw [mul_comm]
  exact actual_annular_Darboux_identity K0 rt S

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
