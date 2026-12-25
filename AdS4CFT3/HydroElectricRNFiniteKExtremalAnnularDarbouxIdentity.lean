import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularMasterPhysical
import AdS4CFT3.HydroElectricRNFiniteKExtremalDynamicDarboux
/-!
# Exact physical extremal axial/polar Darboux Green identity

Use the true regular EF intertwiner at every nonzero causal
frequency, without dividing by the algebraically special
factor. The UV relation between the two genuine analytic
curves is valid even where the intertwined unit axial field
has zero normalization as a polar solution. In particular
a vanishing transformed source can occur only at the
algebraically special pair of frequencies.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar Polar.Extremal

def annularPartnerNumerator (K c:ℝ) (s:ℂ):ℂ:= (b K c:ℂ)+(c/K:ℝ)-extAxialAnnularGreen K c s
def annularPartnerDenominator (K c:ℝ) (s:ℂ):ℂ:=
  (b K c:ℂ)*(extAxialAnnularGreen K c s-(c/K:ℝ))-s^2

theorem actual_annular_Darboux_identity {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {s:ℂ} (S:s∈closedPuncturedRight):
    annularPartnerDenominator K c s*extPolarAnnularGreen K0 rt s=
      annularPartnerNumerator K c s:=by
  obtain ⟨Y,D,A,Y0,G⟩:=actual_axial_annular_unit K0.le rt S
  obtain ⟨P,Q,B,P0,E⟩:=actual_polar_annular_unit K0 rt S
  let U:=EFPartnerY K c s Y D
  let V:=EFPartnerD K c s Y D
  have R:Polar.Regular 3 K c s U V:=actual_extremal_dynamic_partner K0 rt A
  have d0:D 0=extAxialAnnularGreen K c s+s:=by
    unfold canonical at G
    rw [Y0,mul_one] at G
    exact eq_add_of_sub_eq G
  obtain ⟨N,T⟩:=actual_EFPartner_UV K0 rt s Y D
  have n:U 0=annularPartnerNumerator K c s:=by
    change EFPartnerY K c s Y D 0=_
    rw [N,Y0,d0]
    unfold annularPartnerNumerator
    ring
  have d:Polar.robin K c s U V=annularPartnerDenominator K c s:=by
    change Polar.robin K c s (EFPartnerY K c s Y D) (EFPartnerD K c s Y D)=_
    rw [T,Y0,d0]
    unfold annularPartnerDenominator
    ring
  let δ:=annularPartnerDenominator K c s
  have src:Polar.robin K c s (fun u=>δ*P u) (fun u=>δ*Q u)=δ:=by rw [robin_scale,P0,mul_one]
  have J:=arbitrary_extremal_regular_unique K0 rt S.1 (by simpa using S.2) R (B.scale δ) (d.trans src.symm)
    (show (0:ℝ)∈Icc 0 1 by norm_num)
  change U 0=δ*P 0 at J
  rw [n,E] at J
  exact J.symm

theorem annular_partner_den_zero_only_special {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {s:ℂ} (S:s∈closedPuncturedRight) (D:annularPartnerDenominator K c s=0):
    s=(b K c:ℂ)∨s=-(b K c:ℂ):=by
  have h:=actual_annular_Darboux_identity K0 rt S
  rw [D,zero_mul] at h
  unfold annularPartnerNumerator at h
  unfold annularPartnerDenominator at D
  have E:s^2=(b K c:ℂ)^2:=by linear_combination (norm:=ring) -D+(b K c:ℂ)*h
  have F:(s-(b K c:ℂ))*(s+(b K c:ℂ))=0:=by linear_combination (norm:=ring) E
  exact (mul_eq_zero.mp F).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

theorem actual_annular_Darboux_fraction {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {s:ℂ} (S:s∈closedPuncturedRight) (p:s≠(b K c:ℂ)) (m:s≠-(b K c:ℂ)):
    extPolarAnnularGreen K0 rt s=annularPartnerNumerator K c s/annularPartnerDenominator K c s:=by
  have d:annularPartnerDenominator K c s≠0:=fun D=>(annular_partner_den_zero_only_special K0 rt S D).elim p m
  apply (eq_div_iff d).mpr
  rw [mul_comm]
  exact actual_annular_Darboux_identity K0 rt S

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
