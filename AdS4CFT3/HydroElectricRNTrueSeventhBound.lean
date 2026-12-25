import AdS4CFT3.HydroElectricRNActualSixthMaster
import AdS4CFT3.HydroElectricRNSeventhTransferBound

/-!
# Uniform seventh-order error for the global RN Robin master

The oscillatory boundary and positive Euclidean axis must share the same
bound if it is to control subtracted spectral moments. A boundary trace
error of order five is transported through the actual Robin quotient
with a source lower bound established independently by the ingoing ODE.
-/
noncomputable section
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
open GlobalRN Hor.RN

theorem master_seventh_bound {a : ℝ} (ha : a<3) (k m : ℝ) (mn : m≠0)
    (sh : m^2=3*(1+a)*m+4*a*k) : ∃C≥0,∃S>0,∀(s:ℂ) (hs:0≤s.re),S<‖s‖ →
    ‖master ha k m hs-(Transfer.masterJet a k m s⁻¹+modalSixth a k m*(s⁻¹)^6)‖≤C*‖s⁻¹‖^7 := by
  have sc:(m:ℂ)^2=3*(1+(a:ℂ))*(m:ℂ)+4*(a:ℂ)*(k:ℂ) := by exact_mod_cast sh
  have bm:(Optical.B k m:ℂ)*(m:ℂ)=(k:ℂ)^2/2 := by unfold Optical.B;push_cast;field_simp [mn]
  obtain ⟨A,ap,L,lp,control⟩:=Intrinsic.fourth_trace_error ha k m
  obtain ⟨D,_,M,_,normal⟩:=Intrinsic.trace_estimate ha k m
  obtain ⟨C,cp,δ,dp,transfer⟩:=Transfer.seventh_bound bm sc ap
  choose S large using (eventually_atTop.1 (tendsto_inv_atTop_zero.eventually_lt_const dp))
  refine ⟨C,cp,max 1 (max S (max L M)),zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro s hs big
  have sp:0<‖s‖ := lt_trans (zero_lt_one.trans_le (le_max_left ..)) big
  have sn:=norm_pos_iff.mp sp; have tn:=inv_ne_zero sn
  have boundS:S≤‖s‖ := (le_max_left ..).trans ((le_max_right ..).trans big.le)
  have small:‖s⁻¹‖<δ := by rw [norm_inv];exact large _ boundS
  have lL:L<‖s‖ := lt_of_le_of_lt ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))) big
  have lM:M<‖s‖ := lt_of_le_of_lt ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))) big
  let t:=s⁻¹; let w:=GlobalRN.current ha hs (potential a k m) 0/GlobalRN.source ha k m hs
  let q:=Radial.quotient (Radial.black a) (Radial.drive a k m) t 0
  let h:=(w-q)/t^5
  have wave:=Intrinsic.global_ingoing_wave ha k m hs
  have en:‖w-q‖≤A*‖t‖^5 := control _ _ _ hs lL wave
  have hn:‖h‖≤A := by change ‖(w-q)/t^5‖≤_; rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr tn) 5)]; exact en
  have eq:q=Transfer.localCurrent a k m t+currentFourth a k m*t^4 := by
    change Radial.quotient (Radial.black a) (Radial.drive a k m) t 0=_
    rw [Radial.boundary_jet,boundary_current_fourth];rfl
  have ew:Transfer.withCurrentError a k m t h=w := by
    unfold Transfer.withCurrentError;rw [←eq];unfold h;rw [←mul_div_assoc,mul_comm (t^5) (w-q),mul_div_cancel_right₀ _ (pow_ne_zero 5 tn)];abel
  have yn:GlobalRN.source ha k m hs≠0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans (normal _ _ _ hs lM wave).1)
  rw [actual_normalization ha hs sn k m yn]
  have out:=transfer t h small hn
  dsimp only at out;rw [ew] at out; exact out

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
