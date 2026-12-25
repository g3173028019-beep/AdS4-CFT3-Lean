import AdS4CFT3.MellinOddKKFifthShellInputs
import AdS4CFT3.MellinOddKKSixthEdgeForecast
/-!
# An interior bulk detector predicted from just three finite CFT shells

Use the measured odd-charge primary data at m and 2m for the lower
Taylor coefficients, and m,2m,4m for the fifth. The resulting
polynomial times the *physical* KK flux is an explicit folded
detector, not a measure on an auxiliary angular variable. Its finite
primary bias, independent optical remainder and Borel-window
acceptance are kept separate.
-/
namespace AdS4CFT3.MellinOddKKFiniteFifthDetector
open Finset Real Set MeasureTheory
open MellinOddKKFifthEdgeForecast (Certified)
open MellinOddKKFifthShellInputs (data)
open MellinMixedKKPhysicalDetectors (Response observe selection)
open MellinMixedKKInwardJets (jet)
open MellinMixedKKPhysicalChargeDensity (predicted physical K K_pos)
open MellinMixedKKTwoShellDetectors (coefficient basis_cap beta_six)
open MellinMixedKKOpticalBetaRemainder (beta fifth)
noncomputable section

theorem extend (F:Response) (c:ℕ→ℝ):
    observe F (predicted c 6) 0 1=observe F (predicted c 5) 0 1+c 5*coefficient F 5 :=by
  simp only [MellinMixedKKTwoShellDetectors.measured,sum_range_succ]

theorem lower_basis {m:ℕ} (hm:5≤m) (F:Response):
    observe F (predicted (data m) 5) 0 1=observe F (predicted (MellinMixedKKTwoShellDetectors.data m) 5) 0 1 :=by
  simp only [MellinMixedKKTwoShellDetectors.measured]
  apply sum_congr rfl
  intro k hk;rw [MellinOddKKFifthShellInputs.old (by omega) (mem_range.mp hk)]

theorem finite_bias (proof:Certified) {m:ℕ} (hm:5≤m) (F:Response):
    |observe F (predicted (data m) 6) 0 1-observe F (predicted jet 6) 0 1|≤
     1051/(2475*π*(m:ℝ)^2)+104/(495*π*(m:ℝ)^3) :=by
  have A:=MellinMixedKKTwoShellDetectors.finite_bias F (show 4≤m by omega)
  have B:=MellinOddKKFifthShellInputs.last proof hm
  have C:=basis_cap F 5
  have m0:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have tail:|(data m 5-jet 5)*coefficient F 5|≤104/(495*π*(m:ℝ)^3):=by
    rw [abs_mul,abs_of_nonneg C.1]
    calc _ ≤ (26/(m:ℝ)^3)*(K*beta 6 5) :=mul_le_mul B C.2 C.1 ((abs_nonneg _).trans B)
         _ = _ :=by rw [beta_six];norm_num [K];ring
  rw [extend,extend,lower_basis hm F]
  set c:=coefficient F 5
  rw [show ∀a b u v:ℝ,a+u*c-(b+v*c)=(a-b)+(u-v)*c by intros;ring]
  exact (abs_add_le ..).trans (add_le_add A tail)

theorem optical_remainder (F:Response):
    0≤observe F physical 0 1-observe F (predicted jet 6) 0 1 ∧
     observe F physical 0 1-observe F (predicted jet 6) 0 1≤2092/(1486485*π) :=by
  have A:=MellinMixedKKPhysicalDetectors.weighted_truncation F le_rfl zero_le_one le_rfl 6
  have e:K*jet 6*fifth 6=2092/(1486485*π):=by
    rw [MellinOddKKSixthEdgeForecast.sixth_bulk];norm_num [K,fifth];ring
  rwa [e] at A

theorem acceptance (proof:Certified) {m:ℕ} (hm:5≤m) (F:Response):
    |observe F (predicted (data m) 6) 0 1-observe F physical 0 1|≤
       2092/(1486485*π)+1051/(2475*π*(m:ℝ)^2)+104/(495*π*(m:ℝ)^3) :=by
  have r:=optical_remainder F
  have A:=abs_sub_le (observe F (predicted (data m) 6) 0 1)
    (observe F (predicted jet 6) 0 1) (observe F physical 0 1)
  rw [abs_sub_comm (observe F (predicted jet 6) 0 1) _,abs_of_nonneg r.1] at A
  linarith only [A,finite_bias proof hm F,r.2]

/-- Starting at m=12 (the largest measured shell is 48), the absolute
bulk probability missed by any Borel energy selection is <1/700. -/
theorem twelve (proof:Certified) {m:ℕ} (hm:12≤m) {s:Set ℝ} (S:MeasurableSet s):
    |observe (selection s S) (predicted (data m) 6) 0 1-observe (selection s S) physical 0 1|<1/700 :=by
  have M:12≤(m:ℝ):=by exact_mod_cast hm
  have p:0<(m:ℝ):=by linarith
  have u:2475*π*12^2≤2475*π*(m:ℝ)^2:=by gcongr
  have v:495*π*12^3≤495*π*(m:ℝ)^3:=by gcongr
  have a:=div_le_div_of_nonneg_left (by norm_num:0≤(1051:ℝ)) (by positivity:0<2475*π*12^2) u
  have b:=div_le_div_of_nonneg_left (by norm_num:0≤(104:ℝ)) (by positivity:0<495*π*12^3) v
  apply (acceptance proof (show 5≤m by omega) (selection s S)).trans_lt
  calc _ ≤ 2092/(1486485*π)+1051/(2475*π*12^2)+104/(495*π*12^3) :=by linarith only [a,b]
       _ < _ :=by field_simp [pi_ne_zero];linarith [Real.pi_gt_d2]

#print axioms twelve
end
end AdS4CFT3.MellinOddKKFiniteFifthDetector
