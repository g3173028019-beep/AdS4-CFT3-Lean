import AdS4CFT3.HydroElectricRNExplicitJetCongruence
import AdS4CFT3.HydroElectricRNHigherRadialControl
import AdS4CFT3.HydroElectricRNIntrinsicBoundaryTransfer
import AdS4CFT3.HydroElectricRNSixthPressureCoefficient

/-!
# A controlled fourth current coefficient and sixth Robin coefficient

The explicitly pressure-sensitive fourth boundary current is now
identified in a true solution. It combines a tapered fifth-order
interior bound, τ-adic uniqueness of finite jets, and uniform control
of the actual normalized source. A local sixth-order formal division
alone would not justify the same coefficient in the physical response.
-/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Real Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Intrinsic

theorem computed_ratio {j y g q : ℂ} {T A C : ℝ} (tn : 0≤T) (ap : 0≤A) (ly : 1/2<‖y‖)
    (e : ‖j-g*y‖≤A*T) (h : ‖g-q‖≤C*T) : ‖j/y-q‖≤(2*A+C)*T := by
  have yn:y≠0 := norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ)<1/2) ly)
  have alg:j/y-q=(j-g*y)/y+(g-q) := by rw [sub_div,mul_div_cancel_right₀ g yn];abel
  have div:‖(j-g*y)/y‖≤2*(A*T) := (norm_div _ _).le.trans (division_floor e (mul_nonneg ap tn) ly)
  calc ‖j/y-q‖=‖(j-g*y)/y+(g-q)‖ := congrArg (norm:ℂ→ℝ) alg
       _≤‖(j-g*y)/y‖+‖g-q‖ := norm_add_le _ _
       _≤2*(A*T)+C*T := add_le_add div h
       _=_ := by ring

theorem fourth_trace_error {a : ℝ} (ha : a<3) (k m : ℝ) : ∃C≥0,∃B≥0,
    ∀(s:ℂ) (Y J:ℝ→ℂ),0≤s.re → B<‖s‖ → IsWave a k m s Y J →
    ‖J 0/Y 0-Radial.quotient (Radial.black a) (Radial.drive a k m) s⁻¹ 0‖≤C*‖s⁻¹‖^5 := by
  obtain ⟨A,ap,B,bp,E⟩:=Orders.all_finite_orders ha k m 5
  obtain ⟨B',_,S,_,N⟩:=trace_estimate ha k m
  obtain ⟨C,cp,H⟩:=Radial.Hierarchy.fifth_matches_explicit (Radial.black a) (Radial.drive a k m)
  let M:=(2+Real.exp 2)*A
  refine ⟨2*M+C,by positivity,max 1 (max B S),zero_le_one.trans (le_max_left ..),?_⟩
  intro s Y J hs lg wave
  have z:(0:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have one:1≤‖s‖ := (le_max_left ..).trans lg.le
  have sm:‖s⁻¹‖≤1 := by rw [norm_inv];exact inv_le_one_of_one_le₀ one
  let t:=s⁻¹; let g:=Orders.g a k m 5 t 0
  have e:=E s Y J hs (((le_max_left ..).trans (le_max_right ..)).trans_lt lg) wave 0 z
  have er:=exp_taper_constant (norm_nonneg _) (show 0≤A*‖t‖^5 by positivity) z.1 e
  change ‖J 0-Radial.val (Radial.black a) 0*g*Y 0‖≤(2+Real.exp 2)*(A*‖t‖^5) at er
  rw [show Radial.val (Radial.black a) 0=1 by simp [Radial.val,Radial.black],one_mul,←mul_assoc] at er
  exact computed_ratio (A:=M) (pow_nonneg (norm_nonneg t) 5) (by positivity)
    (N s Y J hs (((le_max_right ..).trans (le_max_right ..)).trans_lt lg) wave).1 er (H t sm 0 z)

theorem next_power_negligible {ι : Type*} {l : Filter ι} {t e : ι→ℂ} {C : ℝ} (n : ℕ)
    (small : Tendsto t l (𝓝 0)) (ne : ∀ᶠ i in l,t i≠0) (b : ∀ᶠ i in l,‖e i‖≤C*‖t i‖^(n+1)) :
    Tendsto (fun i=>e i/(t i)^n) l (𝓝 0) := by
  have cap:Tendsto (fun i=>C*‖t i‖) l (𝓝 0) := by simpa using small.norm.const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun i=>norm_nonneg _) _ cap)
  filter_upwards [ne,b] with i hi en
  rw [norm_div (e i) ((t i)^n),norm_pow (t i) n,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hi) n)]
  rw [pow_succ] at en; exact en.trans_eq (by ac_rfl)

theorem fourth_from_wave {ι : Type*} {l : Filter ι} {a : ℝ} (ha : a<3) (k m : ℝ)
    {s : ι→ℂ} {Y J : ι→ℝ→ℂ} (hs : ∀i,0≤(s i).re) (big : Tendsto (fun i=>‖s i‖) l atTop)
    (wave : ∀i,IsWave a k m (s i) (Y i) (J i)) :
    Tendsto (fun i=>(J i 0/Y i 0-Transfer.localCurrent (a:ℂ) k m (s i)⁻¹)/((s i)⁻¹)^4) l
      (𝓝 (currentFourth a k m)) := by
  obtain ⟨C,_,B,_,est⟩:=fourth_trace_error ha k m
  let t:=fun i=>(s i)⁻¹; let q:=fun i=>Radial.quotient (Radial.black a) (Radial.drive a k m) (t i) 0
  have sm:Tendsto t l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [t,norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp big)
  have nt:∀ᶠ i in l,t i≠0 := (big.eventually_gt_atTop 0).mono fun i h=>inv_ne_zero (norm_pos_iff.mp h)
  have h:=next_power_negligible (e:=fun i=>J i 0/Y i 0-q i) 4 sm nt
    ((big.eventually_gt_atTop B).mono fun i hi=>est _ _ _ (hs i) hi (wave i))
  have j:=h.add_const (currentFourth a k m);rw [zero_add] at j
  apply j.congr'; filter_upwards [nt] with i ne
  have eq:q i=Transfer.localCurrent a k m (t i)+currentFourth a k m*(t i)^4 := by
    change Radial.quotient (Radial.black a) (Radial.drive a k m) (t i) 0=_
    rw [Radial.boundary_jet,boundary_current_fourth];rfl
  change (J i 0/Y i 0-q i)/(t i)^4+currentFourth a k m=(J i 0/Y i 0-Transfer.localCurrent a k m (t i))/(t i)^4
  rw [eq];field_simp [ne];ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Intrinsic
