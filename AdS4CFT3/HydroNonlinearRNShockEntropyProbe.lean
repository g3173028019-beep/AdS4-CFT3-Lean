import AdS4CFT3.HydroNonlinearRNCubicPressureProbe
import AdS4CFT3.HydroNonlinearRNWeakCompression

/-!
# Weak collision entropy measured by the incoming equation of state

The ideal compression is boosted from its stationary shock frame to
the frame where the middle reservoir is at rest. Its positive entropy
measure per unit laboratory time has a universal leading strength:
μ/u³ → p/(4T). Here both p and T refer to the *incoming* brane.
The result includes the Lorentz-normalization factor for a moving
front, not just the entropy-per-particle difference.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def shockWeight (n z : ℝ) := n*Real.sqrt (leftStrain z)/Real.sqrt (1+rightStrain z)

theorem contrast_linear :
    Tendsto (fun u:ℝ=>(collisionContrast u-1)/u) (𝓝[>] 0) (𝓝 (1/waveSlope)) := by
  have D:Tendsto (fun x:ℝ=>(Real.exp x-1)/x) (𝓝[≠] 0) (𝓝 1) := by
    have a:HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
    apply (hasDerivAt_iff_tendsto_slope.mp a).congr; intro x; simp [slope_def_field]
  have T:=(D.comp gain_small_positive).mul inverse_linear_response
  rw [one_mul] at T; apply T.congr'; filter_upwards [self_mem_nhdsWithin] with u p
  have z:1<collisionContrast u := (measured_contrast p).1
  change ((Real.exp (Real.log (collisionContrast u))-1)/Real.log (collisionContrast u))*
    (Real.log (collisionContrast u)/u)=_
  rw [Real.exp_log (zero_lt_one.trans z)]
  field_simp [(Real.log_pos z).ne',show u≠0 from (show 0<u from p).ne']

theorem atom_rest_weight {Q r u P R : ℝ} (qp : 0<Q) (rp : 0<r) (up : 0<u)
    (J : JumpSolution Q r (collisionContrast u) P R) :
    Channel.possibleAtom Q r u P R 0=shockWeight (RN.numberDensity Q r) (collisionContrast u)*
      (RN.entropyPerCharge P-RN.entropyPerCharge Q) := by
  let z:=collisionContrast u; let L:=rapidity (leftStrain z); let Y:=rapidity (rightStrain z)
  obtain ⟨zp,g⟩:=measured_contrast up
  have pp:0<RN.pressure Q r := by unfold RN.pressure; positivity
  have grow:RN.pressure Q r<RN.pressure P R := J.pressure_ratio ▸ lt_mul_of_one_lt_left pp zp
  have rat:RN.pressure P R/RN.pressure Q r=z := by rw [J.pressure_ratio,mul_div_cancel_right₀ _ pp.ne']
  have zz:0<z := zero_lt_one.trans zp
  have lp:0<leftStrain z := by unfold leftStrain; positivity
  have yp:0<rightStrain z := by unfold rightStrain; positivity
  have Lp:= (rapidity_realizes lp).1
  have area:=area_flux_step qp rp J.positive_charge J.positive_radius Lp J.carrier_flux
  have l:=current_boost (-Y) L (RN.entropyDensity r)
  have h:=current_boost (-Y) Y (RN.entropyDensity R)
  have gl:L+(-Y)=u := g
  rw [gl,Real.cosh_neg] at l; rw [add_neg_cancel,Real.cosh_neg] at h
  have A:Real.cosh Y*Channel.possibleAtom Q r u P R 0=
      currentLab (RN.numberDensity Q r) L*(2*Real.pi)*(Q-P)/(P*Q) := by
    unfold Channel.possibleAtom Channel.leftAtom; rw [if_pos grow,rat]
    simp only [Channel.leftFrontSpeed,zero_sub]
    change Real.cosh Y*(_-_)=_; rw [mul_sub]
    change _-_=_ at area
    exact (congrArg₂ (fun a b:ℝ=>a-b) h l).trans area
  have C:Real.cosh Y=Real.sqrt (1+rightStrain z) := by unfold Y rapidity; rw [Real.cosh_arsinh,Real.sq_sqrt yp.le]
  have S:Real.sinh L=Real.sqrt (leftStrain z) := by unfold L rapidity; rw [Real.sinh_arsinh]
  apply mul_left_cancel₀ (Real.cosh_pos Y).ne'; rw [A,C]
  unfold shockWeight RN.entropyPerCharge currentLab; rw [S]
  change RN.numberDensity Q r*Real.sqrt (leftStrain z)*(2*Real.pi)*(Q-P)/(P*Q)=
    Real.sqrt (1+rightStrain z)*(RN.numberDensity Q r*Real.sqrt (leftStrain z)/Real.sqrt (1+rightStrain z)*
    (2*Real.pi/P-2*Real.pi/Q))
  field_simp [qp.ne',J.positive_charge.ne',show Real.sqrt (1+rightStrain z)≠0 by positivity]

theorem weight_seed (n : ℝ) : shockWeight n 1=n/Real.sqrt 2 := by norm_num [shockWeight,leftStrain,rightStrain]
theorem weight_cont (n : ℝ) : ContinuousAt (shockWeight n) 1 := by
  unfold shockWeight leftStrain rightStrain
  fun_prop (disch:=norm_num)

theorem universal_atom {Q r : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) {u P R : ℕ → ℝ}
    (up : ∀n,0<u n) (ut : Tendsto u atTop (𝓝 0))
    (J : ∀n,JumpSolution Q r (collisionContrast (u n)) (P n) (R n)) :
    Tendsto (fun n=>Channel.possibleAtom Q r (u n) (P n) (R n) 0/u n^3) atTop
      (𝓝 (RN.pressure Q r/(4*RN.horizonTemp Q r))) := by
  let z:=fun n=>collisionContrast (u n)
  have U:Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ut,Eventually.of_forall up⟩
  have zt:Tendsto z atTop (𝓝 1) := by simpa only [z,Function.comp_def,contrast_seed] using contrast_continuous.continuousAt.tendsto.comp ut
  have zp:=fun n=>(measured_contrast (up n)).1
  have pp:=fun n=>(J n).positive_charge
  have H:=fun n=>(composition_of_jump rp (zp n) (J n)).2
  have hi:∀n,P n<Q := by
    intro n; apply (composition_strict.lt_iff_lt (hot_mem (pp n) (J n).subextremal) (hot_mem qp hot)).mp
    rw [H]; exact mul_lt_of_lt_one_right (by unfold horizonComposition; positivity) (composition_bounds (zp n)).2
  have A:=cubic_entropy_defect qp hot zp zt pp hi H
  have B:=(weight_cont (RN.numberDensity Q r)).tendsto.comp zt
  rw [weight_seed] at B
  have T:=(B.mul A).mul ((contrast_linear.comp U).pow 3)
  have val:RN.numberDensity Q r/Real.sqrt 2*weakEntropyCoefficient Q*(1/waveSlope)^3=
      RN.pressure Q r/(4*RN.horizonTemp Q r) := by
    unfold RN.numberDensity weakEntropyCoefficient waveSlope RN.pressure RN.horizonTemp
    field_simp [qp.ne',rp.ne',(sub_pos.mpr hot).ne',Real.pi_ne_zero,show Real.sqrt 2≠0 by positivity]
    rw [show Real.sqrt 2^4=(Real.sqrt 2^2)^2 by ring,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    ring
  rw [val] at T; apply T.congr; intro n
  rw [atom_rest_weight qp rp (up n) (J n)]
  change shockWeight (RN.numberDensity Q r) (z n)*((RN.entropyPerCharge (P n)-RN.entropyPerCharge Q)/(z n-1)^3)*
    ((z n-1)/u n)^3=shockWeight (RN.numberDensity Q r) (z n)*(RN.entropyPerCharge (P n)-RN.entropyPerCharge Q)/u n^3
  have h:z n-1≠0 := (sub_pos.mpr (zp n)).ne'
  field_simp [(up n).ne',h]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
