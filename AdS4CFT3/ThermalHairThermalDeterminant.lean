import AdS4CFT3.ThermalHairCriticalCrossResponse
import AdS4CFT3.ThermalHairSusceptibilityRatio

/-!
# Critical determinant of the static thermodynamic response matrix

The entropy–temperature coefficient comes from the *total* horizon
area of the ordered saddle, not just its difference to a vacuum at
the same temperature. It competes with the divergent mixed response
and the scalar susceptibility. Their leading determinant stays
positive; its residue simplifies to π²/(γ B_can). Merely checking
the two diagonal susceptibilities would miss the cross subtraction.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qOrderedEntropyS (g γ s : ℝ) := Real.pi*(qFixedR g γ s)^2/γ
def qOrderedEntropy (g γ a : ℝ) := qOrderedEntropyS g γ (a^2)
def qOrderedST (g γ a : ℝ) := deriv (qOrderedEntropy g γ) a/deriv (qMatchedTemperature g γ) a

lemma qOrderedEntropyS_jet (g γ : ℝ) : ContDiffAt ℝ 1 (qOrderedEntropyS g γ) 0 ∧
    HasDerivAt (qOrderedEntropyS g γ) (Real.pi*qFixBase g γ/γ) 0 := by
  refine ⟨(contDiffAt_const.mul ((qFixedR_C1 g γ).pow 2)).div_const γ,?_⟩
  apply ((((qFixedR_strict g γ).hasDerivAt.fun_pow 2).const_mul Real.pi).div_const γ).congr_deriv
  rw [qFixedR_zero]; norm_num; ring

lemma qOrdered_entropy_velocity (g γ : ℝ) :
    Tendsto (fun a=>deriv (qOrderedEntropy g γ) a/a) (𝓝[≠]0) (𝓝 (2*Real.pi*qFixBase g γ/γ)) := by
  obtain ⟨F,Z⟩:=qOrderedEntropyS_jet g γ
  have J:=(qThermalDeriv_cont F).tendsto.comp qSquare_value
  rw [Z.deriv] at J
  have K:=J.const_mul 2; rw [show 2*(Real.pi*qFixBase g γ/γ)=2*Real.pi*qFixBase g γ/γ by ring] at K
  apply K.congr'; filter_upwards [qSquare_value.eventually (F.eventually (by decide)),self_mem_nhdsWithin] with a D n
  have H:= (D.differentiableAt one_ne_zero).hasDerivAt.comp a ((hasDerivAt_id' a).fun_pow 2)
  rw [show deriv (qOrderedEntropy g γ) a=_ from H.deriv]
  simp only [Function.comp_apply]; field_simp [show a≠0 from n]; ring

theorem actual_total_entropy_temperature_response {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    Tendsto (qOrderedST g γ) (𝓝[≠]0) (𝓝 (-(4*Real.pi^2)*qFixBase g γ/(γ*qThermalSteep g γ))) := by
  have V:=(qOrdered_entropy_velocity g γ).div (qThermalSlope_normalized g γ)
    (div_ne_zero (neg_ne_zero.mpr (qThermalSteep_positive G Y).ne') (by positivity))
  have H : (2*Real.pi*qFixBase g γ/γ)/(-(qThermalSteep g γ)/(2*Real.pi))=
      -(4*Real.pi^2)*qFixBase g γ/(γ*qThermalSteep g γ) := by field_simp [Y.ne',(qThermalSteep_positive G Y).ne',Real.pi_ne_zero] <;> ring
  rw [H] at V; apply V.congr'
  filter_upwards [self_mem_nhdsWithin] with a n
  simp [qOrderedST,div_eq_mul_inv,show a≠0 from n,field]

def qThermodynamicDet (g γ a : ℝ) :=
  qOrderedST g γ a*qIsothermalSusceptibility g γ a-(qOrderedCross g γ a)^2

lemma qResponseDet_identity {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    (-(4*Real.pi^2)*qFixBase g γ/(γ*qThermalSteep g γ))*(2*qCanonicalQuartic g γ)⁻¹-
      (-(2*Real.pi)/qThermalSteep g γ)^2=Real.pi^2/(γ*qCanonicalQuartic g γ) := by
  have C:=(qCanonicalQuartic_pos G Y).ne'
  have H:=qBare_canonical_difference g γ
  unfold qFixBase qThermalSteep
  field_simp [C,Y.ne',qShapeFactor_positive.ne']
  linear_combination (norm:=ring_nf) 16*H

/-- Critical positivity after subtracting the square of the full mixed
susceptibility, not a product of independent uncoupled modes. -/
theorem actual_thermodynamic_determinant_pole {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    Tendsto (fun a=>a^2*qThermodynamicDet g γ a) (𝓝[≠]0) (𝓝 (Real.pi^2/(γ*qCanonicalQuartic g γ))) := by
  have L:=((actual_total_entropy_temperature_response G Y).mul (actual_ordered_isothermal_pole G Y)).sub
    ((actual_ordered_cross_pole G Y).pow 2)
  rw [qResponseDet_identity G Y] at L; apply L.congr'
  filter_upwards with a; unfold qThermodynamicDet; ring

theorem actual_thermodynamic_response_positive {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, 0<qThermodynamicDet g γ a ∧
      ∀ t j : ℝ, t≠0 ∨ j≠0 →
      0<qOrderedST g γ a*t^2+2*qOrderedCross g γ a*t*j+qIsothermalSusceptibility g γ a*j^2 := by
  have P:=(actual_thermodynamic_determinant_pole G Y).eventually
    (Ioi_mem_nhds (div_pos (sq_pos_of_pos Real.pi_pos) (mul_pos Y (qCanonicalQuartic_pos G Y))))
  filter_upwards [P,eventually_nhdsWithin_of_eventually_nhds (qIso_slope_positive G Y),self_mem_nhdsWithin] with a V S n
  have A : a≠0 := n
  have D:=pos_of_mul_pos_right (show 0<a^2*qThermodynamicDet g γ a from V) (sq_nonneg a)
  have B : 0<qIsothermalSusceptibility g γ a := div_pos S.1 (mul_pos (sq_pos_of_ne_zero A) S.2)
  refine ⟨D,?_⟩; intro t j nz
  by_cases Z : t=0
  · subst t; simpa using mul_pos B (sq_pos_of_ne_zero (nz.resolve_left (not_not_intro rfl)))
  · have K:=add_pos_of_pos_of_nonneg (mul_pos D (sq_pos_of_ne_zero Z))
        (sq_nonneg (qOrderedCross g γ a*t+qIsothermalSusceptibility g γ a*j))
    have E : qThermodynamicDet g γ a*t^2+(qOrderedCross g γ a*t+qIsothermalSusceptibility g γ a*j)^2=
        qIsothermalSusceptibility g γ a*(qOrderedST g γ a*t^2+2*qOrderedCross g γ a*t*j+qIsothermalSusceptibility g γ a*j^2) := by
      unfold qThermodynamicDet; ring
    rw [E] at K; exact pos_of_mul_pos_right K B.le

/-- Express the mixed residue in prescribed temperature rather than
amplitude. This detects a square-root divergence on the positive
ordered branch, whereas the diagonal response diverges as 1/d. -/
theorem actual_prescribed_cross_half_pole {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    Tendsto (fun d=>sqrt d*qOrderedCross g γ (qThermAmplitude G Y d)) (𝓝[>]0)
      (𝓝 (-(2*Real.pi)/sqrt (qThermalSteep g γ))) := by
  have P:=qThermalSteep_positive G Y
  have J:=(actual_ordered_cross_pole G Y).comp ((qThermAmplitude_limit G Y).mono_right (nhdsGT_le_nhdsNE 0))
  have U:=J.div (thermal_square_root_law G Y) (one_div_ne_zero (Real.sqrt_pos.mpr P).ne')
  have V : (-(2*Real.pi)/qThermalSteep g γ)/(1/sqrt (qThermalSteep g γ))= -(2*Real.pi)/sqrt (qThermalSteep g γ) := by
    field_simp [P.ne',(Real.sqrt_pos.mpr P).ne']; nlinarith [Real.sq_sqrt P.le]
  rw [V] at U; apply U.congr'
  filter_upwards [(qThermAmplitude_limit G Y).eventually self_mem_nhdsWithin,self_mem_nhdsWithin] with d h u
  have A:=(show 0<qThermAmplitude G Y d from h).ne'
  have D:=(Real.sqrt_pos.mpr (show 0<d from u)).ne'
  simp [Function.comp_apply,div_eq_mul_inv,mul_inv_rev,A,D,field]

#print axioms actual_thermodynamic_determinant_pole
#print axioms actual_thermodynamic_response_positive
#print axioms actual_prescribed_cross_half_pole
end
end AdS4CFT3.Scalar.Thermal
