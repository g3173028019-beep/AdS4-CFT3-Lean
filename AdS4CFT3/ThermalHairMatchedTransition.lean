import AdS4CFT3.ThermalHairMatchedEnsemble

/-!
# Landau coefficient on the actual fixed-κ thermal family

The previous canonical calculations kept temperature fixed while
reading the Robin coupling selected by the scalar. Here κ is fixed
at its critical value, and one follows moving temperatures *with a
temperature-matched bald reference*. Computing the finite bulk energy
and area entropy on both saddles gives the actual Helmholtz gap and
its order-four coefficient. No second derivative of the implicit
Banach solution or Euclidean on-shell action is assumed.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qFixedSaddleEntropyGap (g γ a : ℝ) : ℝ :=
  qHairEntropy γ (qTR g γ) a-Real.pi*(qMatchedVacuumR g γ (a^2))^2/γ

lemma qMatchedBranch_radii (g γ : ℝ) :
    Tendsto (fun a : ℝ => qFixedR g γ (a^2)) (𝓝[≠]0) (𝓝 1) ∧
    Tendsto (fun a : ℝ => qMatchedVacuumR g γ (a^2)) (𝓝[≠]0) (𝓝 1) :=
  ⟨by simpa only [qFixedR_zero,Function.comp_def] using
    (qFixedR_strict g γ).hasDerivAt.continuousAt.tendsto.comp qSquare_value,
   by simpa only [qMatchedVacuumR_zero,Function.comp_def] using
    (qMatchedVacuumR_jet g γ).continuousAt.tendsto.comp qSquare_value⟩

lemma qMatchedBranch_radius_ratio (g γ : ℝ) :
    Tendsto (fun a : ℝ => (qFixedR g γ (a^2)-qMatchedVacuumR g γ (a^2))/a^2)
      (𝓝[≠]0) (𝓝 (-(qTemperatureCoeff γ)/4)) := by
  simpa only [qFixedR_zero,qMatchedVacuumR_zero,sub_self,sub_zero] using qSqTangent (qMatched_radius_splitting g γ)

/-- On the critical-coupling branch the hair lowers the entropy at the
same temperature by π(1+4 shapeOverlap) a²/2 to leading order. -/
theorem qMatchedBranch_entropy_ratio {γ : ℝ} (Y : γ≠0) (g : ℝ) :
    Tendsto (fun a => qFixedSaddleEntropyGap g γ a/a^2) (𝓝[≠]0) (𝓝 (-(Real.pi*qShapeFactor)/2)) := by
  obtain ⟨H,V⟩ := qMatchedBranch_radii g γ
  have J := (((qMatchedBranch_radius_ratio g γ).mul (H.add V)).const_mul Real.pi).div_const γ
  have B : Real.pi*((-(qTemperatureCoeff γ)/4)*(1+1))/γ= -(Real.pi*qShapeFactor)/2 := by
    rw [shape_temperature_reciprocity]; unfold qShapeFactor; field_simp [Y] <;> ring
  rw [B] at J
  apply J.congr'
  filter_upwards with a
  unfold qFixedSaddleEntropyGap qHairEntropy qTR
  try dsimp
  ring

lemma qMatchedBranch_temperature_ratio (g γ : ℝ) :
    Tendsto (fun a => (qMatchedTemperature g γ a-1/(2*Real.pi))/a^2) (𝓝[≠]0)
      (𝓝 (-(qThermalSteep g γ)/(4*Real.pi))) := by
  have J := (qSqTangent (fixed_thermal_tangent g γ).hasDerivAt).div_const (4*Real.pi)
  rw [qFixedTau_zero] at J
  apply J.congr'
  filter_upwards with a
  unfold qMatchedTemperature
  ring

/-- The finite mass remainder and the logarithmic scheme conversion
are evaluated independently on the actual Banach solution. -/
lemma qMatchedBranch_matter_ratio (g γ : ℝ) (Y : γ≠0) :
    Tendsto (fun a : ℝ => qEvUV (qFixedY g γ (a^2)).2/γ+qFixedP g γ (a^2)/2)
      (𝓝[≠]0) (𝓝 (-(qBareFourth g γ)/4)) := by
  have C := (qFixedY_C1 g γ).continuousAt.tendsto
  have N := (qEvUV.continuous.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp C)).comp qSquare_value
  have ⟨_,P⟩ := qFixedP_strict g γ
  have J := (N.div_const γ).add ((P.hasDerivAt.continuousAt.tendsto.comp qSquare_value).div_const 2)
  rw [qFixedY_zero,qFree_read_mass,qFixedP_zero] at J
  have K : γ*(qFixBase g γ*qShapeOverlap+qBareFourth g γ/4)/γ+qFixBase g γ/2/2=
      -(qBareFourth g γ)/4 := by
    rw [qFixBase]; have B := qShapeFactor_positive.ne'; unfold qShapeFactor at B ⊢
    field_simp [Y,B] <;> ring
  rw [K] at J
  exact J

/-- Equal-temperature **finite** Helmholtz energy difference at fixed
physical κ, evaluated on both exact saddles: ΔF/a⁴ → −B_eff/4. -/
theorem actual_fixed_robin_helmholtz_quartic {μ γ : ℝ} (M : 0<μ) (Y : 0<γ) (g : ℝ) :
    Tendsto (fun a => qFixedSaddleGap μ g γ a/a^4) (𝓝[≠]0) (𝓝 (-(qCanonicalQuartic g γ)/4)) := by
  obtain ⟨H,V⟩ := qMatchedBranch_radii g γ
  have S := qMatchedBranch_radius_ratio g γ
  have N := qMatchedBranch_matter_ratio g γ Y.ne'
  have I : Tendsto (fun a : ℝ => 1/qMatchedVacuumR g γ (a^2)) (𝓝[≠]0) (𝓝 (1/1)) :=
    tendsto_const_nhds.div V one_ne_zero
  have J := (((S.pow 2).mul (((H.const_mul 2).add V).add I)).div_const (4*γ)).add
    ((H.pow 3).mul N)
  have K : (-(qTemperatureCoeff γ)/4)^2*(2*1+1+1/1)/(4*γ)+
      (1:ℝ)^3*(-qBareFourth g γ/4)= -(qCanonicalQuartic g γ)/4 := by
    rw [shape_temperature_reciprocity]; unfold qBareFourth qCanonicalQuartic
    field_simp [Y.ne'] <;> ring
  rw [K] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with a (n : a≠0)
  rw [qFixedSaddleGap_factor M Y.ne']
  try dsimp
  field_simp [n,Y.ne'] <;> ring

/-- In the allowed range including g=0, the actual nonzero hairy
saddle is thermodynamically preferred to the temperature-matched bald
saddle at the same fixed κ. No inference of dynamical stability. -/
theorem actual_fixed_robin_helmholtz_preferred {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, qFixedSaddleGap μ g γ a<0 := by
  have J := (actual_fixed_robin_helmholtz_quartic M Y g).eventually
    (Iio_mem_nhds (show -(qCanonicalQuartic g γ)/4<0 by linarith [qCanonicalQuartic_pos G Y]))
  filter_upwards [J,self_mem_nhdsWithin] with a r (n : a≠0)
  have P : 0<a^4 := lt_of_le_of_ne (by positivity) (Ne.symm (pow_ne_zero 4 n))
  simpa using (div_lt_iff₀ P).mp (show qFixedSaddleGap μ g γ a/a^4<0 from r)

#print axioms qMatchedBranch_entropy_ratio
#print axioms actual_fixed_robin_helmholtz_quartic
#print axioms actual_fixed_robin_helmholtz_preferred
end
end AdS4CFT3.Scalar.Thermal
