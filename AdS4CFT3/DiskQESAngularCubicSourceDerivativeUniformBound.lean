import AdS4CFT3.DiskQESAngularInfiniteWeightedCubicSourceJets

/-!
# Actual physical weighted cubic angular derivative has a global bound
The literal derivative is a cubic polynomial in two
weighted first jets and their angular derivatives. The
true global first-jet energy bound and the stronger
summable n_i M_i second-jet envelope imply a uniform
3 B² D bound on each physical weighted source derivative,
including the degenerating radial and angular weights.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

theorem weighted_cubic_component_derivative_bound {t r a R A B D : ℝ}
    (T : t∈Icc (0:ℝ) 1) (B0 : 0≤B) (D0 : 0≤D)
    (rB : |r|≤B) (aB : |a|≤B) (RB : |R|≤D) (AB : |A|≤D):
    |weightedCubicRDerivative t r a R A|≤3*B^2*D ∧
      |weightedCubicADerivative t r a R A|≤3*B^2*D := by
  have Q:t^2≤1:=pow_le_one₀ T.1 T.2
  have A0:|r*R+a*A|≤2*B*D:=by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have X:=mul_le_mul rB RB (abs_nonneg _) B0
    have Y:=mul_le_mul aB AB (abs_nonneg _) B0
    linarith only [X,Y]
  have B1:r^2+a^2≤2*B^2:=by
    have X: r^2≤B^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) B0).mpr rB
    have Y: a^2≤B^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) B0).mpr aB
    linarith only [X,Y]
  have P0:|t^2*(r*R+a*A)|≤2*B*D:=by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul Q A0 (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (by ring)
  have P1:|t^2*(r^2+a^2)/2|≤B^2:=by
    rw [abs_of_nonneg (by positivity)]
    have X:=mul_le_mul Q B1 (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num : (0:ℝ)≤1)
    linarith only [X]
  constructor
  · unfold weightedCubicRDerivative
    apply (abs_add_le _ _).trans
    rw [abs_mul (t^2*(r*R+a*A)) r,abs_mul (t^2*(r^2+a^2)/2) R]
    have X:=mul_le_mul P0 rB (abs_nonneg _) (by positivity:0≤2*B*D)
    have Y:=mul_le_mul P1 RB (abs_nonneg _) (sq_nonneg _)
    nlinarith only [X,Y]
  · unfold weightedCubicADerivative
    apply (abs_add_le _ _).trans
    rw [abs_mul (t^2*(r*R+a*A)) a,abs_mul (t^2*(r^2+a^2)/2) A]
    have X:=mul_le_mul P0 aB (abs_nonneg _) (by positivity:0≤2*B*D)
    have Y:=mul_le_mul P1 AB (abs_nonneg _) (sq_nonneg _)
    nlinarith only [X,Y]

theorem actual_infinite_cubic_source_angular_derivative_uniform {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (S : Summable (fun i=>(n i:ℝ)*M i))
    {x : ℝ×ℝ} (X : x.1∈Ioo (0:ℝ) 1):
    let h:=infiniteClosedGraph n α j
    let B:=sqrt (2*infinitePhysicalEnergySup a b c M)
    let D:=sqrt (infinitePhysicalEnergySup a b c (fun i=>(n i:ℝ)*M i))
    |actualAngularDerivative (cubicWeightedRadialSource h) x|≤3*B^2*D ∧
      |actualAngularDerivative (cubicWeightedAngularSource h) x|≤3*B^2*D := by
  dsimp only
  let B:=sqrt (2*infinitePhysicalEnergySup a b c M)
  let D:=sqrt (infinitePhysicalEnergySup a b c (fun i=>(n i:ℝ)*M i))
  let h:=infiniteClosedGraph n α j
  have E0:=uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior
  have B0:0≤2*infinitePhysicalEnergySup a b c M:=mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) E0)
  have D0:0≤ infinitePhysicalEnergySup a b c (fun i=>(n i:ℝ)*M i):=mul_nonneg (sq_nonneg _) E0
  have P:0≤radialWeight x.1:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).le
  have W:0≤angularWeight x.1:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
  have E:=actual_infinite_quad_uniform_bound H α X
  unfold fullQuad measuredGraphR measuredGraphA quadratic at E
  rw [infinite_closed_radial_eq n α j X x.2,infinite_closed_angular_eq n α j X x.2,
    infinite_radial_graph_eq H.smooth α X x.2,infinite_angular_graph_eq H.smooth α X x.2] at E
  have EB:radialWeight x.1*(infiniteModeR n α j x.1 x.2)^2+
      angularWeight x.1*(infiniteModeA n α j x.1 x.2)^2≤2*infinitePhysicalEnergySup a b c M:=by
    linarith only [E]
  have R:|leadingWeightedR n α j x.1 x.2|≤B:=by
    apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
    unfold leadingWeightedR
    rw [sq_abs,mul_pow,sq_sqrt P,sq_sqrt B0]
    linarith only [EB,mul_nonneg W (sq_nonneg (infiniteModeA n α j x.1 x.2))]
  have A:|leadingWeightedA n α j x.1 x.2|≤B:=by
    apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
    unfold leadingWeightedA
    rw [sq_abs,mul_pow,sq_sqrt W,sq_sqrt B0]
    linarith only [EB,mul_nonneg P (sq_nonneg (infiniteModeR n α j x.1 x.2))]
  obtain ⟨RA,AA⟩:=actual_infinite_weighted_angular_jet_bound H α S X x.2
  have RR:|leadingWeightedRA n α j x.1 x.2|≤D:=by
    apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
    unfold leadingWeightedRA
    rw [sq_abs,mul_pow,sq_sqrt P,sq_sqrt D0]
    exact RA
  have AR:|leadingWeightedAA n α j x.1 x.2|≤D:=by
    apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
    unfold leadingWeightedAA
    rw [sq_abs,mul_pow,sq_sqrt W,sq_sqrt D0]
    exact AA
  have J:=weighted_cubic_component_derivative_bound (Ioo_subset_Icc_self X) (sqrt_nonneg _) (sqrt_nonneg _) R A RR AR
  obtain ⟨DR,DA⟩:=actual_weighted_cubic_source_angular_derivatives H.smooth α X x.2
  change |deriv (fun θ=>cubicWeightedRadialSource h (x.1,θ)) x.2|≤_ ∧
    |deriv (fun θ=>cubicWeightedAngularSource h (x.1,θ)) x.2|≤_
  rw [DR.deriv,DA.deriv]
  exact J

#print axioms actual_infinite_cubic_source_angular_derivative_uniform
end AdS4CFT3.DiskQES.Angular
