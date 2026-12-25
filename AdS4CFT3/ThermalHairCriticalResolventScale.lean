import AdS4CFT3.ThermalHairSusceptibilityDisk

/-!
# Uniform critical gain on cones of the retarded Laplace half-plane

The gap extracted from the finite-hair static tangent vanishes like
2 b₄ a². Combining that *physical* coefficient with the dynamical
passivity disk yields a quantitative uniform bound on a²χ(z) for
all Re(z)>0 with |Im(z)|≤C Re(z), rather than just for one fixed
positive Laplace frequency. No estimate on the imaginary axis and no
divergence/saturation at a fixed nonzero frequency are inferred.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

lemma qDriven_conical_gain {s ω C κ a b G : ℝ} {x y : QBFTrace} (B : QDrivenResponseBound G s ω κ x y)
    (S : 0<s) (b0 : 0<b) (bG : b*a^2≤G) (cone : |ω|≤C*s) :
    b^2*a^4*qDrivenResponseNorm κ x y≤1+C^2 := by
  have N:0≤qDrivenResponseNorm κ x y:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  have l:=mul_le_mul_of_nonneg_left bG S.le
  have lp:=mul_nonneg S.le (mul_nonneg b0.le (sq_nonneg a))
  have h:=(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lp l 2) N).trans B.gain
  have w:=pow_le_pow_left₀ (abs_nonneg ω) cone 2
  rw [sq_abs] at w
  apply le_of_mul_le_mul_left (a:=s^2) _ (sq_pos_of_pos S)
  nlinarith only [h,w]

theorem actual_ordered_scaled_gain {μ g γ b : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ)
    (b0 : 0<b) (b4 : b<2*qBareFourth g γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∀ {s ω C ah bh : ℝ} {mx my zx zy u v : ℝ→ℝ} {x y : QBFTrace},0<s → |ω|≤C*s →
      QOrderedLorentzMode g γ a s ω mx my zx zy u v →
      QArealIngoingPair (qTR g γ a) s ω (qThermalHessianD g γ a) (qThermalHessianF g γ a) u v ah bh →
      QBFScalarTraceAt μ u x → QBFScalarTraceAt μ v y → 0<qMixedDriveSquare (qCritical μ) x y →
      b^2*a^4*qDrivenResponseNorm (qCritical μ) x y≤1+C^2 := by
  have T:=(fixed_boundary_transverse_scaled_gap M g γ).eventually (Ioi_mem_nhds b4)
  filter_upwards [T,fixed_boundary_transverse_gap M g γ,self_mem_nhdsWithin,actual_ordered_dynamical_response_disk M G Y]
    with a lower gap n disk
  intro s ω C ah bh mx my zx zy u v x y S cone Q I X V drive
  have p:=sq_pos_of_ne_zero (show a≠0 from n)
  have cost := ((lt_div_iff₀ p).mp lower).le
  rw [gap] at cost
  exact qDriven_conical_gain (disk S Q I X V drive) S b0 cost cone

#print axioms actual_ordered_scaled_gain
end
end AdS4CFT3.Scalar.Thermal
