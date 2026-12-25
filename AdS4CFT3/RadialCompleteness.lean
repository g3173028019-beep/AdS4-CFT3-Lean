import AdS4CFT3.RadialOrthogonality
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Completeness in the weighted radial L² space
For fixed ℓ and Δ>1/2 the constructed quantized polynomial solutions
form an algebraic basis of all real polynomials, by their exact degrees.
The same polynomials are dense in the actual finite weighted L² space,
using Weierstrass and continuous-function density. Orthogonality is the
weighted Wronskian theorem; this is Hilbert-space density, not a
self-adjoint extension or domain assertion.
-/
namespace AdS4CFT3.RadialCompleteness
open GlobalSpectrum RadialOrthogonality Polynomial MeasureTheory Set
open scoped Polynomial ENNReal Topology
noncomputable section

abbrev I := Set.Icc (0:ℝ) 1

def radialMeasure (Δ : ℝ) (l : ℕ) : Measure I :=
    (Measure.comap Subtype.val volume).withDensity
      (fun x => ENNReal.ofReal (weight Δ l x.val))

theorem radialMeasure_finite (Δ : ℝ) (l : ℕ) (hΔ : 1/2 < Δ) :
    IsFiniteMeasure (radialMeasure Δ l) := by
  have hi : IntegrableOn (weight Δ l) (Icc (0:ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 1)).1
      (weight_integrable Δ l hΔ)
  have h := (integrableOn_iff_comap_subtypeVal (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) 1))).1 hi
  exact isFiniteMeasure_withDensity_ofReal h.hasFiniteIntegral

theorem exact_poly_exists (Δ : ℝ) (l n : ℕ) (hΔ : 1/2<Δ) :
    ∃ p : ℝ[X], p.coeff 0=1 ∧ p.degree=n ∧ pODE Δ l n p := by
  have hΔ0 : 0 < Δ := by linarith
  have hB : 0 < paramB Δ (Δ+l+2*n) l := by unfold paramB; positivity
  obtain ⟨p,h0,hn,htail,hODE⟩ := global_polynomial_exists hB (rfl : Δ+l+2*n = _)
  have hle : p.degree ≤ n := (natDegree_le_iff_coeff_eq_zero.mpr htail).trans_eq rfl |> degree_le_of_natDegree_le
  exact ⟨p,h0,degree_eq_of_le_of_coeff_ne_zero hle hn,hODE⟩

def radialSequence (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) : Polynomial.Sequence ℝ where
    elems' n := Classical.choose (exact_poly_exists Δ l n hΔ)
    degree_eq' n := (Classical.choose_spec (exact_poly_exists Δ l n hΔ)).2.1

theorem radialSequence_ODE (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) (n : ℕ) :
    pODE Δ l n (radialSequence Δ l hΔ n) :=
  (Classical.choose_spec (exact_poly_exists Δ l n hΔ)).2.2

theorem radialSequence_span (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) :
    Submodule.span ℝ (Set.range (radialSequence Δ l hΔ)) = ⊤ :=
  (radialSequence Δ l hΔ).span (fun i => isUnit_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr ((radialSequence Δ l hΔ).ne_zero i)))

theorem radialSequence_orthogonal (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) (n m : ℕ) (hnm : n≠m) :
    ∫ x in (0:ℝ)..1, weight Δ l x*(radialSequence Δ l hΔ n).eval x*
      (radialSequence Δ l hΔ m).eval x = 0 :=
  orthogonal Δ l n m hΔ hnm _ _ (radialSequence_ODE Δ l hΔ n) (radialSequence_ODE Δ l hΔ m)

theorem radialPolynomial_dense (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) :
    let μ := radialMeasure Δ l
    letI : IsFiniteMeasure μ := radialMeasure_finite Δ l hΔ
    DenseRange (fun p : ℝ[X] => (ContinuousMap.toLp 2 μ ℝ) (p.toContinuousMapOn (Icc (0:ℝ) 1))) := by
  let μ := radialMeasure Δ l
  letI : IsFiniteMeasure μ := radialMeasure_finite Δ l hΔ
  have hpoly : DenseRange (Polynomial.toContinuousMapOnAlgHom (Icc (0:ℝ) 1)) := by
    intro f
    rw [← polynomialFunctions_coe]
    exact continuousMap_mem_polynomialFunctions_closure 0 1 f
  exact (ContinuousMap.toLp_denseRange (E := ℝ) (μ := μ) (p := 2) ℝ (by norm_num)).comp
    hpoly (ContinuousLinearMap.continuous _)


/-- The actual chosen global radial polynomial eigenfamily is complete
as a dense linear span in the finite radial weighted L² space. -/
theorem radialSequence_dense_span (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) :
    let μ := radialMeasure Δ l
    letI : IsFiniteMeasure μ := radialMeasure_finite Δ l hΔ
    Dense (Submodule.span ℝ (Set.range (fun n : ℕ =>
      (ContinuousMap.toLp 2 μ ℝ) ((radialSequence Δ l hΔ n).toContinuousMapOn (Icc (0:ℝ) 1)))) :
        Set (Lp ℝ 2 μ)) := by
  let μ := radialMeasure Δ l
  letI : IsFiniteMeasure μ := radialMeasure_finite Δ l hΔ
  let A : ℝ[X] →ₗ[ℝ] Lp ℝ 2 μ :=
    (ContinuousMap.toLp 2 μ ℝ).toLinearMap.comp
      (Polynomial.toContinuousMapOnAlgHom (Icc (0:ℝ) 1)).toLinearMap
  have hspan := congrArg (Submodule.map A) (radialSequence_span Δ l hΔ)
  rw [Submodule.map_span, Submodule.map_top, ← Set.range_comp] at hspan
  change Dense (Submodule.span ℝ (Set.range (A ∘ radialSequence Δ l hΔ)) :
    Set (Lp ℝ 2 μ))
  rw [hspan, LinearMap.coe_range]
  exact radialPolynomial_dense Δ l hΔ


theorem radialSequence_L2_inner (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) (n m : ℕ) :
    let μ := radialMeasure Δ l
    letI : IsFiniteMeasure μ := radialMeasure_finite Δ l hΔ
    inner ℝ ((ContinuousMap.toLp 2 μ ℝ) ((radialSequence Δ l hΔ n).toContinuousMapOn (Icc (0:ℝ) 1)))
      ((ContinuousMap.toLp 2 μ ℝ) ((radialSequence Δ l hΔ m).toContinuousMapOn (Icc (0:ℝ) 1))) =
      ∫ x in (0:ℝ)..1, weight Δ l x*(radialSequence Δ l hΔ n).eval x*(radialSequence Δ l hΔ m).eval x := by
  let μ := radialMeasure Δ l
  letI : IsFiniteMeasure μ := radialMeasure_finite Δ l hΔ
  change inner ℝ ((ContinuousMap.toLp 2 μ ℝ) ((radialSequence Δ l hΔ n).toContinuousMapOn (Icc (0:ℝ) 1)))
    ((ContinuousMap.toLp 2 μ ℝ) ((radialSequence Δ l hΔ m).toContinuousMapOn (Icc (0:ℝ) 1))) =
      ∫ x in (0:ℝ)..1, weight Δ l x*(radialSequence Δ l hΔ n).eval x*(radialSequence Δ l hΔ m).eval x
  rw [ContinuousMap.inner_toLp]
  simp only [Polynomial.toContinuousMapOn_apply]
  change (∫ x : I, (radialSequence Δ l hΔ m).eval x.val *
      (radialSequence Δ l hΔ n).eval x.val ∂μ) =
      ∫ x in (0:ℝ)..1, weight Δ l x*(radialSequence Δ l hΔ n).eval x*(radialSequence Δ l hΔ m).eval x
  unfold μ radialMeasure
  have hmeas : Measurable (fun x : I => ENNReal.ofReal (weight Δ l x.val)) := by
    unfold weight
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hmeas (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have hpos (x : I) : 0 ≤ weight Δ l x.val := by
    unfold weight
    exact mul_nonneg (Real.rpow_nonneg x.property.1 _) (Real.rpow_nonneg (sub_nonneg.mpr x.property.2) _)
  simp only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul]
  rw [integral_subtype_comap measurableSet_Icc
    (fun x : ℝ => weight Δ l x*((radialSequence Δ l hΔ m).eval x*(radialSequence Δ l hΔ n).eval x))]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  congr 1
  funext x; ring


theorem radialSequence_L2_orthogonal (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) (n m : ℕ) (hnm : n≠m) :
    let μ := radialMeasure Δ l
    letI : IsFiniteMeasure μ := radialMeasure_finite Δ l hΔ
    inner ℝ ((ContinuousMap.toLp 2 μ ℝ) ((radialSequence Δ l hΔ n).toContinuousMapOn (Icc (0:ℝ) 1)))
      ((ContinuousMap.toLp 2 μ ℝ) ((radialSequence Δ l hΔ m).toContinuousMapOn (Icc (0:ℝ) 1))) = 0 := by
  dsimp only
  rw [radialSequence_L2_inner]
  exact radialSequence_orthogonal Δ l hΔ n m hnm

theorem radialSequence_at_zero (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) (n : ℕ) :
    (radialSequence Δ l hΔ n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero]
  exact (Classical.choose_spec (exact_poly_exists Δ l n hΔ)).1

theorem radial_norm_positive (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) (n : ℕ) :
    0 < ∫ x in (0:ℝ)..1, weight Δ l x*((radialSequence Δ l hΔ n).eval x)^2 := by
  let p := radialSequence Δ l hΔ n
  let f : ℝ → ℝ := fun x => weight Δ l x*(p.eval x)^2
  have hi : IntervalIntegrable f volume 0 1 :=
    (weight_integrable Δ l hΔ).mul_continuousOn (p.differentiable.continuous.pow 2).continuousOn
  have h0 : p.eval 0 = 1 := radialSequence_at_zero Δ l hΔ n
  have hne : ∀ᶠ x in 𝓝 (0:ℝ), p.eval x ≠ 0 :=
    p.differentiable.continuous.continuousAt.eventually_ne (by simp [h0])
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hne
  let δ := min ε 1
  have hδ : 0<δ := lt_min hε (by norm_num)
  have hsubset : Ioo (0:ℝ) δ ⊆ Function.support f ∩ Ioc (0:ℝ) 1 := by
    intro x hx
    have hx1 : x < 1 := hx.2.trans_le (min_le_right _ _)
    have hxε : x < ε := hx.2.trans_le (min_le_left _ _)
    have hp0 : p.eval x ≠ 0 := hball (by rwa [Real.dist_eq,sub_zero,abs_of_pos hx.1])
    have hw : 0 < weight Δ l x := by
      unfold weight
      exact mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (by linarith) _)
    exact ⟨(mul_pos hw (sq_pos_of_ne_zero hp0)).ne',hx.1,hx1.le⟩
  have hf : 0 ≤ᵐ[volume.restrict (uIoc (0:ℝ) 1)] f := by
    rw [uIoc_of_le (by norm_num : (0:ℝ)≤1)]
    change ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), 0 ≤ f x
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with x hx
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
      (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)) (sq_nonneg _)
  exact (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hf hi).2
    ⟨by norm_num, ((Measure.measure_Ioo_pos _).mpr hδ).trans_le (measure_mono hsubset)⟩


def radialVector (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) (n : ℕ) :
    Lp ℝ 2 (radialMeasure Δ l) :=
  letI : IsFiniteMeasure (radialMeasure Δ l) := radialMeasure_finite Δ l hΔ
  (ContinuousMap.toLp 2 (radialMeasure Δ l) ℝ)
    ((radialSequence Δ l hΔ n).toContinuousMapOn (Icc (0:ℝ) 1))

theorem radialVector_nonzero (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) (n : ℕ) :
    radialVector Δ l hΔ n ≠ 0 := by
  intro hz
  have h : inner ℝ (radialVector Δ l hΔ n) (radialVector Δ l hΔ n) =
      ∫ x in (0:ℝ)..1, weight Δ l x*(radialSequence Δ l hΔ n).eval x*
        (radialSequence Δ l hΔ n).eval x := radialSequence_L2_inner Δ l hΔ n n
  rw [hz,inner_zero_left] at h
  have hi := radial_norm_positive Δ l hΔ n
  have heq : (fun x => weight Δ l x*(radialSequence Δ l hΔ n).eval x*
      (radialSequence Δ l hΔ n).eval x) =
      fun x=>weight Δ l x*((radialSequence Δ l hΔ n).eval x)^2 := by funext x; ring
  rw [heq] at h
  linarith

def normalizedRadial (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) (n : ℕ) :
    Lp ℝ 2 (radialMeasure Δ l) :=
  ‖radialVector Δ l hΔ n‖⁻¹ • radialVector Δ l hΔ n

theorem normalizedRadial_orthonormal (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) :
    Orthonormal ℝ (normalizedRadial Δ l hΔ) := by
  constructor
  · intro n
    unfold normalizedRadial
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (radialVector_nonzero Δ l hΔ n))
  · intro n m hnm
    unfold normalizedRadial
    have h : inner ℝ (radialVector Δ l hΔ n) (radialVector Δ l hΔ m) = 0 :=
      radialSequence_L2_orthogonal Δ l hΔ n m hnm
    simp [inner_smul_left,inner_smul_right,h]

theorem normalizedRadial_span (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) :
    Submodule.span ℝ (Set.range (normalizedRadial Δ l hΔ)) =
    Submodule.span ℝ (Set.range (radialVector Δ l hΔ)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨n,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))
  · apply Submodule.span_le.mpr
    rintro x ⟨n,rfl⟩
    have hmem : normalizedRadial Δ l hΔ n ∈ Submodule.span ℝ (Set.range (normalizedRadial Δ l hΔ)) :=
      Submodule.subset_span (Set.mem_range_self n)
    have h := Submodule.smul_mem _ ‖radialVector Δ l hΔ n‖ hmem
    simpa [normalizedRadial,smul_smul,mul_inv_cancel₀
      (norm_ne_zero_iff.mpr (radialVector_nonzero Δ l hΔ n))] using h

theorem normalizedRadial_dense (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) :
    Dense (Submodule.span ℝ (Set.range (normalizedRadial Δ l hΔ)) :
      Set (Lp ℝ 2 (radialMeasure Δ l))) := by
  rw [normalizedRadial_span]
  exact radialSequence_dense_span Δ l hΔ

/-- An actual countable Hilbert basis of the radial weighted L² space,
obtained by normalizing the polynomial eigenmodes. -/
def radialHilbertBasis (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (radialMeasure Δ l)) := by
  refine HilbertBasis.mk (normalizedRadial_orthonormal Δ l hΔ) ?_
  rw [← SetLike.coe_subset_coe]
  change (Set.univ : Set (Lp ℝ 2 (radialMeasure Δ l))) ⊆ closure ((Submodule.span ℝ (Set.range (normalizedRadial Δ l hΔ))) : Set (Lp ℝ 2 (radialMeasure Δ l)))
  rw [(normalizedRadial_dense Δ l hΔ).closure_eq]

end
end AdS4CFT3.RadialCompleteness
#print axioms AdS4CFT3.RadialCompleteness.radialPolynomial_dense

#print axioms AdS4CFT3.RadialCompleteness.radialSequence_dense_span

#print axioms AdS4CFT3.RadialCompleteness.radialSequence_L2_orthogonal

#print axioms AdS4CFT3.RadialCompleteness.radial_norm_positive

#print axioms AdS4CFT3.RadialCompleteness.radialHilbertBasis
