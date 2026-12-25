import AdS4CFT3.RadialCompleteness
import AdS4CFT3.HilbertDiagonal

/-!
# Self-adjoint radial spectral realization
The actual weighted Sturm–Liouville differential expression on
polynomials is a core of the spectral diagonal realization associated
with the previously proved radial Hilbert basis. The spectral domain
is eigenvalue-weighted square summability; the result does not assert
that every possible boundary condition yields this extension.
-/
namespace AdS4CFT3.RadialHamiltonian
open RadialOrthogonality RadialCompleteness GlobalSpectrum Polynomial MeasureTheory
open scoped ENNReal Polynomial LinearPMap Topology
noncomputable section

abbrev H (Δ : ℝ) (l : ℕ) := Lp ℝ 2 (radialMeasure Δ l)

def op (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) : H Δ l →ₗ.[ℝ] H Δ l :=
  HilbertDiagonal.operator (radialHilbertBasis Δ l hΔ) (eigen Δ l)

theorem selfAdjoint (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) : IsSelfAdjoint (op Δ l hΔ) :=
  HilbertDiagonal.operator_selfAdjoint _ _

theorem closed (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) : (op Δ l hΔ).IsClosed :=
  (selfAdjoint Δ l hΔ).isClosed

theorem basis_eq (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) (n : ℕ) :
    radialHilbertBasis Δ l hΔ n = normalizedRadial Δ l hΔ n := by
  unfold radialHilbertBasis
  rw [HilbertBasis.coe_mk]

/-- Minus the polynomial Jacobi differential operator with positive
eigenvalues n(n+l+Δ). -/
def differential (Δ : ℝ) (l : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := -(X*(1-X)*p.derivative.derivative +
    (C ((l:ℝ)+3/2)-C ((l:ℝ)+Δ+1)*X)*p.derivative)
  map_add' p q := by simp [map_add,mul_add]; ring
  map_smul' a p := by
    simp [smul_eq_C_mul,RingHom.id_apply,Polynomial.derivative_mul]
    ring

theorem differential_eigen (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) (n : ℕ) :
    differential Δ l (radialSequence Δ l hΔ n) =
      eigen Δ l n • radialSequence Δ l hΔ n := by
  have h := radialSequence_ODE Δ l hΔ n
  unfold pODE hyperOp paramA paramB paramC at h
  unfold differential eigen
  simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_C_mul]
  have h1 : (Δ+(l:ℝ)-(Δ+l+2*n))/2 = -(n:ℝ) := by ring
  have h2 : (Δ+(l:ℝ)+(Δ+l+2*n))/2 = Δ+l+n := by ring
  rw [h1,h2] at h
  rw [show -(n:ℝ)+(Δ+l+n)+1=(l:ℝ)+Δ+1 by ring,
      show -(n:ℝ)*(Δ+l+n) = -((n:ℝ)*(n+l+Δ)) by ring, map_neg] at h
  linear_combination -h

def polyToL2 (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) : ℝ[X] →ₗ[ℝ] H Δ l :=
  letI : IsFiniteMeasure (radialMeasure Δ l) := radialMeasure_finite Δ l hΔ
  (ContinuousMap.toLp 2 (radialMeasure Δ l) ℝ).toLinearMap.comp
      (Polynomial.toContinuousMapOnAlgHom (Set.Icc (0:ℝ) 1)).toLinearMap

theorem eigen_graph (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) (n : ℕ) :
    (radialVector Δ l hΔ n, eigen Δ l n • radialVector Δ l hΔ n) ∈ (op Δ l hΔ).graph := by
  let b := radialHilbertBasis Δ l hΔ
  let x : (op Δ l hΔ).domain := ⟨b n,HilbertDiagonal.vector_mem b (eigen Δ l) n⟩
  have hx : ((x : H Δ l), op Δ l hΔ x) ∈ (op Δ l hΔ).graph :=
    (op Δ l hΔ).mem_graph x
  have he : op Δ l hΔ x = eigen Δ l n • b n :=
    HilbertDiagonal.vector_eigen b (eigen Δ l) n
  rw [he] at hx
  have hb : b n = normalizedRadial Δ l hΔ n := basis_eq Δ l hΔ n
  change (b n,eigen Δ l n • b n) ∈ _ at hx
  rw [hb] at hx
  have h := Submodule.smul_mem (op Δ l hΔ).graph ‖radialVector Δ l hΔ n‖ hx
  have hn := norm_ne_zero_iff.mpr (radialVector_nonzero Δ l hΔ n)
  have heq : ‖radialVector Δ l hΔ n‖ * (eigen Δ l n * ‖radialVector Δ l hΔ n‖⁻¹) = eigen Δ l n := by
    field_simp
  simpa only [normalizedRadial,Prod.smul_mk,smul_smul,mul_inv_cancel₀ hn,one_smul,heq] using h

theorem polynomial_core_agreement (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) (p : ℝ[X]) :
    (polyToL2 Δ l hΔ p, polyToL2 Δ l hΔ (differential Δ l p)) ∈ (op Δ l hΔ).graph := by
  let A := polyToL2 Δ l hΔ
  let S := (op Δ l hΔ).graph.comap (A.prod (A.comp (differential Δ l)))
  have hspan : Submodule.span ℝ (Set.range (radialSequence Δ l hΔ)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    change (A (radialSequence Δ l hΔ n), A (differential Δ l (radialSequence Δ l hΔ n))) ∈ (op Δ l hΔ).graph
    rw [differential_eigen, map_smul]
    exact eigen_graph Δ l hΔ n
  rw [radialSequence_span] at hspan
  exact hspan (Submodule.mem_top : p ∈ ⊤)


/-- The actual graph of the polynomial Jacobi differential expression
is dense in the self-adjoint spectral graph (graph norm core), not only
in the ambient L² space. -/
def polynomialGraph (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) :
    Submodule ℝ (H Δ l × H Δ l) :=
  let A := polyToL2 Δ l hΔ
  (A.prod (A.comp (differential Δ l))).range

theorem polynomial_graph_closure (Δ : ℝ) (l : ℕ) (hΔ : 1/2<Δ) :
    (polynomialGraph Δ l hΔ).topologicalClosure = (op Δ l hΔ).graph := by
  let b := radialHilbertBasis Δ l hΔ
  let A := polyToL2 Δ l hΔ
  have hsub : polynomialGraph Δ l hΔ ≤ (op Δ l hΔ).graph := by
    intro x hx
    obtain ⟨p,rfl⟩ := hx
    exact polynomial_core_agreement Δ l hΔ p
  have hspan : Submodule.span ℝ (Set.range (fun n => (b n,eigen Δ l n • b n))) ≤
      polynomialGraph Δ l hΔ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    change (b n,eigen Δ l n • b n) ∈ _
    let a := ‖radialVector Δ l hΔ n‖⁻¹
    refine ⟨a • radialSequence Δ l hΔ n,?_⟩
    change (A (a • radialSequence Δ l hΔ n), A (differential Δ l (a • radialSequence Δ l hΔ n))) = _
    rw [map_smul,map_smul,differential_eigen,map_smul,map_smul]
    change (a • radialVector Δ l hΔ n,a • (eigen Δ l n • radialVector Δ l hΔ n)) =
      (b n,eigen Δ l n • b n)
    rw [show b n = normalizedRadial Δ l hΔ n from basis_eq Δ l hΔ n]
    simp [normalizedRadial,a,smul_smul,mul_comm]
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _ hsub (closed Δ l hΔ)
  · rw [show op Δ l hΔ = HilbertDiagonal.operator b (eigen Δ l) from rfl,
      HilbertDiagonal.eigen_graph_core]
    exact Submodule.topologicalClosure_mono hspan

end
end AdS4CFT3.RadialHamiltonian
#print axioms AdS4CFT3.RadialHamiltonian.selfAdjoint
#print axioms AdS4CFT3.RadialHamiltonian.polynomial_core_agreement

#print axioms AdS4CFT3.RadialHamiltonian.polynomial_graph_closure
