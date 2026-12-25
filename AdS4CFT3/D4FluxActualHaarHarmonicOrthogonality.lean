import AdS4CFT3.D4FluxActualHaarFormHilbertRestriction
import AdS4CFT3.D4FluxAmbientScalarOrbitalCasimir
import AdS4CFT3.D4FluxActualFormRadialHarmonicDecomposition
import AdS4CFT3.D4FluxActualFormHarmonicRank

/-! # Genuine orthogonal complete scalar-degree harmonic layers of angular forms

The actual exterior Hilbert pairing is a finite sum of true Haar
scalar pairings. Scalar rotation Green transfers componentwise to
the actual tensor polynomial orbit, and the scalar orbital
Casimir is symmetric. Its eigenvalue on every true homogeneous
harmonic degree is −n(n+6), so distinct degree layers are
orthogonal. The actual radial harmonic decomposition and dense
polynomial restrictions make the direct orthogonal sum dense in
the full grade-p angular L² Hilbert space. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarHarmonicOrthogonality
open D4FluxAmbientFormOscillator (Axis End degree euler lap)
open D4FluxActualAmbientExteriorForms (P Form actual)
open D4FluxActualAmbientHodgeStar (S)
open D4FluxActualAmbientFormEvaluation (coeff)
open D4FluxActualHaarFormHilbertRestriction (Grade H coordinates restrict restrict_coordinate
  coeff_coordinate coeff_derivative restrict_radius polynomial_restriction_dense build build_grade)
open D4FluxAmbientScalarOrbitalCasimir (orbital orbital_apply casimir harmonic_eigen)
open D4FluxRealSphereRotationalGreen (pair generator poly_deriv green_rotation)
open D4FluxRealSpherePolynomialDensity (evalPoly)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem)
open D4FluxActualFormRadialHarmonicDecomposition (harmonicRestrictions all_polynomial_restrictions)
open D4FluxActualFormHarmonicRank (harmonic_finite)
open scoped InnerProductSpace

theorem coeff_orbital (i j:Axis) (s:S) (T:Form):
    coeff s (orbital actual i j T)=generator i j (coeff s T):=by
  simp [orbital_apply,generator,coeff_coordinate,coeff_derivative,map_sub]
theorem orbital_green (p:ℕ) (i j:Axis) (T U:Form):
    inner ℂ (restrict p (orbital actual i j T)) (restrict p U)+
      inner ℂ (restrict p T) (restrict p (orbital actual i j U))=0:=by
  rw [PiLp.inner_apply,PiLp.inner_apply,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro s _
  change inner ℂ (coordinates p (restrict p (orbital actual i j T)) s) (coordinates p (restrict p U) s)+
    inner ℂ (coordinates p (restrict p T) s) (coordinates p (restrict p (orbital actual i j U)) s)=0
  simp only [restrict_coordinate,coeff_orbital]
  exact green_rotation i j _ _ _ _ (poly_deriv i j (coeff s.1 T)) (poly_deriv i j (coeff s.1 U))
theorem orbital_square_symmetric (p:ℕ) (i j:Axis) (T U:Form):
    inner ℂ (restrict p (orbital actual i j (orbital actual i j T))) (restrict p U)=
      inner ℂ (restrict p T) (restrict p (orbital actual i j (orbital actual i j U))):=by
  have E:=orbital_green p i j (orbital actual i j T) U
  have F:=orbital_green p i j T (orbital actual i j U)
  have E1:=eq_neg_iff_add_eq_zero.mpr E
  have F1:=eq_neg_iff_add_eq_zero.mpr F
  rw [F1,neg_neg] at E1
  exact E1
theorem casimir_symmetric (p:ℕ) (T U:Form):
    inner ℂ (restrict p (casimir actual T)) (restrict p U)=
      inner ℂ (restrict p T) (restrict p (casimir actual U)):=by
  simp only [casimir,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,map_smul,map_sum,
    inner_smul_left,inner_smul_right,sum_inner,inner_sum,orbital_square_symmetric]
  rw [show (starRingEnd ℂ) (1/2:ℂ)=(1/2:ℂ) by change star (1/2:ℂ)=(1/2:ℂ);simp]

def layer (p n:ℕ):Submodule ℂ (H p):=(harmonic actual (n:ℂ) (p:ℂ)).map (restrict p)
instance layer_finite (p n:ℕ):FiniteDimensional ℂ (layer p n):=by
  unfold layer
  letI:FiniteDimensional ℂ (harmonic actual (n:ℂ) (p:ℂ)):=harmonic_finite n p
  exact (Submodule.fg_iff_finiteDimensional _).mp
    ((Submodule.FG.of_finite (N:=harmonic actual (n:ℂ) (p:ℂ))).map _)
theorem harmonic_casimir {p n:ℕ} {T:Form} (h:T∈harmonic actual (n:ℂ) (p:ℂ)):
    casimir actual T= -((n:ℂ)*(n+6)) • T:=
  harmonic_eigen actual ((harmonic_mem actual _ _ _).mp h).1.1 ((harmonic_mem actual _ _ _).mp h).2
theorem different_degree {p n m:ℕ} (hne:n≠m) {v w:H p} (hv:v∈layer p n) (hw:w∈layer p m):
    inner ℂ v w=0:=by
  obtain ⟨T,hT,rfl⟩:=hv
  obtain ⟨U,hU,rfl⟩:=hw
  have E:=casimir_symmetric p T U
  rw [harmonic_casimir hT,harmonic_casimir hU,map_smul,map_smul,inner_smul_left,inner_smul_right] at E
  have R:(starRingEnd ℂ) (-((n:ℂ)*(n+6)))= -((n:ℂ)*(n+6)):=by
    change star (-((n:ℂ)*(n+6)))= -((n:ℂ)*(n+6))
    simp
  rw [R] at E
  have C:-((n:ℂ)*(n+6))≠ -((m:ℂ)*(m+6)):=by
    intro H
    have F:=congrArg Complex.re H
    simp at F
    have N:((n:ℝ)-m)*((n:ℝ)+m+6)=0:=by nlinarith
    rcases mul_eq_zero.mp N with K|K
    · exact hne (by exact_mod_cast (sub_eq_zero.mp K))
    · linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) m]
  by_contra H
  exact C (mul_right_cancel₀ H E)

theorem total_layers (p:ℕ):(⨆n:ℕ,layer p n).topologicalClosure=⊤:=by
  let S:Submodule ℂ (H p):=(⨆n:ℕ,layer p n).topologicalClosure
  have hS:IsClosed (S:Set (H p)):=Submodule.isClosed_topologicalClosure _
  have hit:Set.range (fun f:Grade p→P=>restrict p (build p f))⊆(S:Set (H p)):=by
    rintro _ ⟨f,rfl⟩
    apply Submodule.le_topologicalClosure _
    exact all_polynomial_restrictions (restrict p) (restrict_radius p) p (build_grade p f)
  have D:=closure_mono hit
  rw [(polynomial_restriction_dense p).closure_range,hS.closure_eq] at D
  apply eq_top_iff.mpr
  exact D
end D4FluxActualHaarHarmonicOrthogonality
#print axioms AdS4CFT3.D4FluxActualHaarHarmonicOrthogonality.casimir_symmetric
#print axioms AdS4CFT3.D4FluxActualHaarHarmonicOrthogonality.different_degree
#print axioms AdS4CFT3.D4FluxActualHaarHarmonicOrthogonality.total_layers
