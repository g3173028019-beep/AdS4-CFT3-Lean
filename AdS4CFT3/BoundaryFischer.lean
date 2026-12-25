import AdS4CFT3.ModeIndependence
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # Angular-Casimir adapted Fischer basis of the boundary PBW sector
In the genuine Cartesian realization of the commuting three translations,
P²=x²+y²+z². Its powers times Cartesian solid harmonics supply a
Casimir-diagonal basis of the same finite fixed-level, fixed-weight
polynomial space as the original PBW monomials. This is a basis change,
not an identification of each raw monomial with a unique SO(3) spin. -/
namespace AdS4CFT3.BoundaryFischer
open MvPolynomial Dictionary CartesianHarmonics SphericalHarmonics Set
open scoped BigOperators
noncomputable section

def radius : CPoly := X 0^2+X 1^2+X 2^2
def uvRadius : CPoly := X 0*X 1+X 2^2

theorem forward_radius : forward uvRadius=radius := by
  have hi : (C Complex.I:CPoly)^2 = -1 := by rw [←map_pow,Complex.I_sq,map_neg,map_one]
  simp [uvRadius,forward,forwardVar,radius]
  linear_combination -(X 1:CPoly)^2*hi

private theorem radius_ne : radius≠0 := by
  intro h
  have he := congrArg (eval (![1,0,0] : Fin 3→ℂ)) h
  norm_num [radius] at he

private theorem rot_prod (i j : Fin 3) (p q : CPoly) :
    AngularCasimir.planeRotation i j (p*q)=
      AngularCasimir.planeRotation i j p*q+p*AngularCasimir.planeRotation i j q := by
  unfold AngularCasimir.planeRotation; rw [pderiv_mul,pderiv_mul]; ring

theorem rotation_radius (i j : Fin 3) : AngularCasimir.planeRotation i j radius=0 := by
  fin_cases i <;> fin_cases j <;>
    simp [AngularCasimir.planeRotation,radius,pderiv_X] <;> ring

private theorem rotation_power (i j : Fin 3) (n : ℕ) : AngularCasimir.planeRotation i j (radius^n)=0 := by
  induction n with
  | zero => simp [AngularCasimir.planeRotation]
  | succ n ih => rw [pow_succ,rot_prod,ih,rotation_radius]; ring

theorem rotation_trace_factor (i j : Fin 3) (n : ℕ) (p : CPoly) :
    AngularCasimir.planeRotation i j (radius^n*p)=radius^n*AngularCasimir.planeRotation i j p := by
  rw [rot_prod,rotation_power,zero_mul,zero_add]

theorem casimir_trace_factor (n : ℕ) (p : CPoly) :
    AngularCasimir.sphereCasimir (radius^n*p)=radius^n*AngularCasimir.sphereCasimir p := by
  unfold AngularCasimir.sphereCasimir; simp_rw [rotation_trace_factor]
  simp only [←Finset.mul_sum]; ring

private def planeL (i j : Fin 3) : CPoly →ₗ[ℂ] CPoly where
  toFun := AngularCasimir.planeRotation i j
  map_add' p q := by unfold AngularCasimir.planeRotation; simp only [map_add]; ring
  map_smul' a p := by unfold AngularCasimir.planeRotation; simp [Algebra.smul_def]; ring

/-- Actual Cartesian orbital Casimir as a linear operator. -/
def angularL : Module.End ℂ CPoly := (-((2:ℂ)⁻¹)) • ∑ i : Fin 3,∑ j : Fin 3,
  (planeL i j).comp (planeL i j)

theorem angularL_apply (p : CPoly) : angularL p=AngularCasimir.sphereCasimir p := by
  simp [angularL,AngularCasimir.sphereCasimir,LinearMap.sum_apply,planeL,Algebra.smul_def,Finset.mul_sum]

/-- The trace factor multiplies the canonical degree-l, m-weight
Cartesian solid harmonic, increasing the PBW degree by 2n but not spin. -/
def atom (b : Mode) : CPoly := radius^b.radial*cartesianHarmonic b.weight b.spin

theorem atom_eigen (b : Mode) :
    angularL.HasEigenvector ((b.spin:ℂ)*((b.spin:ℂ)+1)) (atom b) := by
  have h := cartesian_harmonic_eigenvalue b.weight b.spin (FullModeBridge.mode_weight_bound b)
  constructor
  · rw [Module.End.mem_eigenspace_iff,angularL_apply,atom,casimir_trace_factor,h.2.2]
    simp [Algebra.smul_def]; ring
  · exact mul_ne_zero (pow_ne_zero _ radius_ne) h.1

private theorem idx_mem (k : ℕ) (m : ℤ) (i : Fin (sectorMultiplicity k m)) :
    (ModeIndependence.indexMode k m i).level=k ∧ (ModeIndependence.indexMode k m i).weight=m :=
  (Dictionary.sectorEquiv k m ((Dictionary.sectorEquivFin k m).symm i)).property

private theorem distinct_spin {k : ℕ} {m : ℤ} :
    Function.Injective (fun i : Fin (sectorMultiplicity k m) => (ModeIndependence.indexMode k m i).spin) := by
  intro i j hij
  change (ModeIndependence.indexMode k m i).spin=(ModeIndependence.indexMode k m j).spin at hij
  have hI := idx_mem k m i
  have hJ := idx_mem k m j
  have hmode : ModeIndependence.indexMode k m i=ModeIndependence.indexMode k m j := by
    generalize hi : ModeIndependence.indexMode k m i=b at hI hij ⊢
    generalize hj : ModeIndependence.indexMode k m j=c at hJ hij ⊢
    obtain ⟨n,l,s,h⟩ := b
    obtain ⟨n',l',s',h'⟩ := c
    change l=l' at hij; subst l'
    change 2*n+l=k ∧ (s:ℤ)-l=m at hI
    change 2*n'+l=k ∧ (s':ℤ)-l=m at hJ
    have hn : n=n' := by omega
    have hshift : s=s' := by omega
    subst n'; subst s'; rfl
  exact (Subtype.val_injective.comp ((Dictionary.sectorEquiv k m).injective.comp
    (Dictionary.sectorEquivFin k m).symm.injective)) hmode

/-- At fixed boundary level and weight, allowed ℓ values are distinct:
the corresponding nonzero polynomials are therefore independent
Casimir eigenvectors. -/
theorem atoms_independent (k : ℕ) (m : ℤ) :
    LinearIndependent ℂ (fun i : Fin (sectorMultiplicity k m) => atom (ModeIndependence.indexMode k m i)) := by
  apply angularL.eigenvectors_linearIndependent' (fun i : Fin (sectorMultiplicity k m) =>
    ((ModeIndependence.indexMode k m i).spin:ℂ)*((ModeIndependence.indexMode k m i).spin+1)) _ _
    (fun i => atom_eigen _)
  intro i j h
  apply distinct_spin
  let a := (ModeIndependence.indexMode k m i).spin
  let b := (ModeIndependence.indexMode k m j).spin
  change (a:ℂ)*((a:ℂ)+1)=(b:ℂ)*((b:ℂ)+1) at h
  change a=b
  have hfac : ((a:ℂ)-(b:ℂ))*((a:ℂ)+(b:ℂ)+1)=0 := by linear_combination h
  have hn : (a:ℂ)+(b:ℂ)+1≠0 := by exact_mod_cast (by omega : a+b+1≠0)
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hn)

def tagWeight : Fin 3→ℤ := ![1,-1,0]

private theorem tag_value (d : Fin 3→₀ℕ) :
    Finsupp.weight tagWeight d=(d 0:ℤ)-(d 1:ℤ) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype]
  · simp [Fin.sum_univ_three,tagWeight,sub_eq_add_neg]
  · simp

private theorem uv_radius_bidegree :
    uvRadius.IsHomogeneous 2 ∧ uvRadius.IsWeightedHomogeneous tagWeight 0 := by
  constructor
  · exact ((isHomogeneous_X ℂ (0:Fin 3)).mul (isHomogeneous_X ℂ 1)).add (isHomogeneous_X_pow 2 2)
  · have a := (isWeightedHomogeneous_X ℂ tagWeight 0).mul (isWeightedHomogeneous_X ℂ tagWeight 1)
    have b := (isWeightedHomogeneous_X ℂ tagWeight 2).pow 2
    change IsWeightedHomogeneous tagWeight ((X (R:=ℂ) (0:Fin 3)) * X 1 + X 2 ^ 2) 0
    exact (by simpa [tagWeight] using a : IsWeightedHomogeneous tagWeight (X (R:=ℂ) (0:Fin 3)* X 1) 0).add
      (by simpa [tagWeight] using b)

private theorem harmonic_weight (m : ℤ) (l : ℕ) (hm : m.natAbs≤l) :
    (complexify (signedHarmonic m l)).IsWeightedHomogeneous tagWeight m := by
  intro e he
  rw [tag_value]
  apply (signed_harmonic_weight m l hm e _).2
  intro h
  exact he (by simp [complexify_coeff,h])

/-- Cartesian PBW translation polynomial (x+iy)^a (x−iy)^b z^c. -/
def rawMonomial (d : Desc) : CPoly :=
  forward (monomial (exp3 d.plus d.minus d.zero) 1)

def rawIndex (k : ℕ) (m : ℤ) (i : Fin (sectorMultiplicity k m)) : Desc :=
  ((sectorEquivFin k m).symm i).val

def rawSpan (k : ℕ) (m : ℤ) : Submodule ℂ CPoly :=
  Submodule.span ℂ (Set.range (fun i => rawMonomial (rawIndex k m i)))

def adaptedSpan (k : ℕ) (m : ℤ) : Submodule ℂ CPoly :=
  Submodule.span ℂ (Set.range (fun i => atom (ModeIndependence.indexMode k m i)))

private theorem monomial_mem (k : ℕ) (m : ℤ) (d : BoundarySector k m) :
    rawMonomial d.val∈rawSpan k m := by
  have h := Submodule.subset_span (R:=ℂ)
    (Set.mem_range_self (f:=fun i : Fin (sectorMultiplicity k m) =>
      rawMonomial (rawIndex k m i)) (sectorEquivFin k m d))
  simpa [rawSpan,rawIndex] using h

private theorem forward_mem {k : ℕ} {m : ℤ} (p : CPoly) (hk : p.IsHomogeneous k)
    (hm : p.IsWeightedHomogeneous tagWeight m) : forward p∈rawSpan k m := by
  classical
  have expansion := congrArg forward p.as_sum
  rw [map_sum] at expansion
  rw [expansion]
  apply Submodule.sum_mem
  intro e he
  have he0 := MvPolynomial.mem_support_iff.mp he
  have hd := hk he0
  change (Finsupp.weight (fun _:Fin 3=>(1:ℕ))) e=k at hd
  rw [←Finsupp.degree_eq_weight_one,Finsupp.degree_eq_sum,Fin.sum_univ_three] at hd
  have hw := hm he0
  rw [tag_value] at hw
  let d : Desc := ⟨e 0,e 1,e 2⟩
  have h := monomial_mem k m ⟨d,hd,hw⟩
  convert (rawSpan k m).smul_mem (p.coeff e) h using 1
  change forward (monomial e (p.coeff e))=p.coeff e •
    forward (monomial (exp3 (e 0) (e 1) (e 2)) 1)
  rw [exp3_eta,←map_smul]
  simp [MvPolynomial.smul_monomial]

theorem atom_mem (b : Mode) : atom b∈rawSpan b.level b.weight := by
  rw [atom,←forward_radius,cartesianHarmonic,←map_pow,←map_mul]
  apply forward_mem
  · exact (uv_radius_bidegree.1.pow _).mul (homogeneous_complex _ _ (FullModeBridge.mode_weight_bound b))
  · simpa using (uv_radius_bidegree.2.pow b.radial).mul (harmonic_weight _ _ (FullModeBridge.mode_weight_bound b))

/-- Exact boundary Fischer decomposition at each (k,m), in actual
Cartesian polynomials: every PBW linear combination is uniquely
expressible in the different-spin trace times harmonic eigenbasis. -/
theorem fischer_sector (k : ℕ) (m : ℤ) : adaptedSpan k m=rawSpan k m := by
  let : FiniteDimensional ℂ (rawSpan k m) := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change atom (ModeIndependence.indexMode k m i) ∈ rawSpan k m
    simpa only [(idx_mem k m i).1,(idx_mem k m i).2] using atom_mem (ModeIndependence.indexMode k m i)
  · unfold adaptedSpan rawSpan
    rw [finrank_span_eq_card (atoms_independent k m)]
    exact finrank_range_le_card _

theorem unique_fischer_coefficients (k : ℕ) (m : ℤ) {p : CPoly} (hp : p∈rawSpan k m) :
    ∃! c : Fin (sectorMultiplicity k m)→₀ℂ,
      Finsupp.linearCombination ℂ (fun i => atom (ModeIndependence.indexMode k m i)) c=p := by
  rw [←fischer_sector] at hp
  let e := (atoms_independent k m).linearCombinationEquiv
  refine ⟨e.symm ⟨p,hp⟩,?_,?_⟩
  · exact congrArg Subtype.val (e.apply_symm_apply ⟨p,hp⟩)
  · intro c hc
    apply e.injective
    apply Subtype.ext
    exact hc.trans (congrArg Subtype.val (e.apply_symm_apply ⟨p,hp⟩)).symm


/-- All magnetic members of one (n,ℓ) multiplet use the *same*
center-normalized radial polynomial. The reference label is auxiliary. -/
def radialRepresentative (n l : ℕ) : Mode := ⟨n,l,0,by omega⟩

def uniform {Δ : ℝ} (hΔ : 1/2<Δ) (b : Mode) :=
  ModeIndependence.chosen Δ hΔ (radialRepresentative b.radial b.spin)

theorem uniform_independent {Δ : ℝ} (hΔ : 1/2<Δ) :
    LinearIndependent ℂ (ModeIndependence.wave Δ (uniform hΔ)) :=
  ModeIndependence.wave_independent _ _ (fun b =>
    (ModeIndependence.chosen_spec Δ hΔ (radialRepresentative b.radial b.spin)).radial.normalized)

theorem uniform_solves {Δ : ℝ} (hΔ : 1/2<Δ) (b : Mode) (t ρ : ℝ)
    (hs : Real.sin ρ≠0) (hc : Real.cos ρ≠0) (x : TwoSphere) :
    GlobalWave.normalizedKG (Δ*(Δ-3)) (ModeIndependence.wave Δ (uniform hΔ) b) t ρ x=0 := by
  have hp := (ModeIndependence.chosen_spec Δ hΔ (radialRepresentative b.radial b.spin)).radial
  obtain ⟨h1,h2⟩ := GlobalWave.radialMode_regular Δ b.spin (uniform hΔ b) ρ hs hc
  exact GlobalWave.separated_klein_gordon Δ (Δ+(b.level:ℝ)) b.spin _ _ t ρ x h1 h2
    (SphereRotation.sphere_eigenfunction b.spin b.weight (FullModeBridge.mode_weight_bound b)).2
    (hp.equation ρ hs hc)

def indexedWave {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) (m : ℤ) (i : Fin (sectorMultiplicity k m)) :=
  ModeIndependence.wave Δ (uniform hΔ) (ModeIndependence.indexMode k m i)

def waveSector {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) (m : ℤ) :=
  Submodule.span ℂ (range (indexedWave hΔ k m))

theorem indexed_independent {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) (m : ℤ) :
    LinearIndependent ℂ (indexedWave hΔ k m) :=
  (uniform_independent hΔ).comp (ModeIndependence.indexMode k m)
    (Subtype.val_injective.comp ((sectorEquiv k m).injective.comp (sectorEquivFin k m).symm.injective))

/-- A linear equivalence whose source now consists of actual Cartesian
PBW polynomials, not formal labels. It maps harmonic trace vectors to
their true normalized KG waves and linearly extends to every PBW state. -/
def fischerBulk {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) (m : ℤ) :
    rawSpan k m ≃ₗ[ℂ] waveSector hΔ k m :=
  (LinearEquiv.ofEq _ _ (fischer_sector k m).symm).trans
    ((atoms_independent k m).linearCombinationEquiv.symm.trans (indexed_independent hΔ k m).linearCombinationEquiv)

theorem fischerBulk_atom {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) (m : ℤ)
    (i : Fin (sectorMultiplicity k m)) :
    (fischerBulk hΔ k m ⟨atom (ModeIndependence.indexMode k m i),
      by simpa only [(idx_mem k m i).1,(idx_mem k m i).2] using atom_mem (ModeIndependence.indexMode k m i)⟩).val=
      indexedWave hΔ k m i := by
  let e := (atoms_independent k m).linearCombinationEquiv
  have h : (e (Finsupp.single i 1)).val=atom (ModeIndependence.indexMode k m i) := by
    simp [e,LinearIndependent.linearCombinationEquiv_apply_coe]
  change (((indexed_independent hΔ k m).linearCombinationEquiv (e.symm _)).val)=_
  have he : e.symm ⟨atom (ModeIndependence.indexMode k m i),Submodule.subset_span (Set.mem_range_self (f:=fun j => atom (ModeIndependence.indexMode k m j)) i)⟩=Finsupp.single i 1 := by
    exact (e.symm_apply_eq).mpr (Subtype.ext h.symm)
  exact (congrArg (fun q => ((indexed_independent hΔ k m).linearCombinationEquiv q).val) he).trans
    (by simp [LinearIndependent.linearCombinationEquiv_apply_coe])

#print axioms fischer_sector
#print axioms unique_fischer_coefficients
#print axioms fischerBulk_atom
#print axioms uniform_solves
end
end AdS4CFT3.BoundaryFischer

