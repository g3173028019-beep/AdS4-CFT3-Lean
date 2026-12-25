import AdS4CFT3.RotationIntertwiner
import AdS4CFT3.WaveSuperposition

/-! # The entire scalar primary-descendant energy shell
Every homogeneous Cartesian polynomial in the three scalar translations,
with no fixed magnetic weight and no null quotient, expands in the
trace-harmonic basis. A single spatially covariant linear reconstruction
is an isomorphism onto the span of all normalized waves at that level. -/
namespace AdS4CFT3.EnergyShell
open MvPolynomial CartesianHarmonics SphericalHarmonics Dictionary BoundaryFischer RotationIntertwiner Set
open scoped BigOperators
noncomputable section

private theorem forward_backward_var (i : Fin 3) : forward (backwardVar i)=X i := by
  have h0 : (2:CPoly)*C (1/2:ℂ)=1 := by
    rw [←show C (2:ℂ)=(2:CPoly) from map_ofNat _ _,←map_mul]; norm_num
  have hi : (2:CPoly)*C (-Complex.I/2:ℂ)*C Complex.I=1 := by
    rw [←show C (2:ℂ)=(2:CPoly) from map_ofNat _ _,←map_mul,←map_mul]
    rw [show (2:ℂ)*(-Complex.I/2)*Complex.I=1 by linear_combination -Complex.I_sq,map_one]
  rw [one_div] at h0
  fin_cases i
  · simp [forward,forwardVar,backwardVar]; linear_combination X 0*h0
  · simp [forward,forwardVar,backwardVar]; linear_combination X 1*hi
  · simp [forward,forwardVar,backwardVar]

private theorem forward_backward (p : CPoly) : forward (backward p)=p := by
  have h : forward.comp backward=AlgHom.id ℂ CPoly := by
    apply MvPolynomial.algHom_ext
    intro i
    change forward (backward (X i))=X i
    rw [backward,aeval_X,forward_backward_var]
  exact congrArg (fun f : CPoly→ₐ[ℂ] CPoly => f p) h

private theorem backward_homogeneous {p : CPoly} {k : ℕ} (hp : p.IsHomogeneous k) :
    (backward p).IsHomogeneous k := by
  have hv (i : Fin 3) : (backwardVar i).IsHomogeneous 1 := by
    fin_cases i
    · exact ((isHomogeneous_X ℂ (0:Fin 3)).add (isHomogeneous_X ℂ 1)).C_mul _
    · exact ((isHomogeneous_X ℂ (0:Fin 3)).sub (isHomogeneous_X ℂ 1)).C_mul _
    · exact isHomogeneous_X ℂ 2
  simpa [backward] using hp.aeval backwardVar hv

abbrev Shell (k : ℕ) := {b : Mode // b.level=k}
def shellAtom {k : ℕ} (b : Shell k) := atom b.val
def shellWave {Δ : ℝ} (hΔ : 1/2<Δ) {k : ℕ} (b : Shell k) :=
  ModeIndependence.wave Δ (uniform hΔ) b.val
def boundaryShell (k : ℕ) := homogeneousSubmodule (Fin 3) ℂ k
def bulkShell {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) :=
  Submodule.span ℂ (range (shellWave (k:=k) hΔ))

private theorem sector_le_shell (k : ℕ) (m : ℤ) :
    rawSpan k m ≤ Submodule.span ℂ (range (shellAtom (k:=k))) := by
  rw [←fischer_sector,adaptedSpan]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply Submodule.subset_span
  exact ⟨⟨ModeIndependence.indexMode k m i,(sectorEquiv k m ((sectorEquivFin k m).symm i)).property.1⟩,rfl⟩

private theorem raw_in_shell (d : Desc) :
    rawMonomial d ∈ Submodule.span ℂ (range (shellAtom (k:=d.level))) := by
  apply sector_le_shell d.level d.weight
  let w : BoundarySector d.level d.weight := ⟨d,rfl,rfl⟩
  have ht := Submodule.subset_span (R:=ℂ) (Set.mem_range_self
    (f:=fun i : Fin (sectorMultiplicity d.level d.weight) => rawMonomial (rawIndex d.level d.weight i))
    (sectorEquivFin d.level d.weight w))
  simpa [rawIndex,rawSpan,w] using ht

/-- No fixed m restriction remains: the Fischer atoms span exactly all
degree-k Cartesian polynomials. -/
theorem shell_span (k : ℕ) :
    Submodule.span ℂ (range (shellAtom (k:=k)))=boundaryShell k := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    change (atom b.val).IsHomogeneous k
    have hr : radius.IsHomogeneous 2 :=
      ((isHomogeneous_X_pow (0:Fin 3) 2).add (isHomogeneous_X_pow 1 2)).add (isHomogeneous_X_pow 2 2)
    have hh := forward_homogeneous (homogeneous_complex _ _ (FullModeBridge.mode_weight_bound b.val))
    have h : (atom b.val).IsHomogeneous b.val.level := (hr.pow b.val.radial).mul hh
    simpa [b.property] using h
  · intro p hp
    let q := backward p
    have hq := backward_homogeneous (show p.IsHomogeneous k from hp)
    have he : forward q=p := forward_backward p
    rw [←he]
    have expansion := congrArg forward q.as_sum
    rw [map_sum] at expansion
    rw [expansion]; apply Submodule.sum_mem
    intro e he
    have hcoeff : q.coeff e≠0 := MvPolynomial.mem_support_iff.mp he
    have hd := hq hcoeff
    change (Finsupp.weight (fun _:Fin 3=>(1:ℕ))) e=k at hd
    rw [←Finsupp.degree_eq_weight_one,Finsupp.degree_eq_sum,Fin.sum_univ_three] at hd
    let d : Desc := ⟨e 0,e 1,e 2⟩
    have hdk : d.level=k := hd
    have hmem := raw_in_shell d
    rw [hdk] at hmem
    convert (Submodule.span ℂ (range (shellAtom (k:=k)))).smul_mem (q.coeff e) hmem using 1
    change forward (monomial e (q.coeff e))=q.coeff e • forward (monomial (exp3 (e 0) (e 1) (e 2)) 1)
    rw [exp3_eta,←map_smul]
    simp [MvPolynomial.smul_monomial]

theorem reconstruct_shell_atom {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) (b : Shell k) :
    reconstruct hΔ k (shellAtom b)=shellWave hΔ b := by
  simpa only [b.property,shellAtom,shellWave] using reconstruct_atom hΔ b.val

theorem waves_independent {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) :
    LinearIndependent ℂ (shellWave hΔ (k:=k)) :=
  (uniform_independent hΔ).comp (fun b : Shell k=>b.val) Subtype.val_injective

theorem atoms_independent (k : ℕ) : LinearIndependent ℂ (shellAtom (k:=k)) := by
  have hΔ : 1/2<(1:ℝ) := by norm_num
  apply LinearIndependent.of_comp (reconstruct hΔ k)
  have he : reconstruct hΔ k ∘ (shellAtom (k:=k))=shellWave hΔ := by
    funext b; exact reconstruct_shell_atom hΔ k b
  rw [he]; exact waves_independent hΔ k

/-- Algebraic one-particle correspondence at one fixed global energy,
with every magnetic number and every allowed spin included. -/
def equivalence {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) : boundaryShell k ≃ₗ[ℂ] bulkShell hΔ k :=
  (LinearEquiv.ofEq _ _ (shell_span k).symm).trans
    ((atoms_independent k).linearCombinationEquiv.symm.trans (waves_independent hΔ k).linearCombinationEquiv)

theorem reconstruct_equivalence {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) (p : boundaryShell k) :
    reconstruct hΔ k p.val=(equivalence hΔ k p).val := by
  let a := (atoms_independent k).linearCombinationEquiv
  let e := LinearEquiv.ofEq _ _ (shell_span k).symm
  let c := a.symm (e p)
  have he : Finsupp.linearCombination ℂ shellAtom c=p.val :=
    congrArg Subtype.val (a.apply_symm_apply (e p))
  change reconstruct hΔ k p.val=Finsupp.linearCombination ℂ (shellWave hΔ) c
  rw [←he,Finsupp.linearCombination_apply,Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  rw [map_sum]; apply Finset.sum_congr rfl
  intro b _; rw [map_smul,reconstruct_shell_atom]

/-- Every degree-k boundary polynomial reconstructs to a genuine
solution at every interior spacetime point, even when it mixes
spins and magnetic weights. -/
theorem reconstruct_solves {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) {p : CPoly} (hp : p.IsHomogeneous k)
    (t ρ : ℝ) (hs : Real.sin ρ≠0) (hc : Real.cos ρ≠0) (x : TwoSphere) :
    GlobalWave.normalizedKG (Δ*(Δ-3)) (reconstruct hΔ k p) t ρ x=0 := by
  let e := (waves_independent hΔ k).linearCombinationEquiv
  let b := equivalence hΔ k ⟨p,hp⟩
  let c := e.symm b
  have he : Finsupp.linearCombination ℂ (shellWave hΔ (k:=k)) c=reconstruct hΔ k p :=
    (congrArg Subtype.val (e.apply_symm_apply b)).trans (reconstruct_equivalence hΔ k ⟨p,hp⟩).symm
  rw [←he]
  exact WaveSuperposition.finite_modes_solve (uniform hΔ) (fun b : Shell k=>b.val) c t ρ hs hc x
    (fun b=>uniform_solves hΔ b.val t ρ hs hc x)

#print axioms shell_span
#print axioms reconstruct_equivalence
#print axioms reconstruct_solves
end
end AdS4CFT3.EnergyShell

