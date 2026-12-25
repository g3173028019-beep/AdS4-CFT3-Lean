import AdS4CFT3.D4FluxActualScalarSpinHarmonicCoupling
import AdS4CFT3.D4FluxActualTensorRoundMultiplicity

/-! # Actual chiral harmonic-spinor coefficient space from true scalar harmonics

The actual Dirac square is the Cartesian component
Laplacian. Hence a fixed-chirality homogeneous harmonic
spinor consists of exactly eight independent true
homogeneous scalar harmonic polynomials, not a guessed
spinor branching table. Construct the actual linear
equivalence by reading and assembling the true Fock
component entries, and deduce its finite rank 8 h_n.

This is the rank input for the genuine two-term Fischer
split proof of ordinary monogenic multiplicity. It
 provides a second proof tied directly to the scalar
Haar angular harmonic space rather than an assumed
spinor-shell dimension or reloading the historical
Dirac primitive closure.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHarmonicSpinorFiniteSpace
open D4FluxActualScalarSpinHarmonicCoupling (supported component_lap scalar_spin_harmonic)
open D4FluxActualDiracLaplacianFischer (lap harmonic)
open D4FluxActualTensorVectorHarmonic (H H_mem h_zero)
open D4FluxActualTensorHarmonicCoordinates (hdim scalar_finite)
open D4FluxActualTensorRoundMultiplicity (scalar_poly_rank)
open D4FluxActualClosedFormAllGradeDimension (harmonicPoly)
open D4FluxRaritaActualPolynomialOps (F P actual)
open D4FluxRaritaActualEulerHomogeneity (actual_euler)
open D4FluxRaritaWeylCliffordAlgebra (Axis Euler)
open D4FluxRaritaPolynomialGrades (hom hom_add hom_smul)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

theorem lap_add (f g:F):lap actual (f+g)=lap actual f+lap actual g:=by
  simp [lap,map_add,Finset.sum_add_distrib]
theorem lap_smul (a:ℂ) (f:F):lap actual (a • f)=a • lap actual f:=by
  simp [lap,map_smul,Finset.smul_sum]
theorem lap_zero:lap actual (0:F)=0:=by simp [lap]

def HS (b:Bool) (n:ℕ):Submodule ℂ F where
  carrier:={f|harmonic actual (n:ℂ) f∧supported b f}
  zero_mem':=⟨⟨by simp [hom],lap_zero⟩,by intro c hc s;rfl⟩
  add_mem' hf hg:=⟨⟨hom_add hf.1.1 hg.1.1,by rw [lap_add,hf.1.2,hg.1.2,zero_add]⟩,
    by intro c hc s;simp only [Pi.add_apply,hf.2 c hc s,hg.2 c hc s,zero_add]⟩
  smul_mem' a f hf:=⟨⟨hom_smul hf.1.1 a,by rw [lap_smul,hf.1.2,smul_zero]⟩,
    by intro c hc s;change a • f c s=0;rw [hf.2 c hc s,smul_zero]⟩

theorem HS_mem (b:Bool) (n:ℕ) (f:F):f∈HS b n↔harmonic actual (n:ℂ) f∧supported b f:=Iff.rfl

theorem scalar_component (n:ℕ) (f:F) (hf:harmonic actual (n:ℂ) f) (b:Bool) (s:Ket):
    f b s∈H n:=by
  apply (H_mem n _).mpr
  constructor
  · have E:=congrArg (fun z:F=>z b s) hf.1
    change Euler actual f b s=((n:ℂ) • f) b s at E
    rw [actual_euler] at E
    exact E
  · have E:=congrArg (fun z:F=>z b s) hf.2
    rw [component_lap] at E
    exact E

def fromComponents (b:Bool) (n:ℕ) (v:Ket→H n):F:=fun c s=>if c=b then (v s).1 else 0

theorem assembled_scalar (b:Bool) (n:ℕ) (v:Ket→H n) (c:Bool) (s:Ket):
    fromComponents b n v c s∈H n:=by
  by_cases h:c=b
  · simpa [fromComponents,h] using (v s).2
  · simp [fromComponents,h]

theorem fromComponents_mem (b:Bool) (n:ℕ) (v:Ket→H n):fromComponents b n v∈HS b n:=by
  apply (HS_mem b n _).mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold hom
    funext c s
    rw [actual_euler]
    exact ((H_mem n _).mp (assembled_scalar b n v c s)).1
  · funext c s
    rw [component_lap]
    exact ((H_mem n _).mp (assembled_scalar b n v c s)).2
  · intro c hc s
    simp [fromComponents,hc]

def harmonicEquiv (b:Bool) (n:ℕ):HS b n≃ₗ[ℂ](Ket→H n) where
  toFun f s:=⟨f.1 b s,scalar_component n f.1 f.2.1 b s⟩
  invFun v:=⟨fromComponents b n v,fromComponents_mem b n v⟩
  left_inv f:=by
    apply Subtype.ext
    funext c s
    by_cases h:c=b
    · subst c;simp [fromComponents]
    · simp [fromComponents,h,f.2.2 c h s]
  right_inv v:=by
    funext s
    apply Subtype.ext
    simp [fromComponents]
  map_add' f g:=by funext s;apply Subtype.ext;rfl
  map_smul' a f:=by funext s;apply Subtype.ext;rfl

instance harmonic_finite (b:Bool) (n:ℕ):FiniteDimensional ℂ (HS b n):=
  Module.Finite.equiv (harmonicEquiv b n).symm

theorem actual_harmonic_spin_rank (b:Bool) (n:ℕ):Module.finrank ℂ (HS b n)=8*hdim n:=by
  rw [(harmonicEquiv b n).finrank_eq,Module.finrank_pi_fintype]
  simp [hdim,Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]

theorem actual_harmonic_rank_rat (b:Bool) (n:ℕ):
    (Module.finrank ℂ (HS b n):ℚ)=8*harmonicPoly n:=by
  rw [actual_harmonic_spin_rank,Nat.cast_mul,Nat.cast_ofNat,scalar_poly_rank]

end D4FluxActualHarmonicSpinorFiniteSpace
#print axioms AdS4CFT3.D4FluxActualHarmonicSpinorFiniteSpace.actual_harmonic_spin_rank
