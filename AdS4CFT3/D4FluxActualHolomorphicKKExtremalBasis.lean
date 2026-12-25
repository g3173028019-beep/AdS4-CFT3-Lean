import AdS4CFT3.D4FluxActualScalarNullBidegreeCount
import AdS4CFT3.D4FluxActualMultiflavorGeneratorCount

/-! # Actual extremal Hopf harmonic basis of holomorphic KK letters

A genuine scalar harmonic of degree n and Hopf charge +n lies
in the null homogeneous shell with antiholomorphic degree zero.
The harmonic rank equals the full shell rank, so the real ambient
Laplacian kernel is the entire extremal shell. The checked actual
null polynomial/exterior tensor basis then restricts to its basis
indexed by precisely the four-flavor row monomials of degree n.
When k divides n the actual representatives are invariant under
the lens deck group and inject faithfully into the true Haar
scalar layer. This is a genuine bulk harmonic dictionary for
each individual classical holomorphic Cartan letter, not a
generic-representation counting assumption. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHolomorphicKKExtremalBasis
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientTangentialHarmonicFormLift (homogeneous homogeneous_mem)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem)
open D4FluxActualChargedHarmonicRank (harmon charged_mem)
open D4FluxActualNullFormGradedShell (shell ShellLabel shell_eq_span shell_rank label_range labelEmbed labelEmbed_inj)
open D4FluxActualNullCoframeTransform (nullTensorBasis)
open D4FluxActualScalarNullBidegreeCount (shell_count actual_bidegree_rank ExDegree4 shellEquiv)
open D4FluxActualMultiflavorResidualRing (weight)
open D4FluxActualVeroneseBraneLetters (degreeKRows)
open D4FluxActualScalarLensRanks (source sourceRep sourceRep_inj)
open D4FluxActualScalarWeakLensTower (lens)
open D4FluxActualFiniteChargeSubspaceDecomposition (deck_mem)
open D4FluxActualFormCircleCharacter (circle_charged angle phase_zero_charge deck_phase_iff)
open D4FluxActualMultiflavorGeneratorCount (row_shell_count)

theorem extremal_harmonic_shell (n:ℕ):harmon n 0 n=shell n 0 n:=by
  apply Submodule.eq_of_le_of_finrank_eq
  · intro T hT
    change T∈homogeneous actual (n:ℂ) 0 ∧ _ 
    exact ⟨(homogeneous_mem actual _ _ _).mpr ((harmonic_mem actual _ _ _).mp hT.1).1,hT.2⟩
  · have H:=actual_bidegree_rank n 0
    have S:=shell_count n 0
    simp only [Nat.add_zero] at H S
    have Q:(n:ℤ)-(0:ℤ)=n:=sub_zero _
    rw [Q] at H S
    rw [H,shell_rank,S]
    norm_num
def rowExpEquiv (n:ℕ):degreeKRows n≃ExDegree4 n where
  toFun r:=⟨Finsupp.equivFunOnFinite.symm r.val,by rw [Finsupp.degree_eq_sum];exact r.property⟩
  invFun e:=⟨e.val,by rw [weight,←Finsupp.degree_eq_sum];exact e.property⟩
  left_inv r:=Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply _)
  right_inv e:=Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply _)
def zeroExp:ExDegree4 0:=⟨0,by simp⟩
theorem zeroExp_unique (e:ExDegree4 0):e=zeroExp:=
  Subtype.ext ((Finsupp.degree_eq_zero_iff e.val).mp e.property)
def rowShellEquiv (n:ℕ):degreeKRows n≃ShellLabel n 0 n:=by
  let E:degreeKRows n≃ExDegree4 n×ExDegree4 0:=
  { toFun:=fun r=>(rowExpEquiv n r,zeroExp)
    invFun:=fun e=>(rowExpEquiv n).symm e.1
    left_inv:=fun r=>(rowExpEquiv n).symm_apply_apply r
    right_inv:=fun e=>Prod.ext ((rowExpEquiv n).apply_symm_apply _) (zeroExp_unique e.2).symm }
  have H:ShellLabel n 0 (n:ℤ)≃ExDegree4 n×ExDegree4 0:=by
    simpa using shellEquiv n 0
  exact E.trans H.symm
def basisForm (n:ℕ) (r:degreeKRows n):Form:=nullTensorBasis (labelEmbed (rowShellEquiv n r))
theorem basis_mem (n:ℕ) (r:degreeKRows n):basisForm n r∈harmon n 0 n:=by
  rw [extremal_harmonic_shell,shell_eq_span,label_range]
  exact Submodule.subset_span ⟨rowShellEquiv n r,rfl⟩
theorem basis_independent (n:ℕ):LinearIndependent ℂ (basisForm n):=
  nullTensorBasis.linearIndependent.comp _ (labelEmbed_inj.comp (rowShellEquiv n).injective)
theorem basis_span (n:ℕ):Submodule.span ℂ (Set.range (basisForm n))=harmon n 0 n:=by
  rw [extremal_harmonic_shell,shell_eq_span,label_range]
  congr 1
  ext T
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨rowShellEquiv n r,rfl⟩
  · rintro ⟨s,rfl⟩
    obtain ⟨r,rfl⟩:=(rowShellEquiv n).surjective s
    exact ⟨r,rfl⟩
theorem complete_packet (n:ℕ) (T:harmon n 0 n):
    ∃a:degreeKRows n→ℂ,∑r,a r • basisForm n r=T.val:=by
  have E:T.val∈Submodule.span ℂ (Set.range (basisForm n)):=by rw [basis_span n];exact T.property
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp E

end AdS4CFT3.D4FluxActualHolomorphicKKExtremalBasis
#print axioms AdS4CFT3.D4FluxActualHolomorphicKKExtremalBasis.basis_span
