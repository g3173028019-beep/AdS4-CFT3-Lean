import AdS4CFT3.D4FluxActualABJMChiralMaxRPolynomialSpan
import AdS4CFT3.D4FluxActualABJMChiralSignedLensModes

/-! # Complete maximal-R, fixed physical Hopf charge polynomial modes

The genuine mixed complex structure maximal-R basis spans
the actual homogeneous polynomials. Its actual Haar Gram
is positive diagonal and each mode has a definite physical
signed Hopf charge. For a polynomial simultaneously in a
fixed physical Hopf eigenspace, every coefficient of a
different charge is exactly zero by genuine Haar character
orthogonality. Thus the finite maximal-R charge packet is
complete in the selected chiral scalar sector, with an
orthogonal independent actual Haar basis. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralFixedPhysicalChargeSpan
open MvPolynomial
open scoped InnerProductSpace
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualScalarNullBidegreeCount (ExDegree4)
open D4FluxActualABJMChiralSignedRowSelection (signedWeight)
open D4FluxActualABJMChiralMixedComplexStructure (mixedMode true_mixed_harmonic mixed_mode_hom)
open D4FluxActualABJMChiralMixedHopfCharge (true_mixed_charge)
open D4FluxActualABJMChiralMaxRPolynomialSpan (RCharged mixed_polynomial_span mixed_mode_packet)
open D4FluxActualABJMChiralSignedLensModes (mixedVector true_mixed_gram mixed_vector_nonzero)
open D4FluxActualScalarCubicHopfSelection (Charged unequal_charge_orthogonal)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualQuadraticHaarNorm (area_nonzero)
open D4FluxActualHaarFormHilbertRestriction (H)
abbrev ExDegreeCharge (n:ℕ) (q:ℤ):={e:ExDegree4 n//signedWeight (e.val:Fin 4→ℕ)=q}
instance (n:ℕ) (q:ℤ):Fintype (ExDegreeCharge n q):=Fintype.ofFinite _
def degreeVector (n:ℕ) (e:ExDegree4 n):H 0:=mixedVector e.val
theorem degree_orthogonal (n:ℕ) (e f:ExDegree4 n) (h:e≠f):
    inner ℂ (degreeVector n e) (degreeVector n f)=0:=by
  have E:=true_mixed_gram e.val f.val
  rw [if_neg (fun J=>h (Subtype.ext J))] at E
  exact (div_eq_zero_iff.mp E).resolve_right area_nonzero
theorem coefficient_wrong_charge {n:ℕ} {q:ℤ} {f:P} (hq:Charged q f)
    (a:ExDegree4 n→ℂ) (ha:(∑e:ExDegree4 n,a e • mixedMode e.val)=f)
    (e:ExDegree4 n) (h:signedWeight (e.val:Fin 4→ℕ)≠q):a e=0:=by
  classical
  have E:inner ℂ (degreeVector n e) (scalarRep f)=0:=
    unequal_charge_orthogonal (true_mixed_charge e.val) hq h
  have G:scalarRep f=∑j:ExDegree4 n,a j • degreeVector n j:=by
    rw [←ha,map_sum]
    simp only [map_smul,degreeVector,mixedVector]
  rw [G,inner_sum] at E
  simp_rw [inner_smul_right] at E
  have Z:(∑j:ExDegree4 n,a j*inner ℂ (degreeVector n e) (degreeVector n j))=
      a e*inner ℂ (degreeVector n e) (degreeVector n e):=by
    rw [Finset.sum_eq_single e]
    · intro j _ ne
      rw [degree_orthogonal n e j (Ne.symm ne),mul_zero]
    · simp
  rw [Z] at E
  exact (mul_eq_zero.mp E).resolve_right
    (fun J=>mixed_vector_nonzero e.val (inner_self_eq_zero.mp J))
theorem complete_fixed_physical_polynomial {n:ℕ} {q:ℤ} {f:P}
    (hf:f.IsHomogeneous n) (hR:RCharged n f) (hq:Charged q f):
    f∈Submodule.span ℂ (Set.range (fun e:ExDegreeCharge n q=>mixedMode e.val.val)):=by
  classical
  obtain ⟨a,E⟩:=(Submodule.mem_span_range_iff_exists_fun ℂ).mp (mixed_polynomial_span hf hR)
  rw [←E]
  apply Submodule.sum_mem
  intro e _
  by_cases h:signedWeight (e.val:Fin 4→ℕ)=q
  · apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨⟨e,h⟩,rfl⟩
  · rw [coefficient_wrong_charge hq a E e h,zero_smul]
    exact Submodule.zero_mem _
def chargeVector (n:ℕ) (q:ℤ) (e:ExDegreeCharge n q):H 0:=degreeVector n e.val
def chiralChargeLayer (n:ℕ) (q:ℤ):Submodule ℂ (H 0):=Submodule.span ℂ (Set.range (chargeVector n q))
theorem complete_actual_chiral_charge {n:ℕ} {q:ℤ} {f:P}
    (hf:f.IsHomogeneous n) (hR:RCharged n f) (hq:Charged q f):
      scalarRep f∈chiralChargeLayer n q:=by
  have E:=complete_fixed_physical_polynomial hf hR hq
  have G:=Submodule.apply_mem_span_image_of_mem_span scalarRep E
  rw [←Set.range_comp'] at G
  exact G
theorem chargeVector_orthogonal (n:ℕ) (q:ℤ) (e f:ExDegreeCharge n q) (h:e≠f):
    inner ℂ (chargeVector n q e) (chargeVector n q f)=0:=
  degree_orthogonal _ _ _ (fun J=>h (Subtype.ext J))
theorem chargeVector_independent (n:ℕ) (q:ℤ):LinearIndependent ℂ (chargeVector n q):=
  linearIndependent_of_ne_zero_of_inner_eq_zero
    (fun e=>mixed_vector_nonzero e.val.val) (fun i j h=>chargeVector_orthogonal n q i j h)
def true_chiral_basis (n:ℕ) (q:ℤ):Module.Basis (ExDegreeCharge n q) ℂ (chiralChargeLayer n q):=
  Module.Basis.span (chargeVector_independent n q)
theorem true_chiral_rank (n:ℕ) (q:ℤ):
    Module.finrank ℂ (chiralChargeLayer n q)=Fintype.card (ExDegreeCharge n q):=
  Module.finrank_eq_card_basis (true_chiral_basis n q)
end AdS4CFT3.D4FluxActualABJMChiralFixedPhysicalChargeSpan
#print axioms AdS4CFT3.D4FluxActualABJMChiralFixedPhysicalChargeSpan.complete_actual_chiral_charge
#print axioms AdS4CFT3.D4FluxActualABJMChiralFixedPhysicalChargeSpan.true_chiral_rank
