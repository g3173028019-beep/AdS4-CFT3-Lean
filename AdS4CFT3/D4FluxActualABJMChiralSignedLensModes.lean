import AdS4CFT3.D4FluxActualABJMChiralMixedHaarGram
import AdS4CFT3.D4FluxActualABJMChiralMixedHopfCharge
import AdS4CFT3.D4FluxActualScalarKKPhysicalJoin

/-! # Actual signed chiral scalar modes in the physical lens tower

The mixed A,B harmonics have genuine nonzero Haar vectors
and exact continuous physical Hopf character q=#A−#B.
Thus the real lens deck condition is k | q−m, without
assuming k divides the total matter degree. On the
untwisted lens the actual weak scalar eigenvalue is
D(D+6); the original coupled local trace/flux residual
has the BPS light dimension D/2. In particular neutral
mesonic A B harmonics are genuine degree-two light modes
for every k, not degree constrained by same-Y descent. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralSignedLensModes
open MvPolynomial
open scoped InnerProductSpace
open D4FluxActualComplexPlaneRadialEuler (Ex)
open D4FluxActualABJMChiralSignedRowSelection (signedWeight)
open D4FluxActualABJMChiralMixedComplexStructure (mixedMode true_mixed_harmonic)
open D4FluxActualABJMChiralMixedHopfCharge (true_mixed_charge)
open D4FluxActualABJMChiralMixedHaarGram (true_mixed_probability_pair)
open D4FluxActualHolomorphicHaarGram (moment moment_pos)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualHaarFormHilbertRestriction (H)
open D4FluxActualTensorHaarHarmonicLayers (scalarRep scalarHaar_rep)
open D4FluxActualTensorTestAdjoints (scalar_pair)
open D4FluxActualHaarFormCircleAction (turn)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff)
open D4FluxActualHaarDeckProjection (equivariant_mem)
open D4FluxActualScalarWeakLensTower (scalarRep_turn lens eigen actualWeak layer_weak actual_weak_iff)
open D4FluxActualScalarKKPhysicalJoin (traceResidualActual formResidualActual scalar_mode_equiv trace_flux_boundary)
open D4FluxKKTraceFluxScalarMixing (light heavy ms mt kinetic active)
def mixedVector (e:Ex):H 0:=scalarRep (mixedMode e)
theorem true_mixed_gram (e f:Ex):
    inner ℂ (mixedVector e) (mixedVector f)/area=if e=f then (moment e:ℂ) else 0:=by
  rw [mixedVector,mixedVector,scalar_pair,true_mixed_probability_pair]
theorem mixed_vector_nonzero (e:Ex):mixedVector e≠0:=by
  intro H
  have E:=true_mixed_gram e e
  rw [H,inner_zero_left,zero_div,if_pos rfl] at E
  exact (show (moment e:ℂ)≠0 by exact_mod_cast (moment_pos e).ne') E.symm
theorem mixed_vector_hopf (e:Ex) (t:ℝ):
    turn 0 t (mixedVector e)=phase (signedWeight (e:Fin 4→ℕ)) t • mixedVector e:=by
  rw [mixedVector,scalarRep_turn,true_mixed_charge,map_smul]
theorem mixed_lens_membership {k:ℕ} (hk:0<k) (m:ℤ) (e:Ex):
    mixedVector e∈lens e.degree k m↔(k:ℤ)∣signedWeight (e:Fin 4→ℕ)-m:=by
  change (mixedVector e∈D4FluxActualHaarHarmonicOrthogonality.layer 0 e.degree ∧
    mixedVector e∈D4FluxActualHaarDeckProjection.equivariant 0 k m)↔_
  have L:mixedVector e∈D4FluxActualHaarHarmonicOrthogonality.layer 0 e.degree:=
    (scalarHaar_rep _ _).mpr ⟨_,true_mixed_harmonic e,rfl⟩
  rw [and_iff_right L,equivariant_mem,mixed_vector_hopf,←deck_phase_iff hk]
  exact ⟨fun E=>smul_left_injective ℂ (mixed_vector_nonzero e) E,fun E=>by rw [E]⟩
theorem actual_signed_weak {k:ℕ} (hk:0<k) (e:Ex) (h:(k:ℤ)∣signedWeight (e:Fin 4→ℕ)):
    actualWeak k 0 (eigen e.degree) (mixedVector e):=by
  apply (actual_weak_iff _ _ _ _).mpr
  apply layer_weak
  exact (mixed_lens_membership hk 0 e).mpr (by simpa using h)
theorem true_signed_scalar_residual (e:Ex) (h b x y:ℝ):
    (traceResidualActual (mixedMode e) h b x=0∧formResidualActual (mixedMode e) h b y=0)↔
      (light e.degree x y=ms e.degree*light e.degree h b∧
        heavy e.degree x y=mt e.degree*heavy e.degree h b):=
  scalar_mode_equiv (true_mixed_harmonic e) (mixed_vector_nonzero e) h b x y
theorem signed_light_dimension (e:Ex):
    (0 < kinetic e.degree↔2≤e.degree)∧
      ((e.degree:ℝ)/2)*((e.degree:ℝ)/2-3)=ms e.degree/4:=by
  exact ⟨active _,(trace_flux_boundary _ _).1.mpr (Or.inl rfl)⟩
end AdS4CFT3.D4FluxActualABJMChiralSignedLensModes
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedLensModes.mixed_lens_membership
#print axioms AdS4CFT3.D4FluxActualABJMChiralSignedLensModes.true_signed_scalar_residual
