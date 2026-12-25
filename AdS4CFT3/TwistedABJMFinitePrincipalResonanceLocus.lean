import AdS4CFT3.TwistedABJMBoundedEscapeResonance
import AdS4CFT3.TwistedABJMPrincipalNonresonance
/-! # The refined physical resonance locus is a finite closed union
For each fixed N,k the necessary noncompact monomials have a finite
integer exponent box and a bounded positive active rank. On real
chemical angles the resonance equations are continuous
exponentials of linear angle moments; therefore their union
is closed and the finite-rank nonescape criterion defines an
open physical parameter set, without an all-integer rational
independence assumption. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

def labelRadius(N:ℕ):ℕ:=4*N^2
abbrev BoundedExponent(N:ℕ):={e:Fin 4→ℤ//∀a,|e a|≤4*(N:ℤ)^2}

theorem labelRadius_cast(N:ℕ):(labelRadius N:ℤ)=4*(N:ℤ)^2:=by simp [labelRadius]

def encodeBoundedExponent(N:ℕ)(e:BoundedExponent N)(a:Fin 4):Fin (2*labelRadius N+1):=
  ⟨(e.val a+(labelRadius N:ℤ)).toNat,by
    have B:=abs_le.mp (e.property a)
    have C:=labelRadius_cast N
    omega⟩

theorem encodeBoundedExponent_injective(N:ℕ):Function.Injective (encodeBoundedExponent N):=by
  intro e f H
  apply Subtype.ext
  funext a
  have R:=congrArg (fun z:Fin 4→Fin (2*labelRadius N+1)=>(z a).val) H
  change (e.val a+(labelRadius N:ℤ)).toNat=(f.val a+(labelRadius N:ℤ)).toNat at R
  have E:=abs_le.mp (e.property a)
  have Q:=abs_le.mp (f.property a)
  have C:=labelRadius_cast N
  omega

instance (N:ℕ):Finite (BoundedExponent N):=
  Finite.of_injective (encodeBoundedExponent N) (encodeBoundedExponent_injective N)

abbrev FiniteResonanceLabel (N:ℕ):=
  {r:Fin (N+1)×BoundedExponent N//0<r.1.val∧exponentDegree r.2.val=(r.1.val:ℤ)}

theorem bounded_resonance_finite_labels(Y:Flavors)(τ:ℂ)(k N:ℕ):
    boundedDegreeResonance Y τ k N↔
      ∃r:FiniteResonanceLabel N,τ^r.val.1.val*(exponentValue Y r.val.2.val)^k=1:=by
  constructor
  · rintro ⟨m,mp,mb,e,D,B,R⟩
    exact ⟨⟨(⟨m,by omega⟩,⟨e,B⟩),mp,D⟩,R⟩
  · rintro ⟨r,R⟩
    exact ⟨r.val.1.val,r.property.1,by omega,r.val.2.val,r.property.2,r.val.2.property,R⟩

theorem finite_label_phase_continuous {N:ℕ}(k:ℕ)(τ:ℂ)(r:FiniteResonanceLabel N):
    Continuous (fun θ:Angles=>τ^r.val.1.val*(exponentValue (phaseFugacity θ) r.val.2.val)^k):=by
  simp_rw [phase_exponentValue]
  unfold signedAngleMoment
  fun_prop

theorem finite_principal_resonance_locus_closed(k N:ℕ)(τ:ℂ):
    IsClosed {θ:Angles | boundedDegreeResonance (phaseFugacity θ) τ k N}:=by
  have E:{θ:Angles | boundedDegreeResonance (phaseFugacity θ) τ k N}=
      ⋃ r:FiniteResonanceLabel N,{θ:Angles | τ^r.val.1.val*(exponentValue (phaseFugacity θ) r.val.2.val)^k=1}:=by
    ext θ
    rw [Set.mem_setOf_eq,Set.mem_iUnion,bounded_resonance_finite_labels]
    rfl
  rw [E]
  exact isClosed_iUnion_of_finite (fun r=>isClosed_eq (finite_label_phase_continuous k τ r) continuous_const)

theorem finite_principal_nonresonance_open(k N:ℕ)(τ:ℂ):
    IsOpen {θ:Angles | ¬boundedDegreeResonance (phaseFugacity θ) τ k N}:=
  (finite_principal_resonance_locus_closed k N τ).isOpen_compl

#print axioms finite_principal_nonresonance_open
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
