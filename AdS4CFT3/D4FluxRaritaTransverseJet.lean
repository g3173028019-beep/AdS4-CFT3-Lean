import AdS4CFT3.D4FluxInternalRaritaSchwingerProjection

/-! # The differential reason the transverse internal spin-3/2 block decouples

Use the full Clifford anticommutator on a covariant one-jet of the
internal vector-spinor. In a Levi-Civita orthonormal normal frame the
slot and spinor connections are both carried by ∇ⱼψᵢ; Clifford
compatibility gives ∇ⱼ(cψ)=Σᵢ γᵢ ∇ⱼψᵢ. Compute explicitly

  c(Dψ)+D(cψ)=2 div ψ.

Hence on gamma-traceless sections, gamma-tracelessness of the
componentwise Dirac wave is *equivalent* to transversality. It is
not a consequence of the algebraic projection of the value alone.
No curvature-spectrum table enters this first-order identity. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaTransverseJet
open D4FluxInternalRaritaSchwingerProjection (Fiber Matrices Clifford trace section₇ projector)
variable {S:Type*} [AddCommGroup S] [Module ℂ S]
abbrev Axis:=Fin 7
abbrev Jet (S:Type*):=Axis→Axis→S
def full (G:Matrices S):Prop:=∀i j:Axis,∀u:S,G i (G j u)+G j (G i u)=if i=j then (2:ℂ) • u else 0
theorem squares (G:Matrices S) (H:full G):Clifford G:=by
  intro i s;have T:=H i i s;rw [if_pos rfl] at T
  have e:(2:ℂ) • G i (G i s)=(2:ℂ) • s:=by
    rw [show (2:ℂ)=1+1 by norm_num,add_smul,one_smul]
    rw [show (2:ℂ)=1+1 by norm_num,add_smul,one_smul] at T
    simpa only [add_smul,one_smul] using T
  exact (smul_right_injective S (by norm_num:(2:ℂ)≠0)) e
def dirac (G:Matrices S) (J:Jet S):Fiber S:=fun i=>∑j:Axis,G j (J j i)
def traceJet (G:Matrices S) (J:Jet S) (j:Axis):S:=∑i:Axis,G i (J j i)
def traceDerivative (G:Matrices S) (J:Jet S):S:=∑j:Axis,G j (traceJet G J j)
def divergence (J:Jet S):S:=∑i:Axis,J i i
theorem covariant_identity (G:Matrices S) (H:full G) (J:Jet S):
    trace G (dirac G J)+traceDerivative G J=(2:ℂ) • divergence J:=by
  change (∑i:Axis,G i (∑j:Axis,G j (J j i)))+
      (∑j:Axis,G j (∑i:Axis,G i (J j i)))=_
  simp only [map_sum]
  rw [Finset.sum_comm (f:=fun i j:Axis=>G i (G j (J j i))),←Finset.sum_add_distrib]
  have e (j:Axis):(∑i:Axis,G i (G j (J j i)))+(∑i:Axis,G j (G i (J j i)))=(2:ℂ) • J j j:=by
    rw [←Finset.sum_add_distrib]
    have hh (i:Axis):G i (G j (J j i))+G j (G i (J j i))=if i=j then (2:ℂ) • J j i else 0:=H i j (J j i)
    simp_rw [hh];simp
  simp_rw [e];simp [divergence,Finset.smul_sum]
theorem trace_defect (G:Matrices S) (H:full G) (J:Jet S) (P:∀j,traceJet G J j=0):
    trace G (dirac G J)=(2:ℂ) • divergence J:=by
  have E:=covariant_identity G H J
  simpa [traceDerivative,P] using E
theorem preserve_iff (G:Matrices S) (H:full G) (J:Jet S) (P:∀j,traceJet G J j=0):
    projector G (dirac G J)=dirac G J ↔ divergence J=0:=by
  rw [D4FluxInternalRaritaSchwingerProjection.fixed G (squares G H),trace_defect G H J P]
  constructor
  · intro E;apply smul_right_injective S (by norm_num:(2:ℂ)≠0);simpa using E
  · intro E;rw [E,smul_zero]
/-- For a trace-free section the exact part subtracted by the projection
is the *measured* divergence, with coefficient 2/7. -/
theorem projected (G:Matrices S) (H:full G) (J:Jet S) (P:∀j,traceJet G J j=0) (i:Axis):
    projector G (dirac G J) i=dirac G J i-(2/7:ℂ) • G i (divergence J):=by
  rw [D4FluxInternalRaritaSchwingerProjection.action,trace_defect G H J P]
  change _-(1/7:ℂ) • G i ((2:ℂ) • divergence J)=_
  rw [map_smul,smul_smul];norm_num
end AdS4CFT3.D4FluxRaritaTransverseJet
#print axioms AdS4CFT3.D4FluxRaritaTransverseJet.covariant_identity
#print axioms AdS4CFT3.D4FluxRaritaTransverseJet.preserve_iff
