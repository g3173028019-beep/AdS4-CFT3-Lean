import AdS4CFT3.M2CherednikDiagonalGeometry
import AdS4CFT3.M2HiggsMixedTraceOrbit
import Mathlib.RingTheory.MvPolynomial.Homogeneous
/-! # The original bounded mixed traces in the all-rank PBW phase variables
The old Higgs coordinates carry a particle index and a choice of complex
flavor. Splitting that Boolean into the inner x and outer y polynomial
variables intertwines the genuine simultaneous permutation, not two
independent symmetric groups. Thus CP47's finite-rank bound survives
unchanged in the CP49 symbol space. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
namespace GeometricTrace
open M2HiggsMixedTrace (Weight Functions Coordinate)
variable {N:ℕ}

def split (N:ℕ):Coordinate N≃Fin N⊕Fin N where
  toFun:=fun ⟨i,b⟩=>if b then Sum.inl i else Sum.inr i
  invFun:=Sum.elim (fun i=>(i,true)) (fun i=>(i,false))
  left_inv:=by rintro ⟨i,b⟩;cases b <;>rfl
  right_inv:=by rintro (i|i) <;>rfl

def phaseEquiv (N:ℕ):Functions N≃ₐ[ℂ] Phase N:=
  (MvPolynomial.renameEquiv ℂ (split N)).trans (MvPolynomial.sumAlgEquiv ℂ (Fin N) (Fin N))

theorem x_identification (i:Fin N):phaseEquiv N (X (i,false))=C (X i):=by
  change MvPolynomial.sumAlgEquiv ℂ (Fin N) (Fin N) (MvPolynomial.rename (split N) (X (i,false)))=_
  rw [MvPolynomial.rename_X];exact MvPolynomial.sumAlgEquiv_X_inr ℂ _ _ i

theorem y_identification (i:Fin N):phaseEquiv N (X (i,true))=X i:=by
  change MvPolynomial.sumAlgEquiv ℂ (Fin N) (Fin N) (MvPolynomial.rename (split N) (X (i,true)))=_
  rw [MvPolynomial.rename_X];exact MvPolynomial.sumAlgEquiv_X_inl ℂ _ _ i

def moment (N:ℕ)(w:Weight):Phase N:=∑i:Fin N,C ((X i:State N)^w.1)*(X i)^w.2
def totalWeight (w:Weight):ℕ:=w.1+w.2
def FiniteWeight (N:ℕ):= {w:Weight // totalWeight w≤N}
def boundedMoments (N:ℕ):Set (Phase N):=Set.range (fun w:FiniteWeight N=>moment N w.val)

theorem moment_is_trace (N:ℕ)(w:Weight):phaseEquiv N (M2HiggsMixedTrace.mixedTrace N w)=moment N w:=by
  rw [M2HiggsMixedTrace.mixedTrace,map_sum,moment];apply Finset.sum_congr rfl;intro i _
  simp only [M2HiggsMixedTrace.particle,map_mul,map_pow,x_identification,y_identification]

theorem momentum_homogeneous (N:ℕ)(w:Weight):(moment N w).IsHomogeneous w.2:=by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _;exact MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _

def originalAction (g:Group N):Functions N→ₐ[ℂ] Functions N:=
  MvPolynomial.rename (fun i:Coordinate N=>(g i.1,i.2))

theorem diagonal_intertwines (g:Group N)(P:Functions N):
    diagonal g (phaseEquiv N P)=phaseEquiv N (originalAction g P):=by
  induction P using MvPolynomial.induction_on with
  | C a=>
    change diagonal g (phaseEquiv N (algebraMap ℂ _ a))=_
    rw [AlgEquiv.commutes]
    change MvPolynomial.rename g (MvPolynomial.map _ (C (C a)))=_
    rw [MvPolynomial.map_C];simp [M2DunklFinite.relabel,originalAction,
      MvPolynomial.rename_C,phaseEquiv]
  | add _ _ h k=>rw [map_add,diagonal_add,map_add,map_add,h,k]
  | mul_X P i h=>
    rw [map_mul,diagonal_mul,map_mul,map_mul,h]
    congr 1
    obtain ⟨i,b⟩:=i;cases b
    · rw [x_identification,originalAction,MvPolynomial.rename_X]
      change diagonal g (C (X i))=phaseEquiv N (X (g i,false))
      rw [x_identification];simp [diagonal,M2DunklFinite.relabel]
    · rw [y_identification,originalAction,MvPolynomial.rename_X]
      change diagonal g (X i)=phaseEquiv N (X (g i,true))
      rw [y_identification];simp [diagonal]

theorem bounded_image (N:ℕ):boundedMoments N=
    phaseEquiv N '' {F|∃w:Weight,totalWeight w≤N∧M2HiggsMixedTrace.mixedTrace N w=F}:=by
  ext P;constructor
  · rintro ⟨w,rfl⟩;exact ⟨_,⟨w.val,w.property,rfl⟩,moment_is_trace N w.val⟩
  · rintro ⟨_,⟨w,small,rfl⟩,rfl⟩;exact ⟨⟨w,small⟩,(moment_is_trace N w).symm⟩

/-- Structural comparison. The sole input is the original simultaneous
invariant ring theorem, never a putative fact about quantum generators. -/
theorem finite_phase_generators_of_classical
    (old:∀R:Functions N,(∀g:Group N,originalAction g R=R) ↔
      R∈Algebra.adjoin ℂ {F|∃w:Weight,totalWeight w≤N∧M2HiggsMixedTrace.mixedTrace N w=F})
    (P:Phase N):phaseInvariant P ↔ P∈Algebra.adjoin ℂ (boundedMoments N):=by
  rw [invariant_iff_polynomial_fixed,bounded_image]
  change (∀g:Group N,diagonal g P=P) ↔ P∈Algebra.adjoin ℂ ((phaseEquiv N).toAlgHom '' _)
  rw [Algebra.adjoin_image]
  constructor
  · intro h;refine ⟨(phaseEquiv N).symm P,(old _).mp ?_,(phaseEquiv N).apply_symm_apply P⟩
    intro g;apply (phaseEquiv N).injective
    rw [←diagonal_intertwines,AlgEquiv.apply_symm_apply,h g]
  · rintro ⟨R,hin,rfl⟩;intro g
    change diagonal g (phaseEquiv N R)=phaseEquiv N R
    rw [diagonal_intertwines,(old R).mpr hin g]

#print axioms moment_is_trace
#print axioms finite_phase_generators_of_classical
end GeometricTrace
end AdS4CFT3.M2CherednikPBW
