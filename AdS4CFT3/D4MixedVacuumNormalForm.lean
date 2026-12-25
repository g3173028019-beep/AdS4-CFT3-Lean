import AdS4CFT3.D4MixedLayoutSlice
import AdS4CFT3.D4VacuumSeparatingFlavorSmear

/-! # Constructing a stack frame for every finite-color ABJM vacuum

Stack labels are the distinct four-flavor rank-one Gram matrices in the
diagonal vacuum, not merely distinct radii. The finite fibers give one
color layout and the local radii/phases are separated before any
perturbation is supplied. An actual unitary diagonal gauge transformation
aligns the brane phases inside each stack. Composing this with the archive's
simultaneous biunitary normal form reaches arbitrary, nondiagonal vacua. -/
noncomputable section
namespace AdS4CFT3.D4MixedVacuumNormalForm
open Matrix
open ABJM (UN normalizedPotential)
open D4CollectiveCSDiagonalVacua (V)
open D4VacuumMatterVariation (Field)
open D4VacuumColorBlocks (diagonalField)
open D4VacuumBiunitaryHessian (transform)
open D4VacuumSeparatingFlavorSmear (gram)
open D4MixedBlockLayout (Layout sameBlock)
open D4MixedLayoutSlice (Distinct positions background)
theorem finite_partition {n:ℕ} (v:Fin n→V) :
    ∃ (P:Layout n) (a:Fin P.count→V),Distinct P a ∧
      (∀c,0<P.rank c) ∧ ∀i,gram (v i)=gram (positions P a i) := by
  classical
  let X:=Set.range (fun i=>gram (v i))
  letI : Fintype X:=Fintype.ofFinite X
  let e:=Fintype.equivFin X
  let lab (i:Fin n):Fin (Fintype.card X):=e ⟨gram (v i),i,rfl⟩
  let m (c:Fin (Fintype.card X)):=Fintype.card {i:Fin n // lab i=c}
  let loc (c:Fin (Fintype.card X)):Fin (m c)≃{i:Fin n // lab i=c}:=(Fintype.equivFin _).symm
  let P:Layout n:=⟨_,m,(Equiv.sigmaCongrRight loc).trans (Equiv.sigmaFiberEquiv lab)⟩
  let rep (x:X):Fin n:=Classical.choose x.property
  have gives (x:X):gram (v (rep x))=x.val:=Classical.choose_spec x.property
  let a (c:Fin P.count):V:=v (rep (e.symm c))
  have gr (c:Fin P.count):gram (a c)=(e.symm c).val:=gives _
  have rank_pos (c:Fin P.count):0<P.rank c:=by
    change 0<Fintype.card {i:Fin n // lab i=c}
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨rep (e.symm c),?_⟩⟩
    change e ⟨gram (v (rep (e.symm c))),_⟩=c
    apply e.symm.injective;rw [e.symm_apply_apply];exact Subtype.ext (gives _)
  have color_label (i:Fin n):(P.index.symm i).1=lab i:=rfl
  refine ⟨P,a,?_,rank_pos,?_⟩
  · intro c d ne he
    have q:gram (a c)=gram (a d):=(D4VacuumSeparatingFlavorSmear.gram_iff ..).mpr
      ((D4CollectiveHiggsGram.signature ..).mp he)
    rw [gr,gr] at q;exact ne (e.symm.injective (Subtype.ext q))
  · intro i;rw [positions,color_label,gr]
    change gram (v i)=(e.symm (e ⟨gram (v i),_⟩)).val;rw [e.symm_apply_apply]
theorem align {a b:V} (e:gram a=gram b) : ∃g:Circle,g • b=a := by
  apply ABJM.scalar_gram_phase;intro i j
  simpa only [gram,mul_comm] using congrFun (congrFun e j) i
def gauge {n:ℕ} (g:Fin n→Circle):UN n×UN n:=(ABJM.phaseUnitary g,1)
theorem phases {n:ℕ} (g:Fin n→Circle) (v:Fin n→V) :
    transform (gauge g) (diagonalField v)=diagonalField (fun i=>g i • v i) := by
  funext a
  change Matrix.diagonal (fun i=>(g i:ℂ))*Matrix.diagonal (fun i=>v i a)*star (1:ABJM.ColorMatrix n)=_
  simp only [star_one,mul_one,Matrix.diagonal_mul_diagonal,diagonalField];rfl
theorem diagonal_layout {n:ℕ} (v:Fin n→V) :
    ∃ (P:Layout n) (a:Fin P.count→V) (g:Fin n→Circle),Distinct P a ∧
      (∀c,0<P.rank c) ∧ diagonalField v=transform (gauge g) (background P a) := by
  obtain ⟨P,a,d,r,e⟩:=finite_partition v
  have phase (i:Fin n):∃g:Circle,g • (positions P a i)=v i:=align (e i)
  choose g h using phase
  refine ⟨P,a,g,d,r,?_⟩
  rw [D4MixedLayoutSlice.diagonal,phases,show (fun i=>g i • positions P a i)=v from funext h]
theorem every_vacuum {n:ℕ} {Y:Field n} (h:normalizedPotential Y=0) :
    ∃ (P:Layout n) (a:Fin P.count→V) (p:UN n×UN n),Distinct P a ∧
      (∀c,0<P.rank c) ∧ Y=transform p (background P a) := by
  obtain ⟨p,v,e⟩:=(ABJM.vacuum_iff_unitary_orbit_diagonal Y).mp h
  have y:Y=transform p (diagonalField v):=funext e
  obtain ⟨P,a,g,d,r,f⟩:=diagonal_layout v
  refine ⟨P,a,p*gauge g,d,r,?_⟩
  rw [y,f,D4VacuumBiunitaryHessian.comp]

end AdS4CFT3.D4MixedVacuumNormalForm
#print axioms AdS4CFT3.D4MixedVacuumNormalForm.every_vacuum
