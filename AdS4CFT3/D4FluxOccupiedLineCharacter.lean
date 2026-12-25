import AdS4CFT3.D4FluxSingleStringColor
import AdS4CFT3.D4VacuumPhysicalEdgeDressing

/-! # The nonabelian little group and the occupied color-line character

The single-flux stabilizer is not a Cartan torus: each unoccupied block
has a full U(N−1). Derive from preservation of the actual rank-one
spectral projector that the occupied line carries a unitary character,
while nothing in the argument diagonalizes the spectator block. The
two-node occupied matter field is a section of L⊗R*, so kM diagonal
quanta can cancel the CS character of the bare monopole operator. -/
noncomputable section
namespace AdS4CFT3.D4FluxOccupiedLineCharacter
open Matrix Complex
open ABJM (UN ColorMatrix bifundamental phaseUnitary)
open D4VacuumSpectralColorTags (hadj projector)
def Keeps {n:ℕ} (U:UN n) (h:Fin n):Prop:=hadj U (projector h)=projector h
def coeff {n:ℕ} (U:UN n) (h:Fin n):ℂ:=U.val h h
theorem commutes {n:ℕ} {U:UN n} {h:Fin n} (u:Keeps U h) :
    U.val*projector h=projector h*U.val := by
  have e:=congrArg (fun X:ColorMatrix n=>X*U.val) u
  simpa only [hadj,mul_assoc,Matrix.UnitaryGroup.star_mul_self,mul_one] using e
theorem row {n:ℕ} {U:UN n} {h:Fin n} (u:Keeps U h) (k:Fin n) :
    U.val h k=if k=h then coeff U h else 0 := by
  by_cases a:k=h
  · subst k;simp [coeff]
  · have e:=congrFun (congrFun (commutes u) h) k
    simpa [projector,Matrix.mul_diagonal,Matrix.diagonal_mul,a] using e.symm
theorem column {n:ℕ} {U:UN n} {h:Fin n} (u:Keeps U h) (k:Fin n) :
    U.val k h=if k=h then coeff U h else 0 := by
  by_cases a:k=h
  · subst k;simp [coeff]
  · have e:=congrFun (congrFun (commutes u) k) h
    simpa [projector,Matrix.mul_diagonal,Matrix.diagonal_mul,a] using e
theorem unitary_character {n:ℕ} {U:UN n} {h:Fin n} (u:Keeps U h) :
    coeff U h*star (coeff U h)=1 := by
  have e:=congrFun (congrFun U.property.2 h) h
  change (∑ k,U.val h k*star (U.val h k))=(1:ColorMatrix n) h h at e
  simp_rw [row u] at e
  simpa [apply_ite,ite_mul] using e
theorem coefficient_nz {n:ℕ} {U:UN n} {h:Fin n} (u:Keeps U h) : coeff U h≠0 := by
  intro z;have e:=unitary_character u;rw [z,zero_mul] at e;exact zero_ne_one e
theorem character_mul {n:ℕ} {U V:UN n} {h:Fin n} (u:Keeps U h) :
    coeff (U*V) h=coeff U h*coeff V h := by
  change (∑k,U.val h k*V.val k h)=_;simp_rw [row u];simp [ite_mul,coeff]

def phase {n:ℕ} (U V:UN n) (h j:Fin n):ℂ:=coeff U h*star (coeff V j)
theorem phase_nz {n:ℕ} {U V:UN n} {h j:Fin n} (u:Keeps U h) (v:Keeps V j) :
    phase U V h j≠0:=mul_ne_zero (coefficient_nz u) (mt star_eq_zero.mp (coefficient_nz v))
theorem parallel_letter {n:ℕ} {U V:UN n} {h j:Fin n} (u:Keeps U h) (v:Keeps V j)
    (Y:ColorMatrix n) : bifundamental (U,V) Y h j=phase U V h j*Y h j := by
  have rowmul (k:Fin n):(U.val*Y) h k=coeff U h*Y h k:=by
    rw [Matrix.mul_apply];simp_rw [row u];simp [ite_mul]
  change (U.val*Y*star V.val) h j=_
  rw [Matrix.mul_apply];simp_rw [rowmul]
  change (∑k,coeff U h*Y h k*star (V.val j k))=_
  simp_rw [row v];simp [apply_ite,mul_ite,phase];ring

def localized {n:ℕ} (h:Fin n) (g:Circle):UN n:=
  phaseUnitary (fun k=>if k=h then g else 1)
theorem localized_keeps {n:ℕ} (h:Fin n) (g:Circle):Keeps (localized h g) h := by
  ext i j
  change ((localized h g).val*projector h*star (localized h g).val) i j=(projector h) i j
  simp only [localized,phaseUnitary,projector,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply]
  by_cases e:i=j
  · subst j;by_cases f:i=h
    · subst i;simp [←Circle.coe_inv_eq_conj,Complex.star_def]
    · simp [f]
  · simp [e]
theorem value {n:ℕ} (h:Fin n) (g:Circle):coeff (localized h g) h=(g:ℂ) := by
  simp [localized,coeff,phaseUnitary]
theorem faithful {n:ℕ} (h j:Fin n) (a:ℤ) :
    (∀U V:UN n,Keeps U h→Keeps V j→phase U V h j^a=1) ↔ a=0 := by
  constructor
  · intro e;apply D4VacuumPhysicalEdgeDressing.faithful_int;intro g
    have z:=e (localized h g) (localized j 1) (localized_keeps ..) (localized_keeps ..)
    simpa [phase,value,←Circle.coe_zpow,←Circle.coe_eq_one] using z
  · rintro rfl;intros;simp
end AdS4CFT3.D4FluxOccupiedLineCharacter
#print axioms AdS4CFT3.D4FluxOccupiedLineCharacter.parallel_letter
#print axioms AdS4CFT3.D4FluxOccupiedLineCharacter.faithful
