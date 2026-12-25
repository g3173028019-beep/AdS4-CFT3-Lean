import AdS4CFT3.SingletonChirality
import AdS4CFT3.SingletonTensorStates
/-! Positive-root operators for the D₃ ≅ A₃ identification on the
actual three-fermion Fock kets. The orientation is fixed by the
fundamental and dual matrix-unit actions, including the dual minus
sign, not only by comparing the three Cartan eigenvalues. -/
noncomputable section
namespace AdS4CFT3.SingletonFlavorRoots
open SingletonKets SingletonBosons SingletonFermions SingletonQuadratures SingletonRealization SingletonGround
open SingletonTensorStates SingletonParity FlavorCartans BPSSquares GradedKetModel
set_option backward.isDefEq.respectTransparency false

def icoeff (up:Bool) : ℂ:=if up then Complex.I else -Complex.I
def shift (a:A) (up:Bool) : Operator:=(1/2:ℂ) • (ferm (a,false)+icoeff up • ferm (a,true))
def stepZ (a:A) (up:Bool) (s:S):ℤ:=if decide (a.castSucc∈s.val)=up then 0 else edge (a,false) s
private theorem numer : ∀ (a:A) (up:Bool) (s:S),edge (a,false) s+signZ up*edge (a,true) s=2*stepZ a up s:=by decide

theorem shift_on (a:A) (up:Bool) (n m:ℕ) (s:S) :
    shift a up (ket (n,m,s))=(stepZ a up s:ℂ) • ket (n,m,flip (a,false) s) := by
  change (1/2:ℂ) • (ferm (a,false) (ket (n,m,s))+icoeff up • ferm (a,true) (ket (n,m,s)))=_
  rw [ket_action,ket_action,show flip (a,true) s=flip (a,false) s from rfl,smul_smul,←add_smul,smul_smul];congr 1
  have eq: (edge (a,false) s:ℂ)+(signZ up:ℂ)*(edge (a,true) s:ℂ)=2*(stepZ a up s:ℂ):=by exact_mod_cast numer a up s
  change (1/2:ℂ)*(1*(edge (a,false) s:ℂ)+icoeff up*(Complex.I*(edge (a,true) s:ℂ)))=_
  calc _=(1/2:ℂ)*((edge (a,false) s:ℂ)+(signZ up:ℂ)*(edge (a,true) s:ℂ)):=by
         cases up <;> simp [icoeff,signZ,←mul_assoc,←pow_two,Complex.I_sq]
       _=_:=by rw [eq];ring

def holLabel (i:Fin 4) : S:= ![hol,⟨{0},by decide⟩,⟨{1},by decide⟩,⟨{2},by decide⟩] i
def dualLabel (i:Fin 4) : S:= ![⟨∅,by decide⟩,⟨{1,2},by decide⟩,⟨{0,2},by decide⟩,SingletonGround.anti] i
def dualSign (i:Fin 4) : ℤ:= ![-1,1,-1,1] i
def holKet (n m:ℕ) (i:Fin 4):V:=ket (n,m,holLabel i)
def dualKet (n m:ℕ) (i:Fin 4):V:=(dualSign i:ℂ) • ket (n,m,dualLabel i)

/-- (first raised oscillator, second oscillator, raising/lowering on
the second). SU(4) flavor order is (+++),(+--),(-+-),(--+). -/
def chart (i j:Fin 4): A×A×Bool :=
  if i=0 then (if j=1 then (1,2,true) else if j=2 then (0,2,true) else (0,1,true))
  else if i=1 then (if j=2 then (0,1,false) else (0,2,false)) else (1,2,false)
def out (d:A×A×Bool) (s:S):S:=flip (d.1,false) (flip (d.2.1,false) s)
def ampZ (d:A×A×Bool) (s:S):ℤ:=stepZ d.2.1 d.2.2 s*stepZ d.1 true (flip (d.2.1,false) s)
def orient (i j:Fin 4):ℤ:=ampZ (chart i j) (holLabel j)
def root (i j:Fin 4):Operator:=(orient i j:ℂ) • (shift (chart i j).1 true *shift (chart i j).2.1 (chart i j).2.2)

theorem root_on (i j:Fin 4) (n m:ℕ) (s:S) :
    root i j (ket (n,m,s))=((orient i j*ampZ (chart i j) s:ℤ):ℂ) • ket (n,m,out (chart i j) s) := by
  rw [root,LinearMap.smul_apply,Module.End.mul_apply,shift_on,map_smul,shift_on,smul_smul,smul_smul];simp [out,ampZ,mul_assoc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem hol_table : ∀ i j l:Fin 4,i<j→
    (orient i j*ampZ (chart i j) (holLabel l)=if l=j then 1 else 0) ∧ (l=j→ out (chart i j) (holLabel l)=holLabel i):=by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem dual_table : ∀ i j l:Fin 4,i<j→
    (dualSign l*(orient i j*ampZ (chart i j) (dualLabel l))=if l=i then -dualSign j else 0) ∧
    (l=i→ out (chart i j) (dualLabel l)=dualLabel j):=by decide

theorem matrix_units (i j:Fin 4) (h:i<j) (l:Fin 4) (n m:ℕ) :
    root i j (holKet n m l)=(if l=j then holKet n m i else 0) ∧
    root i j (dualKet n m l)=(if l=i then -dualKet n m j else 0) := by
  constructor
  · unfold holKet;rw [root_on,(hol_table i j l h).1]
    by_cases hl:l=j
    · subst l;simp [(hol_table i j j h).2 rfl]
    · simp [hl]
  · unfold dualKet;rw [map_smul,root_on,smul_smul,←Int.cast_mul,(dual_table i j l h).1]
    by_cases hl:l=i
    · subst l;simp [(dual_table i j i h).2 rfl,neg_smul]
    · simp [hl]

/-- The two selected scalar ground kets are simultaneously Borel
highest states in the fundamental and its dual, respectively. -/
theorem ground_highest (i j:Fin 4) (h:i<j) (b:Bool) : root i j (ket (0,0,component b))=0 := by
  cases b
  · change root i j (holKet 0 0 0)=0;rw [(matrix_units i j h 0 0 0).1,if_neg (by omega)]
  · have e:dualKet 0 0 3=ket (0,0,component true):=by change (1:ℂ) • _=_;rw [one_smul];rfl
    rw [←e,(matrix_units i j h 3 0 0).2,if_neg (by omega)]

end AdS4CFT3.SingletonFlavorRoots
#print axioms AdS4CFT3.SingletonFlavorRoots.matrix_units
