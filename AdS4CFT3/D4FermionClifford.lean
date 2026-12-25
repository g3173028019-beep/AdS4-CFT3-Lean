import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Actual 32-complex-component local IIA Clifford module in ten Lorentzian dimensions.
Five Pauli slots implement Jordan--Wigner. A word acts by a fourth root of unity
and a permutation of the 32 coefficient rows; all finite identities below are
verified by kernel reduction, not by postulating gamma identities. -/
noncomputable section
namespace AdS4CFT3.D4FermionClifford

abbrev State := Fin 32
def bits (s : State) : BitVec 5 := BitVec.ofFin s
def flip (s : State) (i : ℕ) : State := ((bits s) ^^^ ((1 : BitVec 5) <<< i)).toFin
abbrev Spin := State → ℂ
abbrev End := Module.End ℂ Spin

def unitPhase : Fin 4 → ℂ := ![1, Complex.I,-1,-Complex.I]

theorem phase_add (p q : Fin 4) : unitPhase (p+q)=unitPhase p*unitPhase q := by
  fin_cases p <;> fin_cases q <;> norm_num [unitPhase,Fin.reduceFinMk,Complex.I_mul_I]

/-- A Pauli monomial in normal form: flip mask, sign mask, scalar i-power. -/
structure Row where
 x : BitVec 5
 z : BitVec 5
 p : Fin 4
 deriving DecidableEq
def sig (z s:BitVec 5):Fin 4 := ∑ j:Fin 5,if z.getLsbD j && s.getLsbD j then 2 else 0
theorem sig_x (z s t:BitVec 5):sig z (s ^^^ t)=sig z s+sig z t:=by
 unfold sig;rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro j _
 simp only [BitVec.getLsbD_xor];cases z.getLsbD j <;> cases s.getLsbD j <;> cases t.getLsbD j <;> decide
theorem sig_z (z w s:BitVec 5):sig (z ^^^ w) s=sig z s+sig w s:=by
 unfold sig;rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro j _
 simp only [BitVec.getLsbD_xor];cases z.getLsbD j <;> cases w.getLsbD j <;> cases s.getLsbD j <;> decide
def one : Row := ⟨0,0,0⟩
def comp (m n : Row) : Row := ⟨m.x ^^^ n.x,m.z ^^^ n.z,m.p+n.p+sig n.z m.x⟩
def shift (p : Fin 4) (m : Row) : Row := {m with p:=p+m.p}
def phaseAt (m:Row) (s:State):Fin 4:=m.p+sig m.z (bits s)
def atState (m:Row) (s:State):State:=((bits s) ^^^ m.x).toFin
theorem state_comp (m n:Row) (s:State):atState (comp m n) s=atState n (atState m s):=by
 change ((bits s) ^^^ (m.x ^^^ n.x)).toFin = (((bits s) ^^^ m.x) ^^^ n.x).toFin
 rw [BitVec.xor_assoc]
theorem phase_comp (m n:Row) (s:State):phaseAt (comp m n) s=phaseAt m s+phaseAt n (atState m s):=by
 change m.p+n.p+sig n.z m.x+sig (m.z ^^^ n.z) (bits s)= (m.p+sig m.z (bits s))+(n.p+sig n.z ((bits s) ^^^ m.x))
 rw [sig_z,sig_x];abel

def act (m : Row) : End where
  toFun v s := unitPhase (phaseAt m s) * v (atState m s)
  map_add' v w := by funext s;simp [mul_add]
  map_smul' c v := by funext s;simp [smul_eq_mul,mul_left_comm]

@[simp] theorem act_one : act one=1 := by
 apply LinearMap.ext;intro v;funext s
 simp [act,one,phaseAt,atState,sig,bits,unitPhase]
theorem act_comp (m n : Row) : act (comp m n)=act m*act n := by
 apply LinearMap.ext;intro v;funext s
 change unitPhase _ * _=unitPhase _ * (unitPhase _ * _)
 rw [state_comp,phase_comp,phase_add,mul_assoc]
theorem act_shift (p : Fin 4) (m : Row) : act (shift p m)=unitPhase p • act m := by
 apply LinearMap.ext;intro v;funext s
 change unitPhase ((p+m.p)+sig m.z (bits s)) * _=unitPhase p * (unitPhase _ * _)
 rw [add_assoc,phase_add,mul_assoc];rfl
@[simp] theorem act_neg (m : Row) : act (shift 2 m)= -act m := by
 apply LinearMap.ext;intro v;funext s
 have h:=congrFun (LinearMap.congr_fun (act_shift 2 m) v) s
 change _=unitPhase 2*(act m v s) at h
 rw [h];change (-1:ℂ)*_= -_;ring

def occ (i : ℕ) (s : State) : ℕ := ((bits s).getLsbD i).toNat
/-- The Jordan--Wigner prefix is encoded by all bits strictly below the slot. -/
def gam (a : Fin 10) : Row :=
  let i:=a.val/2
  let x:BitVec 5:=(1:BitVec 5) <<< i
  let odd:=a.val%2=1
  ⟨x,(x-1) ^^^ (if odd then x else 0),if a=0 then 1 else if odd then 3 else 0⟩
def word (w : List (Fin 10)) : Row := w.foldr (fun a m => comp (gam a) m) one
def up (a : Fin 10) : Row := if a=0 then shift 2 (gam a) else gam a

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem clifford : (∀ a, comp (gam a) (gam a) = if a=0 then shift 2 one else one) ∧
    (∀ a b, a≠b → comp (gam a) (gam b)=shift 2 (comp (gam b) (gam a))) := by decide

def tangent : Fin 5 → Fin 10 := ![0,4,5,6,7]
def k1 := word [4,5]
def k2 := word [6,7]
def k3 := word [8,9]
def ch := word [0,1,2,3,4,5,6,7,8,9]
/-- Positive orthonormal F_0123; slashing raises the time index. -/
def vol := shift 2 (word [0,1,2,3])
def kap := comp (word [0,4,5,6,7]) ch

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
theorem kappa_clifford :
  comp kap kap=one ∧ comp ch ch=one ∧ kap=shift 2 (word [1,2,3,8,9]) ∧
  (∀ i, comp kap (gam (tangent i))=shift 2 (comp (gam (tangent i)) kap)) ∧
  (kap.x=1) := by decide

/-- The three Kähler bivectors have eigenvalue i(1-2n) on a Fock coefficient. -/
def bivRow (n : Fin 5) : Row := ⟨0,(1:BitVec 5) <<< n.val,1⟩
theorem biv_phase : ∀ n s,phaseAt (bivRow n) s=if (bits s).getLsbD n then 3 else 1 := by decide
theorem biv_state (n:Fin 5) (s:State):atState (bivRow n) s=s:=by simp [atState,bivRow,bits]
theorem kahler_rows : k1=bivRow 2 ∧ k2=bivRow 3 ∧ k3=bivRow 4 := by decide

def projector (sign : ℂ) : End := (1/2:ℂ) • (1+sign • act kap)

theorem kappa_square : act kap*act kap=1 := by
  rw [←act_comp,kappa_clifford.1,act_one]
private theorem project_aux {V:Type*} [AddCommGroup V] [Module ℂ V] (T:Module.End ℂ V)
    (k:ℂ) (v:V) (h:T (T v)=v) (hk:k^2=1) :
    T ((1/2:ℂ) • (v+k • T v))=k • ((1/2:ℂ) • (v+k • T v)) := by
  rw [map_smul,map_add,map_smul,h,smul_comm k (1/2:ℂ)]
  congr 1
  rw [smul_add,smul_smul,←sq,hk,one_smul,add_comm]
theorem projection (k : ℂ) (hk : k^2=1) (v : Spin) :
    act kap (projector k v)=k • projector k v :=
  project_aux _ _ _ (LinearMap.congr_fun kappa_square v) hk

theorem cl_act (a b : Fin 10) (h : a≠b) :
    act (gam a)*act (gam b)= -act (gam b)*act (gam a) := by
  rw [←act_comp,clifford.2 _ _ h,act_neg,act_comp]; exact (neg_mul (act (gam b)) (act (gam a))).symm

#print axioms clifford
#print axioms kappa_clifford
#print axioms projection
end AdS4CFT3.D4FermionClifford
