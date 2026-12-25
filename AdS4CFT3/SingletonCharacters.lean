import AdS4CFT3.SingletonChirality
import AdS4CFT3.SingletonWeights
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Dimension.Constructions
/-! Actual energy eigenspace multiplicities on **each** of the two
invariant free singleton sectors. The proof identifies the entire
energy eigenspace with supported kets, rather than just counting a
list of distinct candidate energy eigenvectors. -/
noncomputable section
namespace AdS4CFT3.SingletonCharacters
open SingletonKets SingletonBosons SingletonFermions SingletonRealization SingletonParity SingletonChirality SingletonWeights
open OscillatorAction GradedKetModel BPSSquares
set_option backward.isDefEq.respectTransparency false

def bit (n:ℕ):Bool:= !decide (Even n)
def fiber (b:Bool):= {s:S // bit s.val.card=b}
instance (b:Bool) : Fintype (fiber b):=inferInstanceAs (Fintype {s:S // bit s.val.card=b})
theorem four : ∀ b:Bool,Fintype.card (fiber b)=4 := by decide
theorem sign_inj : Function.Injective sign:=by intro a b;cases a <;> cases b <;> norm_num [sign]
theorem chi_formula (x:L S) : chi x=sign ((bit (x.1+x.2.1)).xor (bit x.2.2.val.card)) := by
  rw [chi,←pow_add,neg_one_pow_eq_ite];by_cases h:Even (x.1+x.2.1) <;> by_cases k:Even x.2.2.val.card <;>
    simp [bit,sign,sg,h,k,Bool.xor]
theorem chi_iff (x:L S) (h:ℕ) (p:Bool) (eq:x.1+x.2.1=h) :
    chi x=sign p ↔ bit x.2.2.val.card=(bit h).xor p := by
  rw [chi_formula,eq,sign_inj.eq_iff]
  cases bit h <;> cases bit x.2.2.val.card <;> cases p <;> decide

def levels (h:ℕ) (p:Bool):Set (L S):={x|x.1+x.2.1=h ∧ bit x.2.2.val.card=(bit h).xor p}
def levelEquiv (h:ℕ) (p:Bool) : levels h p ≃ Fin (h+1)×fiber ((bit h).xor p) where
  toFun x:=(⟨x.val.1,by have hh:=x.property.1;omega⟩,⟨x.val.2.2,x.property.2⟩)
  invFun x:=⟨(x.1.val,h-x.1.val,x.2.val),by refine ⟨?_,x.2.property⟩;have hl:=x.1.isLt;change x.1.val+(h-x.1.val)=h;omega⟩
  left_inv:=by rintro ⟨⟨n,m,s⟩,hn,hs⟩;apply Subtype.ext;change (n,h-n,s)=(n,m,s);rw [show h-n=m by change n+m=h at hn;omega]
  right_inv:=fun _=>rfl
instance levelFintype (h:ℕ) (p:Bool) : Fintype (levels h p):=Fintype.ofEquiv _ (levelEquiv h p).symm

theorem level_count (h:ℕ) (p:Bool) : Fintype.card (levels h p)=4*(h+1):=by
  rw [Fintype.card_congr (levelEquiv _ _),Fintype.card_prod,Fintype.card_fin,four,Nat.mul_comm]

def energy (h:ℕ):ℂ:=((h:ℂ)+1)/2
def hamiltonian : Operator:=OscillatorAction.even model BPSSquares.H
theorem energy_on (x:L S) : hamiltonian (ket x)=energy (x.1+x.2.1) • ket x :=by
  rcases x with ⟨n,m,s⟩;simpa [hamiltonian,energy] using (occupation_energies n m s).1
theorem energy_inj : Function.Injective energy:=by
  intro a b e;have he:(a:ℂ)=b:=by unfold energy at e;linear_combination 2*e
  exact_mod_cast he

theorem diagonal {I:Type*} [DecidableEq I] (A:Op I) (f:I→ℂ)
    (ha:∀ i,A (ket i)=f i • ket i) (v:Ket I) (i:I) : A v i=f i*v i := by
  induction v using Finsupp.induction_linear with
  | zero=>simp
  | add x y hx hy=>simp [hx,hy,mul_add]
  | single j c=>rw [single_as,map_smul,ha];by_cases e:i=j <;> simp [ket,Finsupp.single_apply,e,eq_comm,mul_comm]

theorem eigenspace_support {I:Type*} [DecidableEq I] (A:Op I) (f:I→ℂ)
    (ha:∀ i,A (ket i)=f i • ket i) (c:ℂ) :
    Module.End.eigenspace A c=Finsupp.supported ℂ ℂ {i|f i=c} := by
  ext v;rw [Module.End.mem_eigenspace_iff,Finsupp.mem_supported']
  constructor
  · intro e i hi;change f i≠c at hi
    have hh:=congrArg (fun w:Ket I=>w i) e;change A v i=c*v i at hh
    rw [diagonal A f ha] at hh
    exact (mul_eq_zero.mp (show (f i-c)*v i=0 by rw [sub_mul,hh,sub_self])).resolve_left (sub_ne_zero.mpr hi)
  · intro hv;apply Finsupp.ext;intro i;change A v i=c*v i;rw [diagonal A f ha]
    by_cases e:f i=c
    · rw [e]
    · rw [hv i e,mul_zero,mul_zero]

def shell (h:ℕ) (p:Bool):Submodule ℂ V:=sector p ⊓ Module.End.eigenspace hamiltonian (energy h)
theorem shell_support (h:ℕ) (p:Bool) : shell h p=Finsupp.supported ℂ ℂ (levels h p) := by
  change Module.End.eigenspace grade (sign p) ⊓ Module.End.eigenspace hamiltonian (energy h)=_
  rw [eigenspace_support _ _ ket_grade,eigenspace_support _ _ energy_on,←Finsupp.supported_inter]
  congr 1;ext x
  change (chi x=sign p ∧ energy (x.1+x.2.1)=energy h) ↔ x.1+x.2.1=h ∧ bit x.2.2.val.card=(bit h).xor p
  rw [energy_inj.eq_iff];constructor
  · rintro ⟨a,b⟩;exact ⟨b,(chi_iff _ h p b).mp a⟩
  · rintro ⟨b,a⟩;exact ⟨(chi_iff _ h p b).mpr a,b⟩

/-- Both parity sectors have exactly four scalar primaries at energy
1/2, and 4(h+1) independent states at energy (h+1)/2 on the finite
oscillator core for every h. -/
theorem multiplicity (h:ℕ) (p:Bool) : Module.finrank ℂ (shell h p)=4*(h+1) := by
  rw [shell_support,(Finsupp.supportedEquivFinsupp (M:=ℂ) (R:=ℂ) (levels h p)).finrank_eq,Module.finrank_finsupp_self,level_count]

end AdS4CFT3.SingletonCharacters
#print axioms AdS4CFT3.SingletonCharacters.multiplicity
