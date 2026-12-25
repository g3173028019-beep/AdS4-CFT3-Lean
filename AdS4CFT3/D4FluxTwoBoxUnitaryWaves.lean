import AdS4CFT3.D4FluxRectangularColorPairing

/-! # The symmetric and exterior two-box channels of an arbitrary residual U(N)

Multiplication of the compact Weyl alternant by Tr(U^q) shifts
one integer row by q. For N≥2 the charge-two winding has only two
nonzero rows: the highest row gives the symmetric two-box wave;
the next row requires a transposition and therefore gives the
exterior wave with a minus sign. Two ordinary fundamental traces
give the same two waves with plus signs. This is the ingredient
for the weight-two mesonic singlet trace, at fixed finite N. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoBoxUnitaryWaves
open D4FluxIndexHaarProjection (character atom at_atom char_add)
open D4FluxResidualWeylAlternant (Cartan Charge permute alt sgn staircase regular)
open D4FluxUnitaryFundamentalPieri (raise top fundamental fundamental_wave one_box repeated)
def winding {N:ℕ} (q:ℤ) (x:Cartan N):ℂ:=∑j,RankOneBF.ch q (x j)
def shift {N:ℕ} (c:Charge N) (i:Fin N) (q:ℤ):Charge N:=c+atom i q
theorem permutation {N:ℕ} (p:D4FluxResidualWeylAlternant.Perm N) (c:Charge N) (i:Fin N) (q:ℤ):
    permute (shift c (p i) q) p=permute c p+atom i q:=by
  funext j;simp [permute,shift,atom,Pi.single_apply,p.injective.eq_iff]
theorem multiplication {N:ℕ} (q:ℤ) (c:Charge N) (x:Cartan N):
    winding q x*alt c x=∑i,alt (shift c i q) x := by
  calc
    _=∑p:D4FluxResidualWeylAlternant.Perm N,∑j:Fin N,sgn p*(character (permute c p) x*RankOneBF.ch q (x j)):=by
      rw [mul_comm];simp only [winding,alt,Finset.sum_mul,Finset.mul_sum,mul_assoc];exact Finset.sum_comm
    _=∑p:D4FluxResidualWeylAlternant.Perm N,∑j:Fin N,sgn p*character (permute (shift c (p j) q) p) x:=by simp only [permutation,char_add,at_atom]
    _=∑p:D4FluxResidualWeylAlternant.Perm N,∑j:Fin N,sgn p*character (permute (shift c j q) p) x:=by
      apply Finset.sum_congr rfl;intro p _;exact Equiv.sum_comp p (fun j=>sgn p*character (permute (shift c j q) p) x)
    _=_:=Finset.sum_comm
def penult (n:ℕ):Fin (n+2):=⟨n,by omega⟩
def last (n:ℕ):Fin (n+2):=Fin.last (n+1)
theorem separate (n:ℕ):penult n≠last n:=by intro h;have e:=congrArg Fin.val h;change n=n+1 at e;omega
def symmetric (n:ℕ):Charge (n+2):=fun j=>(j.val:ℤ)+(if n<j.val then 2 else 0)
def exterior (n:ℕ):Charge (n+2):=fun j=>(j.val:ℤ)+(if n≤j.val then 1 else 0)
theorem regular_symmetric (n:ℕ):StrictMono (symmetric n):=by
  intro i j h;have e:i.val<j.val:=h;unfold symmetric;split_ifs <;>omega
theorem regular_exterior (n:ℕ):StrictMono (exterior n):=by
  intro i j h;have e:i.val<j.val:=h;unfold exterior;split_ifs <;>omega
theorem unequal (n:ℕ):symmetric n≠exterior n:=by
  intro e;have h:=congrFun e (penult n);simp [symmetric,exterior,penult] at h
theorem below {n:ℕ} {i:Fin (n+2)} (I:i≠penult n) (J:i≠last n):i.val<n := by
  have q:i.val≠n:=fun e=>I (Fin.ext e);have p:i.val≠n+1:=fun e=>J (Fin.ext e);have bounds:=i.isLt;omega
theorem top_value {n:ℕ} (i:Fin (n+2)):top (n+1) i=(i.val:ℤ)+(if i.val=n+1 then 1 else 0) := by
  have H:i=Fin.last (n+1) ↔i.val=n+1:=Fin.ext_iff
  simp [top,raise,staircase,atom,Pi.single_apply,H]
theorem shift_value {N:ℕ} (c:Charge N) (i j:Fin N) (p:ℤ):shift c i p j=c j+(if j.val=i.val then p else 0) := by
  simp [shift,atom,Pi.single_apply,Fin.ext_iff]
theorem terminal (n:ℕ):shift (staircase (n+2)) (last n) 2=symmetric n ∧
    raise (top (n+1)) (last n)=symmetric n ∧ raise (top (n+1)) (penult n)=exterior n := by
  constructor
  · funext i;rw [shift_value];simp only [last,staircase,Fin.val_last,symmetric];have h:=i.isLt;split_ifs <;>omega
  · constructor <;>funext i <;>change shift (top (n+1)) _ 1 i=_ <;>rw [shift_value,top_value] <;>
      simp only [penult,last,Fin.val_last,symmetric,exterior];all_goals have h:=i.isLt;split_ifs <;>omega
theorem lower_one {n:ℕ} (i:Fin (n+2)) (P:i≠penult n) (L:i≠last n) (x:Cartan (n+2)):
    alt (raise (top (n+1)) i) x=0 := by
  have B:=below P L;let j:Fin (n+2):=⟨i.val+1,by omega⟩
  have N:i≠j:=by intro e;have q:=congrArg Fin.val e;change i.val=i.val+1 at q;omega
  apply repeated _ N
  change shift (top (n+1)) i 1 i=shift (top (n+1)) i 1 j
  simp only [shift_value,top_value,j,ite_true];split_ifs <;>push_cast <;>omega
theorem lower_two {n:ℕ} (i:Fin (n+2)) (P:i≠penult n) (L:i≠last n) (x:Cartan (n+2)):
    alt (shift (staircase (n+2)) i 2) x=0 := by
  have B:=below P L;let j:Fin (n+2):=⟨i.val+2,by omega⟩
  have N:i≠j:=by intro e;have q:=congrArg Fin.val e;change i.val=i.val+2 at q;omega
  apply repeated _ N
  simp only [shift_value,staircase,j,ite_true];split_ifs <;>push_cast <;>omega
theorem penultimate (n:ℕ):
    shift (staircase (n+2)) (penult n) 2=exterior n ∘ Equiv.swap (penult n) (last n) := by
  funext i;rcases eq_or_ne i (penult n) with rfl|P
  · simp [shift_value,staircase,exterior,penult,last] <;>push_cast <;>omega
  · rcases eq_or_ne i (last n) with rfl|L
    · simp [shift_value,staircase,exterior,penult,last] <;>push_cast <;>omega
    · have B:=below P L;rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne P L];simp [shift_value,staircase,exterior,penult,not_le_of_gt B,B.ne]
theorem two_terms {I:Type*} [Fintype I] (a b:I) (N:a≠b) (F:I→ℂ) (Z:∀i,i≠a→i≠b→F i=0):
    (∑i,F i)=F a+F b:=by
  classical
  let S:Finset I:={a,b}
  rw [←Finset.sum_subset (Finset.subset_univ S)]
  · simp [S,N]
  · intro i _ ne;apply Z i <;>intro e <;>subst i <;>simp [S] at ne
theorem identity (n:ℕ) (x:Cartan (n+2)):
    (fundamental x)^2*alt (staircase (n+2)) x=alt (symmetric n) x+alt (exterior n) x := by
  rw [pow_two,mul_assoc,fundamental_wave,one_box,two_terms (last n) (penult n) (Ne.symm (separate n)) _ (fun i l p=>lower_one i p l x),
    (terminal n).2.1,(terminal n).2.2]
theorem exchange (n:ℕ) (x:Cartan (n+2)):
    winding 2 x*alt (staircase (n+2)) x=alt (symmetric n) x-alt (exterior n) x := by
  rw [multiplication,two_terms (last n) (penult n) (Ne.symm (separate n)) _ (fun i l p=>lower_two i p l x),
    (terminal n).1,penultimate,D4FluxRectangularColorPairing.permutation]
  simp [sgn,Equiv.Perm.sign_swap (separate n),sub_eq_add_neg]
end AdS4CFT3.D4FluxTwoBoxUnitaryWaves
#print axioms AdS4CFT3.D4FluxTwoBoxUnitaryWaves.exchange
