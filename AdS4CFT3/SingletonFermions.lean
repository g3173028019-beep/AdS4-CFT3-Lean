import AdS4CFT3.SingletonBosons
import AdS4CFT3.HopfClifford
/-! Clifford six, using the actual first three oscillators of the
previously constructed Clifford eight. The fourth bit is absent, not
an unphysical extra multiplicity. -/
noncomputable section
namespace AdS4CFT3.SingletonFermions
open SingletonKets SingletonBosons Module
open scoped ComplexConjugate
abbrev S := {s:HopfClifford.State // 3∉s}
abbrev Axis := Fin 3×Bool
def ax (a:Axis) : HopfClifford.Axis := (a.1.castSucc,a.2)
private theorem preserves : ∀ a:Axis, ∀ s:S, (3:Fin 4)∉HopfClifford.toggle (ax a).1 s.val := by decide
def flip (a:Axis) (s:S) : S := ⟨HopfClifford.toggle (ax a).1 s.val,preserves a s⟩
def edge (a:Axis) (s:S) : ℤ := HopfClifford.oscSign (ax a) (flip a s).val
def z (a:Axis) (s:S) : ℂ := HopfClifford.phase (ax a)*(edge a s:ℂ)
private theorem inv : ∀ a:Axis,∀ s:S,flip a (flip a s)=s := by decide
private theorem comm : ∀ a b:Axis,∀ s:S,flip a (flip b s)=flip b (flip a s) := by decide
private theorem sq : ∀ a:Axis,∀ s:S,edge a s*edge a (flip a s)=if a.2 then -1 else 1 := by decide
private theorem sign : ∀ a:Axis,∀ s:S,edge a (flip a s)=(if a.2 then -1 else 1)*edge a s := by decide
private theorem swap : ∀ a b:Axis,∀ s:S,a≠b→edge b s*edge a (flip b s)= -(edge a s*edge b (flip a s)) := by decide

@[simp] theorem conj_z (a:Axis) (s:S) : conj (z a s)=z a (flip a s) := by
  rw [z,z,sign];rcases a with ⟨a,b⟩;cases b <;> simp [ax,HopfClifford.phase] <;> ring
@[simp] theorem z_square (a:Axis) (s:S) : z a s*z a (flip a s)=1 := by
  unfold z;rw [mul_mul_mul_comm,←Int.cast_mul,sq]
  rcases a with ⟨a,b⟩;cases b <;> simp [ax,HopfClifford.phase,←pow_two,Complex.I_sq]
private theorem z_swap (a b:Axis) (s:S) (h:a≠b) : z b s*z a (flip b s)= -(z a s*z b (flip a s)) := by
  unfold z;rw [mul_mul_mul_comm,←Int.cast_mul,swap a b s h,Int.cast_neg,Int.cast_mul];ring

def ferm (a:Axis) : Module.End ℂ (E S) := fromKet (fun x=>z a x.2.2 • ket (x.1,x.2.1,flip a x.2.2))
@[simp] theorem ket_action (a:Axis) (n m:ℕ) (s:S) : ferm a (ket (n,m,s))=z a s • ket (n,m,flip a s) :=
  fromKet_apply _ _

theorem square (a:Axis) : ferm a*ferm a=1 := by
  apply op_ext;rintro ⟨n,m,s⟩;change ferm a (ferm a (ket (n,m,s)))=ket _
  simp [smul_smul,inv]
theorem anti (a b:Axis) (h:a≠b) : ferm a*ferm b= -(ferm b*ferm a) := by
  apply op_ext;rintro ⟨n,m,s⟩;change ferm a (ferm b (ket (n,m,s)))= -(ferm b (ferm a (ket (n,m,s))))
  simp only [ket_action,map_smul,smul_smul,z_swap a b s h,comm a b s,neg_smul]

theorem clifford (a b:Axis) : ferm a*ferm b+ferm b*ferm a=(if a=b then (2:ℂ) else 0) • 1 := by
  by_cases h:a=b
  · subst b;rw [square,if_pos rfl,two_smul]
  · rw [anti a b h,if_neg h,zero_smul];exact @neg_add_cancel (Module.End ℂ (E S)) _ _

theorem hermitian (a:Axis) : Adj (ferm a) (ferm a) := by
  apply adj_basis;rintro ⟨n,m,s⟩ ⟨j,l,t⟩
  simp only [ket_action,pair_smul_left,pair_smul_right,pair_ket,conj_z]
  by_cases h:(n,m,flip a s)=(j,l,t)
  · have hn:=congrArg Prod.fst h;have hm:=congrArg (fun x: L S=>x.2.1) h;have ht:=congrArg (fun x:L S=>x.2.2) h
    change n=j at hn;change m=l at hm;change flip a s=t at ht;subst j;subst l;subst t;simp [inv]
  · have hn:(n,m,s)≠(j,l,flip a t):=by
      intro eq;apply h;simpa only [inv] using congrArg (fun x:L S=>(x.1,x.2.1,flip a x.2.2)) eq
    simp [hn,h]

theorem boson_commute (a:Axis) (b r:Bool) : Commute (ferm a) (ladder b r) := by
  apply op_ext;rintro ⟨n,m,s⟩;change ferm a (ladder b r (ket (n,m,s)))=ladder b r (ferm a (ket (n,m,s)))
  cases b <;> cases r <;> simp [move,coeff,occ,smul_smul,mul_comm]

theorem state_count : Fintype.card S=8 ∧ (Finset.univ.filter (fun s:S=>Even s.val.card)).card=4 ∧
    (Finset.univ.filter (fun s:S=>Odd s.val.card)).card=4 := by decide

end AdS4CFT3.SingletonFermions
#print axioms AdS4CFT3.SingletonFermions.clifford
#print axioms AdS4CFT3.SingletonFermions.hermitian
