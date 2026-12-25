import AdS4CFT3.D4GoldstinoConnection
/-! Transport in an actual exterior basis of the Clifford module. Each
basis vector is created from a concrete Pauli vacuum, and only then kappa
projected. Every column of the four independent spatial gravitino matrices
is checked for both surviving normal chiralities and both external spins. -/
noncomputable section
namespace AdS4CFT3.D4GoldstinoFrame
open D4FermionClifford D4FermionSymbol D4GoldstinoConnection
abbrev Ket:=Option (Fin 4 × State)
def vec (u:Ket):Spin:=fun s => match u with
 | none => 0
 | some (p,t) => if s=t then unitPhase p else 0
def pull (p:Partial) (ι:State→State) (u:Ket):Ket:=u.bind fun (c,t)=>(p (ι t)).map fun (d,_)=>(c+d,ι t)
theorem pull_vector (p:Partial) (ι:State→State) (iv:∀s,ι (ι s)=s)
 (row:∀ s d t,p s=some (d,t)→t=ι s) (u:Ket):op p (vec u)=vec (pull p ι u):=by
 funext s;change applyRow (p s) (vec u)=vec (pull p ι u) s
 cases u with
 | none=>cases h:p s <;> simp [applyRow,pull,vec,h]
 | some v=>
  rcases v with ⟨c,t⟩
  by_cases is:s=ι t
  · subst s;cases H:p (ι t) with
    | none=>simp [pull,H,applyRow,vec]
    | some P=>rcases P with ⟨d,l⟩;have h:l=t:=(row _ _ _ H).trans (iv t)
              subst l;simp [pull,H,applyRow,vec,phase_add,mul_comm]
  · cases H:p s with
    | none=>cases h:p (ι t) <;> simp [pull,h,applyRow,vec,is]
    | some P=>rcases P with ⟨d,l⟩
              have ne:l≠t:=by intro e;have E:=congrArg ι (row _ _ _ H);rw [iv,e] at E;exact is E.symm
              cases h:p (ι t) <;> simp [pull,h,applyRow,vec,is,ne]
def seed (o e:Bool):Ket:=some (0,Fin.ofNat 32 (2*e.toNat+16*o.toNat))
def create (j:Fin 2):Ket→Ket:=pull (part true j) (atState (X j))
def gen (o e:Bool):Fin 4→Ket:=![seed o e,create 0 (seed o e),create 1 (seed o e),create 0 (create 1 (seed o e))]
theorem ket_create (j:Fin 2) (u:Ket):vec (create j u)=E true j (vec u):=by
 symm;apply pull_vector
 · exact (by decide : ∀j s,atState (X j) (atState (X j) s)=s) j
 · intro s d t;unfold part;split <;> simp_all
def shiftK (p:Fin 4) (u:Ket):Ket:=u.map fun (c,t)=>(p+c,t)
theorem shift_vec (p:Fin 4) (u:Ket):vec (shiftK p u)=unitPhase p • vec u:=by
 funext s;cases u with
 | none=>simp [shiftK,vec]
 | some z=>rcases z with ⟨c,t⟩;by_cases h:s=t <;> simp [shiftK,vec,h,phase_add,smul_eq_mul]
def colM (o:Bool) : Fin 4 → Fin 4 → Option (Fin 4 × Fin 4):=
 if o then
 ![![some (0,1),some (2,0),none,none],![some (1,1),some (1,0),none,none],
   ![some (0,2),none,some (2,0),none],![some (1,2),none,some (1,0),none]]
 else
 ![![none,none,some (2,3),some (0,2)],![none,none,some (3,3),some (3,2)],
   ![none,some (0,3),none,some (2,1)],![none,some (1,3),none,some (1,1)]]
def admissible (o:Bool) (j:Fin 4):Prop:=if o then j≠3 else j≠0
instance (o:Bool) (j:Fin 4):Decidable (admissible o j):=inferInstanceAs (Decidable (if o then j≠3 else j≠0))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
theorem frame_table : ∀ o e i j,admissible o j→
 pull (eff i) (atState (beta i)) (gen o e j)=(colM o i j).bind (fun (c,t)=>shiftK c (gen o e t)):=by decide
def basis (k:ℂ) (o e:Bool) (j:Fin 4):Spin:=projector k (vec (gen o e j))
theorem equation (k:ℂ) (hk:k^2=1) (o e:Bool) (i j:Fin 4) (adm:admissible o j):
 transport i (basis k o e j)=match colM o i j with
  | none=>0
  | some (p,t)=>(k*unitPhase p) • basis k o e t:=by
 change transport i (projector k (vec (gen o e j)))=_
 rw [reduced i k _ (projection k hk _)]
 change k • ((op (eff i)*projector k) (vec (gen o e j)))=_
 rw [commutes_projector,Module.End.mul_apply]
 have C:op (eff i) (vec (gen o e j))=vec ((colM o i j).bind (fun (c,t)=>shiftK c (gen o e t))):=by
  rw [←frame_table o e i j adm];apply pull_vector
  · exact (by decide : ∀i s,atState (beta i) (atState (beta i) s)=s) i
  · intro s d t;unfold eff;split <;> simp_all
 rw [C];cases h:colM o i j with
 | none=>change k • projector k 0=0;simp
 | some t=>rcases t with ⟨c,t⟩;change k • projector k (vec (shiftK c (gen o e t)))=_
           rw [shift_vec,map_smul,smul_smul];rfl
end AdS4CFT3.D4GoldstinoFrame
#print axioms AdS4CFT3.D4GoldstinoFrame.equation
