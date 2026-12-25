import AdS4CFT3.D4FermionRR
import AdS4CFT3.D4KappaRank
/-! Principal symbol of the actual global-time kappa-fixed kinetic operator:
the two combinations of Γ₀Γₓ and Γ₀Γᵧ are exterior creation and contraction.
The explicit internal spin maps commute with the kappa projection; the sign
of the antiholomorphic derivative's adjoint is not put into the mass term. -/
noncomputable section
namespace AdS4CFT3.D4FermionSymbol
open D4FermionClifford
def ax : Fin 2 → Fin 10 := ![4,6]
def ay : Fin 2 → Fin 10 := ![5,7]
def slot : Fin 2 → Fin 5 := ![2,3]
def X (j:Fin 2):Row:=comp (gam 0) (gam (ax j))
def Y (j:Fin 2):Row:=comp (gam 0) (gam (ay j))
def occupied (j:Fin 2) (s:State):Bool:=(bits s).getLsbD (slot j)
def aPhase (f:Bool):Fin 4:=if f then 3 else 1
abbrev Partial:=State→Option (Fin 4 × State)
def part (f:Bool) (j:Fin 2):Partial:=fun s=>
 if occupied j s=f then some (aPhase f+phaseAt (X j) s,atState (X j) s) else none
def raw (m:Row):Partial:=fun s=>some (phaseAt m s,atState m s)
def pmul (m n:Partial):Partial:=fun s=>(m s).bind fun (u,t)=>(n t).map fun (v,r)=>(u+v,r)
def pneg (m:Partial):Partial:=fun s=>(m s).map fun (u,t)=>(2+u,t)
def applyRow (r:Option (Fin 4×State)) (v:Spin):ℂ:=match r with | none=>0 | some (u,t)=>unitPhase u * v t
def op (p:Partial):End where
 toFun v s:=applyRow (p s) v
 map_add' a b:=by funext s;cases h:p s with | none=>simp [applyRow,h] | some t=>simp [applyRow,h,mul_add]
 map_smul' c a:=by funext s;cases h:p s with | none=>simp [applyRow,h] | some t=>simp [applyRow,h,smul_eq_mul,mul_left_comm]
theorem op_mul (m n:Partial):op (pmul m n)=op m*op n:=by
 apply LinearMap.ext;intro v;funext s
 change applyRow _ v=applyRow _ (fun t=>applyRow _ v)
 cases H:m s with
 | none=>simp [pmul,H,applyRow]
 | some t=>rcases t with ⟨u,t⟩;cases h:n t with
           | none=>simp [pmul,H,h,applyRow]
           | some w=>rcases w with ⟨p,r⟩;simp [pmul,H,h,applyRow,phase_add,mul_assoc]
theorem op_neg (m:Partial):op (pneg m)= -op m:=by
 apply LinearMap.ext;intro v;funext s;change applyRow _ v= -(applyRow _ v)
 cases h:m s with
 | none=>simp [pneg,h,applyRow]
 | some p=>rcases p with ⟨u,t⟩;fin_cases u <;> norm_num [pneg,h,applyRow,unitPhase]
theorem op_raw (m:Row):op (raw m)=act m:=rfl
def E (f:Bool) (j:Fin 2):End:=op (part f j)

set_option maxHeartbeats 1500000 in
theorem finite_CAR :
 (∀ f j,pmul (part f j) (part f j)=fun _=>none) ∧
 (∀ f g j l,j≠l→ pmul (part f j) (part g l)=pneg (pmul (part g l) (part f j))) ∧
 (∀ f j s,pmul (part f j) (part (!f) j) s=if occupied j s=f then some (0,s) else none) ∧
 (∀ f j,pmul (raw kap) (part f j)=pmul (part f j) (raw kap)) := by decide
theorem square_zero (f j):E f j*E f j=0:=by
 rw [E,←op_mul,finite_CAR.1];rfl
theorem anticommute (f g j l) (h:j≠l):E f j*E g l= -(E g l*E f j):=by
 simp only [E,←op_mul,finite_CAR.2.1 f g j l h,op_neg]
theorem mixed (j:Fin 2):E true j*E false j+E false j*E true j=1:=by
 simp only [E,←op_mul];apply LinearMap.ext;intro v;funext s
 change applyRow _ v+applyRow _ v=v s
 rw [show pmul (part true j) (part false j) s=_ from finite_CAR.2.2.1 true j s,
     show pmul (part false j) (part true j) s=_ from finite_CAR.2.2.1 false j s]
 cases occupied j s <;> simp [applyRow,unitPhase]
theorem preserves_kappa (f j):act kap*E f j=E f j*act kap:=by
 rw [←op_raw,E,←op_mul,←op_mul,finite_CAR.2.2.2]
theorem phaseY : ∀ j s,phaseAt (Y j) s=(if occupied j s then 1 else 3)+phaseAt (X j) s ∧
   atState (Y j) s=atState (X j) s := by decide
theorem matrix_C (j:Fin 2):E true j=(-Complex.I/2:ℂ) • (act (X j)-Complex.I • act (Y j)):=by
 apply LinearMap.ext;intro v;funext s
 change applyRow (part true j s) v=(-Complex.I/2)*(unitPhase _*v _-Complex.I*(unitPhase _*v _))
 rw [(phaseY j s).1,(phaseY j s).2,phase_add]
 unfold part
 generalize hp:phaseAt (X j) s=p
 cases h:occupied j s <;> fin_cases p <;> norm_num [h,aPhase,applyRow,unitPhase,Complex.I_mul_I]
 all_goals ring_nf <;> norm_num [Complex.I_sq,pow_succ] <;> ring
theorem matrix_A (j:Fin 2):E false j=(Complex.I/2:ℂ) • (act (X j)+Complex.I • act (Y j)):=by
 apply LinearMap.ext;intro v;funext s
 change applyRow (part false j s) v=(Complex.I/2)*(unitPhase _*v _+Complex.I*(unitPhase _*v _))
 rw [(phaseY j s).1,(phaseY j s).2,phase_add]
 unfold part
 generalize hp:phaseAt (X j) s=p
 cases h:occupied j s <;> fin_cases p <;> norm_num [h,aPhase,applyRow,unitPhase,Complex.I_mul_I]
 all_goals ring_nf <;> norm_num [Complex.I_sq,pow_succ] <;> ring
/-- Apply the actual principal symbol to independent Wirtinger covariant jets. -/
theorem wirtinger (j:Fin 2) (dz db:Spin):
 (-Complex.I/2:ℂ) • (act (X j) (dz+db)+act (Y j) (Complex.I • (dz-db)))=
 E true j db-E false j dz:=by
 rw [matrix_C,matrix_A];simp only [map_add,map_smul,map_sub,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply]
 module
end AdS4CFT3.D4FermionSymbol
#print axioms AdS4CFT3.D4FermionSymbol.mixed
#print axioms AdS4CFT3.D4FermionSymbol.wirtinger
