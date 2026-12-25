import AdS4CFT3.D4FermionClifford
/-! Solving the kappa constraint, not just counting the involution's formal
signs. Plus and minus eigenspaces each have one free coefficient per adjacent
pair of Fock states, leaving two independent external spin components at
fixed tangent and normal occupation. -/
noncomputable section
namespace AdS4CFT3.D4KappaRank
open D4FermionClifford
def low (s:State):Bool:=(bits s).getLsbD 0
def half (s:State):Fin 16:=⟨s.val/2,by omega⟩
def even (j:Fin 16):State:=⟨2*j.val,by omega⟩
def swap (s:State):State:=atState kap s
theorem swaps : (∀ s, half (swap s)=half s ∧ low (swap s)= !low s ∧
    swap (swap s)=s) ∧ (∀ j,half (even j)=j ∧ low (even j)=false) ∧
   (∀ s, low s=false → even (half s)=s) := by decide
def u (s:State):ℂ:=unitPhase (phaseAt kap s)
theorem recip (s:State) : u s*u (swap s)=1 := by
 have h:=congrFun (LinearMap.congr_fun kappa_square (fun _:State=>(1:ℂ))) s
 change u s*(u (swap s)*1)=1 at h;simpa using h
def eig (k:ℂ) : Submodule ℂ Spin where
 carrier:={v | act kap v=k • v}
 zero_mem':=by simp
 add_mem' := by intro a b ha hb;change act kap a=_ at ha;change act kap b=_ at hb;change act kap (a+b)=_;rw [map_add,ha,hb,smul_add]
 smul_mem' := by intro c v hv;change act kap v=_ at hv;change act kap (c • v)=_;rw [map_smul,hv,smul_comm]
def extend (k:ℂ) (v:Fin 16→ℂ) (s:State):ℂ:=if low s then k*u s*v (half s) else v (half s)
theorem fixed (k:ℂ) (hk:k*k=1) (v:Fin 16→ℂ):extend k v∈eig k:=by
 change act kap (extend k v)=k • extend k v;funext s
 change u s*extend k v (swap s)=k*extend k v s
 rw [extend,extend,(swaps.1 s).1,(swaps.1 s).2.1]
 cases low s <;> simp only [Bool.not_false,Bool.not_true,if_true,if_false,Bool.false_eq_true]
 · linear_combination k*v (half s)*recip s
 · linear_combination -u s*v (half s)*hk
def equiv (k:ℂ) (hk:k*k=1):(Fin 16→ℂ)≃ₗ[ℂ]eig k where
 toFun v:=⟨extend k v,fixed k hk v⟩
 invFun v j:=v.val (even j)
 left_inv v:=by funext j;simp [extend,(swaps.2.1 j).1,(swaps.2.1 j).2]
 right_inv v:=by
   apply Subtype.ext;funext s
   change extend k (fun j=>v.val (even j)) s=v.val s
   cases h:low s with
   | false=>simp [extend,h,swaps.2.2 s h]
   | true=>
     have l:low (swap s)=false:=by rw [(swaps.1 s).2.1,h];rfl
     have E:even (half s)=swap s:=by rw [←(swaps.1 s).1];exact swaps.2.2 _ l
     have H:=congrFun (show act kap v.val=k • v.val from v.property) s
     change u s*v.val (swap s)=k*v.val s at H
     rw [extend,h,if_pos rfl,E,mul_assoc,H,←mul_assoc,hk,one_mul]
 map_add' a b:=by apply Subtype.ext;funext s;simp [extend,mul_add];split <;> rfl
 map_smul' c v:=by apply Subtype.ext;funext s;simp [extend,smul_eq_mul];split <;> ring
theorem rank (k:ℂ) (hk:k*k=1):Module.finrank ℂ (eig k)=16:=by
 rw [←(equiv k hk).finrank_eq,Module.finrank_pi_fintype];simp
/-- Two free physical spin components for each individual (n₁,n₂,n₃). -/
theorem two_external : ∀ a b c:Bool,(Finset.univ.filter (fun j:Fin 16=>
    ((bits (even j)).getLsbD 2,(bits (even j)).getLsbD 3,(bits (even j)).getLsbD 4)=(a,b,c))).card=2 := by decide
end AdS4CFT3.D4KappaRank
#print axioms AdS4CFT3.D4KappaRank.equiv
#print axioms AdS4CFT3.D4KappaRank.two_external
