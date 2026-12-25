import AdS4CFT3.D4FluxActualTensorReynoldsRank

/-! # Exact joint four-plane Reynolds restriction

Four commuting genuine circle actions carry four independent
finite character conditions. Compose their actual finite
averages: each preserves every other plane's fixed sector,
so their joint projection preserves an arbitrary actual
surjection intertwining all four rotations. This is the
finite-product version of the original exact Reynolds lemma,
not a simultaneous diagonalizability assumption. Arbitrary
continuous weight sectors of finite-degree fields can later
be isolated by choosing a sufficiently large cyclic level.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorCartanReynolds
open D4FluxActualTensorExactReynolds
open D4FluxActualTensorReynoldsRank (kerCircle)
open D4FluxActualFormCircleCharacter (angle)
variable {E F:Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

structure FourCircle (E:Type*) [AddCommGroup E] [Module ℂ E] where
  plane:Fin 4→Circle E
  commute:∀a b:Fin 4,∀t s:ℝ,∀v:E,(plane a).turn t ((plane b).turn s v)=(plane b).turn s ((plane a).turn t v)

def jointFixed (A:FourCircle E) (k:ℕ) (q:Fin 4→ℤ):Submodule ℂ E:=
  ⨅a:Fin 4,fixed (A.plane a) k (q a)

theorem joint_mem (A:FourCircle E) (k:ℕ) (q:Fin 4→ℤ) (v:E):
    v∈jointFixed A k q↔∀a:Fin 4,v∈fixed (A.plane a) k (q a):=by
  simp [jointFixed]

theorem plane_avg_commutes (A:FourCircle E) (a b:Fin 4) (t:ℝ) (k:ℕ) (r:ℤ) (v:E):
    (A.plane b).turn t (avg (A.plane a) k r v)=avg (A.plane a) k r ((A.plane b).turn t v):=by
  simp only [avg_apply,map_sum,map_smul,twist_apply,A.commute b a]

theorem avg_preserve_other (A:FourCircle E) (a b:Fin 4) (k:ℕ) (q r:ℤ) {v:E}
    (H:v∈fixed (A.plane b) k r):avg (A.plane a) k q v∈fixed (A.plane b) k r:=by
  apply (fixed_character _ _ _ _).mpr
  rw [plane_avg_commutes A a b, (fixed_character _ _ _ _).mp H,map_smul]

def jointAvgList (A:FourCircle E) (k:ℕ) (q:Fin 4→ℤ):List (Fin 4)→E→ₗ[ℂ]E
  | []=>LinearMap.id
  | a::l=>(avg (A.plane a) k (q a)).comp (jointAvgList A k q l)

theorem list_avg_preserves (A:FourCircle E) (k:ℕ) (q:Fin 4→ℤ)
    (l:List (Fin 4)) (b:Fin 4) (r:ℤ) {v:E}
    (H:v∈fixed (A.plane b) k r):jointAvgList A k q l v∈fixed (A.plane b) k r:=by
  induction l with
  | nil=>exact H
  | cons a l IH=>exact avg_preserve_other A a b k (q a) r IH

theorem list_avg_fixed (A:FourCircle E) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ)
    (l:List (Fin 4)) (b:Fin 4) (H:b∈l) (v:E):
    jointAvgList A k q l v∈fixed (A.plane b) k (q b):=by
  induction l with
  | nil=>simp at H
  | cons a l IH=>
    rcases List.mem_cons.mp H with E|G
    · subst a
      exact avg_fixed _ hk _ _
    · exact avg_preserve_other A a b k (q a) (q b) (IH G)

theorem list_avg_same (A:FourCircle E) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ)
    (l:List (Fin 4)) {v:E} (H:v∈jointFixed A k q):jointAvgList A k q l v=v:=by
  induction l with
  | nil=>rfl
  | cons a l IH=>
    change avg (A.plane a) k (q a) (jointAvgList A k q l v)=v
    rw [IH,avg_same _ hk ((joint_mem _ _ _ _).mp H a)]

def allPlanes:List (Fin 4):=[0,1,2,3]
theorem allPlanes_mem:∀b:Fin 4,b∈allPlanes:=by decide

def jointAvg (A:FourCircle E) (k:ℕ) (q:Fin 4→ℤ):E→ₗ[ℂ]E:=jointAvgList A k q allPlanes

theorem joint_avg_fixed (A:FourCircle E) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ) (v:E):
    jointAvg A k q v∈jointFixed A k q:=by
  apply (joint_mem _ _ _ _).mpr
  intro b
  exact list_avg_fixed A hk q allPlanes b (allPlanes_mem b) v

theorem joint_avg_same (A:FourCircle E) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ) {v:E} (H:v∈jointFixed A k q):
    jointAvg A k q v=v:=list_avg_same A hk q allPlanes H

def Equivariant (A:FourCircle E) (B:FourCircle F) (L:E→ₗ[ℂ]F):Prop:=
  ∀a:Fin 4,∀t:ℝ,∀v:E,L ((A.plane a).turn t v)=(B.plane a).turn t (L v)

theorem list_avg_intertwines (A:FourCircle E) (B:FourCircle F) (L:E→ₗ[ℂ]F) (H:Equivariant A B L)
    (k:ℕ) (q:Fin 4→ℤ) (l:List (Fin 4)) (v:E):
    L (jointAvgList A k q l v)=jointAvgList B k q l (L v):=by
  induction l with
  | nil=>rfl
  | cons a l IH=>
    simp only [jointAvgList,LinearMap.comp_apply]
    rw [avg_intertwines _ _ L (H a),IH]

theorem joint_avg_intertwines (A:FourCircle E) (B:FourCircle F) (L:E→ₗ[ℂ]F)
    (H:Equivariant A B L) (k:ℕ) (q:Fin 4→ℤ) (v:E):
    L (jointAvg A k q v)=jointAvg B k q (L v):=list_avg_intertwines A B L H k q allPlanes v

def restrictJoint (A:FourCircle E) (B:FourCircle F) (L:E→ₗ[ℂ]F) (H:Equivariant A B L)
    (k:ℕ) (q:Fin 4→ℤ):jointFixed A k q→ₗ[ℂ]jointFixed B k q where
  toFun v:=⟨L v.val,(joint_mem _ _ _ _).mpr (fun a=>
    (fixed_character _ _ _ _).mpr (by rw [←H a, (fixed_character _ _ _ _).mp ((joint_mem _ _ _ _).mp v.2 a),map_smul]))⟩
  map_add' u v:=Subtype.ext (map_add L u.val v.val)
  map_smul' r v:=Subtype.ext (map_smul L r v.val)

theorem joint_surjective (A:FourCircle E) (B:FourCircle F) (L:E→ₗ[ℂ]F) (H:Equivariant A B L)
    (S:Function.Surjective L) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ):
    Function.Surjective (restrictJoint A B L H k q):=by
  intro w
  obtain ⟨v,V⟩:=S w.val
  refine ⟨⟨jointAvg A k q v,joint_avg_fixed A hk q v⟩,Subtype.ext ?_⟩
  change L (jointAvg A k q v)=w.val
  rw [joint_avg_intertwines A B L H,V,joint_avg_same B hk q w.2]

end D4FluxActualTensorCartanReynolds
#print axioms AdS4CFT3.D4FluxActualTensorCartanReynolds.joint_surjective
