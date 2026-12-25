import AdS4CFT3.D4FluxActualTensorExactReynolds

/-! # Exact finite phase interpolation in one original geometric plane

For a finite integer box [−B,B], choose the real geometric
plane angle 2π/(2B+1). The literal phases of different
integers in this box are distinct. Form the Lagrange
projection as a finite composition of the *actual* linear
plane turn minus its competing scalar phases. An actual
diagonal coefficient functional is then kept when its
weight is the desired integer, killed on other bounded
weights, or kept zero regardless of its nominal weight.
The operator itself is a polynomial in the actual original
turn, so it automatically preserves any invariant kernel.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanPhaseLagrange
open D4FluxActualTensorExactReynolds (Circle)
open D4FluxActualFormCircleCharacter (phase angle deck_phase_iff)
variable {E:Type*} [AddCommGroup E] [Module ℂ E]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

def box (B:ℕ):Finset ℤ:=Finset.Icc (-(B:ℤ)) (B:ℤ)

theorem box_mem (B:ℕ) (q:ℤ):q∈box B↔q.natAbs≤B:=by
  rw [box,Finset.mem_Icc]
  omega

def level (B:ℕ):ℕ:=2*B+1

theorem phase_separates_box (B:ℕ) {q r:ℤ} (Q:q∈box B) (R:r∈box B) (N:q≠r):
    phase q (angle (level B))≠phase r (angle (level B)):=by
  intro E
  have D:=(deck_phase_iff (show 0<level B by unfold level;omega) _ _).mp E
  have W:=Int.natAbs_dvd_natAbs.mpr D
  simp only [Int.natAbs_natCast] at W
  have P:0<(q-r).natAbs:=Int.natAbs_pos.mpr (sub_ne_zero.mpr N)
  have A:=Nat.le_of_dvd P W
  have H:=Int.natAbs_sub_le q r
  have U:=(box_mem B q).mp Q
  have V:=(box_mem B r).mp R
  unfold level at A
  omega

def factor (A:Circle E) (B:ℕ) (q r:ℤ):E→ₗ[ℂ]E:=
  (phase q (angle (level B))-phase r (angle (level B)))⁻¹ •
    (A.turn (angle (level B))-phase r (angle (level B)) • LinearMap.id)

def fold (A:Circle E) (B:ℕ) (q:ℤ):List ℤ→E→ₗ[ℂ]E
  | []=>LinearMap.id
  | r::l=>(factor A B q r).comp (fold A B q l)

def projection (A:Circle E) (B:ℕ) (q:ℤ):E→ₗ[ℂ]E:=
  fold A B q ((box B).erase q).toList

theorem factor_coeff (A:Circle E) (B:ℕ) (q r w:ℤ) (c:E→ₗ[ℂ]ℂ)
    (D:∀v:E,c (A.turn (angle (level B)) v)=phase w (angle (level B))*c v) (v:E):
    c (factor A B q r v)=
      ((phase q (angle (level B))-phase r (angle (level B)))⁻¹*
        (phase w (angle (level B))-phase r (angle (level B))))*c v:=by
  simp only [factor,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.id_apply,map_smul,map_sub,D,smul_eq_mul]
  ring

theorem fold_coeff_zero (A:Circle E) (B:ℕ) (q w:ℤ) (c:E→ₗ[ℂ]ℂ)
    (D:∀v:E,c (A.turn (angle (level B)) v)=phase w (angle (level B))*c v)
    (l:List ℤ) (v:E) (Z:c v=0):c (fold A B q l v)=0:=by
  induction l with
  | nil=>exact Z
  | cons r l IH=>
    change c (factor A B q r (fold A B q l v))=0
    rw [factor_coeff _ _ _ _ _ _ D,IH,mul_zero]

theorem fold_coeff_same (A:Circle E) (B:ℕ) (q:ℤ) (c:E→ₗ[ℂ]ℂ)
    (Q:q∈box B)
    (D:∀v:E,c (A.turn (angle (level B)) v)=phase q (angle (level B))*c v)
    (l:List ℤ) (R:∀r∈l,r∈box B∧r≠q) (v:E):c (fold A B q l v)=c v:=by
  induction l with
  | nil=>rfl
  | cons r l IH=>
    change c (factor A B q r (fold A B q l v))=c v
    rw [factor_coeff _ _ _ _ _ _ D,IH (fun s hs=>R _ (List.mem_cons_of_mem _ hs))]
    have H:=R r (List.mem_cons_self)
    rw [inv_mul_cancel₀ (sub_ne_zero.mpr (phase_separates_box B Q H.1 (Ne.symm H.2))),one_mul]

theorem fold_coeff_other (A:Circle E) (B:ℕ) (q w:ℤ) (c:E→ₗ[ℂ]ℂ)
    (D:∀v:E,c (A.turn (angle (level B)) v)=phase w (angle (level B))*c v)
    (l:List ℤ) (W:w∈l) (v:E):c (fold A B q l v)=0:=by
  induction l with
  | nil=>simp at W
  | cons r l IH=>
    change c (factor A B q r (fold A B q l v))=0
    rw [factor_coeff _ _ _ _ _ _ D]
    rcases List.mem_cons.mp W with H|H
    · subst r;rw [sub_self,mul_zero,zero_mul]
    · rw [IH H,mul_zero]

theorem projection_coeff (A:Circle E) (B:ℕ) (q w:ℤ) (c:E→ₗ[ℂ]ℂ)
    (Q:q∈box B) (W:w∈box B)
    (D:∀v:E,c (A.turn (angle (level B)) v)=phase w (angle (level B))*c v) (v:E):
    c (projection A B q v)=if w=q then c v else 0:=by
  classical
  by_cases H:w=q
  · subst w
    rw [if_pos rfl]
    apply fold_coeff_same A B q c Q D
    intro r R
    have E:=Finset.mem_toList.mp R
    exact ⟨(Finset.mem_erase.mp E).2,(Finset.mem_erase.mp E).1⟩
  · rw [if_neg H]
    apply fold_coeff_other A B q w c D
    exact Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨H,W⟩)

theorem projection_coeff_zero (A:Circle E) (B:ℕ) (q w:ℤ) (c:E→ₗ[ℂ]ℂ)
    (D:∀v:E,c (A.turn (angle (level B)) v)=phase w (angle (level B))*c v)
    (v:E) (Z:c v=0):c (projection A B q v)=0:=
  fold_coeff_zero A B q w c D _ v Z

end D4FluxActualCartanPhaseLagrange
#print axioms AdS4CFT3.D4FluxActualCartanPhaseLagrange.projection_coeff
