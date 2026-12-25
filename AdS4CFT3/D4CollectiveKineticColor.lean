import AdS4CFT3.D4CollectiveSupercurrentColor

/-! # Uniqueness of the two-bifundamental kinetic color tensor

We do not posit the epsilon contraction: start with any complex
bilinear form on the two independent bifundamental color slots.
Four elementary unitary tests (a reflection and a permutation in
each color group) force the polarized determinant up to an overall
coefficient. Conversely this tensor has the full determinant
character, even under singular left/right changes. No conjugate
color fields, extra matter slots, trace structures at higher color
rank, or derivatives on the color tensor are considered here. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveKineticColor
open D4CollectiveSupercurrentColor (Color epsilon entries color_response)
abbrev I := Fin 2
abbrev Form := Color→ₗ[ℂ]Color→ₗ[ℂ]ℂ
def E (i j : I) : Color := Matrix.single i j 1
def reflect : Color := !![-1,0;0,1]
def swap : Color := !![0,1;1,0]
def sign (i : I) : ℂ := if i=0 then -1 else 1
def other (i : I) : I := if i=0 then 1 else 0

theorem reflect_det : reflect.det = -1 := by norm_num [reflect,Matrix.det_fin_two]
theorem swap_det : swap.det = -1 := by norm_num [swap,Matrix.det_fin_two]

theorem unitary_generators :
    reflect.conjTranspose*reflect=1 ∧ swap.conjTranspose*swap=1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [reflect,swap,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two]

theorem reflect_left (i j : I) : reflect*E i j=sign i • E i j := by
  ext a b;fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [E,sign,reflect,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.vecHead,Matrix.vecTail]

theorem reflect_right (i j : I) : E i j*reflect=sign j • E i j := by
  ext a b;fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [E,sign,reflect,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.vecHead,Matrix.vecTail]

theorem swap_left (i j : I) : swap*E i j=E (other i) j := by
  ext a b;fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [E,other,swap,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.vecHead,Matrix.vecTail]

theorem swap_right (i j : I) : E i j*swap=E i (other j) := by
  ext a b;fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [E,other,swap,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.vecHead,Matrix.vecTail]

structure Tests (b : Form) : Prop where
  rowParity : ∀ A B,b (reflect*A) (reflect*B)= -b A B
  colParity : ∀ A B,b (A*reflect) (B*reflect)= -b A B
  rowSwap : ∀ A B,b (swap*A) (swap*B)= -b A B
  colSwap : ∀ A B,b (A*swap) (B*swap)= -b A B

theorem same_row {b : Form} (h : Tests b) (i j m : I) : b (E i j) (E i m)=0 := by
  have q:=h.rowParity (E i j) (E i m)
  simp only [reflect_left,map_smul,LinearMap.smul_apply,smul_eq_mul] at q
  fin_cases i <;> norm_num [sign] at q ⊢ <;> linear_combination q/2

theorem same_col {b : Form} (h : Tests b) (i k j : I) : b (E i j) (E k j)=0 := by
  have q:=h.colParity (E i j) (E k j)
  simp only [reflect_right,map_smul,LinearMap.smul_apply,smul_eq_mul] at q
  fin_cases j <;> norm_num [sign] at q ⊢ <;> linear_combination q/2

theorem four_corners {b : Form} (h : Tests b) (i j k m : I) :
    b (E i j) (E k m)=b (E 0 0) (E 1 1)*epsilon (E i j) (E k m) := by
  have s:=h.rowSwap (E 0 0) (E 1 1)
  have t:=h.colSwap (E 0 0) (E 1 1)
  have u:=h.colSwap (E 1 0) (E 0 1)
  simp only [swap_left,swap_right,other] at s t u
  norm_num at s t u
  have u':b (E 1 1) (E 0 0)=b (E 0 0) (E 1 1) := by rw [u,s,neg_neg]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
    first | rw [same_row h];norm_num [entries,E,Matrix.single]
          | rw [same_col h];norm_num [entries,E,Matrix.single]
          | norm_num [entries,E,Matrix.single] <;> first | exact s | exact t | exact u'

def reconstruct (A : Color) : Color :=
  A 0 0 • E 0 0+A 0 1 • E 0 1+A 1 0 • E 1 0+A 1 1 • E 1 1

theorem reconstruct_eq (A : Color) : reconstruct A=A := by
  ext i j;fin_cases i <;> fin_cases j <;> simp [reconstruct,E,Matrix.single]

/-- Every bilinear, not only symmetric ones or diagonal backgrounds.
Exchange symmetry of the allowed color tensor is a conclusion. -/
theorem unique {b : Form} (h : Tests b) (A B : Color) :
    b A B=b (E 0 0) (E 1 1)*epsilon A B := by
  let c:=b (E 0 0) (E 1 1)
  have hc (i j k m):b (E i j) (E k m)=c*epsilon (E i j) (E k m):=four_corners h i j k m
  change b A B=c*epsilon A B
  calc
    b A B=b (reconstruct A) (reconstruct B) := by simp [reconstruct_eq]
    _ = _ := by
      simp only [reconstruct,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        smul_eq_mul,hc]
      norm_num [entries,E,Matrix.single];ring

def Covariant (b : Form) := ∀ l r A B,b (l*A*r) (l*B*r)=l.det*r.det*b A B

theorem four_tests_iff (b : Form) : Tests b ↔ Covariant b := by
  constructor
  · intro h l r A B
    rw [unique h,unique h A B,color_response];ring
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro A B;simpa [reflect_det] using h reflect 1 A B
    · intro A B;simpa [reflect_det] using h 1 reflect A B
    · intro A B;simpa [swap_det] using h swap 1 A B
    · intro A B;simpa [swap_det] using h 1 swap A B

theorem normalized {b : Form} (h : Tests b) (norm : b (E 0 0) (E 1 1)=1) :
    ∀ A B,b A B=epsilon A B := by intro A B;rw [unique h,norm,one_mul]

theorem forced_symmetric {b : Form} (h : Tests b) (A B : Color) :
    b A B=b B A := by
  rw [unique h,unique h B A]
  congr 1;simp [entries];ring

end AdS4CFT3.D4CollectiveKineticColor
#print axioms AdS4CFT3.D4CollectiveKineticColor.unique
#print axioms AdS4CFT3.D4CollectiveKineticColor.four_tests_iff
