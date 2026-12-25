import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-!
# Boundary electromagnetic duality and real Chern–Simons contact shifts

Use the RN laboratory orientation E'=(c E_x+b J_y,
c E_y−b J_x), J'=(c J_x+b E_y,c J_y−b E_x).
The boundary contact J→J+t εE is the real level-shift
normalization before restoring physical charge units.
It does not change real dissipative power, exactly as
the Hodge rotation. We prove the oriented boundary
state group action for arbitrary complex Fourier sources.

No assertion of quantum equivalence of the full ABJM
theories or quantization of the contact coefficient is made;
these are exact graph/dictionary identities of the
electromagnetic two-source linear response.
-/
noncomputable section
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.BoundaryDuality

structure State where
  ex:ℂ
  ey:ℂ
  jx:ℂ
  jy:ℂ
  deriving Inhabited

@[ext] theorem State.extensional {A B:State}
    (X:A.ex=B.ex) (Y:A.ey=B.ey) (J:A.jx=B.jx) (K:A.jy=B.jy):A=B:=by
  cases A;cases B;simp_all

def State.neg (P:State):State:=⟨-P.ex,-P.ey,-P.jx,-P.jy⟩
def rotate (c b:ℝ) (P:State):State:=
  ⟨(c:ℂ)*P.ex+(b:ℂ)*P.jy,(c:ℂ)*P.ey-(b:ℂ)*P.jx,
    (c:ℂ)*P.jx+(b:ℂ)*P.ey,(c:ℂ)*P.jy-(b:ℂ)*P.ex⟩
def contact (t:ℝ) (P:State):State:=
  ⟨P.ex,P.ey,P.jx+(t:ℂ)*P.ey,P.jy-(t:ℂ)*P.ex⟩
def work (P:State):ℝ:=
  P.ex.re*P.jx.re+P.ex.im*P.jx.im+P.ey.re*P.jy.re+P.ey.im*P.jy.im

theorem rotation_composition (c b C B:ℝ) (P:State):
    rotate C B (rotate c b P)=rotate (C*c-B*b) (C*b+B*c) P:=by
  ext <;>simp [rotate] <;>push_cast <;>ring

theorem rotation_unit (c b:ℝ) (P:State):rotate 1 0 P=P:=by
  ext <;>simp [rotate]

theorem rotation_inverse {c b:ℝ} (angle:c^2+b^2=1) (P:State):
    rotate c (-b) (rotate c b P)=P:=by
  rw [rotation_composition,show c*c-(-b)*b=1 by nlinarith [angle],show c*b+(-b)*c=0 by ring]
  exact rotation_unit c b P

theorem rotated_angle_unit {c b C B:ℝ} (a:c^2+b^2=1) (A:C^2+B^2=1):
    (C*c-B*b)^2+(C*b+B*c)^2=1:=by
  calc
    _=(C^2+B^2)*(c^2+b^2):=by ring
    _=1:=by rw [a,A,mul_one]

theorem contact_composition (r t:ℝ) (P:State):
    contact t (contact r P)=contact (t+r) P:=by
  ext <;>simp [contact] <;>push_cast <;>ring

theorem contact_inverse (t:ℝ) (P:State):contact (-t) (contact t P)=P:=by
  rw [contact_composition,neg_add_cancel]
  ext <;>simp [contact]

theorem work_contact (t:ℝ) (P:State):work (contact t P)=work P:=by
  simp only [contact,work,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,
    mul_zero,zero_mul,sub_zero,add_zero]
  ring

theorem work_rotate {c b:ℝ} (angle:c^2+b^2=1) (P:State):
    work (rotate c b P)=work P:=by
  simp only [rotate,work,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,
    mul_zero,zero_mul,sub_zero,add_zero]
  linear_combination (norm:=ring) (P.ex.re*P.jx.re+P.ex.im*P.jx.im+P.ey.re*P.jy.re+P.ey.im*P.jy.im)*angle

def S (P:State):State:=rotate 0 1 P
def T (P:State):State:=contact 1 P

theorem S_squared (P:State):S (S P)=P.neg:=by
  ext <;>simp [S,rotate,State.neg]

theorem ST_cubed (P:State):S (T (S (T (S (T P)))))=P:=by
  ext <;>simp [S,T,rotate,contact] <;>ring

theorem work_S (P:State):work (S P)=work P:=work_rotate (by norm_num) P
theorem work_T (P:State):work (T P)=work P:=work_contact 1 P
theorem work_ST (P:State):work (S (T P))=work P:=by rw [work_S,work_T]

/-- Strict passivity of arbitrary actual source states remains
strict after every sequence of the two oriented graph transformations. -/
def transformWord : List Bool→State→State
  | [],P=>P
  | d::ds,P=>transformWord ds (if d then S P else T P)

theorem word_work (w:List Bool) (P:State):work (transformWord w P)=work P:=by
  induction w generalizing P with
  | nil=>rfl
  | cons d ds ih=>
    unfold transformWord
    rw [ih]
    cases d <;>simp [work_S,work_T]

theorem word_strict_passive (w:List Bool) (P:State) (pass:0<work P):
    0<work (transformWord w P):=by rw [word_work];exact pass

end AdS4CFT3.Planar.Hydro.FiniteKStability.BoundaryDuality
