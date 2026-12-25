import AdS4CFT3.D4FluxTwoFlavorColorLaw

/-! # The three physical coefficients of a rank-two bifundamental pencil

For a doublet X,Y of coincident-color matrices the coefficients of
det(sX+tY) are det X, the polarized mixed determinant, and det Y.
An explicit simultaneous *left and right* change of frames reduces
both matrices to a section determined by exactly these three
invariants on a dense open set. Polynomial identities, rather than
a classification of unitary orbits, will cross the remaining locus.
No nonsingularity of X or of Y separately is assumed. -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoFlavorDeterminantPencil
open Matrix Complex
open ABJM (ColorMatrix)
open D4FluxHolomorphicColorExtension (regular)
open D4FluxTwoFlavorColorLaw (P law val both left_complex)
abbrev M:=ColorMatrix 2
abbrev Triple:=Fin 3→ℂ
def mixed (A B:M):ℂ:=A 0 0*B 1 1+A 1 1*B 0 0-A 0 1*B 1 0-A 1 0*B 0 1
def coefficients (A B:M):Triple:=![A.det,mixed A B,B.det]
def sectionA (w:Triple):M:=!![1,0;0,w 0]
def sectionB (w:Triple):M:=!![0,-w 2;1,w 1]
theorem onto (w:Triple):coefficients (sectionA w) (sectionB w)=w := by
  ext j;fin_cases j <;>simp [coefficients,sectionA,sectionB,mixed,Matrix.det_fin_two]
theorem pencil (s t:ℂ) (A B:M):(s•A+t•B).det=
    s^2*coefficients A B 0+s*t*coefficients A B 1+t^2*coefficients A B 2 := by
  simp [coefficients,mixed,Matrix.det_fin_two,Matrix.add_apply,Matrix.smul_apply];ring
theorem linear_change (L R A B:M):coefficients (L*A*R) (L*B*R)=
    fun i=>(L.det*R.det)*coefficients A B i := by
  have mid (C D:M):mixed C D=(C+D).det-C.det-D.det:=by
    simp [mixed,Matrix.det_fin_two,Matrix.add_apply];ring
  ext i;fin_cases i
  · simp [coefficients,Matrix.det_mul];ring
  · simp [coefficients,mid,←Matrix.add_mul,←Matrix.mul_add,Matrix.det_mul];ring
  · simp [coefficients,Matrix.det_mul];ring
def delta (A B:M):ℂ:=A 0 0*B 1 0-B 0 0*A 1 0
def pivot (A B:M):ℂ:=B 1 0*A 0 1-B 0 0*A 1 1
def L (A B:M):M:=!![B 1 0,-B 0 0;-A 1 0,A 0 0]
def R (A B:M):M:=!![1,-pivot A B;0,delta A B]
def S (d:ℂ):M:=!![d,0;0,d]
theorem frame_dets (A B:M):
    (L A B).det=delta A B ∧ (R A B).det=delta A B ∧ (S (delta A B)).det=(delta A B)^2 := by
  simp [Matrix.det_fin_two,L,R,S,delta];constructor <;>ring
theorem frame_identity (A B:M):
    L A B*A*R A B=S (delta A B)*sectionA (coefficients A B) ∧
    L A B*B*R A B=S (delta A B)*sectionB (coefficients A B) := by
  constructor <;>ext i j <;>fin_cases i <;>fin_cases j <;>
    simp [L,R,S,delta,pivot,sectionA,sectionB,coefficients,mixed,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two,Matrix.vecMul,dotProduct] <;>ring
/-- Exact cancellation of the determinant characters for the explicit
    frame change; its only excluded variable is a joint first-column minor. -/
theorem regular_chart {p:ℕ} {F:P 2} (H:law p F) (A B:M) (d:delta A B≠0):
    val F A B=val F (sectionA (coefficients A B)) (sectionB (coefficients A B)) := by
  obtain ⟨l,r,s⟩:=frame_dets A B
  obtain ⟨X,Y⟩:=frame_identity A B
  have q:=both H (L A B) (R A B) A B
  rw [X,Y,left_complex H,s,l,r,←sq] at q
  exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 d)) q.symm
end AdS4CFT3.D4FluxTwoFlavorDeterminantPencil
#print axioms AdS4CFT3.D4FluxTwoFlavorDeterminantPencil.regular_chart
