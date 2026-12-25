import AdS4CFT3.BulkDiskMaxwellGeneralDuality

/-!
# Null energy condition of a genuinely arbitrary Maxwell tensor

For any null K, F(K,·) is orthogonal to K. Multiplying its norm by
(K⁰)² turns it into an explicit sum of three transverse squares.
This proof handles the zero null vector, all polarizations and
nonzero Poynting flux; no diagonal or purely electric restriction.
-/
noncomputable section
open Real
namespace AdS4CFT3.BulkDiskModular.Maxwell.TwoForm

def W1 (F : Components) (K : Vec) := F.ex*K 0-K 2*F.bz+K 3*F.byy
def W2 (F : Components) (K : Vec) := F.ey*K 0-K 3*F.bx+K 1*F.bz
def W3 (F : Components) (K : Vec) := F.ez*K 0-K 1*F.byy+K 2*F.bx
def transverseSquares (F : Components) (K : Vec) :=
  (K 2*W3 F K-K 3*W2 F K)^2+(K 3*W1 F K-K 1*W3 F K)^2+
  (K 1*W2 F K-K 2*W1 F K)^2

theorem null_square_identity (F : Components) (K : Vec) (N : mink K K=0) :
    (K 0)^2*flatStress F K K=transverseSquares F K := by
  have e : K 1*W1 F K+K 2*W2 F K+K 3*W3 F K=
      K 0*(F.ex*K 1+F.ey*K 2+F.ez*K 3) := by unfold W1 W2 W3; ring
  have f : flatStress F K K=W1 F K^2+W2 F K^2+W3 F K^2-(F.ex*K 1+F.ey*K 2+F.ez*K 3)^2 := by
    unfold flatStress; rw [N]; simp [mink,fiber,tensor,frame,W1,W2,W3]; ring
  have r : (K 0)^2=(K 1)^2+(K 2)^2+(K 3)^2 := by unfold mink at N; nlinarith only [N]
  have q:=congrArg (fun x:ℝ=>x^2) e
  rw [f]; unfold transverseSquares
  linear_combination (norm:=ring_nf) (W1 F K^2+W2 F K^2+W3 F K^2)*r+q

theorem null_zero_time {K : Vec} (N : mink K K=0) (T : K 0=0) : K=0 := by
  have H : (K 1)^2+(K 2)^2+(K 3)^2=0 := by unfold mink at N; rw [T] at N; nlinarith only [N]
  have Z1 : K 1=0 := by nlinarith only [H,sq_nonneg (K 2),sq_nonneg (K 3)]
  have Z2 : K 2=0 := by nlinarith only [H,sq_nonneg (K 1),sq_nonneg (K 3)]
  have Z3 : K 3=0 := by nlinarith only [H,sq_nonneg (K 1),sq_nonneg (K 2)]
  funext i; fin_cases i <;> simp [T,Z1,Z2,Z3]

theorem flat_NEC (F : Components) (K : Vec) (N : mink K K=0) :
    0≤flatStress F K K := by
  by_cases H:K 0=0
  · rw [null_zero_time N H]; simp [flatStress,mink,fiber,tensor]
  have S : 0≤transverseSquares F K := by unfold transverseSquares; positivity
  have Q:=null_square_identity F K N
  rw [←Q] at S
  exact nonneg_of_mul_nonneg_right S (sq_pos_of_ne_zero H)

theorem physical_NEC {L z g2 : ℝ} (LP : 0<L) (Z : 0<z) (g : 0<g2) (F : Components) (K : Vec) (N : mink K K=0) :
    0≤physicalStress L g2 z F K K := by
  rw [conformal_stress LP Z]; exact mul_nonneg (by positivity) (flat_NEC F K N)

theorem null_saturation (F : Components) (K : Vec) (N : mink K K=0) (T : K 0≠0) :
    flatStress F K K=0 ↔ transverseSquares F K=0 := by
  rw [←null_square_identity F K N,mul_eq_zero]; exact ⟨fun H=>Or.inr H,fun H=>H.resolve_left (pow_ne_zero 2 T)⟩

#print axioms null_square_identity
#print axioms physical_NEC
#print axioms null_saturation
end AdS4CFT3.BulkDiskModular.Maxwell.TwoForm
