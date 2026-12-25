import AdS4CFT3.MellinOddKKWeightedBetaEvenShift
/-!
# Neighboring parameter and degree ratios of the reciprocal beta convolution

The three physical Taylor displacements require only a fixed
small change in the second beta parameter. The actual
terminating reciprocal convolution is a short rising product;
its neighboring ratios follow by adding/removing one end
factor of that same product, not by evaluating another sum.
-/
namespace AdS4CFT3.MellinOddKKBetaReciprocalShiftRatios
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKPrimaryAngularNormalization (positive)
noncomputable section
local notation "R" => MellinOddKKWeightedBetaEvenShift.rec

theorem endpoint (w:ℚ) (d:ℕ):
    poch (w+1) d*w=poch w d*(w+d):=by
  have T:=append w 1 d
  rw [show 1+d=d+1 by omega,show poch w (d+1)=(w+d)*poch w d by rfl,
    show poch w 1=w by norm_num [poch]] at T
  simp only [poch,Nat.cast_zero,add_zero,mul_one,Nat.cast_one] at T
  linear_combination -T

theorem same_degree {x y:ℚ} (hx:0<x) (hy:0<y) (H:1<x+y) (d:ℕ):
    R x (y+1) d=R x y d*
      ((x+y+2*(d:ℚ)-1)*y/((x+y+d-1)*(y+d))):=by
  let w:=x+y+d-1
  have w0:0<w:=by unfold w;linarith [Nat.cast_nonneg (α:=ℚ) d]
  have X:poch x d≠0:=(positive hx _).ne'
  have Y:poch y d≠0:=(positive hy _).ne'
  have XY:poch w d≠0:=(positive w0 _).ne'
  have W:w≠0:=w0.ne'
  have Y0:y+(d:ℚ)≠0:=by positivity
  have Y1:y≠0:=hy.ne'
  have A:poch (w+1) d=poch w d*(w+d)/w:=(eq_div_iff W).mpr (endpoint w d)
  have B:poch (y+1) d=poch y d*(y+d)/y:=(eq_div_iff Y1).mpr (endpoint y d)
  unfold MellinOddKKWeightedBetaEvenShift.rec
  rw [show x+(y+1)+d-1=w+1 by unfold w;ring,show x+y+d-1=w by rfl,A,B,show x+y+2*(d:ℚ)-1=w+d by unfold w;ring]
  change poch w d*(w+d)/w/(poch x d*(poch y d*(y+d)/y))=
    poch w d/(poch x d*poch y d)*((w+d)*y/(w*(y+d)))
  field_simp [X,Y,W,Y0,Y1] <;> ring

theorem lower_degree {x y:ℚ} (hx:0<x) (hy:0<y) (d:ℕ):
    R x (y+2) d=R x y (d+1)*
      ((x+d)*y*(y+1)/((x+y+d)*(y+d+1))):=by
  let w:=x+y+d
  have w0:0<w:=by unfold w;positivity
  have X:poch x d≠0:=(positive hx _).ne'
  have Y:poch (y+2) d≠0:=(positive (by positivity) _).ne'
  have U:x+(d:ℚ)≠0:=by positivity
  have V:y+(d:ℚ)+1≠0:=by positivity
  have A:y≠0:=hy.ne'
  have B:y+1≠0:=by positivity
  have W:w≠0:=w0.ne'
  have P:poch (y+2) d=poch y (d+1)*(y+d+1)/(y*(y+1)):=by
    apply (eq_div_iff (mul_ne_zero A B)).2
    have E:=append y 2 d
    rw [show 2+d=d+1+1 by omega,show poch y (d+1+1)=(y+((d+1:ℕ):ℚ))*poch y (d+1) by rfl,
      show poch y 2=y*(y+1) by norm_num [poch];ring] at E
    push_cast at E
    linear_combination -E
  unfold MellinOddKKWeightedBetaEvenShift.rec
  push_cast
  rw [show x+(y+2)+d-1=w+1 by unfold w;ring,
    show x+y+((d:ℚ)+1)-1=w by unfold w;ring]
  have Q:poch w (d+1)=w*poch (w+1) d:=by
    rw [show d+1=1+d by omega,append];norm_num [poch]
  rw [Q,show poch x (d+1)=(x+d)*poch x d by rfl]
  have YF:poch y (d+1)=poch (y+2) d*(y*(y+1))/(y+d+1):=by
    apply (eq_div_iff V).2
    exact ((eq_div_iff (mul_ne_zero A B)).mp P).symm
  rw [YF]
  change poch (w+1) d/(poch x d*poch (y+2) d)=
    w*poch (w+1) d/((x+d)*poch x d*(poch (y+2) d*(y*(y+1))/(y+d+1)))*
      ((x+d)*y*(y+1)/(w*(y+d+1)))
  field_simp [X,Y,U,V,A,B,W] <;> ring

#print axioms same_degree
#print axioms lower_degree
end
end AdS4CFT3.MellinOddKKBetaReciprocalShiftRatios
