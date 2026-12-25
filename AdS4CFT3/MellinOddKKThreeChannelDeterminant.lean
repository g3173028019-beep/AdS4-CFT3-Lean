import AdS4CFT3.MellinOddKKFourthTriangle
/-!
# Signed three-channel determinant of the low-twist, low-spin 22pp data

The 3×3 block indexed by q,l∈{0,1,2} is determined by the spin-eight
diagonal. Divide its ordinary determinant by the product of the three
diagonal entries. This quotient is unchanged by any nonzero row and
column normalizations. The resulting rational function is remarkably
small (degree 13 over degree 16) compared with the unsubtracted
rational determinant. The sign of its numerator is not fixed.
-/
namespace AdS4CFT3.MellinOddKKThreeChannelDeterminant
open MellinOddKKFourthTriangle (table spin4)
open MellinOddKKTriangularReplay (proposed)
set_option maxHeartbeats 6000000

def det (g:ℕ→ℕ→ℚ):ℚ:=
  g 0 0*(g 1 1*g 2 2-g 1 2*g 2 1)-g 0 1*(g 1 0*g 2 2-g 1 2*g 2 0)+
    g 0 2*(g 1 0*g 2 1-g 1 1*g 2 0)
def diag (g:ℕ→ℕ→ℚ):ℚ:=g 0 0*g 1 1*g 2 2
def discriminant (g:ℕ→ℕ→ℚ):ℚ:=det g/diag g

theorem rescale_det (g:ℕ→ℕ→ℚ) (a b:ℕ→ℚ):
    det (fun i j=>a i*b j*g i j)=(a 0*a 1*a 2*b 0*b 1*b 2)*det g := by
  unfold det;dsimp only;ring

theorem rescale_diag (g:ℕ→ℕ→ℚ) (a b:ℕ→ℚ):
    diag (fun i j=>a i*b j*g i j)=(a 0*a 1*a 2*b 0*b 1*b 2)*diag g := by
  unfold diag;dsimp only;ring

theorem invariant (g:ℕ→ℕ→ℚ) (a b:ℕ→ℚ) (nonzero:a 0*a 1*a 2*b 0*b 1*b 2≠0):
    discriminant (fun i j=>a i*b j*g i j)=discriminant g := by
  unfold discriminant;rw [rescale_det,rescale_diag];exact mul_div_mul_left _ _ nonzero

def horner:List ℤ→ℚ→ℚ
  | [],_=>0
  | a::s,x=>(a:ℚ)+x*horner s x

def coeff:List ℤ:=[134944191542160,255078294586380,213259705914390,103946198310662,32726641066470,6951716841659,1006430293345,97216053113,5812827268,164963363,-1856255,-257830,-4788,8]
def num (p:ℚ):ℚ:=horner coeff p
def den (p:ℚ):ℚ:=15*(p+1)*(p+3)*(p+4)*(p+7)*(p+8)*(p+10)*(2*p+7)*(2*p+9)*(2*p+11)*(2*p+13)*(2*p+15)^2*(7*p+38)*(143*p^3+2990*p^2+19096*p+34096)

theorem den_pos {p:ℚ} (hp:0<p):0<den p:=by unfold den;positivity

theorem diagonal_pos {p:ℚ} (hp:1<p):0<diag (table p):=by
  have pp:0<p:=zero_lt_one.trans hp
  have pm:0<p-1:=sub_pos.mpr hp
  norm_num [diag,table,proposed,spin4]
  positivity

/-- An identity of exact primary expressions, not determinant sampling. -/
theorem resolved {p:ℚ} (hp:1<p):discriminant (table p)=128*num p/den p := by
  have pp:0<p:=zero_lt_one.trans hp
  apply (div_eq_div_iff (diagonal_pos hp).ne' (den_pos pp).ne').2
  norm_num [det,diag,table,proposed,spin4,num,den,coeff,horner]
  field_simp (disch:=positivity)
  ring

#print axioms invariant
#print axioms resolved
end AdS4CFT3.MellinOddKKThreeChannelDeterminant
