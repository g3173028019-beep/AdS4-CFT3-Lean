import AdS4CFT3.M2AllRankProtectedStressFourSpinorCrossing
/-!
# Exact complexified triplet polarization of the protected Ward tensor

The original real SU(2) triplet tensor is tested on symmetric
spinor polarizations. The normalized triplet dot product is
the squared antisymmetric spinor bracket. This explicitly
identifies the three actual four-spinor structures with the
stress, (B,+), (B,2) Ward coefficients. Three nondegenerate
realizable spinor configurations separate all three
coefficients; no relation among them is presumed.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open Finset M2AllRankOrdered M2FIRankTwo.Ordered
noncomputable section

def triplet (u:Spinor):Fin 3→ℂ:=
  ![u.1^2-u.2^2,Complex.I*(u.1^2+u.2^2),2*u.1*u.2]

def tripletPair (u v:Spinor):ℂ:= -(∑i:Fin 3,triplet u i*triplet v i)/2

theorem triplet_pair_exact (u v:Spinor):tripletPair u v=flavor u v^2:=by
  unfold tripletPair flavor
  rw [Fin.sum_univ_three]
  change -((u.1^2-u.2^2)*(v.1^2-v.2^2)+
    (Complex.I*(u.1^2+u.2^2))*(Complex.I*(v.1^2+v.2^2))+
    (2*u.1*u.2)*(2*v.1*v.2))/2=(u.1*v.2-u.2*v.1)^2
  linear_combination (-(u.1^2+u.2^2)*(v.1^2+v.2^2)/2)*Complex.I_sq

/-- Literal normalized square-bracket coefficients of the original
protected triplet Ward tensor, in the same s,b,c convention. -/
def spinorWard (s b c:ℝ) (y:Fin 4→Spinor):ℂ:=
  ((1+c/16-b/8:ℝ):ℂ)*crossA y^2+
  ((s/4+3*b/16:ℝ):ℂ)*crossB y^2+
  ((-s/4+3*b/16:ℝ):ℂ)*crossC y^2

def projectedTripletWard (s b c:ℝ) (y:Fin 4→Spinor):ℂ:=
  (1+(c:ℂ)/16)*tripletPair (y 0) (y 1)*tripletPair (y 2) (y 3)+
  (s:ℂ)/4*(tripletPair (y 0) (y 2)*tripletPair (y 1) (y 3)-
    tripletPair (y 0) (y 3)*tripletPair (y 1) (y 2))+
  3*(b:ℂ)/16*(tripletPair (y 0) (y 2)*tripletPair (y 1) (y 3)+
    tripletPair (y 0) (y 3)*tripletPair (y 1) (y 2)-
    2/3*tripletPair (y 0) (y 1)*tripletPair (y 2) (y 3))

theorem projected_triplet_exact (s b c:ℝ) (y:Fin 4→Spinor):
    projectedTripletWard s b c y=spinorWard s b c y:=by
  unfold projectedTripletWard spinorWard crossA crossB crossC eps
  simp only [triplet_pair_exact,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat,
    Complex.ofReal_one]
  ring

theorem spinor_Ward_injective {s b c s' b' c':ℝ}
    (H:∀y:Fin 4→Spinor,spinorWard s b c y=spinorWard s' b' c' y):
    s=s'∧b=b'∧c=c':=by
  have U:=congrArg Complex.re (H ![(1,0),(1,0),(0,1),(0,1)])
  have V:=congrArg Complex.re (H ![(1,0),(0,1),(1,0),(0,1)])
  have W:=congrArg Complex.re (H ![(1,0),(0,1),(0,1),(1,0)])
  norm_num [spinorWard,crossA,crossB,crossC,eps,flavor] at U V W
  exact ⟨by linarith,by linarith,by linarith⟩

end
end AdS4CFT3.M2AllRankProtectedStressBounds
