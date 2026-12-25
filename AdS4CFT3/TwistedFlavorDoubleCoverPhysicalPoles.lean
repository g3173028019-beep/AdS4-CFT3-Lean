import AdS4CFT3.TwistedFlavorDoubleCoverPoleSeparation
import AdS4CFT3.TwistedFlavorDoubleCoverChemistry
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! # No extra noncollision assumption in the physical reduced chamber
Positive balanced reduced charges with two strict flavor splittings
give four distinct reduced poles, since a cross-node pair summing to
2π would leave no positive charge for the other pair. Antipodal
original poles would have the same square, which is impossible. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Abelian Physical
def poleAngles (F:Fin 4→ℝ):Fin 4→ℝ:=![F 0,F 1,2*Real.pi-F 2,2*Real.pi-F 3]
theorem exp_four_principal_inj {x y:ℝ}(xp:0<x)(yp:0<y)(xl:x<2*Real.pi)(yl:y<2*Real.pi)
    (e:Complex.exp ((x:ℂ)*I)=Complex.exp ((y:ℂ)*I)):x=y:=by
  have sh:Complex.exp (((x:ℂ)-(Real.pi:ℂ))*I)=Complex.exp (((y:ℂ)-(Real.pi:ℂ))*I):=by simp only [sub_mul,Complex.exp_sub,e]
  have hx:(((x:ℂ)-(Real.pi:ℂ))*I).im=x-Real.pi:=by simp
  have hy:(((y:ℂ)-(Real.pi:ℂ))*I).im=y-Real.pi:=by simp
  have eq:=Complex.exp_inj_of_neg_pi_lt_of_le_pi (by rw [hx];linarith only [xp])
    (by rw [hx];linarith only [xl]) (by rw [hy];linarith only [yp]) (by rw [hy];linarith only [yl]) sh
  have im:=congrArg Complex.im eq;rw [hx,hy] at im;linarith only [im]

theorem actual_pole_angles (F:Fin 4→ℝ)(i:Fin 4):poles (expFour F) i=Complex.exp (((poleAngles F i):ℂ)*I):=by
  have inv(x:ℝ):(Complex.exp ((x:ℂ)*I))⁻¹=Complex.exp (((2*Real.pi-x:ℝ):ℂ)*I):=by
    push_cast;rw [sub_mul,Complex.exp_sub,Complex.exp_two_pi_mul_I,one_div]
  fin_cases i <;>simp [poles,poleAngles,expFour,inv]

theorem distinct_reduced_poles {F:Fin 4→ℝ}(pos:∀i,0<F i)(tot:∑i,F i=2*Real.pi)
    (A:F 0≠F 1)(B:F 2≠F 3):Function.Injective (poles (expFour F)):=by
  rw [Fin.sum_univ_four] at tot
  have hi(i:Fin 4):F i<2*Real.pi:=by
    fin_cases i <;>first | change F 0<2*Real.pi | change F 1<2*Real.pi | change F 2<2*Real.pi | change F 3<2*Real.pi
    all_goals linarith only [pos 0,pos 1,pos 2,pos 3,tot]
  have bounds(i:Fin 4):0<poleAngles F i ∧ poleAngles F i<2*Real.pi:=by
    fin_cases i <;>simp [poleAngles] <;>constructor <;>linarith only [pos 0,pos 1,pos 2,pos 3,hi 0,hi 1,hi 2,hi 3]
  intro i j eq;rw [actual_pole_angles,actual_pole_angles] at eq
  have a:=exp_four_principal_inj (bounds i).1 (bounds j).1 (bounds i).2 (bounds j).2 eq
  fin_cases i <;>fin_cases j <;>simp [poleAngles] at a ⊢ <;>
    first | exact A a | exact A a.symm | exact B a | exact B a.symm |
      (apply B;linarith only [a]) | linarith only [a,tot,pos 0,pos 1,pos 2,pos 3]

theorem square_pole (Y:Four)(i:Fin 4):poles (squareY Y) i=poles Y i^2:=by
  fin_cases i <;>simp [poles,squareY,inv_pow]
theorem no_antipodes_of_reduced_chamber {Y:Four}{F:Fin 4→ℝ}
    (h:PhysicalPhase Y)(fit:squareY Y=expFour F)(pos:∀i,0<F i)(tot:∑i,F i=2*Real.pi)
    (A:F 0≠F 1)(B:F 2≠F 3):NoAntipodes Y:=by
  intro i j bad
  have e:poles Y i= -(poles Y j):=eq_neg_of_add_eq_zero_left bad
  have squares:poles (expFour F) i=poles (expFour F) j:=by
    rw [←fit,square_pole,square_pole,e,neg_sq]
  have ij:=distinct_reduced_poles pos tot A B squares
  subst j
  have z:poles Y i=0:=by linear_combination (1/2:ℂ)*bad
  have n:=norm_physical_poles h i;rw [z,norm_zero] at n;norm_num at n

#print axioms no_antipodes_of_reduced_chamber
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

