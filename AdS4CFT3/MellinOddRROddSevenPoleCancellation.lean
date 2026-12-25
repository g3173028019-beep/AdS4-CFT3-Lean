import AdS4CFT3.MellinOddRROddSevenSingleSource
import AdS4CFT3.MellinOddRROddSevenDoubleSourceT
import AdS4CFT3.MellinOddRROddSevenDoubleSourceU
import AdS4CFT3.MellinOddRROddSevenGaussMoments
import AdS4CFT3.MellinOddRROddSevenPositiveColumns
/-!
# Exact cancellation of the complete polynomial first-odd R|R residue

For the independently extracted s=7 source, divide its
literal double-pole angular numerator by the actual t pole.
The ordinary quadratic quotient has precisely three signed
Gauss moments. Adding the Bose partner, their infinite sum
is the negative of the independently extracted single-pole
source polynomial. The entire first odd source therefore
reduces to a positive Gamma-square resolvent at every spin,
not merely above the polynomial support.
-/
namespace AdS4CFT3.MellinOddRROddSevenPoleCancellation
open Real Finset
open MellinOddRROddSevenWeight (w)
open MellinOddRROddSevenPositiveColumns (positiveWeight lower a)
open MellinOddRROddAnalyticInputs (WallisInput)
noncomputable section

def N (k:ℕ):ℚ:=(k:ℚ)+3/2
def p (t:ℂ):ℂ:=945/32*(t-4)*(t-2)*(t+3)
def single (t:ℂ):ℂ:=24*(t-2)*(t+5)
def quotient (t:ℂ) (k:ℕ):ℂ:=t^2+(2*(N k:ℂ)-3)*t+4*(N k:ℂ)^2-6*(N k:ℂ)-10
def tail (t:ℂ) (k:ℕ):ℂ:=(945/32:ℂ)*(π:ℂ)*(w k:ℂ)*(quotient t k+quotient (-3-t) k)

/-- The original source polynomials are retained coefficient for coefficient;
their independent rational source receipts extend to the complex contour. -/
def actualSingle (t:ℂ):ℂ:=
  ∑i∈range 5,(MellinOddRROddSevenSingleSource.coefficient i:ℂ)*t^i

def actualT (t:ℂ):ℂ:=
  ∑i∈range 8,(MellinOddRROddSevenDoubleSourceT.coefficient i:ℂ)*t^i

def actualU (t:ℂ):ℂ:=
  ∑i∈range 8,(MellinOddRROddSevenDoubleSourceU.coefficient i:ℂ)*t^i

theorem source_single (t:ℂ):actualSingle t=single t:=by
  unfold actualSingle single
  norm_num only [sum_range_succ,sum_range_zero,zero_add,MellinOddRROddSevenSingleSource.coeff0,
    MellinOddRROddSevenSingleSource.coeff1,MellinOddRROddSevenSingleSource.coeff2,
    MellinOddRROddSevenSingleSource.coeff3,MellinOddRROddSevenSingleSource.coeff4]
  push_cast;ring

theorem source_T (t:ℂ):actualT t=p t:=by
  unfold actualT p
  norm_num only [sum_range_succ,sum_range_zero,zero_add,MellinOddRROddSevenDoubleSourceT.coeff0,
    MellinOddRROddSevenDoubleSourceT.coeff1,MellinOddRROddSevenDoubleSourceT.coeff2,
    MellinOddRROddSevenDoubleSourceT.coeff3,MellinOddRROddSevenDoubleSourceT.coeff4,
    MellinOddRROddSevenDoubleSourceT.coeff5,MellinOddRROddSevenDoubleSourceT.coeff6,
    MellinOddRROddSevenDoubleSourceT.coeff7]
  push_cast;ring

theorem source_U (t:ℂ):actualU t=p (-3-t):=by
  unfold actualU p
  norm_num only [sum_range_succ,sum_range_zero,zero_add,MellinOddRROddSevenDoubleSourceU.coeff0,
    MellinOddRROddSevenDoubleSourceU.coeff1,MellinOddRROddSevenDoubleSourceU.coeff2,
    MellinOddRROddSevenDoubleSourceU.coeff3,MellinOddRROddSevenDoubleSourceU.coeff4,
    MellinOddRROddSevenDoubleSourceU.coeff5,MellinOddRROddSevenDoubleSourceU.coeff6,
    MellinOddRROddSevenDoubleSourceU.coeff7]
  push_cast;ring

theorem division (t:ℂ) (k:ℕ):
    p t=p (2*(N k:ℂ))+(945/32:ℂ)*(t-2*(N k:ℂ))*quotient t k:=by
  unfold p quotient;ring

theorem weighted_rat (k:ℕ):w k*(N k-2)*(N k-1)*(N k+3/2)=
    a 2 k*((k:ℚ)+1/2)^2:=by
  have H:((k:ℚ)+3)*a 3 k=a 2 k:=by
    have T:=lower k 2
    push_cast at T
    convert T using 1 <;> ring
  have E:w k=a 3 k*((k:ℚ)+1/2)/((k:ℚ)-1/2):=rfl
  rw [E]
  unfold N
  rw [show (k:ℚ)+3/2-2=k-1/2 by ring,
    show (k:ℚ)+3/2-1=k+1/2 by ring,
    show (k:ℚ)+3/2+3/2=k+3 by ring,
    div_mul_cancel₀ _ (MellinOddRROddSevenWeight.denominator k)]
  calc
    _=((k:ℚ)+3)*a 3 k*((k:ℚ)+1/2)^2:=by ring
    _=_:=by rw [H]

theorem weighted (k:ℕ): (w k:ℝ)*((N k:ℝ)-2)*((N k:ℝ)-1)*((N k:ℝ)+3/2)=positiveWeight k:=by
  unfold positiveWeight
  have H:=congrArg (fun r:ℚ=>(r:ℝ)) (weighted_rat k)
  push_cast at H
  convert H using 1 <;> push_cast <;> ring

theorem resolvent (t:ℂ) (k:ℕ) (H:t-2*(N k:ℂ)≠0):
    (π:ℂ)*(w k:ℂ)*p t/(t-2*(N k:ℂ))=
      (945/4:ℂ)*(π:ℂ)*(positiveWeight k:ℂ)/(t-2*(N k:ℂ))+
        (945/32:ℂ)*(π:ℂ)*(w k:ℂ)*quotient t k:=by
  have E:(w k:ℂ)*p (2*(N k:ℂ))=(945/4:ℂ)*(positiveWeight k:ℂ):=by
    unfold p
    have C:=congrArg (fun q:ℝ=>(q:ℂ)) (weighted k)
    push_cast at C
    linear_combination (945/4:ℂ)*C
  calc
    _=(π:ℂ)*((w k:ℂ)*p (2*(N k:ℂ)))/(t-2*(N k:ℂ))+
       (945/32:ℂ)*(π:ℂ)*(w k:ℂ)*quotient t k:=by
      conv_lhs=>rw [division t k]
      field_simp [H] <;> ring
    _=_:=by rw [E];ring

theorem quotient_pair (t:ℂ) (k:ℕ):
    quotient t k+quotient (-3-t) k=
      2*(t*(t+3)+4*(k:ℂ)*(k-1)+7*k-11/2):=by
  unfold quotient N;push_cast;ring

theorem cancellation (W:WallisInput) (t:ℂ):HasSum (tail t) (-single t):=by
  have H0:=Complex.ofRealCLM.hasSum (MellinOddRROddSevenGaussMoments.gaussian0 W)
  have H1:=Complex.ofRealCLM.hasSum (MellinOddRROddSevenGaussMoments.gaussian1 W)
  have H2:=Complex.ofRealCLM.hasSum (MellinOddRROddSevenGaussMoments.gaussian2 W)
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_natCast,
    Complex.ofReal_ofNat,Complex.ofReal_one] at H0 H1 H2
  have H:=(((H0.mul_left (t*(t+3)-11/2)).add (H1.mul_left 7)).add (H2.mul_left 4)).mul_left
    ((945/16:ℂ)*(π:ℂ))
  have X:HasSum (tail t) _:=H.congr_fun (fun k=>by
    unfold tail
    rw [quotient_pair]
    push_cast;ring)
  convert X using 1
  unfold single
  field_simp [show (π:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero] <;> ring

/-- Both literal double residues, before subtracting any polynomial
or applying either normalization convention. -/
def literalDouble (t:ℂ) (k:ℕ):ℂ:=(π:ℂ)*(w k:ℂ)*
  (actualT t/(t-2*(N k:ℂ))+actualU t/(-3-t-2*(N k:ℂ)))

def nonlocal (t:ℂ) (k:ℕ):ℂ:=(945/4:ℂ)*(π:ℂ)*(positiveWeight k:ℂ)*
  (1/(t-2*(N k:ℂ))+1/(-3-t-2*(N k:ℂ)))

theorem split (t:ℂ) (k:ℕ) (H:t-2*(N k:ℂ)≠0) (K:-3-t-2*(N k:ℂ)≠0):
    literalDouble t k=nonlocal t k+tail t k:=by
  unfold literalDouble nonlocal tail
  rw [source_T,source_U]
  have A:=resolvent t k H
  have B:=resolvent (-3-t) k K
  linear_combination A+B

theorem complete (W:WallisInput) (t:ℂ)
    (H:∀k,t-2*(N k:ℂ)≠0) (K:∀k,-3-t-2*(N k:ℂ)≠0)
    {v:ℂ} (S:HasSum (nonlocal t) v):
    HasSum (literalDouble t) (v-actualSingle t):=by
  rw [source_single,sub_eq_add_neg]
  exact (S.add (cancellation W t)).congr_fun (fun k=>split t k (H k) (K k))

#print axioms resolvent
#print axioms cancellation
#print axioms complete
end
end AdS4CFT3.MellinOddRROddSevenPoleCancellation
