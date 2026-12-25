import AdS4CFT3.M2HiggsRankTwoConePresentation
import AdS4CFT3.M2HiggsMixedTraceJacobi
import AdS4CFT3.M2HiggsCenterPoisson
/-! # The Poisson moment-map triplet on the actual rank-two cone
We use the Dunkl orientation {y,x}=+1 on the relative double cover.
Since the gap is the normalized half-difference, this corresponds to
microscopic brane kernel h=−2, not h=−1. No angular rescaling is
silently absorbed into the physical comparison. -/
noncomputable section
namespace AdS4CFT3.M2HiggsRankTwo
open AdS4CFT3.M2HiggsMixedTrace MvPolynomial
abbrev poisson (P Q:Functions 2):Functions 2:=braneBracket (-2) 0 P Q

theorem gap_gradient (i:Fin 2)(s r:Bool):pderiv (i,r) (gap s)=
    (if r=s then (if i=0 then 1 else 0)-C (2:ℂ)⁻¹ else 0):=by
  rw [gap,relativeVariable,map_sub,center_partial,pderiv_X,Pi.single_apply]
  fin_cases i <;>cases s <;>cases r <;>simp [rho]

theorem antisym_gap_orientation:poisson (gap false) (gap true)= -1:=by
  simp only [poisson,braneBracket,halfBracket,zero_mul,sub_zero,Fin.sum_univ_two,gap_gradient]
  norm_num
  have half:=twice_half (σ:=Coordinate 2)
  simp only [one_div] at half ⊢
  first | linear_combination (2*C (2:ℂ)⁻¹-1)*half | linear_combination -(2*C (2:ℂ)⁻¹-1)*half

theorem reverse_gap_orientation:poisson (gap true) (gap false)=1:=by
  calc
    _= -poisson (gap false) (gap true):=alternating_flow _ _ _ _
    _=1:=by rw [antisym_gap_orientation,neg_neg]
theorem self_gap (s:Bool):poisson (gap s) (gap s)=0:=by simp [poisson,braneBracket]

theorem quadratic_area:poisson B A=2*A ∧ poisson B D= -2*D ∧ poisson A D= -4*B:=by
  simp only [A,B,D,pow_two,flow_mul_left,flow_mul,self_gap,antisym_gap_orientation,reverse_gap_orientation]
  constructor
  · ring
  constructor <;>ring

def coneE:Functions 2:=A
def coneF:Functions 2:=C (-1/4:ℂ)*D
def coneH:Functions 2:=B

theorem four_quarters:(4:Functions 2)*C (-1/4:ℂ)= -1:=by
  calc
    _=C ((4:ℂ)*(-1/4)):=by rw [map_mul,show (C (4:ℂ):Functions 2)=4 from map_natCast (C:ℂ→+*Functions 2) 4]
    _= -1:=by norm_num

/-- The three classical moment generators, as actual polynomials, obey
the sl₂ brackets and have vanishing quadratic Casimir. -/
theorem classical_moment_cone:
    poisson coneH coneE=2*coneE ∧ poisson coneH coneF= -2*coneF ∧
    poisson coneE coneF=coneH ∧ coneH^2+4*(coneF*coneE)=0:=by
  refine ⟨quadratic_area.1,?_,?_,?_⟩
  · unfold coneH coneF
    have eq:braneBracket (-2) 0 B D= -2*D:=quadratic_area.2.1
    rw [poisson,flow_mul,flow_constant,eq];ring
  · unfold coneE coneF coneH
    have eq:braneBracket (-2) 0 A D= -4*B:=quadratic_area.2.2
    rw [poisson,flow_mul,flow_constant,eq]
    linear_combination -B*four_quarters
  · unfold coneH coneF coneE
    rw [relation]
    linear_combination A*D*four_quarters

#print axioms antisym_gap_orientation
#print axioms classical_moment_cone
end AdS4CFT3.M2HiggsRankTwo

