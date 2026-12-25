import AdS4CFT3.FreundRubin

/-! # Actual electric four-form stress variation for external spin-two M2 modes

Keep the coordinate components of F₄=f ε fixed while perturbing the
external metric by h. The inverse metric varies by −η⁻¹hη⁻¹, so *three*
separate contractions vary in F_{μabc}F_ν^{abc}, plus a fourth in F².
We evaluate them using the same oriented Lorentzian Levi-Civita tensor
as the original eleven-dimensional Freund-Rubin solution. At zero trace
one finds δF²=0 but δRHS_{μν}=−f² h_{μν}/3, not zero. This distinction
is needed to identify the curvature shift in the graviton equation. -/
noncomputable section
namespace AdS4CFT3.D4FluxSpinTwoFluxVariation
open FreundRubin (I4 eps sign4 diag4)
abbrev Tensor:=I4→I4→ℝ
def s (i:I4):ℝ:=(sign4 i:ℝ)
def η (i j:I4):ℝ:=(diag4 i j:ℝ)
def trace (h:Tensor):ℝ:=∑i:I4,s i*h i i
def inverse (h:Tensor) (a b:I4):ℝ:= -s a*s b*h a b
/-- Coefficient of h_ab in the three varied inverse contractions of
F_{i xyz} F_j^{xyz}; the two untouched inverse metrics are diagonal. -/
def raised (i j a b:I4):ℤ:= -sign4 a*sign4 b*∑x:I4,∑y:I4,sign4 x*sign4 y*(
  eps i a x y*eps j b x y+eps i x a y*eps j x b y+eps i x y a*eps j x y b)
set_option maxRecDepth 8000 in
/-- Small universal frame certificate. Signs include exactly one timelike direction. -/
theorem four_contract : ∀i j a b:I4,raised i j a b=
    -6*((if a=j then (if b=i then 1 else 0) else 0)-(if b=a then sign4 a*diag4 i j else 0)) := by decide
theorem coefficient (i j a b:I4):(raised i j a b:ℝ)=
    -6*((if a=j then (if b=i then 1 else 0) else 0)-(if b=a then s a*η i j else 0)) := by
  rw [four_contract];by_cases A:a=j <;>by_cases B:b=i <;>by_cases C:b=a <;>simp [A,B,C,s,η]
def pairChange (f:ℝ) (h:Tensor) (i j:I4):ℝ:=f^2*∑a:I4,∑b:I4,h a b*(raised i j a b:ℝ)
theorem stress_pair (f:ℝ) (h:Tensor) (i j:I4):pairChange f h i j= -6*f^2*(h j i-trace h*η i j) := by
  simp only [pairChange,coefficient]
  have E (a b:I4):h a b*(-6*((if a=j then (if b=i then (1:ℝ) else 0) else 0)-(if b=a then s a*η i j else 0)))=
      -6*((if a=j then (if b=i then h a b else 0) else 0)-(if b=a then s a*h a b*η i j else 0)):=by
    split_ifs <;>ring
  simp_rw [E,←Finset.mul_sum,Finset.sum_sub_distrib]
  simp [Finset.sum_ite_irrel,←Finset.sum_mul,trace];ring
theorem signature (i:I4):(s i)^2=1:=by unfold s sign4;split_ifs <;>norm_num
theorem self (i:I4):η i i=s i:=by simp [s,η,diag4]
theorem off (i j:I4) (H:i≠j):η i j=0:=by simp [η,diag4,H]
def normChange (f:ℝ) (h:Tensor):ℝ:=
  (∑i:I4,∑j:I4,inverse h i j*(-6*f^2*η i j))+∑i:I4,s i*pairChange f h i i
theorem four_inverses (f:ℝ) (h:Tensor):normChange f h=24*f^2*trace h := by
  have E (i:I4):(∑j:I4,inverse h i j*(-6*f^2*η i j))=6*f^2*(s i*h i i):=by
    rw [Finset.sum_eq_single i]
    · rw [inverse,self];linear_combination 6*f^2*s i*h i i*signature i
    · intro j _ H;rw [off i j H.symm];ring
    · simp
  have F (i:I4):s i*pairChange f h i i= -6*f^2*(s i*h i i)+6*f^2*trace h:=by
    rw [stress_pair,self];linear_combination 6*f^2*trace h*signature i
  simp only [normChange,E,F,Finset.sum_add_distrib,←Finset.mul_sum,trace,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
def EinsteinChange (f:ℝ) (h:Tensor) (i j:I4):ℝ:=
    (pairChange f h i j-(h i j*(-24*f^2)+η i j*normChange f h)/12)/12
theorem external (f:ℝ) (h:Tensor) (H:∀i j,h i j=h j i) (i j:I4):
    EinsteinChange f h i j= -(f^2/3)*(h i j-trace h*η i j) := by
  rw [EinsteinChange,stress_pair,four_inverses,H j i];ring
theorem transverse_traceless (f:ℝ) (h:Tensor) (S:∀i j,h i j=h j i) (T:trace h=0):
    normChange f h=0 ∧∀i j,EinsteinChange f h i j= -(f^2/3)*h i j := by
  constructor
  · rw [four_inverses,T,mul_zero]
  · intro i j;rw [external _ _ S,T];ring
end AdS4CFT3.D4FluxSpinTwoFluxVariation
#print axioms AdS4CFT3.D4FluxSpinTwoFluxVariation.transverse_traceless
