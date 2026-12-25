import AdS4CFT3.D4FluxFiniteSphereDilatation
import AdS4CFT3.D4FluxWardSphereParametrization

/-! # Actual spin-two conformal tensor on the compact dilation-Ward surface

Use the unit conformal vector built from both Cartesian source distances,
not an angular ansatz. Its traceless projector has two free indices. We
contract one with the oriented chart area and the other with the genuine
dilation generator x, and then integrate over the full sphere. Together
with the finite sphere radial integral this fixes the normalization of
the separated stress-tensor three-point function, including its sign. -/
noncomputable section
namespace AdS4CFT3.D4FluxDilatationStressGeometry
open D4FluxChargedScalarWardGeometry (V dot radius axis rel pos unit normalized along)
open D4FluxFiniteSphereDilatation (s squared reduced)
open D4FluxWardSphereParametrization (dφ du outward)
open scoped Matrix
open MeasureTheory Set
abbrev T:=Fin 3→Fin 3→ℝ
def vector (R:ℝ) (v w:V) (i:Fin 3):ℝ:=(radius v*radius w/R)*(v i/radius v^2-w i/radius w^2)
def e (R r u φ:ℝ) (i:Fin 3):ℝ:=((R+2*r*u)/s R r u)*unit u φ i+(-r/s R r u)*axis i
theorem chart (R r u φ:ℝ) (A:0<R) (B:0<r) (N:r≠R) (U:|u|≤1):
    vector R (pos r u φ) (rel R r u φ)=e R r u φ := by
  let y:=s R r u
  have G:=D4FluxChargedScalarWardGeometry.separated R r A B N u (abs_le.mp U).1
  have Y:y≠0:=(Real.sqrt_pos.mpr G).ne'
  have E:y^2=R^2+2*r*R*u+r^2:=Real.sq_sqrt G.le
  funext i;unfold vector;rw [D4FluxChargedScalarWardGeometry.first_radius r B.le u φ U,
    D4FluxChargedScalarWardGeometry.second_radius R r u φ U]
  change (r*y/R)*(r*unit u φ i/r^2-(r*unit u φ i+R*axis i)/y^2)=_
  calc
    _=((y^2-r^2)/(R*y))*unit u φ i+(-r/y)*axis i:=by field_simp [A.ne',B.ne',Y];ring
    _=e R r u φ i:=by change _=((R+2*r*u)/y)*unit u φ i+(-r/y)*axis i;rw [E];field_simp [A.ne',Y];ring
theorem swap (v w:V):dot v w=dot w v:=by simp [dot,mul_comm]
theorem radial (R r u φ:ℝ) (U:|u|≤1):dot (unit u φ) (e R r u φ)=(R+r*u)/s R r u := by
  unfold e;rw [D4FluxChargedScalarWardGeometry.linear₂,normalized U,along];change _+_*u=_;ring
theorem axis_component (R r u φ:ℝ):dot axis (e R r u φ)=((R+2*r*u)*u-r)/s R r u := by
  unfold e;rw [D4FluxChargedScalarWardGeometry.linear₂,swap axis (unit u φ),along,D4FluxChargedScalarWardGeometry.axis_unit]
  change _*u+_*1=_;ring
theorem unit_vector (R r u φ:ℝ) (A:0<R) (B:0<r) (N:r≠R) (U:|u|≤1):dot (e R r u φ) (e R r u φ)=1 := by
  have G:=D4FluxChargedScalarWardGeometry.separated R r A B N u (abs_le.mp U).1
  have Y:s R r u≠0:=(Real.sqrt_pos.mpr G).ne'
  have E:(s R r u)^2=R^2+2*r*R*u+r^2:=Real.sq_sqrt G.le
  conv_lhs=>lhs;unfold e
  rw [D4FluxChargedScalarWardGeometry.linear₁,radial _ _ _ _ U,axis_component]
  field_simp [Y];linear_combination -E
def projector (w:V) (i j:Fin 3):ℝ:=w i*w j-(if i=j then 1/3 else 0)
theorem traceless (w:V) (H:dot w w=1):(∑i:Fin 3,projector w i i)=0 := by
  unfold dot at H;simp [projector,Finset.sum_sub_distrib,H] <;>norm_num
def bilinear (T:T) (v w:V):ℝ:=∑i:Fin 3,∑j:Fin 3,v i*w j*T i j
theorem sandwich (v w:V):bilinear (projector w) v v=(dot v w)^2-dot v v/3 := by
  have E (i j:Fin 3):v i*v j*(projector w i j)=(v i*w i)*(v j*w j)-(if j=i then v i*v j/3 else 0):=by
    by_cases H:i=j
    · subst j;simp [projector] <;>ring
    · simp [projector,H,Ne.symm H] <;>ring
  simp only [bilinear,E,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,if_true,←Finset.sum_mul,←Finset.sum_div,dot,pow_two]
def tensor (R:ℝ) (v w:V) (i j:Fin 3):ℝ:=projector (vector R v w) i j/(radius v^3*radius w^3)
def integrand (R r φ u:ℝ):ℝ:=bilinear (tensor R (pos r u φ) (rel R r u φ)) (dφ r u φ ⨯₃ du r u φ) (pos r u φ)
theorem actual (R r u φ:ℝ) (A:0<R) (B:0<r) (N:r≠R) (U:|u|<1):integrand R r φ u=reduced R r u := by
  have Y:s R r u≠0:=(Real.sqrt_pos.mpr (D4FluxChargedScalarWardGeometry.separated R r A B N u (abs_lt.mp U).1.le)).ne'
  have E:integrand R r φ u=bilinear (projector (e R r u φ)) (unit u φ) (unit u φ)/(s R r u)^3:=by
    rw [integrand,outward r u φ U];simp only [bilinear,tensor,chart R r u φ A B N U.le,
      D4FluxChargedScalarWardGeometry.first_radius r B.le u φ U.le,D4FluxChargedScalarWardGeometry.second_radius R r u φ U.le,
      Finset.sum_div]
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
    change _*(r*unit u φ j)*(_/(r^3*(s R r u)^3))=_;field_simp [B.ne',Y] <;>ring
  rw [E,sandwich,radial _ _ _ _ U.le,normalized U.le,reduced];field_simp [Y] <;>ring
def integrated (R r:ℝ):ℝ:=∫φ in 0..2*Real.pi,∫u in (-1:ℝ)..1,integrand R r φ u
theorem measurement (R r:ℝ) (A:0<R) (B:0<r) (N:r≠R):integrated R r=D4FluxFiniteSphereDilatation.flux R r := by
  have E (φ:ℝ):(∫u in (-1:ℝ)..1,integrand R r φ u)=∫u in (-1:ℝ)..1,reduced R r u:=by
    apply intervalIntegral.integral_congr_uIoo;intro u U;rw [uIoo_of_le (by norm_num : (-1:ℝ)≤1)] at U
    exact actual R r u φ A B N (abs_lt.mpr U)
  simp_rw [integrated,E];simp [D4FluxFiniteSphereDilatation.flux,intervalIntegral.integral_const]
theorem dictionary (R r Δ c C:ℝ) (P:0<r) (L:r<R):
    D4FluxFiniteSphereDilatation.amplitude R Δ c*integrated R r= -Δ*D4FluxFiniteSphereCurrentWard.twoPoint R Δ C
    ↔c= -3*Δ*C/(8*Real.pi) := by
  rw [measurement R r (P.trans L) P L.ne];exact D4FluxFiniteSphereDilatation.coefficient _ _ _ _ _ P L
end AdS4CFT3.D4FluxDilatationStressGeometry
#print axioms AdS4CFT3.D4FluxDilatationStressGeometry.dictionary
