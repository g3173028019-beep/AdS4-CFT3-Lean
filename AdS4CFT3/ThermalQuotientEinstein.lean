import AdS4CFT3.RenyiCurvature

/-! Two independent scalar-gravity constraints from the actual
four-dimensional coordinate Ricci contraction. The hyperbolic angular
geometry, including its nonzero curvature, is reused from the replica
saddle. The lapse is independent of the mass profile, not set to unity. -/
namespace AdS4CFT3.Scalar.Thermal
open Real AdS4CFT3.Graviton
noncomputable section

/-- Coordinates (areal radius r, Euclidean time, hyperbolic v,u);
H=e^(2u). A,A₁,A₂ are the lapse/time metric jet; F,P,B the blackening jet. -/
def qGravityGrid (r f p b a a₁ a₂ h:ℝ)(i:I):Grid:=
  if i=1 then ⟨a,a₁,0,a₂,0,0,0⟩ else Renyi.grid r f p b h i
def qMixedRic (G:I→Grid)(i:I):ℝ:=ricci G i i/(G i).v
def qBaseRic (f p a a₁ a₂:ℝ):ℝ:= -f*a₂/(2*a)+f*a₁^2/(4*a^2)-p*a₁/(4*a)
set_option maxHeartbeats 800000 in
theorem independent_ricci (r f p b a a₁ a₂ h:ℝ)(R:r≠0)(F:f≠0)(A:a≠0)(H:h≠0):
    let G:=qGravityGrid r f p b a a₁ a₂ h
    qMixedRic G 0=qBaseRic f p a a₁ a₂-p/r ∧
    qMixedRic G 1=qBaseRic f p a a₁ a₂-f*a₁/(a*r) ∧
    qMixedRic G 2=(-1-f-r*(p/2+f*a₁/(2*a)))/r^2:=by
  dsimp only;refine ⟨?_,?_,?_⟩ <;> norm_num[qMixedRic,ricci,Fin.sum_univ_four,dGamma,gamma,dnum,num,qGravityGrid,Renyi.grid,Graviton.d,dd,qBaseRic] <;> field_simp[R,F,A,H] <;> ring
def qBlack (r m:ℝ):ℝ:=r^2-1-2*m/r
def qBlackD (r m m₁:ℝ):ℝ:=2*r-2*m₁/r+2*m/r^2
lemma qBlack_jet {m:ℝ→ℝ}{r m₁:ℝ}(R:r≠0)(M:HasDerivAt m m₁ r):
    HasDerivAt (fun x=>qBlack x (m x)) (qBlackD r (m r) m₁) r:=by
  apply ((((hasDerivAt_id r).pow 2).sub_const 1).sub ((M.const_mul 2).div (hasDerivAt_id r) R)).congr_deriv
  unfold qBlackD;dsimp;field_simp[R];ring
lemma qBlack_time_jet {f χ:ℝ→ℝ}{r p c:ℝ}(F:HasDerivAt f p r)(C:HasDerivAt χ c r):
    HasDerivAt (fun x=>Real.exp (-2*χ x)*f x) (Real.exp (-2*χ r)*(p-2*f r*c)) r:=by
  apply (((C.const_mul (-2)).exp).fun_mul F).congr_deriv;ring
/-- 8πG=2γ; V is the scalar potential including its mass. These are the
angular trace-reversed Einstein equation and the difference of the radial
and temporal Einstein equations; no lapse or potential sign is supplied by
a special solution. The independent rr/tt second derivatives cancel. -/
theorem scalar_einstein_constraints (r m m₁ χ c b a₂ h z V γ:ℝ)(R:r≠0)(F:qBlack r m≠0)(H:h≠0):
    let f:=qBlack r m
    let p:=qBlackD r m m₁
    let e:=Real.exp (-2*χ)
    let G:=qGravityGrid r f p b (e*f) (e*(p-2*f*c)) a₂ h
    ((qMixedRic G 0-qMixedRic G 1=2*γ*f*z^2 ∧ qMixedRic G 2= -3+2*γ*V) ↔
    (m₁=γ*r^2*(f*z^2/2+V) ∧ c= -γ*r*z^2)):=by
  dsimp only;let f:=qBlack r m;let p:=qBlackD r m m₁;let e:=Real.exp (-2*χ)
  have E:e≠0:=Real.exp_ne_zero _;have fN:f≠0:=F
  obtain ⟨L,M,N⟩:=independent_ricci r f p b (e*f) (e*(p-2*f*c)) a₂ h R F (mul_ne_zero E F) H
  rw[L,M,N]
  have D:qBaseRic f p (e*f) (e*(p-2*f*c)) a₂-p/r-(qBaseRic f p (e*f) (e*(p-2*f*c)) a₂-f*(e*(p-2*f*c))/(e*f*r))= -2*f*c/r:=by field_simp[R,fN,E] <;> ring
  have X:(-1-f-r*(p/2+f*(e*(p-2*f*c))/(2*(e*f))))/r^2= -3+2*m₁/r^2+f*c/r:=by
    have Z:f*(e*(p-2*f*c))/(2*(e*f))=(p-2*f*c)/2:=by field_simp[E,fN] <;> ring
    rw[Z];unfold f p qBlack qBlackD;field_simp[R] <;> ring
  rw[D,X];constructor
  · rintro ⟨P,Vh⟩;have C:c= -γ*r*z^2:=by field_simp[R] at P;apply mul_left_cancel₀ fN;change -(f*c)=r*γ*f*z^2 at P;linear_combination -P
    refine ⟨?_,C⟩;rw[C] at Vh;field_simp[R] at Vh;linear_combination (1/2:ℝ)*Vh
  · rintro ⟨M1,C⟩;rw[C];constructor
    · field_simp[R];ring
    · rw[M1];field_simp[R];ring
#print axioms scalar_einstein_constraints
end
end AdS4CFT3.Scalar.Thermal
