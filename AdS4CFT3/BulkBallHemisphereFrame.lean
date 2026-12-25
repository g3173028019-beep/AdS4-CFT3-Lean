import AdS4CFT3.BulkBallCartesianFGFlux

/-!
# Oriented spherical frame and the physical hemispherical RT flux

The frame (n,eθ,eφ) is Euclidean orthonormal before the conformal
AdS rescaling. The derivative of the true two-dimensional induced
Gram selects the tangential trace of the arbitrary spatial tensor,
not its coordinate trace. This gives the same local hemispherical
term as the Cartesian off-center constraint current.
-/
noncomputable section
open Real
namespace AdS4CFT3.BulkBallGravity

abbrev Three := Fin 3→ℝ
def rad (θ φ : ℝ) : Three := ![sin θ*cos φ,sin θ*sin φ,cos θ]
def mer (θ φ : ℝ) : Three := ![cos θ*cos φ,cos θ*sin φ,-sin θ]
def az (φ : ℝ) : Three := ![-sin φ,cos φ,0]
def flatDot (u v : Three) := ∑i:Fin 3,u i*v i
def tran (a b c : ℝ) (u v : Three) := a*u 0*v 0+b*(u 0*v 1+u 1*v 0)+c*u 1*v 1
def location (a b r θ φ : ℝ) : Three := ![a+r*rad θ φ 0,b+r*rad θ φ 1,r*rad θ φ 2]

theorem projector (θ φ : ℝ) (i j : Fin 3) :
    rad θ φ i*rad θ φ j+mer θ φ i*mer θ φ j+az φ i*az φ j=(if i=j then (1:ℝ) else 0) := by
  have T : sin θ^2=1-cos θ^2 := by linarith only [sin_sq_add_cos_sq θ]
  have P : sin φ^2=1-cos φ^2 := by linarith only [sin_sq_add_cos_sq φ]
  fin_cases i <;> fin_cases j <;> norm_num [rad,mer,az] <;> ring_nf <;> simp only [T,P] <;> ring

theorem tangent_pair (θ φ : ℝ) : flatDot (mer θ φ) (mer θ φ)=1 ∧ flatDot (az φ) (az φ)=1 ∧ flatDot (mer θ φ) (az φ)=0 := by
  have T : sin θ^2=1-cos θ^2 := by linarith only [sin_sq_add_cos_sq θ]
  have P : sin φ^2=1-cos φ^2 := by linarith only [sin_sq_add_cos_sq φ]
  constructor <;> (try constructor) <;> simp [flatDot,mer,az,Fin.sum_univ_succ] <;> ring_nf <;> simp only [T,P] <;> ring

theorem tangent_trace (θ φ a b c : ℝ) :
    tran a b c (mer θ φ) (mer θ φ)+tran a b c (az φ) (az φ)=a+c-tran a b c (rad θ φ) (rad θ φ) := by
  have X:=projector θ φ 0 0; have Y:=projector θ φ 1 1; have W:=projector θ φ 0 1
  norm_num only [ite_true,ite_false,Fin.reduceEq] at X Y W
  unfold tran; linear_combination a*X+c*Y+2*b*W

def chartInner (η z a b c : ℝ) (u v : Three) := flatDot u v+η*z^3*tran a b c u v
def cutRoot (θ φ z a b c η : ℝ) :=
  sqrt (chartInner η z a b c (mer θ φ) (mer θ φ)*chartInner η z a b c (az φ) (az φ)-
    chartInner η z a b c (mer θ φ) (az φ)^2)
def capDensity (L R θ φ z a b c η : ℝ) := L^2*R^2*sin θ/z^2*cutRoot θ φ z a b c η

theorem cut_root_d (θ φ z a b c : ℝ) :
    HasDerivAt (cutRoot θ φ z a b c) (z^3*(a+c-tran a b c (rad θ φ) (rad θ φ))/2) 0 := by
  obtain ⟨U,V,W⟩:=tangent_pair θ φ
  have D (u v : Three) : HasDerivAt (fun η=>chartInner η z a b c u v) (z^3*tran a b c u v) 0 := by
    apply ((((hasDerivAt_id' (0:ℝ)).mul_const (z^3)).mul_const (tran a b c u v)).const_add (flatDot u v)).congr_deriv
    ring
  have H:=((D (mer θ φ) (mer θ φ)).fun_mul (D (az φ) (az φ))).fun_sub ((D (mer θ φ) (az φ)).fun_pow 2)
  have Q : chartInner 0 z a b c (mer θ φ) (mer θ φ)*chartInner 0 z a b c (az φ) (az φ)-
      chartInner 0 z a b c (mer θ φ) (az φ)^2=1 := by simp [chartInner,U,V,W]
  apply (H.sqrt (by rw [Q]; norm_num)).congr_deriv
  simp [chartInner,U,V,W]; rw [←tangent_trace]; ring

theorem cap_density_d (L R θ φ a b c : ℝ) {z : ℝ} (Z : 0<z) :
    HasDerivAt (capDensity L R θ φ z a b c)
      (L^2*R^2*sin θ*z*(a+c-tran a b c (rad θ φ) (rad θ φ))/2) 0 := by
  apply ((cut_root_d θ φ z a b c).const_mul (L^2*R^2*sin θ/z^2)).congr_deriv
  field_simp [Z.ne'] <;> ring

theorem unit_radial (θ φ : ℝ) : rad θ φ 0^2+rad θ φ 1^2+rad θ φ 2^2=1 := by
  have T : sin θ^2=1-cos θ^2 := by linarith only [sin_sq_add_cos_sq θ]
  have P : sin φ^2=1-cos φ^2 := by linarith only [sin_sq_add_cos_sq φ]
  simp [rad]; ring_nf; simp [T,P]; ring

theorem true_face_match {L G R : ℝ} (rp : 0<R) (gp : 0<G) (a b θ φ : ℝ) (A B C : Field) :
    let P:=location a b R θ φ
    let f:=![Xflux a b R B C (P 0) (P 1) (P 2),Yflux a b R A B (P 0) (P 1) (P 2),Zflux a b R A C (P 0) (P 1) (P 2)]
    L^2/(16*G*R)*(R^2*sin θ*flatDot (rad θ φ) f)=
    -(L^2*R^2*sin θ*(P 2)*(A (P 0) (P 1) (P 2)+C (P 0) (P 1) (P 2)-
       tran (A (P 0) (P 1) (P 2)) (B (P 0) (P 1) (P 2)) (C (P 0) (P 1) (P 2)) (rad θ φ) (rad θ φ))/(8*G)) := by
  dsimp only
  let P:=location a b R θ φ
  have x : P 0-a=R*rad θ φ 0 := by simp [P,location]
  have y : P 1-b=R*rad θ φ 1 := by simp [P,location]
  have z : P 2=R*rad θ φ 2 := rfl
  have unit:=unit_radial θ φ
  have S : (P 0-a)^2+(P 1-b)^2+(P 2)^2=R^2 := by rw [x,y,z]; linear_combination R^2*unit
  have F:=hemisphere_flux S A B C
  rw [x,y] at F
  let fx:=Xflux a b R B C (P 0) (P 1) (P 2)
  let fy:=Yflux a b R A B (P 0) (P 1) (P 2)
  let fz:=Zflux a b R A C (P 0) (P 1) (P 2)
  let aa:=A (P 0) (P 1) (P 2); let bb:=B (P 0) (P 1) (P 2); let cc:=C (P 0) (P 1) (P 2)
  let n:=rad θ φ
  let t:=aa+cc-tran aa bb cc n n
  change L^2/(16*G*R)*(R^2*sin θ*flatDot n ![fx,fy,fz])= -(L^2*R^2*sin θ*(P 2)*t/(8*G))
  have hh : R*flatDot n ![fx,fy,fz]=R*(-2*(P 2)*R*t) := by
    simp [flatDot,Fin.sum_univ_succ,t,tran]
    change R*n 0*fx+R*n 1*fy+(P 2)*fz=
      -2*(P 2)*(R^2*(aa+cc)-((R*n 0)^2*aa+2*(R*n 0)*(R*n 1)*bb+(R*n 1)^2*cc)) at F
    change P 2=R*n 2 at z
    linear_combination F-fz*z
  rw [(mul_right_inj' rp.ne').mp hh]
  field_simp [gp.ne',rp.ne'] <;> ring

#print axioms cap_density_d
#print axioms true_face_match
end AdS4CFT3.BulkBallGravity
