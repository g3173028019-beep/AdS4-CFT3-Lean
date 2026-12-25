import AdS4CFT3.DiskQESCovariantRadialSmallSpatialCoercivity

/-! # Actual weighted two-normal Jacobi Hessian at a radial Lorentzian jet

Represent the five real variation entries by (height,
physical weighted spatial radial/angular slopes, weighted
temporal radial/angular slopes). At the radial background,
both true redshift height terms and the surviving mixed
minor (p δb−a δq) remain. The normalized first half
determinant and polarized second half determinant give the
exact actual second variation with no perturbative truncation.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

abbrev ScaledNormalJet := Fin 5→ℝ

def radialScaledFirst (t h p a : ℝ) (x : ScaledNormalJet):ℝ:=
  sqrt (ang t)*p*x 1+redshift h*ang t*a^2/t*x 0-redshift h*sqrt (ang t)*a*x 3

def radialScaledSecondPair (t h p a : ℝ) (x y : ScaledNormalJet):ℝ:=
  x 1*y 1+x 2*y 2-redshift h*(x 3*y 3+x 4*y 4+
    ang t*(p*x 4-a*x 2)*(p*y 4-a*y 2))+
  2*redshift h*sqrt (ang t)*a/t*(x 0*y 3+y 0*x 3)-
  2*redshift h*ang t*a^2/t^2*x 0*y 0

def radialScaledHessianPair (t h p a : ℝ) (x y : ScaledNormalJet):ℝ:=
  (radialCovariantDet t h p a*radialScaledSecondPair t h p a x y-
    radialScaledFirst t h p a x*radialScaledFirst t h p a y)/(sqrt (radialCovariantDet t h p a))^3

def scaledPhysicalRadial (t z : ℝ):ℝ:=t*z/sqrt (ang t)
def scaledPhysicalAngular (t z : ℝ):ℝ:=t*sqrt (ang t)*z

theorem radial_scaled_first_half_exact {t : ℝ} (T:t∈Ioo (0:ℝ) 1) (h p a : ℝ) (x : ScaledNormalJet):
    covariantDetFirstHalf t h p 0 a 0 (x 0) (scaledPhysicalRadial t (x 1)) (scaledPhysicalAngular t (x 2))
      (scaledPhysicalRadial t (x 3)) (scaledPhysicalAngular t (x 4))=
      t*radialScaledFirst t h p a x := by
  have A:0<ang t:=ang_pos T
  let w:=sqrt (ang t)
  have W:0<w:=sqrt_pos.mpr A
  have EW:w^2=ang t:=sq_sqrt A.le
  unfold covariantDetFirstHalf temporalQuadratic normalTemporalMixFirst normalMinorFirst minor K
    scaledPhysicalRadial scaledPhysicalAngular radialScaledFirst
  simp only [zero_mul,mul_zero,sub_zero,zero_sub,zero_div,zero_pow (by decide : (2:ℕ)≠0),add_zero,zero_add]
  change ang t*p*(t*x 1/w)+redshift h*x 0*(ang t*a^2)-redshift h*(ang t*a*(t*x 3/w))=
    t*(w*p*x 1+redshift h*ang t*a^2/t*x 0-redshift h*w*a*x 3)
  rw [←EW]
  field_simp [T.1.ne',W.ne']
  <;> ring

theorem radial_scaled_second_half_exact {t : ℝ} (T:t∈Ioo (0:ℝ) 1) (h p a : ℝ) (x : ScaledNormalJet):
    covariantDetSecondHalf t h p 0 a 0 (x 0) (scaledPhysicalRadial t (x 1)) (scaledPhysicalAngular t (x 2))
      (scaledPhysicalRadial t (x 3)) (scaledPhysicalAngular t (x 4))=
      t^2*radialScaledSecondPair t h p a x x := by
  have A:0<ang t:=ang_pos T
  let w:=sqrt (ang t)
  have W:0<w:=sqrt_pos.mpr A
  have EW:w^2=ang t:=sq_sqrt A.le
  unfold covariantDetSecondHalf temporalQuadratic normalTemporalMixFirst normalTemporalMixSecondHalf
    normalMinorFirst normalMinorSecondHalf minor K scaledPhysicalRadial scaledPhysicalAngular radialScaledSecondPair
  simp only [zero_mul,mul_zero,sub_zero,zero_sub,zero_div,zero_pow (by decide : (2:ℕ)≠0),add_zero,zero_add]
  change ang t*(t*x 1/w)^2+(t*w*x 2)^2/ang t-
    redshift h*(2*(x 0)^2*(ang t*a^2)-4*x 0*(ang t*a*(t*x 3/w))+
      (ang t*(t*x 3/w)^2+(t*w*x 4)^2/ang t+(p*(t*w*x 4)-(t*w*x 2)*a)^2))=
    t^2*(x 1*x 1+x 2*x 2-redshift h*(x 3*x 3+x 4*x 4+ang t*(p*x 4-a*x 2)*(p*x 4-a*x 2))+
      2*redshift h*w*a/t*(x 0*x 3+x 0*x 3)-2*redshift h*ang t*a^2/t^2*x 0*x 0)
  rw [←EW]
  field_simp [T.1.ne',W.ne']
  <;> ring

theorem radial_scaled_hessian_exact {t : ℝ} (T:t∈Ioo (0:ℝ) 1) (h p a : ℝ) (x : ScaledNormalJet):
    covariantNormalSecondVariationDensity t h p 0 a 0 (x 0) (scaledPhysicalRadial t (x 1))
      (scaledPhysicalAngular t (x 2)) (scaledPhysicalRadial t (x 3)) (scaledPhysicalAngular t (x 4))=
      radialScaledHessianPair t h p a x x := by
  unfold covariantNormalSecondVariationDensity radialScaledHessianPair radialCovariantDet
  rw [radial_scaled_first_half_exact T,radial_scaled_second_half_exact T]
  by_cases D:sqrt (determinant t h p 0 a 0)=0
  · simp [D]
  field_simp [T.1.ne',D]
  <;> ring

theorem scaled_physical_weights_exact {t : ℝ} (T:t∈Ioo (0:ℝ) 1) (r s : ℝ):
    radialWeight t*(scaledPhysicalRadial t r)^2=r^2 ∧ angularWeight t*(scaledPhysicalAngular t s)^2=s^2 := by
  have A:0<ang t:=ang_pos T
  have W:0<sqrt (ang t):=sqrt_pos.mpr A
  constructor
  · unfold radialWeight scaledPhysicalRadial
    rw [div_pow,sq_sqrt A.le]
    field_simp [T.1.ne',A.ne']
  · unfold angularWeight scaledPhysicalAngular
    rw [mul_pow,mul_pow,sq_sqrt A.le]
    field_simp [T.1.ne',A.ne']

theorem radial_scaled_hessian_symmetric (t h p a : ℝ) (x y : ScaledNormalJet):
    radialScaledHessianPair t h p a x y=radialScaledHessianPair t h p a y x := by
  unfold radialScaledHessianPair radialScaledSecondPair radialScaledFirst
  ring

def scaledSpatialJet (x : ScaledNormalJet):ScaledNormalJet:=fun i=>if i.val<3 then x i else 0
def scaledTemporalJet (x : ScaledNormalJet):ScaledNormalJet:=fun i=>if i.val<3 then 0 else x i
def scaledTimeFlip (x : ScaledNormalJet):ScaledNormalJet:=fun i=>if i.val<3 then x i else -x i

theorem radial_scaled_time_flip_diagonal (t h p a : ℝ) (x : ScaledNormalJet):
    radialScaledHessianPair t h p a x (scaledTimeFlip x)=
      radialScaledHessianPair t h p a (scaledSpatialJet x) (scaledSpatialJet x)-
      radialScaledHessianPair t h p a (scaledTemporalJet x) (scaledTemporalJet x) := by
  unfold radialScaledHessianPair radialScaledSecondPair radialScaledFirst scaledSpatialJet scaledTemporalJet scaledTimeFlip
  norm_num
  ring

#print axioms radial_scaled_hessian_exact
#print axioms radial_scaled_time_flip_diagonal
end AdS4CFT3.DiskQES.Covariant
