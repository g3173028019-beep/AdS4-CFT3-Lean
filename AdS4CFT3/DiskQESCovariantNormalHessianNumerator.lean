import AdS4CFT3.DiskQESCovariantCompactVariationAnalysis

/-! # Exact nonlinear two-normal Hessian numerator

The true finite Lorentzian determinant contains both the
redshifted temporal quadratic and the mixed spatial/temporal
minor. A simultaneous two-normal line has an exact quadratic
minor with a genuinely nonzero mixed second jet. This
derivation keeps that mixed second jet and the two explicit
height-redshift derivatives, yielding the first numerator
and its actual derivative. It is the needed precursor to a
true covariant spatial/time second variation.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

def normalMinorFirst (p q a b r s u v : ℝ):ℝ:=r*b+p*v-s*a-q*u
def normalMinorSecondHalf (r s u v : ℝ):ℝ:=r*v-s*u
def normalTemporalMixFirst (t p q a b r s u v : ℝ):ℝ:=
  ang t*a*u+b*v/ang t+minor p q a b*normalMinorFirst p q a b r s u v
def normalTemporalMixSecondHalf (t p q a b r s u v : ℝ):ℝ:=
  K t u v+(normalMinorFirst p q a b r s u v)^2+2*minor p q a b*normalMinorSecondHalf r s u v

def covariantDetFirstHalf (t h p q a b k r s u v : ℝ):ℝ:=
  ang t*p*r+q*s/ang t+redshift h*k*temporalQuadratic t p q a b-
    redshift h*normalTemporalMixFirst t p q a b r s u v

def covariantDetSecondHalf (t h p q a b k r s u v : ℝ):ℝ:=
  K t r s-redshift h*(2*k^2*temporalQuadratic t p q a b-
    4*k*normalTemporalMixFirst t p q a b r s u v+
    normalTemporalMixSecondHalf t p q a b r s u v)

theorem covariant_normal_minor_line_exact (p q a b r s u v l : ℝ):
    minor (p+l*r) (q+l*s) (a+l*u) (b+l*v)=
      minor p q a b+l*normalMinorFirst p q a b r s u v+l^2*normalMinorSecondHalf r s u v := by
  unfold minor normalMinorFirst normalMinorSecondHalf
  ring

theorem covariant_normal_minor_first_line_exact (p q a b r s u v l : ℝ):
    normalMinorFirst (p+l*r) (q+l*s) (a+l*u) (b+l*v) r s u v=
      normalMinorFirst p q a b r s u v+2*l*normalMinorSecondHalf r s u v := by
  unfold normalMinorFirst normalMinorSecondHalf
  ring

theorem covariant_normal_temporal_quadratic_line_first (t p q a b r s u v : ℝ):
    HasDerivAt
      (fun l=>temporalQuadratic t (p+l*r) (q+l*s) (a+l*u) (b+l*v))
      (2*normalTemporalMixFirst t p q a b r s u v) 0 := by
  have L (x y:ℝ):HasDerivAt (fun l:ℝ=>x+l*y) y 0:=by
    simpa only [one_mul] using ((hasDerivAt_id' 0).mul_const y).const_add x
  have A:=L a u
  have B:=L b v
  have M:HasDerivAt (fun l=>minor (p+l*r) (q+l*s) (a+l*u) (b+l*v)) (normalMinorFirst p q a b r s u v) 0:=by
    simp_rw [covariant_normal_minor_line_exact]
    have Q:HasDerivAt (fun l:ℝ=>l^2) 0 0:=by simpa using (hasDerivAt_id' (0:ℝ)).fun_pow 2
    convert ((((hasDerivAt_id' (0:ℝ)).mul_const (normalMinorFirst p q a b r s u v)).const_add (minor p q a b)).fun_add
      (Q.mul_const (normalMinorSecondHalf r s u v))) using 1 <;> simp
  unfold temporalQuadratic K normalTemporalMixFirst
  convert (((A.fun_pow 2).const_mul (ang t)).fun_add ((B.fun_pow 2).div_const (ang t))).fun_add (M.fun_pow 2) using 1
  simp
  ring

theorem covariant_normal_temporal_mix_line_first (t p q a b r s u v : ℝ):
    HasDerivAt
      (fun l=>normalTemporalMixFirst t (p+l*r) (q+l*s) (a+l*u) (b+l*v) r s u v)
      (normalTemporalMixSecondHalf t p q a b r s u v) 0 := by
  have L (x y:ℝ):HasDerivAt (fun l:ℝ=>x+l*y) y 0:=by
    simpa only [one_mul] using ((hasDerivAt_id' 0).mul_const y).const_add x
  have A:=L a u
  have B:=L b v
  have M:HasDerivAt (fun l=>minor (p+l*r) (q+l*s) (a+l*u) (b+l*v)) (normalMinorFirst p q a b r s u v) 0:=by
    simp_rw [covariant_normal_minor_line_exact]
    have Q:HasDerivAt (fun l:ℝ=>l^2) 0 0:=by simpa using (hasDerivAt_id' (0:ℝ)).fun_pow 2
    convert ((((hasDerivAt_id' (0:ℝ)).mul_const (normalMinorFirst p q a b r s u v)).const_add (minor p q a b)).fun_add
      (Q.mul_const (normalMinorSecondHalf r s u v))) using 1 <;> simp
  have N:HasDerivAt (fun l=>normalMinorFirst (p+l*r) (q+l*s) (a+l*u) (b+l*v) r s u v)
      (2*normalMinorSecondHalf r s u v) 0:=by
    simp_rw [covariant_normal_minor_first_line_exact]
    have E:(fun l=>normalMinorFirst p q a b r s u v+2*l*normalMinorSecondHalf r s u v)=
      (fun l=>normalMinorFirst p q a b r s u v+l*(2*normalMinorSecondHalf r s u v)):=by funext l;ring
    rw [E]
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (2*normalMinorSecondHalf r s u v)).const_add
      (normalMinorFirst p q a b r s u v)
  unfold normalTemporalMixFirst normalTemporalMixSecondHalf K
  convert (((A.const_mul (ang t)).mul_const u).fun_add ((B.mul_const v).div_const (ang t))).fun_add (M.fun_mul N) using 1
  simp
  ring

theorem covariant_normal_det_first_half_eq (t h p q a b k r s u v : ℝ):
    covariantDetFirstHalf t h p q a b k r s u v=
      redshift h*temporalQuadratic t p q a b*k+
        (ang t*p-redshift h*b*minor p q a b)*r+(q/ang t+redshift h*a*minor p q a b)*s-
          redshift h*temporalMatrixRadial t p q a b*u-redshift h*temporalMatrixAngular t p q a b*v := by
  unfold covariantDetFirstHalf normalTemporalMixFirst normalMinorFirst temporalMatrixRadial temporalMatrixAngular temporal11 temporal12 temporal22 minor
  ring

theorem covariant_normal_det_first_half_hasDerivAt (t h p q a b k r s u v : ℝ):
    HasDerivAt (fun l=>covariantDetFirstHalf t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v) k r s u v)
      (covariantDetSecondHalf t h p q a b k r s u v) 0 := by
  have L (x y:ℝ):HasDerivAt (fun l:ℝ=>x+l*y) y 0:=by
    simpa only [one_mul] using ((hasDerivAt_id' 0).mul_const y).const_add x
  have P:=L p r
  have Q:=L q s
  have R:=actual_covariant_redshift_hasDerivAt h k
  have A:=covariant_normal_temporal_quadratic_line_first t p q a b r s u v
  have B:=covariant_normal_temporal_mix_line_first t p q a b r s u v
  unfold covariantDetFirstHalf covariantDetSecondHalf K
  convert ((((P.const_mul (ang t)).mul_const r).fun_add ((Q.mul_const s).div_const (ang t))).fun_add
    ((R.mul_const k).fun_mul A)).fun_sub (R.fun_mul B) using 1
  simp
  ring

#print axioms covariant_normal_det_first_half_hasDerivAt
end AdS4CFT3.DiskQES.Covariant
