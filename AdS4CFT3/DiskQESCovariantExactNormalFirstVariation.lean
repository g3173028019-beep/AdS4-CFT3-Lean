import AdS4CFT3.DiskQESCovariantTemporalDualMatrix

/-! # Exact finite covariant two-normal first variation of the AdS₄ disk

The full Lorentzian determinant varies with both normal-graph
derivative pairs and with the explicit spatial-height redshift.
The mixed minor contributes to both normal momenta. The
spatial-height Euler force contains an additional positive explicit
redshift derivative, absent in a purely static spatial variation.
This is the actual finite determinant/area differential on the
strictly spacelike (positive Gram) sector; no unproved integration
or coupled covariant regularity claim is made.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Covariant
open AnnularRT AnnularHRT

def spatialConjugateMomentumR (t h p q a b : ℝ):ℝ:=
  (ang t*p-redshift h*b*minor p q a b)/sqrt (determinant t h p q a b)

def spatialConjugateMomentumA (t h p q a b : ℝ):ℝ:=
  (q/ang t+redshift h*a*minor p q a b)/sqrt (determinant t h p q a b)

def explicitSpatialHeightForce (t h p q a b : ℝ):ℝ:=
  redshift h*temporalQuadratic t p q a b/sqrt (determinant t h p q a b)

def covariantNormalFirstVariationDensity (t h p q a b k r s u v : ℝ):ℝ:=
  (explicitSpatialHeightForce t h p q a b*k+
    spatialConjugateMomentumR t h p q a b*r+spatialConjugateMomentumA t h p q a b*s-
    redshift h*temporalMatrixRadial t p q a b*u/sqrt (determinant t h p q a b)-
    redshift h*temporalMatrixAngular t p q a b*v/sqrt (determinant t h p q a b))/t^2

theorem actual_covariant_redshift_hasDerivAt (h k : ℝ):
    HasDerivAt (fun l=>redshift (h+l*k)) (-2*k*redshift h) 0 := by
  have H:HasDerivAt (fun l:ℝ=>h+l*k) k 0:=by
    simpa only [one_mul] using ((hasDerivAt_id' 0).mul_const k).const_add h
  have B:HasDerivAt (fun l:ℝ=>exp (-(h+l*k))) (-k*exp (-h)) 0:=by
    convert H.neg.exp using 1 <;> simp <;> ring
  unfold redshift
  convert B.fun_pow 2 using 1 <;> ring

theorem actual_covariant_determinant_line_first_variation (t h p q a b k r s u v : ℝ):
    HasDerivAt (fun l=>determinant t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v))
      (2*(redshift h*temporalQuadratic t p q a b*k+
        (ang t*p-redshift h*b*minor p q a b)*r+
        (q/ang t+redshift h*a*minor p q a b)*s-
        redshift h*temporalMatrixRadial t p q a b*u-
        redshift h*temporalMatrixAngular t p q a b*v)) 0 := by
  have L (x y:ℝ):HasDerivAt (fun l:ℝ=>x+l*y) y 0:=by
    simpa only [one_mul] using ((hasDerivAt_id' 0).mul_const y).const_add x
  have P:=L p r
  have Q:=L q s
  have A:=L a u
  have B:=L b v
  have R:=actual_covariant_redshift_hasDerivAt h k
  have F:=((P.fun_pow 2).const_mul (ang t)).add ((Q.fun_pow 2).div_const (ang t))
  have G:=((A.fun_pow 2).const_mul (ang t)).add ((B.fun_pow 2).div_const (ang t))
  have M:HasDerivAt (fun l:ℝ=>minor (p+l*r) (q+l*s) (a+l*u) (b+l*v))
      (r*b+p*v-s*a-q*u) 0:=by
    unfold minor
    convert (P.fun_mul B).sub (Q.fun_mul A) using 1 <;> simp <;> ring
  have E:HasDerivAt
      (fun l:ℝ=>1+K t (p+l*r) (q+l*s)-redshift (h+l*k)*(K t (a+l*u) (b+l*v)+(minor (p+l*r) (q+l*s) (a+l*u) (b+l*v))^2))
      (ang t*(2*p*r)+2*q*s/ang t-((-2*k*redshift h)*(K t a b+(minor p q a b)^2)+
        redshift h*(ang t*(2*a*u)+2*b*v/ang t+2*minor p q a b*(r*b+p*v-s*a-q*u)))) 0:=by
    unfold K
    convert (F.const_add 1).sub (R.fun_mul (G.add (M.fun_pow 2))) using 1 <;> simp <;> ring
  have W:(fun l:ℝ=>1+K t (p+l*r) (q+l*s)-redshift (h+l*k)*(K t (a+l*u) (b+l*v)+(minor (p+l*r) (q+l*s) (a+l*u) (b+l*v))^2))=
    (fun l=>determinant t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v)):=by
      funext l;unfold determinant;ring
  rw [W] at E
  apply E.congr_deriv
  unfold temporalQuadratic temporalMatrixRadial temporalMatrixAngular temporal11 temporal12 temporal22 K minor
  ring

theorem actual_covariant_normal_line_area_variation {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p q a b k r s u v : ℝ) (D : 0<determinant t h p q a b):
    HasDerivAt (fun l=>temporalFixedSpatialAreaDensity t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v))
      (covariantNormalFirstVariationDensity t h p q a b k r s u v) 0 := by
  have E:=actual_covariant_determinant_line_first_variation t h p q a b k r s u v
  have N:determinant t (h+0*k) (p+0*r) (q+0*s) (a+0*u) (b+0*v)≠0:=by
    simpa only [zero_mul,add_zero] using D.ne'
  have Q:HasDerivAt (fun l=>sqrt (determinant t (h+l*k) (p+l*r) (q+l*s) (a+l*u) (b+l*v))/t^2) _ 0:=
    (E.sqrt N).div_const _
  apply Q.congr_deriv
  unfold covariantNormalFirstVariationDensity explicitSpatialHeightForce spatialConjugateMomentumR spatialConjugateMomentumA
  simp only [zero_mul,add_zero]
  have R:0<sqrt (determinant t h p q a b):=sqrt_pos.mpr D
  field_simp [R.ne',T.1.ne'] <;> ring

#print axioms actual_covariant_normal_line_area_variation
end AdS4CFT3.DiskQES.Covariant
