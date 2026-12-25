import AdS4CFT3.DiskQESCovariantCoupledNormalEuler
import AdS4CFT3.DiskQESCovariantRegularSpatialMomentum

/-! # Exact finite coupled radial normal current inversion

In the rotationally invariant sector the mixed minor
vanishes but the temporal redshift is nontrivial. The two
physical radial momenta J_s,J_τ(loss) determine the two
radial slopes explicitly. Their true determinant has the
Lorentzian inverse gap
G=1−t⁴/ang(t)(J_s²−J_τ²/α), D=1/G.
The resulting spatial current constraint is shifted by the
temporal current; the time momentum has no independent
upper bound. The inversion is exact on the strict positive
gap, and introduces no artificial condition that the two
separate momenta obey the same static bound.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def radialCovariantDet (t h p a : ℝ):ℝ:=determinant t h p 0 a 0
def radialCovariantSpatialCurrent (t h p a : ℝ):ℝ:=
  ang t*p/(t^2*sqrt (radialCovariantDet t h p a))
def radialCovariantTemporalCurrent (t h p a : ℝ):ℝ:=
  redshift h*ang t*a/(t^2*sqrt (radialCovariantDet t h p a))
def radialCovariantHeightSource (t h p a : ℝ):ℝ:=
  redshift h*ang t*a^2/(t^2*sqrt (radialCovariantDet t h p a))
def radialCovariantInverseGap (t h j k : ℝ):ℝ:=
  1-t^4/ang t*(j^2-k^2/redshift h)
def radialCovariantInverseSpatial (t h j k : ℝ):ℝ:=
  (t^2*j/ang t)/sqrt (radialCovariantInverseGap t h j k)
def radialCovariantInverseTemporal (t h j k : ℝ):ℝ:=
  (t^2*k/(redshift h*ang t))/sqrt (radialCovariantInverseGap t h j k)

theorem radial_covariant_det_formula (t h p a : ℝ):
    radialCovariantDet t h p a=1+ang t*p^2-redshift h*ang t*a^2 := by
  unfold radialCovariantDet determinant K minor
  simp
  <;> ring

theorem radial_covariant_height_source_current (t h p a : ℝ):
    radialCovariantHeightSource t h p a=a*radialCovariantTemporalCurrent t h p a := by
  unfold radialCovariantHeightSource radialCovariantTemporalCurrent
  ring

theorem radial_covariant_inverse_gap_of_slopes {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p a : ℝ) (D : 0<radialCovariantDet t h p a):
    radialCovariantInverseGap t h (radialCovariantSpatialCurrent t h p a) (radialCovariantTemporalCurrent t h p a)=
      1/radialCovariantDet t h p a := by
  have A:0<ang t:=ang_pos T
  have α:0<redshift h:=by unfold redshift;positivity
  let d:=radialCovariantDet t h p a
  have D0:sqrt d≠0:=(sqrt_pos.mpr D).ne'
  unfold radialCovariantInverseGap radialCovariantSpatialCurrent radialCovariantTemporalCurrent
  change 1-t^4/ang t*((ang t*p/(t^2*sqrt d))^2-
    (redshift h*ang t*a/(t^2*sqrt d))^2/redshift h)=1/d
  field_simp [T.1.ne',A.ne',α.ne',D.ne',D0]
  rw [sq_sqrt D.le]
  have E: d=1+ang t*p^2-redshift h*ang t*a^2:=radial_covariant_det_formula t h p a
  change d-ang t*(p^2-redshift h*a^2)=d/d
  rw [div_self D.ne']
  nlinarith only [E]

theorem radial_covariant_inverse_det_exact {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h j k : ℝ) (G : 0<radialCovariantInverseGap t h j k):
    radialCovariantDet t h (radialCovariantInverseSpatial t h j k) (radialCovariantInverseTemporal t h j k)=
      1/radialCovariantInverseGap t h j k := by
  have A:0<ang t:=ang_pos T
  have α:0<redshift h:=by unfold redshift;positivity
  let g:=radialCovariantInverseGap t h j k
  have GG:0<g:=G
  have G0:sqrt g≠0:=(sqrt_pos.mpr GG).ne'
  rw [radial_covariant_det_formula]
  unfold radialCovariantInverseSpatial radialCovariantInverseTemporal
  change 1+ang t*(t^2*j/ang t/sqrt g)^2-redshift h*ang t*(t^2*k/(redshift h*ang t)/sqrt g)^2=1/g
  calc
    _ = 1+(t^4/ang t*(j^2-k^2/redshift h))/g := by
      simp only [div_pow,sq_sqrt GG.le]
      field_simp [A.ne',α.ne',GG.ne']
      <;> ring
    _ = 1/g := by
      have E:t^4/ang t*(j^2-k^2/redshift h)=1-g:=by
        unfold g radialCovariantInverseGap
        ring
      rw [E]
      field_simp [GG.ne']
      <;> ring

theorem radial_covariant_inverse_currents_exact {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h j k : ℝ) (G : 0<radialCovariantInverseGap t h j k):
    radialCovariantSpatialCurrent t h (radialCovariantInverseSpatial t h j k) (radialCovariantInverseTemporal t h j k)=j ∧
    radialCovariantTemporalCurrent t h (radialCovariantInverseSpatial t h j k) (radialCovariantInverseTemporal t h j k)=k := by
  have A:0<ang t:=ang_pos T
  have α:0<redshift h:=by unfold redshift;positivity
  let g:=radialCovariantInverseGap t h j k
  have E:radialCovariantDet t h (radialCovariantInverseSpatial t h j k) (radialCovariantInverseTemporal t h j k)=1/g:=
    radial_covariant_inverse_det_exact T h j k G
  have G0:sqrt g≠0:=(sqrt_pos.mpr G).ne'
  have E0:sqrt (1/g)=1/sqrt g:=by rw [one_div,sqrt_inv,one_div]
  constructor
  · unfold radialCovariantSpatialCurrent
    rw [E,E0]
    unfold radialCovariantInverseSpatial
    change ang t*(t^2*j/ang t/sqrt g)/(t^2*(1/sqrt g))=j
    field_simp [A.ne',T.1.ne',G0]
  · unfold radialCovariantTemporalCurrent
    rw [E,E0]
    unfold radialCovariantInverseTemporal
    change redshift h*ang t*(t^2*k/(redshift h*ang t)/sqrt g)/(t^2*(1/sqrt g))=k
    field_simp [α.ne',A.ne',T.1.ne',G0]
    <;> ring

theorem radial_covariant_inverse_gap_pos_of_slopes {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p a : ℝ) (D : 0<radialCovariantDet t h p a):
    0<radialCovariantInverseGap t h (radialCovariantSpatialCurrent t h p a) (radialCovariantTemporalCurrent t h p a) := by
  rw [radial_covariant_inverse_gap_of_slopes T h p a D]
  exact div_pos one_pos D

theorem radial_covariant_inverse_slopes_exact {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (h p a : ℝ) (D : 0<radialCovariantDet t h p a):
    radialCovariantInverseSpatial t h (radialCovariantSpatialCurrent t h p a) (radialCovariantTemporalCurrent t h p a)=p ∧
    radialCovariantInverseTemporal t h (radialCovariantSpatialCurrent t h p a) (radialCovariantTemporalCurrent t h p a)=a := by
  have A:0<ang t:=ang_pos T
  have α:0<redshift h:=by unfold redshift;positivity
  have E:=radial_covariant_inverse_gap_of_slopes T h p a D
  let d:=radialCovariantDet t h p a
  have Dn:sqrt d≠0:=(sqrt_pos.mpr D).ne'
  have E0:sqrt (1/d)=1/sqrt d:=by rw [one_div,sqrt_inv,one_div]
  constructor
  · unfold radialCovariantInverseSpatial
    rw [E]
    change t^2*radialCovariantSpatialCurrent t h p a/ang t/sqrt (1/d)=p
    rw [E0]
    unfold radialCovariantSpatialCurrent
    change t^2*(ang t*p/(t^2*sqrt d))/ang t/(1/sqrt d)=p
    field_simp [A.ne',T.1.ne',Dn]
  · unfold radialCovariantInverseTemporal
    rw [E]
    change t^2*radialCovariantTemporalCurrent t h p a/(redshift h*ang t)/sqrt (1/d)=a
    rw [E0]
    unfold radialCovariantTemporalCurrent
    change t^2*(redshift h*ang t*a/(t^2*sqrt d))/(redshift h*ang t)/(1/sqrt d)=a
    field_simp [A.ne',α.ne',T.1.ne',Dn]
    <;> ring

#print axioms radial_covariant_inverse_currents_exact
#print axioms radial_covariant_inverse_slopes_exact
end AdS4CFT3.DiskQES.Covariant
