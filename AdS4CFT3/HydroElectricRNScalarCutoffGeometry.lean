import AdS4CFT3.HydroElectricRNScalarExpansionChart
/-!
# Actual first fundamental form and second fundamental form on expanding RN cutoffs

For the pullback metric 2dr dt−B dt²+S²d x², fixed-r surfaces remain
timelike when B>0. The normal covector is dr/√B. In particular K^t_t
contains a B_t term: treating these surfaces as static would leave a
spurious first-order scalar pressure at finite density.
-/
noncomputable section
set_option maxHeartbeats 420000
open Real Matrix
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Scalar
open AdS4CFT3.Graviton

def inverse (B S:ℝ):Matrix I I ℝ:=!![B,1,0,0;1,0,0,0;0,0,1/S^2,0;0,0,0,1/S^2]

theorem true_inverse {S:ℝ} (sn:S≠0) (B:ℝ):inverse B S*restMetric B S=1 := by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [inverse,restMetric,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_four] <;>
    field_simp [sn] <;> ring

def firstJet (Bt Br S St Sr:ℝ) (a i j:I):ℝ:=
    if i=1 ∧ j=1 then (if a=0 then -Br else if a=1 then -Bt else 0) else
    if (i=2 ∧ j=2) ∨ (i=3 ∧ j=3) then
        (if a=0 then 2*S*Sr else if a=1 then 2*S*St else 0) else 0

def connection (B Bt Br S St Sr:ℝ) (a i j:I):ℝ:=
    (∑k,inverse B S a k*(firstJet Bt Br S St Sr i k j+
      firstJet Bt Br S St Sr j k i-firstJet Bt Br S St Sr k i j))/2

def radialNorm (B S:ℝ):ℝ:=(inverse B S 0 0)/(Real.sqrt B)^2
theorem unit_normal {B:ℝ} (bp:0<B) (S:ℝ):radialNorm B S=1:=by
  unfold radialNorm;rw [Real.sq_sqrt bp.le];norm_num [inverse,bp.ne']

def kTime (B Bt Br S St Sr:ℝ):ℝ:=(-1/B)*(-connection B Bt Br S St Sr 0 1 1/Real.sqrt B)
def kSpace (B Bt Br S St Sr:ℝ):ℝ:=(1/S^2)*(-connection B Bt Br S St Sr 0 2 2/Real.sqrt B)
def timeRate (B Bt Br:ℝ):ℝ:=(Br-Bt/B)/(2*Real.sqrt B)
def spaceRate (B S St Sr:ℝ):ℝ:=(St+B*Sr)/(S*Real.sqrt B)

theorem cutoff_curvatures {B S:ℝ} (bp:0<B) (sp:0<S) (Bt Br St Sr:ℝ):
    kTime B Bt Br S St Sr=timeRate B Bt Br ∧
    kSpace B Bt Br S St Sr=spaceRate B S St Sr ∧
    connection B Bt Br S St Sr 0 3 3=connection B Bt Br S St Sr 0 2 2:=by
  have np:=(Real.sqrt_pos_of_pos bp).ne'
  constructor
  · norm_num [kTime,timeRate,connection,inverse,firstJet,Fin.sum_univ_four]
    field_simp [bp.ne',sp.ne',np] <;>ring
  constructor
  · norm_num [kSpace,spaceRate,connection,inverse,firstJet,Fin.sum_univ_four]
    field_simp [bp.ne',sp.ne',np] <;>ring
  · norm_num [connection,inverse,firstJet,Fin.sum_univ_four]

def lapseR (m n r:ℝ):ℝ:=2*r+m/r^2-n^2/(2*r^3)
def chargeScale (m n r:ℝ):ℝ:=3*m/r-n^2/r^2

theorem lapse_radial {r:ℝ} (rn:r≠0) (m n:ℝ):
    HasDerivAt (lapse m n) (lapseR m n r) r:=by
  have x:=hasDerivAt_id' r
  apply (((x.fun_pow 2).fun_sub ((hasDerivAt_const r m).fun_div x rn)).fun_add
    ((hasDerivAt_const r (n^2)).fun_div ((x.fun_pow 2).const_mul 4) (by positivity))).congr_deriv
  unfold lapseR;field_simp [rn] <;>ring

theorem lapse_temporal {r:ℝ} (rn:r≠0) (m n w t:ℝ):
    HasDerivAt (fun s=>black m n w s r)
      (w*chargeScale (mass m w t) (charge n w t) r) t := by
  obtain ⟨M,N,_⟩:=dilution m n 1 w t
  apply (((((M.div_const r).const_sub (r^2)).fun_add ((N.fun_pow 2).div_const (4*r^2)))).sub_const (2*w*r)).congr_deriv
  unfold chargeScale;field_simp [rn] <;>ring

theorem black_radial {r:ℝ} (rn:r≠0) (m n w t:ℝ):
    HasDerivAt (black m n w t) (lapseR (mass m w t) (charge n w t) r-2*w) r := by
  apply ((lapse_radial rn (mass m w t) (charge n w t)).fun_sub ((hasDerivAt_id' r).const_mul (2*w))).congr_deriv
  ring

theorem scaling_cancellation {r:ℝ} (rn:r≠0) (m n:ℝ):
    r*lapseR m n r-2*lapse m n r=chargeScale m n r := by
  unfold lapseR lapse chargeScale;field_simp [rn] <;>ring

/-- The radial derivatives in firstJet coincide with derivatives of the
complete matrix family, not only with extrinsic-curvature eigenvalues. -/
theorem metric_radial_jet {r:ℝ} (rp:0<r) (m n w t:ℝ) (i k:I):
    HasDerivAt (fun x=>restMetric (black m n w t x) (scale w t*x) i k)
      (firstJet (w*chargeScale (mass m w t) (charge n w t) r)
        (lapseR (mass m w t) (charge n w t) r-2*w) (scale w t*r)
        (w*scale w t*r) (scale w t) 0 i k) r:=by
  have T:=black_radial rp.ne' m n w t
  have negT:HasDerivAt (fun x:ℝ=> -black m n w t x) (2*w-lapseR (mass m w t) (charge n w t) r) r:=by
    apply T.neg.congr_deriv;ring
  have S:HasDerivAt (fun x:ℝ=>scale w t*x) (scale w t) r:=by simpa using (hasDerivAt_id' r).const_mul (scale w t)
  fin_cases i <;>fin_cases k <;>norm_num [restMetric,firstJet] <;>
    first | exact negT | exact T.neg | exact hasDerivAt_const _ _ | simpa [mul_assoc] using (S.fun_pow 2)

theorem metric_temporal_jet {r:ℝ} (rp:0<r) (m n w t:ℝ) (i k:I):
    HasDerivAt (fun s=>restMetric (black m n w s r) (scale w s*r) i k)
      (firstJet (w*chargeScale (mass m w t) (charge n w t) r)
        (lapseR (mass m w t) (charge n w t) r-2*w) (scale w t*r)
        (w*scale w t*r) (scale w t) 1 i k) t:=by
  have T:=lapse_temporal rp.ne' m n w t
  have S:HasDerivAt (fun x:ℝ=>scale w x*r) (w*scale w t*r) t:=(scale_d w t).mul_const r
  fin_cases i <;>fin_cases k <;>norm_num [restMetric,firstJet] <;>
    first | exact T.neg | simpa only [Pi.neg_apply,neg_sub] using T.neg | exact hasDerivAt_const _ _ | simpa [mul_assoc] using (S.fun_pow 2)

end AdS4CFT3.Planar.Hydro.FluidGravity.Scalar
