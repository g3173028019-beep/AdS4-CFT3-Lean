import AdS4CFT3.AnnularRTContactSelection

/-!
# Near-contact law in measurable boundary distances

For unequal boundary disks the gap is g=d-r-R. The correct curvature
scale is the harmonic contact length 2rR/(r+R), not either individual
radius. The gap-weighted leading mutual information tends to exactly
the annular strip coefficient when the physical separation approaches
contact from outside. Equal radii reduce to the familiar √(g/r).
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def roundSeparation (r R w : ℝ) := sqrt ((r+R)^2+4*r*R*sinh w^2)
def contactLength (r R : ℝ) := 2*r*R/(r+R)
def edgeGap (r R w : ℝ) := roundSeparation r R w-(r+R)

theorem separation_matches_dictionary {r R d w : ℝ} (dp : 0≤d)
    (H : d^2=r^2+R^2+2*r*R*cosh (2*w)) : roundSeparation r R w=d := by
  have B : (r+R)^2+4*r*R*sinh w^2=d^2 := by
    rw [H,cosh_two_mul]
    linear_combination (norm:=ring_nf) -(2*r*R)*(cosh_sq_sub_sinh_sq w)
  rw [roundSeparation,B,sqrt_sq dp]

theorem round_separation_zero {r R : ℝ} (rp : 0<r) (Rp : 0<R) : roundSeparation r R 0=r+R := by
  simp [roundSeparation,sqrt_sq (add_pos rp Rp).le]

theorem real_gap_positive {r R w : ℝ} (rp : 0<r) (Rp : 0<R) (wp : 0<w) : 0<edgeGap r R w := by
  apply sub_pos.mpr; apply (lt_sqrt (add_pos rp Rp).le).mpr
  linarith only [mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<4) rp) Rp) (sq_pos_of_pos (sinh_pos_iff.mpr wp))]

theorem rationalized_edge_gap {r R w : ℝ} (rp : 0<r) (Rp : 0<R) :
    edgeGap r R w=4*r*R*sinh w^2/(roundSeparation r R w+(r+R)) := by
  have d : 0≤roundSeparation r R w := sqrt_nonneg _
  have N : roundSeparation r R w ^2=(r+R)^2+4*r*R*sinh w^2 := sq_sqrt (by positivity)
  rw [eq_div_iff (add_pos_of_nonneg_of_pos d (add_pos rp Rp)).ne']
  unfold edgeGap; nlinarith only [N]

theorem scaled_gap_factor {r R w : ℝ} (rp : 0<r) (Rp : 0<R) (wp : 0<w) :
    sqrt (edgeGap r R w/contactLength r R)=sinh w*sqrt (2*(r+R)/(roundSeparation r R w+(r+R))) := by
  have P := add_pos rp Rp
  have D := add_pos_of_nonneg_of_pos (show 0≤roundSeparation r R w from sqrt_nonneg _) P
  have K : 0<contactLength r R := div_pos (mul_pos (mul_pos (by norm_num) rp) Rp) P
  have F : 0≤2*(r+R)/(roundSeparation r R w+(r+R)) := (div_pos (mul_pos (by norm_num) P) D).le
  apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (sinh_pos_iff.mpr wp).le (sqrt_nonneg _))).mp
  rw [sq_sqrt (div_pos (real_gap_positive rp Rp wp) K).le,mul_pow,sq_sqrt F,rationalized_edge_gap rp Rp,contactLength]
  field_simp [rp.ne',Rp.ne',P.ne',D.ne']; ring

theorem edge_factor_asymptotic {r R : ℝ} (rp : 0<r) (Rp : 0<R) :
    Tendsto (fun w=>sqrt (edgeGap r R w/contactLength r R)/w) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have Rcont : Continuous (roundSeparation r R) := (continuous_const.add (continuous_const.mul (continuous_sinh.pow 2))).sqrt
  have B : 0<roundSeparation r R 0+(r+R) := by rw [round_separation_zero rp Rp]; positivity
  have K : ContinuousAt (fun w=>sqrt (2*(r+R)/(roundSeparation r R w+(r+R)))) 0 :=
    (continuousAt_const.div (Rcont.continuousAt.add continuousAt_const) B.ne').sqrt
  have K1 : sqrt (2*(r+R)/(roundSeparation r R 0+(r+R)))=1 := by
    rw [round_separation_zero rp Rp,←two_mul,div_self (mul_pos (by norm_num) (add_pos rp Rp)).ne',sqrt_one]
  have C : Tendsto (fun w=>sinh w/w) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h : HasDerivAt sinh 1 0 := by simpa using hasDerivAt_sinh (0:ℝ)
    apply (hasDerivAt_iff_tendsto_slope_left_right.mp h).2.congr; intro w; simp [slope_def_field]
  have Z := C.mul (K.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  change Tendsto _ _ (𝓝 (1*sqrt (2*(r+R)/(roundSeparation r R 0+(r+R))))) at Z
  rw [K1,mul_one] at Z
  apply Z.congr'; filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with w W
  rw [scaled_gap_factor rp Rp W]; ring

theorem physical_contact_law {r R : ℝ} (rp : 0<r) (Rp : 0<R) (L G : ℝ) :
    Tendsto (fun w=>sqrt (edgeGap r R w/contactLength r R)*diskMutual L G w) (𝓝[>] (0:ℝ))
      (𝓝 (rtScale L G*stripReferenceIntegral^2)) := by
  have K := (edge_factor_asymptotic rp Rp).mul (mutual_near_contact L G)
  rw [one_mul] at K
  apply K.congr'; filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with w W
  field_simp [(show 0<w from W).ne']

theorem equal_radius_contact {r : ℝ} (rp : 0<r) (L G : ℝ) :
    Tendsto (fun w=>sqrt (edgeGap r r w/r)*diskMutual L G w) (𝓝[>] (0:ℝ)) (𝓝 (rtScale L G*stripReferenceIntegral^2)) := by
  have K : contactLength r r=r := by unfold contactLength; rw [←two_mul,div_eq_iff (by positivity : 2*r≠0)]; ring
  simpa only [K] using physical_contact_law rp rp L G

theorem strip_reference_positive : 0<stripReferenceIntegral := by
  rw [←strip_constant_is_planar_integral]; unfold angularStripWidth
  have H : Continuous stripWidthMode := (continuous_sin.pow 2).div
    (continuous_const.add (continuous_sin.pow 2)).sqrt (fun s=>(sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne')
  apply intervalIntegral.integral_pos (by positivity) H.continuousOn
  · intro s _; exact div_nonneg (sq_nonneg _) (sqrt_nonneg _)
  · refine ⟨π/2,⟨by positivity,le_rfl⟩,?_⟩; unfold stripWidthMode; rw [sin_pi_div_two]; positivity

#print axioms physical_contact_law
#print axioms strip_reference_positive
end AdS4CFT3.AnnularRT
