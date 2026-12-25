import AdS4CFT3.BulkScalarPacketRay

/-!
# Spatially complete scalar modular energy of a boundary disk

For all planar centers and positive radii we integrate under the actual
spherical cap, over Cartesian x,y and positive depth. The circumscribed
square merely supplies a compact parameter domain: cap height zero
gives exactly zero on points outside the disk. First remove a common
absolute cutoff, with a single limit of the *integrated* stress.
Above the BF threshold the canonical matter energy is positive. On
the no-log BF branch there is a specific nonzero UV improvement.
-/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology Interval
namespace AdS4CFT3.ScalarPacket

def span (a b R : ℝ) : Set Plane := Icc (a-R,b-R) (a+R,b+R)
def normalization (L R : ℝ) := π*L^2/(2*R)
def regulatedCurrent (U : CauchyData) (L R d a b ε : ℝ) :=
  ∫q in span a b R,∫z in bottom ε (capHeight a b R q)..capHeight a b R q,actualCurrent U L R d a b q z
def squareEnergy (U : CauchyData) (L R d a b : ℝ) :=
  normalization L R*∫q in span a b R,squareRay U d (capHeight a b R q) 0 q
def endpointEnergy (U : CauchyData) (L R d a b : ℝ) :=
  normalization L R*∫q in span a b R,faceFlux U d (capHeight a b R q) q 0
def bfterm (U : CauchyData) (L R a b : ℝ) :=
  normalization L R*∫q in span a b R,(3/2)*(capHeight a b R q)^2*(U.amp (q,0))^2

theorem height_cont (a b R : ℝ) : Continuous (capHeight a b R) := by unfold capHeight baseGap; fun_prop
theorem height_nonnegative (a b R : ℝ) (q : Plane) : 0≤capHeight a b R q := sqrt_nonneg _
theorem zero_bottom {H : ℝ} (h : 0≤H) : bottom 0 H=0 := by simp [bottom,h]
theorem norm_pos {L R : ℝ} (lp : 0<L) (rp : 0<R) : 0<normalization L R := by unfold normalization; positivity

theorem current_equals_ray (U : CauchyData) {L R ε : ℝ} (lp : 0<L) (rp : 0<R) (ep : 0<ε)
    (d a b : ℝ) (q : Plane) :
    (∫z in bottom ε (capHeight a b R q)..capHeight a b R q,actualCurrent U L R d a b q z)=
      normalization L R*rawRay U d (capHeight a b R q) ε q := by
  let H:=capHeight a b R q
  have h0 : 0≤H := sqrt_nonneg _
  by_cases hp : H=0
  · change (∫z in bottom ε H..H,_) = _*rawRay _ _ H _ _
    simp [hp,rawRay,bottom,ep.le]
  have good : 0<H := lt_of_le_of_ne h0 (Ne.symm hp)
  have ins : 0≤baseGap a b R q := (sqrt_pos.mp good).le
  have W : 0<bottom ε H := lt_min (lt_of_lt_of_le ep (le_max_left _ _)) good
  have wh : bottom ε H≤H := min_le_right _ _
  unfold rawRay; rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro z hz; rw [uIcc_of_le wh] at hz
  exact true_stress U lp rp (W.trans_le hz.1) d a b q ins

theorem integrated_cutoff (U : CauchyData) {L R ε d : ℝ} (lp : 0<L) (rp : 0<R)
    (ep : 0<ε) (D : 3/2≤d) (a b : ℝ) :
    regulatedCurrent U L R d a b ε=normalization L R*
      ∫q in span a b R,completedRay U d (capHeight a b R q) ε q := by
  unfold regulatedCurrent; rw [←integral_const_mul]
  apply integral_congr_ae; apply ae_of_all; intro q
  exact (current_equals_ray U lp rp ep d a b q).trans (congrArg (fun x=>normalization L R*x)
    (finite_ray_identity U D (height_nonnegative a b R q) ep q))

theorem full_cutoff_limit (U : CauchyData) {L R d : ℝ} (lp : 0<L) (rp : 0<R)
    (D : 3/2≤d) (a b : ℝ) :
    Tendsto (regulatedCurrent U L R d a b) (𝓝[>] 0)
      (𝓝 (squareEnergy U L R d a b-endpointEnergy U L R d a b)) := by
  let f:=fun (ε:ℝ) (q:Plane)=>completedRay U d (capHeight a b R q) ε q
  have F : Continuous f.uncurry :=
    ray_complete_joint U D ((height_cont a b R).comp continuous_snd) continuous_fst continuous_snd
  have C : Continuous (fun ε=>normalization L R*∫q in span a b R,f ε q) :=
    (continuous_parametric_integral_of_continuous F (show IsCompact (span a b R) from isCompact_Icc)).const_mul _
  have S : Continuous (fun q:Plane=>squareRay U d (capHeight a b R q) 0 q) :=
    ray_square_joint U (by linarith only [D]) (height_cont a b R) continuous_const continuous_id
  have E : Continuous (fun q:Plane=>faceFlux U d (capHeight a b R q) q 0) :=
    face_cont_comp U D (height_cont a b R) continuous_id continuous_const
  have H : normalization L R*(∫q in span a b R,f 0 q)=squareEnergy U L R d a b-endpointEnergy U L R d a b := by
    have eq (q:Plane) : f 0 q=squareRay U d (capHeight a b R q) 0 q-faceFlux U d (capHeight a b R q) q 0 := by
      unfold f completedRay; rw [zero_bottom (height_nonnegative a b R q)]
    have comp : IsCompact (span a b R) := isCompact_Icc
    simp_rw [eq]; rw [integral_sub (S.continuousOn.integrableOn_compact comp)
      (E.continuousOn.integrableOn_compact comp)]
    unfold squareEnergy endpointEnergy; ring
  have K:=C.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  rw [←H]; apply K.congr'
  filter_upwards [self_mem_nhdsWithin] with ε ep
  exact (integrated_cutoff U lp rp ep D a b).symm

theorem no_boundary_term (U : CauchyData) {d : ℝ} (D : 3/2<d) (L R a b : ℝ) :
    endpointEnergy U L R d a b=0 := by
  have H : 2*d-3≠0 := by linarith only [D]
  simp [endpointEnergy,faceFlux,zero_rpow H]

theorem bf_boundary_term (U : CauchyData) (L R a b : ℝ) :
    endpointEnergy U L R (3/2) a b=bfterm U L R a b := by
  unfold endpointEnergy bfterm; congr 1
  apply integral_congr_ae; apply ae_of_all; intro q; norm_num [faceFlux]

theorem ordinary_limit (U : CauchyData) {L R d : ℝ} (lp : 0<L) (rp : 0<R) (D : 3/2<d) (a b : ℝ) :
    Tendsto (regulatedCurrent U L R d a b) (𝓝[>] 0) (𝓝 (squareEnergy U L R d a b)) := by
  simpa [no_boundary_term U D] using full_cutoff_limit U lp rp D.le a b

theorem threshold_limit (U : CauchyData) {L R : ℝ} (lp : 0<L) (rp : 0<R) (a b : ℝ) :
    Tendsto (fun ε=>regulatedCurrent U L R (3/2) a b ε+bfterm U L R a b) (𝓝[>] 0)
      (𝓝 (squareEnergy U L R (3/2) a b)) := by
  have H:=(full_cutoff_limit U lp rp (le_refl (3/2:ℝ)) a b).add_const (bfterm U L R a b)
  rwa [bf_boundary_term,sub_add_cancel] at H

theorem squareEnergy_nonnegative (U : CauchyData) {L R d : ℝ} (lp : 0<L) (rp : 0<R)
    (D : 3/2≤d) (a b : ℝ) : 0≤squareEnergy U L R d a b := by
  unfold squareEnergy; apply mul_nonneg (norm_pos lp rp).le; apply integral_nonneg; intro q
  change 0≤squareRay U d (capHeight a b R q) 0 q
  unfold squareRay; rw [zero_bottom (height_nonnegative a b R q)]
  apply intervalIntegral.integral_nonneg (sqrt_nonneg _); intro z hz
  have w:=positive_head U d (capHeight a b R q) q hz.1 hz.2
  have dp : 0≤2*d := by linarith only [D]
  exact le_trans (mul_nonneg (rpow_nonneg hz.1 _) (mul_nonneg dp (sq_nonneg _))) w

#print axioms ordinary_limit
#print axioms threshold_limit
#print axioms squareEnergy_nonnegative
end AdS4CFT3.ScalarPacket
