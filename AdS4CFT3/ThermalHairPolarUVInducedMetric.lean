import AdS4CFT3.ThermalHairPolarUVTangentialGauge

/-!
# Induced metric amplitudes after radial gauge fixing

At each areal cutoff write δq_tt=DS pY, δq_ti=r²k D_iY and
δq_ij=2r²(cγ_ijY+e Z_ij). The four formulas below are the Lie
subtractions for the actual diagonal background. In particular the
trace-free Hessian amplitude e has no source or order-two term;
its order-three coefficient is H₁/6.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Real Set Filter Hamilton
open scoped Topology

def boundaryTime (D S : ℝ→ℝ) (z : ℂ) (H ξ t : ℝ→ℂ) (r : ℝ) :=
  H r+(qOrbitSlope D S r:ℂ)/(S r:ℂ)*ξ r+2*z*t r
def boundaryMixed (D S : ℝ→ℝ) (z : ℂ) (t L : ℝ→ℂ) (r : ℝ) :=
  ((D r:ℂ)*(S r:ℂ)/(r:ℂ)^2)*t r-z*L r
def boundarySize (lam : ℝ) (C ξ L : ℝ→ℂ) (r : ℝ) := C r-ξ r/(r:ℂ)+(lam:ℂ)*L r/2
def boundaryShape (L : ℝ→ℂ) (r : ℝ) := -L r

theorem radius_loss {v : ℝ→ℂ} {k : ℕ} {a : ℂ} (T : Tendsto (fun r : ℝ=>(r:ℂ)^(k+1)*v r) atTop (𝓝 a)) :
    Tendsto (fun r : ℝ=>(r:ℂ)^k*v r) atTop (𝓝 0) := by
  apply (show Tendsto (fun r : ℝ=>((r:ℂ)^(k+1)*v r)*(r:ℂ)⁻¹) atTop (𝓝 0) by
    simpa only [mul_zero] using T.mul FirstJet.inverseRadius.value).congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with r e
  rw [pow_succ];field_simp [Complex.ofReal_ne_zero.mpr e] <;> ring

theorem lapse_gradient {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (e : R<r) :
    deriv (fun t=> D t*S t) r/(D r*S r)=qOrbitSlope D S r/S r := by
  rw [((A.lapseSmooth r e).hasDerivAt.fun_mul (A.speedSmooth r e).hasDerivAt).deriv]
  unfold qOrbitSlope;field_simp [(A.lapse r e).ne',(A.speed r e).ne'] <;> ring

structure InducedNormals (z m h : ℂ) (p k c e : ℝ→ℂ) : Prop where
  lapse : Tendsto (fun r : ℝ=>(r:ℂ)*p r) atTop (𝓝 0)
  shift : Tendsto (fun r : ℝ=>(r:ℂ)^2*k r) atTop (𝓝 (z*m))
  volume : Tendsto (fun r : ℝ=>(r:ℂ)*(c r-m)) atTop (𝓝 0)
  shear : Tendsto (fun r : ℝ=>(r:ℂ)^3*e r) atTop (𝓝 (h/6))

theorem induced_normals {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) {z m h : ℂ} {w : ℝ→Vec} {ξ t L : ℝ→ℂ} (M : MetricNormals w z m h)
    (X : RadialGauge R D S (fun r=>w r 0) ξ h) (G : SurfaceGauge R D S z m h ξ (fun r=>w r 1) t L) :
    InducedNormals z m h (boundaryTime D S z (fun r=>w r 0) ξ t) (boundaryMixed D S z t L)
      (boundarySize lam (fun r=>w r 2) ξ L) (boundaryShape L) := by
  have T1:=radius_loss (k:=1) G.timeNormal
  have L2:=radius_loss (k:=2) G.angleNormal
  have L1:=radius_loss (k:=1) L2
  simp only [pow_one] at T1 L1
  have n:Tendsto (fun r : ℝ=>(r:ℂ)*(qOrbitSlope D S r:ℂ)/(S r:ℂ)) atTop (𝓝 2):=by
    have f:=F.redshift.div F.speed one_ne_zero
    apply (show Tendsto (fun r : ℝ=>(((qOrbitSlope D S r/r)/(S r/r^2):ℝ):ℂ)) atTop (𝓝 2) by
      simpa only [Function.comp_def,Pi.div_def,div_one,Complex.ofReal_ofNat] using (Complex.continuous_ofReal.tendsto (2:ℝ)).comp (by simpa only [Pi.div_def,div_one] using f)).congr'
    filter_upwards [eventually_gt_atTop R] with r e
    push_cast;field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne',Complex.ofReal_ne_zero.mpr (A.speed r e).ne'] <;> ring
  have ds:Tendsto (fun r : ℝ=>(D r:ℂ)*(S r:ℂ)/(r:ℂ)^2) atTop (𝓝 1):=by
    apply (show Tendsto (fun r : ℝ=>((D r*(S r/r^2):ℝ):ℂ)) atTop (𝓝 1) by
      simpa only [Function.comp_def,mul_one,Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto (1:ℝ)).comp (by simpa only [mul_one] using F.lapse.mul F.speed)).congr'
    filter_upwards with r;push_cast;ring
  constructor
  · have q:= (M.time.add (n.mul X.tip)).add (T1.const_mul (2*z))
    apply (show Tendsto (fun r : ℝ=>(r:ℂ)*w r 0+((r:ℂ)*(qOrbitSlope D S r:ℂ)/(S r:ℂ))*ξ r+2*z*((r:ℂ)*t r)) atTop (𝓝 0) by
      convert q using 1 <;> ring).congr'
    filter_upwards with r;dsimp [boundaryTime];ring
  · apply (show Tendsto (fun r : ℝ=>((D r:ℂ)*(S r:ℂ)/(r:ℂ)^2)*((r:ℂ)^2*t r)-z*((r:ℂ)^2*L r))
      atTop (𝓝 (z*m)) by simpa only [one_mul,mul_zero,sub_zero] using (ds.mul G.timeNormal).sub (L2.const_mul z)).congr'
    filter_upwards with r;dsimp [boundaryMixed];ring
  · apply (show Tendsto (fun r : ℝ=>(r:ℂ)*(w r 2-m)-ξ r+(lam:ℂ)*((r:ℂ)*L r)/2) atTop (𝓝 0) by
      simpa only [sub_self,mul_zero,zero_div,add_zero] using (M.spatial.sub X.tip).add ((L1.const_mul (lam:ℂ)).div_const 2)).congr'
    filter_upwards [eventually_gt_atTop R] with r e
    dsimp [boundarySize];field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne'] <;> ring
  · apply (show Tendsto (fun r : ℝ=> -((r:ℂ)^3*L r)) atTop (𝓝 (h/6)) by simpa only [neg_div,neg_neg] using G.angleNormal.neg).congr'
    filter_upwards with r;dsimp [boundaryShape];ring

#print axioms induced_normals
end AdS4CFT3.Scalar.Thermal.Polar.UV
