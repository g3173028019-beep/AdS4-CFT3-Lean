import AdS4CFT3.BulkScalarAlternateUniform

/-!
# Renormalized disk Hamiltonian throughout the alternate mass window

The surface term is evaluated on the *actual cutoff plane* z=ε,
not after taking the limit pointwise. Rays removed by that plane have
zero flux. The bare three-dimensional true stress and this local
surface term sum to an honest positive energy with a common, finite
limit for every Δ>1/2. For slow modes it is the sum, not the
hypothetical bare value, that has the stated continuum limit.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ScalarPacket

def planeFlux (U : CauchyData) (d H ε : ℝ) (q : Plane) :=
  d*max (H^2-ε^2) 0*ε^(2*d-3)*(U.amp (q,ε))^2
def counterterm (U : CauchyData) (L R d a b ε : ℝ) :=
  normalization L R*∫q in span a b R,planeFlux U d (capHeight a b R q) ε q
def finiteHamiltonian (U : CauchyData) (L R d a b ε : ℝ) :=
  regulatedCurrent U L R d a b ε+counterterm U L R d a b ε

theorem actual_cut_plane (U : CauchyData) (d : ℝ) {H ε : ℝ} (hp : 0≤H) (ep : 0≤ε) (q : Plane) :
    faceFlux U d H q (bottom ε H)=planeFlux U d H ε q := by
  by_cases below : ε≤H
  · have G : 0≤H^2-ε^2 := sub_nonneg.mpr (pow_le_pow_left₀ ep below 2)
    simp [faceFlux,planeFlux,bottom,max_eq_left ep,min_eq_left below,max_eq_left G]
  · have h:=le_of_not_ge below
    have G : H^2-ε^2≤0 := sub_nonpos.mpr (pow_le_pow_left₀ hp h 2)
    simp [faceFlux,planeFlux,bottom,max_eq_left ep,min_eq_right h,max_eq_right G]

theorem plane_flux_cont (U : CauchyData) (d R a b ε : ℝ) :
    Continuous (fun q=>planeFlux U d (capHeight a b R q) ε q) := by
  have H:=height_cont a b R
  have A:=U.ampC.continuous.comp (continuous_id.prodMk (continuous_const (y:=ε)))
  unfold planeFlux; fun_prop

theorem true_finite_hamiltonian (U : CauchyData) {d L R ε : ℝ} (D : 1/2<d) (lp : 0<L)
    (rp : 0<R) (ep : 0<ε) (a b : ℝ) :
    finiteHamiltonian U L R d a b ε=normalization L R*∫q in span a b R,squareRay U d (capHeight a b R q) ε q := by
  let h:=capHeight a b R
  have E (q:Plane) : rawRay U d (h q) ε q=squareRay U d (h q) ε q-planeFlux U d (h q) ε q := by
    have T:=alternative_cut U D (show 0≤h q from sqrt_nonneg _) ep q
    rw [actual_cut_plane U d (show 0≤h q from height_nonnegative a b R q) ep.le q] at T
    linarith only [T]
  have S:=cutoff_ray_cont U d a b R ep
  have F:=plane_flux_cont U d R a b ε
  unfold finiteHamiltonian regulatedCurrent counterterm
  simp_rw [current_equals_ray U lp rp ep d a b]
  change (∫q in span a b R,normalization L R*rawRay U d (h q) ε q)+_=_
  simp_rw [E]; rw [integral_const_mul,integral_sub
    (S.continuousOn.integrableOn_compact (show IsCompact (span a b R) from isCompact_Icc))
    (F.continuousOn.integrableOn_compact (show IsCompact (span a b R) from isCompact_Icc))]
  ring

theorem integrated_layer_bound (U : CauchyData) {d L R : ℝ} (D : 1/2<d) (lp : 0<L) (rp : 0<R) (a b : ℝ) :
    ∃K:ℝ,0≤K ∧ ∀ε>0,0≤squareEnergy U L R d a b-finiteHamiltonian U L R d a b ε ∧
      squareEnergy U L R d a b-finiteHamiltonian U L R d a b ε≤K*ε^(2*d-1) := by
  obtain ⟨C,cp,B⟩:=bracket_bound U d a b rp.le
  let P:=span a b R
  have ms : MeasurableSet P := measurableSet_Icc
  have kc : IsCompact P := isCompact_Icc
  have ex : 0<2*d-1 := by linarith
  refine ⟨normalization L R*volume.real P*C/(2*d-1),by have N:=(norm_pos lp rp).le; positivity,?_⟩
  intro ε ep
  let f (q:Plane):=squareRay U d (capHeight a b R q) 0 q
  let g (q:Plane):=squareRay U d (capHeight a b R q) ε q
  let k:=C*ε^(2*d-1)/(2*d-1)
  have fi : IntegrableOn f P := (uncut_ray_continuousOn U D rp.le a b).integrableOn_compact kc
  have gi : IntegrableOn g P := (cutoff_ray_cont U d a b R ep).continuousOn.integrableOn_compact kc
  have H (q:Plane) (hq:q∈P) : 0≤f q-g q ∧ f q-g q≤k :=
    cutoff_error U D q (sqrt_nonneg _) ep.le cp (B q hq)
  have I : 0≤∫q in P,f q-g q := setIntegral_nonneg ms (fun q h=>(H q h).1)
  have J : (∫q in P,f q-g q)≤volume.real P*k := by
    rw [←smul_eq_mul,←setIntegral_const]
    exact setIntegral_mono_on (fi.sub gi) (integrableOn_const kc.measure_lt_top.ne) ms (fun q h=>(H q h).2)
  have E : squareEnergy U L R d a b-finiteHamiltonian U L R d a b ε=normalization L R*(∫q in P,f q-g q) := by
    rw [true_finite_hamiltonian U D lp rp ep,integral_sub fi gi]
    unfold squareEnergy; ring
  rw [E]; refine ⟨mul_nonneg (norm_pos lp rp).le I,?_⟩
  calc _≤normalization L R*(volume.real P*k) := mul_le_mul_of_nonneg_left J (norm_pos lp rp).le
       _=_ := by unfold k; ring

theorem alternate_disk_limit (U : CauchyData) {d L R : ℝ} (D : 1/2<d) (lp : 0<L) (rp : 0<R) (a b : ℝ) :
    Tendsto (finiteHamiltonian U L R d a b) (𝓝[>] 0) (𝓝 (squareEnergy U L R d a b)) := by
  obtain ⟨K,_,B⟩:=integrated_layer_bound U D lp rp a b
  have J : 0<2*d-1 := by linarith
  have C : Continuous (fun ε:ℝ=>K*ε^(2*d-1)) := (continuous_rpow_const J.le).const_mul K
  have T : Tendsto (fun ε:ℝ=>K*ε^(2*d-1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_rpow J.ne'] using C.continuousAt.continuousWithinAt.tendsto (x:=0) (s:=Ioi (0:ℝ))
  have err : Tendsto (fun ε=>squareEnergy U L R d a b-finiteHamiltonian U L R d a b ε) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' _ _ T
    · filter_upwards [self_mem_nhdsWithin] with ε e using (B ε e).1
    · filter_upwards [self_mem_nhdsWithin] with ε e using (B ε e).2
  simpa only [sub_sub_cancel,sub_zero] using err.const_sub (squareEnergy U L R d a b)

theorem alternate_nonnegative (U : CauchyData) {d L R : ℝ} (D : 1/2<d) (lp : 0<L) (rp : 0<R) (a b : ℝ) :
    0≤squareEnergy U L R d a b := by
  unfold squareEnergy; apply mul_nonneg (norm_pos lp rp).le; apply integral_nonneg; intro q
  change 0≤squareRay U d (capHeight a b R q) 0 q
  unfold squareRay; rw [zero_bottom (height_nonnegative a b R q)]
  exact intervalIntegral.integral_nonneg (sqrt_nonneg _) (fun z hz=>alt_square_nonnegative U (by linarith) q hz.1 hz.2)

#print axioms alternate_disk_limit
#print axioms integrated_layer_bound
end AdS4CFT3.ScalarPacket
