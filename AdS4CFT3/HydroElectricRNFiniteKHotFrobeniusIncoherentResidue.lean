import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusIncoherentQNM
import Mathlib.Analysis.Calculus.Deriv.Slope
import AdS4CFT3.HydroElectricRNScaledDetDerivative
/-!
# Actual incoherent simple-pole residue and its finite hydrodynamic limit
The physical determinant derivative is converted from the
ratio variable ell=s/K. At its true normalizable root,
the derivative of the affine determinant is D'/(K(B−ell)).
Since V/K→η(ell−B) and the affine derivative tends to one,
the actual physical Green function residue tends to η>0.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter Metric
open scoped Topology Uniformity
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotPhotonHydro

def incoherentPoleResidue (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  -incoherentRobinValue a K ha hot s/deriv (incoherentRobinSource a K ha hot) s

theorem actual_incoherent_punctured_residue {a K:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ}
    (P:photonContinuedP a K s∈photonJointDomain a ha hot)
    (Z:incoherentRobinSource a K ha hot s=0)
    (N:deriv (incoherentRobinSource a K ha hot) s≠0):
    Tendsto (fun z=>(z-s)*incoherentContinuedPolar a K ha hot z) (𝓝[≠] s)
      (𝓝 (incoherentPoleResidue a K ha hot s)):=by
  obtain ⟨A,B⟩:=incoherent_robin_analytic ha hot P
  have T:Tendsto (fun z=>incoherentRobinSource a K ha hot z/(z-s)) (𝓝[≠] s)
      (𝓝 (deriv (incoherentRobinSource a K ha hot) s)):=by
    simpa only [slope_fun_def_field,Z,sub_zero] using A.differentiableAt.hasDerivAt.tendsto_slope
  unfold incoherentPoleResidue
  apply ((B.continuousAt.neg.tendsto.mono_left nhdsWithin_le_nhds).div T N).congr
  intro z
  unfold incoherentContinuedPolar
  change (-incoherentRobinValue a K ha hot z)/(incoherentRobinSource a K ha hot z/(z-s))=_
  rw [div_div_eq_mul_div]
  ring

theorem actual_incoherent_derivative_uniform {a r:ℝ} (ha:0<a) (hot:a<3) (r0:r < incoherentD a):
    TendstoUniformlyOn (fun K=>deriv (incoherentAffineSource a ha.le hot K)) (fun _=>1)
      (𝓝[>] (0:ℝ)) (closedBall (incoherentQNMCenter a) r):=by
  let c:=incoherentQNMCenter a
  let R:ℝ:=(r+incoherentD a)/2
  have Rbig:r<R:=by dsimp [R];linarith
  have Rsmall:R < incoherentD a:=by dsimp [R];linarith
  have A:∀ᶠ K:ℝ in 𝓝[>] 0,DifferentiableOn ℂ (incoherentAffineSource a ha.le hot K) (ball c R):=by
    filter_upwards [actual_incoherent_affine_analytic_disk ha hot Rsmall] with K H
    exact fun z Z=>(H z (ball_subset_closedBall Z)).differentiableAt.differentiableWithinAt
  have L0:=actual_incoherent_affine_locally_uniform ha hot
  have L:=L0.mono (fun z Z=>incoherent_disk_negative Rsmall (ball_subset_closedBall Z))
  have T:=L.deriv A isOpen_ball
  have U:=(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall c r)).mp (T.mono (closedBall_subset_ball Rbig))
  have E:deriv (fun ell:ℂ=>ell+(incoherentD a:ℂ))=(fun _=>1):=by
    funext z;exact ((hasDerivAt_id z).add_const _).deriv
  rw [E] at U
  exact U

lemma incoherent_root_derivative_exact {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    {ell:ℂ} (NE:ell.re<0)
    (P:photonContinuedP a K (ell*(K:ℂ))∈photonJointDomain a ha.le hot)
    (Z:incoherentRobinSource a K ha.le hot (ell*(K:ℂ))=0):
    deriv (incoherentRobinSource a K ha.le hot) (ell*(K:ℂ))=
      (K:ℂ)*((specialScale a:ℂ)-ell)*deriv (incoherentAffineSource a ha.le hot K) ell:=by
  have A:= (incoherent_robin_analytic ha.le hot P).1.differentiableAt
  change deriv (incoherentRobinSource a K ha.le hot) (ell*(K:ℂ))=
    (K:ℂ)*((specialScale a:ℂ)-ell)*deriv (fun z=>
      incoherentRobinSource a K ha.le hot (z*(K:ℂ))/(K:ℂ)^2/((specialScale a:ℂ)-z)) ell
  exact scaled_affine_derivative_at_zero (ofReal_ne_zero.mpr K0.ne') (incoherent_special_ne_negative ha NE) A Z

/-- An actual admissible ratio branch with bounded negative
root has the genuine nonzero limiting pole residue. No
claim about a branch defined outside its root domain. -/
theorem actual_incoherent_residue_limit {a r:ℝ} (ha:0<a) (hot:a<3) (r0:r < incoherentD a)
    {ell:ℝ→ℂ}
    (B:∀ᶠ K:ℝ in 𝓝[>] 0,ell K∈closedBall (incoherentQNMCenter a) r)
    (Z:∀ᶠ K:ℝ in 𝓝[>] 0,incoherentRobinSource a K ha.le hot (ell K*(K:ℂ))=0):
    Tendsto (fun K:ℝ=>incoherentPoleResidue a K ha.le hot (ell K*(K:ℂ)))
      (𝓝[>] (0:ℝ)) (𝓝 (opticalIncoherentResidue a)):=by
  let l:=𝓝[>] (0:ℝ)
  let A:=fun K:ℝ=>deriv (incoherentAffineSource a ha.le hot K) (ell K)
  let V:=fun K:ℝ=>incoherentScaledValue a ha.le hot K (ell K)
  let C:=fun K:ℝ=>(specialScale a:ℂ)-ell K
  have U:=actual_incoherent_derivative_uniform ha hot r0
  have AL:Tendsto A l (𝓝 1):=by
    apply Metric.tendsto_nhds.mpr
    intro η η0
    rw [Metric.tendstoUniformlyOn_iff] at U
    filter_upwards [U η η0,B] with K T E
    rw [dist_comm]
    exact T (ell K) E
  have U0:=actual_incoherent_affine_uniform_disk ha hot r0
  have EL:Tendsto ell l (𝓝 (incoherentQNMCenter a)):=by
    apply Metric.tendsto_nhds.mpr
    intro η η0
    rw [Metric.tendstoUniformlyOn_iff] at U0
    filter_upwards [U0 η η0,B,Z,self_mem_nhdsWithin] with K T E H I
    have Z0:incoherentAffineSource a ha.le hot K (ell K)=0:=
      (incoherent_affine_zero_iff ha hot I (incoherent_disk_negative r0 E)).mpr H
    have T0:=T (ell K) E
    rw [Z0,dist_zero_right] at T0
    simpa only [Metric.mem_ball,dist_eq_norm,incoherentQNMCenter,sub_neg_eq_add] using T0
  have CL:Tendsto C l (𝓝 ((specialScale a:ℂ)-incoherentQNMCenter a)):=tendsto_const_nhds.sub EL
  have KP:∀ᶠ K:ℝ in l,0<K:=self_mem_nhdsWithin
  have KL:Tendsto (fun K:ℝ=>K) l (𝓝 0):=nhdsWithin_le_nhds
  have VL:Tendsto V l (𝓝 (opticalIncoherentResidue a*(incoherentQNMCenter a-(specialScale a:ℂ)))):=
    (actual_continued_incoherent_det_limit ha hot KP KL EL).2
  have C0:(specialScale a:ℂ)-incoherentQNMCenter a≠0:=incoherent_special_ne_negative ha (by
    simp [incoherentQNMCenter];exact incoherentD_pos ha hot)
  have T:=VL.neg.div (CL.mul AL) (mul_ne_zero C0 one_ne_zero)
  simp only [mul_one] at T
  have E:-(opticalIncoherentResidue a*(incoherentQNMCenter a-(specialScale a:ℂ)))/
      ((specialScale a:ℂ)-incoherentQNMCenter a)=opticalIncoherentResidue a:=by field_simp [C0];ring
  rw [E] at T
  apply T.congr'
  filter_upwards [KP,B,Z,photon_physical_disk_eventual ha.le (photon_joint_domain_mem_nhds ha.le hot)
    (incoherentQNMCenter a) r] with K I H Z0 P
  have Eq:=incoherent_root_derivative_exact ha hot I (incoherent_disk_negative r0 H) (P _ H) Z0
  unfold incoherentPoleResidue
  rw [Eq]
  unfold V C A incoherentScaledValue
  change -(incoherentRobinValue a K ha.le hot (ell K*(K:ℂ))/(K:ℂ))/
    (((specialScale a:ℂ)-ell K)*deriv (incoherentAffineSource a ha.le hot K) (ell K))=_
  rw [←neg_div,div_div]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
