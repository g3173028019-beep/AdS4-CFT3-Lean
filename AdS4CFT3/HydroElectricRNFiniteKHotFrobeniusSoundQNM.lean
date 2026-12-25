import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundUniform
import AdS4CFT3.HydroElectricRNComplexAffineSimple
/-!
# Actual damped RN sound quasinormal mode, each acoustic sign
At K=ε² the true polar Robin source has a unique simple
zero near s=ell ε−Γ ε², ell²=−1/2, Γ=1/(2c₀). The root
is found on complex attenuation disks extending to Re d<0,
not inferred from a causal resonance plot. The genuine
Darboux partner has zero Robin source and nonzero boundary
field, and the physical continued polar Green function
has meromorphic order −1 at that exact frequency.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro Polar

def soundQNMCenter (a:ℝ):ℂ:= -(soundAttenuation a:ℂ)

lemma sound_QNM_damped {a ε r:ℝ} (E:0<ε) (h:r<soundAttenuation a)
    {ell d:ℂ} (L:ell.re=0) (D:d∈ball (soundQNMCenter a) r):
    (soundContinuedFrequency ε ell d).re<0:=by
  have V:‖d-soundQNMCenter a‖<r:=by simpa only [mem_ball,dist_eq_norm] using D
  have B:=Complex.re_le_norm (d-soundQNMCenter a)
  unfold soundQNMCenter at V
  simp only [sub_re,soundQNMCenter,neg_re,ofReal_re] at B
  have dn:d.re<0:=by linarith
  unfold soundContinuedFrequency
  simp only [mul_re,add_re,ofReal_re,ofReal_im,mul_zero,zero_mul,sub_zero,L,zero_add]
  exact mul_neg_of_pos_of_neg E (mul_neg_of_neg_of_pos dn E)

lemma sound_scaled_derivative_from_source {a ε:ℝ} (ha:0≤a) (hot:a<3)
    {ell d:ℂ} (P:shearPhysicalP a (ε^2) (soundContinuedFrequency ε ell d)∈shearJointDomain a ha hot):
    deriv (scaledSoundSource a ha hot ell ε) d=
      deriv (soundRobinSource a (ε^2) ha hot) (soundContinuedFrequency ε ell d)*(ε:ℂ)^2/(ε:ℂ)^4:=by
  have A:AnalyticAt ℂ (soundRobinSource a (ε^2) ha hot) (soundContinuedFrequency ε ell d):=
    (sound_robin_analytic ha hot P).1
  have B:HasDerivAt (soundContinuedFrequency ε ell) ((ε:ℂ)^2) d:=by
    have Hd:HasDerivAt (fun z:ℂ=>z) 1 d:=hasDerivAt_id' d
    unfold soundContinuedFrequency
    apply (((Hd.mul_const (ε:ℂ)).const_add ell).const_mul (ε:ℂ)).congr_deriv
    ring
  have C:HasDerivAt (scaledSoundSource a ha hot ell ε)
      (deriv (soundRobinSource a (ε^2) ha hot) (soundContinuedFrequency ε ell d)*(ε:ℂ)^2/(ε:ℂ)^4) d:=
    (A.differentiableAt.hasDerivAt.comp d B).div_const _
  exact C.deriv

theorem actual_hot_sound_QNM {a r:ℝ} (ha:0<a) (hot:a<3) (r0:0<r) (rh:r<soundAttenuation a)
    {ell:ℂ} (L:ell^2= -1/2) (LR:ell.re=0):
    ∀ᶠ ε:ℝ in 𝓝[>] 0,∃d∈ball (soundQNMCenter a) r,
      let K:=ε^2
      let s:=soundContinuedFrequency ε ell d
      s.re<0∧soundRobinSource a K ha.le hot s=0∧
      (∃Y D:ℝ→ℂ,Polar.Regular a K (rootP a K) s Y D∧
        robin K (rootP a K) s Y D=0∧Y 0=soundRobinValue a K ha.le hot s∧Y 0≠0)∧
      MeromorphicAt (soundContinuedPolar a K ha.le hot) s∧
      meromorphicOrderAt (soundContinuedPolar a K ha.le hot) s=(-1)∧
      ∀w∈ball (soundQNMCenter a) r,
        soundRobinSource a K ha.le hot (soundContinuedFrequency ε ell w)=0→w=d:=by
  let c:=soundQNMCenter a
  let R:=r+1
  have A:=actual_sound_scaled_analytic_disk ha.le hot ell c R
  have U:TendstoUniformlyOn (scaledSoundSource a ha.le hot ell) (fun d=>d-c)
      (𝓝[>] (0:ℝ)) (closedBall c R):=by
    simpa only [c,soundQNMCenter,sub_neg_eq_add] using
      (actual_sound_scaled_uniform_compact ha.le hot L (isCompact_closedBall c R)).1
  have Roots:=complex_affine_simple_root_eventually r0 (lt_add_one r) A U
  have P:=sound_physical_disk_eventual ha.le (shearJointDomain_mem_nhds ha.le hot) ell c r
  have N:=actual_sound_value_nonzero_disk ha.le hot L c r
  filter_upwards [Roots,P,N,self_mem_nhdsWithin] with ε E PE NE EP
  obtain ⟨d,D,F0,Fd,J⟩:=E
  have Ep:0<ε:=EP
  have en:(ε:ℂ)≠0:=ofReal_ne_zero.mpr Ep.ne'
  let K:=ε^2
  let s:=soundContinuedFrequency ε ell d
  have P0:=PE d (ball_subset_closedBall D)
  have N0:=NE d (ball_subset_closedBall D)
  have U0:soundRobinSource a K ha.le hot s=0:=by
    change soundRobinSource a K ha.le hot s/(ε:ℂ)^4=0 at F0
    exact (div_eq_zero_iff.mp F0).resolve_right (pow_ne_zero _ en)
  have DA:deriv (soundRobinSource a K ha.le hot) s≠0:=by
    intro e
    rw [sound_scaled_derivative_from_source ha.le hot P0,e,zero_mul,zero_div] at Fd
    exact Fd rfl
  obtain ⟨AU,AC⟩:=sound_robin_analytic ha.le hot P0
  have M:=analytic_simple_zero_quotient_pole AU AC.neg U0 DA (neg_ne_zero.mpr N0)
  obtain ⟨Y,V,B,Y0,R0⟩:=actual_sound_continued_partner ha hot (sq_pos_of_pos Ep) P0
  refine ⟨d,D,sound_QNM_damped Ep rh LR D,U0,⟨Y,V,B,R0.trans U0,Y0,Y0 ▸ N0⟩,M.1,M.2,?_⟩
  intro w W Z
  apply J w W
  unfold scaledSoundSource
  rw [Z,zero_div]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
