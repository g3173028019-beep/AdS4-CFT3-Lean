import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusShearUniform
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusCanonicalGerm
import AdS4CFT3.HydroElectricRNComplexAffineSimple
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusUVContinuation
/-!
# True hot RN shear quasinormal mode and simple retarded pole
At all sufficiently small positive K the actual incoming
branch has a normalizable horizon-unit mode in a disk
strictly on the damped side of the frequency plane,
centered on s/K=−1/[3(1+a)]. Uniform holomorphic derivative
control establishes uniqueness and simplicity in that disk.
The true canonical UV numerator is nonzero there, yielding
an actual meromorphic pole of order −1, not just a formal
hydrodynamic denominator or a causal-side asymptotic.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro

def shearQNMCenter (a:ℝ):ℂ:= -(shearD a:ℂ)
def shearContinuedGreen (a K:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):ℂ:=
  shearContinuedC a K ha hot s/shearContinuedU a K ha hot s

theorem shear_continued_causal_readout {a K:ℝ} (ha:0≤a) (hot:a<3) {s:ℂ}
    (P:shearPhysicalP a K s∈shearJointDomain a ha hot) (S:s∈closedRight):
    shearContinuedU a K ha hot s=sourceCurve a K (rootP a K) ha hot s∧
    shearContinuedC a K ha hot s=slopeCurve a K (rootP a K) ha hot s-
      s*sourceCurve a K (rootP a K) ha hot s:=by
  obtain ⟨A,H,U,C⟩:=actual_shear_joint_regular ha hot P
  exact continued_causal_readouts ha hot A H U C S

lemma shear_QNM_negative {a K r:ℝ} (ha:0≤a) (K0:0<K) (r0:r<shearD a)
    {ell:ℂ} (E:ell∈ball (shearQNMCenter a) r):
    (ell*(K:ℂ)).re<0:=by
  have D:‖ell-shearQNMCenter a‖<r:=by simpa only [mem_ball,dist_eq_norm] using E
  have B:=Complex.re_le_norm (ell-shearQNMCenter a)
  unfold shearQNMCenter at D
  simp only [sub_re,shearQNMCenter,neg_re,ofReal_re] at B
  have L:ell.re<0:=by linarith
  simp only [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  exact mul_neg_of_neg_of_pos L K0

lemma shear_scaled_derivative_eq {a K:ℝ} (ha:0≤a) (hot:a<3) {ell:ℂ}
    (K0:0<K) (P:shearPhysicalP a K (ell*(K:ℂ))∈shearJointDomain a ha hot):
    deriv (shearScaledU a ha hot K) ell=
      deriv (shearContinuedU a K ha hot) (ell*(K:ℂ)):=by
  have A:AnalyticAt ℂ (shearContinuedU a K ha hot) (ell*(K:ℂ)):=
    shear_joint_frequency_analytic ha hot P
  have B:HasDerivAt (fun z:ℂ=>z*(K:ℂ)) (K:ℂ) ell:=by
    have Hd:HasDerivAt (fun z:ℂ=>z) 1 ell:=hasDerivAt_id' ell
    simpa only [one_mul] using Hd.mul_const (K:ℂ)
  have C:HasDerivAt (shearScaledU a ha hot K)
      (deriv (shearContinuedU a K ha hot) (ell*(K:ℂ))*(K:ℂ)/(K:ℂ)) ell:=
    (A.differentiableAt.hasDerivAt.comp ell B).div_const _
  rw [C.deriv,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr K0.ne')]

theorem actual_hot_shear_QNM {a r:ℝ} (ha:0≤a) (hot:a<3) (r0:0<r) (rh:r<shearD a):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∃ell∈ball (shearQNMCenter a) r,
      let s:=ell*(K:ℂ)
      s.re<0∧shearPhysicalP a K s∈shearJointDomain a ha hot∧
      shearContinuedU a K ha hot s=0∧
      (∃Y D:ℝ→ℂ,RegularEF a K (rootP a K) s Y D∧Y 1=1∧Y 0=0∧
        canonical s Y D=shearContinuedC a K ha hot s)∧
      MeromorphicAt (shearContinuedGreen a K ha hot) s∧
      meromorphicOrderAt (shearContinuedGreen a K ha hot) s=(-1)∧
      ∀w∈ball (shearQNMCenter a) r,
        shearContinuedU a K ha hot (w*(K:ℂ))=0→w=ell:=by
  let c:=shearQNMCenter a
  let R:=r+1
  have A:=actual_shear_scaled_analytic_disk ha hot c R
  have U:TendstoUniformlyOn (shearScaledU a ha hot) (fun ell=>ell-c) (𝓝[>] (0:ℝ))
      (closedBall c R):=by
    simpa only [c,shearQNMCenter,sub_neg_eq_add] using
      actual_shear_scaled_uniform_compact ha hot (isCompact_closedBall c R)
  have E:=complex_affine_simple_root_eventually r0 (lt_add_one r) A U
  have P:=shear_physical_disk_eventual ha hot (shearJointDomain_mem_nhds ha hot) c r
  have N:=shear_physical_disk_eventual ha hot (shear_joint_canonical_nonzero_near ha hot) c r
  filter_upwards [E,P,N,self_mem_nhdsWithin] with K EK PK NK K0
  obtain ⟨ell,L,Z,D,I⟩:=EK
  have Kp:0<K:=K0
  let s:=ell*(K:ℂ)
  have Pi:shearPhysicalP a K s∈shearJointDomain a ha hot:=PK ell (ball_subset_closedBall L)
  have U0:shearContinuedU a K ha hot s=0:=by
    change shearContinuedU a K ha hot s/(K:ℂ)=0 at Z
    exact (div_eq_zero_iff.mp Z).resolve_right (ofReal_ne_zero.mpr Kp.ne')
  have C0:shearContinuedC a K ha hot s≠0:=NK ell (ball_subset_closedBall L)
  have AU:AnalyticAt ℂ (shearContinuedU a K ha hot) s:=shear_joint_frequency_analytic ha hot Pi
  have AC:AnalyticAt ℂ (shearContinuedC a K ha hot) s:=shear_joint_canonical_analytic ha hot Pi
  have DS:deriv (shearContinuedU a K ha hot) s≠0:=by
    rwa [shear_scaled_derivative_eq ha hot Kp Pi] at D
  have M:=analytic_simple_zero_quotient_pole AU AC U0 DS C0
  obtain ⟨Reg,H,B,C⟩:=actual_shear_joint_regular ha hot Pi
  refine ⟨ell,L,shear_QNM_negative ha Kp rh L,Pi,U0,?_,M.1,M.2,?_⟩
  · exact ⟨_,_,Reg,H,B.trans U0,C⟩
  · intro w W Z
    apply I w W
    unfold shearScaledU
    rw [Z,zero_div]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
