import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusIncoherentUniform
import AdS4CFT3.HydroElectricRNComplexAffineSimple
/-!
# Actual charged RN incoherent diffusion quasinormal mode
At sufficiently small positive K, the genuine continued
negative-root polar Robin source has exactly one simple
zero on each sufficiently small disk ell=s/K about
−D_inc. The algebraically special positive factor remains
outside the damped disk; division by that nonzero factor
makes the true determinant affine in the uniform limit.
The actual normalizable regular polar solution has
nonzero boundary value and physical response has a true
simple meromorphic pole at that frequency.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotPhotonHydro Polar

lemma incoherent_affine_zero_iff {a K:ℝ} (ha:0<a) (hot:a<3) (KP:0<K)
    {ell:ℂ} (E:ell.re<0):
    incoherentAffineSource a ha.le hot K ell=0↔incoherentRobinSource a K ha.le hot (ell*(K:ℂ))=0:=by
  unfold incoherentAffineSource incoherentScaledSource
  rw [div_eq_zero_iff,or_iff_left (incoherent_special_ne_negative ha E),
    div_eq_zero_iff,or_iff_left (pow_ne_zero _ (ofReal_ne_zero.mpr KP.ne'))]

lemma incoherent_affine_simple_original {a K:ℝ} (ha:0<a) (hot:a<3) {ell:ℂ} (E:ell.re<0)
    (P:photonContinuedP a K (ell*(K:ℂ))∈photonJointDomain a ha.le hot)
    (Z:incoherentRobinSource a K ha.le hot (ell*(K:ℂ))=0)
    (N:deriv (incoherentAffineSource a ha.le hot K) ell≠0):
    deriv (incoherentRobinSource a K ha.le hot) (ell*(K:ℂ))≠0:=by
  intro H
  have A:AnalyticAt ℂ (incoherentRobinSource a K ha.le hot) (ell*(K:ℂ)):=
    (incoherent_robin_analytic ha.le hot P).1
  have AU:HasDerivAt (incoherentRobinSource a K ha.le hot) 0 (ell*(K:ℂ)):=
    A.differentiableAt.hasDerivAt.congr_deriv H
  have Hd:HasDerivAt (fun z:ℂ=>z) 1 ell:=hasDerivAt_id' ell
  have B:HasDerivAt (fun z:ℂ=>z*(K:ℂ)) (K:ℂ) ell:=by
    simpa only [one_mul] using Hd.mul_const (K:ℂ)
  have C:HasDerivAt (incoherentScaledSource a ha.le hot K) 0 ell:=by
    change HasDerivAt (fun x:ℂ=>incoherentRobinSource a K ha.le hot (x*(K:ℂ))/(K:ℂ)^2) 0 ell
    simpa only [Function.comp_def,zero_mul,zero_div] using (AU.comp ell B).div_const ((K:ℂ)^2)
  have CZ:incoherentScaledSource a ha.le hot K ell=0:=by
    unfold incoherentScaledSource
    rw [Z,zero_div]
  have Y:HasDerivAt (fun z:ℂ=>(specialScale a:ℂ)-z) (-1) ell:=by
    simpa only [zero_sub] using (hasDerivAt_const ell (specialScale a:ℂ)).fun_sub Hd
  have T:HasDerivAt (incoherentAffineSource a ha.le hot K) 0 ell:=by
    change HasDerivAt (fun y=>incoherentScaledSource a ha.le hot K y/((specialScale a:ℂ)-y)) 0 ell
    simpa only [CZ,zero_mul,sub_zero,zero_div] using C.fun_div Y (incoherent_special_ne_negative ha E)
  exact N T.deriv

theorem actual_hot_incoherent_QNM {a r:ℝ} (ha:0<a) (hot:a<3) (r0:0<r) (rh:r < incoherentD a):
    ∀ᶠ K:ℝ in 𝓝[>] 0,∃ell∈ball (incoherentQNMCenter a) r,
      let s:=ell*(K:ℂ)
      s.re<0∧incoherentRobinSource a K ha.le hot s=0∧
      (∃Y D:ℝ→ℂ,Regular a K (rootM a K) s Y D∧robin K (rootM a K) s Y D=0∧
        Y 0=incoherentRobinValue a K ha.le hot s∧Y 0≠0)∧
      MeromorphicAt (incoherentContinuedPolar a K ha.le hot) s∧
      meromorphicOrderAt (incoherentContinuedPolar a K ha.le hot) s=(-1)∧
      ∀w∈ball (incoherentQNMCenter a) r,incoherentRobinSource a K ha.le hot (w*(K:ℂ))=0→w=ell:=by
  let c:=incoherentQNMCenter a
  let R:ℝ:=(r+incoherentD a)/2
  have Rbig:r<R:=by dsimp [R];linarith
  have Rsmall:R < incoherentD a:=by dsimp [R];linarith
  have A:=actual_incoherent_affine_analytic_disk ha hot Rsmall
  have U:TendstoUniformlyOn (incoherentAffineSource a ha.le hot) (fun ell=>ell-c)
      (𝓝[>] (0:ℝ)) (closedBall c R):=by
    simpa only [c,incoherentQNMCenter,sub_neg_eq_add] using actual_incoherent_affine_uniform_disk ha hot Rsmall
  have Roots:=complex_affine_simple_root_eventually r0 Rbig A U
  have P:=photon_physical_disk_eventual ha.le (photon_joint_domain_mem_nhds ha.le hot) c r
  have N:=actual_incoherent_value_nonzero_disk ha hot rh
  filter_upwards [Roots,P,N,self_mem_nhdsWithin] with K E PK NK Kp
  obtain ⟨ell,L,Z,D,I⟩:=E
  have KP:0<K:=Kp
  let s:=ell*(K:ℂ)
  have L0:ell.re<0:=incoherent_disk_negative rh (ball_subset_closedBall L)
  have P0:=PK ell (ball_subset_closedBall L)
  have N0:=NK ell (ball_subset_closedBall L)
  have U0:incoherentRobinSource a K ha.le hot s=0:=(incoherent_affine_zero_iff ha hot KP L0).mp Z
  have D0:=incoherent_affine_simple_original ha hot L0 P0 U0 D
  have Re:s.re<0:=by
    simp only [s,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
    exact mul_neg_of_neg_of_pos L0 KP
  obtain ⟨AU,AC⟩:=incoherent_robin_analytic ha.le hot P0
  have M:=analytic_simple_zero_quotient_pole AU AC.neg U0 D0 (neg_ne_zero.mpr N0)
  obtain ⟨Y,V,B,Y0,R0⟩:=actual_incoherent_continued_partner ha hot KP P0
  refine ⟨ell,L,Re,U0,⟨Y,V,B,R0.trans U0,Y0,Y0 ▸ N0⟩,M.1,M.2,?_⟩
  intro w W Z
  apply I w W
  exact (incoherent_affine_zero_iff ha hot KP (incoherent_disk_negative rh (ball_subset_closedBall W))).mpr Z

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
