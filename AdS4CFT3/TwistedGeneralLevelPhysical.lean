import AdS4CFT3.TwistedGeneralLevelValue
import AdS4CFT3.TwistedVacuumPhysical
/-! # Genuine microscopic Bethe potential at every fixed level.
The canonical common shift is kept, and the original CS term carries k.
The exact unexpanded branch terms cancel the linear dilogarithmic part. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Complex Real Filter RadialBethe
open scoped Topology
def rawLevelBetheIm {N:ℕ}(K:ℕ)(u v:Fin N→ℂ):ℝ:=
  (K:ℝ)*(∑i,((v i^2-u i^2)/2).im)+
  (∑i,∑j,bare symQ ((v j).re-(u i).re) ((u i).im-(v j).im))+
  2*Real.pi*(∑i,(((N:ℝ)-1-i)*(v i).im-(i:ℝ)*(u i).im))
def levelPhysicalBetheIm {N:ℕ}(K:ℕ)(w:Point N):ℝ:=
  let z:=shiftPoint (levelShift K) w
  rawLevelBetheIm K (fun i=>gaugeU z (low i)) (fun i=>gaugeU z (high i))
theorem level_physicalBethe_exact {N K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w):levelPhysicalBetheIm K w=2*levelYang K (rpart w) (apart w):=by
  let r:=rpart w;let a:=apart w;let z:=shiftPoint (levelShift K) w;let u:=fun i=>gaugeU z (low i);let v:=fun i=>gaugeU z (high i)
  have kn:(K:ℝ)≠0:=by exact_mod_cast kp.ne'
  have im:(levelShift K).im=-( (K:ℝ)-1)*Real.pi/(K:ℝ):=by unfold levelShift center;rw [Complex.div_im];simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.natCast_re,Complex.natCast_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.normSq_apply];field_simp [kn];ring
  have re:(levelShift K).re=0:=by unfold levelShift center;rw [Complex.div_re];simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  have uu(i:Fin N):(u i).re=Real.pi/(K:ℝ)+a i ∧ (u i).im= -r i:=by
    dsimp [u,z,shiftPoint,gaugeU,a,apart,r,rpart];simp [Complex.mul_re,Complex.mul_im,im,re];field_simp [kn];ring
  have vv(i:Fin N):(v i).re=Real.pi/(K:ℝ)-a i ∧ (v i).im= -r i:=by
    dsimp [v,z,shiftPoint,gaugeU,a,apart,r,rpart];rw [high_im S i];simp [bar,period,Complex.mul_re,Complex.mul_im,im,re];field_simp [kn];ring
  have cs(i:Fin N):((v i^2-u i^2)/2).im=2*(r i*a i):=by
    simp only [Complex.div_ofNat_im,Complex.sub_im,pow_two,Complex.mul_im,(uu i).1,(uu i).2,(vv i).1,(vv i).2];ring
  have branch(i:Fin N):((N:ℝ)-1-i)*(v i).im-(i:ℝ)*(u i).im= -(((N:ℝ)-1-i)*r i-(i:ℝ)*r i):=by rw [(uu i).2,(vv i).2];ring
  have pair(i j:Fin N):bare symQ ((v j).re-(u i).re) ((u i).im-(v j).im)=vpair r a i j+2*Real.pi*max (r j-r i) 0:=by
    rw [(vv j).1,(uu i).1,(vv j).2,(uu i).2,show Real.pi/(K:ℝ)-a j-(Real.pi/(K:ℝ)+a i)= -(a i+a j) by ring,neg_sub_neg]
    have hh:=halfangles S i j
    have ang:angle (-(a i+a j)):=by constructor <;>linarith [hh.1,hh.2]
    rw [bare_full_branch ang,potential_angle_even,abs_sub_comm]
    unfold vpair;rw [level_true_gap kp S]
  change (K:ℝ)*(∑i,((v i^2-u i^2)/2).im)+(∑i,∑j,bare symQ ((v j).re-(u i).re) ((u i).im-(v j).im))+2*Real.pi*(∑i,(((N:ℝ)-1-i)*(v i).im-(i:ℝ)*(u i).im))=2*((K:ℝ)*(∑i,r i*a i)+(∑i,∑j,vpair r a i j)/2)
  simp_rw [cs,branch,pair,sum_neg_distrib,sum_add_distrib,←mul_sum]
  rw [sorted_positive_differences r (level_strict_radial_order kp S).antitone];ring


theorem level_true_value_scaled (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N)):
    Tendsto (fun N=>levelYang K (rpart (w N)) (apart (w N))/((N:ℝ)*Real.sqrt N))
      atTop (𝓝 (Real.sqrt K*optimalValue)):=by
  apply ((level_value_limit K kp w S).const_mul (Real.sqrt K)).congr
  intro N;exact (level_value_relation kp (w N)).symm

theorem level_physical_potential_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N)):
    Tendsto (fun N=>levelPhysicalBetheIm K (w N)/((N:ℝ)*Real.sqrt N))
      atTop (𝓝 (Real.sqrt K*(Real.pi^2/(3*Real.sqrt 2)))):=by
  have lim:=(level_true_value_scaled K kp w S).const_mul 2
  rw [show 2*(Real.sqrt K*optimalValue)=Real.sqrt K*(Real.pi^2/(3*Real.sqrt 2)) by unfold optimalValue;ring] at lim
  apply lim.congr (fun N=>by rw [level_physicalBethe_exact kp (S N)];ring)

def genuineLevelVacuum (K:ℕ)(kp:0<K)(N:ℕ):Point N:=Classical.choose (every_stage N (levelTime K kp))
theorem genuineLevelVacuum_state (K:ℕ)(kp:0<K)(N:ℕ):State (levelTime K kp) (genuineLevelVacuum K kp N):=
  Classical.choose_spec (every_stage N (levelTime K kp))

theorem genuine_level_bethe_round (K:ℕ)(kp:0<K):
    Tendsto (fun N:ℕ=>(2*levelPhysicalBetheIm K (genuineLevelVacuum K kp N)/Real.pi)/
      (-Real.log (QuantumGas.reducedPartition K N))) atTop (𝓝 1):=by
  have sk:0<Real.sqrt (K:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast kp)
  have h:=(level_physical_potential_limit K kp (genuineLevelVacuum K kp) (genuineLevelVacuum_state K kp)).const_mul (2/Real.pi)
  have eq:2/Real.pi*(Real.sqrt K*(Real.pi^2/(3*Real.sqrt 2)))=Real.pi/3*Real.sqrt (2*(K:ℝ)):=by
    rw [Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
    field_simp [Real.pi_ne_zero,show Real.sqrt 2≠0 by positivity]
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [eq] at h
  have F:Tendsto (fun N:ℕ=> -Real.log (QuantumGas.reducedPartition K N)/((N:ℝ)*Real.sqrt N)) atTop (𝓝 (Real.pi/3*Real.sqrt (2*(K:ℝ)))):=by simpa using QuantumGas.reduced_partition_large_N (k:=K) kp
  have ratio:=h.div F (by positivity)
  rw [div_self (by positivity : Real.pi/3*Real.sqrt (2*(K:ℝ))≠0)] at ratio
  apply ratio.congr';filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  change (2/Real.pi*(levelPhysicalBetheIm K (genuineLevelVacuum K kp N)/((N:ℝ)*Real.sqrt N)))/(-Real.log _/((N:ℝ)*Real.sqrt N))=_
  rw [←mul_div_assoc,div_div_div_cancel_right₀ (by positivity : (N:ℝ)*Real.sqrt N≠0)];ring

#print axioms level_physicalBethe_exact
#print axioms genuine_level_bethe_round
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
