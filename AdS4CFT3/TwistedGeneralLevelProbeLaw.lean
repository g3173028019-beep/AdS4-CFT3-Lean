import AdS4CFT3.TwistedGeneralLevelProbeDensity
import AdS4CFT3.TwistedVacuumProbeLaw
/-! Actual bulk-marked microscopic law, for unscaled physical separations
and the normalization N√(kN), all positive fixed levels. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Finset
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
set_option maxHeartbeats 550000 in
theorem level_actual_pair_probe_limit (K:ℕ)(kp:0<K)(w:(N:ℕ)→Point N)(S:∀N,State (levelTime K kp) (w N))(f:ℝ→ℝ)(hf:Continuous f)
    (fb:∀x,f x∈Set.Icc 0 1){B R:ℝ}(B0:0≤B)(Bi:B<Λ)(supp:∀x,B < |x|→f x=0)(Rp:0<R):
    Tendsto (fun N=>levelPairObservable K (w N) f R) atTop (𝓝 (probeMoment R*rho0*uniformAverage f)):=by
  obtain ⟨wp,fl,fq,band,off⟩:=supported_weights B0 Bi f fb supp
  let η:=lineSlope*(Λ-B);let C:=(weight B)⁻¹;let mR:=probeMoment R
  have ηp:0<η:=mul_pos lineSlope_pos (sub_pos.mpr Bi)
  have ηb:η≤Real.pi/2:=by have h:=mul_le_mul_of_nonneg_left (show Λ-B≤Λ by linarith) lineSlope_pos.le;rw [edge_angle] at h;dsimp [η];linarith [Real.pi_pos]
  have cp:0≤C:=inv_nonneg.mpr wp.le;have m0:0≤mR:=by dsimp [mR,probeMoment];positivity
  rw [Metric.tendsto_nhds];intro ε ep
  let e:=ε/(3*(levelProbeBound K R+1));have hp:0<levelProbeBound K R:=by unfold levelProbeBound levelScale;exact div_pos (by positivity [maj_pos]) (mul_pos (sqrt_pos.mpr (by exact_mod_cast kp)) (probeStiff_pos (by positivity) (by linarith [Real.pi_pos])))
  have en:0<e:=by dsimp [e];positivity
  have peq:(levelProbeBound K R+1)*e=ε/3:=by unfold e;field_simp [show levelProbeBound K R+1≠0 by positivity] <;>ring
  obtain ⟨z,zp,modc⟩:=Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous (s:=Set.Icc (-Λ) Λ) hf.continuousOn) e en
  let err:=fun M:ℕ=>meshPenalty R η*binWidth M+mR*meshSquareError C M+(mR*rho0)*|gridMean M f-uniformAverage f|
  have limit:Tendsto err atTop (𝓝 0):=by
    have h1:=meshwidth_vanishes.const_mul (meshPenalty R η)
    have h2:=(meshSquareError_lim C).const_mul mR
    have h3:=(((uniform_grid_limit f hf).sub (tendsto_const_nhds (x:=uniformAverage f))).abs).const_mul (mR*rho0)
    simpa [err] using (h1.add h2).add h3
  obtain ⟨M,mp,wm,cheap⟩:=((eventually_gt_atTop (0:ℕ)).and ((meshwidth_vanishes.eventually_lt_const zp).and (limit.eventually_lt_const (show 0<ε/3 by positivity)))).exists
  let g:=fun k:Fin M=>f (binBase k)
  have mud(x:ℝ)(hx:x∈Set.Icc (-Λ) Λ)(y:ℝ)(hy:y∈Set.Icc (-Λ) Λ)(hd:|x-y|≤binWidth M):|f x-f y|≤e :=by
    have a:dist x y<z:=by rw [Real.dist_eq];exact hd.trans_lt wm
    simpa [Real.dist_eq] using (modc x hx y hy a).le
  filter_upwards [eventually_gt_atTop (0:ℕ),level_loss_mesh_bound K kp mp,level_probe_mesh_eventually K kp mp g Rp ηp ηb (fun k=>fb _) (fun k h=>band _ h) en] with N np loss near
  let q:=levelSampleTag K mp (w N)
  let A:=levelPairObservable K (w N) f R;let P:=levelPairSample K (w N) q g R
  let D:=squareSample q g (binWidth M);let G:=gridMean M f;let U:=uniformAverage f
  have b1:|A-P|≤e*levelProbeBound K R:=level_pair_interpolate kp (S N) np mp f Rp en.le off mud
  have b2:|P-D*mR|≤meshPenalty R η*binWidth M+e:=near (w N) (S N)
  have b3:|D-rho0*G|≤meshSquareError C M:=level_square_grid_bound K mp (w N) f cp (fun x=>(fb x).1) fl fq (loss _ (S N))
  have b3':|D*mR-mR*rho0*G|≤mR*meshSquareError C M:=by rw [show D*mR-mR*rho0*G=mR*(D-rho0*G) by ring,abs_mul,abs_of_nonneg m0];exact mul_le_mul_of_nonneg_left b3 m0
  have b4:|mR*rho0*G-mR*rho0*U|=(mR*rho0)*|G-U|:=by rw [←mul_sub,abs_mul,abs_of_nonneg (mul_nonneg m0 rho0_pos.le)]
  have tril:|A-mR*rho0*U|≤|A-P|+|P-D*mR|+|D*mR-mR*rho0*G|+|mR*rho0*G-mR*rho0*U|:=by
    linarith only [abs_sub_le A P (mR*rho0*U),abs_sub_le P (D*mR) (mR*rho0*U),abs_sub_le (D*mR) (mR*rho0*G) (mR*rho0*U)]
  rw [b4] at tril;change meshPenalty R η*binWidth M+mR*meshSquareError C M+(mR*rho0)*|G-U|<ε/3 at cheap
  rw [Real.dist_eq];change |A-mR*rho0*U|<ε;linarith only [tril,b1,b2,b3',cheap,peq,ep]

#print axioms level_actual_pair_probe_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
