import AdS4CFT3.TwistedGeneralLevelProbeMesh
import AdS4CFT3.TwistedVacuumProbeDensity
/-! The microscopic pair tests interpolate the empirical cell densities,
for the exact general fixed-level radial coordinates. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Finset
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
theorem level_square_grid_bound {M N:ℕ}(K:ℕ)(hM:0<M)(w:Point N)(f:ℝ→ℝ){C:ℝ}(cp:0≤C)
    (fp:∀x,0≤f x)(lin:∀x,f x≤C*weight x)(quad:∀x,f x^2≤C*weight x)
    (loss:levelSampledLoss K hM w≤binWidth M*(Real.pi/4+1)):
    |squareSample (levelSampleTag K hM w) (fun k=>f (binBase k)) (binWidth M)-rho0*gridMean M f|≤meshSquareError C M:=by
  let δ:=binWidth M;let ν:=binMass (levelSampleTag K hM w);let D:=fun k:Fin M=>f (binBase k)*δ*(ν k/δ-rho0)^2
  have dp:0<δ:=width_pos hM;have mp:0<(M:ℝ):=by exact_mod_cast hM
  have nrm:δ*rho0=1/(M:ℝ):=by unfold δ binWidth rho0 AdS4CFT3.TwistedContinuumCertificate.L;field_simp [mp.ne',Real.pi_ne_zero,show Real.sqrt 2≠0 by positivity] <;>nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤2)]
  have dz:0≤∑k,D k:=sum_nonneg fun k _=>mul_nonneg (mul_nonneg (fp _) dp.le) (sq_nonneg _)
  have dt:(∑k,D k)≤C*levelSampledLoss K hM w:=by
    unfold levelSampledLoss;rw [Finset.mul_sum];apply sum_le_sum;intro k _
    have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (lin (binBase k)) dp.le) (sq_nonneg (ν k/δ-rho0))
    unfold D cellLoss;change _≤C*(δ*weight (binBase k)*(ν k/δ-rho0)^2);linarith
  have ed:squareSample (levelSampleTag K hM w) (fun k=>f (binBase k)) δ-rho0*gridMean M f=(∑k,D k)+2*rho0*(levelBinMean K hM w f-gridMean M f):=by
    unfold squareSample levelBinMean gridMean;rw [mul_sub,Finset.sum_div,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl;intro k _;dsimp only [D];change f (binBase k)*(ν k^2/δ)-rho0*(f (binBase k)/(M:ℝ))=f (binBase k)*δ*(ν k/δ-rho0)^2+(2*rho0*(ν k*f (binBase k))-2*rho0*(f (binBase k)/(M:ℝ)))
    rw [show f (binBase k)/(M:ℝ)=(δ*rho0)*f (binBase k) by rw [nrm];ring];field_simp [dp.ne'] <;>ring
  have pos:0≤2*Λ*C:=by positivity [L_pos]
  have quadB:=(level_weighted_grid K N M hM w f cp quad).trans (mul_le_mul_of_nonneg_left loss pos)
  have hx:|levelBinMean K hM w f-gridMean M f|≤sqrt ((2*Λ*C)*(δ*(Real.pi/4+1))):=by rw [←Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt quadB
  rw [ed];apply (abs_add_le ..).trans;rw [abs_of_nonneg dz,abs_mul,abs_of_nonneg (by positivity [rho0_pos]:0≤2*rho0)]
  exact add_le_add (dt.trans (mul_le_mul_of_nonneg_left loss cp)) (mul_le_mul_of_nonneg_left hx (by positivity [rho0_pos]))
theorem level_pair_interpolate {N M K:ℕ}(kp:0<K){w:Point N}(S:State (levelTime K kp) w)(np:0<N)(mp:0<M)(f:ℝ→ℝ){R e:ℝ}(rp:0<R)(ep:0≤e)
    (outside:∀x,x≤-Λ ∨ Λ≤x→f x=0)(modulus:∀x∈Set.Icc (-Λ) Λ,∀y∈Set.Icc (-Λ) Λ,|x-y|≤binWidth M→|f x-f y|≤e):
    |levelPairObservable K w f R-levelPairSample K w (levelSampleTag K mp w) (fun k=>f (binBase k)) R|≤e*levelProbeBound K R:=by
  let q:=levelSampleTag K mp w;let x:=levelRadialX K w;let r:=rpart w;let g:=fun k:Fin M=>f (binBase k)
  let P:=fun i j:Fin N=>probe R |r i-r j|
  have md(i:Fin N):|f (x i)-taggedWeight q g i|≤e:=by
    cases h:q i with
    |none=>have z:=outside (x i) (chart_outside mp h);simp [taggedWeight,h,z,ep]
    |some k=>
      have z:=chart_inside mp h
      have hd:|x i-binBase k|≤binWidth M:=by apply abs_le.mpr;constructor <;>linarith [z.1,z.2,(width_pos mp).le]
      simpa [taggedWeight,h,g] using modulus (x i) (inside_tag mp h) (binBase k) (base_inside k) hd
  have p(i j:Fin N):0≤P i j:=probe_nonneg rp.le (abs_nonneg _)
  let F:=fun i j:Fin N=>f (x i)*P i j-taggedWeight q g i*P i j
  have cmp(i j:Fin N):|F i j|≤e*P i j:=by unfold F;rw [←sub_mul,abs_mul,abs_of_nonneg (p i j)];exact mul_le_mul_of_nonneg_right (md i) (p i j)
  have u:|(∑i,∑j,F i j)|≤e*∑i,∑j,P i j:=by
    apply (abs_sum_le_sum_abs _ _).trans;rw [mul_sum];apply sum_le_sum;intro i _;apply (abs_sum_le_sum_abs _ _).trans;rw [mul_sum];exact sum_le_sum (fun j _=>cmp i j)
  have v:=div_le_div_of_nonneg_right u (show 0≤(N:ℝ)*(K:ℝ)*levelWidth K N by unfold levelWidth;positivity)
  have e1:(∑i,∑j,F i j)=(∑i,∑j,f (x i)*P i j)-(∑i,∑j,taggedWeight q g i*P i j):=by simp only [F,sum_sub_distrib]
  have ea (z:ℝ):|z|/((N:ℝ)*(K:ℝ)*levelWidth K N)=|z/((N:ℝ)*(K:ℝ)*levelWidth K N)|:=by rw [abs_div,abs_of_nonneg (by unfold levelWidth;positivity : 0≤(N:ℝ)*(K:ℝ)*levelWidth K N)]
  rw [e1,ea,sub_div] at v
  have h:=level_all_pair_bound kp S np rp
  change (∑i,∑j,1*P i j)/((N:ℝ)*(K:ℝ)*levelWidth K N)≤levelProbeBound K R at h;simp only [one_mul] at h
  change |(∑i,∑j,f (x i)*P i j)/_- (∑i,∑j,taggedWeight q g i*P i j)/_|≤_
  apply v.trans;rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left h ep

#print axioms level_pair_interpolate
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
