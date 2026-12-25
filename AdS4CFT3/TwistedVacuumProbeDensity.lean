import AdS4CFT3.TwistedVacuumProbeMesh
import AdS4CFT3.TwistedVacuumAngleSamples
/-! # Quadratic bin densities and interpolation of microscopic pair tests
These estimates transfer the sharp saddle coercivity to bulk observables
without presupposing any microscopic homogeneity of the Bethe roots. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Filter Finset
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
theorem supported_weights {B:ℝ}(bp:0≤B)(hb:B<Λ)(f:ℝ→ℝ)(fb:∀x,f x∈Set.Icc 0 1)(supp:∀x,B < |x|→f x=0):
    0<weight B ∧ (∀x,f x≤(weight B)⁻¹*weight x) ∧ (∀x,f x^2≤(weight B)⁻¹*weight x) ∧
    (∀x,0<f x→|b x|≤Real.pi/4-lineSlope*(Λ-B)) ∧ (∀x,x≤-Λ ∨ Λ≤x→f x=0):=by
  have bpos:0<weight B:=mass_pos ⟨by linarith [L_pos],hb⟩
  have lo(x:ℝ)(hx:|x|≤B):weight B≤weight x:=by
    have h:=abs_le.mp hx
    unfold weight;rw [mass_inside (by linarith [L_pos]:-Λ≤B) hb.le,mass_inside (by linarith [h.1]:-Λ≤x) (by linarith [h.2]:x≤Λ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have t:=sq_le_sq₀ (abs_nonneg x) bp;have a:=t.mpr hx;rw [sq_abs] at a;linarith
  have lin(x:ℝ):f x≤(weight B)⁻¹*weight x:=by
    by_cases h:|x|≤B
    · have H:=mul_le_mul_of_nonneg_left (lo x h) (inv_nonneg.mpr bpos.le);rw [inv_mul_cancel₀ bpos.ne'] at H;exact (fb x).2.trans H
    · rw [supp x (lt_of_not_ge h)];exact mul_nonneg (inv_nonneg.mpr bpos.le) (weight_nonneg x)
  refine ⟨bpos,lin,fun x=>?_,fun x fx=>?_,fun x hx=>?_⟩
  · have t:=fb x;nlinarith [lin x,mul_nonneg t.1 (sub_nonneg.mpr t.2)]
  · have bx:|x|≤B:=by by_contra! hn;rw [supp x hn] at fx;linarith
    have a:=abs_le.mp bx;rw [b_inside (by linarith [a.1]) (by linarith [a.2])]
    have eq:x/(2*sqrt 2)=lineSlope*x:=by unfold lineSlope;ring
    rw [eq,abs_mul,abs_of_pos lineSlope_pos,←edge_angle];linarith [mul_le_mul_of_nonneg_left bx lineSlope_pos.le]
  · apply supp;rcases hx with h|h
    · linarith [neg_le_abs x]
    · linarith [le_abs_self x]
def meshSquareError (C:ℝ)(M:ℕ):ℝ:=C*(binWidth M*(Real.pi/4+1))+2*rho0*Real.sqrt ((2*Λ*C)*(binWidth M*(Real.pi/4+1)))
theorem meshSquareError_lim (C:ℝ):Tendsto (meshSquareError C) atTop (𝓝 0):=by
  have h:=meshwidth_vanishes.mul_const (Real.pi/4+1)
  change Tendsto (fun M:ℕ=>C*(binWidth M*(Real.pi/4+1))+2*rho0*Real.sqrt ((2*Λ*C)*(binWidth M*(Real.pi/4+1)))) atTop (𝓝 0)
  simpa using (h.const_mul C).add (((h.const_mul (2*Λ*C)).sqrt).const_mul (2*rho0))
theorem square_grid_bound {M N:ℕ}(hM:0<M)(w:Point N)(f:ℝ→ℝ){C:ℝ}(cp:0≤C)
    (fp:∀x,0≤f x)(lin:∀x,f x≤C*weight x)(quad:∀x,f x^2≤C*weight x)
    (loss:sampledLoss hM w≤binWidth M*(Real.pi/4+1)):
    |squareSample (sampleTag hM w) (fun k=>f (binBase k)) (binWidth M)-rho0*gridMean M f|≤meshSquareError C M:=by
  let δ:=binWidth M;let ν:=binMass (sampleTag hM w);let D:=fun k:Fin M=>f (binBase k)*δ*(ν k/δ-rho0)^2
  have dp:0<δ:=width_pos hM;have mp:0<(M:ℝ):=by exact_mod_cast hM
  have nrm:δ*rho0=1/(M:ℝ):=by unfold δ binWidth rho0 AdS4CFT3.TwistedContinuumCertificate.L;field_simp [mp.ne',Real.pi_ne_zero,show Real.sqrt 2≠0 by positivity] <;>nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤2)]
  have dz:0≤∑k,D k:=sum_nonneg fun k _=>mul_nonneg (mul_nonneg (fp _) dp.le) (sq_nonneg _)
  have dt:(∑k,D k)≤C*sampledLoss hM w:=by
    unfold sampledLoss;rw [Finset.mul_sum];apply sum_le_sum;intro k _
    have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (lin (binBase k)) dp.le) (sq_nonneg (ν k/δ-rho0))
    unfold D cellLoss;change _≤C*(δ*weight (binBase k)*(ν k/δ-rho0)^2);linarith
  have ed:squareSample (sampleTag hM w) (fun k=>f (binBase k)) δ-rho0*gridMean M f=(∑k,D k)+2*rho0*(binMean hM w f-gridMean M f):=by
    unfold squareSample binMean gridMean;rw [mul_sub,Finset.sum_div,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl;intro k _;dsimp only [D];change f (binBase k)*(ν k^2/δ)-rho0*(f (binBase k)/(M:ℝ))=f (binBase k)*δ*(ν k/δ-rho0)^2+(2*rho0*(ν k*f (binBase k))-2*rho0*(f (binBase k)/(M:ℝ)))
    rw [show f (binBase k)/(M:ℝ)=(δ*rho0)*f (binBase k) by rw [nrm];ring];field_simp [dp.ne'] <;>ring
  have pos:0≤2*Λ*C:=by positivity [L_pos]
  have quadB:=(weighted_grid N M hM w f cp quad).trans (mul_le_mul_of_nonneg_left loss pos)
  have hx:|binMean hM w f-gridMean M f|≤sqrt ((2*Λ*C)*(δ*(Real.pi/4+1))):=by rw [←Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt quadB
  rw [ed];apply (abs_add_le ..).trans;rw [abs_of_nonneg dz,abs_mul,abs_of_nonneg (by positivity [rho0_pos]:0≤2*rho0)]
  exact add_le_add (dt.trans (mul_le_mul_of_nonneg_left loss cp)) (mul_le_mul_of_nonneg_left hx (by positivity [rho0_pos]))
theorem pair_interpolate {N M:ℕ}{w:Point N}(S:State 1 w)(np:0<N)(mp:0<M)(f:ℝ→ℝ){R e:ℝ}(rp:0<R)(ep:0≤e)
    (outside:∀x,x≤-Λ ∨ Λ≤x→f x=0)(modulus:∀x∈Set.Icc (-Λ) Λ,∀y∈Set.Icc (-Λ) Λ,|x-y|≤binWidth M→|f x-f y|≤e):
    |pairObservable w f R-pairSample w (sampleTag mp w) (fun k=>f (binBase k)) R|≤e*probeBound R:=by
  let q:=sampleTag mp w;let x:=radialX w;let r:=rpart w;let g:=fun k:Fin M=>f (binBase k)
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
  have v:=div_le_div_of_nonneg_right u (show 0≤(N:ℝ)*Real.sqrt N by positivity)
  have e1:(∑i,∑j,F i j)=(∑i,∑j,f (x i)*P i j)-(∑i,∑j,taggedWeight q g i*P i j):=by simp only [F,sum_sub_distrib]
  have ea (z:ℝ):|z|/((N:ℝ)*Real.sqrt N)=|z/((N:ℝ)*Real.sqrt N)|:=by rw [abs_div,abs_of_nonneg (by positivity : 0≤(N:ℝ)*Real.sqrt N)]
  rw [e1,ea,sub_div] at v
  have h:=all_pair_bound S np rp
  change (∑i,∑j,1*P i j)/((N:ℝ)*Real.sqrt N)≤probeBound R at h;simp only [one_mul] at h
  change |(∑i,∑j,f (x i)*P i j)/_- (∑i,∑j,taggedWeight q g i*P i j)/_|≤_
  apply v.trans;rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left h ep
#print axioms square_grid_bound
#print axioms pair_interpolate
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

