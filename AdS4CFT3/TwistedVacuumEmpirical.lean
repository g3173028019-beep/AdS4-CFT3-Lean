import AdS4CFT3.TwistedVacuumValueLimit
import AdS4CFT3.TwistedClassicalSum
/-! # Empirical radial observables of the true finite vacuum
A square-weighted Cauchy bound transfers the proved cell loss to any
bounded-by-kernel test. The comparison treats arbitrary continuous
moduli, not just polynomials on the trial profile. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Set Filter Real MeasureTheory
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def quantileMap (t:ℝ):ℝ:= -Λ+(2*Λ)*t
def uniformAverage (f:ℝ→ℝ):ℝ:=∫t in Set.Ico (0:ℝ) 1,f (quantileMap t)
def radialAverage {N:ℕ}(w:Point N)(f:ℝ→ℝ):ℝ:=(∑i,f (radialX w i))/(N:ℝ)
def gridMean (M:ℕ)(f:ℝ→ℝ):ℝ:=(∑k:Fin M,f (binBase k))/(M:ℝ)
def binMean {N M:ℕ}(hM:0<M)(w:Point N)(f:ℝ→ℝ):ℝ:=∑k:Fin M,binMass (sampleTag hM w) k*f (binBase k)
def weight (x:ℝ):ℝ:=m (2*b x)
theorem weight_nonneg (x:ℝ):0≤weight x:=mass_nonneg x
theorem weight_cont:Continuous weight:=by unfold weight m b;fun_prop
theorem quantile_cont:Continuous quantileMap:=by unfold quantileMap;fun_prop
theorem quantile_inside {t:ℝ}(a:t∈Set.Ioo 0 1):quantileMap t∈Set.Ioo (-Λ) Λ:=by
  unfold quantileMap;constructor <;>nlinarith [mul_pos L_pos a.1,mul_pos L_pos (sub_pos.mpr a.2)]
theorem uniform_grid_limit (f:ℝ→ℝ)(hf:Continuous f):Tendsto (fun M:ℕ=>gridMean M f) atTop (𝓝 (uniformAverage f)):=by
  have lim:=left_quantile_riemann (hf.comp quantile_cont).continuousOn
  apply lim.congr';filter_upwards [] with M
  have base(k:Fin M):binBase k=quantileMap (origin M k):=by unfold binBase binWidth quantileMap origin;ring
  simp only [gridMean,base,Function.comp_apply];rw [Fin.sum_univ_eq_sum_range (fun i=>f (quantileMap (origin M i))) M];ring
theorem inside_tag {M:ℕ}(mp:0<M){x:ℝ}{k:Fin M}(h:chartBin mp x=some k):x∈Set.Icc (-Λ) Λ:=by
  unfold chartBin at h;split at h
  · rename_i hx;exact ⟨hx.1,hx.2.le⟩
  · simp at h
theorem bin_linear_error {N M:ℕ}(hN:0<N)(hM:0<M)(w:Point N)(f:ℝ→ℝ)
    (outside:∀x,x≤-Λ ∨ Λ≤x→f x=0){e:ℝ}(ep:0≤e)
    (modulus:∀x∈Set.Icc (-Λ) Λ,∀y∈Set.Icc (-Λ) Λ,|x-y|≤binWidth M→|f x-f y|≤e):
    |radialAverage w f-binMean hM w f|≤e:=by
  let q:=sampleTag hM w;let x:=radialX w
  let g:=fun (i:Fin N)=>match q i with |none=>(0:ℝ)|some k=>f (binBase k)
  have o(i:Fin N)(hi:i∈binFiber q none):g i=0:=by have h:q i=none:=(mem_filter.mp hi).2;simp [g,h]
  have v(k:Fin M)(i:Fin N)(hi:i∈binFiber q (some k)):g i=f (binBase k):=by have h:q i=some k:=(mem_filter.mp hi).2;simp [g,h]
  have avg:(∑i,g i)/(N:ℝ)=binMean hM w f:=by
    have spl:=split_bins q g
    rw [sum_eq_zero (fun i hi=>o i hi),zero_add] at spl
    have id(k:Fin M):(∑i∈binFiber q (some k),g i)=((binFiber q (some k)).card:ℝ)*f (binBase k):=by
      rw [sum_congr rfl (fun i hi=>v k i hi),sum_const,nsmul_eq_mul]
    simp_rw [id] at spl;rw [←spl,Finset.sum_div];apply sum_congr rfl;intro k _
    change (((binFiber q (some k)).card:ℝ)*f (binBase k))/(N:ℝ)=(((binFiber q (some k)).card:ℝ)/(N:ℝ))*f (binBase k);ring
  have dif(i:Fin N):|f (x i)-g i|≤e:=by
    cases h:q i with
    |none =>
      have z:=outside (x i) (chart_outside hM h)
      simp [g,h,z,ep]
    |some k=>
      have z:=chart_inside hM h
      have hd:|x i-binBase k|≤binWidth M:=by apply abs_le.mpr;constructor <;>linarith [z.1,z.2,(width_pos hM).le]
      simpa [g,h] using modulus (x i) (inside_tag hM h) (binBase k) (base_inside k) hd
  have np:0<(N:ℝ):=by exact_mod_cast hN
  unfold radialAverage;rw [←avg,←sub_div,←sum_sub_distrib,abs_div,abs_of_pos np,div_le_iff₀ np]
  have D:=sum_le_sum (s:=univ) (fun i _=>dif i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at D
  exact (abs_sum_le_sum_abs _ _).trans (by rw [mul_comm];exact D)
theorem weighted_grid (N M:ℕ)(hM:0<M)(w:Point N)(f:ℝ→ℝ){C:ℝ}(cp:0≤C)(fc:∀x,f x^2≤C*weight x):
    (binMean hM w f-gridMean M f)^2≤(2*Λ*C)*sampledLoss hM w:=by
  let δ:=binWidth M;let q:=sampleTag hM w;let ν:=binMass q
  have mp:0<(M:ℝ):=by exact_mod_cast hM
  have dp:0<δ:=width_pos hM
  have nrm:δ*rho0=1/(M:ℝ):=by
    unfold δ binWidth rho0 AdS4CFT3.TwistedContinuumCertificate.L
    field_simp [mp.ne',Real.pi_ne_zero,show Real.sqrt 2≠0 by positivity]
    <;>nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤2)]
  let d:=fun k:Fin M=>(ν k-δ*rho0)*f (binBase k)
  have pt(k:Fin M):d k^2≤(δ*C)*cellLoss (binBase k) δ (ν k):=by
    have e:ν k-δ*rho0=δ*(ν k/δ-rho0):=by field_simp [dp.ne']
    dsimp [d];rw [e];unfold cellLoss
    have h:=mul_le_mul_of_nonneg_left (fc (binBase k)) (mul_nonneg (sq_nonneg δ) (sq_nonneg (ν k/δ-rho0)))
    change _≤_*(C*m (2*b (binBase k))) at h
    nlinarith only [h]
  have sq:=sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f:=fun _:Fin M=>δ*C) (g:=fun k=>cellLoss (binBase k) δ (ν k))
    (fun _ _=>mul_nonneg dp.le cp) (fun k _=>cell_loss_nonneg _ _ dp.le) (fun k _=>pt k)
  have e1: (∑k:Fin M,d k)=binMean hM w f-gridMean M f:=by
    unfold binMean gridMean;rw [Finset.sum_div,←sum_sub_distrib];apply sum_congr rfl;intro k _
    dsimp only [d];rw [nrm];change (ν k-1/(M:ℝ))*f (binBase k)=ν k*f (binBase k)-f (binBase k)/(M:ℝ);ring
  rw [e1] at sq;simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sq
  change _≤(M:ℝ)*(δ*C)*sampledLoss hM w at sq
  rwa [show (M:ℝ)*(δ*C)=2*Λ*C by unfold δ binWidth;field_simp [mp.ne'] <;>ring] at sq
#print axioms weighted_grid
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

