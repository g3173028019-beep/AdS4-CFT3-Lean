import AdS4CFT3.RenyiAction
import AdS4CFT3.RenyiMatrixModel
import AdS4CFT3.Gravity
/-! # Branched S³ supersymmetric Rényi entropy and the charged AdS₄ saddle
The hyperbolic area regulator and bulk radial regulator move independently.
This is the universal finite part with R background, not the conventional
Rényi entropy or the exact finite-N partition function. -/
noncomputable section
namespace AdS4CFT3.Renyi
open Real Filter Set MeasureTheory
open scoped Topology
/-- Hyperbolic disk area minus the full boundary circumference. -/
def Harea(U:ℝ):=2*π*((∫u in (0:ℝ)..U,sinh u)-sinh U)
lemma Harea_eq(U:ℝ):Harea U=2*π*(exp (-U)-1):=by
  unfold Harea;rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>hasDerivAt_cosh u) (continuous_sinh.intervalIntegrable ..),cosh_zero,←cosh_sub_sinh];ring
lemma Harea_limit:Tendsto Harea atTop (𝓝 (-2*π)):=by
  have he:=tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G:=ℝ))
  have h:=(he.sub_const 1).const_mul (2*π)
  convert h.congr (fun U=>(Harea_eq U).symm) using 2 <;> norm_num
def totalCut(q L G:ℝ)(p:ℝ×ℝ):=2*π*q*Harea p.2*L^2/(8*π*G)*regulated (charge (h q)) (charge (h q)) (h q) p.1
def roundF(L G:ℝ):=π*L^2/(2*G)
def factorF(q:ℝ):=(q+1)^2/(4*q)
/-- Two genuine independent cutoff limits. -/
theorem smooth_action {q:ℝ}(hq:0<q)(L G:ℝ):
    Tendsto (totalCut q L G) (atTop ×ˢ atTop) (𝓝 (factorF q*roundF L G)):=by
  let H:=h q
  have hp:=horizon_pos hq
  have hB:=cutoff_limit (charge H) (charge H) hp
  have he: -H^3+charge H+charge H^2/H= -H^2:=by unfold charge;field_simp [hp.ne'] <;> ring
  rw [he] at hB
  have hA:Tendsto (fun p:ℝ×ℝ=>Harea p.2) (atTop ×ˢ atTop) (𝓝 (-2*π)):=Harea_limit.comp tendsto_snd
  have hR:Tendsto (fun p:ℝ×ℝ=>regulated (charge H) (charge H) H p.1) (atTop ×ˢ atTop) (𝓝 (-H^2)):=hB.comp tendsto_fst
  have ht:=((hA.const_mul (2*π*q)).mul_const (L^2)).div_const (8*π*G) |>.mul hR
  have hh:2*π*q*(-2*π)*L^2/(8*π*G)*(-H^2)=factorF q*roundF L G:=by dsimp [H,h,factorF,roundF];by_cases hg:G=0 <;> simp [hg];field_simp [pi_ne_zero,hq.ne'] <;> ring
  rw [←hh];exact ht
def renyi(F:ℝ→ℝ)(q:ℝ):=(F q-q*F 1)/(q-1)
def finitePart(q F₁:ℝ):= -(3*q+1)/(4*q)*F₁
lemma replica_sub {q:ℝ}(hq:0<q)(h1:q≠1)(F₁:ℝ):
    renyi (fun r=>factorF r*F₁) q=finitePart q F₁:=by
  unfold renyi factorF finitePart
  field_simp [hq.ne',sub_ne_zero.mpr h1] <;> ring
lemma smooth_one(F₁:ℝ):Tendsto (fun q=>renyi (fun r=>factorF r*F₁) q) (𝓝[≠] 1) (𝓝 (-F₁)):=by
  have hc:ContinuousAt (fun q=>finitePart q F₁) 1:=by unfold finitePart;fun_prop (disch:=norm_num)
  have he:finitePart 1 F₁= -F₁:=by unfold finitePart;ring
  rw [←he];apply (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=({1}:Set ℝ)ᶜ))).congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:0<(1:ℝ)))] with q hq hp
  exact (replica_sub hp hq F₁).symm
lemma m2_scale {k N:ℕ} (hk:0<k) {R ell:ℝ}(hR:0<R)(he:0<ell)
    (hflux:(6/R)*(R^7*Gravity.unitLensVolume k)=(2*π*ell)^6*N):
    roundF (R/2) (Gravity.reducedNewton ell R k)=((N:ℝ)*sqrt N)*(π*sqrt (2*(k:ℝ))/3):=by
  rw [roundF,Gravity.m2_classical_coefficient hk hR he hflux]
  have hn:(0:ℝ)≤N:=by positivity
  have hs:sqrt ((N:ℝ)^3)=(N:ℝ)*sqrt N:=by rw [pow_succ,sqrt_mul (sq_nonneg _),sqrt_sq hn]
  rw [sqrt_mul (by positivity:0≤2*(k:ℝ)),hs];ring
/-- Independently derived bulk cutoff × flux quantization = localized continuum saddle. -/
theorem action_dictionary {k N:ℕ}(hk:0<k){R ell q:ℝ}(hR:0<R)(he:0<ell)(hq:0<q)
    (hflux:(6/R)*(R^7*Gravity.unitLensVolume k)=(2*π*ell)^6*N):
    Tendsto (totalCut q (R/2) (Gravity.reducedNewton ell R k)) (atTop ×ˢ atTop)
      (𝓝 (((N:ℝ)*sqrt N)*Matrix.value k q)):=by
  have hg:=smooth_action hq (R/2) (Gravity.reducedNewton ell R k)
  rw [m2_scale hk hR he hflux] at hg
  rw [Matrix.ellipsoid_value (by exact_mod_cast hk) hq];unfold factorF at hg
  convert hg using 2 <;> ring
theorem replica_dictionary {k:ℕ}(hk:0<k){q:ℝ}(hq:0<q)(h1:q≠1):
    renyi (Matrix.value k) q=finitePart q (π*sqrt (2*(k:ℝ))/3):=by
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  unfold renyi;rw [Matrix.ellipsoid_value hk' hq,Matrix.ellipsoid_value hk' (by norm_num:0<(1:ℝ))]
  exact replica_sub hq h1 _
end AdS4CFT3.Renyi
