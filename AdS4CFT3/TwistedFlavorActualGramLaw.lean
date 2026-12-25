import AdS4CFT3.TwistedFlavorGridMeasureError
/-! # Exact original microscopic Gram law at a nonuniform four-flavor saddle

For every fixed microscopic R>0 the full ordered-color compact radial
pair statistic tends to R³/3 times the *square* of the physical radial
density integrated over the macroscopic coordinate. This is a two-color
statement on the true finite Bethe solution; it does not follow just from
weak one-body convergence.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology

def squaredProfile (D:Charges) (k:ℝ) := ∫t:ℝ,(rhoLevel D k t)^2

theorem genuine_histogram_variation {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) {ε:ℝ} (ep:0<ε) :
    let D:=sortedD p η
    ∀ᶠ M:ℕ in atTop,∀ (dp:0<step D k M) (C:Tags D k M) {N:ℕ},0<N → (M:ℝ)^5≤sqrt N →
      ∀w:Point N,Baryonic.State p (levelTime k hk) η w →
      |histSquare (occTag D k dp w) (step D k M) M-squaredProfile D k|<ε ∧
      histTV (step D k M) ((M:ℝ)/sqrt N) (binMass (occTag D k dp w)) (fun j=>rhoLevel D k (C.c j))<ε := by
  intro D
  let W:=gridWidth D k;let g:=strictP D;let J:=squaredProfile D k
  let A:=(|densityBudget D k|+1)/g
  let errSq:=fun M:ℕ=>A/(M:ℝ)
  let errDen:=fun M:ℕ=>1/W^2/(M:ℝ)
  have H:D.positive:=sorted_pos h;have ord:=sorted_order p η
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  obtain ⟨ab,cd⟩:=strict_sorted_doublets η ha hb
  have wp:0<W:=sub_pos.mpr (start_lt_stop H ord kp)
  have gp:0<g:=strictP_pos H ab cd
  have ap:0<A:=div_pos (by positivity) gp
  have eo:Tendsto errSq atTop (𝓝 0):=tendsto_const_div_atTop_nhds_zero_nat A
  have do':Tendsto errDen atTop (𝓝 0):=tendsto_const_div_atTop_nhds_zero_nat (1/W^2)
  have root:Tendsto (fun M:ℕ=>sqrt (errSq M*(|J|+1))) atTop (𝓝 0):=by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp (eo.mul_const (|J|+1))
  have total:Tendsto (fun M:ℕ=>errDen M+errSq M+2*sqrt (errSq M*(|J|+1))) atTop (𝓝 0):=by
    simpa using (do'.add eo).add (root.const_mul 2)
  have rs:Continuous (fun t=>(rhoLevel D k t)^2):=(strict_density_cont H ab cd kp).pow 2
  have z(t:ℝ)(out:t<start D k ∨ stop D k≤t):(rhoLevel D k t)^2=0:=by rw [outside_zero H ord kp out];norm_num
  have tags:=tags_integrate_continuous H ord kp rs (sq_integrable H ord kp) z
    (lt_min zero_lt_one (half_pos ep))
  filter_upwards [eventually_gt_atTop (0:ℕ),tags,total.eventually_lt_const (half_pos ep)] with M hm quad small
  intro dp C N hn dom w S
  let δ:=step D k M;let m:ℝ:=M;let d:=sqrt N;let q:=occTag D k dp w
  let ν:=binMass q;let v:=fun j=>rhoLevel D k (C.c j)
  let G:=tagSquare δ v;let E:=sqDensityLoss δ ν v;let F:=flatSquare δ ν
  have mp:0<m:=by change 0<(M:ℝ);exact_mod_cast hm
  have dpos:0<d:=sqrt_pos.mpr (by exact_mod_cast hn)
  have qd:|G-J|<min 1 (ε/2):=quad C
  have q1:= (abs_lt.mp (qd.trans_le (min_le_left ..))).2
  have gg:G≤|J|+1:=by linarith only [q1,le_abs_self J]
  have g0:0≤G:=sum_nonneg (fun j _=>mul_nonneg dp.le (sq_nonneg _))
  have e0:0≤E:=sum_nonneg (fun j _=>div_nonneg (sq_nonneg _) dp.le)
  have ec:E≤errSq M:=by
    change E≤((|densityBudget D k|+1)/g)/m
    rw [le_div_iff₀ mp,le_div_iff₀ gp]
    have x:=growing_occupancy_loss hk hm hn h S dom dp C
    change m*g*E≤densityBudget D k at x
    linarith only [x,le_abs_self (densityBudget D k)]
  have cc:|F-G|≤errSq M+2*sqrt (errSq M*(|J|+1)):=by
    have x:=square_hist_error dp ν v
    have root':=sqrt_le_sqrt (mul_le_mul ec gg g0 (e0.trans ec))
    change |F-G|≤E+2*sqrt (E*G) at x
    linarith
  have sh:=hist_denominator_shift hn q dp mp.le
  have denCap:m*(m/d)/δ^2≤errDen M:=by
    change m*(m/d)/(W/m)^2≤1/W^2/m
    field_simp [wp.ne',mp.ne',dpos.ne']
    nlinarith only [dom]
  have fs:|histSquare q δ M-F|≤errDen M:=by
    rw [abs_sub_comm,abs_of_nonneg sh.1]
    exact sh.2.trans denCap
  have fin:=((abs_sub_le (histSquare q δ M) F J).trans
    (add_le_add_right (abs_sub_le F G J) _)).trans (add_le_add fs (add_le_add cc (le_refl (|G-J|))))
  change errDen M+errSq M+2*sqrt (errSq M*(|J|+1))<ε/2 at small
  constructor
  · linarith only [fin,qd.trans_le (min_le_right ..),small]
  · have tv:=quadratic_total_variation dp (div_nonneg mp.le dpos.le) ν v
    rw [sum_sub_distrib] at tv
    change histTV δ (m/d) ν v≤F-histSquare q δ M+E+2*sqrt (E*G) at tv
    have rr:=sqrt_le_sqrt (mul_le_mul ec gg g0 (e0.trans ec))
    linarith only [tv,rr,sh.2.trans denCap,ec,small,ep]

theorem histogram_matches_squared_density {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) {ε:ℝ} (ep:0<ε) :
    let D:=sortedD p η
    ∀ᶠ M:ℕ in atTop,∀ (dp:0<step D k M) (C:Tags D k M) {N:ℕ},0<N → (M:ℝ)^5≤sqrt N →
      ∀w:Point N,Baryonic.State p (levelTime k hk) η w →
      |histSquare (occTag D k dp w) (step D k M) M-squaredProfile D k|<ε := by
  intro D
  filter_upwards [genuine_histogram_variation hk ha hb h ep] with M H
  intro dp C N hn dom w S
  exact (H dp C hn dom w S).1

theorem genuine_quadratic_pair_law {k:ℕ} (hk:0<k) {p:Region} {η R:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (rp:0<R)
    (w:∀N,Point N) (S:∀N,Baryonic.State p (levelTime k hk) η (w N)) :
    Tendsto (fun N=>fullGram (w N) R) atTop (𝓝 (squaredProfile (sortedD p η) k*probeMoment R)) := by
  let D:=sortedD p η;let pm:=probeMoment R;let K:=gramRate p R;let U:=quantitativeGridCap D k
  have mp:0<pm:=by dsimp [pm,probeMoment];positivity
  have kp:0<K:=gramRate_pos ha hb R
  have H:=sorted_pos h;have ord:=sorted_order p η
  have lev:0<(k:ℝ):=by exact_mod_cast hk
  apply Metric.tendsto_nhds.mpr;intro ε ep
  have small:=histogram_matches_squared_density hk ha hb h (show 0<ε/(2*pm) by positivity)
  have tend:Tendsto (fun M:ℕ=>U/K/(M:ℝ)) atTop (𝓝 0):=tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨M,hm,rM,hist,slack⟩:=((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop R |>.and
    (small.and (tend.eventually_lt_const (half_pos ep))))).exists
  have m0:0<(M:ℝ):=by exact_mod_cast hm
  have m1:1≤(M:ℝ):=by exact_mod_cast hm
  have dp:=step_pos H ord lev hm
  obtain ⟨C⟩:=tags_exist H ord lev hm
  have sn:Tendsto (fun N:ℕ=>sqrt (N:ℝ)) atTop atTop:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),sn.eventually_ge_atTop ((M:ℝ)^5)] with N hn dom
  let q:=occTag D k dp (w N);let δ:=step D k M
  let G:=fullGram (w N) R;let Q:=histSquare q δ M
  have ref:=true_gram_reference ha hb hk hm hn h (S N) m1 rp rM dp C
  have ub:=growing_mesh_slack hk hm hn h (S N) dom
  have gain:G-Q*pm≤U/K/(M:ℝ):=by
    rw [le_div_iff₀ m0,le_div_iff₀ kp]
    have b:=mul_le_mul_of_nonneg_left ref.2 m0.le
    change (M:ℝ)*(K*(G-Q*pm))≤_ at b
    linarith only [b,ub]
  have zero:0≤G-Q*pm:=ref.1
  have ht:|Q-squaredProfile D k|<ε/(2*pm):=hist dp C hn dom (w N) (S N)
  have dif:|Q*pm-squaredProfile D k*pm|<ε/2:=by
    rw [←sub_mul,abs_mul,abs_of_pos mp]
    have eq:(ε/(2*pm))*pm=ε/2:=by field_simp [mp.ne']
    exact (mul_lt_mul_of_pos_right ht mp).trans_eq eq
  rw [Real.dist_eq]
  change |G-squaredProfile D k*pm|<ε
  have tri:=abs_sub_le G (Q*pm) (squaredProfile D k*pm)
  rw [abs_of_nonneg zero] at tri
  linarith only [tri,gain,slack,dif]
#print axioms histogram_matches_squared_density
#print axioms genuine_quadratic_pair_law
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
