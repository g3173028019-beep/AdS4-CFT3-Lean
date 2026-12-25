import AdS4CFT3.TwistedFlavorGramAllocation
/-! # Macroscopically weighted microscopic pair law in the unequal-flavor chamber
Every bounded continuous label weight can be inserted into the genuine
all-color quadratic distance statistic. The right-hand side samples that
weight against rho_k² dt, not against rho_k dt or a uniform rectangle.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def weightedSquareProfile (D:Charges) (k:ℝ) (f:ℝ→ℝ) := ∫t:ℝ,f t*(rhoLevel D k t)^2

theorem weighted_profile_integrable {D:Charges} (H:D.positive) (ord:D.ordered) {k:ℝ}
    (kp:0<k) {f:ℝ→ℝ} (cf:Continuous f) {B:ℝ} (bd:∀x,|f x|≤B) :
    Integrable (fun t=>f t*(rhoLevel D k t)^2) :=
  (sq_integrable H ord kp).bdd_mul cf.aestronglyMeasurable (ae_of_all _ bd)

theorem actual_weighted_gram {k:ℕ} (hk:0<k) {p:Region} {η R:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (rp:0<R)
    (w:∀N,Point N) (S:∀N,Baryonic.State p (levelTime k hk) η (w N))
    {f:ℝ→ℝ} (cf:Continuous f) {B:ℝ} (bd:∀x,f x∈Set.Icc 0 B) :
    Tendsto (fun N=>siteGram (w N) R (fun i=>f (position (w N) i))) atTop
      (𝓝 (weightedSquareProfile (sortedD p η) k f*probeMoment R)) := by
  let D:=sortedD p η;let pm:=probeMoment R;let K:=gramRate p R
  let J:=squaredProfile D k*pm;let L:=|J|+1;let W:=weightedSquareProfile D k f
  have P:D.positive:=sorted_pos h;have ord:=sorted_order p η
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have mp:0<pm:=by dsimp [pm,probeMoment];positivity
  have bp:0≤B:=(bd 0).1.trans (bd 0).2
  have l0:0<L:=by dsimp [L];positivity
  have k0:0<K:=gramRate_pos ha hb R
  obtain ⟨ab,cd⟩:=strict_sorted_doublets η ha hb
  have cr:=strict_density_cont P ab cd kp
  have fb (x:ℝ):|f x|≤B:=by rw [abs_of_nonneg (bd x).1];exact (bd x).2
  let F:=fun t=>f t*(rhoLevel D k t)^2
  have Fcont:Continuous F:=cf.mul (cr.pow 2)
  have Fint:Integrable F:=weighted_profile_integrable P ord kp cf fb
  have outside(t:ℝ)(z:t<start D k ∨ stop D k≤t):F t=0:=by dsimp [F];rw [outside_zero P ord kp z];ring
  have mass:=genuine_quadratic_pair_law hk ha hb h rp w S
  have cap:∀ᶠ N:ℕ in atTop,fullGram (w N) R≤L:=
    (mass.eventually_lt_const (show J<L by dsimp [L];linarith only [le_abs_self J])).mono fun _ v=>v.le
  apply Metric.tendsto_nhds.mpr;intro ε ep
  let H:=B+L+B*pm+pm+1
  have hp:0<H:=by dsimp [H];positivity
  let e:=ε/H
  have e0:0<e:=div_pos ep hp
  have eh:e*H=ε:=by dsimp [e];field_simp [hp.ne']
  have tv:=genuine_histogram_variation hk ha hb h e0
  have quad:=tags_integrate_continuous P ord kp Fcont Fint outside e0
  have mesh:=mod_fine P ord kp cf e0
  have slack:Tendsto (fun M:ℕ=>quantitativeGridCap D k/K/(M:ℝ)) atTop (𝓝 0):=tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨M,hm,rM,Q,Z,Df,U⟩:=((eventually_gt_atTop (0:ℕ)).and
    (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop R).and
      (tv.and (quad.and (mesh.and (slack.eventually_lt_const e0)))))).exists
  let δ:=step D k M
  have dp:0<δ:=step_pos P ord kp hm
  have m1:1≤(M:ℝ):=by exact_mod_cast hm
  have mpos:0<(M:ℝ):=by exact_mod_cast hm
  obtain ⟨C⟩:=tags_exist P ord kp hm
  have sn:Tendsto (fun N:ℕ=>sqrt (N:ℝ)) atTop atTop:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),sn.eventually_ge_atTop ((M:ℝ)^5),cap] with N hn dom totalCap
  let q:=occTag D k dp (w N);let v:=fun j=>rhoLevel D k (C.c j)
  let z:=fun j=>f (C.c j);let b:=fun i=>f (position (w N) i);let ν:=binMass q;let sc:=(M:ℝ)/sqrt N
  let ref:=fun j=>ν j^2/(δ+sc)*pm
  let P0:=gramPair (w N) R;let total:=fullGram (w N) R;let V:=siteGram (w N) R b
  have cell(j:Fin M)(i:Fin N)(hi:i∈binFiber q (some j)):position (w N) i∈cellI D k j:=
    idx_inside dp ((mem_filter.mp hi).2)
  have each(j:Fin M):ref j≤∑i∈binFiber q (some j),∑l∈binFiber q (some j),P0 i l:=
    block_gram_ref hn (w N) q (base (start D k) δ) dp rp rM
      (fun j i hi=>⟨(cell j i hi).1,(cell j i hi).2.le⟩) j
  have near(j:Fin M)(i:Fin N)(hi:i∈binFiber q (some j)):|b i-z j|≤e:=Df C j _ (cell j i hi)
  have raw:=weighted_gram_sandwich q P0 ref b z e0.le bp
    (gramPair_nn _ rp.le) (fun i=>bd _) (fun j=>bd _) each near
  have refid:(∑j,ref j)=histSquare q δ M*pm:=by dsimp [ref];rw [←sum_mul];rfl
  change |V-(∑j,z j*ref j)|≤B*((∑i,∑j,P0 i j)-(∑j,ref j))+e*(∑i,∑j,P0 i j) at raw
  rw [gramPairs_total,refid] at raw
  have gain:total-histSquare q δ M*pm<e:=by
    apply lt_of_le_of_lt _ U
    rw [le_div_iff₀ mpos,le_div_iff₀ k0]
    have part:=(true_gram_reference ha hb hk hm hn h (S N) m1 rp rM dp C).2
    have a:=mul_le_mul_of_nonneg_left part mpos.le
    have b':=growing_mesh_slack hk hm hn h (S N) dom
    change (M:ℝ)*(K*(total-histSquare q δ M*pm))≤_ at a
    linarith only [a,b']
  let X:=∑j,z j*(ν j^2/(δ+sc));let Y:=∑j,δ*(z j*(v j)^2)
  have priced:(∑j,z j*ref j)=X*pm:=by dsimp [ref,X];rw [sum_mul];apply sum_congr rfl;intro j _;ring
  rw [priced] at raw
  have gB:=mul_le_mul_of_nonneg_left gain.le bp
  have lB:=mul_le_mul_of_nonneg_left totalCap e0.le
  have first:|V-X*pm|≤B*e+e*L:=by linarith only [raw,gB,lB]
  have tv':= (Q dp C hn dom (w N) (S N)).2
  have cost:=total_variation_test (δ:=δ) (sc:=sc) ν v z (fun j=>fb _)
  have mid:|X-Y|≤B*e:=cost.trans (mul_le_mul_of_nonneg_left tv'.le bp)
  have end':|Y-W|<e:=Z C
  have pr1:|X*pm-Y*pm|≤B*e*pm:=by rw [←sub_mul,abs_mul,abs_of_pos mp];exact mul_le_mul_of_nonneg_right mid mp.le
  have pr2:|Y*pm-W*pm|≤e*pm:=by rw [←sub_mul,abs_mul,abs_of_pos mp];exact mul_le_mul_of_nonneg_right end'.le mp.le
  rw [Real.dist_eq]
  change |V-W*pm|<ε
  have tri:=abs_sub_le V (X*pm) (W*pm)
  have tri':=abs_sub_le (X*pm) (Y*pm) (W*pm)
  dsimp only [H] at eh
  linarith only [first,pr1,pr2,tri,tri',e0,eh]
#print axioms actual_weighted_gram
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
