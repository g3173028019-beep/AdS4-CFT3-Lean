import AdS4CFT3.TwistedFlavorEmpiricalMesh
/-! # Radial convergence of coercivity-weighted tests on genuine vacua -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology
theorem supported_test_limit {k:ℕ}(hk:0<k){p:Region}{η:ℝ}(h:Independent.allowed p η)(w:∀N,Point N)
    (S:∀N,Baryonic.State p (levelTime k hk) η (w N)){g:ℝ→ℝ}(hg:Continuous g){A B:ℝ}(ap:0≤A)(bp:0≤B)(bd:∀t,|g t|≤B)
    (out:∀t,t<start (sortedD p η) k ∨ stop (sortedD p η) k≤t→g t=0)
    (wg:∀t,(g t)^2≤A*P (sortedD p η) (phaseLevel (sortedD p η) k t)):
    Tendsto (fun N=>empirical (position (w N)) g) atTop (𝓝 (average (sortedD p η) k g)):=by
  let D:=sortedD p η;have H:D.positive:=sorted_pos h;have ho:D.ordered:=sorted_order p η;have kp:0<(k:ℝ):=by exact_mod_cast hk
  let L:=stop D k-start D k;have lp:0≤L:=(sub_pos.mpr (start_lt_stop H ho kp)).le
  let v:=max D.c D.a;let V:=varCap D k;let d:=step D k
  have dl:Tendsto d atTop (𝓝 0):=step_zero D k
  have dr:Tendsto (fun M:ℕ=>Real.sqrt (L*A*((k:ℝ)*d M*v+d M))+B*d M*V) atTop (𝓝 0):=by
    have E:Tendsto (fun M:ℕ=>(k:ℝ)*d M*v+d M) atTop (𝓝 0):=by simpa using ((dl.const_mul (k:ℝ)).mul_const v).add dl
    have R:Tendsto (fun M:ℕ=>Real.sqrt (L*A*((k:ℝ)*d M*v+d M))) atTop (𝓝 0):=by simpa using ((E.const_mul (L*A)).sqrt)
    simpa using R.add ((dl.const_mul B).mul_const V)
  apply Metric.tendsto_nhds.mpr;intro ε ep;have eq:0<ε/4:=by linarith
  obtain ⟨M,hm,hed,hmn⟩:=((eventually_gt_atTop (0:ℕ)).and ((dr.eventually_lt_const eq).and (mod_fine H ho kp hg eq))).exists
  have dp:=step_pos H ho kp hm;obtain ⟨C⟩:=tags_exist H ho kp hm;have modl:=hmn C
  filter_upwards [eventually_gt_atTop (0:ℕ),true_occupancy hk hm h C dp dp] with N hn on
  let q:=occTag D k dp (w N);let b:=∑j,g (C.c j)*binMass q j;let b':=∑j,g (C.c j)*FlavorCertificate.weight D k j
  have one:|empirical (position (w N)) g-b|≤ε/4:=empirical_round hm hn dp _ C g out eq.le modl
  have two:=weighted_tag H ho kp hm C (binMass q) g ap bp bd wg
  change |b-b'|≤Real.sqrt (L*A*occCost D k dp C (w N))+B*d M*V at two
  have q0:occCost D k dp C (w N)≤(k:ℝ)*d M*v+d M:=on _ (S N)
  have er:Real.sqrt (L*A*occCost D k dp C (w N))≤Real.sqrt (L*A*((k:ℝ)*d M*v+d M)):=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left q0 (mul_nonneg lp ap))
  have mid:|b-b'|<ε/4:=two.trans_lt (lt_of_le_of_lt (add_le_add er le_rfl) hed)
  have last:|b'-average D k g|≤ε/4:=by rw [abs_sub_comm];exact continuum_round H ho kp hm C hg bd modl
  rw [Real.dist_eq];calc
    |empirical (position (w N)) g-average D k g|≤|empirical (position (w N)) g-b|+|b-b'|+|b'-average D k g|:=by
      exact (abs_sub_le _ b' _).trans (add_le_add (abs_sub_le _ b _) le_rfl)
    _<ε:=by linarith
#print axioms supported_test_limit
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
