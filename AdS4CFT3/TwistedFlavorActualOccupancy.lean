import AdS4CFT3.TwistedFlavorDensityDefect
/-! # Real unequal-flavor occupancy defects at fixed mesh
The bound compares empirical bin mass with the actual three-piece
saddle density, not merely their two variational values. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Set Finset
structure Tags (D:Charges)(k:ℝ)(M:ℕ) where
  c:Fin M→ℝ
  mem:∀j,c j∈cellI D k j
  cost:(∑j,step D k M*bg D k (c j))≤μk D k/3
theorem tags_exist {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k){M:ℕ}(hm:0<M):Nonempty (Tags D k M):=by
  have dp:=step_pos H ho hk hm
  obtain ⟨c,m,v⟩:=dual_tags H ho hk dp (base (M:=M) (start D k) (step D k M)) (separated _ dp)
  exact ⟨⟨c,m,v⟩⟩
end AdS4CFT3.Twisted.FlavorCertificate
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology
def occTag {N M:ℕ}(D:Charges)(k:ℝ)(dp:0<step D k M)(w:Point N)(i:Fin N):Option (Fin M):=index (start D k) dp (position w i)
def occCost {N M:ℕ}(D:Charges)(k:ℝ)(dp:0<step D k M)(C:Tags D k M)(w:Point N):ℝ:=
  ∑j,defect D k (step D k M) (C.c j) (binMass (occTag D k dp w) j)
def frozenProbe {N M k:ℕ}(p:Region)(η:ℝ)(dp:0<step (sortedD p η) k M)(C:Tags (sortedD p η) k M)(w:Point N):ℝ:=
  probeValue k p η w (frozen (sortedD p η) k (position w) (occTag (sortedD p η) k dp w) C.c)
theorem frozen_le {N M k:ℕ}{p:Region}{η:ℝ}(hk:0<k)(hn:0<N)(h:Independent.allowed p η){w:Point N}(S:Baryonic.State p (levelTime k hk) η w)
    (dp:0<step (sortedD p η) k M)(C:Tags (sortedD p η) k M):frozenProbe p η dp C w≤vacuumValue k p η w:=
  true_test hk hn S _ (frozen_volt (sorted_pos h) (by exact_mod_cast hk) _ _ _)
theorem frozen_occupancy_lower {N M k:ℕ}{p:Region}{η:ℝ}(hk:0<k)(hm:0<M)(hn:0<N)(h:Independent.allowed p η){w:Point N}(S:Baryonic.State p (levelTime k hk) η w){T:ℝ}(ht:1≤T)
    (C:Tags (sortedD p η) k M)(dp:0<step (sortedD p η) k M):
    let D:=sortedD p η;let δ:=step D k M;let sc:=T/Real.sqrt N
    2*μk D k/3+occCost D k dp C w≤frozenProbe p η dp C w+(k:ℝ)*δ*max D.c D.a+
      sc*(μk D k/(3*δ)+(M:ℝ)*pcap D/δ^2)+(M:ℝ)*(err T/δ):=by
  intro D δ sc
  have H:D.positive:=sorted_pos h;have ho:D.ordered:=sorted_order p η;have kp:0<(k:ℝ):=by exact_mod_cast hk
  let x:=position w;let a:=start D k;let u:=base (M:=M) a δ;let q:=occTag D k dp w
  let v:=frozen D k x q C.c;let z:=fun j=>phaseLevel D k (C.c j)
  have cell(j:Fin M)(i:Fin N)(hi:i∈binFiber q (some j)):x i∈Set.Ico (u j) (u j+δ):=idx_inside dp ((mem_filter.mp hi).2)
  have near(j:Fin M)(i:Fin N)(hi:i∈binFiber q (some j)):|C.c j-x i|≤δ:=by apply abs_le.mpr;constructor <;>linarith [(cell j i hi).1,(cell j i hi).2,(C.mem j).1,(C.mem j).2]
  have out(i:Fin N)(hi:i∈binFiber q none):rhoLevel D k (x i)=0:=by
    apply outside_zero H ho kp;have e:=idx_outside (M:=M) (a:=a) (t:=x i) dp ((mem_filter.mp hi).2)
    change x i<start D k ∨ start D k+(M:ℝ)*step D k M≤x i at e;simpa only [step_end hm] using e
  have t0:0≤T:=by linarith
  have er:0≤err T:=by unfold err;positivity [Vbound_nonneg]
  have n0:0≤sc:=div_nonneg t0 (Real.sqrt_nonneg _)
  have A:=sampled_defect H ho kp hn dp (le_add_of_nonneg_right n0) er x q C.c near out C.cost
  have B:=binned_probe hk hn S q u z v dp ht (frozen_volt H kp x q C.c) (fun j=>(level_point H kp _).angle)
    (fun j i hi=>⟨(cell j i hi).1,(cell j i hi).2.le⟩) (fun j _ hi=>frozen_in D k x q C.c hi)
  have E:=A.trans B
  have G:=sum_le_sum (s:=univ) (fun j _=>defect_shift H ho kp dp n0 (bin_mass_unit hn q j) (C.c j))
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at G
  change occCost D k dp C w≤(∑j,defect D k (δ+sc) (C.c j) (binMass q j))+(M:ℝ)*(sc/δ^2*pcap D) at G
  change μk D k-(k:ℝ)*δ*max D.c D.a-(δ+sc)/δ*(μk D k/3)-(M:ℝ)*(err T/δ)+(∑j,defect D k (δ+sc) (C.c j) (binMass q j))≤frozenProbe p η dp C w at E
  have dd:δ≠0:=dp.ne'
  have I:(δ+sc)/δ*(μk D k/3)=μk D k/3+sc*(μk D k/(3*δ)):=by rw [add_div,div_self dd];ring
  rw [I] at E;linear_combination E+G
theorem genuine_occupancy_lower {N M k:ℕ}{p:Region}{η:ℝ}(hk:0<k)(hm:0<M)(hn:0<N)(h:Independent.allowed p η){w:Point N}(S:Baryonic.State p (levelTime k hk) η w){T:ℝ}(ht:1≤T)
    (C:Tags (sortedD p η) k M)(dp:0<step (sortedD p η) k M):
    let D:=sortedD p η;let δ:=step D k M;let sc:=T/Real.sqrt N
    2*μk D k/3+occCost D k dp C w≤vacuumValue k p η w+(k:ℝ)*δ*max D.c D.a+
      sc*(μk D k/(3*δ)+(M:ℝ)*pcap D/δ^2)+(M:ℝ)*(err T/δ):=by
  have e:=frozen_occupancy_lower hk hm hn h S ht C dp
  dsimp only at e ⊢;linarith only [e,frozen_le hk hn h S dp C]
theorem true_excess {M k:ℕ}{p:Region}{η:ℝ}(hk:0<k)(hm:0<M)(h:Independent.allowed p η)
    (C:Tags (sortedD p η) k M)(dp:0<step (sortedD p η) k M){ε:ℝ}(he:0<ε):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,Baryonic.State p (levelTime k hk) η w→
      occCost (sortedD p η) k dp C w+(vacuumValue k p η w-frozenProbe p η dp C w)≤(k:ℝ)*step (sortedD p η) k M*max (sortedD p η).c (sortedD p η).a+ε:=by
  let D:=sortedD p η;let δ:=step D k M
  have e:0<ε/3:=by linarith
  have tlim:Tendsto (fun T:ℝ=>(M:ℝ)*(err T/δ)) atTop (𝓝 0):=by simpa using (err_tends.div_const δ).const_mul (M:ℝ)
  obtain ⟨T,tp,ta⟩:=((eventually_ge_atTop (1:ℝ)).and (tlim.eventually_lt_const e)).exists
  have sn:Tendsto (fun N:ℕ=>Real.sqrt N) atTop atTop:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have nlim:Tendsto (fun N:ℕ=>T/Real.sqrt N*(μk D k/(3*δ)+(M:ℝ)*pcap D/δ^2)) atTop (𝓝 0):=by
    simpa using ((tendsto_const_nhds (x:=T)).div_atTop sn).mul_const (μk D k/(3*δ)+(M:ℝ)*pcap D/δ^2)
  filter_upwards [eventually_gt_atTop (0:ℕ),nlim.eventually_lt_const e,genuine_limsup hk h e] with N hn nb va;intro w S
  have ub:=va w S
  have E:=frozen_occupancy_lower hk hm hn h S tp C dp
  change 2*μk D k/3+occCost D k dp C w≤frozenProbe p η dp C w+(k:ℝ)*δ*max D.c D.a+(T/Real.sqrt N)*(μk D k/(3*δ)+(M:ℝ)*pcap D/δ^2)+(M:ℝ)*(err T/δ) at E
  change vacuumValue k p η w≤2*μk D k/3+ε/3 at ub
  change occCost D k dp C w+(vacuumValue k p η w-frozenProbe p η dp C w)≤(k:ℝ)*δ*max D.c D.a+ε;linarith
theorem true_occupancy {M k:ℕ}{p:Region}{η:ℝ}(hk:0<k)(hm:0<M)(h:Independent.allowed p η)
    (C:Tags (sortedD p η) k M)(dp:0<step (sortedD p η) k M){ε:ℝ}(he:0<ε):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,Baryonic.State p (levelTime k hk) η w→
      occCost (sortedD p η) k dp C w≤(k:ℝ)*step (sortedD p η) k M*max (sortedD p η).c (sortedD p η).a+ε:=by
  filter_upwards [eventually_gt_atTop (0:ℕ),true_excess hk hm h C dp he] with N hn E
  intro w S;linarith only [E w S,frozen_le hk hn h S dp C]
#print axioms true_occupancy
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
