import AdS4CFT3.HydroElectricRNChargedEntropyEndpoints

/-! # The ordinary integral of physical-front entropy production
The canonical current approaches equilibrium on both sides; its strictly
positive local production is integrable, with no convergence input. -/
noncomputable section
set_option maxHeartbeats 140000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

theorem physical_heating_positive {A B L R lo hi M j qL qR:ℝ} {v q:ℝ→ℝ}
    (ap:0<A) (rp:0<R) (rl:R<L) (lp:L<1) (rootL:stressAt A B L=0) (loP:0<lo) (hm:hi≤M) (hot:M^2<3)
    (F:PhysicalFront A B L R lo hi j qL qR v q) (x:ℝ) :
    0 < shearHeating A B v q x+electricHeating A B v q x := by
  have vh:=F.v_range x
  have pp:=Neutral.pressure_positive_closed ap rp rl lp rootL _ (Ioo_subset_Icc_self vh)
  have ht:=hot_slab hot (show q x∈Icc 0 M from ⟨loP.le.trans (F.q_range x).1,(F.q_range x).2.trans hm⟩)
  obtain ⟨shear,cond⟩:=nonnegative_terms (A:=A) (B:=B) (V:=v x) (Q:=q x) (d:=deriv (forceOfQ ∘ q) x)
    (rp.trans vh.1) (vh.2.trans lp) pp ht (F.shear_negative x)
  exact add_pos_of_pos_of_nonneg shear cond

theorem entropy_trajectory_limit {A B j w m:ℝ} {v q:ℝ→ℝ} {l:Filter ℝ}
    (vp:0<w) (vl:w<1) (pp:0<pressureAt A B w) (hot:m^2<3)
    (V:Tendsto v l (𝓝 w)) (Q:Tendsto q l (𝓝 m)) :
    Tendsto (fun z=>localEntropy A B j (v z) (q z)) l (𝓝 (localEntropy A B j w m)) := by
  let f:ℝ×ℝ→ℝ:=fun z=>localEntropy A B j z.1 z.2
  let g:ℝ→ℝ×ℝ:=fun z=>(v z,q z)
  have F:Tendsto f (𝓝 (w,m)) (𝓝 (f (w,m))) := (entropy_at_reservoir (A:=A) (B:=B)
    (j:=j) (v:=w) (q:=m) vp vl pp hot).tendsto
  have G:Tendsto g l (𝓝 (w,m)):=V.prodMk_nhds Q
  exact Tendsto.comp (g:=f) (f:=g) F G

theorem charged_entropy_sum {A B L R lo hi M j qL qR:ℝ} {v q:ℝ→ℝ}
    (ap:0<A) (rp:0<R) (rl:R<L) (lp:L<1) (rootL:stressAt A B L=0) (loP:0<lo) (hm:hi≤M) (hot:M^2<3)
    (qLeft:qL∈Icc lo hi) (qRight:qR∈Icc lo hi) (F:PhysicalFront A B L R lo hi j qL qR v q) :
    let total:=fun x=>shearHeating A B v q x+electricHeating A B v q x
    Integrable total ∧ (∫x:ℝ,total x)=localEntropy A B j R qR-localEntropy A B j L qL ∧
      0<localEntropy A B j R qR-localEntropy A B j L qL := by
  let S:=fun z:ℝ=>localEntropy A B j (v z) (q z)
  let G:=fun x:ℝ=>shearHeating A B v q x+electricHeating A B v q x
  have PP:=Neutral.pressure_positive_closed ap rp rl lp rootL
  have htL:=hot_slab hot (show qL∈Icc 0 M from ⟨loP.le.trans qLeft.1,qLeft.2.trans hm⟩)
  have htR:=hot_slab hot (show qR∈Icc 0 M from ⟨loP.le.trans qRight.1,qRight.2.trans hm⟩)
  apply positive_entropy_budget (S:=S) (G:=G) (L:=localEntropy A B j L qL) (R:=localEntropy A B j R qR)
  · exact front_entropy_derivative (A:=A) (B:=B) (L:=L) (R:=R) (lo:=lo) (hi:=hi) (M:=M) (j:=j)
      (qL:=qL) (qR:=qR) (v:=v) (q:=q) ap rp rl lp rootL loP hm hot F
  · exact physical_heating_positive (A:=A) (B:=B) (L:=L) (R:=R) (lo:=lo) (hi:=hi) (M:=M) (j:=j)
      (qL:=qL) (qR:=qR) (v:=v) (q:=q) ap rp rl lp rootL loP hm hot F
  · exact entropy_trajectory_limit (A:=A) (B:=B) (j:=j) (w:=L) (m:=qL) (v:=v) (q:=q) (l:=atBot)
      (rp.trans rl) lp (PP L ⟨rl.le,le_rfl⟩) htL F.v_left F.q_left
  · exact entropy_trajectory_limit (A:=A) (B:=B) (j:=j) (w:=R) (m:=qR) (v:=v) (q:=q) (l:=atTop)
      rp (rl.trans lp) (PP R ⟨le_rfl,rl.le⟩) htR F.v_right F.q_right

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
