import AdS4CFT3.HydroImplicitCoordinate
/-! # Uniform isolation of *all* roots at a hydrodynamic crossing
A Cauchy bound applied to the scaled polynomial with parameter-dependent
coefficients bounds every possible slope, even for roots not presumed to
lie on an analytic branch. Compactness then reduces local completeness to
the simple limiting directions. No exchange of singular limits or formal
power-series ansatz is made. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 510000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Isolate
lemma cubic{z a b c:ℂ}(e:z^3=a*z^2+b*z+c):‖z‖≤max 1 (‖a‖+‖b‖+‖c‖):=by
 by_cases sm:‖z‖≤1;exact sm.trans (le_max_left ..)
 have pos:1<‖z‖:=lt_of_not_ge sm
 have sq:1≤‖z‖^2:=one_le_pow₀ pos.le
 have zsq:‖z‖≤‖z‖^2:=by nlinarith[mul_nonneg (norm_nonneg z) (sub_nonneg.mpr pos.le)]
 have b0:‖z‖^3≤(‖a‖+‖b‖+‖c‖)*‖z‖^2:=calc
  ‖z‖^3=‖z^3‖:=(norm_pow ..).symm
  _=‖a*z^2+b*z+c‖:=congrArg norm e
  _≤‖a*z^2+b*z‖+‖c‖:=norm_add_le .. 
  _≤(‖a*z^2‖+‖b*z‖)+‖c‖:=by linarith[norm_add_le (a*z^2) (b*z)]
  _≤_:=by simp only[norm_mul,norm_pow];nlinarith only[mul_nonneg (norm_nonneg b) (sub_nonneg.mpr zsq),mul_nonneg (norm_nonneg c) (sub_nonneg.mpr sq)]
 have nn:0<‖z‖^2:=by positivity
 apply le_trans _ (le_max_right 1 _);apply (mul_le_mul_iff_of_pos_right nn).mp
 calc _=‖z‖^3:=by ring
      _≤_:=b0
lemma quadratic{z a b:ℂ}(e:z^2=a*z+b):‖z‖≤max 1 (‖a‖+‖b‖):=by
 have ce:z^3=a*z^2+b*z+0:=by linear_combination (norm:=ring) z*e
 simpa only[norm_zero,add_zero] using cubic ce
lemma identify{F:E→ℂ}{b:ℂ→ℂ}(fa:AnalyticAt ℂ F 0)(n:IFT.B F≠0)(f0:F 0=0)
 (bt:Tendsto b (𝓝 0) (𝓝 0))(zero:∀ᶠx in 𝓝 (0:ℂ),x≠0 → F (x,b x)=0):
 ∀ᶠw in 𝓝 (0:E),F w=0 → w.1≠0 → w.2=b w.1:=by
 obtain ⟨r,_,_,_,unique⟩:=IFT.implicit fa n f0
 have t:Tendsto (fun x:ℂ=>(x,b x)) (𝓝 0) (𝓝 0):=tendsto_id.prodMk_nhds bt
 have q:Tendsto (fun w:E=>w.1) (𝓝 0) (𝓝 (0:ℂ)):=continuous_fst.continuousAt.tendsto
 filter_upwards[unique,q.eventually zero,q.eventually (t.eventually unique)] with w un eq up e xn
 exact (un e).symm.trans (up (eq xn))
def slope(p:E):=p.2/p.1
def rebuild(w:E):E:=(w.1,w.1*w.2)
def resolved(p:E):E:=(p.1,slope p)
lemma rebuildE{p:E}(h:p.1≠0):rebuild (resolved p)=p:=by
 apply Prod.ext
 · rfl
 · change p.1*(p.2/p.1)=p.2;field_simp[h]
/-- A pointwise-limit polynomial plus compactness suffices; the analytic
source need not be a polynomial in frequency. -/
theorem cover{bad:E→Prop}{H:E→ℂ→ℂ}{R:ℝ}
 (bound:∀ᶠp in 𝓝 (0:E),bad p → ‖slope p‖≤R)
 (eq:∀ᶠp in 𝓝 (0:E),bad p → H p (slope p)=0)
 (hc:∀z:ℂ,ContinuousAt (fun (t:E × ℂ)=>H t.1 t.2) (0,z))
 (localCover:∀z:ℂ,H 0 z=0 → ∀ᶠw in 𝓝 ((0,z):E),¬bad (rebuild w))
 (nn:∀ᶠp in 𝓝 (0:E),bad p → p.1≠0):
 ∀ᶠp in 𝓝 (0:E),¬bad p:=by
 by_contra cx
 have fr:∃ᶠp in 𝓝 (0:E),bad p:=by simpa only[not_eventually,not_not] using cx
 obtain ⟨s,st,bs⟩:=exists_seq_forall_of_frequently fr
 have bn:∀ᶠi in atTop,slope (s i)∈Metric.closedBall 0 R:=(st.eventually bound).mono (fun i n=>by simpa only[Metric.mem_closedBall,dist_zero_right] using n (bs i))
 obtain ⟨z,_,φ,up,tz⟩:=(isCompact_closedBall (0:ℂ) R).tendsto_subseq' bn.frequently
 have sp:Tendsto (s∘φ) atTop (𝓝 (0:E)):=st.comp up.tendsto_atTop
 have g:Tendsto (fun i=>(H (s (φ i)) (slope (s (φ i))))) atTop (𝓝 (H 0 z)):=(hc z).tendsto.comp (sp.prodMk_nhds tz)
 have ze:∀ᶠi in atTop,H (s (φ i)) (slope (s (φ i)))=0:=(sp.eventually eq).mono (fun i e=>e (bs _))
 have zr:H 0 z=0:=tendsto_nhds_unique g (tendsto_const_nhds.congr' (ze.mono (fun _ e=>e.symm)))
 have fst:Tendsto (fun i=>(s (φ i)).1) atTop (𝓝 (0:ℂ)):=continuous_fst.continuousAt.tendsto.comp sp
 have rt:Tendsto (fun i=>resolved (s (φ i))) atTop (𝓝 ((0,z):E)):=fst.prodMk_nhds tz
 have impossible:∀ᶠi:ℕ in atTop,False:=by
   filter_upwards[rt.eventually (localCover z zr),sp.eventually nn] with i ng yes
   rw[rebuildE (p:=s (φ i)) (yes (bs _))] at ng;exact ng (bs _)
 exact impossible.exists.elim (fun _ hi=>hi)
end AdS4CFT3.Planar.Hydro.Isolate
