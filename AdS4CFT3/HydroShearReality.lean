import AdS4CFT3.HydroShearUnits
/-! # Exact reflection symmetry: real momentum gives a purely damped shear pole
Complex conjugation is transported through the actual weighted horizon
integral, then through the inverse via uniqueness of the normalized solution.
Local uniqueness of the physical zero-source curve forces real s for real k². -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 590000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.Reflection
def barX(Y:X):X:=⟨fun u=>conj (Y u),Complex.continuous_conj.comp Y.continuous⟩
def bp(p:E):E:=(conj p.1,conj p.2)
lemma bp0:bp 0=0:=by apply Prod.ext <;> simp[bp]
lemma bpc:Continuous bp:= (Complex.continuous_conj.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd)
@[simp] lemma cb2:conj (2:ℂ)=2:=map_ofNat _ _
@[simp] lemma cb3:conj (3:ℂ)=3:=map_ofNat _ _
@[simp] lemma cb4:conj (4:ℂ)=4:=map_ofNat _ _
lemma bK(a:ℝ)(p:E):K a (bp p).1=conj (K a p.1):=by simp[K,bp,c0]
lemma bV(a:ℝ)(p:E):barX (V a p)=V a (bp p):=by
 ext u;change conj (K a p.1*1-mix a p.1*((u:ℝ):ℂ)+4*(a:ℂ)*((u:ℝ):ℂ)^2)=K a (bp p).1*1-mix a (bp p).1*((u:ℝ):ℂ)+4*(a:ℂ)*((u:ℝ):ℂ)^2
 rw[bK];simp[bp,mix,c0]
lemma be(l:ℝ):barX (ew l)=ew l:=by ext u;exact Complex.conj_ofReal _
lemma bsub(Y Z:X):barX (Y-Z)=barX Y-barX Z:=by ext u;exact map_sub (starRingEnd ℂ) (Y u) (Z u)
lemma badd(Y Z:X):barX (Y+Z)=barX Y+barX Z:=by ext u;exact map_add (starRingEnd ℂ) (Y u) (Z u)
lemma bneg(Y:X):barX (-Y)= -barX Y:=by ext u;exact map_neg (starRingEnd ℂ) (Y u)
lemma bsmul(c:ℂ)(Y:X):barX (c • Y)=conj c • barX Y:=by ext u;exact map_mul (starRingEnd ℂ) c (Y u)
lemma bmul(Y Z:X):barX (Y*Z)=barX Y*barX Z:=by ext u;exact map_mul (starRingEnd ℂ) (Y u) (Z u)
lemma bav(l:ℝ)(Y:X)(u:ℝ):conj (avg l Y u)=avg l (barX Y) u:=by
 unfold avg;rw[intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,←integral_conj]
 apply setIntegral_congr_fun measurableSet_Ioc;intro r _
 unfold integrand weight;dsimp only;rw[map_mul,Complex.conj_ofReal];rfl
lemma bJ{a:ℝ}(ha:a<3)(Y:X):barX (J0 ha Y)=J0 ha (barX Y):=by
 ext u;change conj (avg (lam a) Y u/(normF a u:ℂ))=avg (lam a) (barX Y) u/(normF a u:ℂ)
 rw[map_div₀,bav,Complex.conj_ofReal]
lemma bT{a:ℝ}(ha:a<3)(Y:X):barX (T0 ha Y)=T0 ha (barX Y):=by
 ext u;change conj ((1-((u:ℝ):ℂ))*avg (lam a) Y u)=(1-((u:ℝ):ℂ))*avg (lam a) (barX Y) u
 rw[map_mul,map_sub,map_one,Complex.conj_ofReal,bav]
lemma bS{a:ℝ}(ha:a<3)(p:E)(Y:X):barX (S ha p Y)=S ha (bp p) (barX Y):=by
 change barX (Y-J0 ha (V a p*T0 ha Y)+(2*p.2) • J0 ha Y)=_
 rw[badd,bsub,bJ,bmul,bV,bT,bsmul,bJ,map_mul (starRingEnd ℂ) 2 p.2,cb2];rfl
lemma brhs{a:ℝ}(ha:a<3)(p:E):barX (rhs ha p)=rhs ha (bp p):=by unfold rhs;rw[bneg,bJ,bmul,bV,be]
lemma reflected_field{a:ℝ}(ha:a<3){p:E}(hs:IsUnit (S ha p))(bs:IsUnit (S ha (bp p))):barX (Y ha p)=Y ha (bp p):=by
 have pw:barX (Pw ha p)=Pw ha (bp p):=by
   apply fixed_unique ha bs
   rw[←bS,solves ha hs,brhs]
 unfold Y Yw;rw[bmul,bsub,bT,pw,be,be]
theorem real_pole{a:ℝ}(h:0<a)(ha:a<3):∀ᶠx:ℝ in 𝓝 0,(rate h ha (x:ℂ)).im=0:=by
 let pm:=fun x:ℝ=>curve h ha (x:ℂ)
 have ct:Tendsto pm (𝓝 0) (𝓝 0):=by
   have cv:Tendsto (curve h ha) (𝓝 0) (𝓝 0):=curve0 h ha ▸ (curveA h ha).continuousAt.tendsto
   exact cv.comp (by simpa only[Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)) |>.tendsto)
 have bc:Tendsto (fun x:ℝ=>bp (pm x)) (𝓝 0) (𝓝 0):=by simpa only[bp0,Function.comp_def] using (bpc.continuousAt (x:=(0:E))).tendsto.comp ct
 have cx:Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝 0) (𝓝 0):=by simpa only[Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)) |>.tendsto
 filter_upwards[cx.eventually (true_pole h ha),bc.eventually (good ha),bc.eventually (locally_unique h ha)] with x ok inv uq
 have y:=reflected_field ha ok.2.2.1 inv
 have so:src ha (bp (pm x))=conj (src ha (pm x)):=congrArg (fun W:X=>W (DC.clip 0)) y.symm
 have Z:src ha (pm x)=0:=ok.2.1
 have z:src ha (bp (pm x))=0:=by rw[so,Z,map_zero]
 have k:K a (pm x).1=(x:ℂ):=ok.1
 have v:=uq z;rw[bK,k,Complex.conj_ofReal] at v
 have fix:rate h ha (x:ℂ)=conj (rate h ha (x:ℂ)):=congrArg Prod.snd v
 have im:=congrArg Complex.im fix;rw[Complex.conj_im] at im;linarith
end AdS4CFT3.Planar.Hydro.Reflection
