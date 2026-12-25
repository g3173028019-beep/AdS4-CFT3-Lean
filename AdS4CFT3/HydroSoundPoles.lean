import AdS4CFT3.HydroSoundEvans
/-! # Two true charged sound frequencies with analytic remainder
The implicit chart is built for the actual Robin trace, not for an assumed
hydrodynamic constitutive relation.  The linear velocity and quadratic
attenuation are fixed by its local inverse. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Sound
def chartMap{a:ℝ}(h:0<a)(ha:a<3)(α:ℂ)(v:E):E:=(v.1,D h ha α v)
def jac(a:ℝ):E→L[ℂ]E:=fstL.prod (derivMap a)
lemma jfS(a:ℝ)(v:E):jac a v=(v.1,-((diff a:ℂ)/2)*v.1-v.2):=rfl
lemma invol(a:ℝ)(v:E):jac a (jac a v)=v:=by rw[jfS,jfS];apply Prod.ext <;> dsimp only <;> ring
def jacIso(a:ℝ):E≃L[ℂ]E:=ContinuousLinearEquiv.ofBijective (jac a)
 (LinearMap.ker_eq_bot.mpr (Function.LeftInverse.injective (invol a))) (LinearMap.range_eq_top.mpr (Function.RightInverse.surjective (invol a)))
lemma jacD{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):HasStrictFDerivAt (chartMap h ha α) (jacIso a:E→L[ℂ]E) 0:=
 hasStrictFDerivAt_fst.prodMk (derivative h ha ac)
lemma chart0{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):chartMap h ha α 0=0:=by apply Prod.ext <;> simp[chartMap,D0 h ha ac]
def invS{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):E→E:=(jacD h ha ac).localInverse (chartMap h ha α) (jacIso a) 0
lemma invS0{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):invS h ha ac 0=0:=by simpa only[invS,chart0 h ha ac] using (jacD h ha ac).localInverse_apply_image
lemma invSA{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):AnalyticAt ℂ (invS h ha ac) 0:=by
 let R:=(jacD h ha ac).toOpenPartialHomeomorph (chartMap h ha α)
 have hs:(0:E)∈R.source:=(jacD h ha ac).mem_toOpenPartialHomeomorph_source
 have q:=R.analyticAt_symm' hs (show AnalyticAt ℂ R 0 from analyticAt_fst.prod (DA h ha α)) (i:=jacIso a) (show fderiv ℂ R 0=jacIso a from (jacD h ha ac).hasFDerivAt.fderiv)
 change AnalyticAt ℂ (invS h ha ac) (chartMap h ha α 0) at q;simpa only[chart0 h ha ac] using q
def branch{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0)(q:ℂ):E:=invS h ha ac (q,0)
def eta{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0)(q:ℂ):=(branch h ha ac q).2
def root{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0)(q:ℂ):=q*(α+eta h ha ac q)
def point{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0)(q:ℂ):E:=(Variation.tt h ha (q^2),root h ha ac q)
lemma branch0{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):branch h ha ac 0=0:=invS0 h ha ac
lemma eta0{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):eta h ha ac 0=0:=by unfold eta;rw[branch0];rfl
lemma branchA{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):AnalyticAt ℂ (branch h ha ac) 0:=
 (invSA h ha ac).comp (f:=fun q:ℂ=>(q,(0:ℂ))) (x:=0) (analyticAt_id.prod analyticAt_const)
lemma etaA{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):AnalyticAt ℂ (eta h ha ac) 0:=
 analyticAt_snd.comp (f:=branch h ha ac) (x:=0) (branchA h ha ac)
lemma etaD{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):HasDerivAt (eta h ha ac) (-((diff a:ℂ)/2)) 0:=by
 have bd:HasStrictFDerivAt (invS h ha ac) ((jacIso a).symm:E→L[ℂ]E) 0:=by rw[←chart0 h ha ac];exact (jacD h ha ac).to_localInverse
 have dw:HasDerivAt (fun q:ℂ=>(q,(0:ℂ))) (1,0) 0:=(hasDerivAt_id' _).prodMk (hasDerivAt_const _ (0:ℂ))
 have e:(jacIso a).symm ((1,0):E)=(1,-((diff a:ℂ)/2)):=by
   apply (jacIso a).injective;rw[(jacIso a).apply_symm_apply];change (1,0)=jac a _;rw[jfS];simp
 have db:HasDerivAt (branch h ha ac) (1,-((diff a:ℂ)/2)) 0:=(bd.hasFDerivAt.comp_hasDerivAt (f:=fun q:ℂ=>(q,(0:ℂ))) 0 dw).congr_deriv e
 exact sndL.hasFDerivAt.comp_hasDerivAt (f:=branch h ha ac) 0 db
lemma coordinates{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):
 ∀ᶠq in 𝓝 (0:ℂ),(branch h ha ac q).1=q ∧ D h ha α (q,eta h ha ac q)=0:=by
 have iv:∀ᶠy in 𝓝 (0:E),chartMap h ha α (invS h ha ac y)=y:=by rw[←chart0 h ha ac];exact (jacD h ha ac).eventually_right_inverse
 have lift:ContinuousAt (fun z:ℂ=>(z,(0:ℂ))) 0:=continuousAt_id.prodMk continuousAt_const
 filter_upwards[lift.tendsto.eventually iv] with q e
 have x:(branch h ha ac q).1=q:=congrArg Prod.fst e
 have z:D h ha α (branch h ha ac q)=0:=congrArg Prod.snd e
 exact ⟨x,(show (q,eta h ha ac q)=branch h ha ac q from Prod.ext x.symm rfl) ▸ z⟩
lemma coreT{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):Tendsto (fun q:ℂ=>(q,eta h ha ac q)) (𝓝 0) (𝓝 0):=by
 have et:Tendsto (eta h ha ac) (𝓝 0) (𝓝 0):=by simpa only[eta0] using (etaA h ha ac).continuousAt.tendsto
 exact tendsto_id.prodMk_nhds et
lemma pointT{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):Tendsto (point h ha ac) (𝓝 0) (𝓝 0):=by
 have pt:Tendsto (arg h ha α) (𝓝 0) (𝓝 0):=by simpa only[arg0] using (argA h ha α).continuousAt.tendsto
 change Tendsto ((arg h ha α) ∘ (fun q:ℂ=>(q,eta h ha ac q))) (𝓝 0) (𝓝 0)
 exact pt.comp (coreT h ha ac)
theorem actual_zero{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):∀ᶠq in 𝓝 (0:ℂ),
 K a (point h ha ac q).1=q^2 ∧ ev ha (point h ha ac q)=0 ∧ IsUnit (S ha (point h ha ac q)):=by
 filter_upwards[(coreT h ha ac).eventually (chart h ha α),coordinates h ha ac,(pointT h ha ac).eventually (good ha)] with q e z u
 exact ⟨e.1,(show ev ha (arg h ha α (q,eta h ha ac q))=0 by rw[e.2.2.2,z.2,mul_zero]),u⟩
theorem acoustic_dispersion{a:ℝ}(h:0<a)(ha:a<3){α:ℂ}(ac:α^2+1/2=0):
 ∃R:ℂ→ℂ,AnalyticAt ℂ R 0 ∧ ∀q:ℂ,root h ha ac q=α*q-(diff a:ℂ)/2*q^2+q^3*R q:=by
 let e:=dslope (eta h ha ac) 0
 let R:=dslope e 0
 refine ⟨R,analyticAt_dslope.mpr (analyticAt_dslope.mpr (etaA h ha ac)),?_⟩;intro q
 have l:=sub_smul_dslope (eta h ha ac) 0 q;have r:=sub_smul_dslope e 0 q
 have e0:e 0= -((diff a:ℂ)/2):=by rw[show e 0=deriv (eta h ha ac) 0 from dslope_same ..,(etaD h ha ac).deriv]
 change (q-0)*e q=eta h ha ac q-eta h ha ac 0 at l;change (q-0)*R q=e q-e 0 at r
 rw[sub_zero,eta0,sub_zero] at l;rw[sub_zero,e0] at r;unfold root;linear_combination -q*l-q^2*r
def speed:ℂ:=I/(Real.sqrt 2:ℂ)
lemma acoustic_pair:speed^2+1/2=0 ∧ (-speed)^2+1/2=0:=by
 have nz:(Real.sqrt 2:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
 have sq:(Real.sqrt 2:ℂ)^2=2:=by exact_mod_cast (Real.sq_sqrt (by norm_num:0≤(2:ℝ)))
 have a:speed^2+1/2=0:=by unfold speed;rw[div_pow,I_sq,sq];norm_num
 exact ⟨a,by simpa only[neg_sq] using a⟩
end AdS4CFT3.Planar.Hydro.Sound
