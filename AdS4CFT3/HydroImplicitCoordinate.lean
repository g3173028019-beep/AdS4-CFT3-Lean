import AdS4CFT3.HydroDiffusionPole
/-! # A reusable exact vertical analytic-coordinate theorem
An analytic two-parameter source with nonzero true vertical derivative
has a locally unique holomorphic zero-source sheet, not only a formal jet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.IFT
def coord(F:E→ℂ)(v:E):E:=(v.1,F v)
def Jac(F:E→ℂ):E→L[ℂ]E:=fstL.prod (fderiv ℂ F 0)
def A(F:E→ℂ):ℂ:=fderiv ℂ F 0 ((1,0):E)
def B(F:E→ℂ):ℂ:=fderiv ℂ F 0 ((0,1):E)
lemma je(F:E→ℂ)(v:E):Jac F v=(v.1,A F*v.1+B F*v.2):=by
 have add:v.1 • ((1,0):E)+v.2 • ((0,1):E)=v:=by apply Prod.ext <;> simp
 apply Prod.ext
 · rfl
 · change fderiv ℂ F 0 v=_;conv_lhs=>rw[←add,map_add,map_smul,map_smul]
   change v.1*A F+v.2*B F=A F*v.1+B F*v.2;ring
def undo(F:E→ℂ)(v:E):E:=(v.1,(v.2-A F*v.1)/B F)
lemma left(F:E→ℂ)(b:B F≠0)(v:E):undo F (Jac F v)=v:=by rw[je];apply Prod.ext <;> dsimp only[undo] <;> field_simp[b] <;> ring
lemma right(F:E→ℂ)(b:B F≠0)(v:E):Jac F (undo F v)=v:=by rw[je];apply Prod.ext <;> dsimp only[undo] <;> field_simp[b] <;> ring
def iso(F:E→ℂ)(b:B F≠0):E≃L[ℂ]E:=ContinuousLinearEquiv.ofBijective (Jac F) (LinearMap.ker_eq_bot.mpr (Function.LeftInverse.injective (left F b))) (LinearMap.range_eq_top.mpr (Function.RightInverse.surjective (right F b)))
lemma strict{F:E→ℂ}(fa:AnalyticAt ℂ F 0)(b:B F≠0):HasStrictFDerivAt (coord F) (iso F b:E→L[ℂ]E) 0:=hasStrictFDerivAt_fst.prodMk fa.hasStrictFDerivAt
def back{F:E→ℂ}(fa:AnalyticAt ℂ F 0)(b:B F≠0):E→E:=(strict fa b).localInverse (coord F) (iso F b) 0
lemma map0{F:E→ℂ}(z:F 0=0):coord F 0=0:=by apply Prod.ext <;> simp[coord,z]
lemma invA{F:E→ℂ}(fa:AnalyticAt ℂ F 0)(b:B F≠0)(z:F 0=0):AnalyticAt ℂ (back fa b) 0:=by
 let R:=(strict fa b).toOpenPartialHomeomorph (coord F)
 have hs:(0:E)∈R.source:=(strict fa b).mem_toOpenPartialHomeomorph_source
 have q:=R.analyticAt_symm' hs (show AnalyticAt ℂ R 0 from analyticAt_fst.prod fa) (i:=iso F b) (show fderiv ℂ R 0=iso F b from (strict fa b).hasFDerivAt.fderiv)
 change AnalyticAt ℂ (back fa b) (coord F 0) at q;simpa only[map0 z] using q
theorem implicit{F:E→ℂ}(fa:AnalyticAt ℂ F 0)(b:B F≠0)(z:F 0=0):
 ∃r:ℂ→ℂ,AnalyticAt ℂ r 0 ∧ r 0=0 ∧ (∀ᶠx in 𝓝 (0:ℂ),F (x,r x)=0) ∧
 ∀ᶠw in 𝓝 (0:E),F w=0 → r w.1=w.2:=by
 let m:=fun x:ℂ=>back fa b (x,0)
 let r:=fun x:ℂ=>(m x).2
 have m0:m 0=0:=by change back fa b (0:E)=0;simpa only[back,map0 z] using (strict fa b).localInverse_apply_image
 have ma:AnalyticAt ℂ m 0:=(invA fa b z).comp (f:=fun x:ℂ=>(x,(0:ℂ))) (x:=0) (analyticAt_id.prod analyticAt_const)
 refine ⟨r,analyticAt_snd.comp (f:=m) (x:=0) ma,congrArg Prod.snd m0,?_,?_⟩
 · have ri:∀ᶠx in 𝓝 (0:E),coord F (back fa b x)=x:=by rw[←map0 z];exact (strict fa b).eventually_right_inverse
   have lift:ContinuousAt (fun x:ℂ=>(x,(0:ℂ))) 0:=continuousAt_id.prodMk continuousAt_const
   filter_upwards[lift.tendsto.eventually ri] with x c
   have fst:(m x).1=x:=congrArg Prod.fst c
   have val:F (m x)=0:=congrArg Prod.snd c
   exact (show (x,r x)=m x from Prod.ext fst.symm rfl) ▸ val
 · filter_upwards[(strict fa b).eventually_left_inverse] with w c e
   change (back fa b (w.1,0)).2=w.2;rw[←e];exact congrArg Prod.snd c
end AdS4CFT3.Planar.Hydro.IFT
