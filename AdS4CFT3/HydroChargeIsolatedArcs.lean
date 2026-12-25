import AdS4CFT3.HydroChargeIsolationData
import AdS4CFT3.HydroIsolateGraph
/-! # Exactly identifying both limiting complementary-channel directions
One is the actual nonzero diffusion mode; the other is a Darboux
normalization zero for the entire transformed field. Both directions are
isolated without assuming that all candidate roots are holomorphic. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Charge.Iso
open Sound Variation
def phys{a:ℝ}(h:0<a)(ha:a<3)(x:ℂ):= -(dc a:ℂ)+corr h ha x
def fake{a:ℝ}(h:0<a)(ha:a<3)(x:ℂ):=1/(2*tc h ha x)
lemma physT{a:ℝ}(h:0<a)(ha:a<3):Tendsto (phys h ha) (𝓝 0) (𝓝 (-(dc a:ℂ))):=by
 have t:Tendsto (corr h ha) (𝓝 0) (𝓝 0):=by simpa only[(cs h ha).2.1] using (cs h ha).1.continuousAt.tendsto
 change Tendsto (fun x:ℂ=> -(dc a:ℂ)+corr h ha x) (𝓝 0) (𝓝 (-(dc a:ℂ)))
 simpa only[add_zero] using t.const_add (-(dc a:ℂ))
lemma fakeT{a:ℝ}(h:0<a)(ha:a<3):Tendsto (fake h ha) (𝓝 0) (𝓝 (special a)):=by
 have t:tc h ha 0=(DC.b a:ℂ):=by rw[tv0,tE h];unfold DC.b c0;push_cast;rfl
 have nn:2*tc h ha 0≠0:=by rw[t];exact mul_ne_zero (by norm_num) (bnn h)
 have den:ContinuousAt (fun x:ℂ=>(2:ℂ)*tc h ha x) 0:=(show ContinuousAt (fun _:ℂ=>(2:ℂ)) 0 from continuousAt_const).mul (taA h ha).continuousAt
 have ci:ContinuousAt (fun x:ℂ=>(1:ℂ)/(2*tc h ha x)) 0:=(show ContinuousAt (fun _:ℂ=>(1:ℂ)) 0 from continuousAt_const).div den nn
 unfold special fake;rw[←t];exact ci.tendsto
lemma ltS{a:ℝ}(ha:a<3):∀ᶠp in 𝓝 (0:E),2*‖p.2‖<ComplexMode.slope a:=by
 have t:ContinuousAt (fun p:E=>2*‖p.2‖) 0:=continuousAt_const.mul continuousAt_snd.norm
 exact t.tendsto.eventually_lt_const (by change 2*‖(0:ℂ)‖<_;rw[norm_zero,mul_zero];exact ComplexMode.slope_pos ha)
theorem artifact{a:ℝ}(h:0<a)(ha:a<3):∀ᶠx in 𝓝 (0:ℂ),x≠0 →
 let p:=mm h ha (Graph.ray (fake h ha) x)
 ev ha p=0 ∧ ∀u∈Icc (0:ℝ) 1,W ha p u=0:=by
 have t:=Graph.rayT (fakeT h ha)
 filter_upwards[t.eventually (realparams h ha),t.eventually (ltS ha)] with x a0 m xn
 let w:=Graph.ray (fake h ha) x;let p:=mm h ha w
 obtain ⟨k,c,tn,_,u⟩:=a0
 have cp:mix a p.1≠0:=by change mix a (mm h ha (Graph.ray (fake h ha) x)).1≠0;rw[c];exact mul_ne_zero (neg_ne_zero.mpr xn) tn
 have eq:p.2= -beta a p:=by
   unfold beta;change x*(1/(2*tc h ha x))= -(K a p.1^2/(2*mix a p.1));change K a p.1=x at k;change mix a p.1= -x*tc h ha x at c
   rw[k,c];change tc h ha x≠0 at tn;field_simp[tn,xn] <;> ring
 have n:=Special.null_polar h ha u cp eq m;exact ⟨n.2,n.1⟩
lemma detZero{a:ℝ}(h:0<a)(ha:a<3){b:ℂ→ℂ}{z:ℂ}(bt:Tendsto b (𝓝 0) (𝓝 z))
 (e:∀ᶠx in 𝓝 (0:ℂ),x≠0 → ev ha (mm h ha (Graph.ray b x))=0):
 ∀ᶠx in 𝓝 (0:ℂ),x≠0 → H h ha (Graph.ray b x) (b x)=0:=by
 have t:=Graph.rayT bt
 filter_upwards[t.eventually (mode_source h ha),t.eventually (realparams h ha),e] with x f v s n
 have er:=f n;rw[s n] at er
 have e2:(Graph.ray b x).2/(Graph.ray b x).1=b x:=by change x*b x/x=b x;field_simp[n]
 rw[e2] at er;exact (mul_eq_zero.mp er.symm).resolve_left (mul_ne_zero (pow_ne_zero 2 n) v.2.2.2.1)
lemma phys_root{a:ℝ}(h:0<a)(ha:a<3):∀ᶠx in 𝓝 (0:ℂ),x≠0 → H h ha (Graph.ray (phys h ha) x) (phys h ha x)=0:=by
 apply detZero h ha (physT h ha)
 have m:=eventually_nhdsWithin_iff.mp (genuine_mode h ha)
 filter_upwards[m] with x v n;exact (v n).2.2.2.1
lemma fake_root{a:ℝ}(h:0<a)(ha:a<3):∀ᶠx in 𝓝 (0:ℂ),x≠0 → H h ha (Graph.ray (fake h ha) x) (fake h ha x)=0:=
 detZero h ha (fakeT h ha) ((artifact h ha).mono (fun _ v n=>(v n).1))
lemma grad{a:ℝ}(h:0<a)(ha:a<3)(z:ℂ):IFT.B (Graph.form (H h ha) z)=2*z+(dc a:ℂ)-special a:=by
 let path:=fun t:ℂ=>((0:ℂ),t)
 have pd:HasDerivAt path (0,1) 0:=(hasDerivAt_const 0 (0:ℂ)).prodMk (hasDerivAt_id' _)
 have der:HasDerivAt (fun t=>Graph.form (H h ha) z (0,t)) (IFT.B (Graph.form (H h ha) z)) 0:=(chartA h ha z).differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=path) 0 pd
 have e:(fun t:ℂ=>Graph.form (H h ha) z (0,t))=(fun t=>(z+t+(dc a:ℂ))*(z+t-special a)):=by
   funext t;change H h ha (0,0*(z+t)) (z+t)=_;rw[zero_mul];exact H0 h ha _
 rw[e] at der
 have alt:HasDerivAt (fun t:ℂ=>(z+t+(dc a:ℂ))*(z+t-special a)) (2*z+(dc a:ℂ)-special a) 0:=by
   apply ((((hasDerivAt_id' (0:ℂ)).const_add z).add_const (dc a:ℂ)).fun_mul (((hasDerivAt_id' (0:ℂ)).const_add z).sub_const (special a))).congr_deriv;ring
 exact der.unique alt
lemma separation{a:ℝ}(h:0<a):(dc a:ℂ)+special a≠0:=by
 have b:0<DC.b a:=by unfold DC.b;positivity
 unfold special;exact_mod_cast (add_pos (dcp h) (show 0<1/(2*DC.b a) by positivity)).ne'
theorem only_direction{a:ℝ}(h:0<a)(ha:a<3){z:ℂ}(hz:H h ha 0 z=0):
 ∀ᶠw in 𝓝 ((0,z):E),H h ha (Graph.graph w) w.2=0 → w.1≠0 → w.2=phys h ha w.1 ∨ w.2=fake h ha w.1:=by
 rw[H0] at hz;rcases mul_eq_zero.mp hz with zn|zp
 · have eq:z= -(dc a:ℂ):=eq_neg_of_add_eq_zero_left zn
   subst z
   have g:IFT.B (Graph.form (H h ha) (-(dc a:ℂ)))≠0:=by rw[grad];intro e;apply separation h;linear_combination (norm:=ring) -e
   have z:H h ha 0 (-(dc a:ℂ))=0:=by rw[H0];ring
   exact (Graph.unique (chartA h ha _) g z (physT h ha) (phys_root h ha)).mono (fun _ e m n=>Or.inl (e m n))
 · have eq:z=special a:=sub_eq_zero.mp zp
   subst z
   have g:IFT.B (Graph.form (H h ha) (special a))≠0:=by rw[grad];intro e;apply separation h;linear_combination (norm:=ring) e
   have z:H h ha 0 (special a)=0:=by rw[H0];ring
   exact (Graph.unique (chartA h ha _) g z (fakeT h ha) (fake_root h ha)).mono (fun _ e m n=>Or.inr (e m n))
end AdS4CFT3.Planar.Hydro.Charge.Iso
