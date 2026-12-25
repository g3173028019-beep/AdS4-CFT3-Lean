import AdS4CFT3.HorizonChaosJacobian
import AdS4CFT3.HorizonComplexMaster
/-! # Biholomorphic normal form of neutral AdS₄ energy pole-skipping
Using the actual retarded radial solution, (K,x) ↦ (N,S) is a local
complex coordinate change, and the observed Green function is N/S.
Its zero and pole divisors cross simply and holomorphically, and every
finite complex limit is achieved. No black-box analyticity or
unspecified boundary transfer matrix is assumed. -/
noncomputable section
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hor.ComplexSkipping
open UV Joint
def back:E→E:=equiv_der.localInverse UV.map equiv centre
lemma back0:back 0=centre:=by rw[←centre_map];exact equiv_der.localInverse_apply_image
lemma left_inverse:∀ᶠ p in 𝓝 centre,back (UV.map p)=p:=equiv_der.eventually_left_inverse
lemma right_inverse:∀ᶠ y in 𝓝 (0:E),UV.map (back y)=y:=by rw[←centre_map];exact equiv_der.eventually_right_inverse
lemma back_strict:HasStrictFDerivAt back (equiv.symm:E→L[ℂ]E) 0:=by rw[←centre_map];exact equiv_der.to_localInverse
lemma back_c1:ContDiffAt ℂ 1 back 0:=by
  rw[←centre_map];exact (c1_map central_close).to_localInverse equiv_der.hasFDerivAt (by norm_num)
theorem biholomorphic_germ:
 (∀ᶠ p in 𝓝 centre,DifferentiableAt ℂ UV.map p ∧ back (UV.map p)=p) ∧
 (∀ᶠ y in 𝓝 (0:E),DifferentiableAt ℂ back y ∧ UV.map (back y)=y):=by
  exact ⟨(around.mono (fun p hp=>(c1_map hp).differentiableAt (by norm_num))).and left_inverse,
   ((back_c1.eventually (by norm_num)).mono (fun y h=>h.differentiableAt (by norm_num))).and right_inverse⟩
def green(p:E):=UV.N p/UV.S p
theorem normal_form:∃r:ℝ,0<r ∧ ∀n s:ℂ,‖n‖<r→‖s‖<r→
 UV.N (back (n,s))=n ∧ UV.S (back (n,s))=s ∧ green (back (n,s))=n/s:=by
  obtain ⟨r,rp,h⟩:=Metric.eventually_nhds_iff_ball.mp right_inverse
  refine ⟨r,rp,?_⟩;intro n s hn hs
  have nd:dist n 0<r:=by simpa using hn
  have sd:dist s 0<r:=by simpa using hs
  have b:(n,s)∈ball (0:E) r:=max_lt nd sd
  have e:=h (n,s) b
  have n0:UV.N (back (n,s))=n:=congrArg Prod.fst e
  have s0:UV.S (back (n,s))=s:=congrArg Prod.snd e
  exact ⟨n0,s0,by rw[green,n0,s0]⟩
def zeros(z:ℂ):=back (0,z)
def poles(z:ℂ):=back (z,0)
def ray(g z:ℂ):=back (g*z,z)
private lemma ac {g:ℂ→E}(d:ContDiffAt ℂ 1 g 0):AnalyticAt ℂ g 0:=
 analyticAt_iff_eventually_differentiableAt.mpr ((d.eventually (by norm_num)).mono (fun _ h=>h.differentiableAt (by norm_num)))
lemma analytic_curve {g:ℂ→E}(d:ContDiffAt ℂ 1 g 0)(z:g 0=0):AnalyticAt ℂ (fun t=>back (g t)) 0:=by
  apply ac;apply ContDiffAt.comp 0 _ d;rw[z];exact back_c1
theorem zero_pole_curves:AnalyticAt ℂ zeros 0 ∧ AnalyticAt ℂ poles 0 ∧ zeros 0=centre ∧ poles 0=centre ∧
 (∀ᶠ z in 𝓝 (0:ℂ),UV.map (zeros z)=(0,z) ∧ UV.map (poles z)=(z,0)):=by
  have a:ContDiffAt ℂ 1 (fun z:ℂ=>((0:ℂ),z)) 0:=by fun_prop
  have b:ContDiffAt ℂ 1 (fun z:ℂ=>(z,(0:ℂ))) 0:=by fun_prop
  refine ⟨analytic_curve a rfl,analytic_curve b rfl,back0,back0,?_⟩
  exact (a.continuousAt.tendsto.eventually right_inverse).and (b.continuousAt.tendsto.eventually right_inverse)
theorem transverse_divisors:
 jac (deriv zeros 0)=e₂ ∧ jac (deriv poles 0)=e₁:=by
  have a:HasDerivAt (fun z:ℂ=>((0:ℂ),z)) e₂ 0:=(hasDerivAt_const _ (0:ℂ)).prodMk (hasDerivAt_id' _)
  have b:HasDerivAt (fun z:ℂ=>(z,(0:ℂ))) e₁ 0:=(hasDerivAt_id' _).prodMk (hasDerivAt_const _ (0:ℂ))
  have za:HasDerivAt zeros (equiv.symm e₂) 0:=back_strict.hasFDerivAt.comp_hasDerivAt (f:=fun z:ℂ=>((0:ℂ),z)) 0 a
  have pb:HasDerivAt poles (equiv.symm e₁) 0:=back_strict.hasFDerivAt.comp_hasDerivAt (f:=fun z:ℂ=>(z,(0:ℂ))) 0 b
  rw[za.deriv,pb.deriv];exact ⟨equiv.apply_symm_apply _,equiv.apply_symm_apply _⟩
theorem every_complex_value(g:ℂ):AnalyticAt ℂ (ray g) 0 ∧ ray g 0=centre ∧
 ∀ᶠ z in 𝓝[≠](0:ℂ),ray g z≠centre ∧ UV.S (ray g z)≠0 ∧ green (ray g z)=g:=by
  have c:ContDiffAt ℂ 1 (fun z:ℂ=>(g*z,z)) 0:=by fun_prop
  have o:((g*0,(0:ℂ)):E)=0:=by simp
  refine ⟨analytic_curve c o,by rw[ray,mul_zero];exact back0,?_⟩
  have e:∀ᶠ z in 𝓝 (0:ℂ),UV.map (ray g z)=(g*z,z):=by
    have t:Tendsto (fun z:ℂ=>(g*z,z)) (𝓝 0) (𝓝 (0:E)):=by change Tendsto _ _ (𝓝 ((0:ℂ),(0:ℂ)));simpa only [mul_zero] using c.continuousAt.tendsto
    exact t.eventually right_inverse
  filter_upwards[e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with z q nz
  have h:z≠0:=nz
  have n0:UV.N (ray g z)=g*z:=congrArg Prod.fst q
  have s0:UV.S (ray g z)=z:=congrArg Prod.snd q
  have ne:UV.S (ray g z)≠0:=by rw[s0];exact h
  refine ⟨fun cc=>ne (by rw[cc,centre_S]),ne,?_⟩
  rw[green,n0,s0];exact mul_div_cancel_right₀ g h
theorem no_joint_limit:¬∃g:ℂ,Tendsto green (𝓝[≠]centre) (𝓝 g):=by
  rintro ⟨g,h⟩
  have ident(v:ℂ):v=g:=by
    obtain ⟨an,c,e⟩:=every_complex_value v
    have t:Tendsto (ray v) (𝓝[≠](0:ℂ)) (𝓝[≠]centre):=tendsto_nhdsWithin_iff.mpr ⟨by rw[←c];exact an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,e.mono (fun _ q=>q.1)⟩
    have a:Tendsto (fun z=>green (ray v z)) (𝓝[≠](0:ℂ)) (𝓝 v):=tendsto_const_nhds.congr' (e.mono fun _ q=>q.2.2.symm)
    exact tendsto_nhds_unique a (h.comp t)
  exact zero_ne_one ((ident 0).trans (ident 1).symm)
end AdS4CFT3.Planar.Hor.ComplexSkipping
