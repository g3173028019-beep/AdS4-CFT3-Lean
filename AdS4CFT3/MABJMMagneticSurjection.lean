import AdS4CFT3.MABJMMagneticRoots
/-! Global analytical existence of positive near-horizon attractor
parameters for every strictly positive magnetic flux triple with
sum one. In particular, this removes the need for the numerical
coverage check of the triangle in arXiv:1801.03135 §5.1.1.
It does not assert global radial interpolation or uniqueness. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set Filter
open scoped Topology

theorem reconstruct_simplex {a b c u v w p:ℝ}
    (h:simplex a b c)(hν:simplex u v w)(hp:0<p)
    (ha:a*(1-p-a)=p*u)(hb:b*(1-p-b)=p*v)(hc:c*(1-p-c)=p*w):
    nu a (ps a b c)=u ∧ nu b (ps a b c)=v ∧ nu c (ps a b c)=w:=by
  have e:ps a b c=p:=by
    unfold ps
    nlinarith [congrArg (fun x:ℝ=>x^2) h.2.2.2,
      congrArg (fun x:ℝ=>p*x) h.2.2.2,congrArg (fun x:ℝ=>p*x) hν.2.2.2]
  rw [e]
  unfold nu
  exact ⟨(div_eq_iff hp.ne').mpr (by nlinarith), (div_eq_iff hp.ne').mpr (by nlinarith), (div_eq_iff hp.ne').mpr (by nlinarith)⟩

theorem ordered_flux_surjective {u v w:ℝ}(h:simplex u v w)(hv:v≤u)(hw:w≤u):
    ∃ a b c, simplex a b c ∧ nu a (ps a b c)=u ∧
      nu b (ps a b c)=v ∧ nu c (ps a b c)=w:=by
  have u0:1/3≤u:=by linarith [h.2.2.2]
  obtain ⟨p,hp,hz⟩:=disc_first_zero u0
  have hin:∀q∈Icc 0 p,0≤disc u q ∧ 0≤disc v q ∧ 0≤disc w q:=fun q hq=>
    ⟨disc_other_nonneg h.1 le_rfl hq hp hz,
      disc_other_nonneg h.1 hv hq hp hz,
      disc_other_nonneg h.1 hw hq hp hz⟩
  rcases le_total 1 (sumSingle u v w p) with hbound|hbound
  · obtain ⟨r,hr,hr1⟩:=single_starts_below h.2.1 h.2.2.2 hp.1
    have a:1∈sumSingle u v w '' Icc r p:=
      intermediate_value_Icc hr.2.le (single_cont u v w).continuousOn ⟨hr1.le,hbound⟩
    obtain ⟨q,hq,hq1⟩:=a
    have qpos:q∈Ioc 0 (1/3):=⟨hr.1.trans_le hq.1,hq.2.trans hp.2⟩
    obtain ⟨d₁,d₂,d₃⟩:=hin q ⟨qpos.1.le,hq.2⟩
    let a:=lowerRoot u q
    let b:=upperRoot v q
    let c:=lowerRoot w q
    have hs:simplex a b c:=⟨(roots_positive h.1 qpos d₁).1,(roots_positive h.2.1 qpos d₂).2,
      (roots_positive h.2.2.1 qpos d₃).1,hq1⟩
    exact ⟨a,b,c,hs,reconstruct_simplex hs h qpos.1 (roots_equation d₁).1 (roots_equation d₂).2 (roots_equation d₃).1⟩
  · have hbd:sumDouble u v w p≤1:=by rwa [←terminal_equal hz]
    have a:1∈sumDouble u v w '' Icc 0 p:=
      intermediate_value_Icc' hp.1.le (double_cont u v w).continuousOn ⟨hbd,by rw [double_zero];norm_num⟩
    obtain ⟨q,hq,hq1⟩:=a
    have q0:0<q:=lt_of_le_of_ne hq.1 (fun e=>by rw [←e,double_zero] at hq1;norm_num at hq1)
    have qpos:q∈Ioc 0 (1/3):=⟨q0,hq.2.trans hp.2⟩
    obtain ⟨d₁,d₂,d₃⟩:=hin q hq
    let a:=upperRoot u q
    let b:=upperRoot v q
    let c:=lowerRoot w q
    have hs:simplex a b c:=⟨(roots_positive h.1 qpos d₁).2,(roots_positive h.2.1 qpos d₂).2,
      (roots_positive h.2.2.1 qpos d₃).1,hq1⟩
    exact ⟨a,b,c,hs,reconstruct_simplex hs h qpos.1 (roots_equation d₁).2 (roots_equation d₂).2 (roots_equation d₃).1⟩

theorem flux_surjective {u v w:ℝ}(h:simplex u v w):
    ∃ a b c, simplex a b c ∧ nu a (ps a b c)=u ∧
      nu b (ps a b c)=v ∧ nu c (ps a b c)=w:=by
  rcases le_total v u with hv|hv
  · rcases le_total w u with hw|hw
    · exact ordered_flux_surjective h hv hw
    · obtain ⟨c,a,b,hs,hc,ha,hb⟩:=ordered_flux_surjective
        (u:=w) (v:=u) (w:=v) ⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩ hw (hv.trans hw)
      have e:ps c a b=ps a b c:=by unfold ps;ring
      rw [e] at hc ha hb
      exact ⟨a,b,c,⟨hs.2.1,hs.2.2.1,hs.1,by linarith [hs.2.2.2]⟩,ha,hb,hc⟩
  · rcases le_total w v with hw|hw
    · obtain ⟨b,a,c,hs,hb,ha,hc⟩:=ordered_flux_surjective
        (u:=v) (v:=u) (w:=w) ⟨h.2.1,h.1,h.2.2.1,by linarith [h.2.2.2]⟩ hv hw
      have e:ps b a c=ps a b c:=by unfold ps;ring
      rw [e] at hb ha hc
      exact ⟨a,b,c,⟨hs.2.1,hs.1,hs.2.2.1,by linarith [hs.2.2.2]⟩,ha,hb,hc⟩
    · obtain ⟨c,a,b,hs,hc,ha,hb⟩:=ordered_flux_surjective
        (u:=w) (v:=u) (w:=v) ⟨h.2.2.1,h.1,h.2.1,by linarith [h.2.2.2]⟩ (hv.trans hw) hw
      have e:ps c a b=ps a b c:=by unfold ps;ring
      rw [e] at hc ha hb
      exact ⟨a,b,c,⟨hs.2.1,hs.2.2.1,hs.1,by linarith [hs.2.2.2]⟩,ha,hb,hc⟩

theorem all_positive_horizon_parameters {u v w:ℝ}(h:simplex u v w):
    ∃ x y z:ℝ,0<x ∧ 0<y ∧ 0<z ∧ x+y+z=x*y*z ∧
      rawFlux x y z=u ∧ rawFlux y z x=v ∧ rawFlux z x y=w:=by
  obtain ⟨a,b,c,hs,ha,hb,hc⟩:=flux_surjective h
  have h2:simplex b c a:=⟨hs.2.1,hs.2.2.1,hs.1,by linarith [hs.2.2.2]⟩
  have h3:simplex c a b:=⟨hs.2.2.1,hs.1,hs.2.1,by linarith [hs.2.2.2]⟩
  have e2:ps b c a=ps a b c:=by unfold ps;ring
  have e3:ps c a b=ps a b c:=by unfold ps;ring
  refine ⟨xi a b c,xi b c a,xi c a b,xi_pos hs,xi_pos h2,xi_pos h3,xi_cubic hs,?_,?_,?_⟩
  · rw [actual_flux_map hs,ha]
  · rw [actual_flux_map h2,e2,hb]
  · rw [actual_flux_map h3,e3,hc]

#print axioms flux_surjective
#print axioms all_positive_horizon_parameters
end AdS4CFT3.MABJM.Magnetic
