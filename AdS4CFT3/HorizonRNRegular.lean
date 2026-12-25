import AdS4CFT3.HorizonRNTrace
import AdS4CFT3.HorizonRNInfall
/-! # The constructed RN even mode lies in the EF regularity class
Uniform bounds hold to the physical future horizon. The singled-out solution
is not just an arbitrary solution of the radial master at the AdS boundary. -/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Mode
def Bdd(Y:ℝ→ℂ):Prop:=∃C:ℝ,0≤C ∧ ∀u∈Ico (0:ℝ) 1,‖Y u‖≤C
lemma bdd_of_cont{Y:ℝ→ℂ}(h:ContinuousOn Y (Icc (0:ℝ) 1)):Bdd Y:=by
 let V:Kernel.X:=⟨_,continuousOn_iff_continuous_restrict.mp h⟩
 exact ⟨‖V‖,norm_nonneg _,fun u hu=>V.norm_coe_le_norm ⟨u,⟨hu.1,hu.2.le⟩⟩⟩
lemma bmul{Y Z:ℝ→ℂ}(h:Bdd Y)(k:Bdd Z):Bdd (fun u=>Y u*Z u):=by
 obtain ⟨C,c,cm⟩:=h;obtain ⟨D,d,dm⟩:=k;refine ⟨C*D,mul_nonneg c d,?_⟩
 intro u hu;rw[norm_mul];exact mul_le_mul (cm u hu) (dm u hu) (norm_nonneg _) c
lemma bsub{Y Z:ℝ→ℂ}(h:Bdd Y)(k:Bdd Z):Bdd (fun u=>Y u-Z u):=by
 obtain ⟨C,c,cm⟩:=h;obtain ⟨D,d,dm⟩:=k;exact ⟨C+D,add_nonneg c d,fun u hu=>(norm_sub_le ..).trans (add_le_add (cm u hu) (dm u hu))⟩
lemma badd{Y Z:ℝ→ℂ}(h:Bdd Y)(k:Bdd Z):Bdd (fun u=>Y u+Z u):=by
 obtain ⟨C,c,cm⟩:=h;obtain ⟨D,d,dm⟩:=k;exact ⟨C+D,add_nonneg c d,fun u hu=>(norm_add_le ..).trans (add_le_add (cm u hu) (dm u hu))⟩
lemma bconst(c:ℂ):Bdd (fun _:ℝ=>c):=⟨‖c‖,norm_nonneg _,fun _ _=>le_rfl⟩
lemma bmoment{a:ℝ}(ha:a<3){p:Pm}(hh:ok ha p):Bdd (mom ha p):=by
 have bp:Bdd (fun u:ℝ=>(Core.P a u:ℂ)):=bdd_of_cont fun u hu=>(Core.PD ha hu).ofReal_comp.continuousAt.continuousWithinAt
 have bz:Bdd (z ha p):=bdd_of_cont (Kernel.yC ha hh.1 _ _).continuousOn
 have bs:Bdd (fun u:ℝ=>(Core.mode a u:ℂ)):=bdd_of_cont (Core.modeC ha).ofReal.continuousOn
 have bd:Bdd (deriv (z ha p)):=⟨2*Kernel.cost a (invSeed ha)*‖W ha p‖,by have:=Kernel.cost_non ha (invSeed ha);positivity,fun u h=>Kernel.slope_bound ha hh.1 _ _ h⟩
 obtain ⟨C,hC,cb⟩:=badd (bmul bp bz) (bmul bs bd)
 refine ⟨C,hC,?_⟩;intro u h
 have zy:HasDerivAt (z ha p) (deriv (z ha p) u) u:=(zD ha hh h).differentiableAt.hasDerivAt
 have e:=(fieldD ha hh h).unique ((seedD ha ⟨h.1,h.2.le⟩).fun_mul zy)
 rw[e];exact cb u h
theorem regular{a:ℝ}(ha:a<3){p:Pm}(hh:ok ha p)(b:ℂ):Radial.regular (w ha p b) (wp ha p b):=by
 have y:=bdd_of_cont (fldC ha hh).continuousOn;have z:=bmoment ha hh
 have dc:Continuous (fun u:ℝ=>RN.d p.1 p.2.1 u):=by unfold RN.d;fun_prop
 have d:=bdd_of_cont dc.continuousOn
 have fc:Continuous (fun u:ℝ=>RN.f a u):=by unfold RN.f;fun_prop
 have f:=bdd_of_cont fc.continuousOn
 have e:Bdd (w ha p b):=bsub (bmul (bmul d f) z) (bmul (badd (bmul (bconst (p.2.2+b)) d) (bmul (bconst p.2.1) f)) y)
 have l:Bdd (wp ha p b):=bmul (bconst (p.2.2-b)) (bsub (bmul d z) (bmul (bconst p.2.1) y))
 obtain ⟨C,_,h⟩:=e;obtain ⟨D,_,k⟩:=l
 exact ⟨max C D,fun u hu=>⟨(h u hu).trans (le_max_left ..),(k u hu).trans (le_max_right ..)⟩⟩
end AdS4CFT3.Planar.Hor.RN.Mode
