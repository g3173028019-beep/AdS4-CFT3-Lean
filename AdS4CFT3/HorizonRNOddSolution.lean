import AdS4CFT3.HorizonRNPerturbation
/-! # The seed-resolved incoming mode solves the actual charged odd equation
We retain its radial canonical momentum R=fY′, proving both first-order
Hamiltonian equations from the integral construction. -/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.RN.Mode
def R{a:ℝ}(ha:a<3)(p:Pm)(u:ℝ):=(Planar.f a u:ℂ)*(Core.P a u:ℂ)*z ha p u-Iflux ha p u/(Core.mode a u:ℂ)
def mom{a:ℝ}(ha:a<3)(p:Pm)(u:ℝ):=R ha p u/(Planar.f a u:ℂ)
def centralV(a u:ℝ):ℂ:= -(chi a:ℂ)-(chi a:ℂ)*(u:ℂ)+4*(a:ℂ)*(u:ℂ)^2
lemma seedD{a u:ℝ}(ha:a<3)(h:u∈Icc (0:ℝ) 1):
 HasDerivAt (fun x:ℝ=>(Core.mode a x:ℂ)) (Core.P a u:ℂ) u:=(Core.modeD ha h).ofReal_comp
lemma nseed(a u:ℝ):(Core.mode a u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Core.mode_pos a u).ne'
lemma nf{a u:ℝ}(ha:a<3)(h:u∈Ico (0:ℝ) 1):(Planar.f a u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Planar.positive ha h.1 h.2).ne'
theorem fieldD{a u:ℝ}(ha:a<3){p:Pm}(hh:ok ha p)(h:u∈Ico (0:ℝ) 1):
 HasDerivAt (fld ha p) (mom ha p u) u:=by
 apply ((seedD ha ⟨h.1,h.2.le⟩).fun_mul (zD ha hh h)).congr_deriv
 unfold mom R;field_simp [nf ha h,nseed a u];ring
theorem momentumD{a u:ℝ}(ha:a<3){p:Pm}(hh:ok ha p)(h:u∈Ico (0:ℝ) 1):
 HasDerivAt (R ha p) (2*p.2.2*mom ha p u+RN.v a p.1 p.2.1 u*fld ha p u) u:=by
 let hu:u∈Icc (0:ℝ) 1:=⟨h.1,h.2.le⟩
 have c:=congrArg (fun x:ℝ=>(x:ℂ)) (Core.central_odd ha hu);push_cast at c
 have center:(Planar.fp a u:ℂ)*(Core.P a u:ℂ)+(Planar.f a u:ℂ)*(Core.Z a u:ℂ)=
   2*κ a*(Core.P a u:ℂ)+centralV a u*(Core.mode a u:ℂ):=by unfold κ centralV;linear_combination (norm:=ring) c
 have resE:(Core.mode a u:ℂ)*res a p u=(RN.v a p.1 p.2.1 u-centralV a u)*(Core.mode a u:ℂ)+2*(p.2.2-κ a)*(Core.P a u:ℂ):=by
   unfold res RN.v centralV Core.P;push_cast;ring
 apply (((((Planar.fD a u).ofReal_comp.fun_mul (Core.PD ha hu).ofReal_comp).fun_mul (zD ha hh h)).fun_sub ((IfluxD ha hh h).fun_div (seedD ha hu) (nseed a u)))).congr_deriv
 calc _=((Planar.fp a u:ℂ)*(Core.P a u:ℂ)+(Planar.f a u:ℂ)*(Core.Z a u:ℂ))*z ha p u
          -2*p.2.2*Iflux ha p u/((Planar.f a u:ℂ)*(Core.mode a u:ℂ))+(Core.mode a u:ℂ)*res a p u*z ha p u:=by
            field_simp [nf ha h,nseed a u];ring
      _=_:=by rw[center,resE];unfold mom R fld;field_simp [nf ha h,nseed a u];ring
def second{a:ℝ}(ha:a<3)(p:Pm)(u:ℝ):=((2*p.2.2-(Planar.fp a u:ℂ))*mom ha p u+RN.v a p.1 p.2.1 u*fld ha p u)/(Planar.f a u:ℂ)
theorem true_odd{a u:ℝ}(ha:a<3){p:Pm}(hh:ok ha p)(h:u∈Ico (0:ℝ) 1):
 HasDerivAt (mom ha p) (second ha p u) u ∧ RN.odd a p.1 p.2.1 p.2.2 u (fld ha p u) (mom ha p u) (second ha p u)=0:=by
 constructor
 · apply ((momentumD ha hh h).fun_div (Planar.fD a u).ofReal_comp (nf ha h)).congr_deriv
   unfold second mom;field_simp [nf ha h];ring
 · have fE:(RN.f a u)=(Planar.f a u:ℂ):=by unfold RN.f Planar.f;push_cast;rfl
   have fpE:(RN.fp a u)=(Planar.fp a u:ℂ):=by unfold RN.fp Planar.fp;push_cast;rfl
   unfold RN.odd second;rw[fE,fpE];field_simp [nf ha h];ring
lemma fld0_limit{a:ℝ}(ha:a<3):Tendsto (fun p=>fld ha p 0) (𝓝 (star a)) (𝓝 (Core.mode a 0:ℂ)):=by
 simpa [fld] using (tendsto_const_nhds (x:=(Core.mode a 0:ℂ))).mul (z0_limit ha)
lemma mom0_limit{a:ℝ}(ha:a<3):Tendsto (fun p=>mom ha p 0) (𝓝 (star a)) (𝓝 (Core.P a 0:ℂ)):=by
 have q:=((tendsto_const_nhds (x:=(Core.P a 0:ℂ))).mul (z0_limit ha)).sub ((iflux0_limit ha).div_const (Core.mode a 0:ℂ))
 simpa [mom,R] using q
end AdS4CFT3.Planar.Hor.RN.Mode
