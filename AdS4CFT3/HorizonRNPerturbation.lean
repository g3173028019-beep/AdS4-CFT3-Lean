import AdS4CFT3.HorizonRNResolvent
import AdS4CFT3.HorizonRNCore
import AdS4CFT3.HorizonRNSpectralCover
/-! # Uniform complex spectral perturbations about the exact charged seed
Parameters p=(K,c,s) are not restricted to the spectral cover until the
Darboux transformation. The residual tends to zero in the full radial sup
norm and the normalized correction and its radial derivative tend to 1,0. -/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.RN.Mode
open Kernel
abbrev Pm:=ℂ × ℂ × ℂ
def κ(a:ℝ):ℂ:=(chi a:ℂ)/2
def star(a:ℝ):Pm:=(-(chi a:ℂ),(chi a:ℂ),κ a)
def U:X:=⟨fun u=>(u:ℝ),Complex.continuous_ofReal.comp continuous_subtype_val⟩
def seed{a:ℝ}(ha:a<3):X:=⟨fun u=>(Core.mode a u:ℂ),((Core.modeC ha).comp continuous_subtype_val).ofReal⟩
def β{a:ℝ}(ha:a<3):X:=⟨fun u=>(Core.β a u:ℂ),((Core.βC ha).comp continuous_subtype_val).ofReal⟩
def invSeed{a:ℝ}(ha:a<3):X:=⟨fun u=>((1/(Core.mode a u)^2:ℝ):ℂ),by
 have h:Continuous (fun u:ℝ=>1/(Core.mode a u)^2):=continuous_const.div ((Core.modeC ha).pow 2) (fun u=>pow_ne_zero 2 (Core.mode_pos a u).ne')
 exact Complex.continuous_ofReal.comp (h.comp continuous_subtype_val)⟩
def W{a:ℝ}(ha:a<3)(p:Pm):X:=(seed ha)^2*((p.1+(chi a:ℂ)) • (1:X)-
 (p.2.1-(chi a:ℂ)) • U+(2*(p.2.2-κ a)) • β ha)
lemma wC{a:ℝ}(ha:a<3):Continuous (W ha):=by unfold W;fun_prop
@[simp] lemma w0{a:ℝ}(ha:a<3):W ha (star a)=0:=by ext u;simp [W,star,ContinuousMap.smul_apply]
def res(a:ℝ)(p:Pm)(u:ℝ):=p.1+(chi a:ℂ)-(p.2.1-(chi a:ℂ))*(u:ℂ)+2*(p.2.2-κ a)*(Core.beta a u:ℂ)
lemma wE{a u:ℝ}(ha:a<3)(p:Pm)(h:u∈Icc (0:ℝ) 1):
 DC.lift (W ha p) u=(Core.mode a u:ℂ)^2*res a p u:=by
 simp only [DC.lift,W,ContinuousMap.mul_apply,ContinuousMap.pow_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply,
   ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.one_apply,seed,β,U,ContinuousMap.coe_mk,Core.β,DC.clip_val h,res,mul_one]
lemma invE{a u:ℝ}(ha:a<3)(h:u∈Icc (0:ℝ) 1):DC.lift (invSeed ha) u=1/(Core.mode a u:ℂ)^2:=by simp [DC.lift,invSeed,DC.clip_val h]
def ok{a:ℝ}(ha:a<3)(p:Pm):Prop:=0≤p.2.2.re ∧ small a (invSeed ha) (W ha p)
theorem neighborhood{a:ℝ}(ha:a<3):∀ᶠp in 𝓝 (star a),ok ha p:=by
 have e:∀ᶠp in 𝓝 (star a),0<p.2.2.re:=by
   apply (show Continuous (fun p:Pm=>p.2.2.re) by fun_prop).continuousAt.tendsto.eventually_const_lt
   simp [star,κ,chi];linarith
 have b:Continuous (fun p:Pm=>cost a (invSeed ha)*‖W ha p‖):=continuous_const.mul (wC ha).norm
 have h:∀ᶠp in 𝓝 (star a),cost a (invSeed ha)*‖W ha p‖<1/2:=b.continuousAt.tendsto.eventually_lt_const (by simp)
 filter_upwards [e,h] with p hp hb using ⟨hp.le,hb.le⟩
def sol{a:ℝ}(ha:a<3)(p:Pm):X:=H a p.2.2 (invSeed ha) (W ha p)
def z{a:ℝ}(ha:a<3)(p:Pm):ℝ→ℂ:=y a p.2.2 (invSeed ha) (W ha p)
def Iflux{a:ℝ}(ha:a<3)(p:Pm):ℝ→ℂ:=Kernel.flux a p.2.2 (W ha p*sol ha p)
def fld{a:ℝ}(ha:a<3)(p:Pm)(u:ℝ):=(Core.mode a u:ℂ)*z ha p u
def rad{a:ℝ}(ha:a<3)(p:Pm):X:=seed ha*sol ha p
theorem limit_sol{a:ℝ}(ha:a<3):Tendsto (sol ha) (𝓝 (star a)) (𝓝 (1:X)):=by
 have ub(p:Pm):‖sol ha p-1‖≤2*cost a (invSeed ha)*‖W ha p‖:=deviation ha p.2.2 (invSeed ha) (W ha p)
 have cc:Continuous (fun p:Pm=>2*cost a (invSeed ha)*‖W ha p‖):=continuous_const.mul (wC ha).norm
 have t:Tendsto (fun p:Pm=>2*cost a (invSeed ha)*‖W ha p‖) (𝓝 (star a)) (𝓝 0):=by simpa only [w0,norm_zero,mul_zero] using cc.continuousAt (x:=star a) |>.tendsto
 exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun p:Pm=>norm_nonneg (sol ha p-1)) ub t)
lemma rad_limit{a:ℝ}(ha:a<3):Tendsto (rad ha) (𝓝 (star a)) (𝓝 (seed ha)):=by
 unfold rad;have e:=((tendsto_const_nhds (f:=𝓝 (star a)) (x:=seed ha)).mul (limit_sol ha));rw[mul_one] at e;exact e
lemma z_eq{a u:ℝ}(ha:a<3){p:Pm}(hh:ok ha p)(h:u∈Icc (0:ℝ) 1):DC.lift (sol ha p) u=z ha p u:=field ha hh.1 _ _ hh.2 h
lemma chart{a u:ℝ}(ha:a<3){p:Pm}(hh:ok ha p)(h:u∈Icc (0:ℝ) 1):DC.lift (rad ha p) u=fld ha p u:=by
 change (Core.mode a (DC.clip u):ℂ)*DC.lift (sol ha p) u=_;rw[DC.clip_val h,z_eq ha hh h];rfl
lemma zD{a u:ℝ}(ha:a<3){p:Pm}(hh:ok ha p)(h:u∈Ico (0:ℝ) 1):HasDerivAt (z ha p) (-Iflux ha p u/((Planar.f a u:ℂ)*(Core.mode a u:ℂ)^2)) u:=by
 apply (yD ha hh.1 _ _ h).congr_deriv;rw[q_eq _ _ _ ⟨h.1,h.2.le⟩,invE ha ⟨h.1,h.2.le⟩];unfold Iflux sol;ring
lemma IfluxD{a u:ℝ}(ha:a<3){p:Pm}(hh:ok ha p)(h:u∈Ico (0:ℝ) 1):
 HasDerivAt (Iflux ha p) (2*p.2.2/(Planar.f a u:ℂ)*Iflux ha p u-(Core.mode a u:ℂ)^2*res a p u*z ha p u) u:=by
 apply (Kernel.fluxD ha hh.1 (W ha p*sol ha p) h).congr_deriv
 have e:DC.lift (W ha p*sol ha p) u=DC.lift (W ha p) u*DC.lift (sol ha p) u:=rfl
 rw[e,wE ha p ⟨h.1,h.2.le⟩,z_eq ha hh ⟨h.1,h.2.le⟩];rfl
lemma z0_limit{a:ℝ}(ha:a<3):Tendsto (fun p=>z ha p 0) (𝓝 (star a)) (𝓝 1):=by
 have t: Tendsto (fun p=>sol ha p (DC.clip 0)) _ (𝓝 (1:ℂ)):=(continuous_eval_const (DC.clip 0)).continuousAt (x:=(1:X)) |>.tendsto.comp (limit_sol ha)
 apply t.congr';filter_upwards [neighborhood ha] with p h using z_eq ha h (by norm_num)
lemma iflux0_limit{a:ℝ}(ha:a<3):Tendsto (fun p=>Iflux ha p 0) (𝓝 (star a)) (𝓝 0):=by
 apply tendsto_zero_iff_norm_tendsto_zero.mpr
 apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ (show Tendsto (fun p:Pm=>‖W ha p‖*2) _ (𝓝 0) by simpa using (show Continuous (fun p:Pm=>‖W ha p‖*2) from (wC ha).norm.mul continuous_const).continuousAt (x:=star a) |>.tendsto)
 filter_upwards [neighborhood ha] with p h;have e:=fluxB ha h.1 (W ha p*sol ha p) (u:=0) (by norm_num)
 norm_num at e;exact e.trans ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (normalized_bound ha p.2.2 (invSeed ha) (W ha p)) (norm_nonneg _)))
end AdS4CFT3.Planar.Hor.RN.Mode
