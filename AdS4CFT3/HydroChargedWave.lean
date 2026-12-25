import AdS4CFT3.HydroIngoingResolvent
/-! # Genuine ingoing shear equation with both regular singular endpoints treated
We undo the exponential norm and differentiate actual radial integrals. The
horizon is not used as an ordinary point of the divided blackening function. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro
def prim(W:X)(u:ℝ):=∫v in u..1,DC.lift W v
lemma primD(W:X)(u:ℝ):HasDerivAt (prim W) (-DC.lift W u) u:=by
 exact intervalIntegral.integral_hasDerivAt_left ((DC.liftC W).intervalIntegrable ..) (DC.liftC W).stronglyMeasurable.stronglyMeasurableAtFilter (DC.liftC W).continuousAt
def ix(l:ℝ)(W:X):X:=ew (-l)*W
lemma ixew(l:ℝ):ix l (ew l)=1:=by
 ext u;change (Real.exp (-l*(u:ℝ)):ℂ)*(Real.exp (l*(u:ℝ)):ℂ)=1
 rw[←Complex.ofReal_mul,←Real.exp_add];simp
lemma unT{l u:ℝ}(hl:0<l)(W:X)(hu:u∈Icc (0:ℝ) 1):DC.lift (ix l (T hl W)) u=prim (ix l W) u:=by
 change (Real.exp (-l*(DC.clip u:ℝ)):ℂ)*((1-((DC.clip u:ℝ):ℂ))*avg l W (DC.clip u))=_
 rw[DC.clip_val hu,←tailE];unfold tail prim
 rw[←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro v hv
 rw[uIcc_of_le hu.2] at hv
 have vv:v∈Icc (0:ℝ) 1:=⟨hu.1.trans hv.1,hv.2⟩
 change _*((Real.exp (l*(u-v)):ℂ)*DC.lift W v)=(Real.exp (-l*(DC.clip v:ℝ)):ℂ)*DC.lift W v
 rw[DC.clip_val vv,←mul_assoc,←Complex.ofReal_mul,←Real.exp_add,show -l*u+l*(u-v) = -l*v by ring]
lemma unJ{a l u:ℝ}(ha:a<3)(hl:0<l)(W:X)(hu:u∈Icc (0:ℝ) 1):
 (f a u:ℂ)*DC.lift (ix l (J ha hl W)) u=prim (ix l W) u:=by
 rw[←unT hl W hu]
 change (f a u:ℂ)*((Real.exp (-l*(DC.clip u:ℝ)):ℂ)*(avg l W (DC.clip u)/(normF a (DC.clip u):ℂ)))=
  (Real.exp (-l*(DC.clip u:ℝ)):ℂ)*((1-((DC.clip u:ℝ):ℂ))*avg l W (DC.clip u))
 rw[DC.clip_val hu,fac];push_cast;field_simp[Complex.ofReal_ne_zero.mpr (Hor.RN.Core.gpos ha hu).ne']
 <;> ring
def force{a:ℝ}(ha:a<3)(p:E):X:=(2*p.2) • P ha p+V a p*Y ha p
def fld{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=1-prim (P ha p) u
def flux{a:ℝ}(ha:a<3)(p:E)(u:ℝ):= -prim (force ha p) u
lemma fld_eq{a u:ℝ}(ha:a<3)(p:E)(hu:u∈Icc (0:ℝ) 1):DC.lift (Y ha p) u=fld ha p u:=by
 have e:=unT (lamP ha) (Pw ha p) hu
 have i:=congrArg (fun W:X=>DC.lift W u) (ixew (lam a))
 change DC.lift (ew (-lam a)*ew (lam a)) u=1 at i
 change _*(_-_) = 1-prim (P ha p) u
 rw[mul_sub];change DC.lift (ew (-lam a)*ew (lam a)) u-DC.lift (ix (lam a) (T (lamP ha) (Pw ha p))) u=_
 rw[i,e];rfl
lemma flux_eq{a u:ℝ}(ha:a<3){p:E}(h:IsUnit (S ha p))(hu:u∈Icc (0:ℝ) 1):(f a u:ℂ)*DC.lift (P ha p) u=flux ha p u:=by
 let W: X:=(2*p.2) • Pw ha p+V a p*Yw ha p
 have i:ix (lam a) W=force ha p:=by
   ext t;change _*((2*p.2)*_+_*_)=(2*p.2)*(_*_)+_*(_*_);ring
 have e:=unJ ha (lamP ha) W hu;rw[i] at e
 have j:Pw ha p= -(J0 ha W):=(regular_integral_equations ha h).1
 unfold P;rw[j];change _*(_* -_)= -prim (force ha p) u
 rw[mul_neg,mul_neg];exact congrArg Neg.neg e
lemma fldD{a:ℝ}(ha:a<3)(p:E)(u:ℝ):HasDerivAt (fld ha p) (DC.lift (P ha p) u) u:=by
 apply ((hasDerivAt_const u (1:ℂ)).fun_sub (primD (P ha p) u)).congr_deriv;abel
lemma fluxD{a:ℝ}(ha:a<3)(p:E)(u:ℝ):HasDerivAt (flux ha p) (DC.lift (force ha p) u) u:=by
 apply (primD (force ha p) u).fun_neg.congr_deriv;abel
lemma vE{a u:ℝ}(p:E)(hu:u∈Icc (0:ℝ) 1):
 DC.lift (V a p) u=K a p.1-mix a p.1*(u:ℂ)+4*(a:ℂ)*(u:ℂ)^2:=by
 simp only[DC.lift,V,ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
   ContinuousMap.pow_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one,Hor.RN.Mode.U,ContinuousMap.coe_mk,DC.clip_val hu]
theorem charged_shear_equation{a u:ℝ}(ha:a<3){p:E}(h:IsUnit (S ha p))(hu:u∈Icc (0:ℝ) 1):
 HasDerivAt (fld ha p) (DC.lift (P ha p) u) u ∧ (f a u:ℂ)*DC.lift (P ha p) u=flux ha p u ∧
 HasDerivAt (flux ha p) (2*p.2*DC.lift (P ha p) u+
 (K a p.1-mix a p.1*(u:ℂ)+4*(a:ℂ)*(u:ℂ)^2)*fld ha p u) u:=by
 refine ⟨fldD ha p u,flux_eq ha h hu,?_⟩
 have e:DC.lift (force ha p) u=2*p.2*DC.lift (P ha p) u+DC.lift (V a p) u*DC.lift (Y ha p) u:=rfl
 simpa only[e,vE p hu,fld_eq ha p hu] using fluxD ha p u
theorem horizon_regular{a:ℝ}(ha:a<3)(p:E):fld ha p 1=1 ∧ flux ha p 1=0 ∧ Continuous (DC.lift (P ha p)):=by
 simp[fld,flux,prim,DC.liftC]
end AdS4CFT3.Planar.Hydro
