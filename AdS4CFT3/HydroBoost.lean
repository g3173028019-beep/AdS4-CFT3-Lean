import AdS4CFT3.HydroChargedWave
/-! # The normalized zero mode is the actual infinitesimal boost
The polynomial field u is identified with the unique Banach inverse
solution, including horizon derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro
open Hor.RN.Mode (U)
lemma lift_id(W:X)(u:DC.Dom):DC.lift W u=W u:=by unfold DC.lift;congr 1;apply Subtype.ext;exact DC.clip_val u.property
lemma ext_lift{W Z:X}(h:EqOn (DC.lift W) (DC.lift Z) (Ico (0:ℝ) 1)):W=Z:=by
 have e:=h.closure (DC.liftC W) (DC.liftC Z);rw[closure_Ico zero_ne_one] at e
 ext u;simpa only[lift_id] using e u.property
lemma Eprod(l:ℝ)(W:X):ew l*ix l W=W:=by
 have eq:=ixew l
 unfold ix at eq ⊢;rw[←mul_assoc,mul_comm (ew l),eq,one_mul]
lemma ixinj(l:ℝ):Function.Injective (ix l):=by
 intro W Z h;have e:=congrArg (fun q:X=>ew l*q) h;simpa only[Eprod] using e
lemma ixsub(l:ℝ)(W Z:X):ix l (W-Z)=ix l W-ix l Z:=mul_sub ..
lemma ixM(l:ℝ)(V W:X):ix l (V*W)=V*ix l W:=by unfold ix;ring
def yw0{a:ℝ}(ha:a<3):X:=ew (lam a)-T0 ha (ew (lam a))
lemma ytest{a:ℝ}(ha:a<3):ix (lam a) (yw0 ha)=U:=by
 unfold yw0;rw[ixsub,ixew]
 apply ext_lift;intro u hu
 change 1-DC.lift (ix (lam a) (T (lamP ha) (ew (lam a)))) u=_
 rw[unT (lamP ha) _ ⟨hu.1,hu.2.le⟩,ixew]
 change 1-(∫_ in u..1,(1:ℂ))=((DC.clip u:ℝ):ℂ)
 rw[DC.clip_val ⟨hu.1,hu.2.le⟩,intervalIntegral.integral_const];rw[Complex.real_smul];push_cast;ring
lemma fpU(a:ℝ){u:ℝ}(hu:u∈Icc (0:ℝ) 1):DC.lift (V a 0*U) u=(fp a u:ℂ):=by
 change DC.lift (V a 0) u*((DC.clip u:ℝ):ℂ)=_
 rw[vE _ hu,DC.clip_val hu];simp only[K,mix,c0,Prod.fst_zero,Prod.snd_zero,zero_mul,zero_div,add_zero,fp];push_cast;ring
lemma intfp(a:ℝ){u:ℝ}(hu:u∈Icc (0:ℝ) 1):prim (V a 0*U) u= -(f a u:ℂ):=by
 have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=u) (b:=1) (fun t _=>(fD a t).ofReal_comp) ((show Continuous (fun t:ℝ=>(fp a t:ℂ)) by unfold fp;fun_prop).intervalIntegrable ..)
 unfold prim;rw[←show (f a 1:ℂ)-(f a u:ℂ)= -(f a u:ℂ) by simp,←e]
 apply intervalIntegral.integral_congr;intro v hv;rw[uIcc_of_le hu.2] at hv;exact fpU a ⟨hu.1.trans hv.1,hv.2⟩
lemma jtest{a:ℝ}(ha:a<3):J0 ha (V a 0*yw0 ha)= -ew (lam a):=by
 apply ixinj (lam a);apply ext_lift;intro u hu
 have d:=unJ ha (lamP ha) (V a 0*yw0 ha) ⟨hu.1,hu.2.le⟩
 rw[ixM,ytest,intfp _ ⟨hu.1,hu.2.le⟩] at d
 have nf:((f a u:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (positive ha hu.1 hu.2).ne'
 have one:ix (lam a) (-ew (lam a))= -1:=by
   ext v;have c:=congrArg (fun W:X=>W v) (ixew (lam a))
   change ew (-lam a) v*ew (lam a) v=1 at c
   change ew (-lam a) v* -(ew (lam a) v)= -1;rw[mul_neg,c]
 rw[one];change _= -(1:ℂ)
 apply mul_left_cancel₀ nf;rw[mul_neg,mul_one];exact d
theorem boosted_mode{a:ℝ}(ha:a<3):P ha 0=1 ∧ Y ha 0=U:=by
 have e:=jtest ha
 change J0 ha (V a 0*(ew (lam a)-T0 ha (ew (lam a))))= -ew (lam a) at e
 rw[mul_sub,map_sub] at e
 have test:S ha 0 (ew (lam a))=rhs ha 0:=by
   change ew (lam a)-J0 ha (V a 0*T0 ha (ew (lam a)))+(2*(0:ℂ)) • J0 ha (ew (lam a))= -J0 ha (V a 0*ew (lam a))
   ext u;have eq:=congrArg (fun W:X=>W u) e
   change J0 ha (V a 0*ew (lam a)) u-J0 ha (V a 0*T0 ha (ew (lam a))) u= -ew (lam a) u at eq
   change ew (lam a) u-J0 ha (V a 0*T0 ha (ew (lam a))) u+ (2*(0:ℂ))*_= -J0 ha (V a 0*ew (lam a)) u
   linear_combination eq
 have p:Pw ha 0=ew (lam a):=(fixed_unique ha (Sunit0 ha) _ test).symm
 constructor
 · change ix (lam a) (Pw ha 0)=1;rw[p,ixew]
 · change ix (lam a) (ew (lam a)-T0 ha (Pw ha 0))=U;rw[p];exact ytest ha
end AdS4CFT3.Planar.Hydro
