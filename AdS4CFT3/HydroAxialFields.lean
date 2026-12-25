import AdS4CFT3.HydroDiffusionPole
import AdS4CFT3.HorizonRNEJLDynamics
/-! # Reconstruct both actual metric perturbations and the Maxwell potential
The applied fields are not assumed proportional to an Evans determinant:
here h_xy is integrated, h_ty is reconstructed by its gauge invariant Z,
and A_y is explicit. All three are defined in Schwarzschild radial gauge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Axial
def mu(a:ℝ):ℝ:=2*Real.sqrt a
def nu(a:ℝ)(p:E):ℂ:=mix a p.1/(mu a:ℂ)
def w(p:E):ℂ:=I*p.2
def phi{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=Hor.RN.Sch.E a p.2 u*fld ha p u
def piF{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=Hor.RN.Sch.E a p.2 u*(flux ha p u-p.2*fld ha p u)
def pot(a:ℝ)(p:E)(u:ℝ):=K a p.1-mix a p.1*(u:ℂ)+4*(a:ℂ)*(u:ℂ)^2
lemma fn{a u:ℝ}(ha:a<3)(b:u∈Ico (0:ℝ) 1):(f a u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (positive ha b.1 b.2).ne'
lemma w2(p:E):(w p)^2= -(p.2)^2:=by unfold w;rw[mul_pow,Complex.I_sq];ring
lemma muP{a:ℝ}(h:0<a):0<mu a:=by unfold mu;positivity
lemma mu2{a:ℝ}(h:0<a):(mu a:ℂ)^2=4*(a:ℂ):=by
 exact_mod_cast (show (mu a)^2=4*a by unfold mu;rw[mul_pow,Real.sq_sqrt h.le];ring)
lemma mixμ{a:ℝ}(h:0<a)(p:E):(mu a:ℂ)*nu a p=mix a p.1:=by unfold nu;field_simp[Complex.ofReal_ne_zero.mpr (muP h).ne']
lemma mixK{a:ℝ}(h:0<a)(p:E):nu a p*p.1=(mu a:ℂ)*K a p.1:=by
 apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (muP h).ne');rw[←mul_assoc,mixμ h,←mul_assoc,←pow_two,mu2 h];unfold mix K;field_simp[Complex.ofReal_ne_zero.mpr h.ne'] <;> ring
lemma wave{a u:ℝ}(ha:a<3){p:E}(hh:IsUnit (S ha p))(b:u∈Ico (0:ℝ) 1):
 HasDerivAt (phi ha p) (piF ha p u/(f a u:ℂ)) u ∧
 HasDerivAt (piF ha p) ((pot a p u-(w p)^2/(f a u:ℂ))*phi ha p u) u:=by
 have ph:=Hor.RN.Sch.ED ha p.2 b;rw[Hor.RN.Radial.fE] at ph
 obtain ⟨yd,fp,fd⟩:=charged_shear_equation ha hh ⟨b.1,b.2.le⟩
 constructor
 · apply (ph.fun_mul yd).congr_deriv;unfold piF;rw[←fp];field_simp[fn ha b] <;> ring
 · apply (ph.fun_mul (fd.fun_sub (yd.const_mul p.2))).congr_deriv
   unfold phi pot;rw[w2,←fp];field_simp[fn ha b] <;> ring
def Z{a:ℝ}(ha:a<3)(p:E)(q:ℂ)(u:ℝ):=q*nu a p/I*((f a u:ℂ)*phi ha p u-(u:ℂ)*piF ha p u)
def A{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=K a p.1/I*phi ha p u
def AP{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=K a p.1/I*piF ha p u
def dx{a:ℝ}(ha:a<3)(p:E)(q:ℂ)(u:ℝ):=w p*q*nu a p/I*(u:ℂ)*phi ha p u/(f a u:ℂ)
def dt{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=nu a p/I*(p.1*(u:ℂ)^2-K a p.1*(u:ℂ))*phi ha p u
def Hxy{a:ℝ}(ha:a<3)(p:E)(q:ℂ)(u:ℝ):=∫v in (0:ℝ)..u,dx ha p q v
def Hty{a:ℝ}(ha:a<3)(p:E)(q:ℂ)(u:ℝ):=(Z ha p q u-w p*Hxy ha p q u)/q
lemma xC{a u:ℝ}(ha:a<3){p:E}(hh:IsUnit (S ha p))(q:ℂ)(b:u∈Ico (0:ℝ) 1):ContinuousAt (dx ha p q) u:=
 ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).mul (wave ha hh b).1.continuousAt).div (fD a u).ofReal_comp.continuousAt (fn ha b)
lemma xD{a u:ℝ}(ha:a<3){p:E}(hh:IsUnit (S ha p))(q:ℂ)(b:u∈Ioo (0:ℝ) 1):
 HasDerivAt (Hxy ha p q) (dx ha p q u) u:=by
 have cont:ContinuousOn (dx ha p q) (Ico 0 1):=fun v bv=>(xC ha hh q bv).continuousWithinAt
 apply intervalIntegral.integral_hasDerivAt_right
 · apply ContinuousOn.intervalIntegrable;rw[uIcc_of_le b.1.le];exact cont.mono (fun v hv=>⟨hv.1,hv.2.trans_lt b.2⟩)
 · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (cont.mono Ioo_subset_Ico_self) u b
 · exact xC ha hh q ⟨b.1.le,b.2⟩
lemma zD{a u:ℝ}(ha:a<3){p:E}(hh:IsUnit (S ha p))(q:ℂ)(b:u∈Ico (0:ℝ) 1):
 HasDerivAt (Z ha p q) (w p*dx ha p q u+q*dt ha p u) u:=by
 obtain ⟨pd,jd⟩:=wave ha hh b
 have idc:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
 apply ((((fD a u).ofReal_comp.fun_mul pd).fun_sub (idc.fun_mul jd)).const_mul (q*nu a p/I)).congr_deriv
 unfold dx dt pot fp mix c0;push_cast;field_simp[fn ha b,I_ne_zero] <;> ring
lemma tD{a u:ℝ}(ha:a<3){p:E}(hh:IsUnit (S ha p)){q:ℂ}(nq:q≠0)(b:u∈Ioo (0:ℝ) 1):HasDerivAt (Hty ha p q) (dt ha p u) u:=by
 apply (((zD ha hh q ⟨b.1.le,b.2⟩).fun_sub ((xD ha hh q b).const_mul (w p))).div_const q).congr_deriv
 field_simp[nq] <;> ring
lemma gaugeZ{a:ℝ}(ha:a<3)(p:E){q:ℂ}(nq:q≠0)(u:ℝ):w p*Hxy ha p q u+q*Hty ha p q u=Z ha p q u:=by
 unfold Hty;field_simp[nq];ring
lemma elD{a u:ℝ}(ha:a<3){p:E}(hh:IsUnit (S ha p))(b:u∈Ico (0:ℝ) 1):HasDerivAt (A ha p) (AP ha p u/(f a u:ℂ)) u:=by
 apply ((wave ha hh b).1.const_mul (K a p.1/I)).congr_deriv;unfold AP;ring
lemma phi0{a:ℝ}(ha:a<3)(p:E):phi ha p 0=src ha p:=by
 simp[phi,Hor.RN.Sch.E,DC.depth,src,fld_eq ha p (u:=0) (by norm_num)]
lemma uvtraces{a:ℝ}(ha:a<3)(p:E){q:ℂ}(nq:q≠0):Hxy ha p q 0=0 ∧ Hty ha p q 0=nu a p/I*src ha p ∧ A ha p 0=K a p.1/I*src ha p:=by
 have rx:Hxy ha p q 0=0:=by simp[Hxy]
 refine ⟨rx,?_,?_⟩
 · unfold Hty Z;rw[rx,phi0];simp only[f0,Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul,sub_zero,mul_zero];field_simp[nq] <;> ring
 · unfold A;rw[phi0]
end AdS4CFT3.Planar.Hydro.Axial
