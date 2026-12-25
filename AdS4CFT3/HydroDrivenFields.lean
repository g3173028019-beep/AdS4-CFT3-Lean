import AdS4CFT3.HydroPartnerResolvent
/-! # The actually driven transverse metric/gauge fields and their two-source UV map
Renormalized momentum is defined by the finite radial limit after subtraction
of its universal 1/u source term and a finite local chemical-potential term;
the latter fixes contact convention only, not any pole or residue. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Double
open Axial
def renSingle{a:ℝ}(ha:a<3)(p:E)(u:ℝ):= -dt ha p u/(u:ℂ)^2-K a p.1*nu a p/I*src ha p/(u:ℂ)+(mu a:ℂ)*A ha p 0
lemma dualUV{a:ℝ}(h:0<a)(ha:a<3){p:E}(unit:IsUnit (S ha p)):
 Tendsto (renSingle ha p) (𝓝[>]0) (𝓝 (K a p.1/I*nu a p*Jsrc ha p)) ∧
 HasDerivAt (A ha p) (K a p.1/I*Jsrc ha p) 0:=by
 have pd:=normalUV ha unit
 have ps:Tendsto (fun u:ℝ=>(phi ha p u-src ha p)/(u:ℂ)) (𝓝[>]0) (𝓝 (Jsrc ha p)):=by
   have d:=pd.tendsto_slope_zero_right;simp only[zero_add,Axial.phi0,Complex.real_smul,Complex.ofReal_inv] at d
   simpa only[div_eq_mul_inv,mul_comm] using d
 have pv:Tendsto (phi ha p) (𝓝[>]0) (𝓝 (src ha p)):=by
   simpa only[Axial.phi0] using pd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 constructor
 · have e:=((ps.const_mul (K a p.1)).sub (pv.const_mul p.1)).const_mul (nu a p/I) |>.add_const ((mu a:ℂ)*A ha p 0)
   have v:nu a p/I*(K a p.1*Jsrc ha p-p.1*src ha p)+(mu a:ℂ)*A ha p 0=K a p.1/I*nu a p*Jsrc ha p:=by
     unfold A;rw[Axial.phi0];linear_combination (norm:=ring) -(src ha p/I)*(mixK h p)
   rw[v] at e;apply e.congr';filter_upwards[self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with u b
   change nu a p/I*(K a p.1*((phi ha p u-src ha p)/(u:ℂ))-p.1*phi ha p u)+(mu a:ℂ)*A ha p 0=renSingle ha p u
   unfold renSingle dt;field_simp[Complex.ofReal_ne_zero.mpr (ne_of_gt b)] <;> ring
 · exact pd.const_mul _
def gap(a:ℝ)(p:E):=nu a p-nu a (other a p)
lemma product{a:ℝ}(h:0<a)(p:E):nu a p*nu a (other a p)= -K a p.1:=by
 have mp:nu a (other a p)= -p.1/(mu a:ℂ):=by unfold nu;rw[othermix]
 rw[mp];field_simp[Complex.ofReal_ne_zero.mpr (muP h).ne'];linear_combination (norm:=ring) -(mixK h p)
lemma gap0{a:ℝ}(h:0<a):gap a 0=nu a 0:=by unfold gap nu;rw[othermix];simp
def upSeed(a:ℝ)(p v:E):=I*(v.1-nu a (other a p)/K a p.1*v.2)/gap a p
def dnSeed(a:ℝ)(p v:E):=I*(-v.1+nu a p/K a p.1*v.2)/gap a p
def up{a:ℝ}(ha:a<3)(p v:E):=upSeed a p v/src ha p
def dn{a:ℝ}(ha:a<3)(p v:E):=dnSeed a p v/src ha (other a p)
def drivenSrc{a:ℝ}(ha:a<3)(p v:E)(q:ℂ):E:=
 (up ha p v*Hty ha p q 0+dn ha p v*Hty ha (other a p) q 0,
  up ha p v*A ha p 0+dn ha p v*A ha (other a p) 0)
def obs{a:ℝ}(ha:a<3)(p v:E):E:=
 (K a p.1/I*(nu a p*up ha p v*Jsrc ha p+nu a (other a p)*dn ha p v*Jsrc ha (other a p)),
 K a p.1/I*(up ha p v*Jsrc ha p+dn ha p v*Jsrc ha (other a p)))
def ry{a:ℝ}(ha:a<3)(p v:E)(u:ℝ):=up ha p v*A ha p u+dn ha p v*A ha (other a p) u
def rt{a:ℝ}(ha:a<3)(p v:E)(u:ℝ):=up ha p v*dt ha p u+dn ha p v*dt ha (other a p) u
def rx{a:ℝ}(ha:a<3)(p v:E)(q:ℂ)(u:ℝ):=up ha p v*Hxy ha p q u+dn ha p v*Hxy ha (other a p) q u
def metricY{a:ℝ}(ha:a<3)(p v:E)(q:ℂ)(u:ℝ):=up ha p v*Hty ha p q u+dn ha p v*Hty ha (other a p) q u
theorem two_sources{a:ℝ}(ha:a<3)(p v:E){q:ℂ}(nq:q≠0)(nk:K a p.1≠0)(ng:gap a p≠0)(sp:src ha p≠0)(sm:src ha (other a p)≠0):
 drivenSrc ha p v q=v ∧ rx ha p v q 0=0:=by
 have vp:=uvtraces ha p nq;have vm:=uvtraces ha (other a p) nq
 constructor
 · apply Prod.ext
   · change up ha p v*Hty ha p q 0+dn ha p v*Hty ha (other a p) q 0=v.1
     rw[vp.2.1,vm.2.1];unfold up dn upSeed dnSeed;field_simp[sp,sm,nk,ng,I_ne_zero];unfold gap;ring
   · change up ha p v*A ha p 0+dn ha p v*A ha (other a p) 0=v.2
     rw[vp.2.2,vm.2.2,sameK];unfold up dn upSeed dnSeed;field_simp[sp,sm,nk,ng,I_ne_zero];unfold gap;ring
 · unfold rx;rw[vp.1,vm.1];ring
theorem measured_matrix{a:ℝ}(h:0<a)(ha:a<3)(p v:E){q:ℂ}(nq:q≠0)(nk:K a p.1≠0)(ng:gap a p≠0)(sp:src ha p≠0)(sm:src ha (other a p)≠0)
 (h1:IsUnit (S ha p))(h2:IsUnit (S ha (other a p))):
 metricY ha p v q 0=v.1 ∧ rx ha p v q 0=0 ∧ ry ha p v 0=v.2 ∧
 HasDerivAt (ry ha p v) (obs ha p v).2 0 ∧
 Tendsto (fun u:ℝ=> -rt ha p v u/(u:ℂ)^2-K a p.1*v.1/(u:ℂ)+(mu a:ℂ)*v.2) (𝓝[>]0) (𝓝 (obs ha p v).1):=by
 have s:=two_sources ha p v nq nk ng sp sm
 have m1:=congrArg Prod.fst s.1;have m2:=congrArg Prod.snd s.1
 have cp:=dualUV h ha h1;have cm:=dualUV h ha h2
 refine ⟨m1,s.2,m2,?_,?_⟩
 · apply ((cp.2.const_mul (up ha p v)).fun_add (cm.2.const_mul (dn ha p v))).congr_deriv
   change _=K a p.1/I*(_+_);rw[sameK];ring
 · have lim:=(cp.1.const_mul (up ha p v)).add (cm.1.const_mul (dn ha p v))
   have o:up ha p v*(K a p.1/I*nu a p*Jsrc ha p)+dn ha p v*(K a (other a p).1/I*nu a (other a p)*Jsrc ha (other a p))=(obs ha p v).1:=by rw[sameK];unfold obs;ring
   rw[o] at lim;apply lim.congr';apply Eventually.of_forall;intro u
   change _+_=_
   rw[←m1,←m2];change up ha p v*renSingle ha p u+dn ha p v*renSingle ha (other a p) u=_-K a p.1*(up ha p v*Hty ha p q 0+dn ha p v*Hty ha (other a p) q 0)/(u:ℂ)+(mu a:ℂ)*(up ha p v*A ha p 0+dn ha p v*A ha (other a p) 0)
   rw[(uvtraces ha p nq).2.1,(uvtraces ha (other a p) nq).2.1];unfold renSingle rt;rw[sameK];ring
end AdS4CFT3.Planar.Hydro.Double
