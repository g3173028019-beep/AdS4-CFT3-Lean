import AdS4CFT3.HydroAxialEinstein
/-! # Physical boundary conditions and a nonzero shear-momentum normalizable mode
On the actual hydrodynamic quasinormal curve all three metric/gauge sources
vanish. The renormalized radial momentum and electric-current coefficients
are nonzero for nonzero small momentum. Both gauge-invariant EF fluctuations
have regular horizon data; the zero of the master source is not a pure gauge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Axial
def momentum{a:ℝ}(ha:a<3)(p:E):= -(nu a p)*K a p.1/I*derivUV ha p
def shear{a:ℝ}(ha:a<3)(p:E)(q:ℂ):=w p*q*nu a p/I*derivUV ha p
def electric{a:ℝ}(ha:a<3)(p:E):=K a p.1/I*derivUV ha p
lemma phiUV{a:ℝ}(ha:a<3){p:E}(hh:IsUnit (S ha p))(z:src ha p=0):
 HasDerivAt (phi ha p) (derivUV ha p) 0:=by
 apply (wave ha hh (u:=0) (by norm_num)).1.congr_deriv
 have fy:fld ha p 0=0:=by rw[←fld_eq ha p (by norm_num)];exact z
 have ef:=flux_eq ha hh (u:=0) (by norm_num);simp only[f0,Complex.ofReal_one,one_mul] at ef
 simp[piF,Hor.RN.Sch.E,DC.depth,ef.symm,fy,derivUV]
lemma phiSlope{a:ℝ}(ha:a<3){p:E}(hh:IsUnit (S ha p))(z:src ha p=0):
 Tendsto (fun u:ℝ=>phi ha p u/(u:ℂ)) (𝓝[>]0) (𝓝 (derivUV ha p)):=by
 have d:=(phiUV ha hh z).tendsto_slope_zero_right
 simp only[zero_add,phi0,z,sub_zero,Complex.real_smul,Complex.ofReal_inv] at d
 simpa only[div_eq_mul_inv,mul_comm] using d
theorem boundary_response{a:ℝ}(ha:a<3){p:E}(hh:IsUnit (S ha p))(z:src ha p=0)(q:ℂ):
 Tendsto (fun u:ℝ=>dt ha p u/(u:ℂ)^2) (𝓝[>]0) (𝓝 (momentum ha p)) ∧
 Tendsto (fun u:ℝ=>dx ha p q u/(u:ℂ)^2) (𝓝[>]0) (𝓝 (shear ha p q)) ∧
 HasDerivAt (A ha p) (electric ha p) 0:=by
 have ps:=phiSlope ha hh z
 have uv:Tendsto (fun u:ℝ=>(u:ℂ)) (𝓝[>]0) (𝓝 0):=by simpa only[Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
 have fT:Tendsto (fun u:ℝ=>(f a u:ℂ)) (𝓝[>]0) (𝓝 1):=by simpa only[f0,Complex.ofReal_one] using (fD a 0).ofReal_comp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
 refine ⟨?_,?_,(phiUV ha hh z).const_mul _⟩
 · have e:=(((uv.const_mul p.1).sub_const (K a p.1)).mul ps).const_mul (nu a p/I)
   have e0:nu a p/I*((p.1*0-K a p.1)*derivUV ha p)=momentum ha p:=by unfold momentum;ring
   rw[e0] at e;apply e.congr'
   filter_upwards[self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with u b
   unfold dt;field_simp[Complex.ofReal_ne_zero.mpr (ne_of_gt b)] <;> ring
 · have e:=(ps.div fT (by norm_num: (1:ℂ)≠0)).const_mul (w p*q*nu a p/I)
   rw[div_one] at e;apply e.congr'
   filter_upwards[self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with u b c
   change (w p*q*nu a p/I)*((phi ha p u/(u:ℂ))/(f a u:ℂ))=dx ha p q u/(u:ℂ)^2
   unfold dx;field_simp[Complex.ofReal_ne_zero.mpr (ne_of_gt b),fn ha ⟨le_of_lt b,c⟩] <;> ring
def zEF{a:ℝ}(ha:a<3)(p:E)(q:ℂ)(u:ℝ):=q*nu a p/I*((f a u:ℂ)*fld ha p u-(u:ℂ)*(flux ha p u-p.2*fld ha p u))
def aEF{a:ℝ}(ha:a<3)(p:E)(u:ℝ):=K a p.1/I*fld ha p u
lemma incoming{a:ℝ}(ha:a<3)(p:E)(q:ℂ)(u:ℝ):
 Z ha p q u=Hor.RN.Sch.E a p.2 u*zEF ha p q u ∧ A ha p u=Hor.RN.Sch.E a p.2 u*aEF ha p u ∧
 Continuous (zEF ha p q) ∧ Continuous (aEF ha p) ∧ zEF ha p q 1=q*nu a p/I*p.2 ∧ aEF ha p 1=K a p.1/I:=by
 have cy:Continuous (fld ha p):=continuous_iff_continuousAt.mpr (fun x=>(fldD ha p x).continuousAt)
 have cj:Continuous (flux ha p):=continuous_iff_continuousAt.mpr (fun x=>(fluxD ha p x).continuousAt)
 have cf:Continuous (fun v:ℝ=>(f a v:ℂ)):=continuous_iff_continuousAt.mpr (fun x=>(fD a x).ofReal_comp.continuousAt)
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · unfold Z zEF phi piF;ring
 · unfold A aEF phi;ring
 · exact continuous_const.mul ((cf.mul cy).sub (Complex.continuous_ofReal.mul (cj.sub (continuous_const.mul cy))))
 · exact continuous_const.mul cy
 · simp[zEF,(horizon_regular ha p).1,(horizon_regular ha p).2.1]
 · simp[aEF,(horizon_regular ha p).1]
lemma nuC(a:ℝ):Continuous (nu a):=by unfold nu mix;fun_prop
lemma nu0{a:ℝ}(h:0<a):nu a 0≠0:=by
 unfold nu mix c0;simp only[Prod.fst_zero,add_zero];apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr (muP h).ne')
 exact_mod_cast (by positivity:3*(1+a)≠(0:ℝ))
theorem physical_source_free{a:ℝ}(h:0<a)(ha:a<3):∀ᶠx in 𝓝[≠](0:ℂ),∀q:ℂ,q^2=x→
 let p:=curve h ha x
 (Hxy ha p q 0=0 ∧ Hty ha p q 0=0 ∧ A ha p 0=0) ∧
 (momentum ha p≠0 ∧ electric ha p≠0 ∧ w p*momentum ha p+q*shear ha p q=0) ∧
 Tendsto (fun u:ℝ=>dt ha p u/(u:ℂ)^2) (𝓝[>]0) (𝓝 (momentum ha p)) ∧
 Tendsto (fun u:ℝ=>dx ha p q u/(u:ℂ)^2) (𝓝[>]0) (𝓝 (shear ha p q)) ∧ HasDerivAt (A ha p) (electric ha p) 0:=by
 have ct:Tendsto (curve h ha) (𝓝 0) (𝓝 0):=curve0 h ha ▸ (curveA h ha).continuousAt.tendsto
 have nn:=((nuC a).continuousAt.tendsto.comp ct).eventually_ne (nu0 h)
 filter_upwards[(true_pole h ha).filter_mono nhdsWithin_le_nhds,nn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x bp nuu nz q eq
 let p:=curve h ha x
 have k:K a p.1=x:=bp.1
 have x0:x≠0:=nz
 have q0:q≠0:=fun qz=>x0 (by rw[←eq,qz];norm_num)
 obtain ⟨xs,ts,es⟩:=uvtraces ha p q0
 have mz:src ha p=0:=bp.2.1
 have dv:derivUV ha p≠0:=bp.2.2.2
 have nuN:nu a p≠0:=nuu
 have kN:K a p.1≠0:=k ▸ x0
 refine ⟨⟨xs,by rw[ts,mz,mul_zero],by rw[es,mz,mul_zero]⟩,⟨?_,?_,?_⟩,boundary_response ha bp.2.2.1 mz q⟩
 · exact mul_ne_zero (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr nuN) kN) I_ne_zero) dv
 · exact mul_ne_zero (div_ne_zero kN I_ne_zero) dv
 · unfold momentum shear;rw[k,←eq];ring
end AdS4CFT3.Planar.Hydro.Axial
