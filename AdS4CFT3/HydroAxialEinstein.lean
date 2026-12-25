import AdS4CFT3.HydroAxialFields
/-! # Full coupled linearized axial Einstein--Maxwell equations
The reconstructed charged fields solve the radial constraint and all
three evolution equations, not just the diagonal master equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Axial
def xp{a:ℝ}(ha:a<3)(p:E)(q:ℂ)(u:ℝ):=w p*q*nu a p/I*phi ha p u/(u:ℂ)
lemma xflux{a u:ℝ}(ha:a<3)(p:E)(q:ℂ)(b:u∈Ioo (0:ℝ) 1):(f a u:ℂ)/(u:ℂ)^2*dx ha p q u=xp ha p q u:=by
 unfold xp dx;field_simp[fn ha ⟨b.1.le,b.2⟩,Complex.ofReal_ne_zero.mpr b.1.ne'] <;> ring
lemma xyEinstein{a u:ℝ}(ha:a<3){p:E}(hh:IsUnit (S ha p))(q:ℂ)(b:u∈Ioo (0:ℝ) 1):
 HasDerivAt (xp ha p q) (-(w p)*Z ha p q u/((u:ℂ)^2*(f a u:ℂ))) u:=by
 have z:=Complex.ofReal_ne_zero.mpr b.1.ne';have f0:=fn ha ⟨b.1.le,b.2⟩
 have idc:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
 apply ((((wave ha hh ⟨b.1.le,b.2⟩).1.const_mul _).fun_div idc z)).congr_deriv
 unfold Z;field_simp[z,f0] <;> ring
lemma radial_constraint{a u:ℝ}(h:0<a)(ha:a<3)(p:E){q:ℂ}(k:q^2=K a p.1)(b:u∈Ico (0:ℝ) 1):
 w p*dt ha p u+q*(f a u:ℂ)*dx ha p q u=w p*(mu a:ℂ)*(u:ℂ)^2*A ha p u:=by
 calc _=w p*(nu a p*p.1)*(u:ℂ)^2/I*phi ha p u:=by
        unfold dx dt;rw[←k];field_simp[fn ha b] <;> ring
      _=_:=by rw[mixK h];unfold A;ring
lemma elCoeff{a:ℝ}(h:0<a)(p:E)(u:ℝ):
 K a p.1*(4*(a:ℂ)*(u:ℂ)^2-mix a p.1*(u:ℂ))=(mu a:ℂ)*nu a p*(p.1*(u:ℂ)^2-K a p.1*(u:ℂ)):=by
 rw[←mu2 h,←mixμ h];linear_combination -(mu a:ℂ)*(u:ℂ)^2*(mixK h p)
lemma maxwell{a u:ℝ}(h:0<a)(ha:a<3){p:E}(hh:IsUnit (S ha p))(b:u∈Ico (0:ℝ) 1):
 HasDerivAt (AP ha p) ((mu a:ℂ)*dt ha p u-((w p)^2/(f a u:ℂ)-K a p.1)*A ha p u) u:=by
 apply ((wave ha hh b).2.const_mul _).congr_deriv
 unfold pot dt A
 linear_combination (norm:=ring) (phi ha p u/I)*(elCoeff h p u)
lemma tyEinstein{a u:ℝ}(h:0<a)(ha:a<3){p:E}(hh:IsUnit (S ha p)){q:ℂ}(k:q^2=K a p.1)(b:u∈Ioo (0:ℝ) 1):
 HasDerivAt (dt ha p) (2/(u:ℂ)*dt ha p u+q/(f a u:ℂ)*Z ha p q u+
 (mu a:ℂ)*(u:ℂ)^2*(AP ha p u/(f a u:ℂ))) u:=by
 have z:=Complex.ofReal_ne_zero.mpr b.1.ne';have f0:=fn ha ⟨b.1.le,b.2⟩
 have idc:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
 apply (((((idc.fun_pow 2).const_mul p.1).fun_sub (idc.const_mul (K a p.1))).const_mul (nu a p/I)).fun_mul (wave ha hh ⟨b.1.le,b.2⟩).1).congr_deriv
 calc _=2/(u:ℂ)*dt ha p u+q/(f a u:ℂ)*Z ha p q u+(nu a p*p.1)*(u:ℂ)^2/I*(piF ha p u/(f a u:ℂ)):=by
        unfold dt Z;rw[←k];field_simp[z,f0] <;> ring
      _=_:=by rw[mixK h];unfold AP;ring
theorem coupled_dynamics{a u:ℝ}(h:0<a)(ha:a<3){p:E}(hh:IsUnit (S ha p)){q:ℂ}(nq:q≠0)(k:q^2=K a p.1)(b:u∈Ioo (0:ℝ) 1):
 HasDerivAt (Hty ha p q) (dt ha p u) u ∧ HasDerivAt (Hxy ha p q) (dx ha p q u) u ∧
 HasDerivAt (A ha p) (AP ha p u/(f a u:ℂ)) u ∧ w p*Hxy ha p q u+q*Hty ha p q u=Z ha p q u ∧
 w p*dt ha p u+q*(f a u:ℂ)*dx ha p q u=w p*(mu a:ℂ)*(u:ℂ)^2*A ha p u ∧
 (f a u:ℂ)/(u:ℂ)^2*dx ha p q u=xp ha p q u ∧
 HasDerivAt (xp ha p q) (-(w p)*Z ha p q u/((u:ℂ)^2*(f a u:ℂ))) u ∧
 HasDerivAt (dt ha p) (2/(u:ℂ)*dt ha p u+q/(f a u:ℂ)*Z ha p q u+(mu a:ℂ)*(u:ℂ)^2*(AP ha p u/(f a u:ℂ))) u ∧
 HasDerivAt (AP ha p) ((mu a:ℂ)*dt ha p u-((w p)^2/(f a u:ℂ)-K a p.1)*A ha p u) u:=
 ⟨tD ha hh nq b,xD ha hh q b,elD ha hh ⟨b.1.le,b.2⟩,gaugeZ ha _ nq _,radial_constraint h ha _ k ⟨b.1.le,b.2⟩,xflux ha _ _ b,xyEinstein ha hh q b,tyEinstein h ha hh k b,maxwell h ha hh ⟨b.1.le,b.2⟩⟩
end AdS4CFT3.Planar.Hydro.Axial
