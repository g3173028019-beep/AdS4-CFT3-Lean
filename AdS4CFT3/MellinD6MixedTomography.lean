import AdS4CFT3.MellinD6MixedEdge
/-! # Tomography of the full twist-four 2244 Mellin shell

The actual two low-spin Barnes measurements reconstruct XX, XY, XZ, YY,
YZ and ZZ, as functions of the continuous complex Mellin variable. This is a
conditional spin-tomography result, not a numerical determination of the
two physical data. The edge Ward identity is required in addition to the
on-shell identities. -/
namespace AdS4CFT3.MellinD6MixedTomography
open Polynomial MellinWard MellinD6MixedWard MellinD6MixedSupport MellinD6MixedEdge
noncomputable section
def modes (a:Fin 4→ℂ)(c:Fin 8→ℂ):Polynomial ℂ:=
  monomial 0 (-2*(2*a 0+2*a 1+2*a 2+2*a 3+c 0+c 1+c 2+c 3+c 4+c 5+c 6+c 7))+
  monomial 1 (-(3*c 0+6*c 1+8*c 2+10*c 3+12*c 4+14*c 5+16*c 6+18*c 7))+
  monomial 2 (-(24*a 1+60*a 2+112*a 3+5*c 1+12*c 2+20*c 3+30*c 4+42*c 5+56*c 6+72*c 7))+
  monomial 3 (-(7*c 2+20*c 3+40*c 4+70*c 5+112*c 6+168*c 7))+
  monomial 4 (-(60*a 2+280*a 3+9*c 3+30*c 4+70*c 5+140*c 6+252*c 7))+
  monomial 5 (-(11*c 4+42*c 5+112*c 6+252*c 7))+
  monomial 6 (-(112*a 3+13*c 5+56*c 6+168*c 7))+
  monomial 7 (-3*(5*c 6+24*c 7))+
  monomial 8 (-17*c 7)
theorem evaluate_modes (a:Fin 4→ℂ)(c:Fin 8→ℂ)(w:ℂ):
    (modes a c).eval w=J (xp a) (yp c) (1+w):=by
  simp only [modes,J,xp,yp,eval_add,eval_monomial];ring
set_option maxHeartbeats 1000000 in
theorem solve (a:Fin 4→ℂ)(c:Fin 8→ℂ)(H:∀v:ℂ,Good v→J (xp a) (yp c) v=0)
    (hh:xp a (-1)=0):c 0=c 2/5-c 4/7 ∧
    c 1= -17*c 2/20+41*c 4/84 ∧
    c 3= -7*c 2/20-13*c 4/12 ∧
    c 5= -11*c 4/42 ∧
    c 6=0 ∧
    c 7=0 ∧
    a 0=11*c 2/100-311*c 4/1960 ∧
    a 1= -13*c 2/80+29*c 4/96 ∧
    a 2=21*c 2/400-73*c 4/420 ∧
    a 3=143*c 4/4704:=by
  have eq:modes a c=0:=by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi:Function.Injective (fun n:ℕ=>(n:ℂ)+1):=by intro i j h;exact_mod_cast add_right_cancel h
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩;simp only [Set.mem_setOf_eq,evaluate_modes,eval_zero]
    apply H;constructor
    · intro h;have z:=congrArg Complex.re h;norm_num at z;linarith [Nat.cast_nonneg (α:=ℝ) n]
    · intro h;have z:=congrArg Complex.re h;norm_num at z;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hz (k:ℕ):=(congrArg (fun p:Polynomial ℂ=>p.coeff k) eq)
  have h0:(-2*(2*a 0+2*a 1+2*a 2+2*a 3+c 0+c 1+c 2+c 3+c 4+c 5+c 6+c 7))=0:=by
    have e:(modes a c).coeff 0=(-2*(2*a 0+2*a 1+2*a 2+2*a 3+c 0+c 1+c 2+c 3+c 4+c 5+c 6+c 7)):=by norm_num [modes,coeff_add,coeff_monomial,Finsupp.single_apply]
    simpa only [e,coeff_zero] using hz 0
  have h1:(-(3*c 0+6*c 1+8*c 2+10*c 3+12*c 4+14*c 5+16*c 6+18*c 7))=0:=by
    have e:(modes a c).coeff 1=(-(3*c 0+6*c 1+8*c 2+10*c 3+12*c 4+14*c 5+16*c 6+18*c 7)):=by norm_num [modes,coeff_add,coeff_monomial,Finsupp.single_apply]
    simpa only [e,coeff_zero] using hz 1
  have h2:(-(24*a 1+60*a 2+112*a 3+5*c 1+12*c 2+20*c 3+30*c 4+42*c 5+56*c 6+72*c 7))=0:=by
    have e:(modes a c).coeff 2=(-(24*a 1+60*a 2+112*a 3+5*c 1+12*c 2+20*c 3+30*c 4+42*c 5+56*c 6+72*c 7)):=by norm_num [modes,coeff_add,coeff_monomial,Finsupp.single_apply]
    simpa only [e,coeff_zero] using hz 2
  have h3:(-(7*c 2+20*c 3+40*c 4+70*c 5+112*c 6+168*c 7))=0:=by
    have e:(modes a c).coeff 3=(-(7*c 2+20*c 3+40*c 4+70*c 5+112*c 6+168*c 7)):=by norm_num [modes,coeff_add,coeff_monomial,Finsupp.single_apply]
    simpa only [e,coeff_zero] using hz 3
  have h4:(-(60*a 2+280*a 3+9*c 3+30*c 4+70*c 5+140*c 6+252*c 7))=0:=by
    have e:(modes a c).coeff 4=(-(60*a 2+280*a 3+9*c 3+30*c 4+70*c 5+140*c 6+252*c 7)):=by norm_num [modes,coeff_add,coeff_monomial,Finsupp.single_apply]
    simpa only [e,coeff_zero] using hz 4
  have h5:(-(11*c 4+42*c 5+112*c 6+252*c 7))=0:=by
    have e:(modes a c).coeff 5=(-(11*c 4+42*c 5+112*c 6+252*c 7)):=by norm_num [modes,coeff_add,coeff_monomial,Finsupp.single_apply]
    simpa only [e,coeff_zero] using hz 5
  have h6:(-(112*a 3+13*c 5+56*c 6+168*c 7))=0:=by
    have e:(modes a c).coeff 6=(-(112*a 3+13*c 5+56*c 6+168*c 7)):=by norm_num [modes,coeff_add,coeff_monomial,Finsupp.single_apply]
    simpa only [e,coeff_zero] using hz 6
  have h7:(-3*(5*c 6+24*c 7))=0:=by
    have e:(modes a c).coeff 7=(-3*(5*c 6+24*c 7)):=by norm_num [modes,coeff_add,coeff_monomial,Finsupp.single_apply]
    simpa only [e,coeff_zero] using hz 7
  have h8:(-17*c 7)=0:=by
    have e:(modes a c).coeff 8=(-17*c 7):=by norm_num [modes,coeff_add,coeff_monomial,Finsupp.single_apply]
    simpa only [e,coeff_zero] using hz 8
  norm_num [xp] at hh
  repeat' constructor
  · linear_combination (-8925*h0+2975*h1-595*h3+425*h5-714*h7+504*h8-35700*hh)/8925
  · linear_combination (53550*h0-35700*h1+12495*h3-11475*h5+23324*h7-20664*h8+214200*hh)/107100
  · linear_combination (-765*h3+1275*h5-3808*h7+4788*h8)/15300
  · linear_combination (-15*h5+112*h7-252*h8)/630
  · linear_combination (-17*h7+72*h8)/255
  · linear_combination (-1*h8)/17
  · linear_combination (1561875*h0-1041250*h1+624750*h2-91630*h3-374850*h4+287300*h5+446250*h6-1058386*h7+548646*h8+21241500*hh)/14994000
  · linear_combination (-12750*h0+8500*h1-5100*h2-170*h3+5100*h4-2975*h5-7650*h6+16116*h7-8376*h8-51000*hh)/122400
  · linear_combination (16065*h3-35700*h4+5100*h5+89250*h6-158032*h7+82152*h8)/2142000
  · linear_combination (3315*h5-10710*h6+15232*h7-7812*h8)/1199520
def Xrow (p q v:ℂ):=11*p/100-311*q/1960+(-13*p/80+29*q/96)*v^2+(21*p/400-73*q/420)*v^4+143*q/4704*v^6
def Yrow (p q v:ℂ):=p/5-q/7+(-17*p/20+41*q/84)*v+p*v^2+(-7*p/20-13*q/12)*v^3+q*v^4-11*q/42*v^5
def model (p q v:ℂ):Quad ℂ:=⟨Xrow p q v,Yrow p q v,Yrow p q (-v),0,0,0⟩
theorem quad_ext (P Q:Quad ℂ)(h₁:P.xx=Q.xx)(h₂:P.xy=Q.xy)(h₃:P.xz=Q.xz)
    (h₄:P.yy=Q.yy)(h₅:P.yz=Q.yz)(h₆:P.zz=Q.zz):P=Q:=by cases P;cases Q;simp_all
structure Regular (M:Amp):Prop where
  yy:Continuous (fun v=>(on M v).yy)
  yz:Continuous (fun v=>(on M v).yz)
  zz:Continuous (fun v=>(on M v).zz)
theorem shell {M:Amp}(D:Local M)(W:Ward M)(E:Edge M)(C:Regular M)(v:ℂ):
    on M v=model (D.PY.coeff 2) (D.PY.coeff 4) v:=by
  let a:Fin 4→ℂ:=fun i=>D.PX.coeff (2*i.val)
  let c:Fin 8→ℂ:=fun i=>D.PY.coeff i
  have x:(fun u=>(on M u).xx)=xp a:=funext fun u=>(forms D u).1
  have y:(fun u=>(on M u).xy)=yp c:=funext fun u=>(forms D u).2.1
  have edge':xp a (-1)=0:=by rw [←x];exact endpoint D E
  obtain ⟨c0,c1,c3,c5,c6,c7,a0,a1,a2,a3⟩:=solve a c (fun u g=>by rw [←x,←y];exact equation W g) edge'
  have Xv (u:ℂ):xp a u=Xrow (c 2) (c 4) u:=by rw [xp,a0,a1,a2,a3];unfold Xrow;ring
  have Yv (u:ℂ):yp c u=Yrow (c 2) (c 4) u:=by rw [yp,c0,c1,c3,c5,c6,c7];unfold Yrow;ring
  have f:=forms D v
  apply quad_ext
  · exact f.1.trans (Xv v)
  · exact f.2.1.trans (Yv v)
  · exact f.2.2.trans (Yv (-v))
  · exact extend_zero C.yy (fun _ g=>(quadratic W g).1) v
  · exact extend_zero C.yz (fun _ g=>(quadratic W g).2.1) v
  · exact extend_zero C.zz (fun _ g=>(quadratic W g).2.2) v
theorem tomography {M:Amp}(D:Local M)(W:Ward M)(E:Edge M)(C:Regular M)(v:ℂ):
    on M v=model (350/3*measure M 0+1617*measure M 2) (4851/5*measure M 2) v:=by
  rw [shell D W E C v,(recover D W).1,(recover D W).2]
#print axioms tomography
end
end AdS4CFT3.MellinD6MixedTomography
