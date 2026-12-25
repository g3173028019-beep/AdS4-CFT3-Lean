import AdS4CFT3.D4Majorana
/-! The algebraic IIA supersymmetry condition evaluated on the actual
wrapped probe. The dilatino equation projects 32→24 components; solving
its intersection with either kappa eigenspace gives 12, not half of an
assumed background multiplet. Tangent supercovariant RR transport
preserves kappa. At the static geodesic centre the time gravitino equation
gives signed energy ±1/2. No assertion about omitted global boundary data. -/
noncomputable section
namespace AdS4CFT3.D4KillingProjection
open D4FermionClifford D4KappaRank D4FermionRR
/-- Overall nonzero coefficient 3/(4R) omitted. -/
def dilatino:End:=F2ch-F4
def allowed (s:State):Bool:=
 let a:=(bits s).getLsbD 2
 let b:=(bits s).getLsbD 3
 let c:=(bits s).getLsbD 4
 !(a==b && b==c)
def gate (s:State):ℂ:=if allowed s then 0 else if (bits s).getLsbD 4 then 4*Complex.I else -4*Complex.I
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 600000 in
theorem delta_reduce : act (gam 0)*dilatino=(-act k2-act k1+act triple-act k3)*act kap:=by
 simp only [dilatino,F2ch,F4,mul_sub,mul_add,←act_comp,time_rows.1,time_rows.2.1,time_rows.2.2.1,time_rows.2.2.2,act_neg]
 simp only [act_comp,sub_mul,add_mul]
 rw [show (-act k2)*act kap= -(act k2*act kap) from neg_mul (act k2) (act kap)]
 simp [sub_eq_add_neg]
private theorem mask (a b c:Bool) (t:ℂ):
  -(D4FermionRR.eig b*t)-D4FermionRR.eig a*t+D4FermionRR.eig a*(D4FermionRR.eig b*(D4FermionRR.eig c*t))-D4FermionRR.eig c*t=
  (if !(a==b && b==c) then 0 else if c then 4*Complex.I else -4*Complex.I)*t:=by
 cases a <;> cases b <;> cases c <;> norm_num [D4FermionRR.eig] <;> ring_nf <;> norm_num [Complex.I_sq,pow_succ] <;> ring
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 600000 in
theorem on_component (v:Spin) (s:State):
 act (gam 0) (dilatino v) s=gate s*act kap v s:=by
 change (act (gam 0)*dilatino) v s=_;rw [delta_reduce]
 simp only [Module.End.mul_apply,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.neg_apply,Pi.neg_apply,
  Pi.sub_apply,Pi.add_apply,triple,act_comp,kahler_rows.1,kahler_rows.2.1,kahler_rows.2.2,biv_apply]
 exact mask _ _ _ _
theorem time_square:act (gam 0)*act (gam 0)= -(1:End):=by
 rw [←act_comp,clifford.1];simp [act_neg]
theorem in_dilatino {k:ℂ} (hk:k≠0) (v:Spin) (hv:act kap v=k • v):
   dilatino v=0 ↔ ∀s,allowed s=false→v s=0:=by
 constructor
 · intro h s hs;have E:=on_component v s
   rw [h,map_zero,hv] at E
   change (0:ℂ)=gate s*(k*v s) at E
   have ng:gate s≠0:=by unfold gate;rw [hs];cases (bits s).getLsbD 4 <;> norm_num [Complex.I_ne_zero]
   exact (mul_eq_zero.mp ((mul_eq_zero.mp E.symm).resolve_left ng)).resolve_left hk
 · intro h
   have z:act (gam 0) (dilatino v)=0:=by
    funext s;rw [on_component,hv];change gate s*(k*v s)=0
    cases hs:allowed s with
    | false=>rw [h s hs,mul_zero,mul_zero]
    | true=>simp [gate,hs]
   have Z:=congrArg (act (gam 0)) z
   change (act (gam 0)*act (gam 0)) (dilatino v)=_ at Z
   simpa [time_square] using Z
theorem counts :
 (Finset.univ.filter (fun s:State=>allowed s=true)).card=24 ∧
 (Finset.univ.filter (fun j:Fin 16=>allowed (even j))).card=12 ∧
 (∀o:Bool,(Finset.univ.filter (fun j:Fin 16=>allowed (even j) && ((bits (even j)).getLsbD 4==o))).card=6) ∧
 (∀s,allowed (swap s)=allowed s) := by decide
/-- Worldvolume gravitino's time generator, with R_AdS/R=1/2. -/
def timeClock : End := (Complex.I/8:ℂ) • ((F2ch+(3:ℂ) • F4)*act (gam 0))
theorem time_form:timeClock=(-Complex.I/8:ℂ) • (act (gam 0)*(F2ch+(3:ℂ) • F4)):=by
 have A:∀j,comp (col j) (gam 0)=shift 2 (comp (gam 0) (col j)):=by decide
 simp only [timeClock,F2ch,F4,add_mul,mul_add,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,←act_comp]
 simp_rw [A];simp only [act_neg];module
theorem clock (v:Spin) (h:dilatino v=0):
  timeClock v=(-Complex.I/2:ℂ) • act k3 (act kap v):=by
 have W:F2ch v=F4 v:=sub_eq_zero.mp h
 rw [time_form];simp only [LinearMap.smul_apply,Module.End.mul_apply,LinearMap.add_apply,W,map_add,map_smul]
 have E:act (gam 0) (F4 v)=act k3 (act kap v):=by
  change (act (gam 0)*act (col 3)) v=_
  rw [←act_comp,time_rows.2.2.2,act_comp,Module.End.mul_apply]
 rw [E];module
private theorem clock_scalar (b:Bool) (k t:ℂ):
 (-Complex.I/2)*(k*(D4FermionRR.eig b*t))=(if b then -k/2 else k/2)*t:=by
 cases b <;> simp [D4FermionRR.eig] <;> ring_nf <;> norm_num [Complex.I_sq] <;> ring
theorem clock_on_kappa {k:ℂ} (v:Spin) (h:dilatino v=0) (hv:act kap v=k • v) (s:State):
 timeClock v s=(if (bits s).getLsbD 4 then -k/2 else k/2)*v s:=by
 rw [clock v h,hv,kahler_rows.2.2]
 simp only [LinearMap.map_smul,Pi.smul_apply,smul_eq_mul,biv_apply]
 exact clock_scalar _ k (v s)
/-- The RR one-form connection pieces preserve both kappa signs. -/
theorem tangential (i:Fin 5) :
 act kap*((F2ch+(3:ℂ) • F4)*act (gam (tangent i)))=
 ((F2ch+(3:ℂ) • F4)*act (gam (tangent i)))*act kap:=by
 have T:∀j a, comp kap (comp (col j) (gam (tangent a)))=comp (comp (col j) (gam (tangent a))) kap:=by decide
 have e (j:Fin 4):act kap*(act (col j)*act (gam (tangent i)))=
   (act (col j)*act (gam (tangent i)))*act kap:=by rw [←act_comp,←act_comp,T,act_comp,act_comp]
 simp only [F2ch,F4,add_mul,mul_add,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,e]
end AdS4CFT3.D4KillingProjection
#print axioms AdS4CFT3.D4KillingProjection.in_dilatino
#print axioms AdS4CFT3.D4KillingProjection.clock_on_kappa
