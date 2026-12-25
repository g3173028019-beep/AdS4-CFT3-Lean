import AdS4CFT3.D4KillingProjection
/-! Spatial part of the actual type-IIA supercovariant derivative on
the wrapped D4: the sum of the RR two- and four-form slashes multiplies
each spatial gamma separately, before any Dirac contraction. -/
noncomputable section
namespace AdS4CFT3.D4GoldstinoConnection
open D4FermionClifford D4FermionRR D4FermionSymbol D4KillingProjection
def axis : Fin 4 → Fin 10:=![4,5,6,7]
def beta (a:Fin 4):Row:=comp (gam 0) (gam (axis a))
def slashRR : End:=F2ch+(3:ℂ) • F4
def transport (a:Fin 4):End:=(1/4:ℂ) • (slashRR * act (gam (axis a)))
def localPhase (s:State):ℂ:=if allowed s then (if (bits s).getLsbD 4 then -Complex.I else Complex.I) else 0
def eff (a:Fin 4):Partial:=fun s=>if allowed s then
 some ((if (bits s).getLsbD 4 then 3 else 1)+phaseAt (beta a) s,atState (beta a) s) else none
theorem eff_apply (a:Fin 4) (v:Spin) (s:State):op (eff a) v s=localPhase s*act (beta a) v s:=by
 change applyRow _ _=localPhase s*(unitPhase _ * _);unfold eff localPhase
 split <;> simp only [applyRow,phase_add,zero_mul] <;> try rfl
 cases (bits s).getLsbD 4 <;> simp [unitPhase,mul_assoc]
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 600000 in
theorem time_split : act (gam 0)*slashRR=
 (-(act k2)-act k1+act triple+(3:ℂ) • act k3)*act kap:=by
 simp only [slashRR,F2ch,F4,mul_add,Algebra.mul_smul_comm,←act_comp,time_rows.1,time_rows.2.1,time_rows.2.2.1,time_rows.2.2.2,act_neg]
 simp only [act_comp,sub_mul,add_mul,Algebra.smul_mul_assoc]
 rw [show (-act k2)*act kap= -(act k2*act kap) from neg_mul (act k2) (act kap)]
 simp [sub_eq_add_neg]
private theorem scalar (a b c:Bool) (t:ℂ):
 -(D4FermionRR.eig b*t)-D4FermionRR.eig a*t + D4FermionRR.eig a*(D4FermionRR.eig b*(D4FermionRR.eig c*t))+
  3*(D4FermionRR.eig c*t)=4*(if !(a==b && b==c) then (if c then -Complex.I else Complex.I) else 0)*t:=by
 cases a <;> cases b <;> cases c <;> norm_num [D4FermionRR.eig] <;> ring_nf <;> norm_num [Complex.I_sq,pow_succ] <;> ring
theorem time_spin (v:Spin) (s:State):
 (act (gam 0)*slashRR) v s=4*localPhase s*act kap v s:=by
 rw [time_split];simp only [Module.End.mul_apply,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.neg_apply,
 LinearMap.smul_apply,Pi.neg_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
 triple,act_comp,kahler_rows.1,kahler_rows.2.1,kahler_rows.2.2,biv_apply]
 exact scalar _ _ _ _
theorem identity (a:Fin 4):slashRR*act (gam (axis a))=(act (gam 0)*slashRR)*act (beta a):=by
 have A:∀j i,comp (col j) (gam (axis i))=comp (comp (gam 0) (col j)) (beta i):=by decide
 simp only [slashRR,F2ch,F4,add_mul,mul_add,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,←act_comp,A]
theorem beta_commutes (a:Fin 4):act kap*act (beta a)=act (beta a)*act kap:=by
 have H:∀i,comp kap (beta i)=comp (beta i) kap:=by decide
 rw [←act_comp,←act_comp,H]
theorem reduced (a:Fin 4) (k:ℂ) (v:Spin) (hk:act kap v=k • v):
 transport a v=k • op (eff a) v:=by
 funext s;rw [transport,identity];simp only [LinearMap.smul_apply,Module.End.mul_apply,Pi.smul_apply,smul_eq_mul]
 change 1/4*((act (gam 0)*slashRR) (act (beta a) v) s)=_
 rw [time_spin,←Module.End.mul_apply,beta_commutes,Module.End.mul_apply,hk,map_smul,eff_apply];change _=k*(_*_)
 simp only [Pi.smul_apply,smul_eq_mul];ring
theorem commutes_projector (a:Fin 4) (k:ℂ):op (eff a)*projector k=projector k*op (eff a):=by
 have H:∀i,pmul (eff i) (raw kap)=pmul (raw kap) (eff i):=by decide
 have E:op (eff a)*act kap=act kap*op (eff a):=by rw [←op_raw,←op_mul,←op_mul,H]
 simp only [projector,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,mul_add,add_mul,mul_one,one_mul,E]
end AdS4CFT3.D4GoldstinoConnection
#print axioms AdS4CFT3.D4GoldstinoConnection.reduced
