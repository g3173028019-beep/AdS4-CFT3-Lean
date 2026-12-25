import AdS4CFT3.D4Majorana
/-! Barred versus column kappa projectors. In the convention of
hep-th/0504041 eq. (24), δκ θ̄=κ̄(1+Γ_D4). The actual Γ_D4 is Hermitian
and anticommutes with Γ₀; hence the gauge variation of the *column*
is (1−Γ_D4)u. The physical Goldstino sees the + projector and not an
extra copy from the compensable, preserved supersymmetries. -/
noncomputable section
namespace AdS4CFT3.D4KappaGauge
open D4FermionClifford D4FermionRR D4KappaRank
def herm (x y:Spin):ℂ:=∑s,star (x s)*y s
def bardot (x y:Spin):ℂ:=herm x (act (gam 0) y)
theorem kap_herm (x y:Spin):herm (act kap x) y=herm x (act kap y):=by
 let e:State≃State:=⟨swap,swap,fun s=>(swaps.1 s).2.2,fun s=>(swaps.1 s).2.2⟩
 unfold herm
 rw [←Equiv.sum_comp e (fun s=>star (act kap x s)*y s)]
 apply Finset.sum_congr rfl;intro s _
 change star (unitPhase (phaseAt kap (swap s))*x (swap (swap s)))*y (swap s)=star (x s)*(unitPhase (phaseAt kap s)*y (swap s))
 rw [(swaps.1 s).2.2,star_mul,D4Majorana.phasebar]
 have h:∀s,-phaseAt kap (swap s)=phaseAt kap s:=by decide
 rw [h];ring
theorem barred (x y:Spin):bardot (act kap x) y= -bardot x (act kap y):=by
 unfold bardot;rw [kap_herm]
 have E:act kap*act (gam 0)= -(act (gam 0)*act kap):=by
  have C:comp kap (gam 0)=shift 2 (comp (gam 0) kap):=kappa_clifford.2.2.2.1 0
  rw [←act_comp,C,act_neg,act_comp]
 have h:=LinearMap.congr_fun E y
 change act kap (act (gam 0) y)= -(act (gam 0) (act kap y)) at h
 rw [h];simp [herm,Finset.sum_neg_distrib]
theorem gauge_column (x y:Spin):bardot (x-act kap x) y=bardot x (y+act kap y):=by
 have sub (a b c:Spin):bardot (a-b) c=bardot a c-bardot b c:=by
  simp [bardot,herm,sub_mul,Finset.sum_sub_distrib,star_sub]
 have add (a b c:Spin):bardot a (b+c)=bardot a b+bardot a c:=by
  simp [bardot,herm,map_add,mul_add,Finset.sum_add_distrib]
 rw [sub,barred,sub_neg_eq_add,add]
theorem shift (e u:Spin):projector 1 (e+(u-act kap u))=projector 1 e:=by
 have z:act kap (act kap u)=u:=LinearMap.congr_fun kappa_square u
 change (1/2:ℂ) • (e+(u-act kap u)+(1:ℂ) • act kap (e+(u-act kap u)))=_
 change _=(1/2:ℂ) • (e+(1:ℂ) • act kap e)
 rw [map_add,map_sub,z,one_smul,one_smul];congr 1;abel
theorem compensable (e:Spin): (∃u:Spin,e+(u-act kap u)=0) ↔ act kap e= -e:=by
 constructor
 · rintro ⟨u,h⟩;have q:=shift e u;rw [h,map_zero] at q
   change 0=(1/2:ℂ) • (e+(1:ℂ) • act kap e) at q
   rw [one_smul] at q
   have j:e+act kap e=0:=(smul_eq_zero.mp q.symm).resolve_left (by norm_num)
   abel_nf at j ⊢;linear_combination (norm:=module) j
 · intro h;refine ⟨(-1/2:ℂ) • e,?_⟩;rw [map_smul,h];module
end AdS4CFT3.D4KappaGauge
#print axioms AdS4CFT3.D4KappaGauge.compensable
