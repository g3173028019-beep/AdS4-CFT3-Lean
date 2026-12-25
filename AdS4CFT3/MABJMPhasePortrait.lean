import AdS4CFT3.MABJMFlowRegion
import AdS4CFT3.MABJMIRExponents
/-! Closed real RG chamber, its two equilibria and its boundary flow.
The open interior runs towards increasing vector scalar and decreasing
hypermultiplet amplitude. The nullcline is strictly inward pointing away
from the endpoints; no additional fixed point occurs on the boundary. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set

def chamber (t X:ℝ):Prop := t∈Icc warner 0 ∧ X∈Icc 0 (nullcline t)

theorem nullcline_Warner : nullcline warner=1/3:=by
  unfold nullcline
  have d : (1-warner)^2 ≠ 0 := pow_ne_zero _ (by linarith [warner_range.2])
  apply (div_eq_iff d).mpr
  nlinarith [warner_poly]

theorem nullcline_bounds {t:ℝ}(ht:t∈Icc warner 0):
    0≤nullcline t ∧ nullcline t<1:=by
  have B:0<(1-t)^2:=sq_pos_of_pos (by linarith [ht.2])
  unfold nullcline
  exact ⟨div_nonneg (by linarith [ht.2]) B.le,
    (div_lt_one B).mpr (by nlinarith [sq_nonneg t])⟩

theorem chamber_Kpos {t:ℝ}(ht:t∈Icc warner 0):0<K t:=by
  have tt:-1<t:=warner_range.1.trans_le ht.1
  have p:0<1-t^2:=by nlinarith [mul_pos (show 0<1+t by linarith) (show 0<1-t by linarith [ht.2])]
  unfold K
  positivity

theorem H_sign {t:ℝ}(ht:t∈Icc warner 0):H t≤0 ∧ (H t=0↔t=warner):=by
  rw [H_factor]
  have a:0<K t:=chamber_Kpos ht
  have b:t-1<0:=by linarith [ht.2]
  have c:0≤t-warner:=sub_nonneg.mpr ht.1
  have d:0<t+warner+4:=by linarith [warner_range.1,ht.1]
  refine ⟨mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg a b).le c) d.le,?_⟩
  simp [mul_eq_zero,a.ne',b.ne,d.ne',sub_eq_zero]

theorem F_sign {t X:ℝ}(h:chamber t X):F t X≤0 ∧ (F t X=0↔X=nullcline t):=by
  rw [F_factor]
  have a:=chamber_Kpos h.1
  have b:0<1-X:=by linarith [h.2.2,(nullcline_bounds h.1).2]
  have c:0<1-t:=by linarith [h.1.2]
  have d:0<(1-t)^2:=sq_pos_of_pos c
  have q:2*t+X*(1-t)^2≤0:=by
    have hh:=h.2.2
    unfold nullcline at hh
    linarith [(le_div_iff₀ d).mp hh]
  have e:=mul_pos (div_pos a b) c
  refine ⟨mul_nonpos_of_nonneg_of_nonpos e.le q,?_⟩
  rw [mul_eq_zero,or_iff_right e.ne']
  unfold nullcline
  rw [eq_div_iff d.ne']
  constructor <;> intro h <;> linarith

theorem chamber_velocity {t X:ℝ}(h:chamber t X):
    0≤flowT t X ∧ flowX t X≤0 ∧
    (flowT t X=0↔X=nullcline t) ∧ (flowX t X=0↔X=0 ∨ t=warner):=by
  have f:=F_sign h
  have g:=H_sign h.1
  have p:0<1-t^2:=by
    have tt:=warner_range.1.trans_le h.1.1
    nlinarith [mul_pos (show 0<1+t by linarith) (show 0<1-t by linarith [h.1.2])]
  unfold flowT flowX
  refine ⟨div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr p.le) f.1) (by norm_num),
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) h.2.1) g.1,?_,?_⟩
  · have pn:t^2-1≠0:=by linarith
    simpa [div_eq_zero_iff,mul_eq_zero,p.ne',pn] using f.2
  · simpa [mul_eq_zero,g.2]

theorem chamber_equilibria {t X:ℝ}(h:chamber t X):
    (flowT t X=0 ∧ flowX t X=0) ↔
      (t=0 ∧ X=0) ∨ (t=warner ∧ X=1/3):=by
  have v:=chamber_velocity h
  rw [v.2.2.1,v.2.2.2]
  constructor
  · rintro ⟨hx,h0|hw⟩
    · left
      have a:0<(1-t)^2:=sq_pos_of_pos (by linarith [h.1.2])
      have q:nullcline t=0:=hx.symm.trans h0
      unfold nullcline at q
      have q' := (div_eq_zero_iff.mp q).resolve_right a.ne'
      exact ⟨by linarith,h0⟩
    · right
      exact ⟨hw,by simpa [hw,nullcline_Warner] using hx⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · simp [nullcline]
    · simp [nullcline_Warner]

theorem nullcline_inward {t:ℝ}(ht:t∈Ioo warner 0):
    flowT t (nullcline t)=0 ∧
      (-2*(1+t)/(1-t)^3)*flowT t (nullcline t)-flowX t (nullcline t)>0:=by
  have hh : chamber t (nullcline t):=⟨⟨ht.1.le,ht.2.le⟩,⟨(nullcline_bounds ⟨ht.1.le,ht.2.le⟩).1,le_rfl⟩⟩
  have v:=chamber_velocity hh
  have a:flowT t (nullcline t)=0:=v.2.2.1.mpr rfl
  have b:0<nullcline t:=by unfold nullcline;exact div_pos (by linarith [ht.2]) (sq_pos_of_pos (by linarith [ht.2]))
  have c:flowX t (nullcline t)<0:=lt_of_le_of_ne v.2.1 (fun e=>(v.2.2.2.mp e).elim b.ne' ht.1.ne')
  simp [a,c]

#print axioms chamber_equilibria
#print axioms nullcline_inward
end AdS4CFT3.MABJM
