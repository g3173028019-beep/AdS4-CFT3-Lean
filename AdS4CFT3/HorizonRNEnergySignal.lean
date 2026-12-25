import AdS4CFT3.HorizonRNExceptional
/-! # Opposite unbounded pure-energy signals at the RN channel collision
At a=3/5 take t=iρ, K=K*−5ρ²/12, s=κ∓ρ with ρ>0. Both are real
Matsubara-axis frequencies and the same real K=k²<0, not real spatial
momentum. The density response for a unit pure metric invariant has
ρπᵗₜ→±C, C>0. No chemical/electric source is switched on. -/
noncomputable section
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.RN.Exceptional
open Mode Angular Skipping
def e0:ℝ:=M0 a-kr a*L0 a
def h0:ℝ:=2*(kr a)^2+e0/2
def denom:ℝ:=h0^2+e0^2
def coeff:ℝ:= -(chi a)^2*kr a*M0 a/(3*denom)
lemma dr1:dr a=1:=by norm_num[dr,chi,a]
lemma ss_form(v:ℂ):ss a (1/2+v)=(h0:ℂ)+v*(e0:ℂ):=by
 unfold ss aa h0 e0;rw[kE,dE,dr1];push_cast;ring
lemma denomP:0<denom:=by
 by_cases e:e0=0
 · simp only [denom,h0,e,zero_div,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
   have k:=krP ah;positivity
 · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero e)
theorem cm_positive:0<coeff:=by
 have k:=krP ah;have c:0<chi a:=sub_pos.mpr ah
 have m:M0 a<0:=by unfold M0;exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos c)) (Core.mode_pos a 0)
 unfold coeff;exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos c)) k) m) (mul_pos (by norm_num) denomP)
lemma prod_sources:ss a (1/2+I)*ss a (1/2+ -I)=(denom:ℂ):=by
 rw[ss_form,ss_form];unfold denom;push_cast
 calc _=(h0:ℂ)^2-I^2*(e0:ℂ)^2:=by ring
      _=_:=by rw[Complex.I_sq];ring
lemma snon:ss a (1/2+I)≠0 ∧ ss a (1/2+ -I)≠0:=by
 have e:ss a (1/2+I)*ss a (1/2+ -I)≠0:=prod_sources ▸ Complex.ofReal_ne_zero.mpr denomP.ne'
 exact ⟨left_ne_zero_of_mul e,right_ne_zero_of_mul e⟩
lemma fminus:fval I-fval (-I)=4*κ a*d0 a*(M0 a:ℂ)*I/(denom:ℂ):=by
 unfold fval;rw[div_sub_div _ _ snon.1 snon.2,prod_sources]
 congr 1;linear_combination (norm:=ring) mobius a (1/2+I) (1/2+ -I)
theorem exact_residue:residue I=(coeff:ℂ)*I ∧ residue (-I)= -((coeff:ℂ)*I):=by
 have e:residue I=(coeff:ℂ)*I:=by unfold residue;rw[fminus,kE,dE,dr1];unfold coeff;push_cast;ring
 refine ⟨e,?_⟩;rw[←e];unfold residue;rw[neg_neg];ring
lemma physical_paths(r:ℝ):
 kval (T r)=((-(chi a)-5*r^2/12:ℝ):ℂ) ∧ freq I (T r)=((kr a-r:ℝ):ℂ) ∧ freq (-I) (T r)=((kr a+r:ℝ):ℂ):=by
 rw[Kform,t_sq];unfold freq T;rw[kE];push_cast
 norm_num [chi,a];constructor
 · ring
 · constructor
   · linear_combination (norm:=ring) (r:ℂ)*Complex.I_sq
   · linear_combination (norm:=ring) -(r:ℂ)*Complex.I_sq
theorem opposite_signals:
 Tendsto (fun r:ℝ=>(r:ℂ)*edm I (T r)) punct (𝓝 (coeff:ℂ)) ∧
 Tendsto (fun r:ℝ=>(r:ℂ)*edm (-I) (T r)) punct (𝓝 (-(coeff:ℂ))) ∧ 0<coeff:=by
 have n:=real_ne.mono fun r hr=>tne hr
 have pl:=metric_residue t_at n I snon.1 snon.2
 have mi:=metric_residue t_at n (-I) snon.2 (by simpa only [neg_neg] using snon.1)
 rw[exact_residue.1] at pl;rw[exact_residue.2] at mi
 have p:=pl.div_const I;have m:=mi.div_const I
 rw[mul_div_cancel_right₀ _ Complex.I_ne_zero] at p
 rw[neg_div,mul_div_cancel_right₀ _ Complex.I_ne_zero] at m
 refine ⟨p.congr ?_,m.congr ?_,cm_positive⟩ <;> intro r <;> unfold T <;> field_simp <;> ring
end AdS4CFT3.Planar.Hor.RN.Exceptional
