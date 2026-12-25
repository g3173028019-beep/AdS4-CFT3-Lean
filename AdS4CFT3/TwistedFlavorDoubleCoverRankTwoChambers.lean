import AdS4CFT3.TwistedFlavorDoubleCoverCayley
import AdS4CFT3.TwistedFlavorDoubleCoverSpectralDescent
/-! # The rank-two center-fixed branch is genuinely active in both physical chambers
With t_a=tan(Δ_a/2), the exact odd/even ratio is
1−(Σt_a)(Σ1/t_a)/4. On the all-positive half-angle chamber it is ≤−3;
on the single-crossing chamber it is ≥1. There is no gap hypothesis.
These finite-rank signed factors must not be extrapolated in rank. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Real Finset Abelian Physical
def cayRatio (t:Fin 4→ℝ):ℝ:=1-(∑i,t i)*(∑i,1/t i)/4

theorem four_positive_product {t:Fin 4→ℝ}(p:∀i,0<t i):(16:ℝ)≤(∑i,t i)*(∑i,1/t i):=by
  let f:=fun i=>Real.sqrt (t i)
  let g:=fun i=>(f i)⁻¹
  have fn(i:Fin 4):f i≠0:=(Real.sqrt_pos.mpr (p i)).ne'
  have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin 4)) f g
  have fg(i:Fin 4):f i*g i=1:=mul_inv_cancel₀ (fn i)
  have ff(i:Fin 4):f i^2=t i:=Real.sq_sqrt (p i).le
  have gg(i:Fin 4):g i^2=1/t i:=by rw [show g i=(f i)⁻¹ by rfl,inv_pow,ff,one_div]
  simpa only [fg,ff,gg,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one,
    show (4:ℝ)^2=16 by norm_num] using h

theorem strict_chart_odd_ratio {t:Fin 4→ℝ}(h:PhysicalPhase (cayY t))(nz:∀i,t i≠0):
    ((∀i,0<t i)→cayRatio t≤ -3) ∧ ((∏i,t i)<0→1≤cayRatio t):=by
  constructor
  · intro p;unfold cayRatio;linarith only [four_positive_product p]
  · intro n;have eq:=balanced_cayley_identity t h nz
    have d:(∑i,t i)*(∑i,1/t i)=(∏i,t i)*(∑i,1/t i)^2:=by rw [←eq];ring
    unfold cayRatio;rw [d];nlinarith only [mul_nonpos_of_nonpos_of_nonneg n.le (sq_nonneg (∑i,1/t i))]

theorem ratio_product {t:Fin 4→ℝ}(nz:∀i,t i≠0):
    1-score (cayY t) 1*score (cayY t) (-1)=(cayRatio t:ℂ):=by
  obtain ⟨a,b⟩:=rank_one_sheet_scores t nz
  rw [a,b];unfold cayRatio;push_cast
  linear_combination (norm:=ring_nf) ((∑i,(t i:ℂ))*(∑i,1/(t i:ℂ))/4)*Complex.I_sq

set_option maxHeartbeats 350000 in
theorem original_two_chambers_regular {t:Fin 4→ℝ}(h:PhysicalPhase (cayY t))(nz:∀i,t i≠0)
    (chamber:(∀i,0<t i) ∨ (∏i,t i)<0):
    ∃(z:Point 1)(q:Fixed 1 1 1 (cayY t)),
      (∀u,z u≠0) ∧ regularFour (cayY t) (liftPoint z) ∧
      (∀u,fourRows 2 1 (cayY t) (liftPoint z) u=1) ∧
      q.val.val=supportOrbit (liftPoint z) ∧ (oddJac 1 (cayY t) z).det=4*(cayRatio t:ℂ) ∧
      weight q.val=fourHandle 1 1 (squareY (cayY t)) (squarePoint z)^2*(cayRatio t:ℂ)^2:=by
  let Y:=cayY t
  have yn(i:Fin 4):Y i≠0:=cay_nonzero _
  have singular(i:Fin 4):Y i^2≠1:=by
    intro e
    have ee:(Y i)^2=(1:ℂ)^2:=by simpa using e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ee with plus|minus
    · exact cay_not_one (nz i) plus
    · exact cay_not_minus_one _ minus
  have R:reg (squareY Y) 1:=by
    have lo(i:Fin 4):1-Y i^2≠0:=sub_ne_zero.mpr (Ne.symm (singular i))
    have hi(i:Fin 4):Y i^2-1≠0:=sub_ne_zero.mpr (singular i)
    exact ⟨by simpa only [squareY,numer,mul_one] using mul_ne_zero (lo 2) (lo 3),
      by simpa only [squareY,denom] using mul_ne_zero (hi 0) (hi 1)⟩
  let f:=scattering (squareY Y) 1
  have fn:f≠0:=mul_ne_zero (mul_ne_zero (pow_ne_zero _ (yn 0)) (pow_ne_zero _ (yn 1))) (div_ne_zero R.1 R.2)
  obtain ⟨a,ae⟩:=IsAlgClosed.exists_pow_nat_eq f⁻¹ (by norm_num:0<2)
  have an:a≠0:=by intro e;rw [e,zero_pow (by decide:2≠0)] at ae;exact (inv_ne_zero fn) ae.symm
  let z:Point 1:=fun _=>a
  have n(u:Cartan 1):z u≠0:=an
  have r:regularFour (squareY Y) (squarePoint z):=by
    intro i j;change reg _ (a^2/a^2);rw [div_self (pow_ne_zero _ an)];exact R
  have s (u:Cartan 1):fourRows 1 1 (squareY Y) (squarePoint z) u=1:=by
    cases u with
    | inl i=>
      change (a^2)^1*(∏_j:Fin 1,scattering (squareY Y) (a^2/a^2))=1
      rw [Fin.prod_univ_one,div_self (pow_ne_zero _ an),pow_one,ae]
      exact inv_mul_cancel₀ fn
    | inr j=>
      change 1*((a^2)^1*(∏_i:Fin 1,scattering (squareY Y) (a^2/a^2)))=1
      rw [Fin.prod_univ_one,div_self (pow_ne_zero _ an),one_mul,pow_one,ae]
      exact inv_mul_cancel₀ fn
  have pp:plusScore Y z 0 0=score Y 1:=by simp [plusScore,z,an]
  have mm:minusScore Y z 0 0=score Y (-1):=by simp [minusScore,z,an]
  have ratio:=ratio_product nz
  have odd:(oddJac 1 Y z).det=4*(cayRatio t:ℂ):=by
    rw [two_color_odd,pp,mm,←ratio];norm_num;ring
  have rn:cayRatio t≠0:=by
    obtain ⟨l,u⟩:=strict_chart_odd_ratio h nz;rcases chamber with c|c <;>first |linarith only [l c]|linarith only [u c]
  have jac:(oddJac 1 Y z).det≠0:=odd ▸ mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr rn)
  have base:fourHandle 1 1 (squareY Y) (squarePoint z)≠0:=by
    rw [One.physical_residue s];change residue 1 _ (a^2) (a^2)≠0
    have ab:a^2≠0:=pow_ne_zero _ an
    rw [show residue 1 (squareY Y) (a^2) (a^2)=residue 1 (squareY Y) (a^2) (a^2*1) by rw [mul_one],
      residue_ratio ab one_ne_zero,eval_poly];norm_num;exact ⟨R.2,R.1⟩
  have sol:∀u,fourRows 2 1 Y (liftPoint z) u=1:=(original_cover_iff 1 1 Y z).mpr s
  let q:Orbit 2 2 1 Y:=mk (liftPoint z) sol ((original_cover_active_iff n r s base).mpr jac)
  have ow:weight q=fourHandle 2 1 Y (liftPoint z):=
    (every_weighted_rep (o:=q) (z:=liftPoint z) (by decide:0<2) yn rfl).2.1.symm
  have rr:1-plusScore Y z 0 0*minusScore Y z 0 0/(1:ℂ)^2=(cayRatio t:ℂ):=by
    rw [pp,mm,one_pow,div_one];exact ratio
  have eq:=two_color_exact 1 (by decide) n r s
  rw [Nat.cast_one,rr] at eq
  exact ⟨z,⟨q,original_rep_is_lift_fixed (z:=z) rfl⟩,n,(original_cover_regular _ _).mpr r,sol,rfl,odd,
    ow.trans eq⟩

#print axioms strict_chart_odd_ratio
#print axioms original_two_chambers_regular
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

