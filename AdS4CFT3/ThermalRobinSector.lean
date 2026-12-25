import AdS4CFT3.ThermalRobinRatio

/-! A phase-exact positivity proof for Γ(z+s)/Γ(z) in the right half-plane
when 0<s<1. The interlacing Euler-product factors preserve the closed
angular sector between the positive real axis and z. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology ComplexConjugate BigOperators
noncomputable section

def ratioSector (z w:ℂ):Prop:=0≤w.re ∧ 0≤w.im ∧ z.re*w.im≤z.im*w.re
lemma ratioSector_closed (z:ℂ):IsClosed {w:ℂ|ratioSector z w}:=
  (isClosed_le continuous_const Complex.continuous_re).inter ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le (continuous_const.mul Complex.continuous_im) (continuous_const.mul Complex.continuous_re)))
lemma sector_scale {z w:ℂ}(H:ratioSector z w){c:ℝ}(C:0≤c):ratioSector z ((c:ℂ)*w):=by
  obtain ⟨A,B,K⟩:=H;unfold ratioSector;simp only[Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero];exact ⟨mul_nonneg C A,mul_nonneg C B,by nlinarith [mul_le_mul_of_nonneg_left K C]⟩
lemma re_pos_ne {z:ℂ}(Z:0<z.re):z≠0:=by rintro rfl;exact lt_irrefl _ Z
lemma interlace_step {s:ℝ}(S:0<s)(U:s≤1){z w:ℂ}(X:0<z.re)(Y:0≤z.im)(H:ratioSector (z+1) w):
    ratioSector z (z/(z+(s:ℂ))*w):=by
  obtain ⟨A,B,K⟩:=H;simp only[Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,add_zero] at K
  let d:=z+(s:ℂ);have D:0<d.re:=by unfold d;simp only[Complex.add_re,Complex.ofReal_re];positivity
  have N:0<Complex.normSq d:=Complex.normSq_pos.mpr (re_pos_ne D)
  have L:d.im=z.im:=by simp[d]
  have R:d.re=z.re+s:=by simp[d]
  let u:=z/d;let q:=w/d
  have UR:0≤u.re:=by unfold u;rw[Complex.div_re,L];positivity
  have UI:0≤u.im:=by unfold u;rw[Complex.div_im,R,L,←sub_div];apply div_nonneg _ N.le;nlinarith [mul_nonneg Y S.le]
  have QR:0≤q.re:=by unfold q;rw[Complex.div_re,L];positivity
  have QI:q.im≤0:=by
    unfold q;rw[Complex.div_im,L,R,←sub_div];apply div_nonpos_of_nonpos_of_nonneg _ N.le;nlinarith [mul_le_mul_of_nonneg_left U B]
  have E:u*w=z*q:=by unfold u q;ring
  change ratioSector z (u*w);unfold ratioSector;refine ⟨?_,?_,?_⟩
  · rw[E,Complex.mul_re];exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos Y QI) (mul_nonneg X.le QR))
  · rw[Complex.mul_im];positivity
  · rw[E,Complex.mul_im,Complex.mul_re];nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z.re) QI,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z.im) QI]

def interlaceProd (s:ℝ)(z:ℂ)(n:ℕ):ℂ:=∏j∈Finset.range n,(z+j)/(z+(s:ℂ)+j)
lemma interlace_next (s:ℝ)(z:ℂ)(n:ℕ):
    interlaceProd s z (n+1)=z/(z+(s:ℂ))*interlaceProd s (z+1) n:=by
  unfold interlaceProd;rw[Finset.prod_range_succ'];simp only[Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one];rw[mul_comm];congr 1
  apply Finset.prod_congr rfl;intro j _;congr 1 <;> ring
lemma interlace_sector {s:ℝ}(S:0<s)(U:s≤1)(n:ℕ){z:ℂ}(X:0<z.re)(Y:0≤z.im):ratioSector z (interlaceProd s z n):=by
  induction n generalizing z with
  | zero=>simpa [interlaceProd,ratioSector] using Y
  | succ n IH=>
    rw[interlace_next];apply interlace_step S U X Y;apply IH <;> simp [*,Complex.add_re,Complex.add_im] <;> linarith

lemma gammaSeq_ratio (s:ℝ){z:ℂ}(X:0<z.re){n:ℕ}(N:0<n):
    Complex.GammaSeq (z+(s:ℂ)) n/Complex.GammaSeq z n=((n:ℝ)^s:ℝ)*interlaceProd s z (n+1):=by
  have NC:(n:ℂ)≠0:=by exact_mod_cast N.ne'
  have F:(n.factorial:ℂ)≠0:=by exact_mod_cast n.factorial_ne_zero
  have P: (∏j∈Finset.range (n+1),(z+(j:ℂ)))≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>re_pos_ne (by simp only[Complex.add_re,Complex.natCast_re];positivity))
  have C:(n:ℂ)^z≠0:=Complex.cpow_ne_zero_iff.mpr (.inl NC)
  have V:(((n:ℝ)^s:ℝ):ℂ)=(n:ℂ)^(s:ℂ):=by simpa only[Complex.ofReal_natCast] using Complex.ofReal_cpow (show 0≤(n:ℝ) by positivity) s
  rw[V,interlaceProd,Finset.prod_div_distrib];unfold Complex.GammaSeq;rw[Complex.cpow_add _ _ NC]
  simp only[div_eq_mul_inv,mul_inv,inv_inv];field_simp [F,P,C] <;> ring

theorem ratio_sector {z:ℂ}{s:ℝ}(X:0<z.re)(Y:0≤z.im)(S:0<s)(U:s≤1):ratioSector z (ratioC s z):=by
  have G:= (Complex.GammaSeq_tendsto_Gamma (z+(s:ℂ))).div (Complex.GammaSeq_tendsto_Gamma z) (Complex.Gamma_ne_zero_of_re_pos X)
  apply (ratioSector_closed z).mem_of_tendsto G
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
  change ratioSector z (Complex.GammaSeq (z+(s:ℂ)) n/Complex.GammaSeq z n)
  rw[gammaSeq_ratio s X N];apply sector_scale (interlace_sector S U _ X Y) (Real.rpow_nonneg (by positivity) s)
lemma ratioC_conj (s:ℝ)(z:ℂ):ratioC s (conj z)=conj (ratioC s z):=by
  unfold ratioC;rw[map_div₀,←Complex.Gamma_conj,←Complex.Gamma_conj,map_add,Complex.conj_ofReal]
theorem ratio_right {z:ℂ}{s:ℝ}(X:0<z.re)(S:0<s)(U:s≤1):0<(ratioC s z).re:=by
  have W(w:ℂ)(R:0<w.re)(I:0≤w.im):0<(ratioC s w).re:=by
    obtain ⟨A,B,K⟩:=ratio_sector R I S U;apply lt_of_le_of_ne A;intro E
    rw[←E,mul_zero] at K;have N:(ratioC s w).im=0:=le_antisymm (nonpos_of_mul_nonpos_right K R) B
    have Z:ratioC s w=0:=Complex.ext E.symm N
    exact div_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simpa only[Complex.add_re,Complex.ofReal_re] using add_pos R S)) (Complex.Gamma_ne_zero_of_re_pos R) Z
  by_cases H:0≤z.im
  · exact W z X H
  · have A:=W (conj z) X (by rw[Complex.conj_im];linarith)
    rwa[ratioC_conj,Complex.conj_re] at A

#print axioms ratio_right
end
end AdS4CFT3.Scalar.Thermal
