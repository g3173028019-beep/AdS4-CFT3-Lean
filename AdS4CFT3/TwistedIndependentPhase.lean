import AdS4CFT3.TwistedIndependentRadial
/-! # Controlled large-separation phase for independent four-flavor vacua
The physical Möbius factor approaches +1 through the upper half plane for
positive separated radii. This fixes the phase tail's side and obtains a
bound uniform all the way across the allowed asymmetric angular strip. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
open Complex Set Chamber Chamber.Homotopy
open scoped Topology
theorem sinhFloor {s:ℝ}(h:0≤s)(q:ℝ):s≤‖pole 0 (sa s q)‖:=by
  have S:‖pole 0 (sa s q)‖^2=(Real.sinh s)^2+(Real.sin q)^2:=by
    rw [poleNormSq];linear_combination (Real.sinh s)^2*(Real.sin_sq_add_cos_sq q)+(Real.sin q)^2*(Real.cosh_sq_sub_sinh_sq s)
  have P:=Real.sinh_nonneg_iff.mpr h
  apply (Real.self_le_sinh_iff.mpr h).trans;nlinarith [sq_nonneg (Real.sin q),norm_nonneg (pole 0 (sa s q))]
theorem radial_den {p:Region}{s:ℝ}(h:0≤s)(q:ℝ):s-|a p|≤‖pole (-a p) (sa s q)‖:=by
  have E:‖pole 0 (sa s q)‖-‖pole (-a p) (sa s q)‖≤|a p|:=by
    have v:= (abs_le.mp (normDiff 0 (-a p) (sa s q))).2;simpa using v
  linarith [sinhFloor h q]
theorem chi_dist {p:Region}{q:ℝ}(h:allowed p q)(s:ℝ):
    ‖chi p (sa s q)-1‖=(a p+b p)/‖pole (-a p) (sa s q)‖:=by
  have d:=(pole_regular h s).2
  have E:chi p (sa s q)-1=(((a p+b p:ℝ):ℂ)*I)/pole (-a p) (sa s q):=by
    unfold chi;rw [div_sub_one d];congr 1;unfold pole;push_cast;ring
  rw [E,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sumpos p)]
theorem phase_tail (p:Region){ε:ℝ}(ep:0<ε):∃D:ℝ,0≤D ∧ ∀s≥D,∀q,allowed p q→Real.pi-ε≤phK p s q:=by
  have c:=Complex.continuousAt_arg (x:=(1:ℂ)) (Or.inl (by norm_num))
  obtain ⟨δ,d,near⟩:=Metric.continuousAt_iff.mp c ε ep
  let D:=2+(a p+b p)/δ
  have cp:=sumpos p;have g:0<(a p+b p)/δ:=div_pos cp d
  refine ⟨D,by dsimp [D];linarith,?_⟩;intro s hs q h
  have sp:0<s:=by dsimp [D] at hs;linarith
  have de:=(pole_regular h s).2
  have far:(a p+b p)/δ<‖pole (-a p) (sa s q)‖:=by dsimp [D] at hs;linarith [radial_den (p:=p) sp.le q,abs_a_le p]
  have rad:dist (chi p (sa s q)) 1<δ:=by
    rw [dist_eq_norm,chi_dist h];apply (div_lt_iff₀ (norm_pos_iff.mpr de)).mpr
    have m:=(div_lt_iff₀ d).mp far;linarith
  have arg:=near rad;rw [Real.dist_eq,Complex.arg_one,sub_zero] at arg
  have im:0<(chi p (sa s q)).im:=by rw [chi_im];exact div_pos (mul_pos (mul_pos (Real.sinh_pos_iff.mpr sp) (Real.cos_pos_of_mem_Ioo (angles h))) cp) (Complex.normSq_pos.mpr de)
  simp only [phK,logChi,Complex.sub_im,Complex.log_im,Complex.arg_neg_eq_arg_sub_pi_of_im_pos im,Homotopy.center,Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,Complex.ofReal_im,Complex.I_re,mul_zero,add_zero]
  linarith [(abs_lt.mp arg).2]
#print axioms phase_tail
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Independent
