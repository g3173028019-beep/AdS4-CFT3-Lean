import AdS4CFT3.ThermalBFHerglotz

/-! The true, renormalized BF response is globally univalent in the
upper frequency half-plane for every fixed real H² spectral momentum.
This follows from a strictly positive imaginary derivative by integrating
along a straight frequency segment, not from inspecting selected modes. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology ComplexConjugate
noncomputable section

def bfVelocity (k:ℝ)(w:ℂ):ℂ:=I/4*(deriv Complex.digamma (aMode 0 k w)+deriv Complex.digamma (bMode 0 k w))
lemma bfCoords_d (k:ℝ)(w:ℂ):HasDerivAt (aMode 0 k) (-I/2) w ∧ HasDerivAt (bMode 0 k) (-I/2) w:=by
  have P:HasDerivAt horizonExp (-I/2) w:=by unfold horizonExp;simpa only[mul_one] using ((hasDerivAt_id' w).const_mul (-I)).div_const 2
  exact ⟨(((P.add_const ((betaMinus 0:ℝ):ℂ)).sub_const (1/4)).add_const (I*(k:ℂ)/2)),
    (((P.add_const ((betaMinus 0:ℝ):ℂ)).sub_const (1/4)).sub_const (I*(k:ℂ)/2))⟩
lemma bfScheme_jet (k μ:ℝ){w:ℂ}(W:0<w.im):
    HasDerivAt (fun z=>bfScheme k z μ) (bfVelocity k w) w:=by
  have T:=upper_real_parts 0 k w
  have A:0<(aMode 0 k w).re:=by rw[T.1];linarith
  have B:0<(bMode 0 k w).re:=by rw[T.2];linarith
  have X:= (dg_analytic A).differentiableAt.hasDerivAt.comp w (bfCoords_d k w).1
  have Y:= (dg_analytic B).differentiableAt.hasDerivAt.comp w (bfCoords_d k w).2
  have J:=((((X.add Y).div_const 2).const_sub (Complex.digamma 1)).add_const (Real.log μ:ℂ))
  apply J.congr_deriv;unfold bfVelocity;ring
lemma bfScheme_analytic (k μ:ℝ){w:ℂ}(W:0<w.im):AnalyticAt ℂ (fun z=>bfScheme k z μ) w:=by
  have T:=upper_real_parts 0 k w
  have A:0<(aMode 0 k w).re:=by rw[T.1];linarith
  have B:0<(bMode 0 k w).re:=by rw[T.2];linarith
  have a:AnalyticAt ℂ (aMode 0 k) w:=by unfold aMode gaussA horizonExp;fun_prop
  have b:AnalyticAt ℂ (bMode 0 k) w:=by unfold bMode gaussB horizonExp;fun_prop
  exact (analyticAt_const.sub ((((dg_analytic A).comp (x:=w) (f:=aMode 0 k) a).add ((dg_analytic B).comp (x:=w) (f:=bMode 0 k) b)).div analyticAt_const (by norm_num))).add analyticAt_const
lemma bfVelocity_im_pos (k:ℝ){w:ℂ}(W:0<w.im):0<(bfVelocity k w).im:=by
  have T:=upper_real_parts 0 k w
  have A:1/2<(aMode 0 k w).re:=by rw[T.1];linarith
  have B:1/2<(bMode 0 k w).re:=by rw[T.2];linarith
  have X:=tri_real_pos A;have Y:=tri_real_pos B
  rw[bfVelocity,show I/4*(deriv Complex.digamma (aMode 0 k w)+deriv Complex.digamma (bMode 0 k w))=(deriv Complex.digamma (aMode 0 k w)+deriv Complex.digamma (bMode 0 k w))*I/4 by ring]
  simp only[Complex.div_im,Complex.mul_I_im,Complex.add_re];norm_num;linarith

/-- Noshiro–Warschawski straight-segment argument on the physical upper
half-plane, in terms of the actual BF transfer coefficient. -/
theorem bf_univalent (k μ:ℝ):InjOn (fun z=>bfScheme k z μ) {z:ℂ|0<z.im}:=by
  intro p P q Q E;by_contra H
  let d:=q-p;have N:d≠0:=sub_ne_zero.mpr (Ne.symm H)
  let l:ℂ→ℂ:=fun t=>p+t*d
  let v:ℝ→ℝ:=fun t=>((bfScheme k (l (t:ℂ)) μ-bfScheme k p μ)/d).im
  have Line(t:ℝ)(V:t∈Icc (0:ℝ) 1):0<(l (t:ℂ)).im:=by
    have R:(l (t:ℂ)).im=(1-t)*p.im+t*q.im:=by unfold l d;simp [Complex.add_im,Complex.mul_im,Complex.sub_im];ring
    rw[R];by_cases X:t=0
    · simpa [X] using (show 0<p.im from P)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr V.2) (show 0<p.im from P).le) (mul_pos (lt_of_le_of_ne V.1 (Ne.symm X)) Q)
  have derivLine(t:ℝ)(V:t∈Icc (0:ℝ) 1):HasDerivAt v (bfVelocity k (l (t:ℂ))).im t:=by
    have D:HasDerivAt l d (t:ℂ):=by simpa only[one_mul] using ((hasDerivAt_id' (t:ℂ)).mul_const d).const_add p
    have J:=((((bfScheme_jet k μ (Line t V)).comp (t:ℂ) D).sub_const (bfScheme k p μ)).div_const d)
    have Z:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt t J.comp_ofReal
    apply Z.congr_deriv;change ((bfVelocity k (l (t:ℂ))*d)/d).im=(bfVelocity k (l (t:ℂ))).im
    rw[mul_div_cancel_right₀ _ N]
  have S:StrictMonoOn v (Icc (0:ℝ) 1):=strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t V=>(derivLine t V).continuousAt.continuousWithinAt) (fun t V=>by
    have C:=interior_subset V;rw[(derivLine t C).deriv];exact bfVelocity_im_pos k (Line t C))
  have L:= S (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  have F:l (0:ℂ)=p:=by simp [l]
  have G:l 1=q:=by simp [l,d]
  simp only[v,Complex.ofReal_zero,Complex.ofReal_one,F,G,←E,sub_self,zero_div,lt_self_iff_false] at L

lemma bf_reality (k μ:ℝ)(w:ℂ):bfScheme k (-conj w) μ=conj (bfScheme k w μ):=by
  have A:aMode 0 k (-conj w)=conj (bMode 0 k w):=by unfold aMode bMode gaussA gaussB horizonExp;push_cast;simp only[map_add,map_sub,map_mul,map_div₀,map_neg,Complex.conj_ofReal,Complex.conj_I,map_ofNat,map_one];ring
  have B:bMode 0 k (-conj w)=conj (aMode 0 k w):=by unfold aMode bMode gaussA gaussB horizonExp;push_cast;simp only[map_add,map_sub,map_mul,map_div₀,map_neg,Complex.conj_ofReal,Complex.conj_I,map_ofNat,map_one];ring
  rw[bfScheme,bfScheme,bfResponse,bfResponse,bfDatum,bfDatum,A,B,dg_conj,dg_conj,Complex.digamma_one]
  simp only[map_add,map_sub,map_div₀,map_ofNat,map_neg,Complex.conj_ofReal];ring
theorem bf_real_root_axis {k μ κ:ℝ}{w:ℂ}(W:0<w.im)(H:bfScheme k w μ=(κ:ℂ)):w=imaginaryMode w.im:=by
  have T:0<(-conj w).im:=by simpa using W
  have F:bfScheme k (-conj w) μ=bfScheme k w μ:=by rw[bf_reality,H,Complex.conj_ofReal]
  have J:=bf_univalent k μ T W F
  have V:=congrArg Complex.re J;simp only[Complex.neg_re,Complex.conj_re] at V
  apply Complex.ext
  · simp [imaginaryMode,Complex.mul_re];linarith
  · rw[imaginary_im]
#print axioms bf_univalent
#print axioms bf_real_root_axis
end
end AdS4CFT3.Scalar.Thermal
