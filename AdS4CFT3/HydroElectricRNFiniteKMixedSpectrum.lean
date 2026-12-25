import AdS4CFT3.HydroElectricRNFiniteKMixedSchwarz
/-!
# Strict physical absorption for the actual two-source transverse pair

The individual conserved real-frequency currents exchange flux under
the symmetric charge coupling. Their sum is conserved exactly. It
identifies the Hermitian spectral quadratic form of the actual
two-source response with the total horizon intensity. A radial
solution with both zero horizon amplitudes is necessarily trivial;
hence every nonzero applied invariant source has strictly positive
absorption at nonzero real frequency. No claim about a single
uncoupled magnetic laboratory current is implied.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def mixedCurrent (Y P A Q:ℝ→ℂ) (u:ℝ):ℝ:=cross (Y u) (P u)+cross (A u) (Q u)

theorem mixed_currentD {a K m u:ℝ} {s:ℂ} {Y P A Q:ℝ→ℂ}
    (axis:s.re=0) (S:MixedSch a K m s Y P A Q) (U:u∈Ioo 0 1):
    HasDerivAt (mixedCurrent Y P A Q) 0 u:=by
  have E:=crossD (S.fieldY u U) (S.momY u U)
  have F:=crossD (S.fieldA u U) (S.momA u U)
  apply (E.fun_add F).congr_deriv
  have t:(s^2).im=0:=by simp [pow_two,Complex.mul_im,axis]
  have h:(s^2/(f a u:ℂ)).im=0:=by
    rw [div_eq_mul_inv,←Complex.ofReal_inv]
    simp [Complex.mul_im,t]
  simp [cross,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,div_eq_mul_inv,←Complex.ofReal_inv,t]
  ring

theorem mixed_current_constant {a K m:ℝ} {s:ℂ} {Y P A Q:ℝ→ℂ}
    (axis:s.re=0) (S:MixedSch a K m s Y P A Q) {u v:ℝ}
    (U:u∈Ioo (0:ℝ) 1) (V:v∈Ioo (0:ℝ) 1):
    mixedCurrent Y P A Q u=mixedCurrent Y P A Q v:=
  isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 1).isPreconnected
    (fun u U=>(mixed_currentD axis S U).differentiableAt.differentiableWithinAt)
    (fun u U=>(mixed_currentD axis S U).deriv) U V

theorem mixed_axis_identity {a K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (axis:s.re=0) (B:MixedEF a K m s Y DY A DA):
    cross (Y 0) (canonical s Y DY)+cross (A 0) (canonical s A DA)=
      -s.im*(normSq (Y 1)+normSq (A 1)):=by
  let S:=mixedSchwarz ha hot B
  let F:=mixedCurrent (fieldSch a s Y) (momSch a s Y DY) (fieldSch a s A) (momSch a s A DA)
  have m:(1/2:ℝ)∈Ioo (0:ℝ) 1:=by norm_num
  have E:∀u∈Ioo (0:ℝ) 1,F u=F (1/2):=fun u U=>mixed_current_constant axis S U m
  have UL:Tendsto F (𝓝[>](0:ℝ)) (𝓝 (F (1/2))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U using (E u U).symm
  have IR:Tendsto F (𝓝[<](1:ℝ)) (𝓝 (F (1/2))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U using (E u U).symm
  have L:Tendsto F (𝓝[>](0:ℝ)) (𝓝 (cross (Y 0) (canonical s Y DY)+cross (A 0) (canonical s A DA))):=
    (boundary_cross_limit ha hot B.fieldC B.shearC).add (boundary_cross_limit ha hot B.photonC B.electricC)
  -- The independent horizon flux calculation uses only continuity
  -- of the EF fields and slopes, not the uncoupled master equation.
  have tipBoth:∀H D:ℝ→ℂ,ContinuousOn H (Icc 0 1)→ContinuousOn D (Icc 0 1)→
      Tendsto (fun u=>cross (fieldSch a s H u) (momSch a s H D u))
        (𝓝[<](1:ℝ)) (𝓝 (-s.im*normSq (H 1))):=by
    intro H D h d
    have eq:∀u,cross (fieldSch a s H u) (momSch a s H D u)=cross (H u) (preMomentum a s H D u):=by
      intro u
      have C:cross (fieldSch a s H u) (momSch a s H D u)=
        normSq (phase a s u)*cross (H u) (preMomentum a s H D u):=by
        simp [fieldSch,momSch,cross,normSq_apply,Complex.mul_re,Complex.mul_im];ring
      rw [C,phase_real_axis a axis,one_mul]
    rw [funext eq]
    convert cross_limit (end_right h) (tip_preMomentum (a:=a) (s:=s) h d) using 1
    simp [cross,normSq_apply,Complex.mul_re,Complex.mul_im,axis];ring
  have R:Tendsto F (𝓝[<](1:ℝ)) (𝓝 (-s.im*(normSq (Y 1)+normSq (A 1)))):=by
    have h: -s.im*(normSq (Y 1)+normSq (A 1))=
      -s.im*normSq (Y 1)+(-s.im*normSq (A 1)):=by ring
    rw [h];exact (tipBoth Y DY B.fieldC B.shearC).add (tipBoth A DA B.photonC B.electricC)
  exact (tendsto_nhds_unique L UL).trans (tendsto_nhds_unique IR R)

theorem mixed_tip_nontrivial {a K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hK:0<K) (charge:m^2=4*a*K) (causal:0≤s.re)
    (B:MixedEF a K m s Y DY A DA) (src:Y 0≠0 ∨ A 0≠0):
    Y 1≠0 ∨ A 1≠0:=by
  by_contra h
  push_neg at h
  obtain ⟨hY,hA⟩:=h
  have z: Y 0=0 ∧ A 0=0:=by
    by_cases hm:m=0
    · subst m
      have BY:RegularEF a K (c0 a) s Y DY:=by
        refine ⟨B.fieldC,B.shearC,?_⟩
        intro u U;obtain ⟨q,r,dy,da,dp,de,e,t⟩:=B.equation u U
        exact ⟨q,dy,dp,by simpa [mixY] using e⟩
      have BA:RegularEF a K 0 s A DA:=by
        refine ⟨B.photonC,B.electricC,?_⟩
        intro u U;obtain ⟨q,r,dy,da,dp,de,e,t⟩:=B.equation u U
        exact ⟨r,da,de,by simpa [mixA] using t⟩
      exact ⟨regular_zero_tip ha hot causal BY hY 0 (by norm_num),
        regular_zero_tip ha hot causal BA hA 0 (by norm_num)⟩
    · obtain ⟨rP,rM⟩:=roots ha hK.le
      have P:=regular_zero_tip ha hot causal (decouple charge rP B) (by simp [splitField,hY,hA]) 0 (by norm_num)
      have M:=regular_zero_tip ha hot causal (decouple charge rM B) (by simp [splitField,hY,hA]) 0 (by norm_num)
      obtain ⟨e,t⟩:=inverse_basis ha hK.le hm Y A 0
      rw [recoverY,P,M,sub_self,zero_div] at e
      rw [recoverA,P,M,mul_zero,mul_zero,sub_self,zero_div] at t
      exact ⟨e.symm,t.symm⟩
  exact src.elim (fun e=>e z.1) (fun e=>e z.2)

theorem physical_positive_mixed_spectrum {a K m ω:ℝ} {Y DY A DA:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hK:0<K) (charge:m^2=4*a*K) (hw:ω≠0)
    (B:MixedEF a K m (-(ω:ℂ)*I) Y DY A DA) (src:Y 0≠0 ∨ A 0≠0):
    0<(cross (Y 0) (canonical (-(ω:ℂ)*I) Y DY)+
       cross (A 0) (canonical (-(ω:ℂ)*I) A DA))/ω:=by
  have axis:(-(ω:ℂ)*I).re=0:=by simp [Complex.mul_re]
  rw [mixed_axis_identity ha hot axis B]
  simp only [Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,zero_add,neg_neg]
  rw [mul_div_cancel_left₀ _ hw]
  rcases mixed_tip_nontrivial ha hot hK charge (le_of_eq axis.symm) B src with P|Q
  · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (normSq_nonneg _) (fun h=>P (normSq_eq_zero.mp h.symm))) (normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (lt_of_le_of_ne (normSq_nonneg _) (fun h=>Q (normSq_eq_zero.mp h.symm)))

end AdS4CFT3.Planar.Hydro.FiniteKStability
