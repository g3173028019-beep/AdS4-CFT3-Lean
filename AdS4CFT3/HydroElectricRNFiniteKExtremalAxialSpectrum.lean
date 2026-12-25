import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalTransversePhysical
/-!
# Strict actual extremal transverse spectral absorption

The real-frequency conserved current of the two actual
physical transverse fields is the sum of their canonical
Wronskians. The actual extremal phase has unit modulus on
the real-frequency axis. Its exact density-flux difference
therefore yields the positive absorption kernel with the
same UV source normalization, and strong integral uniqueness
excludes zero horizon intensity for a nontrivial source.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

lemma ext_boundary_mom_limit {s:ℂ} {Y D:ℝ→ℂ}
    (Yc:ContinuousOn Y (Icc 0 1)) (Dc:ContinuousOn D (Icc 0 1)):
    Tendsto (momSch 3 s Y D) (𝓝[>](0:ℝ)) (𝓝 (canonical s Y D)):=by
  have E:=ext_phase_boundary s
  have F:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv 3 0).ofReal_comp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h:=E.mul ((F.mul (end_left Dc)).sub ((end_left Yc).const_mul s))
  change Tendsto (fun u=>phase 3 s u*((f 3 u:ℂ)*D u-s*Y u)) _ _
  simpa [canonical] using h

lemma ext_boundary_cross_limit {s:ℂ} {Y D:ℝ→ℂ}
    (Yc:ContinuousOn Y (Icc 0 1)) (Dc:ContinuousOn D (Icc 0 1)):
    Tendsto (fun u=>cross (fieldSch 3 s Y u) (momSch 3 s Y D u))
      (𝓝[>](0:ℝ)) (𝓝 (cross (Y 0) (canonical s Y D))):=by
  have y:Tendsto (fieldSch 3 s Y) (𝓝[>](0:ℝ)) (𝓝 (Y 0)):=by
    change Tendsto (fun u=>phase 3 s u*Y u) _ _
    simpa only [one_mul] using (ext_phase_boundary s).mul (end_left Yc)
  exact cross_limit y (ext_boundary_mom_limit Yc Dc)

def extMixedCurrent (Y P A Q:ℝ→ℂ) (u:ℝ):ℝ:=cross (Y u) (P u)+cross (A u) (Q u)

theorem ext_mixed_currentD {a K m u:ℝ} {s:ℂ} {Y P A Q:ℝ→ℂ}
    (axis:s.re=0) (S:MixedSch a K m s Y P A Q) (U:u∈Ioo 0 1):
    HasDerivAt (extMixedCurrent Y P A Q) 0 u:=by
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

theorem ext_mixed_current_constant {a K m:ℝ} {s:ℂ} {Y P A Q:ℝ→ℂ}
    (axis:s.re=0) (S:MixedSch a K m s Y P A Q) {u v:ℝ}
    (U:u∈Ioo (0:ℝ) 1) (V:v∈Ioo (0:ℝ) 1):
    extMixedCurrent Y P A Q u=extMixedCurrent Y P A Q v:=
  isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 1).isPreconnected
    (fun u U=>(ext_mixed_currentD axis S U).differentiableAt.differentiableWithinAt)
    (fun u U=>(ext_mixed_currentD axis S U).deriv) U V

theorem ext_mixed_axis_identity {K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ} (axis:s.re=0) (B:MixedEF 3 K m s Y DY A DA):
    cross (Y 0) (canonical s Y DY)+cross (A 0) (canonical s A DA)=
      -s.im*(normSq (Y 1)+normSq (A 1)):=by
  let S:=ext_mixedSchwarz B
  let F:=extMixedCurrent (fieldSch 3 s Y) (momSch 3 s Y DY) (fieldSch 3 s A) (momSch 3 s A DA)
  have m:(1/2:ℝ)∈Ioo (0:ℝ) 1:=by norm_num
  have E:∀u∈Ioo (0:ℝ) 1,F u=F (1/2):=fun u U=>ext_mixed_current_constant axis S U m
  have UL:Tendsto F (𝓝[>](0:ℝ)) (𝓝 (F (1/2))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U using (E u U).symm
  have IR:Tendsto F (𝓝[<](1:ℝ)) (𝓝 (F (1/2))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with u U using (E u U).symm
  have L:Tendsto F (𝓝[>](0:ℝ)) (𝓝 (cross (Y 0) (canonical s Y DY)+cross (A 0) (canonical s A DA))):=
    (ext_boundary_cross_limit B.fieldC B.shearC).add (ext_boundary_cross_limit B.photonC B.electricC)
  -- The independent horizon flux calculation uses only continuity
  -- of the EF fields and slopes, not the uncoupled master equation.
  have tipBoth:∀H D:ℝ→ℂ,ContinuousOn H (Icc 0 1)→ContinuousOn D (Icc 0 1)→
      Tendsto (fun u=>cross (fieldSch 3 s H u) (momSch 3 s H D u))
        (𝓝[<](1:ℝ)) (𝓝 (-s.im*normSq (H 1))):=by
    intro H D h d
    have eq:∀u,cross (fieldSch 3 s H u) (momSch 3 s H D u)=cross (H u) (preMomentum 3 s H D u):=by
      intro u
      have C:cross (fieldSch 3 s H u) (momSch 3 s H D u)=
        normSq (phase 3 s u)*cross (H u) (preMomentum 3 s H D u):=by
        simp [fieldSch,momSch,cross,normSq_apply,Complex.mul_re,Complex.mul_im];ring
      rw [C,phase_real_axis 3 axis,one_mul]
    rw [funext eq]
    convert cross_limit (end_right h) (tip_preMomentum (a:=3) (s:=s) h d) using 1
    simp [cross,normSq_apply,Complex.mul_re,Complex.mul_im,axis];ring
  have R:Tendsto F (𝓝[<](1:ℝ)) (𝓝 (-s.im*(normSq (Y 1)+normSq (A 1)))):=by
    have h: -s.im*(normSq (Y 1)+normSq (A 1))=
      -s.im*normSq (Y 1)+(-s.im*normSq (A 1)):=by ring
    rw [h];exact (tipBoth Y DY B.fieldC B.shearC).add (tipBoth A DA B.photonC B.electricC)
  exact (tendsto_nhds_unique L UL).trans (tendsto_nhds_unique IR R)


lemma ext_axial_zero_tip {K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (S:0≤s.re) (s0:s≠0)
    (A:RegularEF 3 K c s Y D) (H:Y 1=0):Y 0=0:=by
  have B:=axial_arbitrary_regular_single S s0 A
  rw [H] at B
  have C:SingleSolves s (w 3 s) (load 3 K c) 0 (fun x=>0*regularLight Y x):=by
    simpa only [mul_zero] using B.scale 0
  obtain ⟨M,P⟩:=axial_ext_patch K c S
  have E:=single_unique P s0 B C (show (1:ℝ)∈Icc 0 1 by norm_num)
  unfold regularLight at E
  rw [compactExtend_eq _ (show (1:ℝ)∈Icc 0 1 by norm_num)] at E
  simpa only [sub_self,zero_mul] using E

theorem ext_mixed_tip_nontrivial {K m:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ}
    (K0:0<K) (charge:m^2=4*3*K) (S:0≤s.re) (s0:s≠0)
    (B:MixedEF 3 K m s Y DY A DA) (src:Y 0≠0 ∨ A 0≠0):
    Y 1≠0 ∨ A 1≠0:=by
  by_contra h
  push_neg at h
  obtain ⟨hY,hA⟩:=h
  have ha:0≤(3:ℝ):=by norm_num
  have m0:m≠0:=by intro e;rw [e] at charge;nlinarith
  obtain ⟨rp,rm⟩:=roots ha K0.le
  have P:=ext_axial_zero_tip S s0 (decouple charge rp B) (by simp [splitField,hY,hA])
  have M:=ext_axial_zero_tip S s0 (decouple charge rm B) (by simp [splitField,hY,hA])
  obtain ⟨e,t⟩:=inverse_basis ha K0.le m0 Y A 0
  rw [recoverY,P,M,sub_self,zero_div] at e
  rw [recoverA,P,M,mul_zero,mul_zero,sub_self,zero_div] at t
  exact src.elim (fun h=>h e.symm) (fun h=>h t.symm)

theorem extremal_physical_positive_mixed_spectrum {K m ω:ℝ} {Y DY A DA:ℝ→ℂ}
    (K0:0<K) (charge:m^2=4*3*K) (hw:ω≠0)
    (B:MixedEF 3 K m (-(ω:ℂ)*I) Y DY A DA) (src:Y 0≠0 ∨ A 0≠0):
    0<(cross (Y 0) (canonical (-(ω:ℂ)*I) Y DY)+
       cross (A 0) (canonical (-(ω:ℂ)*I) A DA))/ω:=by
  have axis:(-(ω:ℂ)*I).re=0:=by simp [Complex.mul_re]
  have s0:-(ω:ℂ)*I≠0:=mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr hw)) I_ne_zero
  rw [ext_mixed_axis_identity axis B]
  simp only [Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,zero_add,neg_neg]
  rw [mul_div_cancel_left₀ _ hw]
  rcases ext_mixed_tip_nontrivial K0 charge (le_of_eq axis.symm) s0 B src with P|Q
  · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (normSq_nonneg _) (fun h=>P (normSq_eq_zero.mp h.symm))) (normSq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (lt_of_le_of_ne (normSq_nonneg _) (fun h=>Q (normSq_eq_zero.mp h.symm)))

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
