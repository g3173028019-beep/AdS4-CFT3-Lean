import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialMixedEnergy
import AdS4CFT3.HydroElectricRNHomogeneousOpticalDirichlet
/-!
# Actual homogeneous charged optical admittance, hot and extremal

At k=0 the physical vector has the single nonnegative
potential 4a u². The finite-momentum S-deformed energy
contains a singular UV term for a nonzero Dirichlet source;
use the genuine unshifted photon momentum instead. The
actual causal ingoing wave has strict positive-real optical
admittance at every nonzero closed-causal s, with genuine
nonzero horizon absorption on the real-frequency axis.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open ExtremalAxial Polar.Extremal

theorem opticalMixed {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (A:RegularEF a 0 0 s Y D):
    MixedEF a 0 0 s (fun _=>0) (fun _=>0) Y D:=by
  refine ⟨continuousOn_const,continuousOn_const,A.fieldC,A.slopeC,?_⟩
  intro u U
  obtain ⟨Z,YD,DD,E⟩:=A.equation u U
  exact ⟨0,Z,hasDerivAt_const u 0,YD,hasDerivAt_const u 0,DD,by simp,by simpa [mixA,V] using E⟩

lemma hot_ext_f_positive {a u:ℝ} (ha:0≤a) (h3:a≤3) (U:u∈Ioo 0 1):0<f a u:=by
  rcases h3.lt_or_eq with h|h
  · exact exterior_positive ha h ⟨U.1.le,U.2⟩
  · subst a;exact ext_f_pos ⟨U.1.le,U.2⟩

theorem optical_unweighted_flux_D {a:ℝ} {s:ℂ} {Z P Y Q:ℝ→ℂ}
    (A:MixedSch a 0 0 s Z P Y Q) {u:ℝ} (U:u∈Ioo 0 1) (F:0<f a u):
    HasDerivAt (fun x=>dot (s*Y x) (Q x))
      (s.re*(normSq (Q u)/f a u+(4*a*u^2+normSq s/f a u)*normSq (Y u))) u:=by
  apply (dotD ((A.fieldA u U).const_mul s) (A.momA u U)).congr_deriv
  unfold dot mixA V
  simp only [Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_div,pow_two]
  push_cast
  field_simp [F.ne']
  ring
lemma optical_unweighted_flux_density_nonneg {a u:ℝ} (ha:0≤a) (F:0<f a u) (s y q:ℂ):
    0≤normSq q/f a u+(4*a*u^2+normSq s/f a u)*normSq y:=by
  positivity [normSq_nonneg s,normSq_nonneg y,normSq_nonneg q]
lemma optical_unweighted_flux_density_strict {a u:ℝ} (ha:0<a) (F:0<f a u) (U:0<u) (s y q:ℂ) (H:y≠0):
    0<normSq q/f a u+(4*a*u^2+normSq s/f a u)*normSq y:=by
  have yp:0<normSq y:=lt_of_le_of_ne (normSq_nonneg _) (fun h=>H (normSq_eq_zero.mp h.symm))
  exact add_pos_of_nonneg_of_pos (div_nonneg (normSq_nonneg _) F.le)
    (mul_pos (add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (normSq_nonneg _) F.le)) yp)

lemma optical_mixed_sch {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (ha:0≤a) (h3:a≤3) (A:RegularEF a 0 0 s Y D):
    MixedSch a 0 0 s (fieldSch a s (fun _=>0)) (momSch a s (fun _=>0) (fun _=>0))
      (fieldSch a s Y) (momSch a s Y D):=by
  rcases h3.lt_or_eq with h|h
  · exact mixedSchwarz ha h (opticalMixed A)
  · subst a;exact ext_mixedSchwarz (opticalMixed A)
lemma optical_boundary_field {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (ha:0≤a) (h3:a≤3) (A:RegularEF a 0 0 s Y D):
    Tendsto (fieldSch a s Y) (𝓝[>](0:ℝ)) (𝓝 (Y 0)):=by
  rcases h3.lt_or_eq with h|h
  · change Tendsto (fun u=>phase a s u*Y u) _ _
    simpa using (phase_boundary ha h s).mul (end_left A.fieldC)
  · subst a
    change Tendsto (fun u=>phase 3 s u*Y u) _ _
    simpa using (ext_phase_boundary s).mul (end_left A.fieldC)
lemma optical_boundary_mom {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (ha:0≤a) (h3:a≤3) (A:RegularEF a 0 0 s Y D):
    Tendsto (momSch a s Y D) (𝓝[>](0:ℝ)) (𝓝 (canonical s Y D)):=by
  rcases h3.lt_or_eq with h|h
  · exact boundary_mom_limit ha h A.fieldC A.slopeC
  · subst a;exact ext_boundary_mom_limit A.fieldC A.slopeC
lemma optical_unweighted_tip_flux {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (ha:0≤a) (h3:a≤3) (hs:0<s.re)
    (A:RegularEF a 0 0 s Y D):
    Tendsto (fun x=>dot (s*fieldSch a s Y x) (momSch a s Y D x)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have E:Tendsto (phase a s) (𝓝[<](1:ℝ)) (𝓝 0):=by
    rcases h3.lt_or_eq with h|h
    · exact phase_decay ha h hs
    · subst a;exact ext_phase_decay hs
  have y:Tendsto (fieldSch a s Y) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (fun x=>phase a s x*Y x) _ _
    simpa only [zero_mul] using E.mul (end_right A.fieldC)
  have p:Tendsto (momSch a s Y D) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (fun x=>phase a s x*preMomentum a s Y D x) _ _
    simpa only [zero_mul] using E.mul (tip_preMomentum (a:=a) (s:=s) A.fieldC A.slopeC)
  simpa [dot] using dot_limit (y.const_mul s) p

theorem actual_optical_open_passive {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (ha:0<a) (h3:a≤3) (hs:0<s.re)
    (A:RegularEF a 0 0 s Y D) (src:Y 0=1):dot s (canonical s Y D)<0:=by
  let YS:=fieldSch a s Y
  let P:=momSch a s Y D
  let F:=fun u=>dot (s*YS u) (P u)
  have W:=optical_mixed_sch ha.le h3 A
  have E:∀u∈Ioo (0:ℝ) 1,HasDerivAt F
      (s.re*(normSq (P u)/f a u+(4*a*u^2+normSq s/f a u)*normSq (YS u))) u:=
    fun u U=>optical_unweighted_flux_D W U (hot_ext_f_positive ha.le h3 U)
  have mono:MonotoneOn F (Ioo 0 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · intro u U;exact (E u U).continuousAt.continuousWithinAt
    · intro u U;exact (E u (interior_subset U)).differentiableAt.differentiableWithinAt
    · intro u U
      rw [interior_Ioo] at U
      rw [(E u U).deriv]
      exact mul_nonneg hs.le (optical_unweighted_flux_density_nonneg ha.le (hot_ext_f_positive ha.le h3 U) s _ _)
  have y:=optical_boundary_field ha.le h3 A
  rw [src] at y
  have UV:Tendsto F (𝓝[>](0:ℝ)) (𝓝 (dot s (canonical s Y D))):=by
    simpa [F,YS,P] using dot_limit (y.const_mul s) (optical_boundary_mom ha.le h3 A)
  have IR:=optical_unweighted_tip_flux ha.le h3 hs A
  have nn:∀u∈Ioo (0:ℝ) 1,dot s (canonical s Y D)≤F u:=by
    intro u U
    apply le_of_tendsto UV
    filter_upwards [Ioo_mem_nhdsGT U.1] with x X
    exact mono ⟨X.1,X.2.trans U.2⟩ U X.2.le
  have nonpos:∀u∈Ioo (0:ℝ) 1,F u≤0:=by
    intro u U
    apply ge_of_tendsto IR
    filter_upwards [Ioo_mem_nhdsLT U.2] with x X
    exact mono U ⟨U.1.trans X.1,X.2⟩ X.1.le
  have w:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  have n:dot s (canonical s Y D)≤0:=(nn _ w).trans (nonpos _ w)
  by_contra! h
  have eq:=le_antisymm n h
  have Z:∀u∈Ioo (0:ℝ) 1,F u=0:=fun u U=>le_antisymm (nonpos u U) (eq ▸ nn u U)
  have fieldzero:∀u∈Ioo (0:ℝ) 1,Y u=0:=by
    intro u U
    have d:HasDerivAt F 0 u:=by
      apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
      exact Z x X
    by_contra yn
    have Yn:YS u≠0:=mul_ne_zero (Complex.exp_ne_zero _) yn
    exact (mul_pos hs (optical_unweighted_flux_density_strict ha (hot_ext_f_positive ha.le h3 U) U.1 s _ _ Yn)).ne'
      ((E u U).unique d)
  have T:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    exact (fieldzero u U).symm
  exact one_ne_zero (src.symm.trans (tendsto_nhds_unique (end_left A.fieldC) T))

lemma actual_optical_axis_identity {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (ha:0≤a) (h3:a≤3) (ax:s.re=0)
    (A:RegularEF a 0 0 s Y D):cross (Y 0) (canonical s Y D)= -s.im*normSq (Y 1):=by
  rcases h3.lt_or_eq with h|h
  · exact axis_identity ha h ax A
  · subst a
    have E:=ext_mixed_axis_identity ax (opticalMixed A)
    simpa [cross,canonical] using E

theorem actual_homogeneous_optical_positive_real {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (ha:0<a) (h3:a≤3)
    (S:0≤s.re) (s0:s≠0) (A:RegularEF a 0 0 s Y D) (src:Y 0=1):
    0<(canonical s Y D/(-s)).re:=by
  have N:0<normSq s:=lt_of_le_of_ne (normSq_nonneg _) (fun z=>s0 (normSq_eq_zero.mp z.symm))
  have E:(canonical s Y D/(-s)).re= -dot s (canonical s Y D)/normSq s:=by
    rw [Complex.div_re]
    simp only [Complex.neg_re,Complex.neg_im,Complex.normSq_neg,dot]
    ring
  rw [E]
  apply div_pos _ N
  apply neg_pos.mpr
  rcases S.lt_or_eq with h|h
  · exact actual_optical_open_passive ha h3 h A src
  · have ax:=h.symm
    have G:=actual_optical_axis_identity ha.le h3 ax A
    rw [src] at G
    have G':(canonical s Y D).im= -s.im*normSq (Y 1):=by simpa [cross] using G
    have Y1:Y 1≠0:=by
      intro z
      have E:Y 0=0:=by
        rcases h3.lt_or_eq with h|h
        · exact regular_zero_tip ha.le h S A z 0 (by norm_num)
        · subst a;exact ext_axial_zero_tip S s0 A z
      exact one_ne_zero (src.symm.trans E)
    have y1:0<normSq (Y 1):=lt_of_le_of_ne (normSq_nonneg _) (fun z=>Y1 (normSq_eq_zero.mp z.symm))
    have si:s.im≠0:=by intro z;apply s0;apply Complex.ext <;>simp [ax,z]
    unfold dot
    rw [ax,zero_mul,zero_add,G']
    nlinarith only [mul_pos (sq_pos_of_ne_zero si) y1]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
