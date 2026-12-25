import AdS4CFT3.HydroElectricRNFiniteKNoCausalMode
import AdS4CFT3.HydroElectricRNFiniteKRegularTip
import AdS4CFT3.HydroElectricRNFiniteKOpticalTip
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Slope
/-!
# Closed causal Dirichlet rigidity of the physical hot RN transverse master

The regular EF equation is the one obtained by the Einstein-Maxwell
axial master reduction. The boundary source is Y(0). Both endpoint
flux limits needed for the deformed energy argument are derived here,
rather than imposed on the Schwarzschild wave; at Re s=0 the
oscillating phase is kept in the conserved Wronskian. A vanishing
horizon amplitude then implies the entire strong EF field vanishes.

This covers nonzero real transverse momentum and the two axial
Dirichlet masters of the electric representative. It does not assert
the same boundary condition on polar masters or on a dyonic laboratory
source after electromagnetic duality.
-/
noncomputable section
open Real Set Filter Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def fieldSch (a:ℝ) (s:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=phase a s u*Y u
def slopeSch (a:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  phase a s u*(D u-s*((f a u)⁻¹:ℝ)*Y u)
def preMomentum (a:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  (f a u:ℂ)*D u-s*Y u
def momSch (a:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=phase a s u*preMomentum a s Y D u
def quotient (Y:ℝ→ℂ) (u:ℝ):ℂ:=((u⁻¹:ℝ):ℂ)*Y u

theorem physical_wave {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:RegularEF a K c s Y D):
    Wave a K c s (fieldSch a s Y) (slopeSch a s Y D) (momSch a s Y D):=by
  constructor
  · intro u U
    obtain ⟨_,B,_,_⟩:=A.equation u U
    apply ((phaseD ha hot ⟨U.1.le,U.2⟩ s).fun_mul B).congr_deriv
    unfold slopeSch;ring
  · intro u U
    have h:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
    unfold momSch preMomentum slopeSch
    push_cast;field_simp [h] <;> ring
  · intro u U
    have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
    obtain ⟨Z,B,C,e⟩:=A.equation u U
    have F:HasDerivAt (preMomentum a s Y D) (s*D u+(V a K c u:ℂ)*Y u) u:=by
      apply (((fp_is_deriv a u).ofReal_comp.fun_mul C).fun_sub (B.const_mul s)).congr_deriv
      linear_combination e
    apply ((phaseD ha hot ⟨U.1.le,U.2⟩ s).fun_mul F).congr_deriv
    unfold fieldSch preMomentum;push_cast;field_simp [f0] <;>ring

lemma end_left {F:ℝ→ℂ} (C:ContinuousOn F (Icc 0 1)):
    Tendsto F (𝓝[>](0:ℝ)) (𝓝 (F 0)):=by
  exact (C 0 (by norm_num)).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Icc_self)))

lemma end_right {F:ℝ→ℂ} (C:ContinuousOn F (Icc 0 1)):
    Tendsto F (𝓝[<](1:ℝ)) (𝓝 (F 1)):=by
  exact (C 1 (by norm_num)).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Icc_self)))

lemma boundary_slope {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (A:RegularEF a K c s Y D) (src:Y 0=0):
    Tendsto (quotient Y) (𝓝[>](0:ℝ)) (𝓝 (D 0)):=by
  have der:Tendsto (deriv Y) (𝓝[>](0:ℝ)) (𝓝 (D 0)):=by
    apply (end_left A.slopeC).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    obtain ⟨_,B,_,_⟩:=A.equation u U;exact B.deriv.symm
  have b:HasDerivWithinAt Y (D 0) (Ici 0) 0:=
    hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun u U=>(A.equation u U).choose_spec.1.differentiableAt.differentiableWithinAt)
      ((A.fieldC 0 (by norm_num)).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) der
  have e:Tendsto (slope Y 0) (𝓝[>](0:ℝ)) (𝓝 (D 0)):=
    (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0:ℝ)∉Ioi 0)).mp (b.mono Ioi_subset_Ici_self)
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with u U
  simp [slope,quotient,src,Complex.real_smul]

lemma tip_preMomentum {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (Yc:ContinuousOn Y (Icc 0 1)) (Dc:ContinuousOn D (Icc 0 1)):
    Tendsto (preMomentum a s Y D) (𝓝[<](1:ℝ)) (𝓝 (-s*Y 1)):=by
  have l:=((fp_is_deriv a 1).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ))))
  have z:f a 1=0:=by simp [f]
  rw [z] at l
  have m:=Complex.continuous_ofReal.continuousAt.tendsto.comp l
  change Tendsto (fun x=> (f a x:ℂ)*D x-s*Y x) _ _
  simpa using (m.mul (end_right Dc)).sub ((end_right Yc).const_mul s)

lemma boundary_preMomentum {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (Yc:ContinuousOn Y (Icc 0 1)) (Dc:ContinuousOn D (Icc 0 1)) (src:Y 0=0):
    Tendsto (preMomentum a s Y D) (𝓝[>](0:ℝ)) (𝓝 (D 0)):=by
  have l:=((fp_is_deriv a 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  have z:f a 0=1:=by simp [f]
  rw [z] at l
  have m:=Complex.continuous_ofReal.continuousAt.tendsto.comp l
  change Tendsto (fun x=> (f a x:ℂ)*D x-s*Y x) _ _
  simpa [src] using (m.mul (end_left Dc)).sub ((end_left Yc).const_mul s)

lemma dot_limit {ι:Type*} {L:Filter ι} {Y P:ι→ℂ} {y p:ℂ}
    (A:Tendsto Y L (𝓝 y)) (B:Tendsto P L (𝓝 p)):
    Tendsto (fun v=>dot (Y v) (P v)) L (𝓝 (dot y p)):=
  ((Complex.continuous_re.continuousAt.tendsto.comp A).mul
    (Complex.continuous_re.continuousAt.tendsto.comp B)).add
  ((Complex.continuous_im.continuousAt.tendsto.comp A).mul
    (Complex.continuous_im.continuousAt.tendsto.comp B))

lemma cross_limit {ι:Type*} {L:Filter ι} {Y P:ι→ℂ} {y p:ℂ}
    (A:Tendsto Y L (𝓝 y)) (B:Tendsto P L (𝓝 p)):
    Tendsto (fun v=>cross (Y v) (P v)) L (𝓝 (cross y p)):=
  ((Complex.continuous_re.continuousAt.tendsto.comp A).mul
    (Complex.continuous_im.continuousAt.tendsto.comp B)).sub
  ((Complex.continuous_im.continuousAt.tendsto.comp A).mul
    (Complex.continuous_re.continuousAt.tendsto.comp B))

lemma shiftedSch (a:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):
    momSch a s Y D u-(d a u:ℂ)*fieldSch a s Y u=
      phase a s u*(preMomentum a s Y D u-(f a u:ℂ)*quotient Y u):=by
  unfold momSch fieldSch d quotient;push_cast;rw [div_eq_mul_inv];ring

theorem boundary_fluxes {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:RegularEF a K c s Y D) (src:Y 0=0):
    Tendsto (flux a s (fieldSch a s Y) (momSch a s Y D)) (𝓝[>](0:ℝ)) (𝓝 0) ∧
    Tendsto (zeroFlux a (fieldSch a s Y) (momSch a s Y D)) (𝓝[>](0:ℝ)) (𝓝 0) ∧
    Tendsto (fun u=>cross (fieldSch a s Y u) (momSch a s Y D u)) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have hp:=phase_boundary ha hot s
  have hy:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 0):=src ▸ end_left A.fieldC
  have fy:Tendsto (fieldSch a s Y) (𝓝[>](0:ℝ)) (𝓝 0):=by
    change Tendsto (fun x=>phase a s x*Y x) _ _
    simpa only [mul_zero] using hp.mul hy
  have P:=boundary_preMomentum (s:=s) (a:=a) A.fieldC A.slopeC src
  have fm:Tendsto (momSch a s Y D) (𝓝[>](0:ℝ)) (𝓝 (D 0)):=by
    change Tendsto (fun x=>phase a s x*preMomentum a s Y D x) _ _
    simpa using hp.mul P
  have f0:(f a 0:ℂ)=1:=by simp [f]
  have F: Tendsto (fun u:ℝ=>(f a u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa only [f0] using (fp_is_deriv a 0).ofReal_comp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have L:=hp.mul (P.sub (F.mul (boundary_slope A src)))
  have Q:Tendsto (fun u=>momSch a s Y D u-(d a u:ℂ)*fieldSch a s Y u) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [shiftedSch,one_mul,sub_self,mul_zero] using L
  refine ⟨?_,?_,?_⟩
  · change Tendsto (fun u=>dot (s*fieldSch a s Y u) (momSch a s Y D u-(d a u:ℂ)*fieldSch a s Y u)) _ _
    simpa [dot] using dot_limit (fy.const_mul s) Q
  · change Tendsto (fun u=>dot (fieldSch a s Y u) (momSch a s Y D u-(d a u:ℂ)*fieldSch a s Y u)) _ _
    simpa [dot] using dot_limit fy Q
  · simpa [cross] using cross_limit fy fm

lemma shift_tip {a:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (Yc:ContinuousOn Y (Icc 0 1)) (Dc:ContinuousOn D (Icc 0 1)):
    Tendsto (fun u=>preMomentum a s Y D u-(f a u:ℂ)*quotient Y u)
      (𝓝[<](1:ℝ)) (𝓝 (-s*Y 1)):=by
  have z:(f a 1:ℂ)=0:=by push_cast;simp [f]
  have F:Tendsto (fun u:ℝ=>(f a u:ℂ)) (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa only [z] using (fp_is_deriv a 1).ofReal_comp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have I:Tendsto (fun u:ℝ=>((u⁻¹:ℝ):ℂ)) (𝓝[<](1:ℝ)) (𝓝 1):=by
    have a:ContinuousAt (fun x:ℝ=>x⁻¹) 1:=(show ContinuousAt (fun x:ℝ=>x) 1 from continuousAt_id).inv₀ one_ne_zero
    have b:=Complex.continuous_ofReal.continuousAt.comp a
    simpa only [inv_one,Complex.ofReal_one,Function.comp_def] using b.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have q:Tendsto (quotient Y) (𝓝[<](1:ℝ)) (𝓝 (Y 1)):=by
    change Tendsto (fun x:ℝ=>((x⁻¹:ℝ):ℂ)*Y x) _ _
    simpa only [one_mul] using I.mul (end_right Yc)
  simpa only [zero_mul,sub_zero] using (tip_preMomentum (a:=a) (s:=s) Yc Dc).sub (F.mul q)

theorem growing_tip_flux {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hs:0<s.re) (A:RegularEF a K c s Y D):
    Tendsto (flux a s (fieldSch a s Y) (momSch a s Y D)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have E:=phase_decay ha hot hs
  have y:Tendsto (fieldSch a s Y) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (fun x=>phase a s x*Y x) _ _
    simpa only [zero_mul] using E.mul (end_right A.fieldC)
  have q:Tendsto (fun u=>momSch a s Y D u-(d a u:ℂ)*fieldSch a s Y u) (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa only [shiftedSch,zero_mul] using E.mul (shift_tip (a:=a) (s:=s) A.fieldC A.slopeC)
  change Tendsto (fun u=>dot (s*fieldSch a s Y u) (momSch a s Y D u-(d a u:ℂ)*fieldSch a s Y u)) _ _
  simpa [dot] using dot_limit (y.const_mul s) q

theorem static_tip_flux {a K c:ℝ} {Y D:ℝ→ℂ}
    (A:RegularEF a K c 0 Y D):
    Tendsto (zeroFlux a (fieldSch a 0 Y) (momSch a 0 Y D)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have E:(phase a 0)=fun _=>1:=by funext u;simp [phase]
  have y:Tendsto (fieldSch a 0 Y) (𝓝[<](1:ℝ)) (𝓝 (Y 1)):=by
    change Tendsto (fun x=>phase a 0 x*Y x) _ _
    simpa [E] using end_right A.fieldC
  have q:Tendsto (fun u=>momSch a 0 Y D u-(d a u:ℂ)*fieldSch a 0 Y u) (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa only [shiftedSch,E,one_mul,neg_zero,zero_mul] using (shift_tip (a:=a) (s:=0) A.fieldC A.slopeC)
  change Tendsto (fun u=>dot (fieldSch a 0 Y u) (momSch a 0 Y D u-(d a u:ℂ)*fieldSch a 0 Y u)) _ _
  simpa [dot] using dot_limit y q

theorem oscillatory_tip_flux {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (axis:s.re=0) (A:RegularEF a K c s Y D):
    Tendsto (fun u=>cross (fieldSch a s Y u) (momSch a s Y D u))
      (𝓝[<](1:ℝ)) (𝓝 (-s.im*normSq (Y 1))):=by
  have E:∀u:ℝ,cross (fieldSch a s Y u) (momSch a s Y D u)=cross (Y u) (preMomentum a s Y D u):=by
    intro u
    have C:cross (fieldSch a s Y u) (momSch a s Y D u)=
      normSq (phase a s u)*cross (Y u) (preMomentum a s Y D u):=by
      simp [fieldSch,momSch,cross,normSq_apply,Complex.mul_re,Complex.mul_im];ring
    rw [C,phase_real_axis a axis,one_mul]
  rw [show (fun u=>cross (fieldSch a s Y u) (momSch a s Y D u))=
    fun u=>cross (Y u) (preMomentum a s Y D u) from funext E]
  convert cross_limit (end_right A.fieldC) (tip_preMomentum (a:=a) (s:=s) A.fieldC A.slopeC) using 1
  simp [cross,normSq_apply,Complex.mul_re,Complex.mul_im,axis];ring

/-- Both axial master branches have trivial kernel at real nonzero k,
throughout the closed retarded half-plane, for the strong EF endpoint
problem. The causal Laplace sign here is Re s≥0. -/
theorem closed_retarded_no_master {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (hK:0<K) (root:rootEq a K c)
    (causal:0≤s.re) (A:RegularEF a K c s Y D) (src:Y 0=0):
    ∀u∈Ioo (0:ℝ) 1,Y u=0:=by
  have W:=physical_wave ha hot A
  have B:=boundary_fluxes ha hot A src
  rcases causal.lt_or_eq with growing|axis
  · have q:=no_growing_master ha hot hK root W growing B.1 (growing_tip_flux ha hot growing A)
    intro u U;have e:=q u U;unfold fieldSch at e
    exact (mul_eq_zero.mp e).resolve_left (Complex.exp_ne_zero _)
  · by_cases S:s=0
    · subst s
      have q:=no_static_master ha hot hK root W B.2.1 (static_tip_flux A)
      intro u U;simpa [fieldSch,phase] using q u U
    · have tip:=real_axis_amplitude axis.symm S W B.2.2 (oscillatory_tip_flux axis.symm A)
      exact fun u U=>regular_zero_tip ha hot causal A tip u ⟨U.1.le,U.2.le⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability
