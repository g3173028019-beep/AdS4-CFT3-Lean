import AdS4CFT3.HydroElectricRNFiniteKPolarRegular
import AdS4CFT3.HydroElectricRNFiniteKPolarEnergy
/-!
# True polar Robin source and endpoint energy fluxes

The EF field is converted to the genuine Schwarzschild master,
with physical canonical momentum and the correct mixed source
R=D(0)+(c/K−s)Y(0). The shifted energy boundary momentum equals
this source rather than the axial Dirichlet datum Y(0).
The flux limits at the hot future horizon follow from the
actual optical phase and regular field and slope.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

def robin (K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ):ℂ:=D 0+((c/K:ℝ)-s)*Y 0

theorem physical_wave {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:Regular a K c s Y D):
    Wave a K c s (fieldSch a s Y) (slopeSch a s Y D) (momSch a s Y D):=by
  constructor
  · intro u U
    obtain ⟨_,B,_,_⟩:=A.equation u U
    apply ((phaseD ha hot ⟨U.1.le,U.2⟩ s).fun_mul B).congr_deriv
    unfold slopeSch;ring
  · intro u U
    have h:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
    unfold momSch preMomentum slopeSch
    push_cast;field_simp [h] <;>ring
  · intro u U
    have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
    obtain ⟨Z,B,C,e⟩:=A.equation u U
    have F:HasDerivAt (preMomentum a s Y D) (s*D u+(potential a K c u:ℂ)*Y u) u:=by
      apply (((fp_is_deriv a u).ofReal_comp.fun_mul C).fun_sub (B.const_mul s)).congr_deriv
      linear_combination e
    apply ((phaseD ha hot ⟨U.1.le,U.2⟩ s).fun_mul F).congr_deriv
    unfold fieldSch preMomentum
    push_cast;field_simp [f0] <;>ring

lemma S_continuousOn {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c):
    ContinuousOn (fun u:ℝ=>(S a K c u:ℂ)) (Icc 0 1):=by
  intro u U
  have h:=denom_positive ha hot.le K0 rt U
  exact (SD (a:=a) (h.1.trans_le h.2).ne').ofReal_comp.continuousAt.continuousWithinAt

def preShift (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  preMomentum a s Y D u+(S a K c u:ℂ)*Y u

lemma shifted_phase (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):
    shiftMomentum a K c u (fieldSch a s Y u) (momSch a s Y D u)=
      phase a s u*preShift a K c s Y D u:=by
  unfold shiftMomentum fieldSch momSch preShift;ring

lemma preShift_left {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (A:Regular a K c s Y D):
    Tendsto (preShift a K c s Y D) (𝓝[>](0:ℝ)) (𝓝 (robin K c s Y D)):=by
  have F:Tendsto (fun u:ℝ=>(f a u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv a 0).ofReal_comp.continuousAt.tendsto.mono_left
      (show 𝓝[>](0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have C:=end_left (S_continuousOn ha hot K0 rt)
  rw [uv_shift a K c K0.ne'] at C
  have T:=((F.mul (end_left A.slopeC)).sub ((end_left A.fieldC).const_mul s)).add
    (C.mul (end_left A.fieldC))
  unfold preShift preMomentum robin
  convert T using 1 <;>ring

lemma preShift_tip {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (A:Regular a K c s Y D):
    Tendsto (preShift a K c s Y D) (𝓝[<](1:ℝ)) (𝓝 (-s*Y 1)):=by
  have C:=end_right (S_continuousOn ha hot K0 rt)
  have n:=denom_positive ha hot.le K0 rt (show (1:ℝ)∈Icc 0 1 by norm_num)
  rw [tip_shift (n.1.trans_le n.2).ne',Complex.ofReal_zero] at C
  have T:=(tip_preMomentum (a:=a) (s:=s) A.fieldC A.slopeC).add (C.mul (end_right A.fieldC))
  change Tendsto (fun x=>preShift a K c s Y D x) _ _
  simpa only [preShift,zero_mul,add_zero] using T

theorem boundary_shift_limit {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (A:Regular a K c s Y D):
    Tendsto (fun u=>shiftMomentum a K c u (fieldSch a s Y u) (momSch a s Y D u))
      (𝓝[>](0:ℝ)) (𝓝 (robin K c s Y D)):=by
  have T:=(phase_boundary ha hot s).mul (preShift_left ha hot K0 rt A)
  simpa only [←shifted_phase,one_mul] using T

theorem boundary_field_limit {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:Regular a K c s Y D):
    Tendsto (fieldSch a s Y) (𝓝[>](0:ℝ)) (𝓝 (Y 0)):=by
  have T:=(phase_boundary ha hot s).mul (end_left A.fieldC)
  change Tendsto (fun u=>phase a s u*Y u) _ _
  simpa only [one_mul] using T

theorem growing_tip {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (hs:0<s.re)
    (A:Regular a K c s Y D):
    Tendsto (flux a K c s (fieldSch a s Y) (momSch a s Y D)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have E:=phase_decay ha hot hs
  have y:Tendsto (fieldSch a s Y) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (fun x=>phase a s x*Y x) _ _
    simpa only [zero_mul] using E.mul (end_right A.fieldC)
  have q:Tendsto (fun u=>shiftMomentum a K c u (fieldSch a s Y u) (momSch a s Y D u))
      (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa only [←shifted_phase,zero_mul] using E.mul (preShift_tip ha hot K0 rt A)
  change Tendsto (fun u=>dot (s*fieldSch a s Y u)
    (shiftMomentum a K c u (fieldSch a s Y u) (momSch a s Y D u))) _ _
  simpa [dot] using dot_limit (y.const_mul s) q

theorem static_tip {a K c:ℝ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (A:Regular a K c 0 Y D):
    Tendsto (staticFlux a K c (fieldSch a 0 Y) (momSch a 0 Y D)) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have E:(phase a 0)=fun _=>1:=by funext u;simp [phase]
  have y:Tendsto (fieldSch a 0 Y) (𝓝[<](1:ℝ)) (𝓝 (Y 1)):=by
    change Tendsto (fun x=>phase a 0 x*Y x) _ _
    simpa [E] using end_right A.fieldC
  have q:Tendsto (fun u=>shiftMomentum a K c u (fieldSch a 0 Y u) (momSch a 0 Y D u))
      (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa only [shifted_phase,E,one_mul,neg_zero,zero_mul] using preShift_tip ha hot K0 rt A
  change Tendsto (fun u=>dot (fieldSch a 0 Y u)
    (shiftMomentum a K c u (fieldSch a 0 Y u) (momSch a 0 Y D u))) _ _
  simpa [dot] using dot_limit y q

lemma cross_shift (a K c u:ℝ) (y p:ℂ):
    cross y (shiftMomentum a K c u y p)=cross y p:=by
  simp [cross,shiftMomentum,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im];ring

theorem real_axis_tip {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (axis:s.re=0)
    (A:Regular a K c s Y D):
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

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
