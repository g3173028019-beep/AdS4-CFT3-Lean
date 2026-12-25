import AdS4CFT3.TwistedABJMActualPrincipalPhaseTail
import AdS4CFT3.TwistedABJMActualPrincipalStripSecant
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Actual fixed-angle radial phase occupancy and primitive

The original balanced four-chiral unwrapped matter phase, divided
by −2π, is a strict occupation Wθ,α(t) in (0,1), increasing
strictly in the actual real radial difference t at each allowed
fixed angular difference α. The physical slope dissipativity
proves strict monotonicity; the previously checked exact phase
tails imply |W−1_{t>0}|≤2 exp(−|t|).

For a strict finite capacity q∈[ε,1−ε], its genuine primitive
∫₀ᵗ(W−q) has derivative W−q and is bounded below by ε|t|−2.
This is the coercive microscopic potential used to solve all
original imaginary Bethe rows at fixed angles, not a continuum
distribution or a replacement of the actual matter factors.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set MeasureTheory intervalIntegral

def actualFixedAngleLogPoint(α t:ℝ):ℂ:=(t:ℂ)+(α:ℂ)*I

def actualFixedAnglePhaseOccupancy(θ:Fin 4→ℝ)(α t:ℝ):ℝ:=
  -(actualPrincipalLogEdge θ (actualFixedAngleLogPoint α t)).im/(2*Real.pi)

theorem actual_fixed_angle_strip(θ:Fin 4→ℝ)(α:ℝ)
    (S:actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint α 0))(t:ℝ):
    actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint α t):=by
  unfold actualPrincipalEdgeStrip actualFixedAngleLogPoint at S ⊢
  simpa [Complex.add_im,Complex.mul_im] using S

theorem actual_fixed_angle_phase_occupancy_range(θ:Fin 4→ℝ)(α:ℝ)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)(S:actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint α 0))(t:ℝ):
    0<actualFixedAnglePhaseOccupancy θ α t∧actualFixedAnglePhaseOccupancy θ α t<1:=by
  have H:=actual_principal_matter_phase_window θ _ Bal (actual_fixed_angle_strip θ α S t)
  have p:0<2*Real.pi:=by positivity
  unfold actualFixedAnglePhaseOccupancy
  exact ⟨div_pos (by linarith [H.2]) p,(div_lt_iff₀ p).mpr (by linarith [H.1])⟩

theorem actual_fixed_angle_phase_occupancy_continuous(θ:Fin 4→ℝ)(α:ℝ)
    (S:actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint α 0)):
    Continuous (actualFixedAnglePhaseOccupancy θ α):=by
  rw [continuous_iff_continuousAt]
  intro t
  have D:ContinuousAt (actualPrincipalLogEdge θ) (actualFixedAngleLogPoint α t):=
    (actual_principal_log_edge_deriv θ _ (actual_fixed_angle_strip θ α S t)).continuousAt
  have F:Continuous (actualFixedAngleLogPoint α):=by unfold actualFixedAngleLogPoint;fun_prop
  exact ((Complex.continuous_im.continuousAt.comp (D.comp F.continuousAt)).neg).div_const _

theorem actual_fixed_angle_phase_occupancy_strict_mono(θ:Fin 4→ℝ)(α:ℝ)
    (S:actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint α 0)):
    StrictMono (actualFixedAnglePhaseOccupancy θ α):=by
  intro a b A
  obtain ⟨E,D⟩:=actual_principal_log_secant_dissipative θ
    (actual_fixed_angle_strip θ α S a) (actual_fixed_angle_strip θ α S b)
  have F:actualFixedAngleLogPoint α b-actualFixedAngleLogPoint α a=((b-a:ℝ):ℂ):=by
    unfold actualFixedAngleLogPoint
    push_cast
    ring
  rw [F] at E
  have V:=congrArg Complex.im E
  simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add] at V
  have L: (actualPrincipalSecantAverage θ (actualFixedAngleLogPoint α a) (actualFixedAngleLogPoint α b)).im*(b-a)<0:=
    mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr A)
  unfold actualFixedAnglePhaseOccupancy
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem actual_fixed_angle_phase_occupancy_tail(θ:Fin 4→ℝ)(α:ℝ)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)(S:actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint α 0))(t:ℝ):
    |actualFixedAnglePhaseOccupancy θ α t-(if 0<t then 1 else 0)|≤2*Real.exp (-|t|):=by
  let s:=actualFixedAngleLogPoint α t
  have E:s.re=t:=by simp [s,actualFixedAngleLogPoint,Complex.mul_re]
  have H:=actual_principal_matter_phase_radial_tail θ s Bal (actual_fixed_angle_strip θ α S t)
  unfold actualPrincipalRadialPhaseStep at H
  rw [E] at H
  have p:0<2*Real.pi:=by positivity
  have V:2*Real.pi*(actualFixedAnglePhaseOccupancy θ α t-(if 0<t then 1 else 0))=
      -((actualPrincipalLogEdge θ s).im-(if 0<t then -(2*Real.pi) else 0)):=by
    unfold actualFixedAnglePhaseOccupancy
    change 2*Real.pi*(-(actualPrincipalLogEdge θ s).im/(2*Real.pi)-_)=_
    split <;> field_simp [Real.pi_ne_zero] <;>ring
  have H':2*Real.pi*|actualFixedAnglePhaseOccupancy θ α t-(if 0<t then 1 else 0)|≤4*Real.pi*Real.exp (-|t|):=by
    rw [←abs_of_pos p,←abs_mul,V,abs_neg]
    exact H
  apply le_of_mul_le_mul_left _ p
  linarith [H']

def actualFixedAngleRadialPrimitive(θ:Fin 4→ℝ)(α q t:ℝ):ℝ:=
  ∫u in (0:ℝ)..t,actualFixedAnglePhaseOccupancy θ α u-q

theorem actual_fixed_angle_radial_primitive_deriv(θ:Fin 4→ℝ)(α q:ℝ)
    (S:actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint α 0))(t:ℝ):
    HasDerivAt (actualFixedAngleRadialPrimitive θ α q) (actualFixedAnglePhaseOccupancy θ α t-q) t:=by
  have C:Continuous (fun u:ℝ=>actualFixedAnglePhaseOccupancy θ α u-q):=
    (actual_fixed_angle_phase_occupancy_continuous θ α S).sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
    C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt

theorem actual_fixed_angle_radial_primitive_continuous(θ:Fin 4→ℝ)(α q:ℝ)
    (S:actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint α 0)):
    Continuous (actualFixedAngleRadialPrimitive θ α q):=
  continuous_iff_continuousAt.mpr fun t=>(actual_fixed_angle_radial_primitive_deriv θ α q S t).continuousAt

theorem actual_fixed_angle_phase_positive_tail_lower(θ:Fin 4→ℝ)(α:ℝ)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)(S:actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint α 0))
    {t:ℝ}(T:0≤t):
    1-2*Real.exp (-t)≤actualFixedAnglePhaseOccupancy θ α t:=by
  by_cases h:0<t
  · have E:=actual_fixed_angle_phase_occupancy_tail θ α Bal S t
    rw [if_pos h,abs_of_nonneg T] at E
    linarith [(abs_le.mp E).1]
  · have e:t=0:=by linarith
    rw [e,neg_zero,Real.exp_zero]
    linarith [(actual_fixed_angle_phase_occupancy_range θ α Bal S 0).1]

theorem actual_fixed_angle_phase_negative_tail_upper(θ:Fin 4→ℝ)(α:ℝ)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)(S:actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint α 0))
    {t:ℝ}(T:t≤0):
    actualFixedAnglePhaseOccupancy θ α t≤2*Real.exp t:=by
  have E:=actual_fixed_angle_phase_occupancy_tail θ α Bal S t
  rw [if_neg (not_lt_of_ge T),sub_zero,abs_of_nonpos T,neg_neg] at E
  exact (le_abs_self _).trans E

theorem actual_fixed_angle_radial_primitive_coercive(θ:Fin 4→ℝ)(α q:ℝ)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)(S:actualPrincipalEdgeStrip θ (actualFixedAngleLogPoint α 0))
    {ε:ℝ}(Q0:ε≤q)(Q1:ε≤1-q)(t:ℝ):
    ε*|t|-2≤actualFixedAngleRadialPrimitive θ α q t:=by
  have P0:actualFixedAngleRadialPrimitive θ α q 0=0:=by simp [actualFixedAngleRadialPrimitive]
  by_cases T:0≤t
  · let g(u:ℝ):ℝ:=actualFixedAngleRadialPrimitive θ α q u-ε*u+2-2*Real.exp (-u)
    have D(x:ℝ):HasDerivAt g (actualFixedAnglePhaseOccupancy θ α x-q-ε+2*Real.exp (-x)) x:=by
      have A:=(actual_fixed_angle_radial_primitive_deriv θ α q S x).sub ((hasDerivAt_id' x).const_mul ε)
      have E:=((Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id' x).neg)).const_mul 2
      convert (A.add_const 2).sub E using 1 <;> try (solve | ring)
      all_goals (funext u;unfold g;simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply] <;> ring)
    have C:Continuous g:=continuous_iff_continuousAt.mpr fun x=>(D x).continuousAt
    have M:MonotoneOn g (Ici 0):=by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) C.continuousOn
        (fun x _=>(D x).differentiableAt.differentiableWithinAt)
      intro x X
      have X':0≤x:=interior_subset X
      rw [(D x).deriv]
      linarith [actual_fixed_angle_phase_positive_tail_lower θ α Bal S X',Q1]
    have E:=M (show (0:ℝ)∈Ici 0 by simp) (show t∈Ici 0 from T) T
    unfold g at E
    rw [P0] at E
    rw [abs_of_nonneg T]
    simp only [mul_zero,sub_self,zero_add,neg_zero,Real.exp_zero,mul_one] at E
    linarith [Real.exp_pos (-t)]
  · have T':t≤0:=le_of_not_ge T
    let g(u:ℝ):ℝ:=actualFixedAngleRadialPrimitive θ α q u+ε*u+2-2*Real.exp u
    have D(x:ℝ):HasDerivAt g (actualFixedAnglePhaseOccupancy θ α x-q+ε-2*Real.exp x) x:=by
      have A:=(actual_fixed_angle_radial_primitive_deriv θ α q S x).add ((hasDerivAt_id' x).const_mul ε)
      have E:=(Real.hasDerivAt_exp x).const_mul 2
      convert (A.add_const 2).sub E using 1 <;> try (solve | ring)
      all_goals (funext u;unfold g;simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply] <;> ring)
    have C:Continuous g:=continuous_iff_continuousAt.mpr fun x=>(D x).continuousAt
    have M:AntitoneOn g (Iic 0):=by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _) C.continuousOn
        (fun x _=>(D x).differentiableAt.differentiableWithinAt)
      intro x X
      have X':x≤0:=interior_subset X
      rw [(D x).deriv]
      linarith [actual_fixed_angle_phase_negative_tail_upper θ α Bal S X',Q0]
    have E:=M (show t∈Iic 0 from T') (show (0:ℝ)∈Iic 0 by simp) T'
    unfold g at E
    rw [P0] at E
    rw [abs_of_nonpos T']
    simp only [mul_zero,add_zero,zero_add,Real.exp_zero,mul_one] at E
    linarith [Real.exp_pos t]

#print axioms actual_fixed_angle_phase_occupancy_strict_mono
#print axioms actual_fixed_angle_radial_primitive_coercive
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
