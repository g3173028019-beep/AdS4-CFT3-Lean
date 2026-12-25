import AdS4CFT3.TwistedABJMFiniteResonanceTransversality
/-! # Every positive chemical point admits arbitrarily close finite-rank safe angles
At τ=1 the finite-box resonance equation quantizes k times a signed
linear chemical moment to an integer. Along the explicit
zero-sum transverse tangent, a wall through the initial point is
left immediately at every sufficiently small nonzero perturbation.
Walls not through that point stay avoided by continuity. Since
there are finitely many actual finite-rank labels, all are avoided
simultaneously. The nonresonant set is therefore relatively dense
in the open physical principal chamber, in addition to open. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}

theorem finite_label_eventually_avoided (θ:Angles)(hk:0<k)(r:FiniteResonanceLabel N):
    ∀ᶠt:ℝ in 𝓝[≠] 0,
      (exponentValue (phaseFugacity (θ+t•escapeAngleTangent N)) r.val.2.val)^k≠1:=by
  let v:=escapeAngleTangent N
  let e:=r.val.2.val
  let slope:=signedAngleMoment v e
  have slopeNZ:slope≠0:=finite_wall_tangent_nonzero r
  by_cases H:(exponentValue (phaseFugacity θ) e)^k=1
  · obtain ⟨w₀,H₀⟩:=phase_resonance_integer_moment θ e k H
    have C:ContinuousAt (fun t:ℝ=>(k:ℝ)*t*slope) 0:=by fun_prop
    have T:Tendsto (fun t:ℝ=>(k:ℝ)*t*slope) (𝓝 0) (𝓝 0):=by simpa using C.tendsto
    have small₀:∀ᶠt:ℝ in 𝓝 0,|(k:ℝ)*t*slope|<1:=by
      have E:=T.eventually (Metric.ball_mem_nhds 0 (by norm_num:0<(1:ℝ)))
      exact E.mono (fun t h=>by simpa [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using h)
    have small:∀ᶠt:ℝ in 𝓝[≠] 0,|(k:ℝ)*t*slope|<1:=small₀.filter_mono nhdsWithin_le_nhds
    have nonzero:∀ᶠt:ℝ in 𝓝[≠] 0,t≠0:=self_mem_nhdsWithin
    filter_upwards [small,nonzero] with t ht tn
    intro R
    obtain ⟨w,Hw⟩:=phase_resonance_integer_moment (θ+t•v) e k R
    rw [signed_moment_linear_perturbation] at Hw
    have E:(k:ℝ)*t*slope=((w-w₀:ℤ):ℝ):=by
      unfold slope
      push_cast
      linear_combination Hw-H₀
    rw [E] at ht
    have A:|(w-w₀:ℤ)|<1:=by exact_mod_cast ht
    have Z:w-w₀=0:=by have L:=abs_lt.mp A;omega
    rw [Z,Int.cast_zero] at E
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hk.ne') tn) slopeNZ E
  · have C:Continuous (fun t:ℝ=>θ+t•v):=by fun_prop
    have E:Continuous (fun θ:Angles=>(exponentValue (phaseFugacity θ) e)^k):=by
      simpa only [one_pow,one_mul] using finite_label_phase_continuous k (1:ℂ) r
    have D:ContinuousAt (fun t:ℝ=>(exponentValue (phaseFugacity (θ+t•v)) e)^k) 0:=
      E.continuousAt.comp C.continuousAt
    have Q:∀ᶠt:ℝ in 𝓝 0,(exponentValue (phaseFugacity (θ+t•v)) e)^k≠1:=
      D.eventually_ne (by simpa [e,v] using H)
    exact Q.filter_mono nhdsWithin_le_nhds

theorem all_finite_labels_eventually_avoided (θ:Angles)(hk:0<k)(N:ℕ):
    ∀ᶠt:ℝ in 𝓝[≠] 0,¬boundedDegreeResonance (phaseFugacity (θ+t•escapeAngleTangent N)) 1 k N:=by
  have H:∀ᶠt:ℝ in 𝓝[≠] 0,∀r:FiniteResonanceLabel N,
      (exponentValue (phaseFugacity (θ+t•escapeAngleTangent N)) r.val.2.val)^k≠1:=
    eventually_all.mpr (fun r=>finite_label_eventually_avoided θ hk r)
  filter_upwards [H] with t E
  intro R
  obtain ⟨r,Q⟩:=(bounded_resonance_finite_labels _ _ _ _).mp R
  rw [one_pow,one_mul] at Q
  exact E r Q

theorem principal_angle_perturbation_eventually_principal {θ:Angles}(P:principalAngles θ)(N:ℕ):
    ∀ᶠt:ℝ in 𝓝[≠] 0,principalAngles (θ+t•escapeAngleTangent N):=by
  let v:=escapeAngleTangent N
  have pos:∀ᶠt:ℝ in 𝓝 0,∀a:Fin 4,0<(θ+t•v) a:=by
    apply eventually_all.mpr
    intro a
    have C:ContinuousAt (fun t:ℝ=>(θ+t•v) a) 0:=by fun_prop
    have T:Tendsto (fun t:ℝ=>(θ+t•v) a) (𝓝 0) (𝓝 (θ a)):=by simpa using C.tendsto
    exact T.eventually (Ioi_mem_nhds (P.1 a))
  have sum(t:ℝ):∑a:Fin 4,(θ+t•v) a=1:=by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum,P.2]
    rw [escape_angle_tangent_sum];ring
  exact (pos.filter_mono nhdsWithin_le_nhds).mono (fun t H=>⟨H,sum t⟩)

theorem every_principal_point_has_nearby_finite_nonresonance {θ:Angles}(P:principalAngles θ)
    (hk:0<k)(N:ℕ){ε:ℝ}(ep:0<ε):
    ∃θ':Angles,principalAngles θ'∧‖θ'-θ‖<ε∧
      ¬boundedDegreeResonance (phaseFugacity θ') 1 k N:=by
  have C:ContinuousAt (fun t:ℝ=>θ+t•escapeAngleTangent N) 0:=by fun_prop
  have T:Tendsto (fun t:ℝ=>θ+t•escapeAngleTangent N) (𝓝 0) (𝓝 θ):=by simpa using C.tendsto
  have close₀:∀ᶠt:ℝ in 𝓝 0,‖θ+t•escapeAngleTangent N-θ‖<ε:=by
    have E:=T.eventually (Metric.ball_mem_nhds θ ep)
    exact E.mono (fun t h=>by simpa only [Metric.mem_ball,dist_eq_norm] using h)
  have close:=close₀.filter_mono (nhdsWithin_le_nhds (s:={0}ᶜ))
  have all:∀ᶠt:ℝ in 𝓝[≠] 0,principalAngles (θ+t•escapeAngleTangent N)∧
      ‖θ+t•escapeAngleTangent N-θ‖<ε∧
      ¬boundedDegreeResonance (phaseFugacity (θ+t•escapeAngleTangent N)) 1 k N:=
    (principal_angle_perturbation_eventually_principal P N).and
      (close.and (all_finite_labels_eventually_avoided θ hk N))
  obtain ⟨t,H⟩:=all.exists
  exact ⟨θ+t•escapeAngleTangent N,H⟩

#print axioms every_principal_point_has_nearby_finite_nonresonance
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
