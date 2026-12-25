import AdS4CFT3.TwistedABJMRankOneExteriorFullUpperPole
import AdS4CFT3.TwistedABJMRankOneUniversalNeutralWilsonEndpointPrincipalFixture
/-! # Actual divergent complete signed index at a physical exterior pole

The genuine complete normalized exterior index has nonzero
limit at a singleton upper-chiral resonance. Since the
vanishing qth-power factor tends to zero, the norm of the
actual complete signed original index diverges on the
punctured neighborhood. A concrete example remains inside
the true central principal physical chemical chamber:
(1/8,1/4,1/4,3/8), k=7, r₀=-i, τ₀=-i, p=1, m=1+q,
upper winding 3. Every other rotated ratio is regular.
This is an exterior Wilson divergence, while the omitted
root at the chiral divisor itself is not included in the
physical finite active sum. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Polynomial
variable {N k:ℕ}{Y H:Flavors}

theorem nonzero_normalization_forces_norm_divergence {α:Type*}{l:Filter α}{f g:α→ℂ}{c:ℂ}
    (G:Tendsto g l (𝓝 0))(F:Tendsto (fun a=>g a*f a) l (𝓝 c))(nc:c≠0):
    Tendsto (fun a=>‖f a‖) l atTop:=by
  apply tendsto_atTop.2
  intro b
  let a:=max b 1
  have ap:0<a:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have cp:0<‖c‖:=norm_pos_iff.mpr nc
  have E:∀ᶠx in l,‖g x‖<‖c‖/(2*a):=by
    have T:Tendsto (fun x=>‖g x‖) l (𝓝 0):=by simpa using G.norm
    exact T.eventually_lt_const (div_pos cp (by positivity))
  have D:∀ᶠx in l,‖c‖/2<‖g x*f x‖:=F.norm.eventually_const_lt (by linarith)
  filter_upwards [E,D] with x E D
  by_contra! H
  have H':‖f x‖≤a:=H.le.trans (le_max_left _ _)
  have T:‖g x‖*‖f x‖≤‖g x‖*a:=mul_le_mul_of_nonneg_left H' (norm_nonneg _)
  have U:‖g x‖*a<‖c‖/2:=by apply (lt_div_iff₀ ap).mp; convert E using 1 <;>ring
  rw [norm_mul] at D
  exact (not_lt_of_ge (T.trans U.le)) D

theorem rank_one_upper_exterior_actual_full_pole_diverges {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(p q:ℕ)(hq:0<q)
    (D:∑i:J,d i=(k:ℤ)*((p:ℤ)+(q:ℤ)))
    {r₀:ℂ}(nr:r₀≠0)(h:Y 2*r₀=1)(NU:1-Y 3*r₀≠0)(NL:rankOneLowerLaurentDoublet Y r₀≠0)
    (R:∀w:↥(nthRootsFinset k (1:ℂ)),w.val≠1→ regular Y (w.val*r₀)):
    Tendsto (fun r:ℂ=>‖actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
        ny B H (actualOrbitalMultiTrace (k:=k) (τ:=rankOneRatioTopologicalParam k r) upper d)‖)
      (𝓝[≠]r₀) atTop:=by
  apply nonzero_normalization_forces_norm_divergence (g:=fun r=>(1-Y 2*r)^q) (c:=(k:ℂ)*rankOneUpperExteriorPoleNormalized k Y p q (rankOneMultitraceUpperWinding upper d) r₀)
  · have C:ContinuousAt (fun r:ℂ=>(1-Y 2*r)^q) r₀:=by fun_prop
    have E:(1-Y 2*r₀)^q=0:=by rw [h,sub_self,zero_pow hq.ne']
    have T:=C.tendsto.mono_left (show 𝓝[≠]r₀≤𝓝 r₀ from nhdsWithin_le_nhds)
    simpa only [E] using T
  · exact rank_one_upper_exterior_actual_full_pole_limit upper d hk ny B L p q hq D nr h NU NL R
  · exact rank_one_upper_exterior_actual_full_pole_coefficient_nonzero hk ny nr NU NL p q _

theorem endpoint_principal_base_rotation_topological:
    rankOneRatioTopologicalParam 7 (-I)=-I:=by
  unfold rankOneRatioTopologicalParam
  rw [show (7:ℕ)=2*3+1 by decide,pow_succ,pow_mul,neg_sq,Complex.I_sq]
  norm_num

theorem endpoint_principal_upper_factor_zero:
    endpointPrincipalY 2*(-I)=1:=by rw [endpoint_principal_Y2,mul_neg,Complex.I_mul_I,neg_neg]

theorem endpoint_principal_other_upper_factor_nonzero:
    1-endpointPrincipalY 3*(-I)≠0:=by
  intro E
  have Z:endpointPrincipalY 3*(-I)=1:=(sub_eq_zero.mp E).symm
  have A:=congrArg (fun z:ℂ=>z^4) Z
  rw [mul_pow,endpoint_principal_Y3_fourth,show (-I)^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,neg_sq,Complex.I_sq];norm_num] at A
  norm_num at A

theorem endpoint_principal_other_rotations_regular
    (w:↥(nthRootsFinset 7 (1:ℂ)))(ne:w.val≠1):regular endpointPrincipalY (w.val*(-I)):=by
  rw [rank_one_regular_iff_not_forbidden (phaseFugacity_nonzero _)]
  intro E
  have F:w.val*(-I)∈rankOneForbiddenActiveRatioCandidates 7 (-I) endpointPrincipalY:=by
    apply mem_filter.mpr
    refine ⟨E,?_⟩
    rw [mul_pow,(mem_nthRootsFinset (by decide:0<7) _).mp w.property,one_mul]
    simpa only [endpoint_principal_Y2,endpoint_principal_I_inv] using endpoint_principal_upper2_res
  rw [endpoint_principal_only_forbidden_candidate,mem_singleton] at F
  exact ne (mul_right_cancel₀ (neg_ne_zero.mpr I_ne_zero) (F.trans (one_mul _).symm))

def endpointPrincipalExteriorWilsonWinding(q:ℕ):Fin 2→ℤ:=![7*(1+(q:ℤ))-3,3]

theorem endpoint_principal_exterior_winding_total(q:ℕ):
    ∑i:Fin 2,endpointPrincipalExteriorWilsonWinding q i=(7:ℤ)*(1+(q:ℤ)):=by
  simp [endpointPrincipalExteriorWilsonWinding,Fin.sum_univ_two]

theorem endpoint_principal_exterior_full_signed_divergence {q:ℕ}(hq:0<q):
    Tendsto (fun r:ℂ=>‖actualAllGenusInsertedIndex (N:=1) (2*1+1) (rankOneUniversalOddFlux 1) (rank_one_universal_odd_flux_balanced 1)
      (phaseFugacity_nonzero rankOneNeutralEndpointPrincipalAngles) (phaseFugacity_balanced rank_one_neutral_endpoint_principal)
      (principalHalfFugacity rankOneNeutralEndpointPrincipalAngles)
      (actualOrbitalMultiTrace (k:=7) (τ:=rankOneRatioTopologicalParam 7 r)
        endpointPrincipalWilsonUpper (endpointPrincipalExteriorWilsonWinding q))‖)
      (𝓝[≠](-I)) atTop:=
  rank_one_upper_exterior_actual_full_pole_diverges endpointPrincipalWilsonUpper (endpointPrincipalExteriorWilsonWinding q)
    (by decide) (phaseFugacity_nonzero _) (phaseFugacity_balanced rank_one_neutral_endpoint_principal)
    (principal_half_fugacity_valid rank_one_neutral_endpoint_principal) 1 q hq
    (endpoint_principal_exterior_winding_total q) (neg_ne_zero.mpr I_ne_zero) endpoint_principal_upper_factor_zero
    endpoint_principal_other_upper_factor_nonzero endpoint_principal_lower_doublet_nonzero endpoint_principal_other_rotations_regular

#print axioms rank_one_upper_exterior_actual_full_pole_diverges
#print axioms endpoint_principal_exterior_full_signed_divergence
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
