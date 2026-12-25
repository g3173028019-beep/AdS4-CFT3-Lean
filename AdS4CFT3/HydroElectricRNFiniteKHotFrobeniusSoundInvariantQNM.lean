import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusSoundQNM
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarNormalizableInvariants
/-!
# True longitudinal coupled invariant sound quasinormal mode
Each of the verified damped sound poles reconstructs into
an actual source-free coupled longitudinal metric and
electric gauge-invariant pair (not only decoupled masters).
The normal trace is nonzero. The explicitly vanishing
opposite-root field is a genuine solution of its ODE,
so there is no missing arbitrary mode input.
-/
noncomputable section
set_option maxHeartbeats 120000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotShearHydro Polar

lemma polar_zero_regular (a K c:ℝ) (s:ℂ):
    Regular a K c s (fun _=>0) (fun _=>0):=by
  refine ⟨continuousOn_const,continuousOn_const,?_⟩
  intro u U
  exact ⟨0,hasDerivAt_const u 0,hasDerivAt_const u 0,by simp⟩

theorem actual_hot_sound_invariant_QNM {a r:ℝ} (ha:0<a) (hot:a<3) (r0:0<r)
    (rh:r<soundAttenuation a) {ell:ℂ} (L:ell^2= -1/2) (LR:ell.re=0):
    ∀ᶠ ε:ℝ in 𝓝[>] 0,∃d∈ball (soundQNMCenter a) r,
      let K:=ε^2
      let s:=soundContinuedFrequency ε ell d
      s.re<0∧meromorphicOrderAt (soundContinuedPolar a K ha.le hot) s=(-1)∧
      ∃ψ ψd v vd:ℝ→ℂ,InvariantPair a K (rootP a K) (rootM a K) s ψ ψd v vd∧
      ψd 0-s*ψ 0+(3*(1+(a:ℂ))/(K:ℂ))*ψ 0+4/(K:ℂ)*v 0=0∧vd 0-s*v 0=0∧
      (ψ 0≠0∨v 0≠0):=by
  filter_upwards [actual_hot_sound_QNM ha hot r0 rh L LR,self_mem_nhdsWithin] with ε E EP
  obtain ⟨d,D,H,Z,F,M,O,I⟩:=E
  obtain ⟨Y,V,A,R,Y0,N⟩:=F
  let K:=ε^2
  let s:=soundContinuedFrequency ε ell d
  have K0:0<K:=sq_pos_of_pos (show 0<ε from EP)
  have B:=polar_zero_regular a K (rootM a K) s
  have R0:robin K (rootM a K) s (fun _=>0) (fun _=>0)=0:=by simp [robin]
  have C:=actual_source_free_invariants ha.le K0 A B R R0 (Or.inl N)
  exact ⟨d,D,H,O,_,_,_,_,C⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
