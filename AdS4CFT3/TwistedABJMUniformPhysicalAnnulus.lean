import AdS4CFT3.TwistedABJMPairedRadialLocalBound
import AdS4CFT3.TwistedABJMZeroEscapeCompactness
/-! # All nearby regular Bethe vacua are confined to one compact annulus
Off the discrete resonance locus there is a rank-dependent normal
mass neighborhood on which *every* root of *every* original regular
Bethe vacuum has modulus bounded above and bounded away from zero.
Thus noncontinuing vacua, in this regime, must approach finite
singular divisor or Weyl-collision configurations; no local
compactness or radius hypothesis is needed in the statement. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Filter Complex
variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]

theorem uniform_local_no_zero_holonomy (k:ℕ)(hk:0<k){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)
    (NR:∀m:ℕ,0<m→m≤Fintype.card J→∀q:ℤ,τ^m*b^(k*m)*(a/b)^(q*(k:ℤ))≠1):
    ∃ε M:ℝ,0<ε ∧ 0<M ∧
      ∀(t:ℂ)(x y:J→ℂ),‖t‖<ε→solutions k τ (pairedMass a b t) x y→
        configurationRegular (pairedMass a b t) x y→inverseRadius x y≤M:=by
  by_contra! bad
  have choose_sequence(n:ℕ):∃t:ℂ,∃x y:J→ℂ,‖t‖<1/((n:ℝ)+1) ∧
      solutions k τ (pairedMass a b t) x y ∧ configurationRegular (pairedMass a b t) x y ∧
      (n:ℝ)+1 < inverseRadius x y:=by
    exact bad (1/((n:ℝ)+1)) ((n:ℝ)+1) (by positivity) (by positivity)
  choose t x y hmass hs hr hnorm using choose_sequence
  have ht:Tendsto t atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>(hmass n).le) (tendsto_one_div_add_atTop_nhds_zero_nat)
  have H0:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have H:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop_mono (fun n=>le_add_of_nonneg_right (by norm_num)) H0
  exact mirror_bounded_sequence_excludes_zero k hk na nb nt NR t x y ht hs hr
    (tendsto_atTop_mono (fun n=>(hnorm n).le) H)

theorem common_bounded_original_radii (k:ℕ)(hk:0<k){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)
    (NR:∀m:ℕ,0<m→m≤Fintype.card J→∀q:ℤ,τ^m*b^(k*m)*(a/b)^(q*(k:ℤ))≠1):
    ∃ε M:ℝ,0<ε ∧ 0<M ∧
      ∀(t:ℂ)(x y:J→ℂ),‖t‖<ε→solutions k τ (pairedMass a b t) x y→
        configurationRegular (pairedMass a b t) x y→
        cartanRadius x y≤M ∧ inverseRadius x y≤M:=by
  obtain ⟨e₁,M₁,p₁,q₁,A⟩:=uniform_local_no_infinite_holonomy k hk na nb nt NR
  obtain ⟨e₂,M₂,p₂,q₂,B⟩:=uniform_local_no_zero_holonomy k hk na nb nt NR
  refine ⟨min e₁ e₂,max M₁ M₂,lt_min p₁ p₂,q₁.trans_le (le_max_left _ _),?_⟩
  intro t x y h S R
  exact ⟨(A t x y (h.trans_le (min_le_left _ _)) S R).trans (le_max_left _ _),
    (B t x y (h.trans_le (min_le_right _ _)) S R).trans (le_max_right _ _)⟩

theorem bound_on_every_physical_cartesian_coordinate (x y:J→ℂ)(M:ℝ)(p:0<M)
    (nx:∀i,x i≠0)(ny:∀j,y j≠0)(A:cartanRadius x y≤M)(B:inverseRadius x y≤M):
    (∀i,M⁻¹≤‖x i‖ ∧ ‖x i‖≤M)∧(∀j,M⁻¹≤‖y j‖ ∧ ‖y j‖≤M):=by
  constructor
  · intro i
    have H:‖(x i)⁻¹‖≤M:=(norm_le_pi_norm (wholeSpectrum (fun i=>(x i)⁻¹) (fun j=>(y j)⁻¹)) (.inl i)).trans B
    rw [norm_inv] at H
    refine ⟨?_,(norm_le_pi_norm (wholeSpectrum x y) (.inl i)).trans A⟩
    exact (inv_le_inv₀ p (inv_pos.mpr (norm_pos_iff.mpr (nx i)))).mpr H |>.trans_eq (inv_inv _)
  · intro j
    have H:‖(y j)⁻¹‖≤M:=(norm_le_pi_norm (wholeSpectrum (fun i=>(x i)⁻¹) (fun j=>(y j)⁻¹)) (.inr j)).trans B
    rw [norm_inv] at H
    refine ⟨?_,(norm_le_pi_norm (wholeSpectrum x y) (.inr j)).trans A⟩
    exact (inv_le_inv₀ p (inv_pos.mpr (norm_pos_iff.mpr (ny j)))).mpr H |>.trans_eq (inv_inv _)

theorem actual_all_regular_vacua_in_one_annulus (k:ℕ)(hk:0<k){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)
    (NR:∀m:ℕ,0<m→m≤Fintype.card J→∀q:ℤ,τ^m*b^(k*m)*(a/b)^(q*(k:ℤ))≠1):
    ∃ε M:ℝ,0<ε ∧ 0<M ∧
      ∀(t:ℂ)(x y:J→ℂ),‖t‖<ε→solutions k τ (pairedMass a b t) x y→
        configurationRegular (pairedMass a b t) x y→
        (∀i,M⁻¹≤‖x i‖ ∧ ‖x i‖≤M) ∧ (∀j,M⁻¹≤‖y j‖ ∧ ‖y j‖≤M):=by
  obtain ⟨ε,M,e,m,H⟩:=common_bounded_original_radii k hk na nb nt NR
  refine ⟨ε,M,e,m,?_⟩
  intro t x y ht S R
  exact bound_on_every_physical_cartesian_coordinate x y M m R.1 R.2.1
    (H t x y ht S R).1 (H t x y ht S R).2

#print axioms actual_all_regular_vacua_in_one_annulus
end AdS4CFT3.Twisted.CyclicSector.Star

