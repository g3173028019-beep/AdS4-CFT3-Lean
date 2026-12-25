import AdS4CFT3.TwistedABJMExactMagneticLattice
/-! # Magnetic parity at reciprocal compact fugacities
A reciprocal pair of genuine Ramond half-fugacity factors has
opposite weight, up to the fixed lift sign. Thus any integral
twist-preserving magnetic displacement collapses on a paired
flavor chart to one winding-independent sign and one integer
power of a ratio of purely imaginary weights. If that exponent
is even, its real sign is strictly positive. This removes an
additional potential phase cancellation for that sublattice of
magnetic charges, while making no assertion for odd exponents. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.MagneticLattice
open Finset Complex

def halfRamond(z:ℂ):ℂ:=z/(1-z^2)
theorem halfRamond_ne_zero {z:ℂ}(nz:z≠0)(R:1-z^2≠0):halfRamond z≠0:=
    div_ne_zero nz R
theorem halfRamond_neg (z:ℂ):halfRamond (-z)= -halfRamond z:=by simp [halfRamond,neg_div]
theorem halfRamond_inverse {z:ℂ}(nz:z≠0)(R:1-z^2≠0):halfRamond z⁻¹= -halfRamond z:=by
  have E:1-(z⁻¹)^2≠0:=by
    intro e;apply R
    have Q:=congrArg (fun w:ℂ=>w*z^2) e;field_simp [nz] at Q;linear_combination -Q
  have E':1-(z⁻¹)^2= -(1-z^2)/z^2:=by field_simp [nz];ring
  unfold halfRamond;rw [E'];field_simp [nz,R] <;>ring

theorem halfRamond_compact_imaginary {z:ℂ}(H:‖z‖=1)(R:1-z^2≠0):
    conj (halfRamond z)= -halfRamond z:=by
  have nz:z≠0:=by intro e;rw [e,norm_zero] at H;exact zero_ne_one H
  simp only [halfRamond,map_div₀,map_sub,map_one,map_pow,←Complex.inv_eq_conj H]
  exact halfRamond_inverse nz R

theorem halfRamond_ratio_real {u v:ℂ}(U:‖u‖=1)(V:‖v‖=1)(RU:1-u^2≠0)(RV:1-v^2≠0):
    ((halfRamond v/halfRamond u).re:ℂ)=halfRamond v/halfRamond u:=by
  apply Complex.conj_eq_iff_re.mp
  rw [map_div₀,halfRamond_compact_imaginary U RU,halfRamond_compact_imaginary V RV,neg_div_neg_eq]

def pairedRamondWeights (w₁ w₂ ε₁ ε₂:ℂ):Fin 4→ℂ:=![w₁,w₂,ε₁*w₁,ε₂*w₂]
def pairedMagneticExponent (δ:FluxVector):ℤ:=δ 0+δ 2
def pairedLiftPhase (δ:FluxVector)(ε₁ ε₂:ℂ):ℂ:=ε₁^(-δ 2)*ε₂^(-δ 3)

theorem paired_flux_exact_reduction {w₁ w₂ ε₁ ε₂:ℂ}
    (n₁:w₁≠0)(n₂:w₂≠0)(δ:FluxVector)(H:∑a,δ a=0):
    fluxResponse (pairedRamondWeights w₁ w₂ ε₁ ε₂) δ=
      pairedLiftPhase δ ε₁ ε₂*(w₂/w₁)^(pairedMagneticExponent δ):=by
  rw [Fin.sum_univ_four] at H
  have E₁: -δ 0+ -δ 2= -(δ 0+δ 2):=by ring
  have E₂: -δ 1+ -δ 3=δ 0+δ 2:=by omega
  unfold fluxResponse pairedLiftPhase pairedMagneticExponent
  rw [Fin.prod_univ_four]
  change w₁^(-δ 0)*w₂^(-δ 1)*(ε₁*w₁)^(-δ 2)*(ε₂*w₂)^(-δ 3)=_
  rw [mul_zpow,mul_zpow,div_zpow]
  calc
    _=(ε₁^(-δ 2)*ε₂^(-δ 3))*(w₂^(-δ 1)*w₂^(-δ 3))*(w₁^(-δ 0)*w₁^(-δ 2)):=by ring
    _=_:=by rw [←zpow_add₀ n₂,←zpow_add₀ n₁,E₁,E₂,zpow_neg w₁ (δ 0+δ 2),div_eq_mul_inv];ring

theorem paired_halfRamond_lift_identity {u v:ℂ}(nu:u≠0)(nv:v≠0)(Ru:1-u^2≠0)(Rv:1-v^2≠0)
    (e₁ e₂:Fin 2):
    let W:=![halfRamond u,halfRamond v,
      halfRamond ((-1:ℂ)^e₁.val*u⁻¹),halfRamond ((-1:ℂ)^e₂.val*v⁻¹)]
    W=pairedRamondWeights (halfRamond u) (halfRamond v) (-((-1:ℂ)^e₁.val)) (-((-1:ℂ)^e₂.val)):=by
  funext a;fin_cases a
  · rfl
  · rfl
  · fin_cases e₁ <;>simp [pairedRamondWeights,halfRamond_inverse nu Ru,halfRamond_neg]
  · fin_cases e₂ <;>simp [pairedRamondWeights,halfRamond_inverse nv Rv,halfRamond_neg]

theorem even_magnetic_pair_factor_has_fixed_phase {u v:ℂ}
    (U:‖u‖=1)(V:‖v‖=1)(RU:1-u^2≠0)(RV:1-v^2≠0)
    (δ:FluxVector)(H:∑a,δ a=0)(even:Even (pairedMagneticExponent δ))(ε₁ ε₂:ℂ):
    ∃r:ℝ,0<r ∧ fluxResponse (pairedRamondWeights (halfRamond u) (halfRamond v) ε₁ ε₂) δ=
      pairedLiftPhase δ ε₁ ε₂*(r:ℂ):=by
  have nu:u≠0:=by intro e;rw [e,norm_zero] at U;exact zero_ne_one U
  have nv:v≠0:=by intro e;rw [e,norm_zero] at V;exact zero_ne_one V
  have nz:halfRamond v/halfRamond u≠0:=div_ne_zero (halfRamond_ne_zero nv RV) (halfRamond_ne_zero nu RU)
  let q:ℝ:=(halfRamond v/halfRamond u).re
  have qeq:(q:ℂ)=halfRamond v/halfRamond u:=halfRamond_ratio_real U V RU RV
  have nq:q≠0:=by intro e;apply nz;rw [←qeq,e,Complex.ofReal_zero]
  obtain ⟨m,em⟩:=even
  have pos:0<q^(pairedMagneticExponent δ):=by
    rw [em,zpow_add₀ nq];exact mul_self_pos.mpr (zpow_ne_zero _ nq)
  refine ⟨q^(pairedMagneticExponent δ),pos,?_⟩
  rw [paired_flux_exact_reduction (halfRamond_ne_zero nu RU) (halfRamond_ne_zero nv RV) δ H,←qeq,Complex.ofReal_zpow]

#print axioms paired_flux_exact_reduction
#print axioms even_magnetic_pair_factor_has_fixed_phase
end AdS4CFT3.Twisted.CyclicSector.MagneticLattice

