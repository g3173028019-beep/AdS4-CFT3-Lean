import AdS4CFT3.TwistedABJMExactMagneticLattice
/-! # All integer twist-preserving magnetic shifts reduce to three
microscopic response limits, including their odd lattice coset.
For the physical universal genus-three handle, the higher odd-genus
power and the original Ramond background response give the full
weighted orbital term. If the three basis response coefficients
are known, the entire integral magnetic-charge simplex follows.
This does not infer any of the three microscopic limits from the
continuum prediction; in particular the missing independently
split second doublet still needs its own microscopic tail proof. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.MagneticLattice
open Finset Complex Filter

def productWeights {N:ℕ}(W:Fin N→Fin N→Fin 4→ℂ)(a:Fin 4):ℂ:=∏i:Fin N,∏j:Fin N,W i j a
theorem productWeights_ne_zero {N:ℕ}(W:Fin N→Fin N→Fin 4→ℂ)(nw:∀i j a,W i j a≠0):
    ∀a,productWeights W a≠0:=fun a=>prod_ne_zero_iff.mpr (fun i _=>prod_ne_zero_iff.mpr (fun j _=>nw i j a))

theorem aggregate_actual_background_character {N:ℕ}(W:Fin N→Fin N→Fin 4→ℂ)(δ:FluxVector):
    (∏i:Fin N,∏j:Fin N,fluxResponse (W i j) δ)=fluxResponse (productWeights W) δ:=by
  unfold fluxResponse productWeights
  simp only [←Finset.prod_zpow]
  calc
    (∏i:Fin N,∏j:Fin N,∏a:Fin 4,W i j a^(-δ a))=
      ∏i:Fin N,∏a:Fin 4,∏j:Fin N,W i j a^(-δ a):=prod_congr rfl (fun i _=>Finset.prod_comm)
    _=_:=Finset.prod_comm

theorem actual_all_pair_magnetic_displacement {N:ℕ}
    (d:Fin N→Fin N→ℤ)(n δ:FluxVector)(A:Fin 4→ℂ)(v:Fin N→Fin N→ℂ)
    (R:∀i j a,1-Complex.exp (Complex.I*((chirality a:ℂ)*v i j+A a))≠0):
    (∏i:Fin N,∏j:Fin N,actualMatterFactor (d i j) (fun a=>n a+δ a) A (v i j))=
      (∏i:Fin N,∏j:Fin N,actualMatterFactor (d i j) n A (v i j))*
      fluxResponse (productWeights (fun i j=>physicalWeight A (v i j))) δ:=by
  have E(i j:Fin N):=actual_background_shift (d i j) n δ A (v i j) (R i j)
  simp only [E,prod_mul_distrib]
  rw [aggregate_actual_background_character]

def sizeScale (N:ℕ):ℝ:=(N:ℝ)*Real.sqrt N
def scaledLog (z:ℕ→ℂ)(N:ℕ):ℝ:=Real.log ‖z N‖/sizeScale N
def predictedLinear (μ:ℝ)(Δ:Fin 4→ℝ)(δ:FluxVector):ℝ:=
  -(μ/3)*(∑a:Fin 4,(δ a:ℝ)/Δ a)
def predictedUniversal (μ:ℝ)(Δ:Fin 4→ℝ):ℝ:=μ/3*(∑a:Fin 4,1/Δ a)

theorem predicted_twist_decomposition (μ:ℝ)(Δ:Fin 4→ℝ)(δ:FluxVector)(h:∑a,δ a=0):
    2*predictedLinear μ Δ δ=
      (baryonicCoord δ:ℝ)*predictedLinear μ Δ baryonic+
      (firstCoord δ:ℝ)*predictedLinear μ Δ firstSplit+
      (secondCoord δ:ℝ)*predictedLinear μ Δ secondSplit:=by
  have E(a:Fin 4):2*(δ a:ℝ)=
      (baryonicCoord δ:ℝ)*(baryonic a:ℝ)+(firstCoord δ:ℝ)*(firstSplit a:ℝ)+(secondCoord δ:ℝ)*(secondSplit a:ℝ):=by
    exact_mod_cast preserve_flux_constraint δ h a
  unfold predictedLinear
  calc
    _= -(μ/3)*(∑a:Fin 4,2*(δ a:ℝ)/Δ a):=by
      simp only [←Finset.mul_sum,mul_div_assoc];ring
    _=_:=by
      simp_rw [E,add_div]
      simp only [sum_add_distrib,mul_div_assoc,←Finset.mul_sum];ring

theorem exact_finite_scaled_flux_lattice (W:ℕ→Fin 4→ℂ)(nw:∀N a,W N a≠0)(δ:FluxVector)(h:∑a,δ a=0)(N:ℕ):
    scaledLog (fun N=>fluxResponse (W N) δ) N=
      ((baryonicCoord δ:ℝ)*scaledLog (fun N=>fluxResponse (W N) baryonic) N+
        (firstCoord δ:ℝ)*scaledLog (fun N=>fluxResponse (W N) firstSplit) N+
        (secondCoord δ:ℝ)*scaledLog (fun N=>fluxResponse (W N) secondSplit) N)/2:=by
  have E:=twist_lattice_log_response (W N) (nw N) δ h
  unfold scaledLog;linear_combination ((sizeScale N)⁻¹/2)*E

theorem general_relative_magnetic_limit (W:ℕ→Fin 4→ℂ)(nw:∀N a,W N a≠0)
    (μ:ℝ)(Δ:Fin 4→ℝ)
    (HB:Tendsto (scaledLog (fun N=>fluxResponse (W N) baryonic)) atTop (𝓝 (predictedLinear μ Δ baryonic)))
    (HA:Tendsto (scaledLog (fun N=>fluxResponse (W N) firstSplit)) atTop (𝓝 (predictedLinear μ Δ firstSplit)))
    (HC:Tendsto (scaledLog (fun N=>fluxResponse (W N) secondSplit)) atTop (𝓝 (predictedLinear μ Δ secondSplit)))
    (δ:FluxVector)(h:∑a,δ a=0):
    Tendsto (scaledLog (fun N=>fluxResponse (W N) δ)) atTop (𝓝 (predictedLinear μ Δ δ)):=by
  have T:=(((HB.const_mul (baryonicCoord δ:ℝ)).add (HA.const_mul (firstCoord δ:ℝ))).add
      (HC.const_mul (secondCoord δ:ℝ))).div_const 2
  have eq:((baryonicCoord δ:ℝ)*predictedLinear μ Δ baryonic+
      (firstCoord δ:ℝ)*predictedLinear μ Δ firstSplit+(secondCoord δ:ℝ)*predictedLinear μ Δ secondSplit)/2=
      predictedLinear μ Δ δ:=by linear_combination -(predicted_twist_decomposition μ Δ δ h)/2
  rw [eq] at T
  exact T.congr (fun N=>(exact_finite_scaled_flux_lattice W nw δ h N).symm)

def absoluteOddGenusTerm (p:ℕ)(base:ℕ→ℂ)(W:ℕ→Fin 4→ℂ)(n:FluxVector)(N:ℕ):ℂ:=
  (base N)^p*fluxResponse (W N) (fun a=>n a+(p:ℤ))

theorem odd_genus_shift_balanced (p:ℕ)(n:FluxVector)(h:∑a,n a= -(4*(p:ℤ))):
    (∑a:Fin 4,(n a+(p:ℤ)))=0:=by
  rw [sum_add_distrib,h];simp

theorem predicted_absolute_flux (μ:ℝ)(Δ:Fin 4→ℝ)(p:ℕ)(n:FluxVector):
    (p:ℝ)*predictedUniversal μ Δ+predictedLinear μ Δ (fun a=>n a+(p:ℤ))=predictedLinear μ Δ n:=by
  unfold predictedLinear predictedUniversal
  simp only [Int.cast_add,Int.cast_natCast,add_div,sum_add_distrib]
  have E:(∑a:Fin 4,(p:ℝ)/Δ a)=(p:ℝ)*(∑a:Fin 4,1/Δ a):=by simp only [Finset.mul_sum,mul_one_div]
  rw [E];ring

theorem exact_absolute_odd_genus_log (p:ℕ)(base:ℕ→ℂ)(nb:∀N,base N≠0)(W:ℕ→Fin 4→ℂ)(nw:∀N a,W N a≠0)
    (n:FluxVector)(N:ℕ):
    scaledLog (absoluteOddGenusTerm p base W n) N=
      (p:ℝ)*scaledLog base N+scaledLog (fun N=>fluxResponse (W N) (fun a=>n a+(p:ℤ))) N:=by
  unfold scaledLog absoluteOddGenusTerm
  rw [norm_mul,norm_pow,Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr (nb N)))
    (norm_ne_zero_iff.mpr (fluxResponse_ne_zero _ (nw N) _)),Real.log_pow,add_div,mul_div_assoc]

theorem all_integer_fluxes_odd_genus_coefficient (p:ℕ)(base:ℕ→ℂ)(nb:∀N,base N≠0)
    (W:ℕ→Fin 4→ℂ)(nw:∀N a,W N a≠0)(μ:ℝ)(Δ:Fin 4→ℝ)(n:FluxVector)
    (h:∑a,n a= -(4*(p:ℤ)))
    (H0:Tendsto (scaledLog base) atTop (𝓝 (predictedUniversal μ Δ)))
    (HB:Tendsto (scaledLog (fun N=>fluxResponse (W N) baryonic)) atTop (𝓝 (predictedLinear μ Δ baryonic)))
    (HA:Tendsto (scaledLog (fun N=>fluxResponse (W N) firstSplit)) atTop (𝓝 (predictedLinear μ Δ firstSplit)))
    (HC:Tendsto (scaledLog (fun N=>fluxResponse (W N) secondSplit)) atTop (𝓝 (predictedLinear μ Δ secondSplit))):
    Tendsto (scaledLog (absoluteOddGenusTerm p base W n)) atTop (𝓝 (predictedLinear μ Δ n)):=by
  have T:=(H0.const_mul (p:ℝ)).add (general_relative_magnetic_limit W nw μ Δ HB HA HC (fun a=>n a+(p:ℤ)) (odd_genus_shift_balanced p n h))
  rw [predicted_absolute_flux] at T
  exact T.congr (fun N=>(exact_absolute_odd_genus_log p base nb W nw n N).symm)

#print axioms actual_all_pair_magnetic_displacement
#print axioms all_integer_fluxes_odd_genus_coefficient
end AdS4CFT3.Twisted.CyclicSector.MagneticLattice

