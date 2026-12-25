import AdS4CFT3.TwistedABJMGeneralMagneticCoefficientReduction
/-! # All genera and integral twists: eliminate fictitious half fluxes
In the standard localized genus-g term the gauge/Hessian factor
has power g−1 and each Ramond weight has exponent 1−g−nₐ.
Instead of inserting a half-integral universal twist when g is
even, square the original orbital term. Its exact square is a
signed integer power of the actual universal genus-three term
with an integral balanced magnetic character. The earlier three
physical response limits then imply the coefficient for *every*
nonnegative genus, including sphere inverses, without choosing
fractional powers or losing phase information in the finite identity.
The coefficient is orbital; the full complex sum still needs
an independent competition and phase argument. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.MagneticLattice
open Finset Complex Filter

def genusLocalizedTerm (g:ℕ)(n:FluxVector)(G:ℂ)(W:Fin 4→ℂ):ℂ:=
    G^((g:ℤ)-1)*(∏a:Fin 4,(W a)^(1-(g:ℤ)-n a))
def universalThree (G:ℂ)(W:Fin 4→ℂ):ℂ:=genusLocalizedTerm 3 (fun _=>-1) G W
def doubledGenusDisplacement (g:ℕ)(n:FluxVector):FluxVector:=fun a=>2*n a+(g:ℤ)-1

theorem balanced_doubled_genus_charge (g:ℕ)(n:FluxVector)(H:∑a,n a=2*(1-(g:ℤ))):
    ∑a,doubledGenusDisplacement g n a=0:=by
  unfold doubledGenusDisplacement
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,H]
  simp;ring

theorem localized_genus_term_nonzero (g:ℕ)(n:FluxVector)(G:ℂ)(W:Fin 4→ℂ)
    (ng:G≠0)(nw:∀a,W a≠0):genusLocalizedTerm g n G W≠0:=
  mul_ne_zero (zpow_ne_zero _ ng) (prod_ne_zero_iff.mpr (fun a _=>zpow_ne_zero _ (nw a)))

theorem exact_universalThree_factor (G:ℂ)(W:Fin 4→ℂ):
    universalThree G W=G^(2:ℤ)*(∏a:Fin 4,W a^(-1:ℤ)):=by norm_num [universalThree,genusLocalizedTerm]

theorem all_genus_exact_square (g:ℕ)(n:FluxVector)(G:ℂ)(W:Fin 4→ℂ)
    (ng:G≠0)(nw:∀a,W a≠0):
    (genusLocalizedTerm g n G W)^2=
      (universalThree G W)^((g:ℤ)-1)*fluxResponse W (doubledGenusDisplacement g n):=by
  rw [exact_universalThree_factor]
  unfold genusLocalizedTerm fluxResponse doubledGenusDisplacement
  rw [mul_pow,←Finset.prod_pow,mul_zpow,←Finset.prod_zpow]
  have E(a:Fin 4):((W a)^(1-(g:ℤ)-n a))^2=
      ((W a)^(-1:ℤ))^((g:ℤ)-1)*(W a)^(-(2*n a+(g:ℤ)-1)):=by
    rw [←zpow_natCast,←zpow_mul,←zpow_mul,←zpow_add₀ (nw a)]
    congr 1;ring
  rw [show ((G^((g:ℤ)-1))^2)=(G^(2:ℤ))^((g:ℤ)-1) by rw [←zpow_natCast,←zpow_mul,←zpow_mul];congr 1;ring]
  simp only [E,Finset.prod_mul_distrib,mul_assoc]

theorem all_genus_exact_scaled_log (g:ℕ)(n:FluxVector)(G:ℕ→ℂ)(W:ℕ→Fin 4→ℂ)
    (ng:∀N,G N≠0)(nw:∀N a,W N a≠0)(N:ℕ):
    scaledLog (fun N=>genusLocalizedTerm g n (G N) (W N)) N=
      (((g:ℝ)-1)*scaledLog (fun N=>universalThree (G N) (W N)) N+
        scaledLog (fun N=>fluxResponse (W N) (doubledGenusDisplacement g n)) N)/2:=by
  have H:=congrArg (fun z:ℂ=>Real.log ‖z‖) (all_genus_exact_square g n (G N) (W N) (ng N) (nw N))
  have b:universalThree (G N) (W N)≠0:=localized_genus_term_nonzero 3 _ _ _ (ng N) (nw N)
  have c:fluxResponse (W N) (doubledGenusDisplacement g n)≠0:=fluxResponse_ne_zero _ (nw N) _
  rw [norm_pow,Real.log_pow,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (zpow_ne_zero _ b)) (norm_ne_zero_iff.mpr c),
    norm_zpow,Real.log_zpow,Int.cast_sub,Int.cast_natCast,Int.cast_one] at H
  unfold scaledLog
  linear_combination (sizeScale N)⁻¹/2 * H

theorem predicted_doubled_genus_response (g:ℕ)(n:FluxVector)(μ:ℝ)(Δ:Fin 4→ℝ):
    (((g:ℝ)-1)*predictedUniversal μ Δ+
      predictedLinear μ Δ (doubledGenusDisplacement g n))/2=predictedLinear μ Δ n:=by
  unfold doubledGenusDisplacement predictedUniversal predictedLinear
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_one]
  have E:(∑a:Fin 4,(2*(n a:ℝ)+(g:ℝ)-1)/Δ a)=
      2*(∑a:Fin 4,(n a:ℝ)/Δ a)+((g:ℝ)-1)*(∑a:Fin 4,1/Δ a):=by
    calc
      _=∑a:Fin 4,(2*((n a:ℝ)/Δ a)+((g:ℝ)-1)*(1/Δ a)):=by apply sum_congr rfl;intro a _;ring
      _=_:=by rw [sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  rw [E];ring

theorem every_integer_flux_every_genus_coefficient (g:ℕ)(n:FluxVector)(G:ℕ→ℂ)(W:ℕ→Fin 4→ℂ)
    (ng:∀N,G N≠0)(nw:∀N a,W N a≠0)(μ:ℝ)(Δ:Fin 4→ℝ)
    (H:∑a,n a=2*(1-(g:ℤ)))
    (H0:Tendsto (scaledLog (fun N=>universalThree (G N) (W N))) atTop (𝓝 (predictedUniversal μ Δ)))
    (HB:Tendsto (scaledLog (fun N=>fluxResponse (W N) baryonic)) atTop (𝓝 (predictedLinear μ Δ baryonic)))
    (HA:Tendsto (scaledLog (fun N=>fluxResponse (W N) firstSplit)) atTop (𝓝 (predictedLinear μ Δ firstSplit)))
    (HC:Tendsto (scaledLog (fun N=>fluxResponse (W N) secondSplit)) atTop (𝓝 (predictedLinear μ Δ secondSplit))):
    Tendsto (scaledLog (fun N=>genusLocalizedTerm g n (G N) (W N))) atTop (𝓝 (predictedLinear μ Δ n)):=by
  have Q:=general_relative_magnetic_limit W nw μ Δ HB HA HC (doubledGenusDisplacement g n)
    (balanced_doubled_genus_charge g n H)
  have T:=((H0.const_mul ((g:ℝ)-1)).add Q).div_const 2
  rw [predicted_doubled_genus_response] at T
  exact T.congr (fun N=>(all_genus_exact_scaled_log g n G W ng nw N).symm)

#print axioms all_genus_exact_square
#print axioms every_integer_flux_every_genus_coefficient
end AdS4CFT3.Twisted.CyclicSector.MagneticLattice

