import AdS4CFT3.HydroElectricRNFiniteKPolarPositiveReal
import AdS4CFT3.HydroElectricRNFiniteKMixedPositiveReal
import AdS4CFT3.HydroElectricRNFiniteKDyonicActualLabGraph
/-!
# All-angle nondegeneracy in the full open retarded half-plane

The actual polar longitudinal current admittance is s times
the positively weighted Robin Green functions. The transverse
admittance is the actual coupled Maxwell response divided by
−s at zero metric source. Both are strictly positive-real
throughout Re s>0 by the respective physical energy identities.
Therefore the electromagnetic Hodge-rotated Dirichlet source
determinant cannot vanish at any causal complex frequency
for any real electric–magnetic charge angle.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
open Polar

def causalL {a K:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (K0:0<K) (C:0≤s.re) (μ:ℝ):ℂ:=
  -s*(densityResponse ha.le hot K0 C μ).densityElectric
def causalU {a K:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (K0:0<K) (C:0≤s.re):ℂ:=
  AA a K (plusResponse (K:=K) ha.le hot C) (minusResponse (K:=K) ha.le hot C)/(-s)

theorem causalL_positive {a K:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (K0:0<K)
    (hs:0<s.re) (μ:ℝ):0<(causalL ha hot K0 hs.le μ).re:=by
  have P:=Polar.positive_real_admittance ha.le hot K0 (roots ha.le K0.le).1 hs
  have M:=Polar.positive_real_admittance ha.le hot K0 (roots ha.le K0.le).2 hs
  have weights:=weight_pos ha K0
  unfold causalL
  rw [densityElectric_weights ha hot K0 hs.le]
  have eq: -s*((weightP (rootP a K) (rootM a K):ℝ)*polarPlus ha.le hot K0 hs.le+
      (weightM (rootP a K) (rootM a K):ℝ)*polarMinus ha.le hot K0 hs.le)=
      (weightP (rootP a K) (rootM a K):ℝ)*(s*Polar.response ha.le hot K0 (roots ha.le K0.le).1 hs.le)+
      (weightM (rootP a K) (rootM a K):ℝ)*(s*Polar.response ha.le hot K0 (roots ha.le K0.le).2 hs.le):=by
    unfold polarPlus polarMinus Polar.response;ring
  rw [eq]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [Complex.mul_re] at P M
  exact add_pos (mul_pos weights.1 P) (mul_pos weights.2 M)

theorem causalU_positive {a K:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (K0:0<K)
    (hs:0<s.re):0<(causalU ha hot K0 hs.le).re:=
  transverse_positive_real ha.le hot K0 hs

theorem actual_causal_den_ne {a K μ C S:ℝ} {s:ℂ} (ha:0<a) (hot:a<3)
    (K0:0<K) (hs:0<s.re) (angle:C^2+S^2=1):
    den (causalL ha hot K0 hs.le μ) (causalU ha hot K0 hs.le) C S≠0:=
  passive_den (causalL_positive ha hot K0 hs μ) (causalU_positive ha hot K0 hs) angle

lemma actual_fourier_admittances {a k μ ω:ℝ} (ha:0<a) (hot:a<3) (hk:k≠0):
    causalL ha hot (sq_pos_of_ne_zero hk) (causal ω) μ=L ha hot hk μ ω ∧
    causalU ha hot (sq_pos_of_ne_zero hk) (causal ω)=U ha hot hk ω:=⟨rfl,rfl⟩

theorem all_closed_nonzero_admittances {a k μ C S:ℝ} {s:ℂ}
    (ha:0<a) (hot:a<3) (hk:k≠0) (hs:0≤s.re) (sn:s≠0) (angle:C^2+S^2=1):
    den (causalL ha hot (sq_pos_of_ne_zero hk) hs μ) (causalU ha hot (sq_pos_of_ne_zero hk) hs) C S≠0:=by
  rcases hs.lt_or_eq with h|h
  · exact actual_causal_den_ne ha hot (sq_pos_of_ne_zero hk) h angle
  · obtain ⟨ω,e⟩:∃ω:ℝ,s=laplace ω:=by
      refine ⟨-s.im,?_⟩
      apply Complex.ext <;>simp [laplace,Complex.mul_re,Complex.mul_im,h.symm]
    have w:ω≠0:=by intro q;apply sn;rw [e,q];simp [laplace]
    subst s
    rw [(actual_fourier_admittances (μ:=μ) (ω:=ω) ha hot hk).1,
      (actual_fourier_admittances (μ:=μ) (ω:=ω) ha hot hk).2]
    exact actual_den_ne ha hot hk w angle

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
