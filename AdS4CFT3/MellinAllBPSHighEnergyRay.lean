import AdS4CFT3.MellinAllBPSPhysicalTower
import Mathlib.Analysis.Normed.Group.Tannery
/-!
# Exchanging the flat ray limit and the full AdS₄ KK pole sum

The evaluation is along a nonreal complex Mellin ray. The imaginary
part provides a single resolvent majorant, even when infinitely many
real radial poles are present. An arbitrary real constant offset
keeps the exact sum of external dimensions on the crossed shell.
The remaining leading moment is a genuine spectral sum, not a fitted
constant picked to enforce a flat-space Ward zero.
-/
namespace AdS4CFT3.MellinAllBPSHighEnergyRay
open Filter
open scoped Topology
open MellinAllBPSExchangeSupport (Weights transmits)
open MellinAllBPSExchangeResidue (radial)
open MellinAllBPSPhysicalTower (pole term tower absolute_radial)
noncomputable section

def displacement (p m:ℕ) (c:ℝ):ℝ:=c-(p:ℝ)/2-2*m
def rayTerm (k:Weights) (p m:ℕ) (z:ℂ) (c e:ℝ):ℂ:=
  (radial k p m:ℂ)/(z+(e*displacement p m c:ℝ))
def mass (k:Weights) (p:ℕ):ℝ:=∑'m,radial k p m

theorem envelope {z:ℂ} (hz:z.im≠0) (k:Weights) (p m:ℕ) (c e:ℝ):
    ‖rayTerm k p m z c e‖≤|radial k p m|/|z.im|:=by
  have G:|z.im|≤‖z+(e*displacement p m c:ℝ)‖:=by
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using
      Complex.abs_im_le_norm (z+((e*displacement p m c:ℝ):ℂ))
  rw [rayTerm,norm_div,Complex.norm_real,Real.norm_eq_abs]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr hz) G

theorem fixed_pole {z:ℂ} (hz:z.im≠0) (k:Weights) (p m:ℕ) (c:ℝ):
    Tendsto (rayTerm k p m z c) (𝓝 0) (𝓝 ((radial k p m:ℂ)/z)):=by
  have nz:z≠0:=fun h=>hz (by rw [h];rfl)
  have D:Continuous (fun e:ℝ=>z+((e*displacement p m c:ℝ):ℂ)):=
    continuous_const.add (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))
  have L:ContinuousAt (fun e:ℝ=>(radial k p m:ℂ)/(z+((e*displacement p m c:ℝ):ℂ))) 0:=
    continuousAt_const.div D.continuousAt (by simpa using nz)
  unfold rayTerm
  simpa only [zero_mul,Complex.ofReal_zero,add_zero] using L.tendsto

/-- This limit interchanges the entire tower with a physical large-energy
scaling; fixing m first, without the uniform bound, does not suffice. -/
theorem radial_limit {k:Weights} {p:ℕ} (hp:transmits k p) {z:ℂ} (hz:z.im≠0) (c:ℝ):
    Tendsto (fun e:ℝ=>∑'m,rayTerm k p m z c e) (𝓝 0) (𝓝 ((mass k p:ℂ)/z)):=by
  have L:=tendsto_tsum_of_dominated_convergence ((absolute_radial hp).div_const |z.im|)
    (fun m=>fixed_pole hz k p m c)
    (.of_forall fun e m=>envelope hz k p m c e)
  simpa only [tsum_div_const,mass,Complex.ofReal_tsum] using L

theorem physical_term (k:Weights) (p m:ℕ) (z:ℂ) (c:ℝ) {e:ℝ} (he:e≠0):
    (e:ℂ)⁻¹*term k p m (z/e+c)=rayTerm k p m z c e:=by
  have nz:(e:ℂ)≠0:=by exact_mod_cast he
  have A:z/e+c-pole p m=(z+((e*displacement p m c:ℝ):ℂ))/e:=by
    unfold pole displacement;push_cast;field_simp [nz] <;> ring
  change (e:ℂ)⁻¹*((radial k p m:ℂ)/(z/e+c-pole p m))=
    (radial k p m:ℂ)/(z+((e*displacement p m c:ℝ):ℂ))
  rw [A]
  generalize z+((e*displacement p m c:ℝ):ℂ)=w
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  calc _=((e:ℂ)⁻¹*e)*((radial k p m:ℂ)*w⁻¹):=by ring
       _=_:=by rw [inv_mul_cancel₀ nz,one_mul]

theorem physical_ray {k:Weights} {p:ℕ} (hp:transmits k p) {z:ℂ} (hz:z.im≠0) (c:ℝ):
    Tendsto (fun e:ℝ=>(e:ℂ)⁻¹*tower k p (z/e+c)) (𝓝[≠] 0) (𝓝 ((mass k p:ℂ)/z)):=by
  apply ((radial_limit hp hz c).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  unfold tower;rw [←tsum_mul_left]
  exact tsum_congr (fun m=>(physical_term k p m z c he).symm)

#print axioms radial_limit
#print axioms physical_ray
end
end AdS4CFT3.MellinAllBPSHighEnergyRay
