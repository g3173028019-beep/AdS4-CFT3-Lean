import AdS4CFT3.MellinBPSFlatEulerSum
import AdS4CFT3.MellinAllBPSHighEnergyRay
/-!
# True high-energy masses from the two original Gamma endpoints

This applies when either Euler numerator can serve as a positive
beta weight. In particular it includes the signed 2345 s-channel,
the 2345 t/u channels and the 3333 first massive tower. A finite
Euler evaluation does not mean that the underlying exchange has a
single pole. Nothing about a coincident pair of polarizations is fit.
-/
namespace AdS4CFT3.MellinBPSRadialGaussMass
open Real Filter
open scoped Topology
open MellinAllBPSExchangeSupport (Weights transmits gap gate high)
open MellinAllBPSExchangeResidue (radial)
open MellinAllBPSPhysicalTower (shift centre ratio tower absolute_radial)
open MellinBPSFlatEulerSum (weight beta)
open MellinAllBPSHighEnergyRay (mass)
noncomputable section

theorem ground {k:Weights} {p:ℕ} (hp:transmits k p):0<radial k p 0:=by
  have h:=hp.2.1
  unfold high at h
  have a:p+2≤k.a+k.b:=by omega
  have b:p+2≤k.c+k.d:=by omega
  have aa:(p:ℝ)+2≤(k.a:ℝ)+k.b:=by exact_mod_cast a
  have bb:(p:ℝ)+2≤(k.c:ℝ)+k.d:=by exact_mod_cast b
  unfold radial gate gap
  norm_num only [Nat.cast_zero,sub_zero,Nat.factorial_zero,Nat.cast_one,one_mul,add_zero]
  apply div_pos _ (Gamma_pos_of_pos (by positivity))
  exact div_pos (div_pos zero_lt_one (Gamma_pos_of_pos (by linarith))) (Gamma_pos_of_pos (by linarith))

/-- The two numerator parameters can be interchanged, but the Mellin
energy and the two external vertices may not be freely re-labelled. -/
def parameters (k:Weights) (p:ℕ) (a b:ℝ):Prop:=
  (a=shift k.a k.b p ∧ b=shift k.c k.d p) ∨
    (b=shift k.a k.b p ∧ a=shift k.c k.d p)

theorem angular_free {k:Weights} {p:ℕ} (hp:transmits k p) {a b:ℝ}
    (ab:parameters k p a b):a≤1/2 ∧ b≤1/2 ∧ 5/2≤centre p:=by
  obtain ⟨A,B,C⟩:=MellinAllBPSPhysicalTower.ends_bound hp
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨A,B,C⟩
  · exact ⟨B,A,C⟩

theorem normalized {k:Weights} {p:ℕ} (hp:transmits k p) {a b:ℝ}
    (ab:parameters k p a b) (hb:0<b) (m:ℕ):
    radial k p m=radial k p 0*weight a b (centre p-b) m:=by
  obtain ⟨_,B,C⟩:=angular_free hp ab
  have v:0<centre p-b:=by linarith
  induction m with
  | zero=>rw [MellinBPSFlatEulerSum.initial _ hb v,mul_one]
  | succ m IH=>
    rw [MellinBPSFlatEulerSum.step a hb v,MellinAllBPSPhysicalTower.step,IH]
    unfold ratio
    rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring

theorem mass_formula {k:Weights} {p:ℕ} (hp:transmits k p) {a b:ℝ}
    (ab:parameters k p a b) (hb:0<b):
    mass k p=radial k p 0*beta b (centre p-b-a)/beta b (centre p-b):=by
  obtain ⟨A,B,C⟩:=angular_free hp ab
  have v:0<centre p-b:=by linarith
  have w:a<centre p-b:=by linarith
  have G:=ground hp
  have L:Summable (fun m=>|weight a b (centre p-b) m|):=by
    have Z:∀m,|weight a b (centre p-b) m|=|radial k p m|/radial k p 0:=by
      intro m;rw [normalized hp ab hb m,abs_mul,abs_of_pos G]
      exact (eq_div_iff G.ne').mpr (mul_comm _ _)
    simpa only [Z] using (absolute_radial hp).div_const (radial k p 0)
  have H:=(MellinBPSFlatEulerSum.endpoint hb v w L).tsum_eq
  unfold mass
  conv_lhs => congr;ext m;rw [normalized hp ab hb m]
  rw [tsum_mul_left,H];ring

def gauss (a b c:ℝ):ℝ:=Gamma c*Gamma (c-a-b)/(Gamma (c-a)*Gamma (c-b))

theorem original_mass {k:Weights} {p:ℕ} (hp:transmits k p) {a b:ℝ}
    (ab:parameters k p a b) (hb:0<b):
    mass k p=radial k p 0*gauss a b (centre p):=by
  rw [mass_formula hp ab hb];unfold gauss beta
  obtain ⟨A,B,C⟩:=angular_free hp ab
  have g0:Gamma b≠0:=(Gamma_pos_of_pos hb).ne'
  have g1:Gamma (centre p)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have g2:Gamma (centre p-a)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have g3:Gamma (centre p-b)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  rw [show b+(centre p-b-a)=centre p-a by ring,show b+(centre p-b)=centre p by ring,
    show centre p-b-a=centre p-a-b by ring]
  field_simp [g0,g1,g2,g3] <;> ring

theorem flat_ray {k:Weights} {p:ℕ} (hp:transmits k p) {a b:ℝ}
    (ab:parameters k p a b) (hb:0<b) {z:ℂ} (hz:z.im≠0) (c:ℝ):
    Tendsto (fun e:ℝ=>(e:ℂ)⁻¹*tower k p (z/e+c)) (𝓝[≠] 0)
      (𝓝 (((radial k p 0*gauss a b (centre p):ℝ):ℂ)/z)):=by
  rw [←original_mass hp ab hb]
  exact MellinAllBPSHighEnergyRay.physical_ray hp hz c

#print axioms original_mass
#print axioms flat_ray
end
end AdS4CFT3.MellinBPSRadialGaussMass
