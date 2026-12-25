import AdS4CFT3.ThermalHairPolarSpectralStressFromHorizon
import AdS4CFT3.ThermalHairPolarFluxRegularTip

/-!
# The analytic horizon seed satisfies the actual, uneliminated ADM constraints

The short-interval fixed point guarantees two row identities in the
Banach algebra of continuous paths. Evaluate the actual chart at an
ordinary radius, restore the undivided factors of r and the future
phase, and recover both physical constraints of the stationary
Einstein waveform. No determinant hypothesis is introduced for the
global source pencil. The identifications include the finite background
scalar slope and its self-interaction rather than a vacuum seed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer
open scoped Topology

structure PhysicalCoeffs {R t : ℝ} (H : SlabChart R t) (x : Domain R t) (d s Z p b : ℂ) : Prop where
  inverse : H.invRadius x=(x.val:ℂ)⁻¹
  lapse : H.lapse x=d
  speed : H.speed x=s
  redshift : H.redshift x=Z
  slope : H.profile x=p
  force : H.potentialSlope x=b

theorem true_shrunken_coeffs {R t b k d₀ p₀ p₁ l B₀ U₀ : ℝ} {d s p pot M : ℝ→ℝ}
    (H : HorizonLimits R k d₀ p₀ p₁ l B₀ U₀ d s p pot M) (G : HorizonMetric R b k d s) (tb : t≤b)
    (x : Domain R t) (er : R<x.val) :
    PhysicalCoeffs (restrictChart tb (canonicalSlab H G)) x (d x) (s x)
      (deriv s x+s x*(deriv d x/d x):ℝ) (p x) (pot x) :=by
  obtain ⟨_,i,d',s',z',p',b',_,_⟩:=true_exterior_coefficients H G (restrictPoint tb x) er
  exact ⟨i,d',s',z',p',b'⟩

theorem polynomial_seed_rows {R t k : ℝ} {H : SlabChart R t} {d s : ℝ→ℝ} {γ lam z C V : ℂ}
    {P : Seed R t} {rt : R<t} (S : SeedODE rt H d s k γ lam z C V P) {x : Domain R t}
    {D F Z p b : ℂ} (E : PhysicalCoeffs H x D F Z p b) (rn : (x.val:ℂ)≠0) :
    shiftPoly x D F Z p γ lam z (advancedAt P x)=0 ∧ areaPoly x D F Z p b γ lam z (advancedAt P x)=0 :=by
  let r:ℂ:=x.val
  let a:=advancedAt P x
  have m:=congrArg (fun v : SlabPath R t=>v x) S.mixed
  have j:=congrArg (fun v : SlabPath R t=>v x) S.hamiltonian
  change ((1/2)*(lam*H.lapse x*H.invRadius x^2)+z*H.invRadius x)*a.lapse-2*z*H.speed x*a.volumeJet=
    z*(2*z-H.redshift x+2*H.speed x*H.invRadius x)*a.size+
    2*γ*z*H.speed x*H.profile x*a.matter-(1/2)*(lam*H.lapse x*H.speed x^2*H.invRadius x^2*a.shift) at m
  change (H.redshift x+2*z)*a.volumeJet-(H.invRadius x^2-γ*H.profile x^2)*a.lapse=
    (H.lapse x*(lam+2)*H.invRadius x^2-2*z*H.invRadius x)*a.size+
    H.speed x*((1/2)*(lam*H.lapse x*H.invRadius x^2)-z*H.invRadius x)*a.shift-
    (2*γ*H.lapse x*H.potentialSlope x-4*γ*H.speed x*H.profile x*H.invRadius x)*a.matter+
    2*γ*H.speed x*H.profile x*a.normal at j
  rw [E.inverse,E.lapse,E.speed,E.redshift,E.slope] at m
  rw [E.inverse,E.lapse,E.speed,E.redshift,E.slope,E.force] at j
  change shiftPoly x D F Z p γ lam z a=0 ∧ areaPoly x D F Z p b γ lam z a=0
  constructor
  · dsimp only [shiftPoly];linear_combination (norm:=field_simp [rn] <;> ring) (2*(x.val:ℂ)^2)*m
  · dsimp only [areaPoly];linear_combination (norm:=field_simp [rn] <;> ring) (2*(x.val:ℂ)^2)*j

theorem seed_satisfies_ADM {R t k : ℝ} {H : SlabChart R t} {d s : ℝ→ℝ} {γ lam z C V : ℂ}
    {P : Seed R t} {rt : R<t} (S : SeedODE rt H d s k γ lam z C V P) {x : Domain R t}
    {D F Z p b h : ℂ} (E : PhysicalCoeffs H x D F Z p b) (rn : (x.val:ℂ)≠0)
    (sn : F≠0) (hn : h≠0) (zn : z≠0) :
    let a:=advancedAt P x;let w:=stationary x F z h a
    offSlope x D F Z p γ lam z w=sizeNormal F z h a ∧ diagonal x D F Z p b γ lam z w=0 :=by
  let a:=advancedAt P x;let w:=stationary x F z h a
  obtain ⟨m,j⟩:=polynomial_seed_rows S E rn
  have mm:=exact_mixed_transfer rn sn zn hn D Z p γ lam a
  have jj:=exact_diagonal_transfer rn sn hn D Z p b γ lam z a
  rw [m] at mm;rw [j,m,mul_zero,zero_add] at jj
  have s:sizeNormal F z h a=offSlope x D F Z p γ lam z w:=
    sub_eq_zero.mp ((mul_eq_zero.mp mm.symm).resolve_left (by exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) zn) (pow_ne_zero 2 rn)) sn) hn))
  have hZ:Z*sizeNormal F z h a=hamiltonLoad x D F p b γ lam z w:=
    sub_eq_zero.mp ((mul_eq_zero.mp jj.symm).resolve_left (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 rn)) sn) hn))
  exact ⟨s.symm,by dsimp only [diagonal];rw [←s,hZ,sub_self]⟩

#print axioms polynomial_seed_rows
#print axioms seed_satisfies_ADM
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
