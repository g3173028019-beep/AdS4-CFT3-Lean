import AdS4CFT3.ThermalHairPolarDynamicRobinPairDecomposition
import AdS4CFT3.ThermalHairPolarDynamicRobinGravMomentum
import AdS4CFT3.ThermalHairPolarDynamicUVNormalizedBlocks

/-!
# Actual frequency-reduced canonical cell and original Robin energy

The original five-field perturbation is read into the raw
configuration/normal Quad. Removing the frequency-dependent
normal shift and encoding at z=0 yields the exact canonical
four-variable phase. The Robin corrected energy of this
phase equals the original raw-chart readout used by the
complete BF boundary limit. The map is invertible on the
physical positive exterior chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Complex

def rawFrequencyReduced (q:Data) (r:ℝ) (z:ℂ) (v:Quad):Quad:=
  ⟨v.grav,v.scalar,v.area,v.normal-z^2*normalFreqShift r q.d
    (originalS r q) (originalZ r q) (originalP r q) q.lam*v.grav⟩

def originalRobinCanonical (q:Data) (r:ℝ) (z:ℂ) (v:Quad):Canonical:=
  let u:=rawFrequencyReduced q r z v
  ⟨u.grav,u.scalar,
    gravMomentum r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam 0 u,
    scalarMomentum r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam u⟩

theorem original_robin_canonical_momenta (q:Data) (r:ℝ) (z:ℂ) (v:Quad):
    (originalRobinCanonical q r z v).x=v.grav ∧
    (originalRobinCanonical q r z v).y=v.scalar ∧
    (originalRobinCanonical q r z v).p=originalRobinGravMomentum q r z v ∧
    (originalRobinCanonical q r z v).q=
      scalarRobinReduced r q.d (originalS r q) (originalZ r q) (originalP r q)
        (originalB r q) q.gamma q.lam z v-3*(q.gamma:ℂ)*(r:ℂ)*originalS r q*v.scalar:=by
  refine ⟨rfl,rfl,rfl,?_⟩
  dsimp [originalRobinCanonical,rawFrequencyReduced,scalarRobinReduced]
  ring

theorem original_robin_pair_eq_shifted_energy (q:Data) (r theta:ℝ) (z:ℂ) (v:Quad):
    pairEnergy (fullShift (robinPointShift q r theta) (originalRobinCanonical q r z v))=
      originalRobinPair q r theta z v (originalRobinGravMomentum q r z v):=by
  obtain ⟨x,y,p,n⟩:=original_robin_canonical_momenta q r z v
  unfold pairEnergy fullShift
  dsimp only
  rw [x,y,p,n]
  unfold robinPointShift pointShift correctedBhat originalRobinPair bHat originalS
  push_cast
  apply congrArg Complex.re
  ring

theorem original_robin_canonical_encode (q:Data) (r:ℝ) (z:ℂ) (v:Quad):
    let w:=encode r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam 0 (rawFrequencyReduced q r z v)
    w=phasePack (originalRobinCanonical q r z v).x
      (originalRobinCanonical q r z v).y
      (originalRobinCanonical q r z v).p (originalRobinCanonical q r z v).q:=rfl

theorem original_robin_canonical_zero_injective (q:Data) (r:ℝ) (z:ℂ) (v:Quad)
    (rn:r≠0) (dn:q.d≠0) (gn:q.gamma≠0) (ln:q.lam≠0) (l2:q.lam+2≠0) (tn:T q≠0)
    (x:(originalRobinCanonical q r z v).x=0) (y:(originalRobinCanonical q r z v).y=0)
    (p:(originalRobinCanonical q r z v).p=0) (n:(originalRobinCanonical q r z v).q=0):
    v=⟨0,0,0,0⟩:=by
  have l2c:(q.lam:ℂ)+2≠0:=by exact_mod_cast l2
  have dt:=determinant_nonzero (r:=(r:ℂ)) (s:=originalS r q)
    (Z:=originalZ r q) (p:=originalP r q) (b:=originalB r q)
    (Complex.ofReal_ne_zero.mpr dn) (Complex.ofReal_ne_zero.mpr gn)
    (Complex.ofReal_ne_zero.mpr ln) l2c (original_total_ne r q rn tn)
  have E:=decode_encode r q.d (originalS r q) (originalZ r q) (originalP r q)
    (originalB r q) q.gamma q.lam 0 dt (rawFrequencyReduced q r z v)
  rw [original_robin_canonical_encode q r z v,x,y,p,n] at E
  have red:rawFrequencyReduced q r z v=⟨0,0,0,0⟩:=by
    rw [←E]
    dsimp [decode,phasePack_zero,phasePack_one,phasePack_two,phasePack_three]
    simp
  have vg: v.grav=0:=congrArg Quad.grav red
  have vs: v.scalar=0:=congrArg Quad.scalar red
  have va: v.area=0:=congrArg Quad.area red
  have vn:=congrArg Quad.normal red
  change v.normal-z^2*normalFreqShift r q.d (originalS r q)
    (originalZ r q) (originalP r q) q.lam*v.grav=0 at vn
  rw [vg,mul_zero,sub_zero] at vn
  cases v
  simp_all

#print axioms original_robin_pair_eq_shifted_energy
#print axioms original_robin_canonical_zero_injective
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
