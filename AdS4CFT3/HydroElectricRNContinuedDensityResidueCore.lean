import AdS4CFT3.HydroElectricRNDyonicLongitudinalTraces
import Mathlib.Topology.Algebra.Field
/-!
# Isolated longitudinal CFT master pole and exact rank-one source/density residue
The established two-master trace dictionary determines the
entire matrix residue once one genuine master has a simple pole
and the other is regular. The constant Ward/contact term has no
residue. All four entries, their rank-one factorization, and the
one-dimensional dark-source subspace follow exactly.
-/
noncomputable section
open Filter Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def plusDensityResidue (K ν c e r:ℂ):Readout:=
  ⟨K*c/(6*(c-e))*r,4*K*ν/(3*(c-e))*r,
    -(c*e)/(8*ν*(c-e))*r,-e/(c-e)*r⟩

def minusDensityResidue (K ν c e r:ℂ):Readout:=
  ⟨-K*e/(6*(c-e))*r,-4*K*ν/(3*(c-e))*r,
    c*e/(8*ν*(c-e))*r,c/(c-e)*r⟩

lemma plus_density_residue_factor {K ν c e r:ℂ} (G:c≠e) (N:ν≠0) (h z:ℂ):
    let Q:=plusDensityResidue K ν c e r
    Q.energy h z=K/(6*(c-e))*r*(c*h+8*ν*z)∧
    Q.charge h z= -e/(8*ν*(c-e))*r*(c*h+8*ν*z):=by
  dsimp [plusDensityResidue,Readout.energy,Readout.charge]
  constructor <;> field_simp [sub_ne_zero.mpr G,N] <;> ring

lemma minus_density_residue_factor {K ν c e r:ℂ} (G:c≠e) (N:ν≠0) (h z:ℂ):
    let Q:=minusDensityResidue K ν c e r
    Q.energy h z= -K/(6*(c-e))*r*(e*h+8*ν*z)∧
    Q.charge h z=c/(8*ν*(c-e))*r*(e*h+8*ν*z):=by
  dsimp [minusDensityResidue,Readout.energy,Readout.charge]
  constructor <;> field_simp [sub_ne_zero.mpr G,N] <;> ring

lemma plus_density_residue_dark {K ν c e r:ℂ} (K0:K≠0) (G:c≠e) (N:ν≠0) (R:r≠0) (h z:ℂ):
    let Q:=plusDensityResidue K ν c e r
    (Q.energy h z=0∧Q.charge h z=0)↔c*h+8*ν*z=0:=by
  obtain ⟨E,J⟩:=plus_density_residue_factor (K:=K) (r:=r) G N h z
  dsimp only
  rw [E,J]
  constructor
  · intro H
    exact (mul_eq_zero.mp H.1).resolve_left
      (mul_ne_zero (div_ne_zero K0 (mul_ne_zero (by norm_num) (sub_ne_zero.mpr G))) R)
  · intro H
    rw [H,mul_zero,mul_zero]
    exact ⟨rfl,rfl⟩

lemma minus_density_residue_dark {K ν c e r:ℂ} (K0:K≠0) (G:c≠e) (N:ν≠0) (R:r≠0) (h z:ℂ):
    let Q:=minusDensityResidue K ν c e r
    (Q.energy h z=0∧Q.charge h z=0)↔e*h+8*ν*z=0:=by
  obtain ⟨E,J⟩:=minus_density_residue_factor (K:=K) (r:=r) G N h z
  dsimp only
  rw [E,J]
  constructor
  · intro H
    exact (mul_eq_zero.mp H.1).resolve_left
      (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr K0) (mul_ne_zero (by norm_num) (sub_ne_zero.mpr G))) R)
  · intro H
    rw [H,mul_zero,mul_zero]
    exact ⟨rfl,rfl⟩

/-- Rank one in exact four-entry determinant form. -/
lemma plus_density_residue_rank_one {K ν c e r:ℂ} (G:c≠e) (N:ν≠0):
    let Q:=plusDensityResidue K ν c e r
    Q.energyMetric*Q.densityElectric-Q.energyElectric*Q.densityMetric=0:=by
  dsimp [plusDensityResidue]
  field_simp [N,sub_ne_zero.mpr G]
  ring

lemma minus_density_residue_rank_one {K ν c e r:ℂ} (G:c≠e) (N:ν≠0):
    let Q:=minusDensityResidue K ν c e r
    Q.energyMetric*Q.densityElectric-Q.energyElectric*Q.densityMetric=0:=by
  dsimp [minusDensityResidue]
  field_simp [N,sub_ne_zero.mpr G]
  ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
