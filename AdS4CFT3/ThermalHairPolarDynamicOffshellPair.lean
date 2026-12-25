import AdS4CFT3.ThermalHairPolarDynamicConstraintTangent
import AdS4CFT3.ThermalHairPolarDynamicCanonicalForm

/-!
# Exact off-shell correction to the dynamical Darboux flux

The original ±z flux equals the canonical bracket in the X,W chart
plus an explicit antisymmetrized product of the diagonal residual
with a finite geometric configuration. This identity is valid for
arbitrary original cells, not only constrained solutions. Since the
diagonal residual and its first derivative vanish on the constraint
tangent, the canonical form is preserved already at the level of
arbitrary allowable radial first jets, without assuming a full
spanning family of global solutions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

theorem raw_read_restore {s z : ℂ} (sn : s≠0) (zn : z≠0) (r p : ℂ) (w : Cell):
    rawRestore r s p z (w 0) (read r s p z w)=w:=by
  funext i
  fin_cases i
  · rfl
  · dsimp [rawRestore,read,pack];field_simp [sn,zn];ring
  · rfl
  · dsimp [rawRestore,read,pack];ring
  · rfl

theorem lapse_constraint_defect {r s z : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0)
    (d Z p b γ lam : ℂ) (tn : total r d s Z p γ lam≠0) (w : Cell):
    w 0-lapseRead r d s Z p b γ lam z (read r s p z w)=
      2*r^2/total r d s Z p γ lam*diagonal r d s Z p b γ lam z w:=by
  rw [master_diagonal_identity rn sn zn d Z p b γ lam tn]
  field_simp [rn,tn] <;> ring

theorem offshell_pair_exact {r s z : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0)
    (d Z p b γ lam : ℂ) (tn : total r d s Z p γ lam≠0) (w y : Cell):
    redPair r d s Z p γ lam z w (flipTime y)=
      canonicalPair r d s Z p b γ lam z (read r s p z w) (read r s p z y)+
      (2*r^2/total r d s Z p γ lam)*
        (diagonal r d s Z p b γ lam z w*weightedConfiguration r d s Z p γ lam (read r s p z y)-
         weightedConfiguration r d s Z p γ lam (read r s p z w)*diagonal r d s Z p b γ lam z y):=by
  let u:=read r s p z w
  let v:=read r s p z y
  let H:=lapseRead r d s Z p b γ lam z u
  let I:=lapseRead r d s Z p b γ lam z v
  let A:=weightedConfiguration r d s Z p γ lam u
  let B:=weightedConfiguration r d s Z p γ lam v
  have E:redPair r d s Z p γ lam z w (flipTime y)=alt (w 0) A (y 0) B
      -2*z^2*r^2/s*alt u.grav u.area v.grav v.area+
      2*γ*alt (u.scalar+r*p*u.area) u.normal (v.scalar+r*p*v.area) v.normal:=by
    have j:=raw_pair_exact sn zn r d Z p γ lam (w 0) (y 0) u v
    rwa [raw_read_restore sn zn,raw_read_restore sn zn] at j
  have F:canonicalPair r d s Z p b γ lam z u v=alt H A I B
      -2*z^2*r^2/s*alt u.grav u.area v.grav v.area+
      2*γ*alt (u.scalar+r*p*u.area) u.normal (v.scalar+r*p*v.area) v.normal:=by
    rw [←true_canonical_pair sn zn r d Z p b γ lam tn]
    exact raw_pair_exact sn zn r d Z p γ lam H I u v
  have a:w 0-H=2*r^2/total r d s Z p γ lam*diagonal r d s Z p b γ lam z w:=
    lapse_constraint_defect rn sn zn d Z p b γ lam tn w
  have c:y 0-I=2*r^2/total r d s Z p γ lam*diagonal r d s Z p b γ lam z y:=
    lapse_constraint_defect rn sn zn d Z p b γ lam tn y
  change _=canonicalPair r d s Z p b γ lam z u v+2*r^2/total r d s Z p γ lam*(diagonal r d s Z p b γ lam z w*B-A*diagonal r d s Z p b γ lam z y)
  rw [E,F]
  unfold alt
  linear_combination B*a-A*c

#print axioms lapse_constraint_defect
#print axioms offshell_pair_exact
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
