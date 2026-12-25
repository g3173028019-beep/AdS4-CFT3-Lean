import AdS4CFT3.HydroElectricRNDyonicThermalACAxisPower
/-! Positive electric representative absorption has precisely the zero-electric-representative null subspace. -/
noncomputable section
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC

lemma axis_absorption_zero_iff {σ:ℂ} (p:0<σ.re) (x y:ℂ):
    4*σ.re*(normSq x+normSq y)=0↔x=0∧y=0:=by
  constructor
  · intro Z
    have H:=axis_absorption_strict p x y
    have N:¬(x≠0∨y≠0):=fun n=>(ne_of_gt (H.mpr n)) Z
    exact ⟨not_ne_iff.mp (fun n=>N (Or.inl n)),not_ne_iff.mp (fun n=>N (Or.inr n))⟩
  · rintro ⟨X,Y⟩
    rw [X,Y]
    simp [normSq_apply]

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
