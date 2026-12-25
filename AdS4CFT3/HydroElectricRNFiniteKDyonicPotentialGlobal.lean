import AdS4CFT3.HydroElectricRNFiniteKDyonicPotentialContinuation
/-!
# Actual all-charge laboratory potential problem on the entire closed causal domain

At k≠0 the regular potential source chart exists at s=0 as
well as at every nonzero complex causal frequency. The
determinant is never zero in the closed causal half-plane,
and the unique mixed boundary graph gives the true two
electromagnetic sources and full energy response on this
metric/electric invariant slice.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab

theorem actual_full_potential_graph {a k μ C S:ℝ} {s:ℂ}
    (ha:0<a) (hot:a<3) (hk:k≠0) (H:0≤s.re) (angle:C^2+S^2=1)
    (tLab yLab h:ℂ):
    let l:=potentialL ha hot hk H μ
    let u:=potentialU ha hot hk H
    let v:=potentialV ha hot hk H μ
    let w:=potentialW ha hot hk H μ
    let t:=potentialT ha hot hk H μ
    ∃x y J₀ Jy E:ℂ,StaticGraph k l u v w t C S tLab yLab h x y J₀ Jy E ∧
      ∀x' y' J₀' Jy' E':ℂ,StaticGraph k l u v w t C S tLab yLab h x' y' J₀' Jy' E'→
        x'=x ∧ y'=y ∧ J₀'=J₀ ∧ Jy'=Jy ∧ E'=E:=by
  dsimp only
  let l:=potentialL ha hot hk H μ
  let u:=potentialU ha hot hk H
  let v:=potentialV ha hot hk H μ
  let w:=potentialW ha hot hk H μ
  let t:=potentialT ha hot hk H μ
  have d:den l u C S≠0:=potential_den_ne ha hot hk H angle
  refine ⟨_,_,_,_,_,actual_static_graph (v:=v) (w:=w) (t:=t) hk d angle tLab yLab h,?_⟩
  intro x y J₀ Jy E B
  exact (unique_static_graph hk d angle tLab yLab h x y J₀ Jy E).mp B

theorem full_graph_at_nonzero_and_zero {a k μ C S:ℝ} {s:ℂ}
    (ha:0<a) (hot:a<3) (hk:k≠0) (H:0≤s.re) (angle:C^2+S^2=1)
    (tLab yLab h:ℂ):
    let l:=potentialL ha hot hk H μ
    let u:=potentialU ha hot hk H
    let v:=potentialV ha hot hk H μ
    let w:=potentialW ha hot hk H μ
    let t:=potentialT ha hot hk H μ
    let x:=staticX k l u v C S tLab yLab h
    let y:=staticY k l u v C S tLab yLab h
    let J₀:=staticLabDensity k l u v C S tLab yLab h
    let Jy:=staticLabCurrent k l u v C S tLab yLab h
    let E:=staticLabEnergy k l u v w t C S tLab yLab h
    StaticGraph k l u v w t C S tLab yLab h x y J₀ Jy E ∧
    (s≠0→RotatedGraph (causalL ha hot (sq_pos_of_ne_zero hk) H μ)
      (causalU ha hot (sq_pos_of_ne_zero hk) H) (causalV ha hot hk H μ)
      (causalW ha hot hk H μ) (causalT ha hot hk H μ)
      C S (I*(k:ℂ)*tLab) (-s*yLab) h (I*(k:ℂ)*x) (-s*y)
      (I*s/(k:ℂ)*J₀) Jy E) :=by
  dsimp only
  have d:=potential_den_ne (μ:=μ) ha hot hk H angle
  have A:=actual_static_graph (v:=potentialV ha hot hk H μ) (w:=potentialW ha hot hk H μ)
    (t:=potentialT ha hot hk H μ) hk d angle tLab yLab h
  exact ⟨A,fun sn=>(graph_equivalence ha hot hk H sn).mp A⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
