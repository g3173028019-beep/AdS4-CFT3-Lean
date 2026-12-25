import AdS4CFT3.HydroNonlinearRNIdealWard

/-!
# Evaluating the actual derivatives in the local ideal Ward system

No formal jet is identified with a derivative without its hypotheses.
At arbitrary points, partial-derivative witnesses for the boundary
fluid fields give the exact divergences of the boosted RN stress tensor
and current. Hence their vanishing is equivalent to the rest-frame
Euler system, including its longitudinal pressure gradient.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 510000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

abbrev Field := ℝ → ℝ → ℝ

def HasGradient (f : Field) (t x : ℝ) (d : Covector) : Prop :=
  HasDerivAt (fun y=>f y x) d.1 t ∧ HasDerivAt (f t) d.2 x

def divergence (f g : Field) (t x : ℝ) := deriv (fun τ=>f τ x) t+deriv (g t) x

def lift2 (F : ℝ → ℝ → ℝ) (p y : Field) : Field := fun t x=>F (p t x) (y t x)

theorem lab_derivatives {k : ℝ} {P Y : ℝ → ℝ} {p' y' : ℝ}
    (p : HasDerivAt P p' k) (y : HasDerivAt Y y' k) :
    let a:=P k; let c:=Real.cosh (Y k); let s:=Real.sinh (Y k)
    HasDerivAt (fun w=>energyLab (P w) (Y w)) ((3*c^2-1)*p'+6*a*c*s*y') k ∧
    HasDerivAt (fun w=>momentumLab (P w) (Y w)) (3*c*s*p'+3*a*(c^2+s^2)*y') k ∧
    HasDerivAt (fun w=>stressLab (P w) (Y w)) ((1+3*s^2)*p'+6*a*c*s*y') k := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply (p.fun_mul (((y.cosh.fun_pow 2).const_mul 3).sub_const 1)).congr_deriv
    simp; ring
  · apply (((p.const_mul 3).fun_mul y.sinh).fun_mul y.cosh).congr_deriv
    ring
  · apply (p.fun_mul (((y.sinh.fun_pow 2).const_mul 3).add_const 1)).congr_deriv
    simp; ring

theorem carrier_derivatives {k : ℝ} {N Y : ℝ → ℝ} {n' y' : ℝ}
    (n : HasDerivAt N n' k) (y : HasDerivAt Y y' k) :
    HasDerivAt (fun w=>densityLab (N w) (Y w))
      (Real.cosh (Y k)*n'+N k*Real.sinh (Y k)*y') k ∧
    HasDerivAt (fun w=>currentLab (N w) (Y w))
      (Real.sinh (Y k)*n'+N k*Real.cosh (Y k)*y') k := by
  exact ⟨(n.fun_mul y.cosh).congr_deriv (by ring),(n.fun_mul y.sinh).congr_deriv (by ring)⟩

theorem ward_derivatives {t x : ℝ} {P N Y : Field} {dp dn dy : Covector}
    (hp : HasGradient P t x dp) (hn : HasGradient N t x dn) (hy : HasGradient Y t x dy) :
    divergence (lift2 energyLab P Y) (lift2 momentumLab P Y) t x=energyWard (P t x) (Y t x) dp dy ∧
    divergence (lift2 momentumLab P Y) (lift2 stressLab P Y) t x=momentumWard (P t x) (Y t x) dp dy ∧
    divergence (lift2 densityLab N Y) (lift2 currentLab N Y) t x=chargeWard (N t x) (Y t x) dn dy := by
  obtain ⟨E,M,_⟩:=lab_derivatives hp.1 hy.1
  obtain ⟨_,m,S⟩:=lab_derivatives hp.2 hy.2
  obtain ⟨T,_⟩:=carrier_derivatives hn.1 hy.1
  obtain ⟨_,J⟩:=carrier_derivatives hn.2 hy.2
  unfold divergence lift2
  rw [E.deriv,M.deriv,m.deriv,S.deriv,T.deriv,J.deriv]
  unfold energyWard momentumWard chargeWard along across
  constructor <;> [ring;constructor <;> ring]

theorem covariant_ward_iff {t x : ℝ} {P N Y : Field} {dp dn dy : Covector}
    (hp : HasGradient P t x dp) (hn : HasGradient N t x dn) (hy : HasGradient Y t x dy) :
    (divergence (lift2 energyLab P Y) (lift2 momentumLab P Y) t x=0 ∧
     divergence (lift2 momentumLab P Y) (lift2 stressLab P Y) t x=0 ∧
     divergence (lift2 densityLab N Y) (lift2 currentLab N Y) t x=0) ↔
    (2*along (Y t x) dp+3*P t x*across (Y t x) dy=0 ∧
     across (Y t x) dp+3*P t x*along (Y t x) dy=0 ∧
     along (Y t x) dn+N t x*across (Y t x) dy=0) := by
  obtain ⟨E,M,C⟩:=ward_derivatives hp hn hy
  rw [E,M,C,←and_assoc,energy_momentum_iff,and_assoc]; rfl

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
