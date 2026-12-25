import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialRegularInverse
import AdS4CFT3.HydroElectricRNFiniteKMixedSolution
/-!
# True coupled extremal transverse invariant Dirichlet pair

Both independently specified physical transverse invariant
sources are obtained by solving the two actual extremal axial
Dirichlet masters. The exact existing signed-charge inverse
eigenbasis and strong-class no-pole theorem give uniqueness
of the mixed physical field pair.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

theorem extremal_complete_mixed_dirichlet {K m:ℝ} {s:ℂ}
    (K0:0<K) (charge:m^2=4*3*K) (S:0≤s.re) (s0:s≠0)
    (SY SA:ℂ):
    ∃Y DY A DA:ℝ→ℂ,MixedEF 3 K m s Y DY A DA ∧ Y 0=SY ∧ A 0=SA ∧
      ∀X DX B DB:ℝ→ℂ,MixedEF 3 K m s X DX B DB→X 0=SY→B 0=SA→
        EqOn X Y (Icc 0 1) ∧ EqOn B A (Icc 0 1):=by
  have m0:m≠0:=by intro e;rw [e] at charge;nlinarith
  have ha:0≤(3:ℝ):=by norm_num
  obtain ⟨rp,rm⟩:=roots ha K0.le
  obtain ⟨P,DP,AP,hP,UP⟩:=axial_extremal_complete_dirichlet K0.le rp S s0
    ((rootP 3 K:ℂ)*SY+(m:ℂ)*SA)
  obtain ⟨M,DM,AM,hM,UM⟩:=axial_extremal_complete_dirichlet K0.le rm S s0
    ((rootM 3 K:ℂ)*SY+(m:ℂ)*SA)
  let Y:=recoverY 3 K P M
  let DY:=recoverY 3 K DP DM
  let A:=recoverA 3 K m P M
  let DA:=recoverA 3 K m DP DM
  have R:=inverse_equations ha K0.le m0 charge AP AM
  obtain ⟨x,y⟩:=inverse_basis ha K0.le m0 (fun _=>SY) (fun _=>SA) 0
  have hy:Y 0=SY:=by unfold Y recoverY;rw [hP,hM];exact x
  have ha0:A 0=SA:=by unfold A recoverA;rw [hP,hM];exact y
  refine ⟨Y,DY,A,DA,R,hy,ha0,?_⟩
  intro X DX B DB T hx hb
  have px:=decouple charge rp T
  have mx:=decouple charge rm T
  have ep:splitField (rootP 3 K) m X B 0=(rootP 3 K:ℂ)*SY+(m:ℂ)*SA:=by simp [splitField,hx,hb]
  have em:splitField (rootM 3 K) m X B 0=(rootM 3 K:ℂ)*SY+(m:ℂ)*SA:=by simp [splitField,hx,hb]
  have U:=UP _ _ px ep
  have V:=UM _ _ mx em
  constructor
  · intro u Uu
    have rel:=(inverse_basis ha K0.le m0 X B u).1
    unfold recoverY at rel
    rw [U Uu,V Uu] at rel
    exact rel.symm
  · intro u Uu
    have rel:=(inverse_basis ha K0.le m0 X B u).2
    unfold recoverA at rel
    rw [U Uu,V Uu] at rel
    exact rel.symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
