import AdS4CFT3.HydroElectricRNNormalResidueWardCore
import AdS4CFT3.HydroElectricRNFiniteKPolarRawWard
/-!
# Exact raw physical normal data have the same Laurent residues
The raw metric/gauge convention adds only explicit local
frequency-polynomial source contacts to the printed normal
data. All nonlocal pole coefficients are unchanged.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar

theorem raw_ward_residue_of_printed {a μ q s E J:ℂ} {w f g:ℂ→ℂ} (W:ContinuousAt w s)
    (M:MetricSources) (A:ElectricSources)
    (R:NormalResidueAt (fun z=>wardReadout a q (w z) M A (f z) (g z)) s (normalResidue q (w s) E J)):
    NormalResidueAt (fun z=>rawWardReadout a μ q (w z) M A (f z) (g z)) s (normalResidue q (w s) E J):=by
  let P:=fun z=>rawWardReadout a μ q (w z) M A (f z) (g z)
  let Q:=fun z=>wardReadout a q (w z) M A (f z) (g z)
  let C:=fun z=>4*(a-a/μ)/(3*q)*(q*A.atSource+w z*A.axSource)
  let X:=fun z=>(μ-1)*(M.tx+w z/(2*q)*(M.xx+M.yy-M.tt))
  have CC:ContinuousAt C s:=by unfold C;fun_prop
  have XC:ContinuousAt X s:=by unfold X;fun_prop
  have A1:(fun z=>(P z).tt)=(fun z=>(Q z).tt):=rfl
  have A2:(fun z=>(P z).tx)=(fun z=>(Q z).tx):=rfl
  have A3:(fun z=>(P z).a_t)=(fun z=>(Q z).a_t):=rfl
  have A4:∀z,(P z).xx=(Q z).xx-C z:=by
    intro z
    obtain ⟨_,_,_,_,H,T⟩:=raw_printed_contact a μ q (w z) M A (f z) (g z)
    change (P z).yy-(Q z).yy=C z at H
    change (P z).xx-(Q z).xx= -((P z).yy-(Q z).yy) at T
    rw [H] at T
    linear_combination T
  have A5:∀z,(P z).yy=(Q z).yy+C z:=by
    intro z
    obtain ⟨_,_,_,_,H,_⟩:=raw_printed_contact a μ q (w z) M A (f z) (g z)
    change (P z).yy-(Q z).yy=C z at H
    linear_combination H
  have A6:∀z,(P z).a_x=(Q z).a_x+X z:=by
    intro z
    obtain ⟨_,_,_,H,_,_⟩:=raw_printed_contact a μ q (w z) M A (f z) (g z)
    change (P z).a_x-(Q z).a_x=X z at H
    linear_combination H
  have H1:Tendsto (fun z=>(z-s)*(P z).tt) (𝓝[≠] s) (𝓝 (normalResidue q (w s) E J).tt):=R.tt
  have H2:Tendsto (fun z=>(z-s)*(P z).tx) (𝓝[≠] s) (𝓝 (normalResidue q (w s) E J).tx):=R.tx
  have H3:Tendsto (fun z=>(z-s)*(P z).a_t) (𝓝[≠] s) (𝓝 (normalResidue q (w s) E J).a_t):=R.a_t
  refine ⟨H1,H2,?_,?_,H3,?_⟩
  · apply (residue_add_continuous_contact R.xx CC.neg).congr
    intro z;change (z-s)*((Q z).xx+ -C z)=(z-s)*(P z).xx
    rw [A4];ring
  · apply (residue_add_continuous_contact R.yy CC).congr
    intro z;change (z-s)*((Q z).yy+C z)=(z-s)*(P z).yy
    rw [A5]
  · apply (residue_add_continuous_contact R.a_x XC).congr
    intro z;change (z-s)*((Q z).a_x+X z)=(z-s)*(P z).a_x
    rw [A6]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
