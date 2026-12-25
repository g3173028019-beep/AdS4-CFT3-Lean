import AdS4CFT3.HydroElectricRNDyonicRadialDoubletAnalytic
/-! ## Radial equations satisfied by each sign of the eigenvalue doublet -/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
theorem InverseData.doublet (d:InverseData):∀ᶠp in 𝓝 (0:Param),
    let q:=d.sol p
    q.1= -(5/12*p.1) • d.H 1-(2*p.2) • d.H d.β+
      p.1 • d.Aη q.1+p.2 • d.Az q.1+p.1 • d.B q.2 ∧
    q.2=d.H coordinate+d.B q.1+p.1 • d.Aη q.2+p.2 • d.Az q.2:=by
  filter_upwards [d.isUnique] with p h
  have e:=(h (d.sol p)).mpr rfl
  have a:=congrArg Prod.fst e;have b:=congrArg Prod.snd e
  change (d.sol p).1-(0+p.1 • (d.Aη (d.sol p).1+d.B (d.sol p).2)+p.2 • d.Az (d.sol p).1)=_ at a
  change (d.sol p).2-(d.B (d.sol p).1+p.1 • d.Aη (d.sol p).2+p.2 • d.Az (d.sol p).2)=_ at b
  have split: p.1 • (d.Aη (d.sol p).1+d.B (d.sol p).2)=p.1 • d.Aη (d.sol p).1+p.1 • d.B (d.sol p).2:=by
    apply ContinuousMap.ext;intro u;change p.1*(_+_)=p.1*_+p.1*_;ring
  rw [split] at a;dsimp only;constructor
  · exact (sub_eq_iff_eq_add.mp a).trans (by dsimp [InverseData.rhs];abel)
  · exact (sub_eq_iff_eq_add.mp b).trans (by dsimp [InverseData.rhs];abel)

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd

noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd

def InverseData.sheet (d:InverseData) (p:Param) (t:ℂ):X:=(d.sol p).1+t • (d.sol p).2
def InverseData.drive (d:InverseData) (p:Param) (t:ℂ):X:=
  (5/12*p.1) • (1:X)+(2*p.2) • d.β-t • coordinate

theorem InverseData.sheet_equation (d:InverseData):∀ᶠp in 𝓝 (0:Param),∀t:ℂ,t^2=p.1 →
    let Y:=d.sheet p t
    Y= -d.H ((d.drive p t)*(1-primitive Y)+(2*p.2) • Y):=by
  filter_upwards [d.doublet] with p eq;intro t tp
  obtain ⟨e,o⟩:=eq
  let P:=d.sheet p t
  have r:P= (-(5/12*p.1) • d.H 1-(2*p.2) • d.H d.β+t • d.H coordinate)+
      p.1 • d.Aη P+p.2 • d.Az P+t • d.B P:=by
    calc P = _ + t • _ := congrArg₂ (fun a b:X=>a+t • b) e o
         _ = _:=by
           unfold P InverseData.sheet
           simp only [map_add,map_smul,smul_add,smul_smul,smul_sub]
           rw [←tp];module
  change P=_
  refine r.trans ?_
  change (-(5/12*p.1) • d.H 1-(2*p.2) • d.H d.β+t • d.H coordinate)+
      p.1 • ((5/12:ℂ) • d.H (primitive P))+p.2 • ((2:ℂ) • (d.H (d.β*primitive P)-d.H P))+
      t • (-(d.H (coordinate*primitive P)))=
    -(d.H (((5/12*p.1) • (1:X)+(2*p.2) • d.β-t • coordinate)*(1-primitive P)+(2*p.2) • P))
  simp only [add_mul,sub_mul,mul_sub,smul_mul_assoc,mul_one,one_mul,map_add,map_smul,
    map_sub,map_neg,smul_neg,smul_add,smul_sub,smul_smul]
  module

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
