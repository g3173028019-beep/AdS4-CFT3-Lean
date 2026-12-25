import AdS4CFT3.HydroElectricRNDyonicUniformOddKernel
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Tactic.Module
/-!
# Solving both ingoing axial branches directly on the physical (η,z) chart

With χ=12/5, k²=−χ+5η/12, s=χ/2+z, c=χ+t and t²=η, write Y=φ(1−J P)
with J the radial primitive to the horizon. The exact horizon-regular
equation reads P=−H[(5η/12+2zβ−tu)(1−JP)+2zP].
The doublet P=Pₑ+tPₒ is solved *before* any normalization by a
possibly vanishing boundary Robin source. Its central coupling is
strictly triangular and nilpotent, so the bounded inverse exists on
an open complex neighborhood including the branch collision itself.
-/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
abbrev Pair:=X × X
abbrev EPair:=Pair →L[ℂ] Pair
abbrev Param:=ℂ × ℂ

structure InverseData where
  H : EndX
  β : X

def InverseData.Aη (d:InverseData):EndX:=(5/12:ℂ) • d.H.comp primitive
def InverseData.Az (d:InverseData):EndX:=(2:ℂ) • ((d.H.comp (mult d.β)).comp primitive-d.H)
def InverseData.B (d:InverseData):EndX:= -((d.H.comp (mult coordinate)).comp primitive)

def fstX:=ContinuousLinearMap.fst ℂ X X
def sndX:=ContinuousLinearMap.snd ℂ X X

def InverseData.T0 (d:InverseData):EPair:=(0:Pair→L[ℂ]X).prod (d.B.comp fstX)
def InverseData.Tη (d:InverseData):EPair:=
  (d.Aη.comp fstX+d.B.comp sndX).prod (d.Aη.comp sndX)
def InverseData.Tz (d:InverseData):EPair:=(d.Az.comp fstX).prod (d.Az.comp sndX)

def InverseData.T (d:InverseData) (p:Param):EPair:=d.T0+p.1 • d.Tη+p.2 • d.Tz
def InverseData.rhs (d:InverseData) (p:Param):Pair:=
  (-(5/12*p.1) • d.H 1-(2*p.2) • d.H d.β,d.H coordinate)

def InverseData.system (d:InverseData) (p:Param):EPair:=1-d.T p
def InverseData.sol (d:InverseData) (p:Param):Pair:=Ring.inverse (d.system p) (d.rhs p)

lemma InverseData.triangular (d:InverseData):d.T0*d.T0=0:=by
  apply ContinuousLinearMap.ext;intro x;apply Prod.ext
  · rfl
  · change d.B 0=0;exact map_zero _

lemma InverseData.system_zero (d:InverseData):d.system 0=1-d.T0:=by
  change 1-(d.T0+(0:ℂ) • d.Tη+(0:ℂ) • d.Tz)=1-d.T0
  apply ContinuousLinearMap.ext;intro x
  apply Prod.ext <;> apply ContinuousMap.ext <;> intro u
  · change x.1 u-((d.T0 x).1 u+(0:ℂ)*(d.Tη x).1 u+0*(d.Tz x).1 u)=x.1 u-(d.T0 x).1 u;ring
  · change x.2 u-((d.T0 x).2 u+(0:ℂ)*(d.Tη x).2 u+0*(d.Tz x).2 u)=x.2 u-(d.T0 x).2 u;ring

lemma InverseData.centralUnit (d:InverseData):IsUnit (d.system 0):=by
  rw [d.system_zero]
  have z (x:Pair):d.T0 (d.T0 x)=0:=congrArg (fun F:EPair=>F x) d.triangular
  refine ⟨⟨1-d.T0,1+d.T0,?_,?_⟩,rfl⟩
  · apply ContinuousLinearMap.ext;intro x
    change x+d.T0 x-d.T0 (x+d.T0 x)=x;rw [map_add,z];abel
  · apply ContinuousLinearMap.ext;intro x
    change x-d.T0 x+d.T0 (x-d.T0 x)=x;rw [map_sub,z];abel

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
