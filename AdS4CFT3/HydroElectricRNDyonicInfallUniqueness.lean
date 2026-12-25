import AdS4CFT3.HydroElectricRNDyonicOddAnalyticDoublet
/-!
# Uniqueness on each radial eigenchannel near the chaos point

The coupled quotient system yields a holomorphic doublet without
choosing t=√η. Uniqueness of the *single* regular EF solution at fixed
(t,z) is a different statement: it must rule out non-holomorphic
competitors as well. Here it follows from an open neighborhood of the
identity in the bounded operators on C([0,1]), without any analytic
assumption on a competitor.
-/
noncomputable section
open Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd

def cover (q:Param):Param:=(q.1^2,q.2)
def InverseData.sheetSystem (d:InverseData) (q:Param):EndX:=
  1-((q.1^2) • d.Aη+q.2 • d.Az+q.1 • d.B)
def InverseData.sheetSource (d:InverseData) (q:Param):X:=
  -(5/12*q.1^2) • d.H 1-(2*q.2) • d.H d.β+q.1 • d.H coordinate

def InverseData.regularSolution (d:InverseData) (q:Param) (P:X):Prop:=
  P= -(d.H (d.drive (cover q) q.1*(1-primitive P)+(2*q.2) • P))

lemma InverseData.sheet_eq_linear (d:InverseData) (q:Param) (P:X):
    d.regularSolution q P ↔ d.sheetSystem q P=d.sheetSource q:=by
  change (P=_)↔_
  have expand: -(d.H (d.drive (cover q) q.1*(1-primitive P)+(2*q.2) • P))=
      d.sheetSource q+(q.1^2) • d.Aη P+q.2 • d.Az P+q.1 • d.B P:=by
    change -(d.H (((5/12*q.1^2) • (1:X)+(2*q.2) • d.β-q.1 • coordinate)*(1-primitive P)+(2*q.2) • P))=
      (-(5/12*q.1^2) • d.H 1-(2*q.2) • d.H d.β+q.1 • d.H coordinate)+
      q.1^2 • ((5/12:ℂ) • d.H (primitive P))+q.2 • ((2:ℂ) • (d.H (d.β*primitive P)-d.H P))+
      q.1 • (-(d.H (coordinate*primitive P)))
    simp only [add_mul,sub_mul,mul_sub,smul_mul_assoc,mul_one,one_mul,
      map_add,map_smul,map_sub,map_neg,smul_neg,smul_add,smul_sub,smul_smul]
    module
  rw [expand]
  change (P=_ )↔ P-((q.1^2) • d.Aη P+q.2 • d.Az P+q.1 • d.B P)=d.sheetSource q
  constructor <;> intro eq <;> linear_combination (norm:=abel) eq

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 420000 in
lemma InverseData.single_units (d:InverseData):∀ᶠq in 𝓝 (0:Param),IsUnit (d.sheetSystem q):=by
  let A:ℂ→L[ℂ]EndX:=ContinuousLinearMap.toSpanSingleton ℂ d.Aη
  let B:ℂ→L[ℂ]EndX:=ContinuousLinearMap.toSpanSingleton ℂ d.Az
  let C:ℂ→L[ℂ]EndX:=ContinuousLinearMap.toSpanSingleton ℂ d.B
  have x:ContinuousAt (fun q:Param=>A (q.1^2)) 0:=A.continuous.continuousAt.comp (continuousAt_fst.pow 2)
  have y:ContinuousAt (fun q:Param=>B q.2) 0:=B.continuous.continuousAt.comp continuousAt_snd
  have z:ContinuousAt (fun q:Param=>C q.1) 0:=C.continuous.continuousAt.comp continuousAt_fst
  have cs:ContinuousAt d.sheetSystem 0:=continuousAt_const.sub ((x.add y).add z)
  have e:d.sheetSystem 0=1:=by
    apply ContinuousLinearMap.ext;intro v;apply ContinuousMap.ext;intro u
    change v u-((0:ℂ)^2*d.Aη v u+0*d.Az v u+0*d.B v u)=v u;ring
  have op:IsOpen {T:EndX|IsUnit T}:=Units.isOpen (R:=EndX)
  have good:IsUnit (d.sheetSystem 0):=by rw [e];exact isUnit_one
  have m:{T:EndX|IsUnit T}∈𝓝 (d.sheetSystem 0):=op.mem_nhds good
  exact cs.tendsto.eventually m

theorem InverseData.single_unique (d:InverseData):∀ᶠq in 𝓝 (0:Param),∀P:X,
    d.regularSolution q P ↔ P=d.sheet (cover q) q.1:=by
  have co:ContinuousAt cover 0:=(continuousAt_fst.pow 2).prodMk continuousAt_snd
  have c0:cover 0=0:=by simp [cover]
  have cv:Tendsto cover (𝓝 0) (𝓝 0):=by simpa only [c0] using co.tendsto
  filter_upwards [d.single_units,cv.eventually d.sheet_equation] with q U solved
  have cand:d.regularSolution q (d.sheet (cover q) q.1):=solved q.1 rfl
  have eq: d.sheetSystem q (d.sheet (cover q) q.1)=d.sheetSource q:=
    (d.sheet_eq_linear q _).mp cand
  intro P;constructor
  · intro rp
    have hp: d.sheetSystem q P=d.sheetSystem q (d.sheet (cover q) q.1):=
      ((d.sheet_eq_linear q P).mp rp).trans eq.symm
    have same:=congrArg (fun x:X=>Ring.inverse (d.sheetSystem q) x) hp
    change (Ring.inverse (d.sheetSystem q)*d.sheetSystem q) P=
      (Ring.inverse (d.sheetSystem q)*d.sheetSystem q) _ at same
    rw [Ring.inverse_mul_cancel _ U] at same;exact same
  · rintro rfl;exact cand

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
