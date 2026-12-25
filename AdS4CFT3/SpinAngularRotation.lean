import AdS4CFT3.MonogenicRestriction
/-! The extrinsic spherical Dirac is equivalently an angular rotation
generator on spinor polynomials. This identity relates the same true
first-order operator to skew rotation integration by parts. -/
noncomputable section
namespace AdS4CFT3.SpinAngularRotation
open HopfClifford SphereSpinConnection RoundSevenDirac SevenSpinPolynomials SpinorFischerSplit MvPolynomial
abbrev W:=SevenSpinPolynomials.Field
def rot (i j:Axis) (F:W):W:=fun s=>AngularCasimir.planeRotation i j (F s)
def raw (F:W):W:=∑ i:Axis,∑ j:Axis,cliff i (cliff j (rot i j F))

theorem rot_value (i j:Axis) (F:W) (n:Vec):value n (rot i j F)=(n i:ℂ) • jet F n j-(n j:ℂ) • jet F n i:=by
  funext s;simp [rot,AngularCasimir.planeRotation,value,scalar,jet,diff]

theorem gamma_pair (i j:Axis) (v:Spinor):gamma i (gamma j v)+gamma j (gamma i v)=(if i=j then (2:ℂ) else 0) • v:=by
  simpa only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply] using LinearMap.congr_fun (clifford_relations i j) v

theorem double_rotation (n:Vec) (J:Jet):
  (∑i:Axis,∑j:Axis,gamma i (gamma j ((n i:ℂ) • J j-(n j:ℂ) • J i)))=
  (2:ℂ) • (slash n (ambient J)-euler n J):=by
  let a:=fun i j:Axis=>(n i:ℂ) • gamma i (gamma j (J j))
  let b:=fun i j:Axis=>(n i:ℂ) • gamma j (gamma i (J j))
  let A:=∑i:Axis,∑j:Axis,a i j
  let B:=∑i:Axis,∑j:Axis,b i j
  have ab (i j:Axis):a i j+b i j=if i=j then (2:ℂ) • ((n i:ℂ) • J i) else 0:=by
    dsimp only [a,b];rw [←smul_add,gamma_pair];by_cases e:i=j
    · subst j;simp only [if_true];rw [smul_comm]
    · simp [e]
  have hab:A+B=(2:ℂ) • euler n J:=by
    dsimp only [A,B];rw [←Finset.sum_add_distrib]
    simp_rw [←Finset.sum_add_distrib,ab];simp [euler,Finset.smul_sum]
  have ha:A=slash n (ambient J):=by
    simp [A,a,slash,ambient,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum];rw [Finset.sum_comm]
  have ev:(∑i:Axis,∑j:Axis,gamma i (gamma j ((n i:ℂ) • J j-(n j:ℂ) • J i)))=A-B:=by
    simp only [map_sub,map_smul,Finset.sum_sub_distrib]
    change A-(∑i:Axis,∑j:Axis,b j i)=A-B
    rw [Finset.sum_comm (f:=fun i j=>b j i)]
  rw [ev,←ha];calc
    A-B=A+A-(A+B):=by abel
    _=(2:ℂ) • (A-euler n J):=by rw [hab,two_smul,two_smul];abel

theorem raw_value (n:Vec) (F:W):value n (raw F)=(2:ℂ) • (slash n (ambient (jet F n))-euler n (jet F n)):=by
  simp only [raw,value_sum,value_cliff,rot_value];exact double_rotation n _

theorem polynomial_ladder {d:ℕ} {F:W} (hh:Hom d F) (hz:dirac F=0):
    raw F=(-2*(d:ℂ)) • F ∧ raw (slashX F)=(2*((d:ℂ)+7)) • slashX F:=by
  constructor
  · apply SevenSpinPolynomials.ext;intro n;rw [raw_value,←value_dirac,hz,value_zero,map_zero,euler_hom hh,value_smul];module
  · apply SevenSpinPolynomials.ext;intro n
    rw [raw_value,←value_dirac,anticomm hh,hz,slash_zero,sub_zero,value_smul,map_smul,←value_X,euler_hom (hom_X hh),value_smul]
    push_cast;module

end AdS4CFT3.SpinAngularRotation
#print axioms AdS4CFT3.SpinAngularRotation.polynomial_ladder
