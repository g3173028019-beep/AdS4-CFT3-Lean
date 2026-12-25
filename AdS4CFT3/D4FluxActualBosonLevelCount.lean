import AdS4CFT3.D4FluxActualBosonAngularRankJoin

/-! # Independently counted genuine bosonic KK modes at each supermultiplet level

Use the standard four-dimensional on-shell helicities
(two massless spin-two or spin-one polarizations, five
massive spin-two, three massive vector, one scalar).
The nine angular branches below are actual Haar harmonic
layers:

  external graviton: scalar degree N;
  light metric/flux vector: one-form source degree N;
  uncoupled C3 vector: two-form source degree N−1;
  heavy metric/flux vector: one-form source degree N−2;
  light trace/six-form scalar: scalar degree N+2;
  light pseudoscalar: negative curl source degree N;
  internal TT scalar: genuine TT degree N;
  heavy pseudoscalar: positive curl source degree N−2;
  breathing trace/six-form scalar: scalar degree N−2.

The lower cutoffs N≥1 or N≥2 are the actual angular
degrees/physical kinetic cutoffs verified in the individual
local KK branches. The familiar 128 h_N bosonic count
is now a conclusion of these real angular ranks, not
computed from a prescribed list of SO(8) dimensions.
The local external helicity counts remain standard physics
input; no nonlinear state counting is inferred.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualBosonLevelCount
open D4FluxActualBosonAngularRankJoin
open D4FluxActualClosedFormAllGradeDimension (harmonicPoly)
open D4FluxActualFormPhysicalHelicityRank (sphereMultiplicity)

def polarSpinTwo (N:ℕ):ℚ:=if N=0 then 2 else 5
def polarLightVector (N:ℕ):ℚ:=if N=0 then 2 else 3

def graviton (N:ℕ):ℚ:=polarSpinTwo N*scalar N
def vectorLight (N:ℕ):ℚ:=polarLightVector N*coOne N
def vectorC3 (N:ℕ):ℚ:=if 1≤N then 3*coTwo (N-1) else 0
def vectorHeavy (N:ℕ):ℚ:=if 2≤N then 3*coOne (N-2) else 0
def scalarLight (N:ℕ):ℚ:=scalar (N+2)
def pseudoLight (N:ℕ):ℚ:=coThree N false
def scalarTT (N:ℕ):ℚ:=tensor N
def pseudoHeavy (N:ℕ):ℚ:=if 2≤N then coThree (N-2) true else 0
def scalarHeavy (N:ℕ):ℚ:=if 2≤N then scalar (N-2) else 0
def physicalBoson (N:ℕ):ℚ:=
  graviton N+vectorLight N+vectorC3 N+vectorHeavy N+
    scalarLight N+pseudoLight N+scalarTT N+pseudoHeavy N+scalarHeavy N

theorem ground_fields:
    graviton 0=2∧vectorLight 0=56∧vectorC3 0=0∧vectorHeavy 0=0∧
    scalarLight 0=35∧pseudoLight 0=35∧scalarTT 0=0∧pseudoHeavy 0=0∧scalarHeavy 0=0:=by
  norm_num [graviton,vectorLight,vectorC3,vectorHeavy,scalarLight,pseudoLight,scalarTT,
    pseudoHeavy,scalarHeavy,polarSpinTwo,polarLightVector,scalar_formula,one_formula,
    three_formula,tensor_low (by decide:0<2),harmonicPoly,sphereMultiplicity]
theorem ground_actual_count:physicalBoson 0=128:=by
  rcases ground_fields with ⟨a,b,c,d,e,f,g,h,i⟩
  rw [physicalBoson,a,b,c,d,e,f,g,h,i]
  norm_num
theorem first_excited_count:physicalBoson 1=1024:=by
  norm_num [physicalBoson,graviton,vectorLight,vectorC3,vectorHeavy,scalarLight,pseudoLight,scalarTT,
    pseudoHeavy,scalarHeavy,polarSpinTwo,polarLightVector,scalar_formula,one_formula,two_formula,
    three_formula,tensor_low (by decide:1<2),harmonicPoly,sphereMultiplicity]
theorem massive_actual_count (n:ℕ):physicalBoson (n+2)=128*harmonicPoly (n+2):=by
  unfold physicalBoson graviton vectorLight vectorC3 vectorHeavy scalarLight pseudoLight scalarTT
    pseudoHeavy scalarHeavy polarSpinTwo polarLightVector
  simp only [if_neg (by omega:n+2≠0),if_pos (by omega:1≤n+2),if_pos (by omega:2≤n+2),
    show n+2-1=n+1 by omega,show n+2-2=n by omega,
    scalar_formula,one_formula,two_formula,three_formula,tensor_formula]
  unfold harmonicPoly sphereMultiplicity
  push_cast
  ring
theorem complete_actual_boson_count (N:ℕ):physicalBoson N=128*harmonicPoly N:=by
  rcases N with _|N
  · rw [ground_actual_count];norm_num [harmonicPoly]
  rcases N with _|N
  · rw [first_excited_count];norm_num [harmonicPoly]
  change physicalBoson (N+2)=128*harmonicPoly ((N+2:ℕ):ℚ)
  rw [Nat.cast_add,Nat.cast_ofNat]
  exact massive_actual_count N
end D4FluxActualBosonLevelCount
#print axioms AdS4CFT3.D4FluxActualBosonLevelCount.complete_actual_boson_count
