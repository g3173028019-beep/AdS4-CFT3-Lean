import AdS4CFT3.D4FluxActualBosonLevelCount
import AdS4CFT3.D4FluxActualMetricVectorWeakTower
import AdS4CFT3.D4FluxActualC3VectorProcaTower
import AdS4CFT3.D4FluxActualScalarKKPhysicalJoin
import AdS4CFT3.D4FluxActualLensCurlMassDictionary

/-! # Common OSp level for the nine genuine bosonic KK branches

Each branch already has an actual angular weak spectrum and
a checked local mass residual. Re-index these true angular
degrees at a common multiplet level N and verify the
standard boundary energies against those mass equations.
The energy shifts are conclusions of the mass formulas;
the light trace-flux branch uses the specified BPS boundary
condition (not inferred from its mass alone). The external
spin-one and spin-two mass relations and polarization counts
are standard local AdS physics inputs. No nonlinear 11d
consistent truncation or SCFT equivalence is asserted.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualBosonBoundaryDictionary
open D4FluxActualBosonAngularRankJoin (scalar coOne coTwo coThree tensor tensor_low)
open D4FluxActualBosonLevelCount
open D4FluxActualMetricVectorFluxMixing (light heavy lightDelta heavyDelta light_boundary heavy_boundary)
open D4FluxActualC3VectorProcaTower (standard_boundary)
open D4FluxActualScalarWeakLensTower (eigen)
open D4FluxActualTensorFreundRubinMass (massSq delta)
open D4FluxKKTraceFluxScalarMixing (ms mt kinetic)
open D4FluxActualRoundThreeFormMassLayerComplete (mass)
def dimensionlessMass (n:ℕ) (h:Bool):ℝ:=
  if h then ((n:ℝ)+4)*(n+10)/4 else ((n:ℝ)+4)*(n-2)/4
theorem pseudo_mass_complex (n:ℕ) (h:Bool):(dimensionlessMass n h:ℂ)=mass n h:=by
  cases h <;>simp only [dimensionlessMass,mass,if_pos,if_neg,Bool.false_eq_true] <;>push_cast <;>ring

inductive Branch
  | graviton | vectorLight | vectorC3 | vectorHeavy | scalarLight
  | pseudoLight | tensorScalar | pseudoHeavy | scalarHeavy
  deriving DecidableEq, Fintype

def cutoff : Branch→ℕ
  | .vectorC3=>1
  | .vectorHeavy | .tensorScalar | .pseudoHeavy | .scalarHeavy=>2
  | _=>0
def allowed (N:ℕ) (b:Branch):Prop:=cutoff b≤N
instance (N:ℕ) (b:Branch):Decidable (allowed N b):=inferInstanceAs (Decidable (cutoff b≤N))
def spin : Branch→ℕ
  | .graviton=>2
  | .vectorLight | .vectorC3 | .vectorHeavy=>1
  | _=>0
def actualAngularRank (N:ℕ) : Branch→ℚ
  | .graviton=>scalar N
  | .vectorLight=>coOne N
  | .vectorC3=>coTwo (N-1)
  | .vectorHeavy=>coOne (N-2)
  | .scalarLight=>scalar (N+2)
  | .pseudoLight=>coThree N false
  | .tensorScalar=>tensor N
  | .pseudoHeavy=>coThree (N-2) true
  | .scalarHeavy=>scalar (N-2)
def actualMass (N:ℕ):Branch→ℝ
  | .graviton=>eigen N/4
  | .vectorLight=>light N/4
  | .vectorC3=>D4FluxTwoFormConeHarmonics.mass N
  | .vectorHeavy=>heavy (N-2)/4
  | .scalarLight=>ms (N+2)/4
  | .pseudoLight=>dimensionlessMass N false
  | .tensorScalar=>massSq N
  | .pseudoHeavy=>dimensionlessMass (N-2) true
  | .scalarHeavy=>mt (N-2)/4
def actualEnergy (N:ℕ):Branch→ℝ
  | .graviton=>3+(N:ℝ)/2
  | .vectorLight=>lightDelta N
  | .vectorC3=>3+(N:ℝ)/2
  | .vectorHeavy=>heavyDelta (N-2)
  | .scalarLight=>((N+2:ℕ):ℝ)/2
  | .pseudoLight=>((N:ℝ)+4)/2
  | .tensorScalar=>delta N
  | .pseudoHeavy=>(((N-2:ℕ):ℝ)+10)/2
  | .scalarHeavy=>6+((N-2:ℕ):ℝ)/2
def energyShift:Branch→ℕ
  | .graviton=>6
  | .vectorLight=>4
  | .vectorC3=>6
  | .vectorHeavy=>8
  | .scalarLight=>2
  | .pseudoLight=>4
  | .tensorScalar=>6
  | .pseudoHeavy=>8
  | .scalarHeavy=>10
theorem energy_level (N:ℕ) (b:Branch) (h:allowed N b):
    actualEnergy N b=((N:ℝ)+energyShift b)/2:=by
  cases b <;>simp only [actualEnergy,energyShift,allowed,cutoff] at * <;>
    simp only [lightDelta,heavyDelta,delta,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub h] <;>ring
theorem actual_mass_relation (N:ℕ) (b:Branch) (h:allowed N b):
    if spin b = 1 then
      (actualEnergy N b-1)*(actualEnergy N b-2)=actualMass N b
    else actualEnergy N b*(actualEnergy N b-3)=actualMass N b:=by
  cases b
  · simp [spin,actualEnergy,actualMass,eigen] <;>ring
  · exact light_boundary N
  · have G:1≤N:=h
    obtain ⟨n,rfl⟩:∃n:ℕ,N=n+1:=⟨N-1,by omega⟩
    have H:(2:ℝ)≤3+((n:ℝ)+1)/2:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have E:=(standard_boundary n (3+((n:ℝ)+1)/2) H).mpr rfl
    simpa [spin,actualEnergy,actualMass,Nat.cast_add] using E
  · exact heavy_boundary (N-2)
  · exact (D4FluxKKTraceFluxScalarMixing.dimensions (N+2) _).1.mpr (Or.inl rfl)
  · simp [spin,actualEnergy,actualMass,dimensionlessMass] <;>ring
  · exact D4FluxActualTensorFreundRubinMass.mass_boundary N
  · simp [spin,actualEnergy,actualMass,dimensionlessMass] <;>ring
  · exact (D4FluxKKTraceFluxScalarMixing.dimensions (N-2) _).2.mpr (Or.inl rfl)

def polarizations (N:ℕ) (b:Branch):ℚ:=
  if b = .graviton then polarSpinTwo N else if b = .vectorLight then polarLightVector N
    else if spin b = 1 then 3 else 1
/-- This is the standard external rule, stated explicitly. The
angular rank is derived from actual harmonic sources. -/
theorem massive_polarizations (N:ℕ) (b:Branch) (h:0<N):
    polarizations N b=(2*(spin b:ℚ)+1):=by
  cases b <;>norm_num [polarizations,polarSpinTwo,polarLightVector,spin,Nat.ne_of_gt h]
def count (N:ℕ) (b:Branch):ℚ:=
  if allowed N b then polarizations N b*actualAngularRank N b else 0
theorem count_graviton (N:ℕ):count N .graviton=graviton N:=by
  simp [count,allowed,cutoff,polarizations,actualAngularRank,graviton]
theorem count_vectorLight (N:ℕ):count N .vectorLight=vectorLight N:=by
  simp [count,allowed,cutoff,polarizations,actualAngularRank,vectorLight]
theorem count_vectorC3 (N:ℕ):count N .vectorC3=vectorC3 N:=by
  simp [count,allowed,cutoff,polarizations,actualAngularRank,spin,vectorC3]
theorem count_vectorHeavy (N:ℕ):count N .vectorHeavy=vectorHeavy N:=by
  simp [count,allowed,cutoff,polarizations,actualAngularRank,spin,vectorHeavy]
theorem count_scalarLight (N:ℕ):count N .scalarLight=scalarLight N:=by
  simp [count,allowed,cutoff,polarizations,actualAngularRank,spin,scalarLight]
theorem count_pseudoLight (N:ℕ):count N .pseudoLight=pseudoLight N:=by
  simp [count,allowed,cutoff,polarizations,actualAngularRank,spin,pseudoLight]
theorem count_tensorScalar (N:ℕ):count N .tensorScalar=scalarTT N:=by
  by_cases H:2≤N
  · simp [count,allowed,cutoff,polarizations,actualAngularRank,spin,scalarTT,H]
  · simp [count,allowed,cutoff,polarizations,actualAngularRank,spin,scalarTT,H,
      tensor_low (by omega: N<2)]
theorem count_pseudoHeavy (N:ℕ):count N .pseudoHeavy=pseudoHeavy N:=by
  simp [count,allowed,cutoff,polarizations,actualAngularRank,spin,pseudoHeavy]
theorem count_scalarHeavy (N:ℕ):count N .scalarHeavy=scalarHeavy N:=by
  simp [count,allowed,cutoff,polarizations,actualAngularRank,spin,scalarHeavy]
/-- All nine actual branches at their common physical level. -/
theorem branch_sum (N:ℕ):count N .graviton+count N .vectorLight+count N .vectorC3+
      count N .vectorHeavy+count N .scalarLight+count N .pseudoLight+
      count N .tensorScalar+count N .pseudoHeavy+count N .scalarHeavy=
    128*D4FluxActualClosedFormAllGradeDimension.harmonicPoly N:=by
  rw [count_graviton,count_vectorLight,count_vectorC3,count_vectorHeavy,count_scalarLight,
    count_pseudoLight,count_tensorScalar,count_pseudoHeavy,count_scalarHeavy]
  exact complete_actual_boson_count N
theorem edge_light_active (N:ℕ):0<kinetic (N+2):=
  (D4FluxKKTraceFluxScalarMixing.active (N+2)).mpr (by omega)
end D4FluxActualBosonBoundaryDictionary
#print axioms AdS4CFT3.D4FluxActualBosonBoundaryDictionary.actual_mass_relation
#print axioms AdS4CFT3.D4FluxActualBosonBoundaryDictionary.branch_sum
