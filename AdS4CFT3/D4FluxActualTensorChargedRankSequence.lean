import AdS4CFT3.D4FluxActualTensorReynoldsRank
import AdS4CFT3.D4FluxActualTensorHopfGroup
import AdS4CFT3.D4FluxActualTensorRankMapInstances
import AdS4CFT3.D4FluxActualTensorCompleteRank

/-! # Exact true tensor differential ranks in every cyclic residue

The actual scalar, vector and symmetric tensor harmonic actions
restrict the genuine Hopf pullback. The trace, tensor divergence,
vector divergence and tensor normal maps intertwine them. Their
ordinary surjectivity now yields exact residue-wise rank-nullity
after finite Reynolds restriction. In particular this needs no
assumption about the irreducible tensor character.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorChargedRankSequence
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorHarmonicCoordinates
open D4FluxActualTensorRankMaps
open D4FluxActualTensorHighestHopfCharacter (tensorTurn vTurn)
open D4FluxActualFormHopfPullback (polyRotate)
open D4FluxActualTensorNullHopfCharacter (tensorTurnLin vTurnLin)
open D4FluxActualTensorHopfGroup
open D4FluxActualTensorHopfContractions
open D4FluxActualTensorHopfDifferential
open D4FluxActualTensorExactReynolds
open D4FluxActualTensorReynoldsRank
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 3000

def scalarAction (n:ℕ):Circle (H n) where
  turn t:=
    { toFun:=fun f=>⟨polyRotate t f.1,(H_mem _ _).mpr (scalar_harmonic_equiv t ((H_mem _ _).mp f.2))⟩
      map_add':=fun f g=>Subtype.ext (map_add (polyRotate t) _ _)
      map_smul':=fun a f=>Subtype.ext (map_smul (polyRotate t) _ _) }
  zero f:=Subtype.ext (poly_zero f.1)
  add t s f:=Subtype.ext (poly_add t s f.1)
  period t f:=Subtype.ext (poly_period t f.1)
def vectorAction (n:ℕ):Circle (V n) where
  turn t:=
    { toFun:=fun v=>⟨vTurn t v.1,(V_mem _ _).mpr (v_harmonic_equiv t ((V_mem _ _).mp v.2))⟩
      map_add':=fun v w=>Subtype.ext (map_add (vTurnLin t) _ _)
      map_smul':=fun a v=>Subtype.ext (map_smul (vTurnLin t) _ _) }
  zero v:=Subtype.ext (vector_zero v.1)
  add t s v:=Subtype.ext (vector_add t s v.1)
  period t v:=Subtype.ext (vector_period t v.1)
def symAction (n:ℕ):Circle (SH n) where
  turn t:=
    { toFun:=fun T=>⟨tensorTurn t T.1,⟨tensor_harmonic_equiv t T.2.1,tensor_sym_equiv t T.2.2⟩⟩
      map_add':=fun T U=>Subtype.ext (map_add (tensorTurnLin t) _ _)
      map_smul':=fun a T=>Subtype.ext (map_smul (tensorTurnLin t) _ _) }
  zero T:=Subtype.ext (tensor_zero T.1)
  add t s T:=Subtype.ext (tensor_add t s T.1)
  period t T:=Subtype.ext (tensor_period t T.1)
theorem trace_intertwines (n:ℕ) (t:ℝ) (T:SH n):
    traceMap n ((symAction n).turn t T)=(scalarAction n).turn t (traceMap n T):=
  Subtype.ext (tensor_trace_equiv t T.1)
theorem vecDiv_intertwines (n:ℕ) (t:ℝ) (v:V (n+1)):
    vecDivMap n ((vectorAction (n+1)).turn t v)=(scalarAction n).turn t (vecDivMap n v):=
  Subtype.ext (scalar_div_equiv t v.1)
def stfAction (n:ℕ):Circle (STF n):=
  kerCircle (symAction n) (scalarAction n) (traceMap n) (trace_intertwines n)
def vdAction (n:ℕ):Circle (VD n):=
  kerCircle (vectorAction (n+1)) (scalarAction n) (vecDivMap n) (vecDiv_intertwines n)
theorem tensorDiv_intertwines (n:ℕ) (t:ℝ) (T:STF (n+2)):
    tensorDivMap n ((stfAction (n+2)).turn t T)=(vectorAction (n+1)).turn t (tensorDivMap n T):=
  Subtype.ext (funext (tensor_div_equiv t (STFField _ T)))
def sdAction (n:ℕ):Circle (SD n):=
  kerCircle (stfAction (n+2)) (vectorAction (n+1)) (tensorDivMap n) (tensorDiv_intertwines n)
theorem normal_intertwines (n:ℕ) (t:ℝ) (T:SD n):
    normalMap n ((sdAction n).turn t T)=(vdAction (n+2)).turn t (normalMap n T):=
  Subtype.ext (Subtype.ext (funext (tensor_normal_equiv t (SDField _ T))))
def ttAction (n:ℕ):Circle (TTKer n):=
  kerCircle (sdAction n) (vdAction (n+2)) (normalMap n) (normal_intertwines n)

def hs (n k:ℕ) (m:ℤ):ℕ:=Module.finrank ℂ (fixed (scalarAction n) k m)
def hv (n k:ℕ) (m:ℤ):ℕ:=Module.finrank ℂ (fixed (vectorAction n) k m)
def ht (n k:ℕ) (m:ℤ):ℕ:=Module.finrank ℂ (fixed (symAction n) k m)
def htt (n k:ℕ) (m:ℤ):ℕ:=Module.finrank ℂ (fixed (ttAction n) k m)
theorem quotient_kernel_count (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ):
    htt n k m+hv (n+1) k m+hv (n+3) k m=ht (n+2) k m:=by
  -- The scalar trace rank and scalar-vector divergence target
  -- are the same charged degree-(n+2) scalar space, so they
  -- cancel exactly in the alternating rank sequence.
  have T:=quotient_rank_add (symAction (n+2)) (scalarAction (n+2)) (traceMap (n+2))
    (trace_intertwines (n+2)) (trace_surj (n+2)) hk m
  have S:=quotient_rank_add (stfAction (n+2)) (vectorAction (n+1)) (tensorDivMap n)
    (tensorDiv_intertwines n) (tensorDiv_surj n) hk m
  have V:=quotient_rank_add (vectorAction (n+3)) (scalarAction (n+2)) (vecDivMap (n+2))
    (vecDiv_intertwines (n+2)) (vecDiv_surj (n+2)) hk m
  have N:=quotient_rank_add (sdAction n) (vdAction (n+2)) (normalMap n)
    (normal_intertwines n) (normalMap_surj n) hk m
  change hs (n+2) k m+Module.finrank ℂ (fixed (stfAction (n+2)) k m)=ht (n+2) k m at T
  change hv (n+1) k m+Module.finrank ℂ (fixed (sdAction n) k m)=
    Module.finrank ℂ (fixed (stfAction (n+2)) k m) at S
  change hs (n+2) k m+Module.finrank ℂ (fixed (vdAction (n+2)) k m)=hv (n+3) k m at V
  change Module.finrank ℂ (fixed (vdAction (n+2)) k m)+htt n k m=
    Module.finrank ℂ (fixed (sdAction n) k m) at N
  -- The identical scalar representation cancels between the two sequences.
  omega
end D4FluxActualTensorChargedRankSequence
#print axioms AdS4CFT3.D4FluxActualTensorChargedRankSequence.quotient_kernel_count
