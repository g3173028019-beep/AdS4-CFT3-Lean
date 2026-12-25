import AdS4CFT3.D4FluxActualRawCurvaturePairIso

/-! # Exact raw curvature and symmetric Ricci coordinate ranks

Ordered distinct pairs of eight axes have cardinal 28.
The symmetric pair-matrix coordinates are its ordered weak
pairs, of cardinal 406. The symmetric Ricci matrix coordinates
have cardinal 36. The finite cardinal checks are on actual
concrete index subtypes, and each rank is transferred by
the proven linear coordinate equivalence. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualCurvatureRawRank
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualOrderedPairLinearAlgebra
open D4FluxActualRawCurvaturePairIso
set_option maxRecDepth 4000
set_option maxHeartbeats 300000
local instance :Fintype Pair:=inferInstanceAs (Fintype {p:Axis×Axis//p.1<p.2})
local instance :Fintype (Upper Axis):=inferInstanceAs (Fintype {p:Axis×Axis//p.1≤p.2})
local instance :Fintype (Upper Pair):=inferInstanceAs (Fintype {p:Pair×Pair//p.1≤p.2})
theorem pair_card:Fintype.card Pair=28:=by decide
theorem ricci_card:Fintype.card (Upper Axis)=36:=by decide
theorem raw_card:Fintype.card (Upper Pair)=406:=by decide
theorem raw_rank:Module.finrank ℂ raw=406:=by
  rw [rawEquiv.finrank_eq,symEquiv.finrank_eq,Module.finrank_fintype_fun_eq_card,raw_card]
theorem symmetric_rank:Module.finrank ℂ (sym Axis)=36:=by
  rw [symEquiv.finrank_eq,Module.finrank_fintype_fun_eq_card,ricci_card]
end D4FluxActualCurvatureRawRank
#print axioms AdS4CFT3.D4FluxActualCurvatureRawRank.raw_rank
