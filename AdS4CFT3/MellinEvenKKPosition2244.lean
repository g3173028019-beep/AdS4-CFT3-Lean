import AdS4CFT3.MellinEvenKKDbAngular
import AdS4CFT3.MellinEvenKKDescendantKinematics
import AdS4CFT3.MellinMixedPhysical
/-! # Independent 2244 position-space measurement in the [0040] irrep

The source is the p=4 entry of sugra22ppPOS in the ACR 2107.10274v4
ancillary 3dnotebook.nb, sha256 bea8df9e56f5d419430017003549592936ba26e164c008c46ac977857bf70511,
plus its Appendix A D-bar log series. We strip π^(−2). Unlike the
previous Y₁₁ and singlet Mellin channels, every [0040] long superblock
has exactly one conformal block, CLPY (C.28). This gives a separate
absolute weighted-normalization check at both spins, without fitting
an anomalous dimension or using a pretabulated gravity column. -/
namespace AdS4CFT3.MellinEvenKKPosition2244
open Finset MellinEvenKKDbAngular MellinEvenKKMackQ MellinEvenKKDescendantKinematics
noncomputable section
def T : Fin 11→Term:=![
    ⟨2,8,2,1,0,32,0,-1/2⟩ /- D̄(1,4,0,3) -/,
    ⟨6,8,2,3,0,32,0,-1/2⟩ /- D̄(3,4,-2,3) -/,
    ⟨4,8,2,2,0,64,0,-1/2⟩ /- D̄(2,4,-1,3) -/,
    ⟨2,7,2,3,0,-512/3,1,-1/2⟩ /- D̄(1,7/2,-2,1/2) -/,
    ⟨2,8,2,2,0,256/3,0,-1/2⟩ /- D̄(1,4,-1,2) -/,
    ⟨4,8,2,3,0,256/3,0,-1/2⟩ /- D̄(2,4,-2,2) -/,
    ⟨2,8,2,3,0,512/3,0,-1/2⟩ /- D̄(1,4,-2,1) -/,
    ⟨12,2,2,3,3,32,0,-1/2⟩ /- D̄(6,1,-2,3) -/,
    ⟨8,2,2,3,3,320,0,-1/2⟩ /- D̄(4,1,-2,1) -/,
    ⟨10,2,2,3,3,-640/3,0,-1/2⟩ /- D̄(5,1,-2,2) -/,
    ⟨2,7,7,3,1/2,-512/3,1,-3⟩ /- D̄(1,7/2,1/2,-2) -/]
theorem admissible:∀i:Fin 11,Good (T i):=by decide +kernel
def taylor (t:Term)(n:ℕ):ℂ:=∑k∈range (n+1),(r t.e (n-k)/(n-k).factorial:ℚ) * integral t k
def taylorQ (t:Term)(n:ℕ):ℚ:=∑k∈range (n+1),r t.e (n-k)/(n-k).factorial*num t k
def measured (n:ℕ):ℂ:=∑i:Fin 11,taylor (T i) n
def measuredQ (n:ℕ):ℚ:=∑i:Fin 11,taylorQ (T i) n
theorem actual (n:ℕ):measured n=(measuredQ n:ℂ):=by
  simp only [measured,measuredQ,taylor,taylorQ,Rat.cast_sum,Rat.cast_mul]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro t _;rw [(angular _ (admissible i) _).2]
/-- CLPY (C.28) Y₂₂ coefficient at Δ=4+j multiplied by the
Δ+4 conformal-block normalization and the log derivative 1/2. -/
def W (j:ℕ):ℚ:=let l:ℚ:=j;let d:ℚ:=4+l;
  nrm (8+j) j*(128*(d-l+1)*(d-l-1)*(d+l)*(d+l+2)/(3*(d-l+2)*(d-l)*(d+l+1)*(d+l+3)))/2
theorem rows :measuredQ 0=32/21 ∧ measuredQ 1=64/21 ∧ measuredQ 2=1280/297 ∧
    W 0=1/7168 ∧ W 2=25/6488064 ∧ MellinEvenKKSL2Dual.jet 3 0 2=25/9:=by decide +kernel
/-- The OPE- and GFFT-weighted matrix entries, not normalized eigenvalues.
The two Taylor-row hypotheses are the standard [0040] perturbative OPE. -/
theorem infer (a₀ a₂:ℂ)(r₀:measured 0=(W 0:ℂ)*a₀)
    (r₂:measured 2=(MellinEvenKKSL2Dual.jet 3 0 2:ℂ)*(W 0:ℂ)*a₀+(W 2:ℂ)*a₂):
    a₀=32768/3 ∧ a₂=2097152/105:=by
  obtain ⟨u,_,v,w,y,z⟩:=rows
  rw [actual,u,w] at r₀;rw [actual,v,z,w,y] at r₂;push_cast at r₀ r₂
  constructor
  · linear_combination -7168*r₀
  · linear_combination (norm:=ring) (6488064/9)*r₀-(6488064/25)*r₂
theorem independent (a₀ a₂:ℂ)(r₀:measured 0=(W 0:ℂ)*a₀)
    (r₂:measured 2=(MellinEvenKKSL2Dual.jet 3 0 2:ℂ)*(W 0:ℂ)*a₀+(W 2:ℂ)*a₂):
    a₀=(MellinMixedPhysical.matrix 0:ℂ) ∧ a₂=(MellinMixedPhysical.matrix 2:ℂ):=by
  have h:=infer a₀ a₂ r₀ r₂
  rw [h.1,h.2];norm_num [MellinMixedPhysical.matrix,MellinMixedPair.mixing,MellinTwistFourOPE.a4,
    MellinTwistFourOPE.hf,Nat.factorial,Nat.doubleFactorial]
#print axioms independent
end
end AdS4CFT3.MellinEvenKKPosition2244
