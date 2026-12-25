import AdS4CFT3.MellinEvenKKPosition2244
/-! # The two physically distinct 2244 Einstein normalization ratios

The mixed matrix entry is G=⟨λ₂λ₄γ_R⟩ in π²-stripped units. A mean
field GFFT *norm* a₂₂=⟨λ₂²⟩ or a₄₄=⟨λ₄²⟩ is not a mixed matrix element.
The full [0040] position-space column and the independent Y₁₁/singlet
Mellin columns agree on the absolute G. When forming the four-charge
Parseval sum, G/a₄₄, not G/a₂₂, multiplies the second tree.
The two are related by an explicit spin-dependent ratio. -/
namespace AdS4CFT3.MellinEvenKKGravityUnits
open Real MellinTwistFourOPE MellinMixedPair MellinMixedPhysical
noncomputable section
def elasticRatio (j:ℕ):ℝ:=matrix j/(a4 j:ℝ)
def intermediateRatio (j:ℕ):ℝ:=matrix j/(a44 j:ℝ)
theorem ratios (j:ℕ):elasticRatio j=mixing j ∧
    intermediateRatio j=7*mixing j/((2*(j:ℝ)+3)*(2*j+11)):=by
  have a:0<(a4 j:ℝ):=by exact_mod_cast (MellinTwistFourSpectrum.positive j).2
  unfold elasticRatio intermediateRatio matrix;rw [ff_ratio];push_cast
  constructor <;>field_simp [a.ne',show 2*(j:ℝ)+3≠0 by positivity,show 2*(j:ℝ)+11≠0 by positivity] <;>ring
theorem low:elasticRatio 0=29568 ∧ elasticRatio 2=13728 ∧
    intermediateRatio 0=6272 ∧ intermediateRatio 2=4576/5:=by
  rw [(ratios 0).1,(ratios 2).1,(ratios 0).2,(ratios 2).2];norm_num [mixing]
theorem source (a₀ a₂:ℂ)(r₀:MellinEvenKKPosition2244.measured 0=(MellinEvenKKPosition2244.W 0:ℂ)*a₀)
    (r₂:MellinEvenKKPosition2244.measured 2=(MellinEvenKKSL2Dual.jet 3 0 2:ℂ)*
      (MellinEvenKKPosition2244.W 0:ℂ)*a₀+(MellinEvenKKPosition2244.W 2:ℂ)*a₂):
    a₀/(a44 0:ℂ)=6272 ∧ a₂/(a44 2:ℂ)=4576/5:=by
  rw [(MellinEvenKKPosition2244.independent a₀ a₂ r₀ r₂).1,(MellinEvenKKPosition2244.independent a₀ a₂ r₀ r₂).2]
  have q:=low.2.2;unfold intermediateRatio at q
  have z:=congrArg (fun u:ℝ=>(u:ℂ)) q.1;have y:=congrArg (fun u:ℝ=>(u:ℂ)) q.2
  push_cast at z y;exact ⟨z,y⟩
#print axioms source
end
end AdS4CFT3.MellinEvenKKGravityUnits
