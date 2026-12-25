import AdS4CFT3.MellinMixedScalar
import AdS4CFT3.MellinMixedPair
/-! # Elastic + inelastic Witten trees determine the twist-four highest log
In g=1/(π²c_T) units, the two tree-level amplitudes are measured independently
by Barnes quadrature. The physical interfaces are the normalized common Y₁₁
superblock projection and the complete two-dimensional even-p double-trace
space at twist four (k=2). No mixed anomalous OPE datum is assumed. -/
namespace AdS4CFT3.MellinMixedPhysical
open Real BarnesFirst MellinAllSpin MellinProjection MellinMixedPair MellinTwistFourOPE
open MellinOneLoopGravity MellinMixedBarnes
noncomputable section
def integrated (j:ℕ):ℂ:=∑k∈Finset.range (j+3),(anti (j+3) k:ℂ)*B (MellinMixedBarnes.point (j+2-k))
def matrix (j:ℕ):ℝ:=(a4 j:ℝ)*mixing j
def second (j:ℕ):ℝ:=(a4 j:ℝ)*(mean₄ j:ℝ)^2+matrix j^2/(a44 j:ℝ)
theorem normalized (j:ℕ): (N (j+3):ℝ)*(w j:ℝ)*matrix j=1024/(2*(j:ℝ)+7):=by
  have t:=congrArg (fun c:ℚ=>(c:ℝ)) (MellinDescendantWeights.first j);push_cast at t
  rw [matrix,←mul_assoc,t];unfold MellinDescendantWeights.q mixing;push_cast;field_simp <;>ring
theorem measured (j:ℕ)(hj:Even j):integrated j=(π:ℂ)*(w j:ℂ)*(matrix j:ℂ):=by
  have ht:=congrArg (fun c:ℝ=>(c:ℂ)) (normalized j);push_cast at ht
  have n:(N (j+3):ℂ)≠0:=by exact_mod_cast N_ne (j+3)
  have z:2*((j:ℂ)+3)+1≠0:=by exact_mod_cast (by omega:2*(j+3)+1≠0)
  have z':2*(j:ℂ)+7≠0:=by exact_mod_cast (by omega:2*j+7≠0)
  rw [integrated,mixed_integral j hj];field_simp [n,z,z'] at ht ⊢;linear_combination -ht
theorem infer (j:ℕ)(hj:Even j)(m:ℝ)
    (mixed:integrated j=(π:ℂ)*(w j:ℂ)*(m:ℂ)):m=matrix j:=by
  have hw:(w j:ℂ)≠0:=by exact_mod_cast (MellinTwistFourSpectrum.positive j).1.ne'
  have hπ:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  exact_mod_cast mul_left_cancel₀ (mul_ne_zero hπ hw) (mixed.symm.trans (measured j hj))
theorem resolved (j:ℕ)(hj:Even j)(x y γ:Vec)(perp:dot x y=0)
    (free₂:dot x x=(a4 j:ℝ))(free₄:dot y y=(a44 j:ℝ))
    (elastic:(-32:ℝ)*(MellinTwistFour.block4 j:ℝ)=(w j:ℝ)*dot x (applyG γ x)+
       (d j:ℝ)*(long₂ j:ℝ)-(e j:ℝ)*(long₂ (j+2):ℝ))
    (mixed:integrated j=(π:ℂ)*(w j:ℂ)*(dot y (applyG γ x):ℝ)):
    dot (applyG γ x) (applyG γ x)=second j:=
  unmix j hj x y γ (matrix j) perp free₂ free₄ elastic (infer j hj _ mixed)
/-- Independent singlet normalization for j=0: G₄₀ ∼ U²/4⁴, with γ log U/2. -/
theorem scalar_weight : matrix 0=32768/3:=by norm_num [matrix,mixing,a4,hf,Nat.factorial,Nat.doubleFactorial]
theorem singlet_zero:B MellinMixedScalar.val=(π:ℂ)*(matrix 0:ℂ)/512:=by
  rw [MellinMixedScalar.scalar_integral,scalar_weight];push_cast;ring
#print axioms resolved
end
end AdS4CFT3.MellinMixedPhysical
