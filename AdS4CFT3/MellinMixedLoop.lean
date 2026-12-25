import AdS4CFT3.MellinMixedPhysical
/-! # Twist-four double discontinuity fixed by matching two holographic trees
Includes the two lower-twist descendants with their relative minus sign.
All first-order OPE and second-order spectral corrections may be arbitrary.
This does not fix pieces of the one-loop amplitude with vanishing dDisc. -/
namespace AdS4CFT3.MellinMixedLoop
open Real MellinMixedPair MellinMixedPhysical MellinOneLoopMonodromy
open MellinOneLoopGravity MellinTwistFourOPE
noncomputable section
theorem addDD (f g:ℂ→ℂ)(L:ℂ):dd (fun z=>f z+g z) L=dd f L+dd g L:=by unfold dd;ring
theorem subDD (f g:ℂ→ℂ)(L:ℂ):dd (fun z=>f z-g z) L=dd f L-dd g L:=by unfold dd;ring
def entry (a γ b c η:ℂ)(L:ℂ):=level 2 L*jet (2*a) b c γ η L
theorem entry_actual (a γ b c η L:ℂ):dd (entry a γ b c η) L=level 2 L*((π:ℂ)^2*(2*a)*γ^2/2):=
  actual 2 (2*a) b c γ η L
def packet (j:ℕ)(x γ:Vec)(b c η:Fin 4→ℂ)(L:ℂ):=
  entry ((w j:ℂ)*(x 0:ℂ)^2) (γ 0) (b 0) (c 0) (η 0) L+
  entry ((w j:ℂ)*(x 1:ℂ)^2) (γ 1) (b 1) (c 1) (η 1) L+
  entry (d j:ℂ) (long₂ j:ℂ) (b 2) (c 2) (η 2) L-
  entry (e j:ℂ) (long₂ (j+2):ℂ) (b 3) (c 3) (η 3) L
theorem spectrum (j:ℕ)(x γ:Vec)(b c η:Fin 4→ℂ)(U:ℝ)(hU:0<U)
    (M:dot (applyG γ x) (applyG γ x)=second j):
    dd (packet j x γ b c η) (log U:ℂ)=(U:ℂ)^2*(4*(π:ℂ)^2*(raw₂ j (second j):ℂ)):=by
  change dd (fun L=>packet j x γ b c η L) _= _
  unfold packet
  rw [subDD,addDD,addDD]
  simp only [entry_actual,level_positive 2 hU]
  rw [←M];simp only [raw₂,dot,applyG,Fin.sum_univ_two];push_cast;ring
theorem twist_four (j:ℕ)(hj:Even j)(x y γ:Vec)(perp:dot x y=0)
    (free₂:dot x x=(a4 j:ℝ))(free₄:dot y y=(a44 j:ℝ))
    (elastic:(-32:ℝ)*(MellinTwistFour.block4 j:ℝ)=(w j:ℝ)*dot x (applyG γ x)+
       (d j:ℝ)*(long₂ j:ℝ)-(e j:ℝ)*(long₂ (j+2):ℝ))
    (mixed:integrated j=(π:ℂ)*(w j:ℂ)*(dot y (applyG γ x):ℝ))
    (b c η:Fin 4→ℂ)(U:ℝ)(hU:0<U):
    dd (packet j x γ b c η) (log U:ℂ)=(U:ℂ)^2*(4*(π:ℂ)^2*(raw₂ j (second j):ℂ)):=
  spectrum j x γ b c η U hU (resolved j hj x y γ perp free₂ free₄ elastic mixed)
theorem scalar:raw₂ 0 (second 0)=951296/75:=by
  norm_num [raw₂,second,scalar_weight,mean₄,d,e,long₂,w,a2,a4,a44,hf,Nat.factorial,Nat.doubleFactorial]
#print axioms twist_four
#print axioms scalar
end
end AdS4CFT3.MellinMixedLoop
