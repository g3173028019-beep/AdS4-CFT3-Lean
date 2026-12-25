import AdS4CFT3.MellinR4Data
import AdS4CFT3.MellinMatrixCut
/-! # Genuine M-theory one-loop R × R⁴ and R⁴ × R⁴ highest logarithms
Strip g r and r² respectively, with g=1/(π²c_T), r=B⁽ᴿ⁴⁾(2)/c_T^(5/3).
The gravity and higher-derivative mixing operators need not commute.
Spin support and normalization come from independent, actual 2222/2244
tree contacts and exchange diagrams. The common free frame and normalized
superblock decomposition are physical interfaces, not specified matrix entries. -/
namespace AdS4CFT3.MellinR4Cut
open Real MellinMixedPair MellinMixedPhysical MellinMatrixCut MellinR4Data
open MellinTwistFourOPE MellinOneLoopGravity MellinOneLoopMonodromy
open scoped Matrix.Norms.Operator
noncomputable section
structure Frame (j:ℕ)(x y:Vec)(A H:Mat):Prop where
  ortho:dot x y=0
  freeX:dot x x=(a4 j:ℝ)
  freeY:dot y y=(a44 j:ℝ)
  gravity:(-32:ℝ)*(MellinTwistFour.block4 j:ℝ)=(w j:ℝ)*dot x (A.mulVec x)+
       (d j:ℝ)*(long₂ j:ℝ)-(e j:ℝ)*(long₂ (j+2):ℝ)
  gravityMixed:integrated j=(π:ℂ)*(w j:ℂ)*(dot y (A.mulVec x):ℝ)
  quartic:(MellinR4Barnes.raw .elastic j:ℝ)=(w j:ℝ)*dot x (H.mulVec x)+(d j:ℝ)*(low j:ℝ)-(e j:ℝ)*(low (j+2):ℝ)
  quarticMixed:9*(MellinR4Barnes.raw .mixed j:ℝ)=(w j:ℝ)*dot y (H.mulVec x)
def cross (j:ℕ):ℝ:=(mean₄ j:ℝ)*(elastic j:ℝ)+matrix j*(inelastic j:ℝ)/(a44 j:ℝ)
def self4 (j:ℕ):ℝ:=(elastic j:ℝ)^2/(a4 j:ℝ)+(inelastic j:ℝ)^2/(a44 j:ℝ)
theorem cuts (j:ℕ)(hj:Even j)(x y:Vec)(A H:Mat)(F:Frame j x y A H):
   dot (A.mulVec x) (H.mulVec x)=cross j ∧ dot (H.mulVec x) (H.mulVec x)=self4 j:=by
  have h:=MellinTwistFourSpectrum.positive j
  have ha:0<(a4 j:ℝ):=by exact_mod_cast h.2
  have hb:0<(a44 j:ℝ):=by rw [ff_ratio];push_cast;positivity
  have ht:=congrArg (fun c:ℚ=>(c:ℝ)) (MellinTwistFourSpectrum.extracted j hj);push_cast at ht
  have e:dot x (A.mulVec x)=(a4 j:ℝ)*(mean₄ j:ℝ):=by
    apply mul_left_cancel₀ (a:=(w j:ℝ)) (by exact_mod_cast h.1.ne');linear_combination ht-F.gravity
  have b:=infer j hj _ F.gravityMixed;have c:=extract j hj _ _ F.quartic F.quarticMixed
  have x':dot x x≠0:=by rw [F.freeX];exact ha.ne'
  have y':dot y y≠0:=by rw [F.freeY];exact hb.ne'
  constructor
  · rw [polar _ _ _ _ F.ortho x' y',F.freeX,F.freeY,e,b,c.1,c.2,cross];field_simp [ha.ne',hb.ne'] <;>ring
  · rw [gram _ _ _ F.ortho x' y',F.freeX,F.freeY,c.1,c.2,self4]
def mixedLog (j:ℕ):ℝ:=((w j:ℝ)*cross j+
  (d j:ℝ)*(long₂ j:ℝ)*(low j:ℝ)-(e j:ℝ)*(long₂ (j+2):ℝ)*(low (j+2):ℝ))/2
def quarticLog (j:ℕ):ℝ:=((w j:ℝ)*self4 j+(d j:ℝ)*(low j:ℝ)^2-(e j:ℝ)*(low (j+2):ℝ)^2)/4
/-- The true second directional derivatives of the finite-dimensional
spectral exponential, polarized in the two couplings, plus the lower-twist
descendants. Arbitrary noncommuting symmetric matrices are allowed. -/
theorem matrix_log (j:ℕ)(hj:Even j)(x y:Vec)(A H:Mat)(F:Frame j x y A H)
    (sa:sym A)(sh:sym H)(L:ℝ):
  2*(w j:ℝ)*dot x (((MellinMatrixCut.jet (A+H) L-MellinMatrixCut.jet A L-MellinMatrixCut.jet H L).mulVec x))+
    L^2/2*((d j:ℝ)*(long₂ j:ℝ)*(low j:ℝ)-(e j:ℝ)*(long₂ (j+2):ℝ)*(low (j+2):ℝ))=L^2*mixedLog j:=by
  rw [metric A H sa sh x L,(cuts j hj x y A H F).1,mixedLog];ring
theorem higher_spins (j:ℕ)(h:j≠0):mixedLog j=0 ∧ quarticLog j=0:=by
  simp [mixedLog,quarticLog,cross,self4,elastic,inelastic,low,h]
theorem scalars:mixedLog 0=13606912/175 ∧ quarticLog 0=754139136/6125:=by
  norm_num [mixedLog,quarticLog,cross,self4,scalar_weight,mean₄,elastic,inelastic,low,w,d,e,long₂,a4,a44,a2,hf,Nat.factorial,Nat.doubleFactorial]
theorem ddisc (j:ℕ)(b c:ℂ)(U:ℝ)(hU:0<U):
  dd (fun L=>level 2 L*(c+b*L+(mixedLog j:ℂ)*L^2)) (log U:ℂ)=
    (U:ℂ)^2*4*(π:ℂ)^2*(mixedLog j:ℂ):=by
  simp only [dd,(periodic 2 (log U:ℂ)).1,(periodic 2 (log U:ℂ)).2,level_positive 2 hU]
  ring_nf;rw [Complex.I_sq];ring
#print axioms matrix_log
#print axioms scalars
end
end AdS4CFT3.MellinR4Cut
