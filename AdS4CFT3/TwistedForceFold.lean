import AdS4CFT3.TwistedForceRows
import AdS4CFT3.TwistedSymmetricBethe
/-! # Exact folding of a finite symmetric Cartan Bethe-force row
Positive or negative radial direction depends on which gauge factor is
varied. The indices, endpoint, principal-log branch integers and coincident
term are kept at finite N before taking their limits. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Filter Set Finset
open scoped Topology
def symSpacing:ℝ:=Real.sqrt 2*Real.pi
def center (N i:ℕ):ℝ:=Real.pi*origin N i
def pairAngle (N i j:ℕ):ℝ:=Real.pi/2*(origin N i+origin N j)
def signedRadius (N i j:ℕ):ℝ:=Real.sqrt N*(symX (origin N i)-symX (origin N j))
def logRow (F:ℝ→ℝ→ℝ)(leftPos:Bool)(N i:ℕ):ℝ:=scaleN N*∑j∈range N,
  F (pairAngle N i j) (if leftPos then signedRadius N i j else -signedRadius N i j)
def arm (F:ℝ→ℝ→ℝ)(left:Bool)(N i:ℕ):ℝ:=phaseRow F symSpacing (if left then -(Real.pi/2) else Real.pi/2)
  (center N i) (scaleN N) (if left then i else neighbours N i)
def shiftedArm (F:ℝ→ℝ→ℝ)(left:Bool)(a:ℝ)(N i:ℕ):ℝ:=phaseRow F symSpacing (if left then -(Real.pi/2) else Real.pi/2)
  (center N i+a) (scaleN N) (if left then i else neighbours N i)
private theorem split_sum (f:ℕ→ℝ){N i:ℕ}(hi:i<N):
  (∑j∈range N,f j)=(∑l∈range i,f (i-1-l))+f i+∑l∈range (neighbours N i),f (i+l+1):=by
  have H:N=(i+1)+neighbours N i:=by unfold neighbours;omega
  conv_lhs=>rw [H,Finset.sum_range_add,Finset.sum_range_succ]
  rw [Finset.sum_range_reflect];congr 1;apply Finset.sum_congr rfl;intro x _;congr 1;omega
private theorem left_coordinate {N i l:ℕ}(hN:0<N)(hl:l < i):origin N (i-1-l)=
    origin N i-scaleN N*sample (scaleN N) l:=by
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  unfold origin scaleN sample
  rw [←mul_assoc,←mul_inv,←sq,Real.sq_sqrt hn.le,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one];ring
private theorem left_geometry {N i l:ℕ}(hN:0<N)(hl:l < i):
    pairAngle N i (i-1-l)=center N i+(-(Real.pi/2))*scaleN N*sample (scaleN N) l ∧
    signedRadius N i (i-1-l)=symSpacing*sample (scaleN N) l:=by
  unfold pairAngle signedRadius center symSpacing symX
  rw [left_coordinate hN hl]
  constructor
  · ring
  · have hh:Real.sqrt N*scaleN N=1:=by unfold scaleN;apply mul_inv_cancel₀;positivity
    linear_combination Real.sqrt 2*Real.pi*sample (scaleN N) l*hh
private theorem right_geometry {N:ℕ}(hN:0<N)(i l:ℕ):
    pairAngle N i (i+l+1)=center N i+(Real.pi/2)*scaleN N*sample (scaleN N) l ∧
    signedRadius N i (i+l+1)= -symSpacing*sample (scaleN N) l:=by
  unfold pairAngle signedRadius center symSpacing symX;rw [←neighbour_coordinate hN i l]
  constructor
  · ring
  · have hh:Real.sqrt N*scaleN N=1:=by unfold scaleN;apply mul_inv_cancel₀;positivity
    linear_combination -Real.sqrt 2*Real.pi*sample (scaleN N) l*hh
theorem angle_open {N i j:ℕ}(hi:i<N)(hj:j<N)(hi0:0 < i):pairAngle N i j∈Set.Ioo 0 Real.pi:=by
  have hn:0<(N:ℝ):=by exact_mod_cast Nat.zero_lt_of_lt hi
  have hq:0<origin N i:=by unfold origin;positivity
  have hqi:origin N i<1:=by unfold origin;apply (div_lt_iff₀ hn).2;rw [one_mul];exact_mod_cast hi
  have hqj:origin N j<1:=by unfold origin;apply (div_lt_iff₀ hn).2;rw [one_mul];exact_mod_cast hj
  have h0:0≤origin N j:=(origin_valid hj).1
  unfold pairAngle;exact ⟨mul_pos (by positivity) (by linarith),by nlinarith [mul_pos Real.pi_pos (show 0<2-(origin N i+origin N j) by linarith)]⟩
private def logArm (F:ℝ→ℝ→ℝ)(left positive:Bool)(N i:ℕ):ℝ:=scaleN N*
  ∑l∈range (if left then i else neighbours N i),F
    (center N i+(if left then -(Real.pi/2) else Real.pi/2)*scaleN N*sample (scaleN N) l)
    (if positive then symSpacing*sample (scaleN N) l else -symSpacing*sample (scaleN N) l)
private theorem arm_negative (F:ℝ→ℝ→ℝ)(left:Bool)(N i:ℕ):logArm F left false N i=arm F left N i:=rfl
private theorem arm_positive (F:ℝ→ℝ→ℝ){a b:ℝ}(refl:∀s∈Set.Ioo 0 Real.pi,∀T:ℝ,F s T=a+b*F s (-T))
    {N i:ℕ}(hi:i<N)(hi0:0 < i)(left:Bool):logArm F left true N i=
    scaleN N*((if left then i else neighbours N i):ℕ)*a+b*arm F left N i:=by
  have hN:=Nat.zero_lt_of_lt hi
  have e (l:ℕ)(hl:l<(if left then i else neighbours N i)):
      center N i+(if left then -(Real.pi/2) else Real.pi/2)*scaleN N*sample (scaleN N) l∈Set.Ioo 0 Real.pi:=by
    cases left with
    | true=>change l < i at hl;change center N i+(-(Real.pi/2))*scaleN N*sample (scaleN N) l∈_;rw [←(left_geometry hN hl).1];apply angle_open hi _ hi0;omega
    | false=>change center N i+(Real.pi/2)*scaleN N*sample (scaleN N) l∈_;rw [←(right_geometry hN i l).1];apply angle_open hi _ hi0;change l<neighbours N i at hl;unfold neighbours at hl;omega
  unfold logArm arm phaseRow;simp only [Bool.true_eq,↓reduceIte]
  rw [Finset.sum_congr rfl (fun l hl=>refl _ (e l (mem_range.mp hl)) _)]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum,neg_mul];ring
private theorem row_decompose (F:ℝ→ℝ→ℝ)(side:Bool){N i:ℕ}(hi:i<N):
    logRow F side N i=logArm F true side N i+scaleN N*F (center N i) 0+logArm F false (!side) N i:=by
  have hN:=Nat.zero_lt_of_lt hi
  unfold logRow;rw [split_sum _ hi,mul_add,mul_add]
  congr 1
  · congr 1
    · unfold logArm;congr 1;apply Finset.sum_congr rfl;intro l hl;have e:=left_geometry hN (mem_range.mp hl)
      rw [e.1,e.2];cases side <;>simp [neg_mul]
    · have he:pairAngle N i i=center N i:=by unfold pairAngle center;ring
      rw [he, signedRadius, sub_self,mul_zero];cases side <;>simp
  · unfold logArm;congr 1;apply Finset.sum_congr rfl;intro l hl;rw [(right_geometry hN i l).1,(right_geometry hN i l).2];cases side <;>simp [neg_mul]
theorem fold_left (F:ℝ→ℝ→ℝ){a b:ℝ}(refl:∀s∈Set.Ioo 0 Real.pi,∀T:ℝ,F s T=a+b*F s (-T))
    {N i:ℕ}(hi:i<N)(hi0:0 < i):logRow F true N i=
    scaleN N*(i:ℝ)*a+b*arm F true N i+scaleN N*F (center N i) 0+arm F false N i:=by
  rw [row_decompose _ _ hi];change logArm F true true N i+scaleN N*F (center N i) 0+logArm F false false N i=_
  rw [arm_positive F refl hi hi0,arm_negative];rfl
theorem fold_right (F:ℝ→ℝ→ℝ){a b:ℝ}(refl:∀s∈Set.Ioo 0 Real.pi,∀T:ℝ,F s T=a+b*F s (-T))
    {N i:ℕ}(hi:i<N)(hi0:0 < i):logRow F false N i=
    arm F true N i+scaleN N*F (center N i) 0+scaleN N*(neighbours N i:ℝ)*a+b*arm F false N i:=by
  rw [row_decompose _ _ hi];change logArm F true false N i+scaleN N*F (center N i) 0+logArm F false true N i=_
  rw [arm_negative,arm_positive F refl hi hi0];simp;ring
#print axioms fold_left
#print axioms fold_right
end AdS4CFT3.Twisted.RadialBethe

