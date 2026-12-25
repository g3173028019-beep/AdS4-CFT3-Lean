import AdS4CFT3.TwistedFlavorHandlePressure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-!
# Turning eigenvalue clearance into a bound on the original Weyl logarithm

Near the unit-circle singularity the radial chord and its imaginary part
control both components of the true color distance. Far from it all four
unit-disk logarithms decay exponentially, with a chemical-independent
constant. Combining the regimes costs the logarithm of the already
derived finite-rank Weyl spacing only once per local pair.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Complex Set Finset Chamber Chamber.Homotopy Independent Baryonic RadialBethe

def chordConstant : ℝ := Real.exp (-1)*min 1 (2/Real.pi)/2
def farConstant : ℝ := 8/(1-Real.exp (-1))
def diskUpper (μ:ℝ) : ℝ := farConstant+4*Real.exp 1*max 0 (Real.log 2-Real.log (chordConstant*μ))

theorem chordConstant_pos : 0<chordConstant := by
  unfold chordConstant;exact div_pos (mul_pos (Real.exp_pos _) (lt_min zero_lt_one (by positivity))) (by norm_num)

theorem farConstant_pos : 0<farConstant := by
  apply div_pos (by norm_num);exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))

theorem norm_disk_window (θ s:ℝ) :
    1-Real.exp (-s)≤‖node θ (-s)‖ ∧ ‖node θ (-s)‖≤1+Real.exp (-s) := by
  let z:ℂ:=(Real.exp (-s):ℂ)*phase θ
  have h : ‖z‖ = Real.exp (-s) := by unfold z;rw [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  change _≤‖1-z‖ ∧ ‖1-z‖≤_
  constructor
  · simpa only [norm_one,h] using (norm_sub_norm_le (1:ℂ) z)
  · simpa only [norm_one,h] using (norm_sub_le (1:ℂ) z)

theorem small_weyl_chord {d s:ℝ} (s0:0≤s) (s1:s≤1) (d1:|d|≤Real.pi/2) :
    chordConstant*(s+|d|)≤‖node d (-s)‖ := by
  let E:=Real.exp (-s)
  let c:=min 1 (2/Real.pi)
  have ep:0<E:=Real.exp_pos _
  have e0:Real.exp (-1)≤E := Real.exp_le_exp.mpr (by linarith)
  have identity:E*Real.exp s=1 := by dsimp [E];rw [←Real.exp_add];simp
  have radial:E*s≤‖node d (-s)‖ := by
    have m:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) ep.le
    have q:= (norm_disk_window d s).1
    change 1-E≤_ at q
    rw [identity] at m
    linarith only [m,q]
  have angular:E*(2/Real.pi*|d|)≤‖node d (-s)‖ := by
    have b:=mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin d1) ep.le
    have y:=Complex.abs_im_le_norm (node d (-s))
    rw [node_im,neg_mul,abs_neg,abs_mul,abs_of_pos (Real.exp_pos _)] at y
    exact b.trans y
  have cr:c≤1:=min_le_left ..;have ca:c≤2/Real.pi:=min_le_right ..
  have cp:0<c:=lt_min zero_lt_one (by positivity)
  have rf:=mul_le_mul e0 (mul_le_of_le_one_left s0 cr) (mul_nonneg cp.le s0) ep.le
  have af:=mul_le_mul e0 (mul_le_mul_of_nonneg_right ca (abs_nonneg d)) (mul_nonneg cp.le (abs_nonneg _)) ep.le
  change (Real.exp (-1)*c/2)*(s+|d|)≤_
  linarith only [rf.trans radial,af.trans angular]

theorem far_pair_upper (p:Region) (q d:ℝ) {s:ℝ} (hs:1≤s) :
    pairDiskKernel p q d s≤farConstant*Real.exp (-s) := by
  let E:=Real.exp (-s);let E1:=Real.exp (-1)
  have ep:0<E:=Real.exp_pos _
  have e1:E≤E1:=Real.exp_le_exp.mpr (by linarith)
  have one:E1<1:=Real.exp_lt_one_iff.mpr (by norm_num)
  have dp:0<1-E:=by linarith
  have wp:=sub_pos.mpr one
  have c(θ:ℝ):Real.log ‖node θ (-s)‖-Real.log ‖node d (-s)‖≤(2/(1-E1))*E := by
    have x:0<‖node d (-s)‖:=dp.trans_le (norm_disk_window d s).1
    have y:0<‖node θ (-s)‖:=dp.trans_le (norm_disk_window θ s).1
    have P:Real.log ‖node θ (-s)‖-Real.log ‖node d (-s)‖≤Real.log (1+E)-Real.log (1-E) :=
      sub_le_sub (Real.log_le_log y (norm_disk_window θ s).2) (Real.log_le_log dp (norm_disk_window d s).1)
    have up:0<1+E:=by positivity
    rw [←Real.log_div up.ne' dp.ne'] at P
    have v:=P.trans (Real.log_le_sub_one_of_pos (div_pos up dp))
    have Z:(1+E)/(1-E)-1=2*E/(1-E) := by field_simp;ring
    rw [Z] at v
    apply v.trans
    calc
      _≤2*E/(1-E1) := div_le_div_of_nonneg_left (by positivity) wp (by linarith)
      _=_ := by ring
  change _≤8/(1-E1)*E
  rw [show 8/(1-E1)*E=4*(2/(1-E1)*E) by ring]
  unfold pairDiskKernel chiralLog
  linarith only [c (aMinus p q),c (aPlus p q),c (cPlus p q),c (cMinus p q)]

theorem pressure_upper_from_spacing {N k:ℕ} {p:Region} {η μ:ℝ} {w:Point N}
    (hk:0<k) (S:State p (levelTime k hk) η w) (mp:0<μ) {i j:Fin N} (ij:i≠j)
    (spacing:μ≤colorDistance w i j) :
    genuineDiskPair p w i j≤diskUpper μ*Real.exp (-|rpart w j-rpart w i|) := by
  let s:=|rpart w j-rpart w i|;let d:=apart w j-apart w i;let q:=apart w i+apart w j
  have s0:0≤s:=abs_nonneg _
  have U:=le_max_left 0 (Real.log 2-Real.log (chordConstant*μ))
  change pairDiskKernel p q d s≤diskUpper μ*Real.exp (-s)
  rcases le_total s 1 with small|far
  · have x:=Baryonic.angles S i;have y:=Baryonic.angles S j
    have g:=marks_window (p:=p) ⟨x.1.le,x.2.le⟩ ⟨y.1.le,y.2.le⟩
    have dist:μ≤s+|d| := by simpa only [s,d,colorDistance,abs_sub_comm (rpart w i) _,abs_sub_comm (apart w i) _] using spacing
    have low:chordConstant*μ≤‖node d (-s)‖ :=
      (mul_le_mul_of_nonneg_left dist chordConstant_pos.le).trans (small_weyl_chord s0 small g.2.1)
    have xlog:=Real.log_le_log (mul_pos chordConstant_pos mp) low
    have eS:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show (-1:ℝ)≤ -s by linarith)) (Real.exp_pos 1).le
    rw [←Real.exp_add,show (1:ℝ)+ -1=0 by norm_num,Real.exp_zero] at eS
    have fac:=mul_le_mul_of_nonneg_left eS (show 0≤4*max 0 (Real.log 2-Real.log (chordConstant*μ)) by positivity)
    have L(θ:ℝ):Real.log ‖node θ (-s)‖≤Real.log 2 := by
      have hz:node θ (-s)≠0:=node_nonzero_radial _ (by
        have nr:=((strict_order hk S).injective.ne ij.symm)
        exact neg_ne_zero.mpr (abs_ne_zero.mpr (sub_ne_zero.mpr nr)))
      exact Real.log_le_log (norm_pos_iff.mpr hz) (node_max_two θ s0)
    have fm:=mul_nonneg farConstant_pos.le (Real.exp_pos (-s)).le
    have maxU:=le_max_right 0 (Real.log 2-Real.log (chordConstant*μ))
    unfold pairDiskKernel chiralLog diskUpper
    linarith only [L (aMinus p q),L (aPlus p q),L (cPlus p q),L (cMinus p q),xlog,maxU,fac,fm]
  · apply (far_pair_upper p q d far).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le

#print axioms pressure_upper_from_spacing
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
