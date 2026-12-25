import AdS4CFT3.MellinBPS2345ChannelTensor
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
/-!
# Absolute 2345 pole weights and an independent tensor-level MRV selection

On the u-channel MRV slice (X,Y,Z)=(1,0,1) the entire u-channel
vanishes, and the s and t towers both contain (u−4)(u−6).
These are precisely the two forbidden double-trace twists derived
from the CFT R-symmetry selection rule. They follow here by adding
the true polarized bulk residues before evaluating at either root.
-/
namespace AdS4CFT3.MellinBPS2345PhysicalMRV
open Real
open MellinAllBPSExchangeSupport (Chan pair E low gap gate four_distinct)
open MellinAllBPSExchangeResidue (total ks kt ku K scale angular ends radial)
open MellinBPS2345ChannelTensor (p k head weight original angularTensor)
noncomputable section

theorem uniform_scale {N:ℝ} (hN:0<N) (x:Chan):
    scale N (k x)=45*sqrt 3*sqrt π/(128*N^(3/2:ℝ)):=by
  have two:(2:ℝ)^(-(25/2:ℝ))=1/(4096*sqrt 2):=by
    rw [rpow_neg (by norm_num),show (25/2:ℝ)=((12:ℕ):ℝ)+1/2 by norm_num,
      rpow_add (by norm_num:0<(2:ℝ)),rpow_natCast,←sqrt_eq_rpow];norm_num
  have roots:sqrt 6*sqrt 24*sqrt 120*sqrt 720=1440*sqrt 6:=by
    rw [←sqrt_mul (by norm_num:0≤(6:ℝ)),←sqrt_mul (by norm_num:0≤(6:ℝ)*24),
      ←sqrt_mul (by norm_num:0≤(6:ℝ)*24*120),
      show (6:ℝ)*24*120*720=1440^2*6 by norm_num,sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num)]
  have R:sqrt 6=sqrt 2*sqrt 3:=by rw [←sqrt_mul (by norm_num:0≤(2:ℝ))];norm_num
  have P:scale N (k x)=sqrt π*(sqrt 6*sqrt 24*sqrt 120*sqrt 720)*
      (2:ℝ)^(-(25/2:ℝ))/N^(3/2:ℝ):=by
    cases x <;> norm_num only [k,pair,four_distinct,scale,total,Nat.reduceAdd,Nat.factorial_succ,
      Nat.factorial_zero,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] <;> ring
  rw [P,roots,R,two]
  have nz:sqrt (2:ℝ)≠0:=(sqrt_pos.mpr (by norm_num)).ne'
  field_simp [nz,(rpow_pos_of_pos hN (3/2:ℝ)).ne'] <;> ring

def expected (N:ℝ):Chan→ℝ
  | .s=> -15*sqrt 3/(64*sqrt π*N^(3/2:ℝ))
  | .t=> -15*sqrt 3/(128*sqrt π*N^(3/2:ℝ))
  | .u=> -sqrt 3/(2*π*sqrt π*N^(3/2:ℝ))

theorem absolute_heads {N:ℝ} (hN:0<N) (x:Chan):head N x 0=expected N x:=by
  have A:Gamma (3/2)=sqrt π/2:=by
    rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq];ring
  have B:Gamma (5/2)=3*sqrt π/4:=by
    rw [show (5/2:ℝ)=3/2+1 by norm_num,Gamma_add_one (by norm_num),A];ring
  have C:Gamma (7/2)=15*sqrt π/8:=by
    rw [show (7/2:ℝ)=5/2+1 by norm_num,Gamma_add_one (by norm_num),B];ring
  have I (n:ℕ):Gamma ((n+1:ℕ):ℝ)=(n.factorial:ℝ):=by simpa using Gamma_nat_eq_factorial n
  have I₂:Gamma 2=1:=I 1
  have I₃:Gamma 3=2:=I 2
  have I₄:Gamma 4=6:=I 3
  have I₅:Gamma 5=24:=I 4
  unfold head
  rw [uniform_scale hN]
  cases x <;> norm_num [p,k,angular,pair,E,four_distinct,total,ks,kt,ku,low,radial,ends,gate,gap,
    Nat.dist,expected,A,B,C,I₂,I₃,I₄,I₅,Gamma_one_half_eq,Gamma_one]
  all_goals
    set b:=sqrt π
    have z:b^2=π:=sq_sqrt pi_pos.le
    have hb:b≠0:=(sqrt_pos.mpr pi_pos).ne'
    try rw [←z]
    field_simp [hb,(rpow_pos_of_pos hN (3/2:ℝ)).ne'] <;> ring

theorem angular_zeros (s t u:ℝ):
    angularTensor .s t u 1 0 1= -12*(u-4)*(u-6) ∧
    angularTensor .t u s 1 1 0= -20*(u-4)*(u-6) ∧
    angularTensor .u t s 0 1 1=0:=by
  norm_num [angularTensor,K,MellinAllBPSExchangeResidue.quadratic,MellinAllBPSExchangeResidue.tm,
    MellinAllBPSExchangeResidue.tp,MellinAllBPSExchangeResidue.um,MellinAllBPSExchangeResidue.up,
    MellinBPS2345ChannelTensor.sigmaLinear,MellinBPS2345ChannelTensor.tauLinear,k,p,pair,four_distinct,
    total,kt,ku,Nat.dist];constructor <;> ring

def D (x:Chan) (z:ℝ):ℝ:=∑'m:ℕ,weight x m/(z-(p x:ℝ)/2-2*m)
def S (N:ℝ) (x:Chan) (z t u X Y Z:ℝ):ℝ:=∑'m:ℕ,original N x m t u X Y Z/(z-(p x:ℝ)/2-2*m)

theorem summation {N:ℝ} (hN:0<N) (x:Chan) (z t u X Y Z:ℝ):
    S N x z t u X Y Z=expected N x*angularTensor x t u X Y Z*D x z:=by
  unfold S D;rw [←tsum_mul_left];apply tsum_congr;intro m
  rw [MellinBPS2345ChannelTensor.exact_tensor,MellinBPS2345ChannelTensor.head_propagation,absolute_heads hN]
  ring

def MRV (N s t u:ℝ):ℝ:=S N .s s t u 1 0 1+S N .t t u s 1 1 0+S N .u u t s 0 1 1

/-- Correctly permuted three channels, with no sign assumption on the
nonidentical external OPE products. In the physical plane u=7−s−t. -/
theorem from_source {N:ℝ} (hN:0<N) (s t u:ℝ):
    MRV N s t u=(u-4)*(u-6)*
      (45*sqrt 3/(16*sqrt π*N^(3/2:ℝ))*D .s s+75*sqrt 3/(32*sqrt π*N^(3/2:ℝ))*D .t t):=by
  obtain ⟨A,B,C⟩:=angular_zeros s t u
  unfold MRV
  simp only [summation hN,A,B,C,expected];ring

theorem selected_double_trace {N:ℝ} (hN:0<N) (s t:ℝ):
    MRV N s t 4=0 ∧ MRV N s t 6=0:=by
  rw [from_source hN,from_source hN];norm_num

#print axioms absolute_heads
#print axioms angular_zeros
#print axioms from_source
end
end AdS4CFT3.MellinBPS2345PhysicalMRV
