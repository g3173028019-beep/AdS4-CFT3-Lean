import AdS4CFT3.MellinOddKKAbsolutePublishedFirstTowers
import AdS4CFT3.MellinOddKKAllSpinSecondInward
/-!
# The published p=3 q=2 Einstein raw ancillary at every even spin

The rational second3 function is transcribed independently from
ACR 2207.11138v3, 3dnotebook2.nb, SHA256
ee2c73fcd4309124681b68c563cff36afa82d814fe5c5d28403bbb2a0efdf661,
as preserved in PublishedSpinTree.second3. Its equality with the
absolute original Ward source is now shown at all physical spin,
rather than imported from the archived finite comparison.
-/
namespace AdS4CFT3.MellinOddKKAbsolutePublishedSecondTower
open MellinOddKKAbsolutePublishedFirstTowers (rawLeading leading_absolute sign)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFiniteTwistCutFrame (h f gravity)
open MellinOddKKLoopPoleCalculus (half_step fact_step hpos fpos)
open MellinOddKKSecondRadialPrimaryHead (primaryGain cubic)
noncomputable section

def rawSecond3 (J:ℕ):ℚ:=
  let j:ℚ:=J
  768*(1+2*j)*(5451+7400*j+3140*j^2+480*j^3+24*j^4)/
    ((1+j)*(2+j)*(3+j)*(15+2*j)*(17+2*j))

theorem leading3 (J:ℕ):rawLeading 0 J=576*(2*(J:ℚ)+1)/(J+1):=by
  unfold rawLeading sign oddCharge
  norm_num only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.cast_zero,zero_mul,zero_add,show (-1:ℚ)^2=1 by norm_num,
    show (2:ℚ)^7=128 by norm_num,one_mul]
  rw [half_step J,fact_step J]
  field_simp (disch:=first | positivity | exact (hpos _).ne' | exact (fpos _).ne') <;> ring

theorem gain (J:ℕ):rawSecond3 J=rawLeading 0 J*primaryGain J 3:=by
  rw [leading3]
  unfold rawSecond3 primaryGain cubic
  dsimp only
  norm_num
  have H:0≤(J:ℚ):=by positivity
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem absolute (l:ℕ):
    rawSecond3 (2*l)= -(gravity 0*spectrum 3 2 l):=by
  rw [gain,leading_absolute,show oddCharge 0=((3:ℕ):ℚ) by norm_num [oddCharge]]
  change -(gravity 0*spectrum ((3:ℕ):ℚ) 0 l)*primaryGain (2*l:ℕ) 3= -(gravity 0*spectrum ((3:ℕ):ℚ) 2 l)
  rw [MellinOddKKAllSpinSecondInward.actual 3 l (by norm_num)]
  norm_num only [Nat.cast_ofNat]
  ring

#print axioms absolute
end
end AdS4CFT3.MellinOddKKAbsolutePublishedSecondTower
