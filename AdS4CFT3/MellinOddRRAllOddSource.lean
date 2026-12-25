import AdS4CFT3.MellinOddRRAllOddSingleGroup0Degree0
import AdS4CFT3.MellinOddRRAllOddSingleGroup0Degree1
import AdS4CFT3.MellinOddRRAllOddSingleGroup0Degree2
import AdS4CFT3.MellinOddRRAllOddSingleGroup1Degree0
import AdS4CFT3.MellinOddRRAllOddSingleGroup1Degree1
import AdS4CFT3.MellinOddRRAllOddSingleGroup1Degree2
import AdS4CFT3.MellinOddRRAllOddDoubleTGroup0Degree0
import AdS4CFT3.MellinOddRRAllOddDoubleTGroup0Degree1
import AdS4CFT3.MellinOddRRAllOddDoubleTGroup0Degree2
import AdS4CFT3.MellinOddRRAllOddDoubleTGroup0Degree3
import AdS4CFT3.MellinOddRRAllOddDoubleUGroup0Degree0
import AdS4CFT3.MellinOddRRAllOddDoubleUGroup0Degree1
import AdS4CFT3.MellinOddRRAllOddDoubleUGroup0Degree2
import AdS4CFT3.MellinOddRRAllOddDoubleUGroup0Degree3
/-!
# Literal RRfinal odd pole source for every admissible s
The exact two monic s denominators come from the original single-pole expressions.
For every odd physical s≥7 none vanishes. The double source is polynomial and Bose reflected.
-/
namespace AdS4CFT3.MellinOddRRAllOddSource
noncomputable section
def den₀ (s:ℚ):ℚ:=(s-8)*(s-6)*(s-4)*(s-2)*(s+2)
def den₁ (s:ℚ):ℚ:=den₀ s*(s-2)*(s+2)
def admissible (s:ℚ):Prop:=(s-8)≠0 ∧ (s-6)≠0 ∧ (s-4)≠0 ∧ (s-2)≠0 ∧ (s+2)≠0
theorem odd_admissible (r:ℕ):admissible (7+2*(r:ℚ)):=by
  unfold admissible
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases r with
    | zero=>norm_num
    | succ r=>push_cast;linarith [Nat.cast_nonneg (α:=ℚ) r]
  all_goals linarith [Nat.cast_nonneg (α:=ℚ) r]

def single0 (s:ℚ):ℚ:=MellinOddRRAllOddSingleGroup0Degree0.value s/den₀ s+MellinOddRRAllOddSingleGroup1Degree0.value s/den₁ s
theorem single0_exact (s:ℚ) (H:admissible s):single0 s=((-180:ℚ)*s^7+(5816:ℚ)*s^6+(-78453:ℚ)*s^5+(572933:ℚ)*s^4+(-2444853:ℚ)*s^3+(6086507:ℚ)*s^2+(-8164410:ℚ)*s+(4536000:ℚ))/(420*(s-8)*(s-6)):=by
  unfold single0 den₁ den₀
  rcases H with ⟨H8,H6,H4,H2,HM2⟩
  rw [MellinOddRRAllOddSingleGroup0Degree0.actual,MellinOddRRAllOddSingleGroup1Degree0.actual]
  field_simp [H8,H6,H4,H2,HM2] <;> ring

def single1 (s:ℚ):ℚ:=MellinOddRRAllOddSingleGroup0Degree1.value s/den₀ s+MellinOddRRAllOddSingleGroup1Degree1.value s/den₁ s
theorem single1_exact (s:ℚ) (H:admissible s):single1 s=((-80:ℚ)*s^6+(1968:ℚ)*s^5+(-19820:ℚ)*s^4+(104280:ℚ)*s^3+(-301220:ℚ)*s^2+(451032:ℚ)*s+(-272160:ℚ))/(420*(s-8)*(s-6)):=by
  unfold single1 den₁ den₀
  rcases H with ⟨H8,H6,H4,H2,HM2⟩
  rw [MellinOddRRAllOddSingleGroup0Degree1.actual,MellinOddRRAllOddSingleGroup1Degree1.actual]
  field_simp [H8,H6,H4,H2,HM2] <;> ring

def single2 (s:ℚ):ℚ:=MellinOddRRAllOddSingleGroup0Degree2.value s/den₀ s+MellinOddRRAllOddSingleGroup1Degree2.value s/den₁ s
theorem single2_exact (s:ℚ) (H:admissible s):single2 s=((-80:ℚ)*s^5+(1648:ℚ)*s^4+(-13228:ℚ)*s^3+(51368:ℚ)*s^2+(-95748:ℚ)*s+(68040:ℚ))/(420*(s-8)*(s-6)):=by
  unfold single2 den₁ den₀
  rcases H with ⟨H8,H6,H4,H2,HM2⟩
  rw [MellinOddRRAllOddSingleGroup0Degree2.actual,MellinOddRRAllOddSingleGroup1Degree2.actual]
  field_simp [H8,H6,H4,H2,HM2] <;> ring

def single (s t:ℚ):ℚ:=single0 s+single1 s*t+single2 s*t^2
theorem single_exact (s t:ℚ) (H:admissible s):single s t=
    -(s-5)*(s-3)*(s-2)*(180*s^4+80*s^3*t-4016*s^3+80*s^2*t^2-1168*s^2*t+32713*s^2-848*s*t^2+5660*s*t-115907*s+2268*t^2-9072*t+151200)/(420*(s-8)*(s-6)):=by
  unfold single
  rw [single0_exact s H,single1_exact s H,single2_exact s H]
  ring

def doubleT (s t:ℚ):ℚ:=MellinOddRRAllOddDoubleTGroup0Degree0.value s*t^0+MellinOddRRAllOddDoubleTGroup0Degree1.value s*t^1+MellinOddRRAllOddDoubleTGroup0Degree2.value s*t^2+MellinOddRRAllOddDoubleTGroup0Degree3.value s*t^3
theorem doubleT_exact (s t:ℚ):doubleT s t=
    (s-5)*(s-4)*(s-3)*(s-2)*(20*s^3*t^2-44*s^3*t+33*s^3+20*s^2*t^3-364*s^2*t^2+595*s^2*t-372*s^2-212*s*t^3+2081*s*t^2-2666*s*t+1527*s+567*t^3-3780*t^2+3969*t-2268)/256:=by
  unfold doubleT
  rw [MellinOddRRAllOddDoubleTGroup0Degree0.actual,MellinOddRRAllOddDoubleTGroup0Degree1.actual,MellinOddRRAllOddDoubleTGroup0Degree2.actual,MellinOddRRAllOddDoubleTGroup0Degree3.actual]
  ring

def doubleU (s t:ℚ):ℚ:=MellinOddRRAllOddDoubleUGroup0Degree0.value s*t^0+MellinOddRRAllOddDoubleUGroup0Degree1.value s*t^1+MellinOddRRAllOddDoubleUGroup0Degree2.value s*t^2+MellinOddRRAllOddDoubleUGroup0Degree3.value s*t^3
theorem doubleU_exact (s t:ℚ):doubleU s t=
    -(s-5)*(s-4)*(s-3)*(s-2)*(20*s^4*t+28*s^4+40*s^3*t^2-272*s^3*t-504*s^3+20*s^2*t^3-512*s^2*t^2+1270*s^2*t+3318*s^2-212*s*t^3+2164*s*t^2-2242*s*t-9646*s+567*t^3-3024*t^2+945*t+10584)/256:=by
  unfold doubleU
  rw [MellinOddRRAllOddDoubleUGroup0Degree0.actual,MellinOddRRAllOddDoubleUGroup0Degree1.actual,MellinOddRRAllOddDoubleUGroup0Degree2.actual,MellinOddRRAllOddDoubleUGroup0Degree3.actual]
  ring

theorem double_cross (s t:ℚ):doubleU s t=doubleT s (4-s-t):=by
  rw [doubleU_exact,doubleT_exact]
  ring

theorem single_cross (s t:ℚ) (H:admissible s):single s t=single s (4-s-t):=by
  rw [single_exact s t H,single_exact s (4-s-t) H]
  ring
#print axioms single_exact
#print axioms double_cross
end
end AdS4CFT3.MellinOddRRAllOddSource
