import AdS4CFT3.MellinOddKKFirstRadialSpinTransfer
import AdS4CFT3.MellinOddKKChargeValuation
/-!
# Uniformly resolving both physical labels from a first-radial ratio

On odd charges p=2b+3 the q=1/threshold OPE ratio is monotone in
spin within each charge and the bands for different charges cannot
overlap. In the measured range J=0,2,…,10 the *sharp* separation of
any two labels is 2/437. It is approached, but never reached, by the
last two spins at infinite charge. This is a two-label inverse test,
not a proposal that the finite-band spin formula holds for arbitrary J.
-/
namespace AdS4CFT3.MellinOddKKRadialLabelSeparation
open MellinOddKKFirstRadialSpinTransfer (transfer)
open MellinOddKKChargeValuation (oddCharge oddCharge_atTop)
open Filter
open scoped Topology

private def floorNumerator (J u:ℚ):ℚ:=840*J^3+6840*J^2+8370*J+u*(488*J^3+5048*J^2+8024*J+u*(576*J^2+1662*J+u*(88*J+93)+924)+1935)
private def floorDenominator (J p:ℚ):ℚ:=p*(2*J+3)*(2*J+p+1)*(2*J+2*p+7)

private theorem floor_value {p J:ℚ} (hp:3≤p) (hJ:0≤J):
    39*(transfer J p-p)+22=floorNumerator J (p-3)/floorDenominator J p :=by
  have z:0<p:=by linarith
  unfold transfer floorNumerator floorDenominator
  field_simp (disch:=positivity) <;> ring
private theorem floor_sign {p J:ℚ} (hp:3≤p) (hJ:0≤J):
    0≤39*(transfer J p-p)+22 :=by
  rw [floor_value hp hJ]
  have z:0<p:=by linarith
  unfold floorNumerator floorDenominator
  positivity [sub_nonneg.mpr hp]

private def ceilNumerator (J u:ℚ):ℚ:=16*J^3+200*J^2+752*J+u*(52*J^2+398*J+u*(4*J^2+70*J+u*(4*J+7)+103)+490)+732
private def ceilDenominator (J p:ℚ):ℚ:=p*(2*J+3)*(2*J+p+1)*(2*J+2*p+7)

private theorem ceil_value {p J:ℚ} (hp:3≤p) (hJ:0≤J):
    p+1-transfer J p=ceilNumerator J (p-3)/ceilDenominator J p :=by
  have z:0<p:=by linarith
  unfold transfer ceilNumerator ceilDenominator
  field_simp (disch:=positivity) <;> ring
private theorem ceil_sign {p J:ℚ} (hp:3≤p) (hJ:0≤J):
    0<p+1-transfer J p :=by
  rw [ceil_value hp hJ]
  have z:0<p:=by linarith
  unfold ceilNumerator ceilDenominator
  positivity [sub_nonneg.mpr hp]

private def spinNumerator (J u:ℚ):ℚ:=544*J^4+11424*J^3+78568*J^2+204016*J+u*(416*J^4+9728*J^3+73032*J^2+200184*J+u*(64*J^4+2144*J^3+20088*J^2+61760*J+u*(128*J^3+2040*J^2+7576*J+u*(64*J^2+320*J+320)+6910)+52426)+161600)+160848
private def spinDenominator (J p:ℚ):ℚ:=p*(2*J+3)*(2*J+7)*(2*J+p+1)*(2*J+p+5)*(2*J+2*p+7)*(2*J+2*p+11)

private theorem spin_value {p J:ℚ} (hp:3≤p) (hJ:0≤J):
    transfer (J+2) p-transfer J p-2/((2*J+3)*(2*J+7))=spinNumerator J (p-3)/spinDenominator J p :=by
  have z:0<p:=by linarith
  unfold transfer spinNumerator spinDenominator
  field_simp (disch:=positivity) <;> ring
private theorem spin_sign {p J:ℚ} (hp:3≤p) (hJ:0≤J):
    0<transfer (J+2) p-transfer J p-2/((2*J+3)*(2*J+7)) :=by
  rw [spin_value hp hJ]
  have z:0<p:=by linarith
  unfold spinNumerator spinDenominator
  positivity [sub_nonneg.mpr hp]

theorem strip {p J:ℚ} (hp:3≤p) (Jz:0≤J):
    p-22/39≤transfer J p ∧ transfer J p<p+1 := by
  exact ⟨by linarith only [floor_sign hp Jz],by linarith only [ceil_sign hp Jz]⟩

theorem adjacent {p J:ℚ} (hp:3≤p) (Jz:0≤J):
    2/((2*J+3)*(2*J+7))<transfer (J+2) p-transfer J p :=
  sub_pos.mp (spin_sign hp Jz)

def value (b l:ℕ):ℚ:=transfer (2*(l:ℚ)) (oddCharge b)
theorem charge_lo (b:ℕ):3≤oddCharge b :=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]

theorem spin_step (b l:ℕ) : 2/((4*(l:ℚ)+3)*(4*(l:ℚ)+7))<value b (l+1)-value b l :=by
  have A:2*((l:ℚ)+1)=2*(l:ℚ)+2:=by ring
  have B:4*(l:ℚ)=2*(2*(l:ℚ)):=by ring
  simpa only [value,Nat.cast_add,Nat.cast_one,A,B] using adjacent (charge_lo b) (show 0≤2*(l:ℚ) by positivity)

theorem spin_order (b:ℕ): StrictMono (value b) := by
  apply strictMono_nat_of_lt_succ
  intro l
  have H:=spin_step b l
  have pos:0<(2:ℚ)/((4*l+3)*(4*l+7)):=by positivity
  linarith

theorem charge_order {b c:ℕ} (h:b<c) (l k:ℕ):17/39<value c k-value b l := by
  obtain ⟨_,L⟩:=strip (charge_lo b) (show 0≤2*(l:ℚ) by positivity)
  obtain ⟨U,_⟩:=strip (charge_lo c) (show 0≤2*(k:ℚ) by positivity)
  have e:(b:ℚ)+1≤c:=by exact_mod_cast (show b+1≤c by omega)
  unfold value oddCharge at *
  linarith

theorem spin_band_gap {b l k:ℕ} (h:l<k) (band:k≤5):2/437<value b k-value b l :=by
  have le:l≤4:=by omega
  have cap:(2:ℚ)/437≤2/((4*(l:ℚ)+3)*(4*(l:ℚ)+7)) :=by
    interval_cases l <;> norm_num
  have step:=cap.trans_lt (spin_step b l)
  have order: value b (l+1)≤value b k:=(spin_order b).monotone (by omega)
  linarith

theorem distinct_gap {b c l k:ℕ} (s:l≤5) (t:k≤5) (different:b≠c ∨ l≠k):
    2/437 < |value b l-value c k| :=by
  rcases lt_trichotomy b c with H|rfl|H
  · have D:=charge_order H l k
    rw [abs_of_neg (by linarith : value b l-value c k<0)];linarith
  · have h:l≠k:=different.resolve_left (by simp)
    rcases lt_or_gt_of_ne h with H|H
    · have D:=spin_band_gap (b:=b) H t
      rw [abs_of_neg (by linarith : value b l-value b k<0)];linarith
    · have D:=spin_band_gap (b:=b) H s
      rw [abs_of_pos (by linarith : 0<value b l-value b k)];exact D
  · have D:=charge_order H k l
    rw [abs_of_pos (by linarith : 0<value b l-value c k)];linarith

theorem stable_decode {b c l k:ℕ} (s:l≤5) (t:k≤5) {z:ℚ}
    (first:|z-value b l|≤1/437) (second:|z-value c k|≤1/437):b=c ∧ l=k := by
  by_contra bad
  have D:=distinct_gap s t (not_and_or.mp bad)
  rw [abs_le] at first second
  have C:|value b l-value c k|≤2/437 := by
    rw [abs_le];constructor <;> linarith only [first.1,first.2,second.1,second.2]
  exact (not_lt_of_ge C) D

theorem limiting_gap : Tendsto (fun b=>value b 5-value b 4) atTop (𝓝 (2/437)) :=by
  have L: Tendsto (fun b=>transfer 8 (oddCharge b)-oddCharge b) atTop (𝓝 (-1/(2*(2*8+3)))) :=
    (MellinOddKKFirstRadialSpinTransfer.sharp_limit (by norm_num : (0:ℚ)≤8)).comp oddCharge_atTop
  have R: Tendsto (fun b=>transfer 10 (oddCharge b)-oddCharge b) atTop (𝓝 (-1/(2*(2*10+3)))) :=
    (MellinOddKKFirstRadialSpinTransfer.sharp_limit (by norm_num : (0:ℚ)≤10)).comp oddCharge_atTop
  have H:=R.sub L
  have eq:(-1:ℚ)/(2*(2*10+3))-(-1)/(2*(2*8+3))=2/437:=by norm_num
  rw [eq] at H
  apply H.congr' (.of_forall fun b=>?_)
  change transfer 10 (oddCharge b)-oddCharge b-(transfer 8 (oddCharge b)-oddCharge b)=_
  norm_num [value] <;> ring

theorem larger_noise_ambiguous {e:ℚ} (h:1/437<e) :
    ∃b:ℕ,∃z:ℚ, |z-value b 4|<e ∧ |z-value b 5|<e :=by
  obtain ⟨b,B⟩:=(limiting_gap.eventually_lt_const (show 2/437<2*e by linarith)).exists
  have H:=spin_band_gap (b:=b) (l:=4) (k:=5) (by decide) (by decide)
  refine ⟨b,(value b 4+value b 5)/2,?_⟩
  rw [abs_lt,abs_lt];constructor <;> constructor <;> linarith
#print axioms stable_decode
#print axioms larger_noise_ambiguous
end AdS4CFT3.MellinOddKKRadialLabelSeparation
