import AdS4CFT3.MellinOddKKConnectedGammaTangent
import AdS4CFT3.MellinOddKKConnectedRadialClosure
/-!
# The physical connected spectrum is not an exact Gamma cumulant tower

The appropriate test allows the reference shape and scale to vary
with the external charge. The second test also removes any choice
of origin, since only cumulants of orders two through four enter.
Both statements require only the finite set of descendant-subtracted
source entries at the stated spin. Finite agreement of leading slopes
is not an identification of a full distribution.
-/
namespace AdS4CFT3.MellinOddKKConnectedGammaObstruction
open Filter
open scoped Topology
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKConnectedRadialClosure (actual physical_limit tower)
open MellinOddKKConnectedChargeLimit (offset)
open MellinOddKKConnectedGammaTangent (disc linearTerm tangent forbid_three forbid_four)
noncomputable section
def P (b:ℕ):ℝ := (oddCharge b:ℝ)
def K (l q b:ℕ):ℝ := actual (oddCharge b) q l
def Covers (q l:ℕ) : Prop := ∀b k,k≤q→MellinOddKKChargeReadout.spectrum (oddCharge b) k l=
    MellinOddKKSixthTriangle.table (oddCharge b) k l
theorem subcover {q k l:ℕ} (h:Covers q l) (d:k≤q) : Covers k l :=
  fun b j hj=>h b j (hj.trans d)
def ordinaryCoeff (l:ℕ) : ℚ := 2*offset 1 l+offset 3 l-4*offset 2 l
def translatedCoeff (l:ℕ) : ℚ := 12*offset 2 l+2*offset 4 l-12*offset 3 l

theorem ordinary {l:ℕ} (d:3+l≤6) (src:Covers 3 l) :
    Tendsto (fun b=>disc 1 2 (K l 1 b) (K l 2 b) (K l 3 b)/P b) atTop (𝓝 (ordinaryCoeff l:ℝ)) := by
  have h1:Tendsto (fun b=>K l 1 b-1*P b) atTop (𝓝 (offset 1 l:ℝ)) := by
    simpa [K,P,Nat.factorial] using physical_limit (q:=1) (l:=l) (by decide) (by omega) (subcover src (by decide))
  have h2:Tendsto (fun b=>K l 2 b-1*P b) atTop (𝓝 (offset 2 l:ℝ)) := by
    simpa [K,P,Nat.factorial] using physical_limit (q:=2) (l:=l) (by decide) (by omega) (subcover src (by decide))
  have h3:Tendsto (fun b=>K l 3 b-2*P b) atTop (𝓝 (offset 3 l:ℝ)) := by
    simpa [K,P,Nat.factorial] using physical_limit (q:=3) (l:=l) (by decide) d src
  have Z:=tangent (u:=1) (v:=2) (by norm_num : (1:ℝ)*1*2=2*1^2) (show Tendsto P atTop atTop from tower) h1 h2 h3
  convert! Z using 1 <;> unfold ordinaryCoeff linearTerm <;> push_cast <;> ring

theorem translated {l:ℕ} (d:4+l≤6) (src:Covers 4 l) :
    Tendsto (fun b=>disc 2 3 (K l 2 b) (K l 3 b) (K l 4 b)/P b) atTop (𝓝 (translatedCoeff l:ℝ)) := by
  have h2:Tendsto (fun b=>K l 2 b-1*P b) atTop (𝓝 (offset 2 l:ℝ)) := by
    simpa [K,P,Nat.factorial] using physical_limit (q:=2) (l:=l) (by decide) (by omega) (subcover src (by decide))
  have h3:Tendsto (fun b=>K l 3 b-2*P b) atTop (𝓝 (offset 3 l:ℝ)) := by
    simpa [K,P,Nat.factorial] using physical_limit (q:=3) (l:=l) (by decide) (by omega) (subcover src (by decide))
  have h4:Tendsto (fun b=>K l 4 b-6*P b) atTop (𝓝 (offset 4 l:ℝ)) := by
    simpa [K,P,Nat.factorial] using physical_limit (q:=4) (l:=l) (by decide) d src
  have Z:=tangent (u:=2) (v:=3) (by norm_num : (2:ℝ)*1*6=3*2^2) (show Tendsto P atTop atTop from tower) h2 h3 h4
  convert! Z using 1 <;> unfold translatedCoeff linearTerm <;> push_cast <;> ring

theorem ordinary_coefficients :
    [ordinaryCoeff 0,ordinaryCoeff 1,ordinaryCoeff 2,ordinaryCoeff 3]=
    [-1504/189,-30080/3773,-138144/17303,-8709632/1090125] := by decide +kernel
theorem translated_coefficients :
    [translatedCoeff 0,translatedCoeff 1,translatedCoeff 2]=
    [227264/4725,16511232/343343,2021678784/42063593] := by decide +kernel

theorem ordinary_negative {l:ℕ} (d:3+l≤6) : (ordinaryCoeff l:ℝ)<0 := by
  have h:l≤3:=by omega
  interval_cases l <;> norm_num [ordinaryCoeff,offset]
theorem translated_positive {l:ℕ} (d:4+l≤6) : 0<(translatedCoeff l:ℝ) := by
  have h:l≤2:=by omega
  interval_cases l <;> norm_num [translatedCoeff,offset]

theorem no_ordinary {l:ℕ} (d:3+l≤6) (src:Covers 3 l) :
    ∀ᶠ b in atTop, ¬∃k t:ℝ,K l 1 b=k*t ∧ K l 2 b=k*t^2 ∧ K l 3 b=2*k*t^3 := by
  filter_upwards [(ordinary d src).eventually_lt_const (ordinary_negative d)] with b hb
  apply forbid_three
  intro h;rw [h,zero_div] at hb;exact lt_irrefl _ hb

theorem no_translation {l:ℕ} (d:4+l≤6) (src:Covers 4 l) :
    ∀ᶠ b in atTop, ¬∃k t:ℝ,K l 2 b=k*t^2 ∧ K l 3 b=2*k*t^3 ∧ K l 4 b=6*k*t^4 := by
  filter_upwards [(translated d src).eventually_const_lt (translated_positive d)] with b hb
  apply forbid_four
  intro h;rw [h,zero_div] at hb;exact lt_irrefl _ hb
#print axioms no_translation
end
end AdS4CFT3.MellinOddKKConnectedGammaObstruction
