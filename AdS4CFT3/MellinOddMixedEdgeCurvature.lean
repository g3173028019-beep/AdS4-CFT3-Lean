import AdS4CFT3.MellinOddGravitySecondExcited
import AdS4CFT3.MellinOddMixedEdgeLimit
import AdS4CFT3.MellinMixedKKBulkCurvature
/-! # Curvature of the charge-resolved mixed one-loop flat limit

The next inward charge requires the actual second excited Einstein primary,
including the spin-four Mack trace. Three adjacent independently determined
CFT weights measure the second finite difference, which tends to 14/15,
exactly the curvature of the independent eleven-dimensional density quotient. -/
namespace AdS4CFT3.MellinOddMixedEdgeCurvature
open Real Filter
open MellinOddKKR4 (ov vC vT)
open MellinOddMixedMeasure (g x)
open MellinOddMixedEdgeRows (raw response edge base leading step vg vv gnext vnext data0)
open MellinOddGravitySecondExcited (s20 ex20)
open MellinOddGravityFirstExcited (p)
open MellinEvenKKR4Sum (f fp)
open MellinKKPhaseGrowth (fs)
open MellinDescendantWeights (hf_succ)
open MellinOddKKRadial (r linear_ratio)
open scoped Topology
noncomputable section
def ratio (b d:ℕ):ℚ:=-((b:ℚ)+1)*(2*b+3)/((d+1)*(4*b+2*d+13))
theorem charge_step (b d:ℕ):ov (b+1+d) b=ratio b d*ov (b+1+d) (b+1):=by
  unfold ov vC vT ratio
  rw [show b+1+3=(b+3)+1 by omega,pow_succ,show 2*(b+1)+1=(2*b+1)+2 by omega,pow_add,
    fs (2*b+1+1),fs (2*b+1),
    show b+1+d+(b+1)+5=(b+1+d+b+5)+1 by omega,hf_succ (b+1+d+b+5),
    show b+1+d-b=d+1 by omega,show b+1+d-(b+1)=d by omega,fs d]
  push_cast;field_simp (disch:=first | positivity | exact (fp _).ne') <;>ring
def H₂ (m:ℕ):ℚ:=(6*(m:ℚ)+11)*(20*m^2+60*m+37)/(15*(2*m+1)*(2*m+3)^2)
theorem data₂ (b:ℕ):raw (b+2) b=base (b+2)*H₂ (b+2):=by
  have v:=charge_step b 1
  have w:=vnext (b+1)
  unfold raw;rw [show b+2-b=2 by omega,ex20,gnext b,gnext (b+1),MellinOddMixedEdgeRows.diag (b+2),v,w]
  unfold vg vv ratio s20 p H₂;push_cast
  field_simp (disch:=first | positivity | exact MellinOddMixedEdgeRows.nzO _ _ | linarith [Nat.cast_nonneg (α:=ℚ) b]) <;>ring
theorem inward₂ (b:ℕ):response (b+2) b=edge (b+2)*H₂ (b+2):=by
  have h:=leading (b+2);unfold response at h ⊢;rw [data0] at h;rw [data₂,←h];ring
def discrete (b:ℕ):ℚ:=let m:=b+2
  (response m b/response m m-2*(response m (b+1)/response m m)+1)/(1-x m (b+1))^2
theorem finite (b:ℕ):(discrete b:ℝ)=(14/15)*(r 4 (7/2) b)^2*r (47/14) (5/2) b:=by
  have nz:edge (b+2)≠0:=by unfold edge MellinOddMixedRatio.d;positivity
  unfold discrete;dsimp only;rw [inward₂,leading,MellinOddMixedEdgeRows.next (b+1),mul_div_cancel_left₀ _ nz,mul_div_cancel_left₀ _ nz]
  unfold H₂ step x r;push_cast
  field_simp (disch:=first | positivity | linarith [Nat.cast_nonneg (α:=ℝ) b]) <;>ring
theorem cft:Tendsto (fun b=>(discrete b:ℝ)) atTop (𝓝 (14/15)):=by
  simp only [finite];simpa using ((tendsto_const_nhds (x:=(14/15:ℝ))).mul ((linear_ratio 4 (7/2) (by norm_num)).pow 2)).mul (linear_ratio (47/14) (5/2) (by norm_num))
theorem holographic:Tendsto (fun b=>(discrete b:ℝ)) atTop (𝓝 (14/15)) ∧
    Tendsto MellinMixedKKBulkCurvature.second (𝓝[<] 1) (𝓝 (14/15)):=⟨cft,MellinMixedKKBulkCurvature.curvature⟩
#print axioms holographic
end
end AdS4CFT3.MellinOddMixedEdgeCurvature
