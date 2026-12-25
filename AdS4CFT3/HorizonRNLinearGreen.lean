import AdS4CFT3.HorizonRNTrace
/-! # Continuous linear maps for fixed complex frequency
Whole radial profile, derivative trace at the UV, and the integrated
normalizable coefficient are actual operators on continuous bulk fields. -/
noncomputable section
open Real Complex Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.Planar.Hor.RN.Kernel
lemma tail_add{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(W Y:X)(u:ℝ):tail a s (W+Y) u=tail a s W u+tail a s Y u:=by
 unfold tail;rw[←intervalIntegral.integral_add (gi ha hs W ..) (gi ha hs Y ..)]
 apply intervalIntegral.integral_congr;intro v _;unfold g atom DC.lift
 by_cases h:v=1 <;> simp [h,mul_add]
lemma tail_smul(a:ℝ)(s c:ℂ)(W:X)(u:ℝ):tail a s (c • W) u=c*tail a s W u:=by
 unfold tail;rw[←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro v _
 by_cases h:v=1 <;> simp [g,atom,DC.lift,h,smul_eq_mul] <;> ring
lemma V_smul(a:ℝ)(s c:ℂ)(D W:X)(u:ℝ):V a s D (c • W) u=c*V a s D W u:=by
 unfold V;rw[←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro v _
 unfold q safe;rw[tail_smul];ring
def radLin{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D:X):X→ₗ[ℂ]X where
 toFun Y:=⟨fun u=>V a s D Y u,(VC ha hs D Y).comp continuous_subtype_val⟩
 map_add' W Y:=by
   ext u;change V a s D (W+Y) u=V a s D W u+V a s D Y u
   have e:=Vsub ha hs D (W+Y) Y u;rw[add_sub_cancel_right] at e
   exact (eq_sub_iff_add_eq.mp e).symm
 map_smul' c W:=by ext u;exact V_smul a s c D W u
def op{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D:X):X→L[ℂ]X:=(radLin ha hs D).mkContinuous (cost a D) (fun W=>(ContinuousMap.norm_le _ (mul_nonneg (cost_non ha D) (norm_nonneg W))).mpr (fun u=>VB ha hs D W u.property))
def uvLin{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re):X→ₗ[ℂ]ℂ where
 toFun W:=flux a s W 0
 map_add' W Y:=by unfold flux;rw[tail_add ha hs,mul_add]
 map_smul' c W:=by unfold flux;rw[tail_smul];change _=c*(_*_);ring
def J{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re):X→L[ℂ]ℂ:=(uvLin ha hs).mkContinuous 1 (fun W=>by
 have b:=fluxB ha hs W (u:=0) (by norm_num);simpa [uvLin] using b)
def avgLin:X→ₗ[ℂ]ℂ where
 toFun:=Mode.average
 map_add' W Y:=by
   unfold Mode.average;rw[←intervalIntegral.integral_add ((DC.liftC W).intervalIntegrable ..) ((DC.liftC Y).intervalIntegrable ..)];rfl
 map_smul' c W:=by unfold Mode.average;change _=c*_;rw[←intervalIntegral.integral_const_mul];rfl
def avgCLM:X→L[ℂ]ℂ:={toLinearMap:=avgLin,cont:=Mode.avg_cont}
lemma fixed_form{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W:X)(ok:small a D W):
 H a s D W-1=op ha hs D (W*H a s D W):=by
 rw[←fixed ha hs D W ok];ext u
 change 1+V a s D (W*H a s D W) u-1=V a s D (W*F ha hs D W (H a s D W)) u
 rw[fixed ha hs D W ok];ring
end AdS4CFT3.Planar.Hor.RN.Kernel
