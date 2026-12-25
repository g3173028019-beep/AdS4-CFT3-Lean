import AdS4CFT3.HydroElectricRNFiniteKExtremalEuclideanRootBounds
/-!
# Euclidean-to-static extremal UV Wronskian estimate

For the genuine normalized static decaying field X and the
genuine positive-Euclidean wave Y, let P=f X' and
W=f X Y'−YP. Their actual derivative is W'=2r XY'.
Subtracting 2r XY leaves −2r X'Y. The crucial estimate
uses only an upper bound on X' and positive uniform bounds
on Y; no bounded absolute static slope is required. Two
monotone combinations prove an O(r) UV slope bound even
when the static ordinary tip derivative diverges.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

def matchWronskian (X P Y D:ℝ→ℝ) (u:ℝ):ℝ:=
  X u*f 3 u*D u-Y u*P u

lemma actual_match_wronskian_deriv {K c r:ℝ} {X E Z P Y D W:ℝ→ℝ}
    (A:RealExteriorWave K c 0 X E Z) (B:RealExteriorWave K c r Y D W)
    (Pd:∀u∈Ioo (0:ℝ) 1,HasDerivAt P (V 3 K c u*X u) u)
    (Pe:∀u∈Ioo (0:ℝ) 1,P u=f 3 u*E u)
    {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (matchWronskian X P Y D) (2*r*X u*D u) u:=by
  have H:=(((A.fieldD u U).fun_mul (fp_is_deriv 3 u)).fun_mul (B.slopeD u U)).fun_sub
    ((B.fieldD u U).fun_mul (Pd u U))
  apply H.congr_deriv
  rw [Pe u U]
  have Eq:=B.eqn u U
  unfold RNRealOp at Eq
  linear_combination (norm:=ring) X u*Eq

lemma actual_W_sub_source_deriv {K c r:ℝ} {X E Z P Y D W:ℝ→ℝ}
    (A:RealExteriorWave K c 0 X E Z) (B:RealExteriorWave K c r Y D W)
    (Pd:∀u∈Ioo (0:ℝ) 1,HasDerivAt P (V 3 K c u*X u) u)
    (Pe:∀u∈Ioo (0:ℝ) 1,P u=f 3 u*E u)
    {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt (fun v=>matchWronskian X P Y D v-2*r*X v*Y v) (-2*r*E u*Y u) u:=by
  apply ((actual_match_wronskian_deriv A B Pd Pe U).fun_sub
    (((A.fieldD u U).const_mul (2*r)).fun_mul (B.fieldD u U))).congr_deriv
  ring

lemma real_mono_limits {F:ℝ→ℝ} {l h:ℝ}
    (M:MonotoneOn F (Ioo 0 1)) (L:Tendsto F (𝓝[>](0:ℝ)) (𝓝 l))
    (H:Tendsto F (𝓝[<](1:ℝ)) (𝓝 h)):l≤h:=by
  have I:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  have left:l≤F (1/2):=by
    apply le_of_tendsto L
    filter_upwards [Ioo_mem_nhdsGT I.1] with v V
    exact M ⟨V.1,V.2.trans I.2⟩ I V.2.le
  have right:F (1/2)≤h:=by
    apply ge_of_tendsto H
    filter_upwards [Ioo_mem_nhdsLT I.2] with v V
    exact M I ⟨I.1.trans V.1,V.2⟩ V.1.le
  exact left.trans right

lemma actual_match_endpoints {X P Y D:ℝ→ℝ}
    (XC:ContinuousOn X (Icc 0 1)) (YC:ContinuousOn Y (Icc 0 1))
    (DC:ContinuousOn D (Icc 0 1)) (X0:X 0=1) (Y0:Y 0=1) (X1:X 1=0)
    (P0:Tendsto P (𝓝[>](0:ℝ)) (𝓝 (P 0))) (P1:Tendsto P (𝓝[<](1:ℝ)) (𝓝 0)):
    Tendsto (matchWronskian X P Y D) (𝓝[>](0:ℝ)) (𝓝 (D 0-P 0))∧
      Tendsto (matchWronskian X P Y D) (𝓝[<](1:ℝ)) (𝓝 0):=by
  have leftFilter:𝓝[>](0:ℝ)≤𝓝[Icc 0 1] 0:=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Icc_self))
  have rightFilter:𝓝[<](1:ℝ)≤𝓝[Icc 0 1] 1:=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Icc_self))
  have xL: Tendsto X (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [X0] using (XC 0 (by norm_num)).tendsto.mono_left leftFilter
  have xR: Tendsto X (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa [X1] using (XC 1 (by norm_num)).tendsto.mono_left rightFilter
  have yL: Tendsto Y (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [Y0] using (YC 0 (by norm_num)).tendsto.mono_left leftFilter
  have yR: Tendsto Y (𝓝[<](1:ℝ)) (𝓝 (Y 1)):=(YC 1 (by norm_num)).tendsto.mono_left rightFilter
  have dL:Tendsto D (𝓝[>](0:ℝ)) (𝓝 (D 0)):=(DC 0 (by norm_num)).tendsto.mono_left leftFilter
  have dR:Tendsto D (𝓝[<](1:ℝ)) (𝓝 (D 1)):=(DC 1 (by norm_num)).tendsto.mono_left rightFilter
  have fL:Tendsto (f 3) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv 3 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have fR:Tendsto (f 3) (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa [f] using (fp_is_deriv 3 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  unfold matchWronskian
  exact ⟨by simpa using (((xL.mul fL).mul dL).sub (yL.mul P0)),
    by simpa using (((xR.mul fR).mul dR).sub (yR.mul P1))⟩

theorem actual_wronskian_UV_match {K c r B M:ℝ} (r0:0<r) (B0:0≤B) (M0:0≤M)
    {X E Z P Y D W:ℝ→ℝ}
    (A:RealExteriorWave K c 0 X E Z) (J:RealExteriorWave K c r Y D W)
    (X0:X 0=1) (Y0:Y 0=1) (X1:X 1=0) (DC:ContinuousOn D (Icc 0 1))
    (Pd:∀u∈Ioo (0:ℝ) 1,HasDerivAt P (V 3 K c u*X u) u)
    (Pe:∀u∈Ioo (0:ℝ) 1,P u=f 3 u*E u)
    (P0:Tendsto P (𝓝[>](0:ℝ)) (𝓝 (P 0))) (P1:Tendsto P (𝓝[<](1:ℝ)) (𝓝 0))
    (Eupper:∀u∈Ioo (0:ℝ) 1,E u≤B)
    (Ybounds:∀u∈Ioo (0:ℝ) 1,0≤Y u∧Y u≤M):
    |D 0-P 0|≤2*(1+M*(1+B))*r:=by
  let G:=fun u=>matchWronskian X P Y D u-2*r*X u*Y u
  let H:=fun u=>G u+2*r*B*M*u
  let L:=fun u=>-(G u+2*r*M*X u-2*r*B*M*u)
  let h0:=D 0-P 0-2*r
  have Gd:∀u∈Ioo (0:ℝ) 1,HasDerivAt G (-2*r*E u*Y u) u:=
    fun u U=>actual_W_sub_source_deriv A J Pd Pe U
  have Hd:∀u∈Ioo (0:ℝ) 1,HasDerivAt H (2*r*(B*M-E u*Y u)) u:=by
    intro u U
    apply ((Gd u U).fun_add ((hasDerivAt_id' u).const_mul (2*r*B*M))).congr_deriv
    ring
  have Ld:∀u∈Ioo (0:ℝ) 1,HasDerivAt L (2*r*(B*M-E u*(M-Y u))) u:=by
    intro u U
    apply (((Gd u U).fun_add ((A.fieldD u U).const_mul (2*r*M))).fun_sub
      ((hasDerivAt_id' u).const_mul (2*r*B*M))).neg.congr_deriv
    ring
  have HM:MonotoneOn H (Ioo 0 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · intro u U;exact (Hd u U).continuousAt.continuousWithinAt
    · intro u U;exact (Hd u (interior_subset U)).differentiableAt.differentiableWithinAt
    · intro u U
      have W:u∈Ioo (0:ℝ) 1:=interior_subset U
      rw [(Hd u W).deriv]
      have T: E u*Y u≤B*M:=mul_le_mul (Eupper u W) (Ybounds u W).2 (Ybounds u W).1 B0
      exact mul_nonneg (by positivity) (sub_nonneg.mpr T)
  have LM:MonotoneOn L (Ioo 0 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · intro u U;exact (Ld u U).continuousAt.continuousWithinAt
    · intro u U;exact (Ld u (interior_subset U)).differentiableAt.differentiableWithinAt
    · intro u U
      have W:u∈Ioo (0:ℝ) 1:=interior_subset U
      rw [(Ld u W).deriv]
      obtain ⟨y0,y1⟩:=Ybounds u W
      have T:E u*(M-Y u)≤B*M:=mul_le_mul (Eupper u W) (by linarith) (by linarith) B0
      exact mul_nonneg (by positivity) (sub_nonneg.mpr T)
  obtain ⟨WL,WR⟩:=actual_match_endpoints A.fieldC J.fieldC DC X0 Y0 X1 P0 P1
  have leftFilter:𝓝[>](0:ℝ)≤𝓝[Icc 0 1] 0:=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Icc_self))
  have rightFilter:𝓝[<](1:ℝ)≤𝓝[Icc 0 1] 1:=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Icc_self))
  have xL:Tendsto X (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [X0] using (A.fieldC 0 (by norm_num)).tendsto.mono_left leftFilter
  have xR:Tendsto X (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa [X1] using (A.fieldC 1 (by norm_num)).tendsto.mono_left rightFilter
  have yL:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [Y0] using (J.fieldC 0 (by norm_num)).tendsto.mono_left leftFilter
  have yR:Tendsto Y (𝓝[<](1:ℝ)) (𝓝 (Y 1)):=(J.fieldC 1 (by norm_num)).tendsto.mono_left rightFilter
  have Gleft:Tendsto G (𝓝[>](0:ℝ)) (𝓝 h0):=by
    simpa [G,h0,mul_assoc] using WL.sub ((tendsto_const_nhds.mul xL).mul yL :
      Tendsto (fun u=>2*r*X u*Y u) (𝓝[>](0:ℝ)) (𝓝 (2*r*1*1)))
  have GR:Tendsto G (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa [G] using WR.sub ((tendsto_const_nhds.mul xR).mul yR :
      Tendsto (fun u=>2*r*X u*Y u) (𝓝[<](1:ℝ)) (𝓝 (2*r*0*Y 1)))
  have uL:Tendsto (fun u:ℝ=>u) (𝓝[>](0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
  have uR:Tendsto (fun u:ℝ=>u) (𝓝[<](1:ℝ)) (𝓝 1):=nhdsWithin_le_nhds
  have HL:Tendsto H (𝓝[>](0:ℝ)) (𝓝 h0):=by
    simpa [H] using Gleft.add (uL.const_mul (2*r*B*M))
  have HR:Tendsto H (𝓝[<](1:ℝ)) (𝓝 (2*r*B*M)):=by
    simpa [H] using GR.add (uR.const_mul (2*r*B*M))
  have LL:Tendsto L (𝓝[>](0:ℝ)) (𝓝 (-(h0+2*r*M))):=by
    simpa [L] using ((Gleft.add (xL.const_mul (2*r*M))).sub (uL.const_mul (2*r*B*M))).neg
  have LR:Tendsto L (𝓝[<](1:ℝ)) (𝓝 (2*r*B*M)):=by
    simpa [L] using ((GR.add (xR.const_mul (2*r*M))).sub (uR.const_mul (2*r*B*M))).neg
  have lower:=real_mono_limits LM LL LR
  have upper:=real_mono_limits HM HL HR
  dsimp [h0] at lower upper
  rw [abs_le]
  constructor <;>nlinarith [mul_nonneg r0.le (mul_nonneg B0 M0),mul_nonneg r0.le M0]

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
