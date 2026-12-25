import AdS4CFT3.BulkScalarPacketVirialResponse
import AdS4CFT3.BulkScalarPacketShapeEnergyChart
import AdS4CFT3.BulkScalarPacketDataProcessing

/-!
# Relative entropy monotonicity through the Breitenlohner–Freedman bound

Unlike the direct dominant-energy argument, this proof includes
negative m² and the no-log BF endpoint. For smooth Cauchy profiles
the *actual* moving-half-ball derivative is the integral of a sum of
squares after applying the half-ball virial identity. The result holds
for arbitrary nested off-center disks, including internal tangencies;
the pointwise bare energy density need not be nonnegative.
-/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace AdS4CFT3.ScalarPacket.Shape
open BulkBallGravity

def reindex : Three→L[ℝ]Point :=
  ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)).prod (ContinuousLinearMap.proj 2)

theorem reindex_at (p : Three) : reindex p=chartPoint p := rfl

theorem amp_regular (U : CauchyData) : ContDiff ℝ 1 (amp3 U) := U.ampC.comp reindex.contDiff

theorem kinetic_regular (U : CauchyData) (C : ContDiff ℝ 2 U.amp) (V : ContDiff ℝ 1 U.vel) :
    ContDiff ℝ 1 (kinetic3 U) := by
  have J : ContDiff ℝ 1 (fun x:Point×Point=>(fderiv ℝ U.amp x.1) x.2) := C.contDiff_fderiv_apply (m:=1) (by norm_num)
  have grad (v:Point) : ContDiff ℝ 1 (fun P:Three=>U.direction v (chartPoint P)) := by
    have g : ContDiff ℝ 1 (fun P:Three=>(chartPoint P,v)) := reindex.contDiff.prodMk contDiff_const
    change ContDiff ℝ 1 ((fun z:Point×Point=>(fderiv ℝ U.amp z.1) z.2) ∘ (fun P:Three=>(chartPoint P,v)))
    exact J.comp g
  have v : ContDiff ℝ 1 (fun P:Three=>U.vel (chartPoint P)) := V.comp reindex.contDiff
  have gx:=grad eX; have gy:=grad eY; have gz:=grad eZ
  change ContDiff ℝ 1 (fun P:Three=>(U.vel (chartPoint P))^2+(U.direction eX (chartPoint P))^2+
    (U.direction eY (chartPoint P))^2+(U.direction eZ (chartPoint P))^2)
  exact ((((v.pow 2).add (gx.pow 2)).add (gy.pow 2)).add (gz.pow 2))

theorem amp_jet (U : CauchyData) (p w : Three) :
    fderiv ℝ (amp3 U) p w=w 0*U.direction eX (chartPoint p)+
      w 1*U.direction eY (chartPoint p)+w 2*U.direction eZ (chartPoint p) := by
  have H:=((U.ampC.differentiable one_ne_zero (chartPoint p)).hasFDerivAt).comp p reindex.hasFDerivAt
  have J : fderiv ℝ (amp3 U) p=_ := H.fderiv
  have decomp : reindex w=w 0 • eX+w 1 • eY+w 2 • eZ := by
    ext <;> simp [eX,eY,eZ,reindex,smul_eq_mul]
  rw [J]; change (fderiv ℝ U.amp (chartPoint p)) (reindex w)=_
  rw [decomp,map_add,map_add,map_smul,map_smul,map_smul]; rfl

theorem positive_corrected (U : CauchyData) {vx vy : ℝ} (causal : vx^2+vy^2≤1)
    (d a b t : ℝ) {p : Three} (zp : 0<p 2) :
    0≤correctedRate (kinetic3 U) (amp3 U) (2*d-2) d a b vx vy t p := by
  let r:=exp t
  let x:=orbit a b vx vy t p
  let u:=amp3 U x
  let v:=U.vel (chartPoint x)
  let gx:=U.direction eX (chartPoint x); let gy:=U.direction eY (chartPoint x); let gz:=U.direction eZ (chartPoint x)
  have kinetic : kinetic3 U x=v^2+gx^2+gy^2+gz^2 := rfl
  have A : shapeWeight r vx vy (r*p 0) (r*p 1) (r*p 2)=r^2*shapeWeight 1 vx vy (p 0) (p 1) (p 2) := by
    unfold shapeWeight; ring
  have B : along (amp3 U) a b vx vy t p=boostDot r vx vy (r*p 0) (r*p 1) (r*p 2) gx gy gz := by
    unfold along; rw [amp_jet]
    have X : speed vx vy t p 0=r*(p 0+vx) := rfl
    have Y : speed vx vy t p 1=r*(p 1+vy) := rfl
    have Z : speed vx vy t p 2=r*(p 2+0) := rfl
    rw [X,Y,Z]; unfold boostDot; change _= (r*p 0+r*vx)*gx+(r*p 1+r*vy)*gy+(r*p 2)*gz; ring
  let s:=2*d-2
  have ratio : pref (s+4) t=pref (s+2) t*r^2 := by
    unfold pref r; rw [show (s+4)*t=(s+2)*t+t*2 by ring,exp_add,exp_mul t 2,rpow_two]
  have energy:=shape_nonnegative causal r (r*p 0) (r*p 1) (r*p 2) d u v gx gy gz
  rw [A] at energy
  change 0≤(p 2)^s*(pref (s+4) t*shapeWeight 1 vx vy (p 0) (p 1) (p 2)*kinetic3 U x+
    2*d*pref (s+2) t*((s+2)*u^2+2*u*along (amp3 U) a b vx vy t p))
  rw [kinetic,ratio,B,show s+2=2*d by dsimp [s]; ring]
  apply mul_nonneg (rpow_nonneg zp.le _)
  convert mul_nonneg (exp_pos ((2*d)*t)).le energy using 1 <;> unfold pref <;> ring

theorem monotone_flow (U : CauchyData) (Q : ContDiff ℝ 1 (kinetic3 U)) {d vx vy : ℝ}
    (D : 3/2≤d) (causal : vx^2+vy^2≤1) (a b : ℝ) :
    Monotone (flowEnergy (kinetic3 U) (amp3 U) (2*d-2) d a b vx vy) := by
  have s1 : 1≤2*d-2 := by linarith only [D]
  have H:=corrected_shape_derivative Q (amp_regular U) s1 d a b vx vy
  apply monotone_of_deriv_nonneg (fun t=>(H t).differentiableAt); intro t; rw [(H t).deriv]
  apply setIntegral_nonneg (capRegion_meas 0 0 1); intro p hp
  exact positive_corrected U causal d a b t hp.1

theorem bf_nested_energy (U : CauchyData) (Q : ContDiff ℝ 1 (kinetic3 U)) {d r R : ℝ}
    (D : 3/2≤d) (rp : 0<r) (L a b A B : ℝ) (inc : includes a b r A B R) :
    squareEnergy U L r d a b≤squareEnergy U L R d A B := by
  obtain ⟨hr,hd⟩:=inc
  rcases hr.eq_or_lt with h|h
  · subst R
    have e : A=a := by nlinarith only [hd,sq_nonneg (A-a),sq_nonneg (B-b)]
    have f : B=b := by nlinarith only [hd,sq_nonneg (A-a),sq_nonneg (B-b)]
    rw [e,f]
  · let vx:=(A-a)/(R-r); let vy:=(B-b)/(R-r)
    have hp:=sub_pos.mpr h
    have causal : vx^2+vy^2≤1 := by
      unfold vx vy; rw [div_pow,div_pow,←add_div,div_le_one (sq_pos_of_pos hp)]; exact hd
    let ox:=a-r*vx; let oy:=b-r*vy
    have x0 : ox+r*vx=a := by unfold ox; ring
    have y0 : oy+r*vy=b := by unfold oy; ring
    have x1 : ox+R*vx=A := by unfold ox vx; field_simp [hp.ne'] <;> ring
    have y1 : oy+R*vy=B := by unfold oy vy; field_simp [hp.ne'] <;> ring
    have D1 : 1≤d := by linarith only [D]
    have I:=packet_flow_readout U L ox oy vx vy (log r) D1
    have J:=packet_flow_readout U L ox oy vx vy (log R) D1
    rw [exp_log rp,x0,y0] at I
    rw [exp_log (rp.trans h),x1,y1] at J
    rw [I,J]
    exact mul_le_mul_of_nonneg_left (monotone_flow U Q D causal ox oy (log_le_log rp h.le)) (by positivity)

theorem bf_coherent_data_processing {U : CauchyData} (C : ContDiff ℝ 2 U.amp) (V : ContDiff ℝ 1 U.vel)
    {d L r R a b A B E1 E2 : ℝ} (F1 : WeylCuts U L r d a b) (F2 : WeylCuts U L R d A B)
    (D : 3/2≤d) (lp : 0<L) (rp : 0<r) (inc : includes a b r A B R)
    (S1 : Tendsto F1.relative (𝓝[>] 0) (𝓝 E1)) (S2 : Tendsto F2.relative (𝓝[>] 0) (𝓝 E2)) : E1≤E2 := by
  rw [tendsto_nhds_unique S1 (true_relative_limit F1 lp rp D),
      tendsto_nhds_unique S2 (true_relative_limit F2 lp (rp.trans_le inc.1) D)]
  exact bf_nested_energy U (kinetic_regular U C V) D rp L a b A B inc

#print axioms bf_nested_energy
#print axioms bf_coherent_data_processing
end AdS4CFT3.ScalarPacket.Shape
