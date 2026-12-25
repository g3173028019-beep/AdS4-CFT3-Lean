import AdS4CFT3.BulkScalarAlternateShapeRate
import AdS4CFT3.BulkScalarAlternateShapeVolume
import AdS4CFT3.BulkScalarAlternateFisher

/-!
# Data processing and contracted Fisher directions in alternate quantization

Every nested pair of off-center vacuum disks admits a center path of
speed at most its radial speed. Combining the moving-domain square
derivative with the actual trace-relative cutoff dictionary proves
monotonicity for every normalizable scalar branch Δ>1/2. Polarizing
the inclusion gain also constrains mixed Fisher directions; their
off-diagonal difference is not itself required to have a fixed sign.
-/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace AdS4CFT3.ScalarPacket.Shape
open BulkBallGravity

theorem nested_normalizable_energy (U : CauchyData) (Q : ContDiff ℝ 1 (kinetic3 U)) {d r R L : ℝ}
    (D : 1/2<d) (rp : 0<r) (lp : 0<L) (a b A B : ℝ) (inc : includes a b r A B R) :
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
    have I:=alternate_flow_readout U lp D ox oy vx vy (log r)
    have J:=alternate_flow_readout U lp D ox oy vx vy (log R)
    rw [exp_log rp,x0,y0] at I
    rw [exp_log (rp.trans h),x1,y1] at J
    rw [I,J]
    exact mul_le_mul_of_nonneg_left (monotone_normalizable_flow U Q D causal ox oy (log_le_log rp h.le)) (by positivity)

theorem slow_coherent_data_processing {U : CauchyData} (C : ContDiff ℝ 2 U.amp) (V : ContDiff ℝ 1 U.vel)
    {d L r R a b A B E1 E2 : ℝ} (F1 : ImprovedWeylCuts U L r d a b) (F2 : ImprovedWeylCuts U L R d A B)
    (D : 1/2<d) (lp : 0<L) (rp : 0<r) (inc : includes a b r A B R)
    (S1 : Tendsto F1.rel (𝓝[>] 0) (𝓝 E1)) (S2 : Tendsto F2.rel (𝓝[>] 0) (𝓝 E2)) : E1≤E2 := by
  rw [tendsto_nhds_unique S1 (improved_ume_limit F1 D lp rp),
      tendsto_nhds_unique S2 (improved_ume_limit F2 D lp (rp.trans_le inc.1))]
  exact nested_normalizable_energy U (kinetic_regular U C V) D rp lp a b A B inc

def gain (U : CauchyData) (L d r R a b A B : ℝ) := squareEnergy U L R d A B-squareEnergy U L r d a b
def gainPair (U V : CauchyData) (L d r R a b A B : ℝ) :=
  polarizedCutoffPair U V L R d A B-polarizedCutoffPair U V L r d a b

theorem gain_polarization (U V : CauchyData) {d r R : ℝ} (D : 1/2<d) (rp : 0<r) (Rp : 0<R)
    (L a b A B x y : ℝ) :
    gain (U.mix V x y) L d r R a b A B=x^2*gain U L d r R a b A B+
      2*x*y*gainPair U V L d r R a b A B+y^2*gain V L d r R a b A B := by
  unfold gain gainPair
  rw [alternate_polarization U V D rp,alternate_polarization U V D Rp]; ring

theorem fisher_gain_bound (U V : CauchyData) (U2 : ContDiff ℝ 2 U.amp) (U1 : ContDiff ℝ 1 U.vel)
    (V2 : ContDiff ℝ 2 V.amp) (V1 : ContDiff ℝ 1 V.vel) {d L r R a b A B : ℝ}
    (D : 1/2<d) (lp : 0<L) (rp : 0<r) (inc : includes a b r A B R) :
    (gainPair U V L d r R a b A B)^2≤gain U L d r R a b A B*gain V L d r R a b A B := by
  have H (t:ℝ) : 0≤gain V L d r R a b A B*(t*t)+2*gainPair U V L d r R a b A B*t+gain U L d r R a b A B := by
    have C : ContDiff ℝ 2 (U.mix V 1 t).amp := (U2.const_smul (1:ℝ)).add (V2.const_smul t)
    have W : ContDiff ℝ 1 (U.mix V 1 t).vel := (U1.const_smul (1:ℝ)).add (V1.const_smul t)
    have N:=sub_nonneg.mpr (nested_normalizable_energy _ (kinetic_regular _ C W) D rp lp a b A B inc)
    change 0≤gain (U.mix V 1 t) L d r R a b A B at N
    rw [gain_polarization U V D rp (rp.trans_le inc.1)] at N
    linarith only [N]
  have T:=discrim_le_zero H
  unfold discrim at T; nlinarith only [T]

#print axioms slow_coherent_data_processing
#print axioms fisher_gain_bound
end AdS4CFT3.ScalarPacket.Shape
