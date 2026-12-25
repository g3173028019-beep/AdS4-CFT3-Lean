import AdS4CFT3.BulkScalarPacketAbsolute
import AdS4CFT3.BulkScalarPacketRadiusFlow

/-!
# Matching the positive canonical readout to the moving-domain energy

This is not an assumed representation. A common-depth mask, Fubini,
and the continuity of the clipped rays produce the finite-volume
integral of the completed energy on the actual open hemisphere. A
second true change of variables turns it into the fixed unit-domain
flow used in the disk-inclusion calculation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.ScalarPacket.Shape
open BulkBallGravity

def amp3 (U : CauchyData) (P : Three) := U.amp (chartPoint P)
def kinetic3 (U : CauchyData) (P : Three) := spatial U (chartPoint P)
def cartesianSquare (q f : Three→ℝ) (s d a b R : ℝ) (P : Three) :=
  (P 2)^s*((R^2-originSq a b P)*q P+2*d*(f P)^2)/R
def cartesianEnergy (q f : Three→ℝ) (s d a b R : ℝ) :=
  ∫P in capRegion a b R,cartesianSquare q f s d a b R P

theorem complete_product_volume (U : CauchyData) {R d : ℝ} (rp : 0<R) (D : 1≤d) (a b : ℝ) :
    (∫p in openWedge a b R,squareDensity U d (capHeight a b R p.1) p.1 p.2)=
      ∫q in span a b R,squareRay U d (capHeight a b R q) 0 q := by
  let g:=fun p:Point=>squareDensity U d (capHeight a b R p.1) p.1 p.2
  have C : Continuous g := square_cont_comp U D ((height_cont a b R).comp continuous_fst) continuous_fst continuous_snd
  have I : IntegrableOn g (openWedge a b R) :=
    (C.continuousOn.integrableOn_compact (compact_cap a b R)).mono_set (wedge_in_cap rp a b)
  let h:=fun ε (q:Plane)=>squareRay U d (capHeight a b R q) ε q
  have B : Continuous h.uncurry := ray_square_joint U D ((height_cont a b R).comp continuous_snd) continuous_fst continuous_snd
  have J:=continuous_parametric_integral_of_continuous (μ:=volume) B (show IsCompact (span a b R) from isCompact_Icc)
  have K : Tendsto (fun ε:ℝ=>∫p,mask a b R ε g p) (𝓝[>] 0) (𝓝 (∫q in span a b R,h 0 q)) := by
    apply (J.continuousAt.continuousWithinAt.tendsto (x:=0) (s:=Ioi (0:ℝ))).congr'
    filter_upwards [self_mem_nhdsWithin] with ε e
    exact (fubini_cut rp e g I).symm
  exact tendsto_nhds_unique (masked_limit a b R g I) K

theorem completed_cartesian (U : CauchyData) (L a b : ℝ) {R d : ℝ} (rp : 0<R) (D : 1≤d) :
    squareEnergy U L R d a b=π*L^2/2*cartesianEnergy (kinetic3 U) (amp3 U) (2*d-2) d a b R := by
  let g:=fun p:Point=>squareDensity U d (capHeight a b R p.1) p.1 p.2
  have V : (∫P in capRegion a b R,g (chartPoint P))=∫q in span a b R,squareRay U d (capHeight a b R q) 0 q :=
    (chart_setIntegral a b R g).trans (complete_product_volume U rp D a b)
  unfold squareEnergy cartesianEnergy; rw [←V,←integral_const_mul,←integral_const_mul]
  apply setIntegral_congr_fun (capRegion_meas a b R); intro P hp
  change normalization L R*g (chartPoint P)=π*L^2/2*cartesianSquare (kinetic3 U) (amp3 U) (2*d-2) d a b R P
  have W:=(equivalent_domains a b R P).mp hp
  have gap:=sqrt_pos.mp (W.1.trans W.2)
  have S : (capHeight a b R (chartPoint P).1)^2=baseGap a b R (chartPoint P).1 := sq_sqrt gap.le
  unfold g squareDensity cartesianSquare kinetic3 spatial amp3 normalization
  rw [S]; simp only [chartPoint,Prod.fst,Prod.snd,originSq,baseGap]
  field_simp [rp.ne'] <;> ring

theorem orbit_decomposition (a b vx vy t : ℝ) (p : Three) :
    put (a+exp t*vx) (b+exp t*vy) (exp t) p=orbit a b vx vy t p := by
  funext i; fin_cases i
  · change (a+exp t*vx)+exp t*p 0=a+exp t*(p 0+vx); ring
  · change (b+exp t*vy)+exp t*p 1=b+exp t*(p 1+vy); ring
  · change 0+exp t*p 2=0+exp t*(p 2+0); ring

theorem orbit_radius (a b vx vy t : ℝ) (p : Three) :
    originSq (a+exp t*vx) (b+exp t*vy) (orbit a b vx vy t p)=
      (exp t)^2*originSq 0 0 p := by
  unfold originSq; change (a+exp t*(p 0+vx)-(a+exp t*vx))^2+
    (b+exp t*(p 1+vy)-(b+exp t*vy))^2+(0+exp t*(p 2+0))^2=_
  ring

theorem power_prefactor (s t : ℝ) (n : ℕ) :
    pref (s+n) t=(exp t)^s*(exp t)^n := by
  unfold pref; rw [mul_comm,exp_mul,rpow_add (exp_pos _),rpow_natCast]

theorem move_to_unit (q f : Three→ℝ) (s d a b vx vy t : ℝ) :
    cartesianEnergy q f s d (a+exp t*vx) (b+exp t*vy) (exp t)=flowEnergy q f s d a b vx vy t := by
  unfold cartesianEnergy; rw [affine_volume (exp_pos t),←integral_const_mul]; unfold flowEnergy
  apply setIntegral_congr_fun (capRegion_meas 0 0 1); intro p hp
  change (exp t)^3*cartesianSquare q f s d (a+exp t*vx) (b+exp t*vy) (exp t) (put (a+exp t*vx) (b+exp t*vy) (exp t) p)=flowIntegrand q f s d a b vx vy t p
  unfold cartesianSquare flowIntegrand
  rw [orbit_decomposition,orbit_radius]
  have depth : orbit a b vx vy t p 2=exp t*p 2 := by change 0+exp t*(p 2+0)=_; ring
  rw [depth,mul_rpow (exp_pos _).le hp.1.le]
  have h4:=power_prefactor s t 4; have h2:=power_prefactor s t 2
  norm_num only [Nat.cast_ofNat] at h4 h2; rw [h4,h2]
  field_simp [(exp_pos t).ne'] <;> ring

theorem packet_flow_readout (U : CauchyData) (L a b vx vy t : ℝ) {d : ℝ} (D : 1≤d) :
    squareEnergy U L (exp t) d (a+exp t*vx) (b+exp t*vy)=
      π*L^2/2*flowEnergy (kinetic3 U) (amp3 U) (2*d-2) d a b vx vy t := by
  rw [completed_cartesian U L _ _ (exp_pos _) D,move_to_unit]

#print axioms completed_cartesian
#print axioms packet_flow_readout
end AdS4CFT3.ScalarPacket.Shape
