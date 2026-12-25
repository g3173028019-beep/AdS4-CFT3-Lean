import AdS4CFT3.BulkScalarMinusTwoRay

/-!
# Exact off-center disk check for the two m²L²=−2 falloffs

Parameterize the transverse circle by the radial cap height H. Its
enclosed area is π(R²−H²), hence the shell measure is 2πH dH.
A common absolute depth ε leaves ε≤H≤R; the lower-depth ray limit is
not interchanged with a singular integral. The entire finite-cutoff
disk answer is instead an explicit polynomial evaluated at H=R,ε.

c=1 uses the actual local field improvement. c=0 removes only the
divergent term. Their discrepancy is a finite αβ boundary contact;
for either pure operator quantization the difference disappears.
-/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology Interval
namespace AdS4CFT3.MinusTwoDisk

def enclosed (R H : ℝ) := ∫r in (0:ℝ)..sqrt (R^2-H^2),2*π*r
def areaPoly (R H : ℝ) := π*(R^2-H^2)
def recipe (c A B H ε : ℝ) :=
  face A B H ε+(c-1)*(face A B H ε-onlyDivergent A H ε)
def shell (c A B ε H : ℝ) :=
  H*((∫z in ε..H,raw A B H z)+recipe c A B H ε)
def pref (L R : ℝ) := π^2*L^2/R
def cutoffDisk (c L R A B ε : ℝ) := pref L R*(∫H in ε..R,shell c A B ε H)
def localPoly (A B w H : ℝ) :=
  (2/3)*A^2*H^3+(1/2)*A*B*H^4+(4/15)*B^2*H^5-
    (B^2*w*H^4/4+(A^2*w+A*B*w^2+B^2*w^3/6)*H^2)
def contactPoly (A B w H : ℝ) :=
  A*B*H^4/2+B^2*w*H^4/4-(A^2*w/2+A*B*w^2+B^2*w^3/2)*H^2
def diskPrimitive (c A B w H : ℝ) := localPoly A B w H+(c-1)*contactPoly A B w H
def complete (c L R A B : ℝ) :=
  π^2*L^2*((2/3)*A^2*R^2+c/2*A*B*R^3+(4/15)*B^2*R^4)

theorem area_identity (R H : ℝ) (gap : 0≤R^2-H^2) : enclosed R H=areaPoly R H := by
  have C : Continuous (fun r:ℝ=>2*π*r) := continuous_id.const_mul _
  have D (r:ℝ) : HasDerivAt (fun h:ℝ=>π*h^2) (2*π*r) r := by
    apply (((hasDerivAt_id' r).fun_pow 2).const_mul π).congr_deriv; ring
  rw [enclosed,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun h _=>D h) (C.intervalIntegrable ..)]
  simp [areaPoly,sq_sqrt gap]

theorem true_shell_measure (R : ℝ) {H : ℝ} (gap : 0<R^2-H^2) : HasDerivAt (enclosed R) (-2*π*H) H := by
  have J:=(((hasDerivAt_id' H).fun_pow 2).const_sub (R^2)).const_mul π
  have T : HasDerivAt (areaPoly R) (-2*π*H) H := J.congr_deriv (by ring)
  apply T.congr_of_eventuallyEq
  have V : Continuous (fun h:ℝ=>R^2-h^2) := continuous_const.sub (continuous_id.pow 2)
  have E : ∀ᶠ w in 𝓝 H,0<R^2-w^2 := (V.continuousAt (x:=H)).preimage_mem_nhds (Ioi_mem_nhds gap)
  filter_upwards [E] with w hw
  exact area_identity R w hw.le

def shellPolynomial (c A B w H : ℝ) :=
  H*(energyRay A B H-improvedPrimitive A B H w+
    (c-1)*(2*A*B*H^2+(B^2*H^2-A^2)*w-2*A*B*w^2-B^2*w^3))

theorem shell_identity (c A B : ℝ) {w H : ℝ} (wp : 0<w) (wh : w≤H) :
    shell c A B w H=shellPolynomial c A B w H := by
  unfold shell recipe shellPolynomial
  rw [←add_assoc,finite_bare A B wp wh,cutoff_counterterm A B H wp]

theorem shell_primitive (c A B w H : ℝ) :
    HasDerivAt (diskPrimitive c A B w) (shellPolynomial c A B w H) H := by
  unfold diskPrimitive localPoly contactPoly
  let d:=hasDerivAt_id' H
  have p2:=d.fun_pow 2
  have p3:=d.fun_pow 3
  have p4:=d.fun_pow 4
  have p5:=d.fun_pow 5
  have F:=(((p3.const_mul ((2/3)*A^2)).fun_add (p4.const_mul ((1/2)*A*B))).fun_add (p5.const_mul ((4/15)*B^2))).fun_sub
    (((p4.const_mul (B^2*w)).div_const 4).fun_add (p2.const_mul (A^2*w+A*B*w^2+B^2*w^3/6)))
  have G:=(((p4.const_mul (A*B)).div_const 2).fun_add ((p4.const_mul (B^2*w)).div_const 4)).fun_sub
    (p2.const_mul (A^2*w/2+A*B*w^2+B^2*w^3/2))
  apply (F.fun_add (G.const_mul (c-1))).congr_deriv
  unfold shellPolynomial energyRay improvedPrimitive; ring

theorem whole_disk_at_cut (c L R A B : ℝ) {w : ℝ} (wp : 0<w) (wr : w≤R) :
    cutoffDisk c L R A B w=pref L R*(diskPrimitive c A B w R-diskPrimitive c A B w w) := by
  unfold cutoffDisk; congr 1
  have C : Continuous (shellPolynomial c A B w) := by unfold shellPolynomial energyRay improvedPrimitive; fun_prop
  calc _=∫H in w..R,shellPolynomial c A B w H := by
           apply intervalIntegral.integral_congr; intro H h; rw [uIcc_of_le wr] at h; exact shell_identity c A B wp h.1
       _=_ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun H _=>shell_primitive c A B w H) (C.intervalIntegrable ..)

theorem actual_disk_limit (c L A B : ℝ) {R : ℝ} (rp : 0<R) :
    Tendsto (cutoffDisk c L R A B) (𝓝[>] 0) (𝓝 (complete c L R A B)) := by
  have C : Continuous (fun w=>pref L R*(diskPrimitive c A B w R-diskPrimitive c A B w w)) := by
    unfold diskPrimitive localPoly contactPoly; fun_prop
  have K:=C.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  have E : pref L R*(diskPrimitive c A B 0 R-diskPrimitive c A B 0 0)=complete c L R A B := by
    unfold pref diskPrimitive localPoly contactPoly complete; field_simp [rp.ne']; ring
  rw [←E]; apply K.congr'; filter_upwards [Ioo_mem_nhdsGT rp] with w h
  exact (whole_disk_at_cut c L R A B h.1 h.2.le).symm

theorem entire_finite_contact (L R A B : ℝ) :
    complete 1 L R A B-complete 0 L R A B=π^2*L^2/2*A*B*R^3 := by unfold complete; ring

theorem pure_alternate (c L R A : ℝ) : complete c L R A 0=2*π^2*L^2*A^2*R^2/3 := by unfold complete; ring
theorem pure_standard (c L R B : ℝ) : complete c L R 0 B=4*π^2*L^2*B^2*R^4/15 := by unfold complete; ring

theorem improved_squares (L R A B : ℝ) : complete 1 L R A B=
    π^2*L^2*((2/3)*(A*R+3/8*B*R^2)^2+(83/480)*(B*R^2)^2) := by unfold complete; ring

theorem improved_strict {L R A B : ℝ} (lp : 0<L) (rp : 0<R) (exc : A≠0 ∨ B≠0) :
    0<complete 1 L R A B := by
  rw [improved_squares]
  apply mul_pos (by positivity)
  rcases eq_or_ne B 0 with rfl|bn
  · simp at exc; have aa:=sq_pos_of_ne_zero (mul_ne_zero exc rp.ne')
    simpa using mul_pos (by norm_num : (0:ℝ)<2/3) aa
  · have bb:=sq_pos_of_ne_zero (mul_ne_zero bn (pow_ne_zero 2 rp.ne'))
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by norm_num) bb)

#print axioms actual_disk_limit
#print axioms improved_strict
end AdS4CFT3.MinusTwoDisk
