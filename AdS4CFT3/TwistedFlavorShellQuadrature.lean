import AdS4CFT3.TwistedFlavorSignedShellLaw
import AdS4CFT3.TwistedFlavorFrozenBandLaw
/-! # Positive shell interpolation for a variable microscopic disk kernel
The finite error is charged to the *one* actual enclosing annulus rather
than to the number of radial subdivisions. This permits arbitrary
resolution without accumulating a growing factor in the error.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def gate (u v s y:ℝ) : ℝ := if u<s ∧ s≤v then y else 0
def radialEdge (u d:ℝ) (j:ℕ) := u+(j:ℝ)*d

theorem gate_add {u v w:ℝ} (uv:u≤v) (vw:v≤w) (s y:ℝ) :
    gate u v s y+gate v w s y=gate u w s y:=by
  unfold gate;split_ifs <;>simp_all <;>first|linarith|tauto

theorem gate_partition (u s y:ℝ) {d:ℝ} (dp:0≤d) (M:ℕ) :
    (∑j∈range M,gate (radialEdge u d j) (radialEdge u d (j+1)) s y)=
      gate u (radialEdge u d M) s y:=by
  induction M with
  | zero=>simp [gate,radialEdge]
  | succ n ih=>
    rw [sum_range_succ,ih]
    apply gate_add
    · unfold radialEdge;exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) dp)
    · unfold radialEdge;push_cast;linarith

theorem radialEdge_mem {u v d:ℝ} {M:ℕ} (dp:0≤d) (en:radialEdge u d M=v) {j:ℕ} (jm:j≤M) :
    radialEdge u d j∈Set.Icc u v:=by
  rw [←en];unfold radialEdge
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) dp),
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast jm) dp) _⟩

theorem point_shell_ladder {u v d s e:ℝ} {M:ℕ} (dp:0≤d) (en:radialEdge u d M=v)
    (F:ℝ→ℝ) (prox:∀j<M,∀ s,radialEdge u d j<s → s≤radialEdge u d (j+1) →
      |F s-F (radialEdge u d j)|≤e) :
    |gate u v s (F s)-
      ∑j∈range M,gate (radialEdge u d j) (radialEdge u d (j+1)) s (F (radialEdge u d j))|≤
      e*gate u v s 1 := by
  rw [←en,←gate_partition u s (F s) dp,←gate_partition u s 1 dp,←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum;intro j hj
  unfold gate
  split_ifs with z
  · simpa using prox j (mem_range.mp hj) s z.1 z.2
  · simp

def variableBand {N:ℕ} (w:Point N) (H:ℝ→ℝ→ℝ) (u v:ℝ) : ℝ :=
  (∑i,∑j,gate u v (diskDist w i j) (H (position w i) (diskDist w i j)))/sizeScale N

def ladderBand {N:ℕ} (w:Point N) (H:ℝ→ℝ→ℝ) (u d:ℝ) (M:ℕ) :=
  ∑j∈range M,shellWeight w (fun x=>H x (radialEdge u d j)) (radialEdge u d j) (radialEdge u d (j+1))

theorem finite_radial_ladder {N M:ℕ} (w:Point N) (H:ℝ→ℝ→ℝ) {u v d e:ℝ}
    (dp:0≤d) (en:radialEdge u d M=v)
    (prox:∀x,∀j<M,∀s,radialEdge u d j<s → s≤radialEdge u d (j+1) →
      |H x s-H x (radialEdge u d j)|≤e) :
    |variableBand w H u v-ladderBand w H u d M|≤e*shellWeight w (fun _=>1) u v := by
  let A:=fun i j:Fin N=>gate u v (diskDist w i j) (H (position w i) (diskDist w i j))
  let B:=fun (m:ℕ) (i j:Fin N)=>gate (radialEdge u d m) (radialEdge u d (m+1))
    (diskDist w i j) (H (position w i) (radialEdge u d m))
  let C:=fun i j:Fin N=>gate u v (diskDist w i j) 1
  have id:ladderBand w H u d M=(∑i,∑j,∑m∈range M,B m i j)/sizeScale N:=by
    unfold ladderBand shellWeight
    rw [←sum_div];congr 1
    rw [sum_comm];apply sum_congr rfl;intro i _;rw [sum_comm];rfl
  rw [id]
  change |(∑i,∑j,A i j)/sizeScale N-_|≤e*((∑i,∑j,C i j)/sizeScale N)
  rw [←sub_div,abs_div,abs_of_nonneg (show 0≤sizeScale N by unfold sizeScale;positivity),
    ←sum_sub_distrib,←mul_div_assoc]
  simp_rw [←sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (show 0≤sizeScale N by unfold sizeScale;positivity)
  rw [mul_sum];simp_rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum;intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum (fun j _=>point_shell_ladder dp en (H (position w i)) (prox (position w i)))

theorem continuum_radial_ladder {M:ℕ} {u v d e:ℝ} (dp:0≤d) (en:radialEdge u d M=v)
    (H:ℝ→ℝ) (hc:ContinuousOn H (Set.Icc u v))
    (prox:∀j<M,∀s∈Set.Icc (radialEdge u d j) (radialEdge u d (j+1)),|H s-H (radialEdge u d j)|≤e) :
    |(∫s in u..v,H s)-(∑j∈range M,d*H (radialEdge u d j))|≤(v-u)*e := by
  let a:=radialEdge u d
  have order(j:ℕ):a j≤a (j+1):=by dsimp [a,radialEdge];push_cast;linarith
  have pair(j:ℕ)(hj:j<M):Set.uIcc (a j) (a (j+1))⊆Set.Icc u v:=by
    rw [uIcc_of_le (order j)];intro x hx
    exact ⟨(radialEdge_mem dp en hj.le).1.trans hx.1,hx.2.trans (radialEdge_mem dp en hj).2⟩
  have ints(j:ℕ)(hj:j<M):IntervalIntegrable H volume (a j) (a (j+1)):=(hc.mono (pair j hj)).intervalIntegrable
  have e':=(intervalIntegral.sum_integral_adjacent_intervals (a:=a) ints)
  have zero:a 0=u:=by simp [a,radialEdge]
  rw [zero,show a M=v from en] at e'
  have width(j:ℕ):a (j+1)-a j=d:=by dsimp [a,radialEdge];push_cast;ring
  have row(j:ℕ)(hj:j<M):|(∫s in a j..a (j+1),H s)-d*H (a j)|≤d*e:=by
    have L:=intervalIntegral.integral_mono_on (μ:=volume) (order j) (intervalIntegrable_const (c:=H (a j)-e))
      (ints j hj) (fun t ht=>by linarith only [(abs_le.mp (prox j hj t ht)).1])
    have R:=intervalIntegral.integral_mono_on (μ:=volume) (order j) (ints j hj)
      (intervalIntegrable_const (c:=H (a j)+e)) (fun t ht=>by linarith only [(abs_le.mp (prox j hj t ht)).2])
    rw [intervalIntegral.integral_const,width,smul_eq_mul] at L R
    exact abs_le.mpr ⟨by linarith only [L],by linarith only [R]⟩
  rw [←e',←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=range M) (fun j hj=>row j (mem_range.mp hj))).trans_eq
  simp only [sum_const,card_range,nsmul_eq_mul]
  change u+(M:ℝ)*d=v at en
  linarith only [congrArg (fun t:ℝ=>t*e) en]
#print axioms finite_radial_ladder
#print axioms continuum_radial_ladder
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
