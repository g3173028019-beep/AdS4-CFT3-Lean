import AdS4CFT3.MellinOddKKLargeChargeObservables
/-!
# A normalization-independent spin/radial correlation in the CFT primaries

Form the four-corner cross-ratio of adjacent radial and spin levels.
The separated leading weights, all powers of p, and arbitrary nonzero
independent row/column normalizations cancel. The surviving 1/p
correlation is 2/[(4l+3)(4l+7)], independent of radial level and
strictly positive. This distinguishes the physical data from an
exactly factorized spin-by-radial spectrum at finite large charge.
The proven cells are precisely the squares contained in q+l≤4.
-/
namespace AdS4CFT3.MellinOddKKLargeChargePlaquette
open Real Filter
open scoped Topology
open MellinOddKKLargeChargeChart (weight B profile row first_order value_zero)
open MellinOddKKLargeChargeObservables (charge normalized physical_chart inverse_charge)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFourthTriangle (table)
noncomputable section

def corr (l:ℕ):ℝ:=2/((4*(l:ℝ)+3)*(4*(l:ℝ)+7))
def square (g:ℕ→ℕ→ℝ) (q l:ℕ):ℝ:=
  (g (q+1) (l+1)*g q l)/(g (q+1) l*g q (l+1))
def cross (q l:ℕ) (u:ℝ):ℝ:=square (fun i j=>profile (row i j) u) q l
def ratio (q l b:ℕ):ℝ:=square (fun i j=>(table (oddCharge b) i j:ℝ)) q l

theorem invariant (g:ℕ→ℕ→ℝ) (a b:ℕ→ℝ) (q l:ℕ)
    (aq:a q≠0) (ar:a (q+1)≠0) (bl:b l≠0) (bs:b (l+1)≠0) :
    square (fun i j=>a i*b j*g i j) q l=square g q l := by
  let c:=a q*a (q+1)*b l*b (l+1)
  have nz:c≠0:=by dsimp [c];exact mul_ne_zero (mul_ne_zero (mul_ne_zero aq ar) bl) bs
  unfold square;dsimp only
  rw [show a (q+1)*b (l+1)*g (q+1) (l+1)*(a q*b l*g q l)=c*(g (q+1) (l+1)*g q l) by unfold c;ring,
      show a (q+1)*b l*g (q+1) l*(a q*b (l+1)*g q (l+1))=c*(g (q+1) l*g q (l+1)) by unfold c;ring]
  exact mul_div_mul_left _ _ nz

theorem four_slope (q l:ℕ):B (q+1) (l+1)+B q l-B (q+1) l-B q (l+1)=corr l := by
  unfold B corr
  push_cast
  field_simp (disch:=positivity);ring

theorem positive (l:ℕ):0<corr l:=by unfold corr;positivity

theorem cross_jet {q l:ℕ} (h:q+l≤2):HasDerivAt (cross q l) (corr l) 0 := by
  have P:=first_order (q:=q) (l:=l) (by omega)
  have Q:=first_order (q:=q+1) (l:=l) (by omega)
  have S:=first_order (q:=q) (l:=l+1) (by omega)
  have T:=first_order (q:=q+1) (l:=l+1) (by omega)
  have E:=(T.mul P).div (Q.mul S) (by simp [Pi.mul_apply])
  convert E using 1
  · funext u;rfl
  · simp [Pi.mul_apply];linarith only [four_slope q l]

theorem cross_zero (q l:ℕ):cross q l 0=1:=by simp [cross,square]

def radialNorm (b i:ℕ):ℝ:=(charge b)^i/(i.factorial:ℝ)
def spinNorm (j:ℕ):ℝ:=16^j/((4*j).choose (2*j):ℝ)

theorem split (b i j:ℕ):weight i j*(charge b)^i=radialNorm b i*spinNorm j := by
  unfold weight radialNorm spinNorm;ring

theorem finite {q l:ℕ} (h:q+l≤2) (b:ℕ) : ratio q l b=cross q l (charge b)⁻¹ := by
  have reg:1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  have eq (i j:ℕ) (s:i+j≤4):(table (oddCharge b) i j:ℝ)=
      radialNorm b i*spinNorm j*profile (row i j) (charge b)⁻¹ := by
    rw [←split,MellinOddKKLargeChargeObservables.chart_value s reg];simp only [charge,one_div]
  have rad (i:ℕ):radialNorm b i≠0:=by unfold radialNorm;positivity [MellinOddKKLargeChargeObservables.charge_positive b]
  have ang (j:ℕ):spinNorm j≠0:=by
    have t:0<(4*j).choose (2*j):=Nat.choose_pos (by omega)
    unfold spinNorm;positivity
  unfold ratio cross
  convert invariant (fun i j=>profile (row i j) (charge b)⁻¹) (radialNorm b) spinNorm q l (rad q)
    (rad (q+1)) (ang l) (ang (l+1)) using 1
  unfold square;dsimp only
  rw [eq _ _ (by omega),eq _ _ (by omega),eq _ _ (by omega),eq _ _ (by omega)]

theorem measured_correlation {q l:ℕ} (h:q+l≤2):
    Tendsto (fun b=>charge b*(ratio q l b-1)) atTop (𝓝 (corr l)) := by
  have e:=(cross_jet h).tendsto_slope_zero.comp inverse_charge
  simpa only [Function.comp_def,zero_add,smul_eq_mul,inv_inv,cross_zero,finite h] using e

/-- Exact separability fails for all sufficiently large odd KK charges,
even after arbitrary nonzero row and column rescalings. -/
theorem above_unit_eventually {q l:ℕ} (h:q+l≤2):
    ∀ᶠ b:ℕ in atTop,1<ratio q l b := by
  have e:=(measured_correlation h).eventually (lt_mem_nhds (positive l))
  filter_upwards [e] with b hb
  have ne:0<charge b:=MellinOddKKLargeChargeObservables.charge_positive b
  exact sub_pos.mp ((mul_pos_iff_of_pos_left ne).mp hb)

#print axioms measured_correlation
#print axioms above_unit_eventually
end
end AdS4CFT3.MellinOddKKLargeChargePlaquette
