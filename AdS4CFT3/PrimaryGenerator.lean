import AdS4CFT3.PrimaryTransport

/-! # The closed boost generator on the actual disk coherent orbit
The raising/lowering series is summed in its graph, so the unbounded
operator is not interchanged with an infinite series by assumption. -/
namespace AdS4CFT3.PrimaryGenerator
open HilbertPackets BoostBounds BoostAnalytic BoostUnitary BoostClosure BoostDeficiency PrimaryAxis PrimaryTransport
open Filter Set
open scoped Topology BigOperators
noncomputable section
local instance (d : Dimension) : NormedSpace ℝ (H d) := BoostDynamics.realH d
local instance (priority := 2000) (d : Dimension) : Module ℝ (H d) := (BoostDynamics.realH d).toModule
local instance (d : Dimension) : IsScalarTower ℝ ℂ (H d) := IsScalarTower.restrictScalars ℝ ℂ (H d)

abbrev a : ℂ := ((1/2:ℝ):ℂ)
theorem a_bound : ‖a‖≤1 := by norm_num [a,Complex.norm_real,Real.norm_eq_abs]
def down (d : Dimension) (i : Fin 3) (r : ℝ) (n : ℕ) : H d :=
  coefficient r n • j d (K d i (level d i n))
def mark (d : Dimension) (i : Fin 3) (r : ℝ) (n : ℕ) : H d :=
  (n:ℝ) • vector d i r n n

theorem coeff_step (r : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*coefficient r (n+1)=r*coefficient r n := by
  rw [coefficient,coefficient,pow_succ,Nat.factorial_succ];push_cast
  field_simp [Nat.factorial_ne_zero] <;> ring

theorem mark_succ (d : Dimension) (i : Fin 3) (r : ℝ) (n : ℕ) :
    mark d i r (n+1)=r • vector d i r n (n+1) := by
  unfold mark vector;rw [smul_smul,smul_smul,Nat.cast_succ,coeff_step]

theorem down_zero (d : Dimension) (i : Fin 3) (r : ℝ) : down d i r 0=0 := by
  simp [down,Kdeg0 d i (grade d i 0)]

theorem down_succ (d : Dimension) (i : Fin 3) (r : ℝ) (n : ℕ) :
    down d i r (n+1)=r • ((2*d.val) • vector d i r n n+mark d i r n) := by
  rw [down,lower,map_smul]
  change coefficient r (n+1) • (step d n • j d (level d i n))=_
  simp only [mark,vector,smul_smul,←add_smul]
  congr 1
  have hh:=coeff_step r n
  unfold step
  linear_combination (2*d.val+n)*hh

theorem hs_mark (d : Dimension) (i : Fin 3) {r : ℝ} (hr : |r|<1) :
    HasSum (mark d i r) (r • D d i r) := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [Finset.sum_range_one,show mark d i r 0=0 by simp [mark],sub_zero] using
    (show HasSum (fun n=>mark d i r (n+1)) (r • D d i r) from by
      simp only [mark_succ];exact (dabs d i hr).of_norm.hasSum.const_smul r)

theorem hs_down (d : Dimension) (i : Fin 3) {r : ℝ} (hr : |r|<1) :
    HasSum (down d i r) (r • ((2*d.val) • V d i r+r • D d i r)) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one,down_zero,sub_zero,down_succ]
  exact (((vabs d i hr).of_norm.hasSum.const_smul (2*d.val)).add (hs_mark d i hr)).const_smul r

theorem term_graph (d : Dimension) (i : Fin 3) (r : ℝ) (n : ℕ) :
    (vector d i r n n,(1/2:ℝ) • (vector d i r n (n+1)-down d i r n))∈G d i a := by
  have h:=core_mem d i a ((coefficient r n:ℂ) • level d i n)
  rw [map_smul,map_smul,map_smul] at h
  have hT : T d i a (level d i n)=a • level d i (n+1)-a • K d i (level d i n) := by
    change a • level d i (n+1)+(-starRingEnd ℂ a) • K d i (level d i n)=_
    rw [show starRingEnd ℂ a=a by exact Complex.conj_ofReal _,neg_smul,sub_eq_add_neg]
  rw [hT,map_sub,map_smul,map_smul] at h
  change ((coefficient r n:ℂ) • j d (level d i n),a • ((coefficient r n:ℂ) • j d (level d i (n+1))-(coefficient r n:ℂ) • j d (K d i (level d i n))))∈_
  simpa only [smul_sub,smul_smul,mul_comm a] using h

/-- Exact Riccati transport law for the closed compact-picture boost. -/
theorem graph (d : Dimension) (i : Fin 3) {r : ℝ} (hr : |r|<1) :
    (V d i r,((1-r^2)/2) • D d i r-(d.val*r) • V d i r)∈G d i a := by
  have hs := (vabs d i hr).of_norm.hasSum.prodMk (((dabs d i hr).of_norm.hasSum.sub (hs_down d i hr)).const_smul (1/2:ℝ))
  have hmem:=hs.mem (G0 d i a).isClosed_topologicalClosure (term_graph d i r)
  change (V d i r,(1/2:ℝ) • (D d i r-r • ((2*d.val) • V d i r+r • D d i r)))∈G d i a at hmem
  convert hmem using 3 <;> module

#print axioms graph
end
end AdS4CFT3.PrimaryGenerator
