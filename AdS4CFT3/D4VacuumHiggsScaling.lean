import AdS4CFT3.D4VacuumHiggsGaugeMetric
import AdS4CFT3.D4VacuumSevenYangMills

/-! # Exact Higgs scaling and leading corrections to the scalar action

At fixed arbitrary color fluctuation Z the full finite-N ABJM
potential evaluated on vI+Z is a polynomial of degree at most two
in the actual scalar VEV v. The normalized Higgs limit gives the
seven-scalar Yang--Mills quartic. The first correction is a genuine
quintic interference term and the second is the original sextic
potential of Z, both displayed without invoking a classical field
equation. This limit is at fixed fields; it is not a uniform
large-N estimate or a proof of R-symmetry beyond leading order. -/
noncomputable section
namespace AdS4CFT3.D4VacuumHiggsScaling
open Filter Topology Matrix
open ABJM (normalizedPotential)
open D4VacuumMatterVariation (Field Tensor tangent raw project size)
open D4VacuumFlatDirectionOrders (secondTensor cubicTensor quartic)
open D4VacuumEnhancedCommutators (axis axis_flat axis_vac)
open D4VacuumHiggsGaugeMetric (hs hs_add hs_scale)
open D4VacuumSevenYangMills (yangMills seven)
def tensorInner {n : ℕ} (A B : Tensor n) := ∑ b,∑ c,∑ d,hs (A b c d) (B b c d)
def quintic {n : ℕ} (Z : Field n) := 2*tensorInner (secondTensor (axis n) Z) (cubicTensor Z)
def full {n : ℕ} (v:ℝ) (Z : Field n) := normalizedPotential (v • axis n+Z)

theorem tensor_norm {n : ℕ} (A : Tensor n) : tensorInner A A=size A := by
  simp only [tensorInner,size,D4VacuumHiggsGaugeMetric.self]
theorem tensor_symm {n : ℕ} (A B : Tensor n) : tensorInner A B=tensorInner B A := by
  simp only [tensorInner,D4VacuumHiggsGaugeMetric.symm]
theorem tensor_add {n : ℕ} (A B C : Tensor n) : tensorInner A (B+C)=tensorInner A B+tensorInner A C := by
  simp only [tensorInner,Pi.add_apply,hs_add,Finset.sum_add_distrib]
theorem tensor_scale {n : ℕ} (r:ℝ) (A B : Tensor n) : tensorInner A (r • B)=r*tensorInner A B := by
  simp only [tensorInner,Pi.smul_apply,hs_scale,Finset.mul_sum]

theorem square {n : ℕ} (A B : Tensor n) (v:ℝ) :
    size (v • A+B)=v^2*size A+2*v*tensorInner A B+size B := by
  have l (C:Tensor n) : tensorInner (v • A+B) C=v*tensorInner A C+tensorInner B C:=by
    rw [tensor_symm _ C,tensor_add,tensor_scale,tensor_symm C A,tensor_symm C B]
  rw [← tensor_norm,tensor_add,tensor_scale,l,l,tensor_norm,tensor_norm,tensor_symm B A];ring

theorem raw_full {n : ℕ} (v:ℝ) (Z : Field n) :
    raw (v • axis n+Z)=v • tangent Z (axis n)+raw Z := by
  rw [add_comm,D4VacuumMatterVariation.cubic,axis_flat n Z,
    (D4VacuumMatterVariation.raw_zero _).mp (axis_vac n)]
  simp [add_comm]

theorem exact {n : ℕ} (v:ℝ) (Z : Field n) :
    full v Z=v^2*(12*yangMills (seven Z))+v*quintic Z+normalizedPotential Z := by
  rw [full,D4VacuumMatterVariation.actual_potential,raw_full,map_add,map_smul]
  change size (v • secondTensor (axis n) Z+cubicTensor Z)=_
  rw [square,← D4VacuumSevenYangMills.full_quartic,quintic]
  change v^2*quartic (axis n) Z+2*v*_+normalizedPotential Z=_;ring

theorem effective {n : ℕ} {v:ℝ} (h:v≠0) (Z : Field n) :
    full v Z/v^2=12*yangMills (seven Z)+v⁻¹*quintic Z+v⁻¹^2*normalizedPotential Z := by
  rw [exact];field_simp [h] <;> ring

theorem limit {n : ℕ} (Z : Field n) :
    Tendsto (fun v:ℝ=>full v Z/v^2) atTop (𝓝 (12*yangMills (seven Z))) := by
  have small:Tendsto (fun v:ℝ=>v⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have e:∀ᶠ v:ℝ in atTop,full v Z/v^2=12*yangMills (seven Z)+v⁻¹*quintic Z+v⁻¹^2*normalizedPotential Z:=
    (eventually_gt_atTop (0:ℝ)).mono fun v h=>effective h.ne' Z
  apply Filter.Tendsto.congr' (e.mono fun _ eq=>eq.symm)
  simpa using (tendsto_const_nhds (x:=12*yangMills (seven Z))).add (small.mul_const (quintic Z))
    |>.add ((small.pow 2).mul_const (normalizedPotential Z))

theorem first_correction {n : ℕ} (Z : Field n) :
    Tendsto (fun v:ℝ=>v*(full v Z/v^2-12*yangMills (seven Z))) atTop (𝓝 (quintic Z)) := by
  have e:∀ᶠ v:ℝ in atTop,v*(full v Z/v^2-12*yangMills (seven Z))=quintic Z+v⁻¹*normalizedPotential Z:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
    rw [effective hv.ne'];field_simp [hv.ne'];ring
  apply Filter.Tendsto.congr' (e.mono fun _ eq=>eq.symm)
  simpa using (tendsto_const_nhds (x:=quintic Z)).add (tendsto_inv_atTop_zero.mul_const (normalizedPotential Z))

end AdS4CFT3.D4VacuumHiggsScaling
#print axioms AdS4CFT3.D4VacuumHiggsScaling.exact
#print axioms AdS4CFT3.D4VacuumHiggsScaling.limit
