import AdS4CFT3.Dictionary
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Analytic structure of the specified six-point exchange diagram
A single stripped tree diagram with two quartic vertices. A, B are sums of
three external Euclidean magnitudes and C is the exchanged magnitude on
the physical locus. For continuation these are independent complex
variables. Sign changes and pole limits below do not denote a second
physical Euclidean momentum assignment. -/

namespace AdS4CFT3.ExchangeAnalytic
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- Integrated nonderivative quartic contact with total energy X+C. -/
def vertex (X C : ℂ) : ℂ := 1/(X+C)

/-- Stripped single-channel two-vertex exchange. Values assigned by field
division by zero are irrelevant; holomorphy and residues below restrict
to the appropriate regular or punctured sets. -/
def exchange (A B C : ℂ) : ℂ := 1/((A+B)*(A+C)*(B+C))

/-- Direct connection to the previously solved real sourced KG problem. -/
theorem euclidean_bulk_value {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    {u : ℝ → ℝ} (hu : Dictionary.IsChannelResponse c b u) :
    ((∫ z in Ioi (0:ℝ), Scalar.profile a z*u z : ℝ) : ℂ) = exchange a b c := by
  rw [Dictionary.stripped_channel_exchange ha hb hc hu]; simp [exchange]

/-- Complex Euclidean external leg on the radial half-line. -/
def leg (q : ℂ) (z : ℝ) : ℂ := Complex.exp (-q*(z:ℂ))

private theorem leg_mul (a b : ℂ) (z : ℝ) : leg a z*leg b z=leg (a+b) z := by
  unfold leg; rw [←Complex.exp_add]; congr 1; ring

private theorem leg_integrable {q : ℂ} (hq : 0<q.re) :
    IntegrableOn (leg q) (Ioi (0:ℝ)) :=
  integrableOn_exp_mul_complex_Ioi (a := -q) (by simpa using hq) 0

private theorem laplace {q : ℂ} (hq : 0<q.re) :
    (∫ z in Ioi (0:ℝ), leg q z) = 1/q := by
  unfold leg
  simpa using integral_exp_mul_complex_Ioi (a:= -q) (by simpa using hq) 0

/-- Genuine complex Laplace integral, not a formal continuation of 1/E. -/
theorem vertex_integral {X C : ℂ} (h : 0<(X+C).re) :
    (∫ z in Ioi (0:ℝ), leg X z*leg C z)=vertex X C := by
  simp_rw [leg_mul]; exact laplace h

private theorem of_repos {q : ℂ} (h : 0<q.re) : q≠0 := by
  rintro rfl; simp at h

/-- Complex bulk exchange integral on its generic convergence tube;
the assumed sum inequalities, not separate Euclidean-sign labels, are
exactly what the two Laplace integrals here require. -/
theorem complex_bulk_integral {A B C : ℂ}
    (hAB : 0<(A+B).re) (hAC : 0<(A+C).re) (hBC : B+C≠0) (hfold : C≠B) :
    (∫ z in Ioi (0:ℝ), leg A z*((leg B z-leg C z)/(C^2-B^2)))=exchange A B C := by
  have hden : C^2-B^2≠0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (by rwa [add_comm]) (sub_ne_zero.mpr hfold)
  have hab := of_repos hAB
  have hac := of_repos hAC
  calc
    _ = ∫ z in Ioi (0:ℝ), (leg (A+B) z-leg (A+C) z)/(C^2-B^2) := by
      apply setIntegral_congr_fun measurableSet_Ioi; intro z _
      dsimp only
      rw [←mul_div_assoc,mul_sub,leg_mul,leg_mul]
    _ = ((∫ z in Ioi (0:ℝ),leg (A+B) z)-(∫ z in Ioi (0:ℝ),leg (A+C) z))/(C^2-B^2) := by
      rw [integral_div,integral_sub (leg_integrable hAB) (leg_integrable hAC)]
    _ = _ := by
      rw [laplace hAB,laplace hAC]
      unfold exchange
      field_simp
      ring

/-- Joint holomorphy in all three independently continued energies away
from the three energy hyperplanes. In particular no generic folded pole
at B=C or A=C is present. -/
theorem exchange_analyticAt (A B C : ℂ) (hAB : A+B≠0) (hAC : A+C≠0) (hBC : B+C≠0) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => exchange p.1 p.2.1 p.2.2) (A,B,C) := by
  have hA : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.1) (A,B,C) := analyticAt_fst
  have hB : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.1) (A,B,C) := analyticAt_fst.fun_comp analyticAt_snd
  have hC : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.2) (A,B,C) := analyticAt_snd.fun_comp analyticAt_snd
  have hd := ((hA.fun_add hB).fun_mul (hA.fun_add hC)).fun_mul (hB.fun_add hC)
  have hor : AnalyticAt ℂ (fun _ : ℂ × ℂ × ℂ => (1:ℂ)) (A,B,C) := analyticAt_const
  exact hor.fun_div hd (mul_ne_zero (mul_ne_zero hAB hAC) hBC)

/-- Algebraic cutting relation. The sign is fixed by using F(C)−F(−C)
and the same difference for both contact factors. -/
theorem channel_cut {A B C : ℂ} (hAB : A+B≠0) (hAC : A+C≠0) (haC : A-C≠0)
    (hBC : B+C≠0) (hbC : B-C≠0) (hC : C≠0) :
    exchange A B C-exchange A B (-C)=
      -(1/(2*C))*(vertex A C-vertex A (-C))*(vertex B C-vertex B (-C)) := by
  unfold exchange vertex
  simp only [←sub_eq_add_neg]
  field_simp
  ring

/-- On the open real Euclidean region A,B>C>0, every contact factor
on the RHS of the sign-flipped cut is separately a convergent radial
integral, including the signed internal-energy factors. Only the first
exchange on the LHS represents the physical decaying channel. -/
theorem cut_into_radial_vertices {A B C : ℝ} (hC : 0<C) (hA : C<A) (hB : C<B) :
    exchange A B C-exchange A B (-C)=
      -(1/(2*(C:ℂ)))*
        ((∫ z in Ioi (0:ℝ),leg A z*leg C z)-(∫ z in Ioi (0:ℝ),leg A z*leg (-C) z))*
        ((∫ z in Ioi (0:ℝ),leg B z*leg C z)-(∫ z in Ioi (0:ℝ),leg B z*leg (-C) z)) := by
  have hAP : 0<((A:ℂ)+C).re := by change 0<A+C; linarith
  have hBP : 0<((B:ℂ)+C).re := by change 0<B+C; linarith
  have hAm : 0<((A:ℂ)+ -(C:ℂ)).re := by change 0<A+(-C); linarith
  have hBm : 0<((B:ℂ)+ -(C:ℂ)).re := by change 0<B+(-C); linarith
  rw [vertex_integral hAP,vertex_integral hAm,vertex_integral hBP,vertex_integral hBm]
  apply channel_cut
  · apply of_repos; change 0<A+B; linarith
  · exact of_repos hAP
  · exact of_repos hAm
  · exact of_repos hBP
  · exact of_repos hBm
  · exact_mod_cast hC.ne'

private theorem cancel_simple_pole {x₀ : ℂ} {g : ℂ → ℂ} (hg : ContinuousAt g x₀) :
    Tendsto (fun x => (x-x₀)*((x-x₀)⁻¹*g x)) (𝓝[≠] x₀) (𝓝 (g x₀)) := by
  apply hg.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x≠x₀ at hx
  field_simp [sub_ne_zero.mpr hx]

private theorem total_decomposition (A B C : ℂ) :
    exchange A B C = (B-(-A))⁻¹*(1/((A+C)*(B+C))) := by
  simp only [exchange,one_div,mul_inv_rev,sub_neg_eq_add,add_comm B A]
  ring

private theorem left_decomposition (A B C : ℂ) :
    exchange A B C = (A-(-C))⁻¹*(1/((A+B)*(B+C))) := by
  simp only [exchange,one_div,mul_inv_rev,sub_neg_eq_add]
  ring

/-- Actual punctured complex limit at vanishing total energy A+B=0.
The remaining factor is the flat propagator 1/(C²−A²), in this stripped
diagram convention, not a Euclidean singular kinematic point. -/
theorem total_energy_pole (A C : ℂ) (hp : A+C≠0) (hm : C-A≠0) :
    Tendsto (fun B => (A+B)*exchange A B C) (𝓝[≠] (-A)) (𝓝 (1/(C^2-A^2))) := by
  have hq : -A+C≠0 := by simpa only [sub_eq_add_neg,add_comm] using hm
  have hg : ContinuousAt (fun t : ℂ => 1/((A+C)*(t+C))) (-A) :=
    by fun_prop (disch := first | exact hp | exact hq | exact mul_ne_zero hp hq)
  rw [show C^2-A^2=(A+C)*(-A+C) by ring]
  apply (cancel_simple_pole hg).congr'
  filter_upwards with t
  rw [total_decomposition]
  simp only [sub_neg_eq_add,add_comm A t]

/-- Partial-energy residue at A+C=0. No competing pole is crossed,
and the right contact and its signed counterpart independently fix the
residue (the factorized version follows below). -/
theorem left_energy_pole (B C : ℂ) (hp : B+C≠0) (hm : B-C≠0) :
    Tendsto (fun A => (A+C)*exchange A B C) (𝓝[≠] (-C)) (𝓝 (1/(B^2-C^2))) := by
  have hq : -C+B≠0 := by simpa only [sub_eq_add_neg,add_comm] using hm
  have hg : ContinuousAt (fun t : ℂ => 1/((t+B)*(B+C))) (-C) :=
    by fun_prop (disch := first | exact hp | exact hq | exact mul_ne_zero hq hp)
  rw [show B^2-C^2=(-C+B)*(B+C) by ring]
  apply (cancel_simple_pole hg).congr'
  filter_upwards with t
  rw [left_decomposition]
  simp only [sub_neg_eq_add]

theorem left_residue_factorizes (B C : ℂ) (hp : B+C≠0) (hm : B-C≠0) (hc : C≠0) :
    Tendsto (fun A => (A+C)*exchange A B C) (𝓝[≠] (-C))
      (𝓝 (-(1/(2*C))*(vertex B C-vertex B (-C)))) := by
  have hd : B^2-C^2≠0 := by rw [sq_sub_sq]; exact mul_ne_zero hp hm
  have he : -(1/(2*C))*(vertex B C-vertex B (-C))=1/(B^2-C^2) := by
    unfold vertex; simp only [←sub_eq_add_neg]; field_simp; ring
  rw [he]; exact left_energy_pole B C hp hm

/-- When A=C≠0 the total and right partial poles merge in the B-plane.
The continuation has a double, not a simple, pole with leading
coefficient 1/(2C). This is not a divergence on A=C at positive B. -/
theorem coincident_double_pole (C : ℂ) (hc : C≠0) :
    Tendsto (fun B => (B+C)^2*exchange C B C) (𝓝[≠] (-C)) (𝓝 (1/(2*C))) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  change b≠-C at hb
  have hs : b+C≠0 := by intro h; apply hb; linear_combination h
  have h2 : C+C≠0 := by simpa [←two_mul] using mul_ne_zero (by norm_num : (2:ℂ)≠0) hc
  unfold exchange; rw [add_comm C b]
  field_simp
  ring
#print axioms complex_bulk_integral
#print axioms cut_into_radial_vertices
#print axioms total_energy_pole
#print axioms left_residue_factorizes
#print axioms coincident_double_pole
end
end AdS4CFT3.ExchangeAnalytic
