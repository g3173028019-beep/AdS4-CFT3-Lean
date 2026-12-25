import AdS4CFT3.DibaryonModuliWZ
import AdS4CFT3.DibaryonDBIInertia
import AdS4CFT3.DibaryonLandauMatch
/-! Charged motion of the wrapped-dibaryon collective coordinate.
The quadratic DBI and WZ coefficients are obtained independently.
A classical frequency, and the spacings of this particular bosonic
two-derivative Hamiltonian, not exact finite-N SCFT dimensions. -/
noncomputable section
namespace AdS4CFT3.DibaryonCyclotron
open DibaryonModuliWZ DibaryonDBIInertia DibaryonHyperplanes DibaryonModuliMotion TypeIIAScales ProjectiveLandauSpectrum Complex
open scoped BigOperators ComplexConjugate
def inertia (N:ℕ):ℝ:=2*N/3
def kinetic (N:ℕ) (c:Fin 3→ℂ):ℝ:=inertia N/2*size c
theorem lagrangian {k N:ℕ} [NeZero k] {x:Mods} (v:Data k N) (F:Frame x) (c d:Fin 3→ℂ):
    quad v c=kinetic N c ∧ berry v F c d=2*N*(pairing c d).im:=by
  rw [coefficient,full_curvature];refine ⟨?_,rfl⟩;unfold kinetic inertia;ring
def eom (N:ℕ) (v a:Fin 3→ℂ):Prop:=∀d:Fin 3→ℂ,inertia N*(pairing d a).re=2*N*(pairing d v).im
theorem pairing_right (a:ℂ) (d v:Fin 3→ℂ):pairing d (a • v)=a*pairing d v:=by simp [pairing,Finset.mul_sum,mul_left_comm]
theorem circular (N:ℕ) (v:Fin 3→ℂ):eom N v ((-3*I) • v):=by
  intro d;rw [pairing_right,show (-3*I)*pairing d v=(-3)*(pairing d v*I) by ring]
  simp [inertia,Complex.mul_re,Complex.mul_im];ring
theorem exact_force {N:ℕ} (hn:0<N) (v a:Fin 3→ℂ):
    eom N v a↔a=(-3*I) • v:=by
  constructor
  · intro h
    let u:=a-(-3*I) • v
    have s:inertia N*(pairing u u).re=0:=by
      have H:=h u;have C:=circular N v u
      have sub (z w:Fin 3→ℂ):pairing u (z-w)=pairing u z-pairing u w:=by simp [pairing,mul_sub,Finset.sum_sub_distrib]
      rw [show pairing u u=pairing u a-pairing u ((-3*I) • v) from sub _ _,Complex.sub_re];linear_combination H-C
    have nz:inertia N≠0:=by unfold inertia;positivity
    have zero:size u=0:=by
      have H:=(mul_eq_zero.mp s).resolve_left nz
      simpa only [pairing,complex_size,Complex.ofReal_re] using H
    have v0:(WithLp.toLp 2 (fun i=>conj (u i)):ToricLift.E 2)=0:=norm_eq_zero.mp (by have Z:=zero;change ‖(WithLp.toLp 2 (fun i=>conj (u i)):ToricLift.E 2)‖^2=0 at Z;exact pow_eq_zero_iff (by decide : 2≠0) |>.mp Z)
    apply sub_eq_zero.mp;funext j
    have j0:=congrArg (fun z:ToricLift.E 2=>z j) v0
    change conj (u j)=0 at j0;exact (map_eq_zero (starRingEnd ℂ)).mp j0
  · rintro rfl;exact circular N _
/-- Spacing in the truncated bosonic collective Hamiltonian H=−Δ_A/(2I).
The constant ground offset has *not* been added to the protected mass. -/
def spacing (N j:ℕ):ℝ:=(band N j-band N 0)/(2*inertia N)
theorem quadratic_ladder {N:ℕ} (h:0<N) (j:ℕ):spacing N j=3*j+3*j*(j+3)/(N:ℝ):=by
  unfold spacing band inertia;push_cast;field_simp [show (N:ℝ)≠0 by positivity];ring
theorem first_gap {N:ℕ} (h:0<N):spacing N 1=3+12/(N:ℝ):=by rw [quadratic_ladder h];norm_num
theorem classical_spacing (j:ℕ):Filter.Tendsto (fun N:ℕ=>spacing N j) Filter.atTop (nhds (3*(j:ℝ))):=by
  have Z:Filter.Tendsto (fun N:ℕ=>(3*(j:ℝ)*(j+3))/(N:ℝ)) Filter.atTop (nhds 0):=tendsto_const_div_atTop_nhds_zero_nat _
  apply Filter.Tendsto.congr' (f₁:=fun N:ℕ=>3*(j:ℝ)+3*j*(j+3)/(N:ℝ)) _ (by simpa using (tendsto_const_nhds (x:=3*(j:ℝ))).add Z)
  filter_upwards [Filter.eventually_gt_atTop 0] with N h using (quadratic_ladder h j).symm
end AdS4CFT3.DibaryonCyclotron
#print axioms AdS4CFT3.DibaryonCyclotron.lagrangian
#print axioms AdS4CFT3.DibaryonCyclotron.exact_force
#print axioms AdS4CFT3.DibaryonCyclotron.quadratic_ladder
