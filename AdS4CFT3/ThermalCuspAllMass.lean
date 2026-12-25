import AdS4CFT3.ThermalCuspMoments
import AdS4CFT3.ThermalCuspFull

/-! The actual stable Gaussian relative determinant on S¹×H² at all
0<s<1. The zero-mode low-momentum patch is linearly subtracted; the
complement is subtracted to explicit Taylor order m with 2s(m+1)>3.
Thus no nonlinear counterterm produces a spurious infrared divergence.
The leading real cusp matches the previously independently evaluated
unstable determinant phase, with neither ultraviolet cutoff. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def schemeInt (s b δ:ℝ)(m:ℕ)(n:ℤ)(k:ℝ):ℝ:=innerInt s b δ n k+polyOuter s b δ m n k
def schemeDet (s b:ℝ)(m:ℕ)(δ:ℝ):ℝ:=1/(4*Real.pi)*∑'n:ℤ,∫k in Ioi (0:ℝ),schemeInt s b δ m n k

theorem scheme_absolute {s b:ℝ}{m:ℕ}(S:0<s)(U:s<1)(B:0<b)(P:1<momentExponent s m):
    ∃C:ℝ,0≤C ∧ ∀δ≥0,(∀n:ℤ,IntegrableOn (schemeInt s b δ m n) (Ioi (0:ℝ))) ∧
      Summable (fun n:ℤ=>∫k in Ioi (0:ℝ),‖schemeInt s b δ m n k‖) ∧
      ‖schemeDet s b m δ-stableMode s b δ 0‖≤δ^(m+1)*C:=by
  obtain ⟨A,A0,H⟩:=moment_absolute S U B P
  let β:=1/(4*Real.pi);have BP:0<β:=by unfold β;positivity
  refine ⟨β*A,mul_nonneg BP.le A0,?_⟩;intro δ D
  obtain ⟨O,ON,Q⟩:=H δ D
  let v:=∫k in Ioo (0:ℝ) b,stableInt s δ 0 k
  let I(n:ℤ):=∫k in Ioi (0:ℝ),innerInt s b δ n k
  let J(n:ℤ):=∫k in Ioi (0:ℝ),polyOuter s b δ m n k
  let L(n:ℤ):=∫k in Ioi (0:ℝ),‖innerInt s b δ n k‖
  have IF(n:ℤ):IntegrableOn (innerInt s b δ n) (Ioi (0:ℝ)):=(local_piece S U D b n).1.integrableOn
  have F(n:ℤ):IntegrableOn (schemeInt s b δ m n) (Ioi (0:ℝ)):=(IF n).add (O n)
  have wi:HasSum I v:=(hasSum_ite_eq 0 v).congr_fun (fun n=>(local_piece S U D b n).2)
  have V:Summable (fun n=>‖J n‖):=ON.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>norm_integral_le_integral_norm _)
  have w:HasSum (fun n:ℤ=>∫k in Ioi (0:ℝ),schemeInt s b δ m n k) (v+∑'n:ℤ,J n):=
    (wi.add V.of_norm.hasSum).congr_fun (fun n=>integral_add (IF n) (O n))
  have LS:Summable L:=(hasSum_ite_eq 0 (L 0)).summable.congr (fun n=>by
    by_cases N:n=0
    · simp [N]
    · simp [L,innerInt,N])
  refine ⟨F,?_,?_⟩
  · apply (LS.add ON).of_nonneg_of_le (fun n=>integral_nonneg (fun k=>norm_nonneg (schemeInt s b δ m n k))) (fun n=>?_);change _≤L n+_
    rw[←integral_add (IF n).norm (O n).norm];exact integral_mono (F n).norm ((IF n).norm.add (O n).norm) (fun k=>norm_add_le _ _)
  · rw[schemeDet,w.tsum_eq];change ‖β*(v+∑' n:ℤ,J n)-β*v‖≤_
    rw[show β*(v+∑'n:ℤ,J n)-β*v=β*∑'n:ℤ,J n by ring,norm_mul,Real.norm_eq_abs β,abs_of_pos BP]
    have VS:(∑'n:ℤ,‖J n‖)≤∑'n:ℤ,∫k in Ioi (0:ℝ),‖polyOuter s b δ m n k‖:=
      V.tsum_le_tsum (fun n=>norm_integral_le_integral_norm _) ON
    apply (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm V).trans (VS.trans Q)) BP.le).trans_eq;ring

/-- Higher analytic counterterms cannot move the fractional cusp. -/
lemma higher_vs_cusp {f:ℝ→ℝ}{C:ℝ}{m:ℕ}(M:1≤m)(C0:0≤C)(H:∀δ:ℝ,0<δ→‖f δ‖≤δ^(m+1)*C):
    Tendsto (fun δ:ℝ=>f δ/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 0):=by
  let g:ℝ→ℝ:=fun δ=>if δ<1 then f δ else 0
  have G:=quadratic_vs_cusp (f:=g) (C:=C) (fun δ D=>by
    by_cases R:δ<1
    · rw[show g δ=f δ from ite_eq_left R];exact (H _ D).trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one D.le R.le (by omega)) C0)
    · rw[show g δ=0 from ite_eq_right R,norm_zero];positivity)
  apply G.congr';filter_upwards [Ioo_mem_nhdsGT (zero_lt_one: (0:ℝ)<1)] with δ V
  rw[show g δ=f δ from ite_eq_left V.2]

/-- Every point in the open alternative-quantization window admits a
finite admissible subtraction order, including reciprocal borderline
masses at which taking the next integer order is essential. -/
theorem exists_counterterm_order {s:ℝ}(S:0<s):∃m:ℕ,1≤m ∧ 3<2*s*((m:ℝ)+1):=by
  obtain ⟨n,N⟩:=exists_nat_gt (3/(2*s))
  have T:= (div_lt_iff₀ (show 0<2*s by positivity)).mp N
  refine ⟨n+1,by omega,?_⟩;push_cast;nlinarith only[T,S]

/-- Full BF-window two-sided singularity. The remainder estimate and
absolute summability are for the actual H²×Matsubara spectral integral,
not a dimensionally/analytically-continued value. -/
theorem all_mass_thermal_cusp {s b ref:ℝ}{m:ℕ}(S:0<s)(U:s<1)(B:0<b)(M:1≤m)
    (P:3<2*s*((m:ℝ)+1))(R:criticalRobin s<ref):
    (∀δ≥0,(∀n:ℤ,IntegrableOn (schemeInt s b δ m n) (Ioi (0:ℝ))) ∧
      Summable (fun n:ℤ=>∫k in Ioi (0:ℝ),‖schemeInt s b δ m n k‖)) ∧
    Tendsto (fun δ:ℝ=>schemeDet s b m δ/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 (-indexAmplitude s)) ∧
    Tendsto (fun δ:ℝ=>phaseTrace s (criticalRobin s-δ) ref/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 (indexAmplitude s)):=by
  obtain ⟨C,C0,H⟩:=scheme_absolute (m:=m) S U B (by unfold momentExponent;linarith)
  have J:=higher_vs_cusp (f:=fun δ=>schemeDet s b m δ-stableMode s b δ 0) M C0 (fun δ D=>(H δ D.le).2.2)
  refine ⟨fun δ D=>⟨(H δ D).1,(H δ D).2.1⟩,?_,(thermal_index_onset S U R).2⟩
  have A:=J.add (stable_zero_cusp S U B);rw[zero_add] at A;apply A.congr;intro δ;change (_-_)/_+_/_=_;ring
#print axioms all_mass_thermal_cusp
end
end AdS4CFT3.Scalar.Thermal
