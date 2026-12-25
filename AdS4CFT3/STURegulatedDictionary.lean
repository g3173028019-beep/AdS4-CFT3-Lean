import AdS4CFT3.STUAgreement
import AdS4CFT3.STUFullMomentum
import AdS4CFT3.STUOnShell
/-! # Unsubstituted bulk regulator and the physical mass dictionary
Both the Dirichlet functional and the alternating momenta below are cutoff
expressions, not their limiting values. -/
noncomputable section
namespace AdS4CFT3.STU
open Real Filter Set
open scoped Topology
def Jcut (u q:ℝ) : ℂ := ((cutoff (parm u) ((rad q)^2):ℝ):ℂ)-
  (∑i,(alpha u i+alphat u i)*(Pfull (parm u) (parm u) (C u) (Ct u) i q+
    Pfull (parm u) (-(parm u)^2) (Ct u) (C u) i q))/2
lemma radial_collar : Tendsto (fun q:ℝ=>(rad q)^2) (𝓝[>] 0) (𝓝[<] 1) := by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have h:ContinuousAt (fun q:ℝ=>rad q^2) 0:=by unfold rad;fun_prop (disch:=norm_num)
    simpa [rad] using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · have hL:∀ᶠ q:ℝ in 𝓝[>] 0,0<q:=self_mem_nhdsWithin
    have hR:∀ᶠ q:ℝ in 𝓝[>] 0,q<1:=nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [hL,hR] with q h h'
    change ((1-q)/(1+q))^2<1
    apply pow_lt_one₀ (div_nonneg (by linarith) (by positivity)) _ (by decide)
    exact (div_lt_one (by positivity)).mpr (by linarith)
theorem regulated_action {u:ℝ} (hu:|u|<1) : Tendsto (Jcut u) (𝓝[>] 0) (𝓝 (Jren u)) := by
  have hd:=((cutoff_limit hu).comp radial_collar).ofReal
  have hs(i:Fin 3):=exact_momentum hu i
  have hsum:=tendsto_finsetSum Finset.univ (fun i _=>((hs i).1.add (hs i).2).const_mul (alpha u i+alphat u i))
  exact hd.sub (hsum.div_const 2)
theorem actual_cutoff_match (m:ℝ) : Tendsto (Jcut (rapid m)) (𝓝[>] 0) (𝓝 ((sqrt (1+m^2):ℝ):ℂ)) := fixed_mass_action m ▸ regulated_action (rapid_strict m)
end AdS4CFT3.STU
