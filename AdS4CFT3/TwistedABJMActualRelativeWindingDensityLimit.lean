import AdS4CFT3.TwistedABJMActualRelativeWindingPrecision
/-! # Actual winding density readout from the large-rank mean angle

For any sequence of true regular original solutions supplied with
unwrapped logarithms, exact global row quantization gives a rank
sequence of integers l_N and the formula l_N/N =
(Im η_N + k * mean Im(v-u))/(2π). If the topological log and the
microscopic mean relative angle have continuum limits, the winding
*density* has the corresponding rigorous limit. The determinant
sector is l_N modulo k, not l_N/N; determining that residue needs
subleading control, as quantified by the separate exact lattice
spacing theorem. Neither the existence of a chosen continuum
mean limit nor any saddle dominance is presumed.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

theorem actual_relative_log_winding_density(N k:ℕ)(hN:0<N)
    (η:ℂ)(u v:Fin N→ℂ)(l:ℤ)
    (L:(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v=(l:ℂ)*(2*(Real.pi:ℂ)*I)):
    (l:ℝ)/(N:ℝ)=(η.im+(k:ℝ)*actualRelativeAngularMean u v)/(2*Real.pi):=by
  have E:=actual_relative_log_winding_im_identity (η:=η) u v L
  have nN:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
  have nπ:2*Real.pi≠0:=by positivity
  unfold actualRelativeAngularMean
  field_simp [nN,nπ,Real.pi_ne_zero]
  linarith

theorem actual_relative_winding_density_continuum_limit
    (k:ℕ)(τ η:ℕ→ℂ)(Y:ℕ→Flavors)(z:∀N:ℕ,CoeffPoint N)
    (u v:∀N:ℕ,Fin N→ℂ)
    (R:∀N,configurationRegular (Y N) (lowerTuple (z N)) (upperTuple (z N))∧
      solutions k (τ N) (Y N) (lowerTuple (z N)) (upperTuple (z N)))
    (U:∀N i,Complex.exp (u N i)=lowerTuple (z N) i)
    (V:∀N i,Complex.exp (v N i)=upperTuple (z N) i)
    (T:∀N,Complex.exp (η N)=τ N)
    {h δ:ℝ}(Eta:Tendsto (fun N:ℕ=>(η N).im) atTop (𝓝 h))
    (Mean:Tendsto (fun N:ℕ=>actualRelativeAngularMean (u N) (v N)) atTop (𝓝 δ)):
    ∃l:ℕ→ℤ,(∀N:ℕ,(N:ℂ)*η N+(k:ℂ)*actualRelativeUnwrappedLog (u N) (v N)=
        (l N:ℂ)*(2*(Real.pi:ℂ)*I))∧
      Tendsto (fun N:ℕ=>(l N:ℝ)/(N:ℝ)) atTop (𝓝 ((h+(k:ℝ)*δ)/(2*Real.pi))):=by
  have E(N:ℕ):=actual_relative_cartan_log_winding_exists (R N).1 (R N).2 (u N) (v N) (U N) (V N) (T N)
  choose l L using E
  refine ⟨l,L,?_⟩
  have F:∀ᶠN:ℕ in atTop,(l N:ℝ)/(N:ℝ)=
      ((η N).im+(k:ℝ)*actualRelativeAngularMean (u N) (v N))/(2*Real.pi):=by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
    exact actual_relative_log_winding_density N k (by omega) (η N) (u N) (v N) (l N) (L N)
  apply ((Eta.add (Mean.const_mul (k:ℝ))).div_const (2*Real.pi)).congr'
  filter_upwards [F] with N E
  exact E.symm

#print axioms actual_relative_log_winding_density
#print axioms actual_relative_winding_density_continuum_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
