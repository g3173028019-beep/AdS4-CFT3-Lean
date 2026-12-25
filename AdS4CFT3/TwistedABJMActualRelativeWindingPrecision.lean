import AdS4CFT3.TwistedABJMActualRelativeCartanLogWinding
/-! # Microscopic winding precision needed to identify a determinant sector

The exact unwrapped integer sum rule at fixed topological logarithm
forces possible relative angular *means* of two actual solutions to
differ by integer multiples of 2π/(k N). Consequently a rigorously
controlled approximation with error strictly below π/(k N) for each
of two solutions is sufficient to identify their same determinant
sector (indeed the same unwrapped winding integer for those lifts).
A leading continuum average with merely o(1) error does not by this
argument determine the sector. This is a necessary precision issue,
not an existence or dominance claim for any distinguished large-N
saddle.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ η:ℂ}{Y:Flavors}

theorem actual_relative_log_winding_im_identity(u v:Fin N→ℂ){l:ℤ}
    (L:(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v=(l:ℂ)*(2*(Real.pi:ℂ)*I)):
    (N:ℝ)*η.im+(k:ℝ)*(actualRelativeUnwrappedLog u v).im=2*Real.pi*(l:ℝ):=by
  have E:=congrArg Complex.im L
  norm_num [Complex.add_im,Complex.mul_re,Complex.mul_im] at E
  linarith

def actualRelativeAngularMean(u v:Fin N→ℂ):ℝ:=
  (actualRelativeUnwrappedLog u v).im/N

theorem actual_relative_angular_mean_difference_lattice(hN:0<N)(hk:0<k)
    (u v u' v':Fin N→ℂ){l l':ℤ}
    (L:(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v=(l:ℂ)*(2*(Real.pi:ℂ)*I))
    (L':(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u' v'=(l':ℂ)*(2*(Real.pi:ℂ)*I)):
    actualRelativeAngularMean u v-actualRelativeAngularMean u' v'=
      (2*Real.pi*((l:ℝ)-(l':ℝ)))/((N:ℝ)*k):=by
  have E:=actual_relative_log_winding_im_identity u v L
  have F:=actual_relative_log_winding_im_identity u' v' L'
  unfold actualRelativeAngularMean
  have nN:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
  have nk:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  rw [←sub_div]
  apply (eq_div_iff (mul_ne_zero nN nk)).mpr
  calc
    _= (k:ℝ)*((actualRelativeUnwrappedLog u v).im-(actualRelativeUnwrappedLog u' v').im):=by
      field_simp [nN]
    _=_:=by linarith

theorem actual_relative_angular_mean_precision_integer(hN:0<N)(hk:0<k)
    (u v u' v':Fin N→ℂ){l l':ℤ}
    (L:(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u v=(l:ℂ)*(2*(Real.pi:ℂ)*I))
    (L':(N:ℂ)*η+(k:ℂ)*actualRelativeUnwrappedLog u' v'=(l':ℂ)*(2*(Real.pi:ℂ)*I))
    (Prec:|actualRelativeAngularMean u v-actualRelativeAngularMean u' v'|<
      (2*Real.pi)/((N:ℝ)*k)):l=l':=by
  rw [actual_relative_angular_mean_difference_lattice hN hk u v u' v' L L',abs_div,abs_mul,
    abs_of_nonneg (by positivity:0≤2*Real.pi),
    abs_of_nonneg (by positivity:0≤(N:ℝ)*k)] at Prec
  have Den:0<(N:ℝ)*k:=by positivity
  have Q: |(l:ℝ)-(l':ℝ)|<1:=by
    have F:(2*Real.pi)*|(l:ℝ)-(l':ℝ)|<2*Real.pi:=
      (div_lt_div_iff_of_pos_right Den).mp Prec
    by_contra! E
    have G:=mul_le_mul_of_nonneg_left E (show 0≤2*Real.pi by positivity)
    linarith
  by_contra S
  have ne:l-l'≠0:=sub_ne_zero.mpr S
  have Pos:0 < |l-l'|:=abs_pos.mpr ne
  have Z:1 ≤ |l-l'|:=by omega
  have W:1≤|(l:ℝ)-(l':ℝ)|:=by exact_mod_cast Z
  exact (not_lt_of_ge W) Q

theorem actual_relative_angular_mean_precision_sector(hN:0<N)(hk:0<k)
    {z w:CoeffPoint N}
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z))
    (R':configurationRegular Y (lowerTuple w) (upperTuple w))
    (S':solutions k τ Y (lowerTuple w) (upperTuple w))
    (u v u' v':Fin N→ℂ)
    (U:∀i,Complex.exp (u i)=lowerTuple z i)(V:∀i,Complex.exp (v i)=upperTuple z i)
    (U':∀i,Complex.exp (u' i)=lowerTuple w i)(V':∀i,Complex.exp (v' i)=upperTuple w i)
    (T:Complex.exp η=τ)
    (Prec:|actualRelativeAngularMean u v-actualRelativeAngularMean u' v'|<
       (2*Real.pi)/((N:ℝ)*k)):
    actualRootNormalizedDet (Complex.exp (η/k)) z=actualRootNormalizedDet (Complex.exp (η/k)) w:=by
  obtain ⟨l,L⟩:=actual_relative_cartan_log_winding_exists R S u v U V T
  obtain ⟨l',L'⟩:=actual_relative_cartan_log_winding_exists R' S' u' v' U' V' T
  have E:=actual_relative_angular_mean_precision_integer hN hk u v u' v' L L' Prec
  rw [actual_relative_cartan_log_winding_label hk u v U V L,
    actual_relative_cartan_log_winding_label hk u' v' U' V' L',E]

#print axioms actual_relative_angular_mean_difference_lattice
#print axioms actual_relative_angular_mean_precision_sector
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
