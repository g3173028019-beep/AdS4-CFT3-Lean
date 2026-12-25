import AdS4CFT3.TwistedABJMRepeatedRootCutRadialPressure
/-! # Extensive pure-Weyl repetition requires singleton fraction or radial spread

The repeated-label cut carries a Chern-Simons pressure of
k times the number of repeated labels. When the four-letter
matter gap remains δ, and each squared-radius ratio differs
from one by at most C/N, this pressure is bounded above by
C times the total number of singleton labels across both
nodes. Consequently the singleton fraction relative to N is
at least k δ²/(C+k δ²/2). This is a fixed-level quantitative
necessary condition for a matter-regular quotient boundary
in a radially thin scaling window, not a proof of unrestricted
large-N regularity or Bethe sum dominance. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset
variable {N:ℕ}

def singletonLabelCount (z:CoeffPoint N):ℕ:=
  (N-(repeatedLabels (lowerTuple z)).card)+(N-(repeatedLabels (upperTuple z)).card)

theorem singletonLabelCount_le_two_rank(z:CoeffPoint N):singletonLabelCount z≤2*N:=by
  unfold singletonLabelCount
  omega

theorem singleton_fraction_from_cut_quantities {N k l u:ℕ}(hN:0<N)(hk:0<k)
    (L:l≤N)(U:u≤N){δ C:ℝ}(dp:0<δ)(Cn:0≤C)
    (H:((l+u:ℕ):ℝ)*(k:ℝ)*δ^2/2≤
      ((l:ℝ)*((N-u:ℕ):ℝ)+(u:ℝ)*((N-l:ℕ):ℝ))*(C/(N:ℝ))):
    (k:ℝ)*δ^2/(C+(k:ℝ)*δ^2/2)≤(((N-l)+(N-u):ℕ):ℝ)/(N:ℝ):=by
  let s:ℕ:=(N-l)+(N-u)
  have pN:0<(N:ℝ):=by exact_mod_cast hN
  have pk:0<(k:ℝ):=by exact_mod_cast hk
  have lN:(l:ℝ)≤(N:ℝ):=by exact_mod_cast L
  have uN:(u:ℝ)≤(N:ℝ):=by exact_mod_cast U
  have E:((l+u:ℕ):ℝ)=2*(N:ℝ)-(s:ℝ):=by
    simp [s,Nat.cast_sub L,Nat.cast_sub U] <;>ring
  have A:(l:ℝ)*((N-u:ℕ):ℝ)+(u:ℝ)*((N-l:ℕ):ℝ)≤(N:ℝ)*(s:ℝ):=by
    calc
      _≤(N:ℝ)*((N-u:ℕ):ℝ)+(N:ℝ)*((N-l:ℕ):ℝ):=
        add_le_add (mul_le_mul_of_nonneg_right lN (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right uN (Nat.cast_nonneg _))
      _=_:=by simp [s,Nat.cast_add] <;>ring
  have F:=mul_le_mul_of_nonneg_right A (div_nonneg Cn pN.le)
  have G:((l+u:ℕ):ℝ)*(k:ℝ)*δ^2/2≤C*(s:ℝ):=by
    calc
      _≤((l:ℝ)*((N-u:ℕ):ℝ)+(u:ℝ)*((N-l:ℕ):ℝ))*(C/(N:ℝ)):=H
      _≤(N:ℝ)*(s:ℝ)*(C/(N:ℝ)):=F
      _=_:=by field_simp [ne_of_gt pN] <;> ring
  rw [E] at G
  have D:0<C+(k:ℝ)*δ^2/2:=by positivity
  have R:(N:ℝ)*((k:ℝ)*δ^2)≤(s:ℝ)*(C+(k:ℝ)*δ^2/2):=by
    calc
      _=(2*(N:ℝ)-(s:ℝ))*(k:ℝ)*δ^2/2+(s:ℝ)*(k:ℝ)*δ^2/2:=by ring
      _≤C*(s:ℝ)+(s:ℝ)*(k:ℝ)*δ^2/2:=add_le_add G le_rfl
      _=_:=by ring
  change (k:ℝ)*δ^2/(C+(k:ℝ)*δ^2/2)≤(s:ℝ)/(N:ℝ)
  exact (div_le_div_iff₀ D pN).mpr (by simpa [mul_comm] using R)

theorem actual_thin_radial_Weyl_singleton_fraction
    {k:ℕ}{τ:ℂ}{Y:Flavors}(UY:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(B:balanced Y)
    (hN:0<N)(hk:0<k)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {δ C:ℝ}(dp:0<δ)(Cn:0≤C)
    (G:∀i j a,δ≤‖1-normalizedLetter Y (upperTuple z j/lowerTuple z i) a‖)
    (A:∀i j,|1-‖upperTuple z j/lowerTuple z i‖^2|≤C/(N:ℝ)):
    (k:ℝ)*δ^2/(C+(k:ℝ)*δ^2/2)≤(singletonLabelCount z:ℝ)/(N:ℝ):=by
  have H:=repeated_cut_uniform_radial_collar_bound UY ny B z R Q dp G A
  have L:(repeatedLabels (lowerTuple z)).card≤N:=by simpa using card_le_univ (s:=repeatedLabels (lowerTuple z))
  have U:(repeatedLabels (upperTuple z)).card≤N:=by simpa using card_le_univ (s:=repeatedLabels (upperTuple z))
  exact singleton_fraction_from_cut_quantities hN hk L U dp Cn H

#print axioms actual_thin_radial_Weyl_singleton_fraction
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
