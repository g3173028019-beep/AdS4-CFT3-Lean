import AdS4CFT3.TwistedABJMAllCyclicSheets
import Mathlib.Algebra.Field.GeomSum
/-! # Resolved transverse Bethe poles on a finite cyclic cover
The Fourier transform of the actual chiral logarithmic slope q(z)=z/(1−z)
admits a closed rational expression on every regular reduced orbit.
It is d z^(d−l)/(1−z^d), not a new, independently tunable pole for each
character. This is an identity off the divisor, without a power-series
expansion or |z|<1 restriction. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {d:ℕ}{ω:ℂ}

def chiralSlope (z:ℂ):ℂ:=z/(1-z)
def phaseSum (ω:ℂ)(d h:ℕ):ℂ:=∑s:Fin d,(ω^s.val)^h
def filteredSlope (ω z:ℂ)(d l:ℕ):ℂ:=∑s:Fin d,(ω^s.val)^l*chiralSlope (sheet ω s z)

theorem phase_projector (hω:IsPrimitiveRoot ω d)(h:ℕ):
    phaseSum ω d h=if d∣h then (d:ℂ) else 0:=by
  have swap(s:Fin d):(ω^s.val)^h=(ω^h)^s.val:=by simp only [←pow_mul,Nat.mul_comm s.val h]
  simp only [phaseSum,swap]
  by_cases dv:d∣h
  · simp [(hω.pow_eq_one_iff_dvd h).mpr dv,dv]
  · have ne:ω^h≠1:=fun e=>dv ((hω.pow_eq_one_iff_dvd h).mp e)
    rw [if_neg dv,Fin.sum_univ_eq_sum_range (fun j:ℕ=>(ω^h)^j) d,geom_sum_eq ne,←pow_mul,
      Nat.mul_comm h d,pow_mul,hω.pow_eq_one,one_pow,sub_self,zero_div]

theorem original_sheet_safe (hω:IsPrimitiveRoot ω d){z:ℂ}(safe:z^d≠1)(s:Fin d):
    sheet ω s z≠1:=by
  intro eq;apply safe;rw [←forget_sheet hω s z,eq,one_pow]

theorem full_mode_recurrence (hω:IsPrimitiveRoot ω d){z:ℂ}(safe:z^d≠1)(l:ℕ):
    filteredSlope ω z d l=z*(filteredSlope ω z d (l+1)+phaseSum ω d (l+1)):=by
  unfold filteredSlope phaseSum
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply sum_congr rfl;intro s _
  have den:1-sheet ω s z≠0:=sub_ne_zero.mpr (Ne.symm (original_sheet_safe hω safe s))
  unfold chiralSlope
  field_simp [den]
  simp only [sheet,pow_succ];ring

theorem last_mode (hω:IsPrimitiveRoot ω d)(z:ℂ):filteredSlope ω z d d=filteredSlope ω z d 0:=by
  unfold filteredSlope;apply sum_congr rfl;intro s _
  have top:(ω^s.val)^d=1:=by rw [←pow_mul,Nat.mul_comm s.val d,pow_mul,hω.pow_eq_one,one_pow]
  rw [top,pow_zero]

theorem backward_modes (hω:IsPrimitiveRoot ω d)(hd:0<d){z:ℂ}(safe:z^d≠1)
    (s:ℕ)(hs:s<d):
    filteredSlope ω z d (d-1-s)=z^(s+1)*(filteredSlope ω z d 0+d):=by
  induction s with
  | zero=>
    rw [Nat.sub_zero,full_mode_recurrence hω safe,show d-1+1=d by omega,
      last_mode hω,phase_projector hω,if_pos (dvd_refl d),pow_one]
  | succ s ih=>
    have j:d-1-(s+1)+1=d-1-s:=by omega
    have small:¬d∣d-1-s:=by intro dv;have :=Nat.le_of_dvd (by omega:d-1-s>0) dv;omega
    rw [full_mode_recurrence hω safe,j,phase_projector hω,if_neg small,add_zero,ih (by omega),pow_succ]
    ring

theorem neutral_chiral_mode (hω:IsPrimitiveRoot ω d)(hd:0<d){z:ℂ}(safe:z^d≠1):
    filteredSlope ω z d 0=(d:ℂ)*z^d/(1-z^d):=by
  have e:=backward_modes hω hd safe (d-1) (by omega)
  rw [Nat.sub_self,show d-1+1=d by omega] at e
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm safe))).mpr
  linear_combination e

theorem actual_chiral_character (hω:IsPrimitiveRoot ω d)(hd:0<d){z:ℂ}(safe:z^d≠1)(l:Fin d):
    filteredSlope ω z d l.val=(d:ℂ)*z^(d-l.val)/(1-z^d):=by
  have e:=backward_modes hω hd safe (d-1-l.val) (by omega)
  rw [show d-1-(d-1-l.val)=l.val by omega,show d-1-l.val+1=d-l.val by omega,neutral_chiral_mode hω hd safe] at e
  rw [e]
  field_simp [sub_ne_zero.mpr (Ne.symm safe)];ring

/-- All poles seen by a transverse character are among the four powered
chiral divisors. On the same sheet d-fold resonance, its residue differs
from the neutral one by a phase fixed by the sheet label. -/
theorem cleared_transverse_chiral (hω:IsPrimitiveRoot ω d)(hd:0<d){z:ℂ}(safe:z^d≠1)(l:Fin d):
    (1-z^d)*filteredSlope ω z d l.val=(d:ℂ)*z^(d-l.val):=by
  rw [actual_chiral_character hω hd safe]
  field_simp [sub_ne_zero.mpr (Ne.symm safe)]

theorem controlled_mode_uniform(hω:IsPrimitiveRoot ω d)(hd:0<d){z:ℂ}(safe:z^d≠1)(l:Fin d):
    ‖filteredSlope ω z d l.val‖≤d*(max 1 ‖z‖)^d/‖1-z^d‖:=by
  have base:‖z‖≤max 1 ‖z‖:=le_max_right _ _
  have lift:‖z‖^(d-l.val)≤(max 1 ‖z‖)^d:=
    (pow_le_pow_left₀ (norm_nonneg z) base _).trans (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _))
  rw [actual_chiral_character hω hd safe,norm_div,norm_mul,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lift (Nat.cast_nonneg d)) (norm_nonneg _)

#print axioms actual_chiral_character
#print axioms controlled_mode_uniform
end AdS4CFT3.Twisted.CyclicSector
