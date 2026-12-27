module

import Statement
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Topology.Order.LiminfLimsup

/-! Library survey only. None of these checks changes the imports of the Challenge. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory Module Filter Asymptotics

#check IsGaussian.toIsProbabilityMeasure
#check isGaussian_map
#check isGaussian_map_equiv_iff
#check IsGaussian.integrable_id
#check IsGaussian.memLp_two_id
#check covarianceBilin_multivariateGaussian
#check Measure.mem_support_iff_forall
#check Measure.prod_prod
#check iIndepFun_pi
#check Measure.support_eq_univ
#check Submodule.ker_mkQ
#check LinearMap.quotKerEquivRange
#check LinearMap.finrank_range_add_finrank_ker
#check Module.End.eigenspace
#check Nat.sSup_mem
#check Polynomial.card_roots'
#check num_dvd_of_is_root
#check den_dvd_of_is_root
#check klDiv
#check klDiv_compProd_eq_add
#check klDiv_map_le
#check Real.binEntropy
#check mem_extremePoints
#check IsBigO
#check IsLittleO
#check ENNReal.ofReal_div_of_pos
#check Filter.liminf_eq_iSup_iInf
#check Filter.Tendsto.liminf_eq
#check exists_seq_tendsto_liminf
