(* SPDX-License-Identifier: MIT *)
(** * GzDA.E_Params: piece E3 at deflateParams: the call's output plus the budget it leaves is at most the budget
    it found

    gzsetparams calls deflateParams with no input ([DA_ParamsBr.dp_x0]).  Its deflate(Z_BLOCK) is
    [E_E1.deflate_core_E1] with no input used and no marker charge ([E_Core.echarge Z_BLOCK = 0]); the level and
    strategy change after it touches none of the fields [E_Pot.ebud] reads ([ebud_dp_switch]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz Deflate DeflateSafe RefDeflateRel
  RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDA Require Import Br_pat Br_qzd DA_ParamsBr Br_dpq E_Pot E_Core E_E1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDP Require Import DP_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_E_Params () := KReplay.lz_vm "##:jI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC!u0s8ds_levelI!tc<bool!uI/!sF$5Logic2eq00!tbe4GzDA5E_Pot4ebud!u\t<set_strategy!t~iP8DP_ModelAdparams_set!vj%!u6g9!u6&LzCconfiguration_table!wt=prod!wZg!v`2Dset_max_chain_length!t4t>set_nice_matc!t-zgood!t-zB!vD'lazy!t2z9!y},!xs<andbK!#42>1!tet:ds!ug%es!t&t;!vu%!t'$!uM@2!sD=8positive03!}Uq:slide_hash!t#rclear!t#$K!#6{:1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the level / strategy change keeps the budget *)
Lemma ebud_dp_switch : forall X lv strategy,
  ebud (set_strategy (if negb (ds_level X =? lv) then dparams_set_level X lv else X) strategy) = ebud X.
Proof.
  ltac2:(KReplay.run1z (kr_t_E_Params ()) [] "##?4p%1p'2g0000S10g001QS11Q11g001oS12g002MS13g002jS14f2O1f1O2O1g004DS15Q15g004dS16!s^%5>S17g006PS18Q15Q10f0g007nS19f4f3O2f4n010!s#$20000f2O2O1Q17f4O1O3!sU$9PS1:f!t7%;2S1;Q!s%&1Q11O2S1<!s-&=!s-$!sA$=!sD$6!s+$7Q18!s;-0f0!s4$<!s4&1!sr+!s4$g00;RS1>g00=8S1?g00>XS1@g00@8S1Ag00A\S1B!uF%g00C7S1CQ13Q14f;!ts$CUS1DO2Q12Q!vN$D3S1Ef;O1Q1DO2O1O2g00EOS1F!sk%!sc$E!sc&FlS1Gg00GJS1H!sR&GoS1I!sF&IHS1Jf;O1!vW1!t%$f;!vl2:O2f0O2f1O2f2O2f4O2i202p0i214goodi224lazyn20011!s[$120121122i231pi244nice!sG&3!sG'0124i251xi265chain!sH&5!sH$1123126f3!x='5!x=%!wK$!wC+!wi5!w[:Q1>Q1?Q1@Q1AQ!wB'Q!w=+=!vy&!w8%Q1E!s8+O!y#$!w-1!sB$GQ!v|%Q1I!s7%Jf=!vr9=!vr2<!vr5!v\7!vO7f7!v,'9O1O3i271zpB1127f0!ur$!uj+!v;8!v,'2!v,B?!v,4?!v,>?!v,3!s7$Jf?!v,9?!v,2>!v,-3!v1%!v,7f;!uq'=O1O3!ul%!ur,!ul/!u='@!u=4@!u=05!s%$!vB/!v46f0!uf3B!uf3!s7$JfB!uf9B!uf2A!xa%f5!uf,f@!uR'B!{L'!t8$A!t81!t~DF!u%,IfC!td%C!td:!tP&6!t\&3O2fA!tT'C!#69'JaS1K!t?%!tj$2S1LQ1Li281bn01128!s}'pB2128Q!sT+AO1O2!sI-1!sI'i291cpB0129i2:1n!s1$:i2;1l!s1$;i2<1g!s1$<f1f0!x}+301!xz%7!xh$0123!sF93!sFH2123!#80:Q!#8~$!#3X]9!z:49!|Q>9!yi3!s7$Jf9!x'99!yi28!#3X\!#6s71!xw'3O1O3e!vD19f3!t3$!sK4!xh'3!xh==8strategy!wf$=i2>2lv!s2$>i2?1X!s1$?o").
Qed.

Section ParamsE.
  Variables (x : deflate_state) (level strategy ao : Z).
  Hypothesis HINV : dinvq x.
  Hypothesis HAO : 0 <= ao < 2 ^ 31.

  (** E3, params: [zlen outb + dbud x' <= dbud x], uncharged *)
  Theorem dparams_E :
    let x' := fst (deflateParams_core (dp_x0 x ao) level strategy) in
    Z.of_nat (length (cs_out_rev (ds_strm x'))) + ebud x' <= ebud x /\ 0 <= ebud x'.
  Proof using HINV HAO.
    cbv zeta.
    pose proof (dparams_dinvq x level strategy ao HINV HAO) as Q'.
    split; [| exact (ebud_nonneg _ (proj1 (proj1 Q')))]. clear Q'.
    pose proof (dpq_x0 x ao HINV) as Q0. pose proof Q0 as ((DD0 & _) & _). pose proof DD0 as [D0 X0].
    assert (E0 : Z.of_nat (length (cs_out_rev (ds_strm (dp_x0 x ao)))) + ebud (dp_x0 x ao) = ebud x) by reflexivity.
    destruct (dp_valid_dec level strategy) as [[HL HS4]|HV].
    2:{ rewrite (deflateParams_core_bad _ level strategy (df_status _ D0) HV). cbn [fst]. lia. }
    rewrite (dp_core_level (dp_x0 x ao) level strategy).
    rewrite (deflateParams_core_eq (dp_x0 x ao) (dp_level level) strategy (df_status _ D0) HL HS4).
    destruct (dparams_flushes (dp_x0 x ao) (dp_level level) strategy).
    - pose proof (deflate_core_E1 x (mkZCall [] ao (zstrm_of_cs (ds_strm x))) Z_BLOCK HINV (dpq_zc x ao HINV HAO)
                    ltac:(unfold Z_BLOCK; lia) eq_refl (proj2 HAO)) as [E1 _].
      pose proof (dinvq_core x (mkZCall [] ao (zstrm_of_cs (ds_strm x))) Z_BLOCK HINV (dpq_zc x ao HINV HAO)
                    ltac:(unfold Z_BLOCK; lia) eq_refl (proj2 HAO)) as C.
      cbv zeta in C. destruct C as (_ & N1 & _).
      change (DeflateState.set_strm x (cstrm_of_call (mkZCall [] ao (zstrm_of_cs (ds_strm x))))) with (dp_x0 x ao)
        in E1, N1.
      change (zlength (zc_input (mkZCall [] ao (zstrm_of_cs (ds_strm x))))) with 0 in N1.
      replace (echarge Z_BLOCK) with 0 in E1 by reflexivity.
      revert E1 N1. generalize (deflate_core (dp_x0 x ao) Z_BLOCK). intros [s1 err]. cbn [fst snd]. intros E1 N1.
      destruct (err =? Z_STREAM_ERROR); cbn [fst]; [lia|].
      destruct (_ || _); cbn [fst]; [lia|].
      rewrite strm_dp_switch, ebud_dp_switch. lia.
    - cbn [fst]. rewrite strm_dp_switch, ebud_dp_switch. lia.
  Qed.
End ParamsE.
