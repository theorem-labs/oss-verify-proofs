(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWRowsG — the write half's rows at GzInst/GzModels' functions (gzio model side, D's write half)

    MWApi's rows and laws at the instance: GzModels' deflate functions under MWInstG's laws, with
    [dsinv := mi_dsinv], [dlive := mi_dlive], [dbud := mi_dbud], [DK = 12], [FK = 5], [HB0 = 23] and [DW = 105] (MWCompTop needs only [3 * (HB0 + DK) <= DW]).  [vsnprintf] and [gfuel] stay
    parameters, as in GzModels, with [2 ^ 62 + 4 <= gfuel].
    - The rows gzputc, gzputs, gzfwrite, gzflush, gzsetparams, gzprintf and gzclose's write arm, as MApiS states
      them.
    - [gm_ob_laws] (MApiS's ob_laws) and [gm_ob_seek2] (OB_SEEK2, for gzseek's write arm).
    - [gm_ob0], [gm_wc], [gm_cap]: the write cap's bounds MHarnessInst.gz_hrun_inst takes (OB0, WC, CAP), at
      [OB = 3 * HB0 = 69] and [WMAX = 105 * KMAX + 45]. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require Import GzSt GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzM Require Import MOwn MHandle MApiS MHarness.
(* the rows' handle invariant takes the instance's inflate state
   invariant [gm_isinv] *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzM Require Import MIsInvInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzMW Require Import MWCompTop MWApi MWInst MWInstG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_MWRowsG () := KReplay.lz_vm "##RGC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit4GzMW5MWApi8gzputc_m!sw`6GzInst8GzModels3GDS!swrI!swa3GzM:MIsInv!t#$gm_isinv!ttp:gm_dblocks!s~ti!s~v;gm_strerror!v#u_init2!s~p<!s~$deflate!u$vreset!w%td_param!x&q8!t#$end!z$u!x#zi_in!x#yi!x#v8!s~$!v~c4GzMW6MW!t%$mi_d!#3zc!sx4live!sxl7mi_dbudK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes4list01I46Stdlib9micromega:ZM!s1';ZArith!v4$00I!srA0K!sr56VarMap1!t8$!v5>0I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!xW?!u'$1!uj<8B!t\&C!xy@CZ!sT$Checker_sound!tB25Logic2eq!x[/!t\3bool00K!sFA!sf3!t$,0!ttA=!tt0C!yk<4fin!}_A1C5!sc&6!{k%6BinInt1Z2le!zNF5!u983and00!#3yd7!#3y$G7gm_HDEF!sxm9gm_HQUIET!zZE5!sIE3!ve<3mul!sC=add!uJrRESET!szm8gm_DINI!syf!#Jl-s!#Jla!sw-:gzfwrite!sym9gzflush!sxm=gzset!#Cj$!s|g!we':gm_HPARAMS!vnnprintf!utm;gzclose_w!uro7gm_DEND".
Local Open Scope Z_scope.

(** MApiS's laws of [obound] / [wcost] at the instance's numbers. *)
Theorem gm_ob_seek2 : forall (g : gzst gptr GDS GIS) k j,
  0 <= k -> 0 <= j <= k + (if g_seek g =? 0 then 0 else g_skip g) ->
  MWCompTop.obound mi_dbud 23 105 (set_skip j (set_seek 1 g))
  <= MWCompTop.obound mi_dbud 23 105 g + MWCompTop.wcost 5 23 105 k.
Proof. exact (ob_seek2 O mi_dbud 12 ltac:(lia) 5 ltac:(lia) 23 105 ltac:(lia) ltac:(lia)). Qed.

(** A handle with nothing allocated, pending or scheduled may still write [3 * HB0] bytes, and zlib 1.4's pending
    reset's reserve ([rbud], 3 * HB0) on top: 138. *)
Theorem gm_ob0 : forall g : gzst gptr GDS GIS, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 ->
  MWCompTop.obound mi_dbud 23 105 g <= 138.
Proof.
  intros g Hs Ha Hse. unfold MWCompTop.obound, MWCompTop.rbud, skp. rewrite Hs, Ha, Hse. change (0 =? 0) with true.
  cbv iota.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia.
Qed.

(** wcost carries a Z_FINISH's reserve, 3 * HB0 = 69, so WMAX = 105 * KMAX + 114. *)
Theorem gm_wc : forall k, 0 <= k <= KMAX -> MWCompTop.wcost 5 23 105 k <= 105 * KMAX + 114.
Proof. intros k Hk. unfold MWCompTop.wcost. lia. Qed.

Theorem gm_cap : 138 + 3 * (105 * KMAX + 114) < WFILE_MAX.
Proof. vm_compute. reflexivity. Qed.

Section RowsG.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.

Local Ltac rows_g := first [ exact gm_HDEF | exact gm_HQUIET | exact gm_HRESET | exact gm_DINIT | exact gm_DEND
                           | exact gm_HPARAMS | exact GFUEL | lia ].

Theorem gm_ob_laws : @ob_laws GDS GIS (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105).
Proof. exact (ob_laws_inst gfuel mi_dbud 12 ltac:(lia) 5 ltac:(lia) GFUEL 23 105 ltac:(lia) ltac:(lia)). Qed.

Theorem gm_gzputc : gzputc_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z_chk (kr_t_MWRowsG ()) [] "##5Ep%1p'2g0000p,4CE__g001Ag002Rg003cg0058g006Pg007hp,9vsnprintfg009A!s\&O1g00:Yg00<3g00=Kg00>d!sC/@:!s4/AR!s4/Blg00DD!s9+p,5gfuelg00EZg00Flg00H>g00IOS10g00ImS11Q11g00JRS12g00K7S13O1O1S14!s,%5g00K\S16g00L<S17!t;$LhS18Q!s3&MHS19g00MfS1:!s8$NDS1;Q!s3'bS1<g00OFS1=!s;'P1S1>g00PPS1?Q1?g00Q0S1@g00QPS1AQ1:g00R;S1BQ1:Q10Q!tf$2g00R^S1CQ!s>&5O2S1DO4g00SES1EO7g00SeQ!t8&Q1@O2S1Fg00TGf0f2g00U9g00USS1Gg00V3S1H!s}$VSQ!s8%mf0f2O2Q1HO3dg00WY!t[%X8S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00XVS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+Y2!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+YVQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00Z1g00[Cp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00\W!wf-!uc%!y#&S!zm$]:!s@$RQ1DO3O3!u$-QO2!t}Eg00]]Q1Sg00^:Q1P!zN$O2!sd$!wR-^Wg00_k!#3['ORo").
Qed.

Theorem gm_gzputs : gzputs_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00a>p,4CE__g001Ag002Rg003cg0058g006Pg007hp,9vsnprintfg009A!s\&O1g00:Yg00<3g00=Kg00>d!sC/@:!s4/AR!s4/Blg00DD!s9+p,5gfuelg00EZg00Flg00H>g00IOS10g00ImS11Q11g00JRS12g00K7S13O1O1S14!s,%5g00K\S16g00L<S17!t;$LhS18Q!s3&MHS19g00MfS1:!s8$NDS1;Q!s3'bS1<g00OFS1=!s;'P1S1>g00PPS1?Q1?g00Q0S1@g00QPS1AQ1:g00R;S1BQ1:Q10Q!tf$2g00R^S1CQ!s>&5O2S1DO4g00SES1EO7g00SeQ!t8&Q1@O2S1Fg00TGf0f2g00U9g00USS1Gg00V3S1H!s}$VSQ!s8%mf0f2O2Q1HO3dg00WY!t[%X8S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00XVS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+Y2!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+YVQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00Z1g00[Cp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00\W!wf-!uc%!y#&S!zm$]:!s@$RQ1DO3O3!u$-QO2!t}Eg00]]Q1Sg00^:Q1P!zN$O2!sd$!wR-^Wg00_k!#3['ORo").
Qed.

Theorem gm_gzfwrite : gzfwrite_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00bOp,4CE__g001Ag002Rg003cg0058g006Pg007hp,9vsnprintfg009A!s\&O1g00:Yg00<3g00=Kg00>d!sC/@:!s4/AR!s4/Blg00DD!s9+p,5gfuelg00EZg00Flg00H>g00IOS10g00ImS11Q11g00JRS12g00K7S13O1O1S14!s,%5g00K\S16g00L<S17!t;$LhS18Q!s3&MHS19g00MfS1:!s8$NDS1;Q!s3'bS1<g00OFS1=!s;'P1S1>g00PPS1?Q1?g00Q0S1@g00QPS1AQ1:g00R;S1BQ1:Q10Q!tf$2g00R^S1CQ!s>&5O2S1DO4g00SES1EO7g00SeQ!t8&Q1@O2S1Fg00TGf0f2g00U9g00USS1Gg00V3S1H!s}$VSQ!s8%mf0f2O2Q1HO3dg00WY!t[%X8S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00XVS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+Y2!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+YVQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00Z1g00[Cp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00\W!wf-!uc%!y#&S!zm$]:!s@$RQ1DO3O3!u$-QO2!t}Eg00]]Q1Sg00^:Q1P!zN$O2!sd$!wR-^Wg00_k!#3['ORo").
Qed.

Theorem gm_gzflush : gzflush_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00cbp,4CE__g001Ag002Rg003cg0058g006Pg007hp,9vsnprintfg009A!s\&O1g00:Yg00<3g00=Kg00>d!sC/@:!s4/AR!s4/Blg00DD!s9+p,5gfuelg00EZg00Flg00H>g00IOS10g00ImS11Q11g00JRS12g00K7S13O1O1S14!s,%5g00K\S16g00L<S17!t;$LhS18Q!s3&MHS19g00MfS1:!s8$NDS1;Q!s3'bS1<g00OFS1=!s;'P1S1>g00PPS1?Q1?g00Q0S1@g00QPS1AQ1:g00R;S1BQ1:Q10Q!tf$2g00R^S1CQ!s>&5O2S1DO4g00SES1EO7g00SeQ!t8&Q1@O2S1Fg00TGf0f2g00U9g00USS1Gg00V3S1H!s}$VSQ!s8%mf0f2O2Q1HO3dg00WY!t[%X8S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00XVS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+Y2!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+YVQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00Z1g00[Cp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00\W!wf-!uc%!y#&S!zm$]:!s@$RQ1DO3O3!u$-QO2!t}Eg00]]Q1Sg00^:Q1P!zN$O2!sd$!wR-^Wg00_k!#3['ORo").
Qed.

Theorem gm_gzsetparams : gzsetparams_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Jp%1p'2g00e4p,4CE__g001Ag002Rg003cg0058g006Pg007hp,9vsnprintfg009A!s\&O1g00:Yg00<3g00=Kg00>d!sC/@:!s4/AR!s4/Blg00DD!s9+p,5gfuelg00EZg00Flg00H>g00IOS10g00ImS11Q11g00JRS12g00K7S13O1O1S14!s,%5g00K\S16g00L<S17!t;$LhS18Q!s3&MHS19g00MfS1:!s8$NDS1;Q!s3'bS1<g00OFS1=!s;'P1S1>g00PPS1?Q1?g00Q0S1@g00QPS1AQ1:g00R;S1BQ1:Q10Q!tf$2g00R^S1CQ!s>&5O2S1DO4g00SES1EO7g00SeQ!t8&Q1@O2S1Fg00TGf0f2g00U9g00USS1Gg00V3S1H!s}$VSQ!s8%mf0f2O2Q1HO3dg00WY!t[%X8S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00XVS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+Y2!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+YVQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00Z1g00[Cp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00\W!wf-!uc%!y#&S!zm$]:!s@$RQ1DO3O3!u$-QO2!t}Eg00]]Q1Sg00^:Q1P!zN$O2!sd$!wR-^Wg00_k!#3n-fJOSo").
Qed.

Theorem gm_gzprintf : gzprintf_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00g_p,4CE__g001Ag002Rg003cg0058g006Pg007hp,9vsnprintfg009A!s\&O1g00:Yg00<3g00=Kg00>d!sC/@:!s4/AR!s4/Blg00DD!s9+p,5gfuelg00EZg00Flg00H>g00IOS10g00ImS11Q11g00JRS12g00K7S13O1O1S14!s,%5g00K\S16g00L<S17!t;$LhS18Q!s3&MHS19g00MfS1:!s8$NDS1;Q!s3'bS1<g00OFS1=!s;'P1S1>g00PPS1?Q1?g00Q0S1@g00QPS1AQ1:g00R;S1BQ1:Q10Q!tf$2g00R^S1CQ!s>&5O2S1DO4g00SES1EO7g00SeQ!t8&Q1@O2S1Fg00TGf0f2g00U9g00USS1Gg00V3S1H!s}$VSQ!s8%mf0f2O2Q1HO3dg00WY!t[%X8S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00XVS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+Y2!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+YVQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00Z1g00[Cp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00\W!wf-!uc%!y#&S!zm$]:!s@$RQ1DO3O3!u$-QO2!t}Eg00]]Q1Sg00^:Q1P!zN$O2!sd$!wR-^Wg00_k!#3['ORo").
Qed.

Theorem gm_gzclose_w : gzclose_w_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Sp%1p'2g00i2p,4CE__g001Ag002Rg003cg0058g006Pg007hp,9vsnprintfg009A!s\&O1g00:Yg00<3g00=Kg00>d!sC/@:!s4/AR!s4/Blg00DD!s9+p,5gfuelg00EZg00Flg00H>g00IOS10g00ImS11Q11g00JRS12g00K7S13O1O1S14!s,%5g00K\S16g00L<S17!t;$LhS18Q!s3&MHS19g00MfS1:!s8$NDS1;Q!s3'bS1<g00OFS1=!s;'P1S1>g00PPS1?Q1?g00Q0S1@g00QPS1AQ1:g00R;S1BQ1:Q10Q!tf$2g00R^S1CQ!s>&5O2S1DO4g00SES1EO7g00SeQ!t8&Q1@O2S1Fg00TGf0f2g00U9g00USS1Gg00V3S1H!s}$VSQ!s8%mf0f2O2Q1HO3dg00WY!t[%X8S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00XVS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+Y2!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+YVQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00Z1g00[Cp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00\W!wf-!uc%!y#&S!zm$]:!s@$RQ1DO3O3!u$-QO2!t}Eg00]]Q1Sg00^:Q1P!zN$O2!sd$!wR-^Wg00_k!#3n-jF!s4+OSo").
Qed.

End RowsG.
