(* SPDX-License-Identifier: MIT *)
(* GzMW/MWRowsG.v at the LIGHT inflate instance
   (PlainE0/GzInst/GzModelsL, PlainE0/GzM/MIsInvInstL). Only Require lines differ from the shared text. *)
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MApiS MHarness.
(* the rows' handle invariant takes the instance's inflate state
   invariant [gm_isinv] *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MIsInvInstL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzMW Require Import MWCompTop MWApi MWInst MWInstG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MWRowsG () := KReplay.lz_vm "##WLC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzMW5MWApi8gzputc_mC:!t%h7PlainE06GzInst9GzModelsL3GDS!t2~!t2&I!t2s3GzM;MIsInvInstL8gm_isinv!uB~!uB$:gm_dblocks!t9~!t9+i!t9~!t9-;gm_strerror!v`~!v`,_init2!t9~!t9$<!t9$deflate!uN~!uN-reset!wu~!wu+d_param!y1~!y1%8!t:$end!{U~!{U,!y-~!y-2i_in!y-~!y-1i!y-~!y--8!t9$end!#:/n6MWInst8mi_dsinv!t&{live!t&v7mi_dbudK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes4list01I46Stdlib9micromega:ZM!s1';ZArith!v>$00I!srA0K!sr56VarMap1!t8$!v5>0I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!xW?!u'$1!uj<8B!t\&C!xy@CZ!sT$Checker_sound!tB25Logic2eq!x[/!t\3bool00K!sFA!sf3!t$,0!ttA=!tt0C!yk<4fin!}_A1C5!sc&6!{k%6BinInt1Z2le!zNF5!u983and00!#4'n7!#4'$G7gm_HDEF!t&w9gm_HQUIET!znE5!sIE3!vy<3mul!sC=add!uT|RESET!t+w8gm_DINIT!#Nyzs_m!t%u:gzfwrite!t'w9gzflush!t&w=gzset!#F/$!t-q!x?':gm_HPARAMS!w>xprintf!v:w;gzclose_w!v8y7gm_DEND".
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
Proof. ltac2:(KReplay.run1z_chk (kr_t_MWRowsG ()) [] "##5Ep%1p'2g0000p,4CE__g001Kg002og004Sg006;g007fg009Qp,9vsnprintfg00;=!s\&O1g00<hg00>Ug00@@g00Al!sC/CU!s4/E@!s4/Fmg00HX!s9+p,5gfuelg00JAg00K]g00M9g00NTS10g00O2S11Q11g00OWS12g00P<S13O1O1S14!s,%5g00PaS16g00QAS17!t;$QmS18Q!s3&RMS19g00RkS1:!s8$SIS1;Q!s3'gS1<g00TKS1=!s;'U6S1>g00UUS1?Q1?g00V5S1@g00VUS1AQ1:g00W@S1BQ1:Q10Q!tf$2g00WcS1CQ!s>&5O2S1DO4g00XJS1EO7g00XjQ!t8&Q1@O2S1Fg00YLf0f2g00Z>g00ZXS1Gg00[8S1H!s}$[XQ!s8$\2f0f2O2Q1HO3dg00\^!t[%]=S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00][S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+^7!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+^[Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00_6g00`Rp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00b0!wf-!uc%!y#&S!zm$bS!s@$RQ1DO3O3!u$-QO2!t}Eg00c6Q1Sg00cSQ1P!zN$O2!sd$!wR-d0g00eN!#3['ORo").
Qed.

Theorem gm_gzputs : gzputs_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00fkp,4CE__g001Kg002og004Sg006;g007fg009Qp,9vsnprintfg00;=!s\&O1g00<hg00>Ug00@@g00Al!sC/CU!s4/E@!s4/Fmg00HX!s9+p,5gfuelg00JAg00K]g00M9g00NTS10g00O2S11Q11g00OWS12g00P<S13O1O1S14!s,%5g00PaS16g00QAS17!t;$QmS18Q!s3&RMS19g00RkS1:!s8$SIS1;Q!s3'gS1<g00TKS1=!s;'U6S1>g00UUS1?Q1?g00V5S1@g00VUS1AQ1:g00W@S1BQ1:Q10Q!tf$2g00WcS1CQ!s>&5O2S1DO4g00XJS1EO7g00XjQ!t8&Q1@O2S1Fg00YLf0f2g00Z>g00ZXS1Gg00[8S1H!s}$[XQ!s8$\2f0f2O2Q1HO3dg00\^!t[%]=S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00][S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+^7!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+^[Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00_6g00`Rp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00b0!wf-!uc%!y#&S!zm$bS!s@$RQ1DO3O3!u$-QO2!t}Eg00c6Q1Sg00cSQ1P!zN$O2!sd$!wR-d0g00eN!#3['ORo").
Qed.

Theorem gm_gzfwrite : gzfwrite_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00hFp,4CE__g001Kg002og004Sg006;g007fg009Qp,9vsnprintfg00;=!s\&O1g00<hg00>Ug00@@g00Al!sC/CU!s4/E@!s4/Fmg00HX!s9+p,5gfuelg00JAg00K]g00M9g00NTS10g00O2S11Q11g00OWS12g00P<S13O1O1S14!s,%5g00PaS16g00QAS17!t;$QmS18Q!s3&RMS19g00RkS1:!s8$SIS1;Q!s3'gS1<g00TKS1=!s;'U6S1>g00UUS1?Q1?g00V5S1@g00VUS1AQ1:g00W@S1BQ1:Q10Q!tf$2g00WcS1CQ!s>&5O2S1DO4g00XJS1EO7g00XjQ!t8&Q1@O2S1Fg00YLf0f2g00Z>g00ZXS1Gg00[8S1H!s}$[XQ!s8$\2f0f2O2Q1HO3dg00\^!t[%]=S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00][S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+^7!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+^[Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00_6g00`Rp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00b0!wf-!uc%!y#&S!zm$bS!s@$RQ1DO3O3!u$-QO2!t}Eg00c6Q1Sg00cSQ1P!zN$O2!sd$!wR-d0g00eN!#3['ORo").
Qed.

Theorem gm_gzflush : gzflush_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00icp,4CE__g001Kg002og004Sg006;g007fg009Qp,9vsnprintfg00;=!s\&O1g00<hg00>Ug00@@g00Al!sC/CU!s4/E@!s4/Fmg00HX!s9+p,5gfuelg00JAg00K]g00M9g00NTS10g00O2S11Q11g00OWS12g00P<S13O1O1S14!s,%5g00PaS16g00QAS17!t;$QmS18Q!s3&RMS19g00RkS1:!s8$SIS1;Q!s3'gS1<g00TKS1=!s;'U6S1>g00UUS1?Q1?g00V5S1@g00VUS1AQ1:g00W@S1BQ1:Q10Q!tf$2g00WcS1CQ!s>&5O2S1DO4g00XJS1EO7g00XjQ!t8&Q1@O2S1Fg00YLf0f2g00Z>g00ZXS1Gg00[8S1H!s}$[XQ!s8$\2f0f2O2Q1HO3dg00\^!t[%]=S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00][S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+^7!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+^[Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00_6g00`Rp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00b0!wf-!uc%!y#&S!zm$bS!s@$RQ1DO3O3!u$-QO2!t}Eg00c6Q1Sg00cSQ1P!zN$O2!sd$!wR-d0g00eN!#3['ORo").
Qed.

Theorem gm_gzsetparams : gzsetparams_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Jp%1p'2g00k?p,4CE__g001Kg002og004Sg006;g007fg009Qp,9vsnprintfg00;=!s\&O1g00<hg00>Ug00@@g00Al!sC/CU!s4/E@!s4/Fmg00HX!s9+p,5gfuelg00JAg00K]g00M9g00NTS10g00O2S11Q11g00OWS12g00P<S13O1O1S14!s,%5g00PaS16g00QAS17!t;$QmS18Q!s3&RMS19g00RkS1:!s8$SIS1;Q!s3'gS1<g00TKS1=!s;'U6S1>g00UUS1?Q1?g00V5S1@g00VUS1AQ1:g00W@S1BQ1:Q10Q!tf$2g00WcS1CQ!s>&5O2S1DO4g00XJS1EO7g00XjQ!t8&Q1@O2S1Fg00YLf0f2g00Z>g00ZXS1Gg00[8S1H!s}$[XQ!s8$\2f0f2O2Q1HO3dg00\^!t[%]=S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00][S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+^7!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+^[Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00_6g00`Rp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00b0!wf-!uc%!y#&S!zm$bS!s@$RQ1DO3O3!u$-QO2!t}Eg00c6Q1Sg00cSQ1P!zN$O2!sd$!wR-d0g00eN!#3n-l_OSo").
Qed.

Theorem gm_gzprintf : gzprintf_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00n>p,4CE__g001Kg002og004Sg006;g007fg009Qp,9vsnprintfg00;=!s\&O1g00<hg00>Ug00@@g00Al!sC/CU!s4/E@!s4/Fmg00HX!s9+p,5gfuelg00JAg00K]g00M9g00NTS10g00O2S11Q11g00OWS12g00P<S13O1O1S14!s,%5g00PaS16g00QAS17!t;$QmS18Q!s3&RMS19g00RkS1:!s8$SIS1;Q!s3'gS1<g00TKS1=!s;'U6S1>g00UUS1?Q1?g00V5S1@g00VUS1AQ1:g00W@S1BQ1:Q10Q!tf$2g00WcS1CQ!s>&5O2S1DO4g00XJS1EO7g00XjQ!t8&Q1@O2S1Fg00YLf0f2g00Z>g00ZXS1Gg00[8S1H!s}$[XQ!s8$\2f0f2O2Q1HO3dg00\^!t[%]=S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00][S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+^7!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+^[Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00_6g00`Rp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00b0!wf-!uc%!y#&S!zm$bS!s@$RQ1DO3O3!u$-QO2!t}Eg00c6Q1Sg00cSQ1P!zN$O2!sd$!wR-d0g00eN!#3['ORo").
Qed.

Theorem gm_gzclose_w : gzclose_w_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Sp%1p'2g00o[p,4CE__g001Kg002og004Sg006;g007fg009Qp,9vsnprintfg00;=!s\&O1g00<hg00>Ug00@@g00Al!sC/CU!s4/E@!s4/Fmg00HX!s9+p,5gfuelg00JAg00K]g00M9g00NTS10g00O2S11Q11g00OWS12g00P<S13O1O1S14!s,%5g00PaS16g00QAS17!t;$QmS18Q!s3&RMS19g00RkS1:!s8$SIS1;Q!s3'gS1<g00TKS1=!s;'U6S1>g00UUS1?Q1?g00V5S1@g00VUS1AQ1:g00W@S1BQ1:Q10Q!tf$2g00WcS1CQ!s>&5O2S1DO4g00XJS1EO7g00XjQ!t8&Q1@O2S1Fg00YLf0f2g00Z>g00ZXS1Gg00[8S1H!s}$[XQ!s8$\2f0f2O2Q1HO3dg00\^!t[%]=S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00][S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+^7!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+^[Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00_6g00`Rp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00b0!wf-!uc%!y#&S!zm$bS!s@$RQ1DO3O3!u$-QO2!t}Eg00c6Q1Sg00cSQ1P!zN$O2!sd$!wR-d0g00eN!#3n,119!s4+OSo").
Qed.

End RowsG.
