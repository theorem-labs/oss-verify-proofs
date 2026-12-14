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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MApiS MHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MIsInvInstL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWCompTop MWApi MWInst MWInstG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MWRowsG () := KReplay.lz_vm "##Y7C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4GzMW5MWApi8gzputc_mC:!t-m7PlainE06GzInst9GzModelsL3GDS!t7~!t7/I!t7x3GzM;MIsInvInstL8gm_isinv!uL~!uL,:gm_dblocks!t>~!t>1i!t>~!t>3;gm_strerror!vo~!vo2_init2!t>~!t>,<!t>$deflate!uX~!uX3reset!x1~!x11d_param!yJ~!yJ-8!t?$end!{x~!{x2!yG~!yG7i_in!yG~!yG6i!yG~!yG38!t>$end!#;#s6MWInst8mi_dsinv!t/~_dlive!t/{7mi_dbudK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes4list01I46Stdlib9micromega:ZM!s1';ZArith!vC$00I!srA0K!sr56VarMap1!t8$!v5>0I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!xW?!u'$1!uj<8B!t\&C!xy@CZ!sT$Checker_sound!tB25Logic2eq!x[/!t\3bool00K!sFA!sf3!t$,0!ttA=!tt0C!yk<4fin!}_A1C5!sc&6!{k%6BinInt1Z2le!zNF5!u983and00!#40s7!#40$G7gm_HDEF!t/|9gm_HQUIET!zxE5!sIE3!w'<3mul!sC=add!uY~m_HRESET!t1|8gm_DINIT!#P<~ts_m!t-z:gzfwrite!t0|9gzflush!t/|=gzset!#G#$!t3v!xX':gm_HPARAMS!wR}printf!vI|;gzclose_w!vG~7gm_DEND".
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
Proof. ltac2:(KReplay.run1z_chk (kr_t_MWRowsG ()) [] "##5Ep%1p'2g0000p,4CE__g001Pg0039g004bg006Og008?g009op,9vsnprintfg00;`!s\&O1g00=Pg00?Bg00A2g00Bc!sC/DQ!s4/FA!s4/H3g00I!sU,p,5gfuelg00KQg00M2g00NSg00P3S10g00PQS11Q11g00Q6S12g00Q[S13O1O1S14!s,%5g00R@S16g00R`S17!t;$SLS18Q!s3'lS19g00TJS1:!s8$ThS1;Q!s3&UFS1<g00UjS1=!s;'VUS1>g00W4S1?Q1?g00WTS1@g00X4S1AQ1:g00X_S1BQ1:Q10Q!tf$2g00YBS1CQ!s>&5O2S1DO4g00YiS1EO7g00ZIQ!t8&Q1@O2S1Fg00Zkf0f2g00[]g00\7S1Gg00\WS1H!s}$]7Q!s8$]Qf0f2O2Q1HO3dg00^=!t[%^\S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00_:S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+_V!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+`:Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00`Ug00b6p,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00cY!wf-!uc%!y#&S!zm$d<!s@$RQ1DO3O3!u$-QO2!t}Eg00d_Q1Sg00e<Q1P!zN$O2!sd$!wR-eYg00g<!#3['ORo").
Qed.

Theorem gm_gzputs : gzputs_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00h^p,4CE__g001Pg0039g004bg006Og008?g009op,9vsnprintfg00;`!s\&O1g00=Pg00?Bg00A2g00Bc!sC/DQ!s4/FA!s4/H3g00I!sU,p,5gfuelg00KQg00M2g00NSg00P3S10g00PQS11Q11g00Q6S12g00Q[S13O1O1S14!s,%5g00R@S16g00R`S17!t;$SLS18Q!s3'lS19g00TJS1:!s8$ThS1;Q!s3&UFS1<g00UjS1=!s;'VUS1>g00W4S1?Q1?g00WTS1@g00X4S1AQ1:g00X_S1BQ1:Q10Q!tf$2g00YBS1CQ!s>&5O2S1DO4g00YiS1EO7g00ZIQ!t8&Q1@O2S1Fg00Zkf0f2g00[]g00\7S1Gg00\WS1H!s}$]7Q!s8$]Qf0f2O2Q1HO3dg00^=!t[%^\S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00_:S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+_V!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+`:Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00`Ug00b6p,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00cY!wf-!uc%!y#&S!zm$d<!s@$RQ1DO3O3!u$-QO2!t}Eg00d_Q1Sg00e<Q1P!zN$O2!sd$!wR-eYg00g<!#3['ORo").
Qed.

Theorem gm_gzfwrite : gzfwrite_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00j>p,4CE__g001Pg0039g004bg006Og008?g009op,9vsnprintfg00;`!s\&O1g00=Pg00?Bg00A2g00Bc!sC/DQ!s4/FA!s4/H3g00I!sU,p,5gfuelg00KQg00M2g00NSg00P3S10g00PQS11Q11g00Q6S12g00Q[S13O1O1S14!s,%5g00R@S16g00R`S17!t;$SLS18Q!s3'lS19g00TJS1:!s8$ThS1;Q!s3&UFS1<g00UjS1=!s;'VUS1>g00W4S1?Q1?g00WTS1@g00X4S1AQ1:g00X_S1BQ1:Q10Q!tf$2g00YBS1CQ!s>&5O2S1DO4g00YiS1EO7g00ZIQ!t8&Q1@O2S1Fg00Zkf0f2g00[]g00\7S1Gg00\WS1H!s}$]7Q!s8$]Qf0f2O2Q1HO3dg00^=!t[%^\S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00_:S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+_V!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+`:Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00`Ug00b6p,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00cY!wf-!uc%!y#&S!zm$d<!s@$RQ1DO3O3!u$-QO2!t}Eg00d_Q1Sg00e<Q1P!zN$O2!sd$!wR-eYg00g<!#3['ORo").
Qed.

Theorem gm_gzflush : gzflush_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00k`p,4CE__g001Pg0039g004bg006Og008?g009op,9vsnprintfg00;!s\'O1g00=Pg00?Bg00A2g00Bc!sC/DQ!s4/FA!s4/H3g00I!sU,p,5gfuelg00KQg00M2g00NSg00P3S10g00PQS11Q11g00Q6S12g00Q[S13O1O1S14!s,%5g00R@S16g00R`S17!t;$SLS18Q!s3'lS19g00TJS1:!s8$ThS1;Q!s3&UFS1<g00UjS1=!s;'VUS1>g00W4S1?Q1?g00WTS1@g00X4S1AQ1:g00X_S1BQ1:Q10Q!tf$2g00YBS1CQ!s>&5O2S1DO4g00YiS1EO7g00ZIQ!t8&Q1@O2S1Fg00Zkf0f2g00[]g00\7S1Gg00\WS1H!s}$]7Q!s8$]Qf0f2O2Q1HO3dg00^=!t[%^\S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00_:S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+_V!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+`:Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00`Ug00b6p,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00cY!wf-!uc%!y#&S!zm$d<!s@$RQ1DO3O3!u$-QO2!t}Eg00d_Q1Sg00e<Q1P!zN$O2!sd$!wR-eYg00g<!#3['ORo").
Qed.

Theorem gm_gzsetparams : gzsetparams_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Jp%1p'2g00mAp,4CE__g001Pg0039g004bg006Og008?g009op,9vsnprintfg00;`!s\&O1g00=Pg00?Bg00A2g00Bc!sC/DQ!s4/FA!s4/H3g00I!sU,p,5gfuelg00KQg00M2g00NSg00P3S10g00PQS11Q11g00Q6S12g00Q[S13O1O1S14!s,%5g00R@S16g00R`S17!t;$SLS18Q!s3'lS19g00TJS1:!s8$ThS1;Q!s3&UFS1<g00UjS1=!s;'VUS1>g00W4S1?Q1?g00WTS1@g00X4S1AQ1:g00X_S1BQ1:Q10Q!tf$2g00YBS1CQ!s>&5O2S1DO4g00YiS1EO7g00ZIQ!t8&Q1@O2S1Fg00Zkf0f2g00[]g00\7S1Gg00\WS1H!s}$]7Q!s8$]Qf0f2O2Q1HO3dg00^=!t[%^\S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00_:S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+_V!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+`:Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00`Ug00b6p,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00cY!wf-!uc%!y#&S!zm$d<!s@$RQ1DO3O3!u$-QO2!t}Eg00d_Q1Sg00e<Q1P!zN$O2!sd$!wR-eYg00g<!#3n-nfOSo").
Qed.

Theorem gm_gzprintf : gzprintf_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g010Jp,4CE__g001Pg0039g004bg006Og008?g009op,9vsnprintfg00;`!s\&O1g00=Pg00?Bg00A2g00Bc!sC/DQ!s4/FA!s4/H3g00I!sU,p,5gfuelg00KQg00M2g00NSg00P3S10g00PQS11Q11g00Q6S12g00Q[S13O1O1S14!s,%5g00R@S16g00R`S17!t;$SLS18Q!s3'lS19g00TJS1:!s8$ThS1;Q!s3&UFS1<g00UjS1=!s;'VUS1>g00W4S1?Q1?g00WTS1@g00X4S1AQ1:g00X_S1BQ1:Q10Q!tf$2g00YBS1CQ!s>&5O2S1DO4g00YiS1EO7g00ZIQ!t8&Q1@O2S1Fg00Zkf0f2g00[]g00\7S1Gg00\WS1H!s}$]7Q!s8$]Qf0f2O2Q1HO3dg00^=!t[%^\S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00_:S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+_V!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+`:Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00`Ug00b6p,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00cY!wf-!uc%!y#&S!zm$d<!s@$RQ1DO3O3!u$-QO2!t}Eg00d_Q1Sg00e<Q1P!zN$O2!sd$!wR-eYg00g<!#3['ORo").
Qed.

Theorem gm_gzclose_w : gzclose_w_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Sp%1p'2g011lp,4CE__g001Pg0039g004bg006Og008?g009op,9vsnprintfg00;`!s\&O1g00=Pg00?Bg00A2g00Bc!sC/DQ!s4/FA!s4/H3g00I!sU,p,5gfuelg00KQg00M2g00NSg00P3S10g00PQS11Q11g00Q6S12g00Q[S13O1O1S14!s,%5g00R@S16g00R`S17!t;$SLS18Q!s3'lS19g00TJS1:!s8$ThS1;Q!s3&UFS1<g00UjS1=!s;'VUS1>g00W4S1?Q1?g00WTS1@g00X4S1AQ1:g00X_S1BQ1:Q10Q!tf$2g00YBS1CQ!s>&5O2S1DO4g00YiS1EO7g00ZIQ!t8&Q1@O2S1Fg00Zkf0f2g00[]g00\7S1Gg00\WS1H!s}$]7Q!s8$]Qf0f2O2Q1HO3dg00^=!t[%^\S1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00_:S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+_V!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+`:Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00`Ug00b6p,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00cY!wf-!uc%!y#&S!zm$d<!s@$RQ1DO3O3!u$-QO2!t}Eg00d_Q1Sg00e<Q1P!zN$O2!sd$!wR-eYg00g<!#3n,13O!s4+OSo").
Qed.

End RowsG.
