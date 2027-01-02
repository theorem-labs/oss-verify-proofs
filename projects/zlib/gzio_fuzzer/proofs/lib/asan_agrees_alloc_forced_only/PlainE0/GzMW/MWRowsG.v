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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MApiS MHarness.
(* the rows' handle invariant takes the instance's inflate state
   invariant [gm_isinv] *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzM Require Import MIsInvInstL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzMW Require Import MWCompTop MWApi MWInst MWInstG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MWRowsG () := KReplay.lz_vm "##W,C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4GzMW5MWApi8gzputc_mC:!t$g7PlainE06GzInst9GzModelsL3GDS!t1~!t1%I!t1r3GzM;MIsInvInstL8gm_isinv!u@~elsL:gm_dblocks!t8~!t8'i!t8~!t8,;gm_strerror!v]~!v]+_init2!t8~elsL<!t8$deflate!uL~!uL,reset!wq~!wq'd_param!y+~!y+$8!t9$end!{N~!{N+!y%~!y%1i_in!y%~!y%0i!y%~!y%,8!t8$end!#9wm6MWInst8mi_dsinv!t%zlive!t%u7mi_dbudK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes4list01I46Stdlib9micromega:ZM!s1';ZArith!v=$00I!srA0K!sr56VarMap1!t8$!v5>0I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!xW?!u'$1!uj<8B!t\&C!xy@CZ!sT$Checker_sound!tB25Logic2eq!x[/!t\3bool00K!sFA!sf3!t$,0!ttA=!tt0C!yk<4fin!}_A1C5!sc&6!{k%6BinInt1Z2le!zNF5!u983and00!#4&m7!#4&$G7gm_HDEF!t%v9gm_HQUIET!zlE5!sIE3!vw<3mul!sC=add!uS{RESET!t'v8gm_DINIT!#Nbys_m!t$t:gzfwrite!t&v9gzflush!t%v=gzset!#Ew$!t,p!x:':gm_HPARAMS!w:wprintf!v7v;gzclose_w!v5x7gm_DEND".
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
Proof. ltac2:(KReplay.run1z_chk (kr_t_MWRowsG ()) [] "##5Ep%1p'2g0000p,4CE__g001Jg002mg004Pg0067g007ag009Kp,9vsnprintfg00;6!s\&O1g00<`g00>Lg00@6g00Aa!sC/CI!s4/E3!s4/F_g00H!sG,p,5gfuelg00J1g00KLg00Lgg00NAS10g00N_S11Q11g00ODS12g00OiS13O1O1S14!s,%5g00PNS16g00PnS17!t;$QZS18Q!s3&R:S19g00RXS1:!s8$S6S1;Q!s3'TS1<g00T8S1=!s;'TcS1>g00UBS1?Q1?g00UbS1@g00VBS1AQ1:g00VmS1BQ1:Q10Q!tf$2g00WPS1CQ!s>&5O2S1DO4g00X7S1EO7g00XWQ!t8&Q1@O2S1Fg00Y9f0f2g00Ykg00ZES1Gg00ZeS1H!s}$[EQ!s8$[_f0f2O2Q1HO3dg00\K!t[%\jS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00]HS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+]d!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+^HQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00^cg00`>p,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00a[!wf-!uc%!y#&S!zm$b>!s@$RQ1DO3O3!u$-QO2!t}Eg00baQ1Sg00c>Q1P!zN$O2!sd$!wR-c[g00e8!#3['ORo").
Qed.

Theorem gm_gzputs : gzputs_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00fTp,4CE__g001Jg002mg004Pg0067g007ag009Kp,9vsnprintfg00;6!s\&O1g00<`g00>Lg00@6g00Aa!sC/CI!s4/E3!s4/F_g00H!sG,p,5gfuelg00J1g00KLg00Lgg00NAS10g00N_S11Q11g00ODS12g00OiS13O1O1S14!s,%5g00PNS16g00PnS17!t;$QZS18Q!s3&R:S19g00RXS1:!s8$S6S1;Q!s3'TS1<g00T8S1=!s;'TcS1>g00UBS1?Q1?g00UbS1@g00VBS1AQ1:g00VmS1BQ1:Q10Q!tf$2g00WPS1CQ!s>&5O2S1DO4g00X7S1EO7g00XWQ!t8&Q1@O2S1Fg00Y9f0f2g00Ykg00ZES1Gg00ZeS1H!s}$[EQ!s8$[_f0f2O2Q1HO3dg00\K!t[%\jS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00]HS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+]d!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+^HQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00^cg00`>p,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00a[!wf-!uc%!y#&S!zm$b>!s@$RQ1DO3O3!u$-QO2!t}Eg00baQ1Sg00c>Q1P!zN$O2!sd$!wR-c[g00e8!#3['ORo").
Qed.

Theorem gm_gzfwrite : gzfwrite_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00gnp,4CE__g001Jg002mg004Pg0067g007ag009Kp,9vsnprintfg00;6!s\&O1g00<`g00>Lg00@6g00Aa!sC/CI!s4/E3!s4/F_g00H!sG,p,5gfuelg00J1g00KLg00Lgg00NAS10g00N_S11Q11g00ODS12g00OiS13O1O1S14!s,%5g00PNS16g00PnS17!t;$QZS18Q!s3&R:S19g00RXS1:!s8$S6S1;Q!s3'TS1<g00T8S1=!s;'TcS1>g00UBS1?Q1?g00UbS1@g00VBS1AQ1:g00VmS1BQ1:Q10Q!tf$2g00WPS1CQ!s>&5O2S1DO4g00X7S1EO7g00XWQ!t8&Q1@O2S1Fg00Y9f0f2g00Ykg00ZES1Gg00ZeS1H!s}$[EQ!s8$[_f0f2O2Q1HO3dg00\K!t[%\jS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00]HS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+]d!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+^HQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00^cg00`>p,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00a[!wf-!uc%!y#&S!zm$b>!s@$RQ1DO3O3!u$-QO2!t}Eg00baQ1Sg00c>Q1P!zN$O2!sd$!wR-c[g00e8!#3['ORo").
Qed.

Theorem gm_gzflush : gzflush_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00iJp,4CE__g001Jg002mg004Pg0067g007ag009Kp,9vsnprintfg00;6!s\&O1g00<`g00>Lg00@6g00Aa!sC/CI!s4/E3!s4/F_g00H!sG,p,5gfuelg00J1g00KLg00Lgg00NAS10g00N_S11Q11g00ODS12g00OiS13O1O1S14!s,%5g00PNS16g00PnS17!t;$QZS18Q!s3&R:S19g00RXS1:!s8$S6S1;Q!s3'TS1<g00T8S1=!s;'TcS1>g00UBS1?Q1?g00UbS1@g00VBS1AQ1:g00VmS1BQ1:Q10Q!tf$2g00WPS1CQ!s>&5O2S1DO4g00X7S1EO7g00XWQ!t8&Q1@O2S1Fg00Y9f0f2g00Ykg00ZES1Gg00ZeS1H!s}$[EQ!s8$[_f0f2O2Q1HO3dg00\K!t[%\jS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00]HS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+]d!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+^HQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00^cg00`>p,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00a[!wf-!uc%!y#&S!zm$b>!s@$RQ1DO3O3!u$-QO2!t}Eg00baQ1Sg00c>Q1P!zN$O2!sd$!wR-c[g00e8!#3['ORo").
Qed.

Theorem gm_gzsetparams : gzsetparams_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Jp%1p'2g00jep,4CE__g001Jg002mg004Pg0067g007ag009Kp,9vsnprintfg00;6!s\&O1g00<`g00>Lg00@6g00Aa!sC/CI!s4/E3!s4/F_g00H!sG,p,5gfuelg00J1g00KLg00Lgg00NAS10g00N_S11Q11g00ODS12g00OiS13O1O1S14!s,%5g00PNS16g00PnS17!t;$QZS18Q!s3&R:S19g00RXS1:!s8$S6S1;Q!s3'TS1<g00T8S1=!s;'TcS1>g00UBS1?Q1?g00UbS1@g00VBS1AQ1:g00VmS1BQ1:Q10Q!tf$2g00WPS1CQ!s>&5O2S1DO4g00X7S1EO7g00XWQ!t8&Q1@O2S1Fg00Y9f0f2g00Ykg00ZES1Gg00ZeS1H!s}$[EQ!s8$[_f0f2O2Q1HO3dg00\K!t[%\jS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00]HS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+]d!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+^HQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00^cg00`>p,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00a[!wf-!uc%!y#&S!zm$b>!s@$RQ1DO3O3!u$-QO2!t}Eg00baQ1Sg00c>Q1P!zN$O2!sd$!wR-c[g00e8!#3n-lDOSo").
Qed.

Theorem gm_gzprintf : gzprintf_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00mbp,4CE__g001Jg002mg004Pg0067g007ag009Kp,9vsnprintfg00;6!s\&O1g00<`g00>Lg00@6g00Aa!sC/CI!s4/E3!s4/F_g00H!sG,p,5gfuelg00J1g00KLg00Lgg00NAS10g00N_S11Q11g00ODS12g00OiS13O1O1S14!s,%5g00PNS16g00PnS17!t;$QZS18Q!s3&R:S19g00RXS1:!s8$S6S1;Q!s3'TS1<g00T8S1=!s;'TcS1>g00UBS1?Q1?g00UbS1@g00VBS1AQ1:g00VmS1BQ1:Q10Q!tf$2g00WPS1CQ!s>&5O2S1DO4g00X7S1EO7g00XWQ!t8&Q1@O2S1Fg00Y9f0f2g00Ykg00ZES1Gg00ZeS1H!s}$[EQ!s8$[_f0f2O2Q1HO3dg00\K!t[%\jS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00]HS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+]d!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+^HQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00^cg00`>p,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00a[!wf-!uc%!y#&S!zm$b>!s@$RQ1DO3O3!u$-QO2!t}Eg00baQ1Sg00c>Q1P!zN$O2!sd$!wR-c[g00e8!#3['ORo").
Qed.

Theorem gm_gzclose_w : gzclose_w_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Sp%1p'2g00o>p,4CE__g001Jg002mg004Pg0067g007ag009Kp,9vsnprintfg00;6!s\&O1g00<`g00>Lg00@6g00Aa!sC/CI!s4/E3!s4/F_g00H!sG,p,5gfuelg00J1g00KLg00Lgg00NAS10g00N_S11Q11g00ODS12g00OiS13O1O1S14!s,%5g00PNS16g00PnS17!t;$QZS18Q!s3&R:S19g00RXS1:!s8$S6S1;Q!s3'TS1<g00T8S1=!s;'TcS1>g00UBS1?Q1?g00UbS1@g00VBS1AQ1:g00VmS1BQ1:Q10Q!tf$2g00WPS1CQ!s>&5O2S1DO4g00X7S1EO7g00XWQ!t8&Q1@O2S1Fg00Y9f0f2g00Ykg00ZES1Gg00ZeS1H!s}$[EQ!s8$[_f0f2O2Q1HO3dg00\K!t[%\jS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00]HS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+]d!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+^HQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00^cg00`>p,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00a[!wf-!uc%!y#&S!zm$b>!s@$RQ1DO3O3!u$-QO2!t}Eg00baQ1Sg00c>Q1P!zN$O2!sd$!wR-c[g00e8!#3n,10[!s4+OSo").
Qed.

End RowsG.
