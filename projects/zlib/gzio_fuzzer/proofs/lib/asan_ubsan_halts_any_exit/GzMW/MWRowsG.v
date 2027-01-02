(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MOwn MHandle MApiS MHarness.
(* the rows' handle invariant takes the instance's inflate state
   invariant [gm_isinv] *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MIsInvInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzMW Require Import MWCompTop MWApi MWInst MWInstG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MWRowsG () := KReplay.lz_vm "##T2C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit4GzMW5MWApi8gzputc_m!s|e6GzInst8GzModels3GDS!s|wI!s|f3GzM:MIsInv!t+$gm_isinv!t~u:gm_dblocks!t'yi!t'{;gm_strerror!v6z_init2!t'u<!t'$deflate!u2{reset!w=yd_param!xCv8!t+$end!zKz!x@~!t'$!x@~i!x@{8!t'$!w:h4GzMW6MW!t-$mi_d!#4ch!s}4live!s}q7mi_dbudK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes4list01I46Stdlib9micromega:ZM!s1';ZArith!v9$00I!srA0K!sr56VarMap1!t8$!v5>0I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!xW?!u'$1!uj<8B!t\&C!xy@CZ!sT$Checker_sound!tB25Logic2eq!x[/!t\3bool00K!sFA!sf3!t$,0!ttA=!tt0C!yk<4fin!}_A1C5!sc&6!{k%6BinInt1Z2le!zNF5!u983and00!#3~i7!#3~$G7gm_HDEF!s}r9gm_HQUIET!zdE5!sIE3!vo<3mul!sC=add!uOwRESET!t#r8gm_DINI!s~k!#L/-s!#L/f!s|-:gzfwrite!s~r9gzflush!s}r=gzset!#Db$!t%l!w~':gm_HPARAMS!w&sprintf!v'r;gzclose_w!v%t7gm_DEND".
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
Proof. ltac2:(KReplay.run1z_chk (kr_t_MWRowsG ()) [] "##5Ep%1p'2g0000p,4CE__g001Fg002\g0042g005Lg006ig008Fp,9vsnprintfg009d!s\&O1g00;Ag00<`g00>=g00?[!sC/A6!s4/BS!s4/D2g00EO!s9+p,5gfuelg00Fjg00HAg00IXg00JnS10g00KLS11Q11g00L1S12g00LVS13O1O1S14!s,%5g00M;S16g00M[S17!t;$NGS18Q!s3'gS19g00OES1:!s8$OcS1;Q!s3&PAS1<g00PeS1=!s;'QPS1>g00QoS1?Q1?g00ROS1@g00RoS1AQ1:g00SZS1BQ1:Q10Q!tf$2g00T=S1CQ!s>&5O2S1DO4g00TdS1EO7g00UDQ!t8&Q1@O2S!wR$Uff0f2g00VXg00W2S1Gg00WRS1H!s}$X2Q!s8$XLf0f2O2Q1HO3dg00Y8!t[%YWS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00Z5S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+ZQ!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+[5Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00[Pg00\gp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00^@!wf-!uc%!y#&S!zm$^c!s@$RQ1DO3O3!u$-QO2!t}Eg00_FQ1Sg00_cQ1P!zN$O2!sd$!wR-`@g00aY!#3['ORo").
Qed.

Theorem gm_gzputs : gzputs_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00c1p,4CE__g001Fg002\g0042g005Lg006ig008Fp,9vsnprintfg009d!s\&O1g00;Ag00<`g00>=g00?[!sC/A6!s4/BS!s4/D2g00EO!s9+p,5gfuelg00Fjg00HAg00IXg00JnS10g00KLS11Q11g00L1S12g00LVS13O1O1S14!s,%5g00M;S16g00M[S17!t;$NGS18Q!s3'gS19g00OES1:!s8$OcS1;Q!s3&PAS1<g00PeS1=!s;'QPS1>g00QoS1?Q1?g00ROS1@g00RoS1AQ1:g00SZS1BQ1:Q10Q!tf$2g00T=S1CQ!s>&5O2S1DO4g00TdS1EO7g00UDQ!t8&Q1@O2S!wR$Uff0f2g00VXg00W2S1Gg00WRS1H!s}$X2Q!s8$XLf0f2O2Q1HO3dg00Y8!t[%YWS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00Z5S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+ZQ!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+[5Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00[Pg00\gp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00^@!wf-!uc%!y#&S!zm$^c!s@$RQ1DO3O3!u$-QO2!t}Eg00_FQ1Sg00_cQ1P!zN$O2!sd$!wR-`@g00aY!#3['ORo").
Qed.

Theorem gm_gzfwrite : gzfwrite_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00dGp,4CE__g001Fg002\g0042g005Lg006ig008Fp,9vsnprintfg009d!s\&O1g00;Ag00<`g00>=g00?[!sC/A6!s4/BS!s4/D2g00EO!s9+p,5gfuelg00Fjg00HAg00IXg00JnS10g00KLS11Q11g00L1S12g00LVS13O1O1S14!s,%5g00M;S16g00M[S17!t;$NGS18Q!s3'gS19g00OES1:!s8$OcS1;Q!s3&PAS1<g00PeS1=!s;'QPS1>g00QoS1?Q1?g00ROS1@g00RoS1AQ1:g00SZS1BQ1:Q10Q!tf$2g00T=S1CQ!s>&5O2S1DO4g00TdS1EO7g00UDQ!t8&Q1@O2S!wR$Uff0f2g00VXg00W2S1Gg00WRS1H!s}$X2Q!s8$XLf0f2O2Q1HO3dg00Y8!t[%YWS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00Z5S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+ZQ!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+[5Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00[Pg00\gp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00^@!wf-!uc%!y#&S!zm$^c!s@$RQ1DO3O3!u$-QO2!t}Eg00_FQ1Sg00_cQ1P!zN$O2!sd$!wR-`@g00aY!#3['ORo").
Qed.

Theorem gm_gzflush : gzflush_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00e_p,4CE__g001Fg002\g0042g005Lg006ig008Fp,9vsnprintfg009d!s\&O1g00;Ag00<`g00>=g00?[!sC/A6!s4/BS!s4/D2g00EO!s9+p,5gfuelg00Fjg00HAg00IXg00JnS10g00KLS11Q11g00L1S12g00LVS13O1O1S14!s,%5g00M;S16g00M[S17!t;$NGS18Q!s3'gS19g00OES1:!s8$OcS1;Q!s3&PAS1<g00PeS1=!s;'QPS1>g00QoS1?Q1?g00ROS1@g00RoS1AQ1:g00SZS1BQ1:Q10Q!tf$2g00T=S1CQ!s>&5O2S1DO4g00TdS1EO7g00UDQ!t8&Q1@O2S!wR$Uff0f2g00VXg00W2S1Gg00WRS1H!s}$X2Q!s8$XLf0f2O2Q1HO3dg00Y8!t[%YWS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00Z5S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+ZQ!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+[5Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00[Pg00\gp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00^@!wf-!uc%!y#&S!zm$^c!s@$RQ1DO3O3!u$-QO2!t}Eg00_FQ1Sg00_cQ1P!zN$O2!sd$!wR-`@g00aY!#3['ORo").
Qed.

Theorem gm_gzsetparams : gzsetparams_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Jp%1p'2g00g6p,4CE__g001Fg002\g0042g005Lg006ig008Fp,9vsnprintfg009d!s\&O1g00;Ag00<`g00>=g00?[!sC/A6!s4/BS!s4/D2g00EO!s9+p,5gfuelg00Fjg00HAg00IXg00JnS10g00KLS11Q11g00L1S12g00LVS13O1O1S14!s,%5g00M;S16g00M[S17!t;$NGS18Q!s3'gS19g00OES1:!s8$OcS1;Q!s3&PAS1<g00PeS1=!s;'QPS1>g00QoS1?Q1?g00ROS1@g00RoS1AQ1:g00SZS1BQ1:Q10Q!tf$2g00T=S1CQ!s>&5O2S1DO4g00TdS1EO7g00UDQ!t8&Q1@O2S!wR$Uff0f2g00VXg00W2S1Gg00WRS1H!s}$X2Q!s8$XLf0f2O2Q1HO3dg00Y8!t[%YWS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00Z5S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+ZQ!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+[5Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00[Pg00\gp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00^@!wf-!uc%!y#&S!zm$^c!s@$RQ1DO3O3!u$-QO2!t}Eg00_FQ1Sg00_cQ1P!zN$O2!sd$!wR-`@g00aY!#3n-hQOSo").
Qed.

Theorem gm_gzprintf : gzprintf_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00ikp,4CE__g001Fg002\g0042g005Lg006ig008Fp,9vsnprintfg009d!s\&O1g00;Ag00<`g00>=g00?[!sC/A6!s4/BS!s4/D2g00EO!s9+p,5gfuelg00Fjg00HAg00IXg00JnS10g00KLS11Q11g00L1S12g00LVS13O1O1S14!s,%5g00M;S16g00M[S17!t;$NGS18Q!s3'gS19g00OES1:!s8$OcS1;Q!s3&PAS1<g00PeS1=!s;'QPS1>g00QoS1?Q1?g00ROS1@g00RoS1AQ1:g00SZS1BQ1:Q10Q!tf$2g00T=S1CQ!s>&5O2S1DO4g00TdS1EO7g00UDQ!t8&Q1@O2S!wR$Uff0f2g00VXg00W2S1Gg00WRS1H!s}$X2Q!s8$XLf0f2O2Q1HO3dg00Y8!t[%YWS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00Z5S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+ZQ!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+[5Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00[Pg00\gp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00^@!wf-!uc%!y#&S!zm$^c!s@$RQ1DO3O3!u$-QO2!t}Eg00_FQ1Sg00_cQ1P!zN$O2!sd$!wR-`@g00aY!#3['ORo").
Qed.

Theorem gm_gzclose_w : gzclose_w_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Sp%1p'2g00kCp,4CE__g001Fg002\g0042g005Lg006ig008Fp,9vsnprintfg009d!s\&O1g00;Ag00<`g00>=g00?[!sC/A6!s4/BS!s4/D2g00EO!s9+p,5gfuelg00Fjg00HAg00IXg00JnS10g00KLS11Q11g00L1S12g00LVS13O1O1S14!s,%5g00M;S16g00M[S17!t;$NGS18Q!s3'gS19g00OES1:!s8$OcS1;Q!s3&PAS1<g00PeS1=!s;'QPS1>g00QoS1?Q1?g00ROS1@g00RoS1AQ1:g00SZS1BQ1:Q10Q!tf$2g00T=S1CQ!s>&5O2S1DO4g00TdS1EO7g00UDQ!t8&Q1@O2S!wR$Uff0f2g00VXg00W2S1Gg00WRS1H!s}$X2Q!s8$XLf0f2O2Q1HO3dg00Y8!t[%YWS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00Z5S1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+ZQ!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+[5Q1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00[Pg00\gp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00^@!wf-!uc%!y#&S!zm$^c!s@$RQ1DO3O3!u$-QO2!t}Eg00_FQ1Sg00_cQ1P!zN$O2!sd$!wR-`@g00aY!#3n-l\!s4+OSo").
Qed.

End RowsG.
