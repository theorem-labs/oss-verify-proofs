(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require Import GzSt GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require Import MOwn MHandle MApiS MHarness.
(* the rows' handle invariant takes the instance's inflate state
   invariant [gm_isinv] *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require Import MIsInvInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzMW Require Import MWCompTop MWApi MWInst MWInstG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_MWRowsG () := KReplay.lz_vm "##MBC99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit4GzMW5MWApi8gzputc_m!sv_6GzInst8GzModels3GDS!svqI!sv`3GzM:MIsInv!s~$gm_isinv!tro:gm_dblocks!s}si!s}u;gm_strerror!u|t_init2!s}o<!s}$deflate!t~ureset!v}sd_param!w}p8!s~$end!yyt!wzyi_in!wzxi!wzu!~t$!vzc4GzMW6MW!t$$mi_d!#3mb!sw4live!swk7mi_dbudK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes4list01I46Stdlib9micromega:ZM!s1';ZArith!v3$00I!srA0K!sr56VarMap1!t8$!v5>0I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!xW?!u'$1!uj<8B!t\&C!xy@CZ!sT$Checker_sound!tB25Logic2eq!x[/!t\3bool00K!sFA!sf3!t$,0!ttA=!tt0C!yk<4fin!}_A1C5!sc&6!{k%6BinInt1Z2le!zNF5!u983and00!#3xc7!#3x$G7gm_HDEF!swl9gm_HQUIET!zXE5!sIE3!vc<3mul!sC=add!uIqRESET!syl8gm_DINI!sxe!#JU-s!#JU`!sv-;gzclose_w!syf!z&/DEND".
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
Proof. ltac2:(KReplay.run1z_chk (kr_t_MWRowsG ()) [] "##5Ep%1p'2g0000p,4CE__g001@g002Pg003`g0054g006Kg007bp,9vsnprintfg009:!s\&O1g00:Qg00;jg00=Ag00>Y!sC/?n!s4/AE!s4/B^g00D5!s9+p,5gfuelg00EJg00F[g00Glg00I<S10g00IZS11Q11g00J?S12g00JdS13O1O1S14!s,%5g00KIS16g00KiS17!t;$LUS18Q!s3&M5S19g00MSS1:!s8$N1S1;Q!s3'OS1<g00O3S1=!s;'O^S1>g00P=S1?Q1?g00P]S!vS$Q=S1AQ1:g00QhS1BQ1:Q10Q!tf$2g00RKS1CQ!s>&5O2S1DO4g00S2S1EO7g00SRQ!t8&Q1@O2S1Fg00T4f0f2g00Tfg00U@S1Gg00U`S1H!s}$V@Q!s8$VZf0f2O2Q1HO3dg00WF!t[%WeS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00XCS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+X_!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+YCQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00Y^g00Zop,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00\B!wf-!uc%!y#&S!zm$\e!s@$RQ1DO3O3!u$-QO2!t}Eg00]HQ1Sg00]eQ1P!zN$O2!sd$!wR-^Bg00_U!#3['ORo").
Qed.

Theorem gm_gzputs : gzputs_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Ep%1p'2g00`gp,4CE__g001@g002Pg003`g0054g006Kg007bp,9vsnprintfg009:!s\&O1g00:Qg00;jg00=Ag00>Y!sC/?n!s4/AE!s4/B^g00D5!s9+p,5gfuelg00EJg00F[g00Glg00I<S10g00IZS11Q11g00J?S12g00JdS13O1O1S14!s,%5g00KIS16g00KiS17!t;$LUS18Q!s3&M5S19g00MSS1:!s8$N1S1;Q!s3'OS1<g00O3S1=!s;'O^S1>g00P=S1?Q1?g00P]S!vS$Q=S1AQ1:g00QhS1BQ1:Q10Q!tf$2g00RKS1CQ!s>&5O2S1DO4g00S2S1EO7g00SRQ!t8&Q1@O2S1Fg00T4f0f2g00Tfg00U@S1Gg00U`S1H!s}$V@Q!s8$VZf0f2O2Q1HO3dg00WF!t[%WeS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00XCS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+X_!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+YCQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00Y^g00Zop,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00\B!wf-!uc%!y#&S!zm$\e!s@$RQ1DO3O3!u$-QO2!t}Eg00]HQ1Sg00]eQ1P!zN$O2!sd$!wR-^Bg00_U!#3['ORo").
Qed.

Theorem gm_gzfwrite : gzfwrite_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. apply gzfwrite_m with (DK := 12); rows_g. Qed.

Theorem gm_gzflush : gzflush_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. apply gzflush_m with (DK := 12); rows_g. Qed.

Theorem gm_gzsetparams : gzsetparams_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. apply gzsetparams_m with (DK := 12); rows_g. Qed.

Theorem gm_gzprintf : gzprintf_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. apply gzprintf_m with (DK := 12); rows_g. Qed.

Theorem gm_gzclose_w : gzclose_w_s gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsG ()) [] "##5Sp%1p'2g00b7p,4CE__g001@g002Pg003`g0054g006Kg007bp,9vsnprintfg009:!s\&O1g00:Qg00;jg00=Ag00>Y!sC/?n!s4/AE!s4/B^g00D5!s9+p,5gfuelg00EJg00F[g00Glg00I<S10g00IZS11Q11g00J?S12g00JdS13O1O1S14!s,%5g00KIS16g00KiS17!t;$LUS18Q!s3&M5S19g00MSS1:!s8$N1S1;Q!s3'OS1<g00O3S1=!s;'O^S1>g00P=S1?Q1?g00P]S!vS$Q=S1AQ1:g00QhS1BQ1:Q10Q!tf$2g00RKS1CQ!s>&5O2S1DO4g00S2S1EO7g00SRQ!t8&Q1@O2S1Fg00T4f0f2g00Tfg00U@S1Gg00U`S1H!s}$V@Q!s8$VZf0f2O2Q1HO3dg00WF!t[%WeS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00XCS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+X_!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+YCQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00Y^g00Zop,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00\B!wf-!uc%!y#&S!zm$\e!s@$RQ1DO3O3!u$-QO2!t}Eg00]HQ1Sg00]eQ1P!zN$O2!sd$!wR-^Bg00_U!#3n-cJ!s4+OSo").
Qed.

End RowsG.
