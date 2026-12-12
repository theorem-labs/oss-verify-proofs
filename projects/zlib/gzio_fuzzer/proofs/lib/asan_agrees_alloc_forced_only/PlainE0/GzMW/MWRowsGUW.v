(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWRowsGUW — the write rows with the warm heap at GzInst/GzModels' functions

    GzMW/MWUniqW's rows at the instance: GzModels' deflate functions under MWInstG's laws,
    with [dsinv := mi_dsinv], [dlive := mi_dlive], [dbud := mi_dbud], [DK = 12], [FK = 5], [HB0 = 23], [DW = 105].
    MWUniqW's own premises hold at the instance:
    - [gm_u_dinit_w]: deflateInit2 ([DInstance.gd_init2_of] over GzSt's allocator) from a warm heap with room fails
      exactly at its level / strategy check ([gm_dvalid]) and otherwise takes its five blocks from the warm heap
      (MUniqW's [u_malloc_w_all]), fresh;
    - [gm_db_len] / [ib_len_inst]: a stream holds 5 blocks (deflate) or 1 (inflate);
    - [gm_ddef_blk], [gm_dres_blk], [gm_dpar_blk]: deflate, deflateReset and deflateParams keep the five pointers
      ([DInstance.set_dx]);
    - [gm_strerr]: GzModels' strerror is the empty text.
    The node relation [ns] stays a section variable with [NS] (it inside [nstep]), for the composition to give. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
(* the equivalence stage's LIGHT instance (PlainE0/GzInst/GzModelsL: the ROOT GzW/DInstance and
   GzDP/DP_Bridge, IInstance's light init / end), as PlainE0/GzMW/MWRowsG and PlainE0/GzM/MRowsInst are, over the root
   GzMW model layer; since the K1 switch PlainE0/GzInst/GzModels is the FULL instance (IRealS) *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDP Require DP_Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MApiS MOkP MOkPP MUniqA MUniqW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzM Require Import MUniqIW MUniqCW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require MUniqHW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzMW Require Import MWarm.
(* the rows' handle invariant takes the instance's inflate state
   invariant [gm_isinv], here the light one *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzM Require Import MIsInvInstL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzMW Require Import MWCompTop MWApi MWInst MWInstG MWUniqW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MWRowsGUW () := KReplay.lz_vm "##]sC99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4GzMW7MWUniqW<uw_putc_w_okC:!t-g7PlainE06GzInst9GzModelsL3GDS!t1~!t1%I!t1r3GzM;MIsInvInstL8gm_isinv!u@~elsL;gm_strerror!t9~elsL:gm_d_init2!t8~elsL<!t8$deflate!uL~!uL,reset!wq~!wq'd_params!t9~els!z<$d_end!v[~!v['i!y%~!y%1i_in!y%~!y%0i!y%~!y%,8!t8$!wnt4GzMW9MWRowsGUW9gm_dvali!x}~!x}+dblocks!wi~!wi+!t8&;!vY~7!s-&<gm_u_dinit_w!ws~!ws&b_len!#:?t7MUniqIW;i!t/$_inst!uC~UW;gm_ddef_blk!t7~!t7&res!t7~!t7%9!#<^'!#BDm6MWInst8mi_dsinv!t%zlive!t%u7mi_dbudK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes4list01I46Stdlib9micromega:ZM!s1';ZArith!v=$00I!srA0K!sr56VarMap1!t8$!v5>0I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!xW?!u'$1!uj<8B!t\&C!xy@CZ!sT$Checker_sound!tB25Logic2eq!x[/!t\3bool00K!sFA!sf3!t$,0!ttA=!tt0C!yk<4fin!}_A1C5!sc&6!{k%6BinInt1Z2le!zNF5!u983and00!#QNpInstG7gm_HDEF!t%v9gm_HQUIET!zlE5!sIE3!vw<3mul!sC=add!uS{RESET!t'v8gm_DINIT!#W/|s!#W/$!t-u>uw_fwrite!t0{=uw_flush!t/{Auw_set!#Pw$!#ZOu!#BY6par_bl!wW{printf!uA$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** deflateInit2's check at gz_init's arguments ([DInstance.gd_init2_of]: level -1 is 6; levels 0-9, strategies
    0 .. Z_FIXED). *)
Definition gm_dvalid (level strategy : Z) : bool :=
  let lv := if level =? Z_DEFAULT_COMPRESSION then 6 else level in
  negb ((lv <? 0) || (9 <? lv) || (strategy <? 0) || (Z_FIXED <? strategy)).

Lemma gm_db_len : forall d : GDS, (length (gm_dblocks d) <= 5)%nat.
Proof. intros d. cbn. lia. Qed.

Lemma gm_ddef_blk : forall d inb ao fl,
  dblk gm_dblocks (fst (fst (fst (gm_d_deflate d inb ao fl)))) = dblk gm_dblocks d.
Proof.
  intros d inb ao fl. unfold gm_d_deflate, DInstance.gd_deflate_of. cbv zeta.
  lazymatch goal with |- context [match ?e with _ => _ end] => destruct e end. reflexivity.
Qed.

Lemma gm_dres_blk : forall d, dblk gm_dblocks (gm_d_reset d) = dblk gm_dblocks d.
Proof. intros d. reflexivity. Qed.

Lemma gm_dpar_blk : forall d ao l st, dblk gm_dblocks (fst (fst (gm_d_params d ao l st))) = dblk gm_dblocks d.
Proof.
  intros d ao l st. unfold gm_d_params, DP_Bridge.gd_params_of. cbv zeta.
  lazymatch goal with |- context [match ?e with _ => _ end] => destruct e end. reflexivity.
Qed.

Lemma gm_strerr : forall e, zlen (gm_strerror e) < 64.
Proof. intros e. unfold gm_strerror. vm_compute. reflexivity. Qed.

Section RowsGUW.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis NS : forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep n mo rsp mo' evs.

Lemma fresh_s : forall s1 p n, ospecP ns (fun s _ => s = s1) (g_fresh p n) (fun _ s _ => s = s1).
Proof.
  intros s1 p n. unfold g_fresh. eapply ospecP_bind with (Q1 := fun _ s _ => s = s1);
    [apply ospecP_pick; intros s mo bs E2; exact E2|].
  intros bs. apply ospecP_ret. intros s mo E2. exact E2.
Qed.

(** deflateInit2 from the warm heap: its check, then five fresh blocks. *)
Lemma gm_u_dinit_w : u_dinit_w gm_dblocks gm_d_init2 ns gm_dvalid.
Proof.
  intros lv st S s0 W0 N0 L0. unfold gm_d_init2, DInstance.gd_init2_of, gm_dvalid. cbv zeta.
  lazymatch goal with |- ospecP _ _ (if ?b then _ else _) _ => destruct b eqn:Ec end.
  { apply ospecP_ret. intros s mo ->. split; [reflexivity| exact W0]. }
  eapply ospecP_bind; [apply (u_malloc_w_all ns S s0 5968 W0); [unfold WARM_L; lia| unfold WARM_N; lia]|].
  intros r0. apply ospecP_pointwise. intros s1 mo1 (p0 & -> & N1 & W1). cbv beta iota.
  eapply ospecP_bind; [eapply ospecP_pre; [apply fresh_s| intros s mo [-> _]; reflexivity]|]. intros j0.
  eapply ospecP_bind;
    [apply (u_malloc_w_all ns _ s1 65536 W1); [cbn [length]; unfold WARM_L; lia| unfold WARM_N; lia]|].
  intros rw. apply ospecP_pointwise. intros s2 mo2 (pw & -> & N2 & W2). cbn [DInstance.ofresh].
  eapply ospecP_bind; [eapply ospecP_pre; [apply fresh_s| intros s mo [-> _]; reflexivity]|]. intros jw.
  eapply ospecP_bind;
    [apply (u_malloc_w_all ns _ s2 65536 W2); [cbn [length]; unfold WARM_L; lia| unfold WARM_N; lia]|].
  intros rp. apply ospecP_pointwise. intros s3 mo3 (pp & -> & N3 & W3). cbn [DInstance.ofresh].
  eapply ospecP_bind; [eapply ospecP_pre; [apply fresh_s| intros s mo [-> _]; reflexivity]|]. intros jp.
  eapply ospecP_bind;
    [apply (u_malloc_w_all ns _ s3 65536 W3); [cbn [length]; unfold WARM_L; lia| unfold WARM_N; lia]|].
  intros rh. apply ospecP_pointwise. intros s4 mo4 (ph & -> & N4 & W4). cbn [DInstance.ofresh].
  eapply ospecP_bind; [eapply ospecP_pre; [apply fresh_s| intros s mo [-> _]; reflexivity]|]. intros jh.
  eapply ospecP_bind;
    [apply (u_malloc_w_all ns _ s4 65536 W4); [cbn [length]; unfold WARM_L; lia| unfold WARM_N; lia]|].
  intros rb. apply ospecP_pointwise. intros s5 mo5 (pb & -> & N5 & W5). cbn [DInstance.ofresh].
  eapply ospecP_bind; [eapply ospecP_pre; [apply fresh_s| intros s mo [-> _]; reflexivity]|]. intros jb.
  cbv beta iota. apply ospecP_ret. intros s mo ->. split; [reflexivity|].
  cbn [MHandle.dblk gm_dblocks DInstance.dblocks map ablk fst DInstance.dd_s DInstance.dd_w DInstance.dd_p
       DInstance.dd_h DInstance.dd_b app].
  assert (P : Permutation (fst (fst pb) :: fst (fst ph) :: fst (fst pp) :: fst (fst pw) :: fst (fst p0) :: S)
                          (fst (fst p0) :: fst (fst pw) :: fst (fst pp) :: fst (fst ph) :: fst (fst pb) :: S)).
  { change (fst (fst p0) :: fst (fst pw) :: fst (fst pp) :: fst (fst ph) :: fst (fst pb) :: S)
      with (rev [fst (fst pb); fst (fst ph); fst (fst pp); fst (fst pw); fst (fst p0)] ++ S).
    change (fst (fst pb) :: fst (fst ph) :: fst (fst pp) :: fst (fst pw) :: fst (fst p0) :: S)
      with ([fst (fst pb); fst (fst ph); fst (fst pp); fst (fst pw); fst (fst p0)] ++ S).
    apply Permutation_app_tail. apply Permutation_rev. }
  split.
  - apply (Permutation_NoDup P).
    constructor; [exact N5|]. constructor; [exact N4|]. constructor; [exact N3|]. constructor; [exact N2|].
    constructor; [exact N1| exact N0].
  - apply (warm_members _ _ _ W5). intros x. split; apply Permutation_in; [exact P| exact (Permutation_sym P)].
Qed.

Local Ltac rows_guw := first [ exact gm_HDEF | exact gm_HQUIET | exact gm_HRESET | exact gm_DINIT | exact GFUEL
                             | exact NS | exact gm_u_dinit_w | exact gm_db_len | exact ib_len_inst
                             | exact gm_ddef_blk | exact gm_dres_blk | exact gm_dpar_blk | exact gm_strerr | lia ].

Theorem guw_putc : uw_putc_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. ltac2:(KReplay.run1z_chk (kr_t_MWRowsGUW ()) [] "##5rp%1p'2g0000p,4CE__g001Pg0033g004Vg006=p,9vsnprintfg007h!sR&O1g009Rg00;>g00<hg00>S!sC/@;!s4/Ae!s4/CQg00E!sG,p,5gfuelp,2nsg00Fcg00HJg00J4g00K^g00MPg00O7g00P]g00RFg00Sop,2NSg00UVg00W1g00XLg00YfS10g00ZDS11Q11g00ZiS12g00[NS13O1O1S14!s,%5g00\3S16g00\SS17!tr$]?S18Q!s3'_S19g00^=S1:!s8$^[S1;Q!s3&_9S1<g00_]S1=!s;'`HS1>g00`gS1?Q1?g00aGS1@g00agS1AQ1:g00bRS1BQ1:Q10Q!tf$2g00c5S1CQ!s>&5O2S1DO4g00c\S1E!uz$d<Q!t8&Q1@O2S1Fg00d^f0f2g00ePg00ejS1Gg00fJS1H!s}$fjQ!s8$gDf0f2O2Q1HO3dg00h0!t[%hOS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00hmS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+iI!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+imQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00jHg00kcp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00m@!wf-!uc%!y#&S!zm$mc!s@$RQ1DO3O3!u$-QO2!t}Eg00nFQ1Sg00ncQ1P!zN$O2!sd$!wR-o@g010]!#4:'O[o").
Qed.

Theorem guw_puts : uw_puts_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsGUW ()) [] "##5rp%1p'2g0129p,4CE__g001Pg0033g004Vg006=p,9vsnprintfg007h!sR&O1g009Rg00;>g00<hg00>S!sC/@;!s4/Ae!s4/CQg00E!sG,p,5gfuelp,2nsg00Fcg00HJg00J4g00K^g00MPg00O7g00P]g00RFg00Sop,2NSg00UVg00W1g00XLg00YfS10g00ZDS11Q11g00ZiS12g00[NS13O1O1S14!s,%5g00\3S16g00\SS17!tr$]?S18Q!s3'_S19g00^=S1:!s8$^[S1;Q!s3&_9S1<g00_]S1=!s;'`HS1>g00`gS1?Q1?g00aGS1@g00agS1AQ1:g00bRS1BQ1:Q10Q!tf$2g00c5S1CQ!s>&5O2S1DO4g00c\S1E!uz$d<Q!t8&Q1@O2S1Fg00d^f0f2g00ePg00ejS1Gg00fJS1H!s}$fjQ!s8$gDf0f2O2Q1HO3dg00h0!t[%hOS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00hmS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+iI!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+imQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00jHg00kcp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00m@!wf-!uc%!y#&S!zm$mc!s@$RQ1DO3O3!u$-QO2!t}Eg00nFQ1Sg00ncQ1P!zN$O2!sd$!wR-o@g010]!#4:'O[o").
Qed.

Theorem guw_fwrite : uw_fwrite_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsGUW ()) [] "##5rp%1p'2g013Yp,4CE__g001Pg0033g004Vg006=p,9vsnprintfg007h!sR&O1g009Rg00;>g00<hg00>S!sC/@;!s4/Ae!s4/CQg00E!sG,p,5gfuelp,2nsg00Fcg00HJg00J4g00K^g00MPg00O7g00P]g00RFg00Sop,2NSg00UVg00W1g00XLg00YfS10g00ZDS11Q11g00ZiS12g00[NS13O1O1S14!s,%5g00\3S16g00\SS17!tr$]?S18Q!s3'_S19g00^=S1:!s8$^[S1;Q!s3&_9S1<g00_]S1=!s;'`HS1>g00`gS1?Q1?g00aGS1@g00agS1AQ1:g00bRS1BQ1:Q10Q!tf$2g00c5S1CQ!s>&5O2S1DO4g00c\S1E!uz$d<Q!t8&Q1@O2S1Fg00d^f0f2g00ePg00ejS1Gg00fJS1H!s}$fjQ!s8$gDf0f2O2Q1HO3dg00h0!t[%hOS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00hmS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+iI!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+imQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00jHg00kcp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00m@!wf-!uc%!y#&S!zm$mc!s@$RQ1DO3O3!u$-QO2!t}Eg00nFQ1Sg00ncQ1P!zN$O2!sd$!wR-o@g010]!#4:'O[o").
Qed.

Theorem guw_flush : uw_flush_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsGUW ()) [] "##5rp%1p'2g015;p,4CE__g001Pg0033g004Vg006=p,9vsnprintfg007h!sR&O1g009Rg00;>g00<hg00>S!sC/@;!s4/Ae!s4/CQg00E!sG,p,5gfuelp,2nsg00Fcg00HJg00J4g00K^g00MPg00O7g00P]g00RFg00Sop,2NSg00UVg00W1g00XLg00YfS10g00ZDS11Q11g00ZiS12g00[NS13O1O1S14!s,%5g00\3S16g00\SS17!tr$]?S18Q!s3'_S19g00^=S1:!s8$^[S1;Q!s3&_9S1<g00_]S1=!s;'`HS1>g00`gS1?Q1?g00aGS1@g00agS1AQ1:g00bRS1BQ1:Q10Q!tf$2g00c5S1CQ!s>&5O2S1DO4g00c\S1E!uz$d<Q!t8&Q1@O2S1Fg00d^f0f2g00ePg00ejS1Gg00fJS1H!s}$fjQ!s8$gDf0f2O2Q1HO3dg00h0!t[%hOS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00hmS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+iI!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+imQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00jHg00kcp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00m@!wf-!uc%!y#&S!zm$mc!s@$RQ1DO3O3!u$-QO2!t}Eg00nFQ1Sg00ncQ1P!zN$O2!sd$!wR-o@g010]!#4:'O[o").
Qed.

Theorem guw_setparams : uw_setparams_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsGUW ()) [] "##5wp%1p'2g016\p,4CE__g001Pg0033g004Vg006=p,9vsnprintfg007h!sR&O1g009Rg00;>g00<hg00>S!sC/@;!s4/Ae!s4/CQg00E!sG,p,5gfuelp,2nsg00Fcg00HJg00J4g00K^g00MPg00O7g00P]g00RFg018Ag00Sop,2NSg00UVg00W1g00XLg00YfS10g00ZDS11Q11g00ZiS12g00[NS13O1O1S14!s,%5g00\3S16g00\SS17!tw$]?S18Q!s3'_S19g00^=S1:!s8$^[S1;Q!s3&_9S1<g00_]S1=!s;'`HS1>g00`gS1?Q1?g00aGS1@g00agS1AQ1:g00bRS1BQ1:Q10Q!tf$2g00c5S1CQ!s>&5O2S1DO4g00c\S1E!v#$d<Q!t8&Q1@O2S1Fg00d^f0f2g00ePg00ejS1Gg00fJS1H!s}$fjQ!s8$gDf0f2O2Q1HO3dg00h0!t[%hOS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00hmS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+iI!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+imQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00jHg00kcp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00m@!wf-!uc%!y#&S!zm$mc!s@$RQ1DO3O3!u$-QO2!t}Eg00nFQ1Sg00ncQ1P!zN$O2!sd$!wR-o@g010]!#4?'O\o").
Qed.

Theorem guw_printf : uw_printf_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsGUW ()) [] "##5rp%1p'2g019jp,4CE__g001Pg0033g004Vg006=p,9vsnprintfg007h!sR&O1g009Rg00;>g00<hg00>S!sC/@;!s4/Ae!s4/CQg00E!sG,p,5gfuelp,2nsg00Fcg00HJg00J4g00K^g00MPg00O7g00P]g00RFg00Sop,2NSg00UVg00W1g00XLg00YfS10g00ZDS11Q11g00ZiS12g00[NS13O1O1S14!s,%5g00\3S16g00\SS17!tr$]?S18Q!s3'_S19g00^=S1:!s8$^[S1;Q!s3&_9S1<g00_]S1=!s;'`HS1>g00`gS1?Q1?g00aGS1@g00agS1AQ1:g00bRS1BQ1:Q10Q!tf$2g00c5S1CQ!s>&5O2S1DO4g00c\S1E!uz$d<Q!t8&Q1@O2S1Fg00d^f0f2g00ePg00ejS1Gg00fJS1H!s}$fjQ!s8$gDf0f2O2Q1HO3dg00h0!t[%hOS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00hmS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+iI!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+imQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00jHg00kcp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00m@!wf-!uc%!y#&S!zm$mc!s@$RQ1DO3O3!u$-QO2!t}Eg00nFQ1Sg00ncQ1P!zN$O2!sd$!wR-o@g010]!#4:'O[o").
Qed.

End RowsGUW.

(* ------------------------------------------------------------------------- *)
(* inflateEnd / deflateEnd from the warm heap (PROG_G's UC_CLOSE_W) *)
(* ------------------------------------------------------------------------- *)

Section CloseI.
Context {CE__ : Ceiling}.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.

(** inflateEnd frees its one block. *)
Lemma u_iend_w_gm : u_iend_w gm_iblocks gm_i_end ns.
Proof.
  intros i S s0 W Hin. unfold gm_i_end, IInstance.gi_end_of.
  apply (free_bindP ns S s0 i _ _ W (Hin _ (or_introl eq_refl))). intros s1 W1.
  apply ospecP_ret. intros s mo ->. exists (remove cptr_eq_dec (fst (fst i)) S). split; [exact W1|].
  intros x Hx Hn. apply in_in_remove; [| exact Hx]. intros E. apply Hn. left. symmetry. exact E.
Qed.

(** deflateEnd frees its five blocks, each live once. *)
Lemma u_dend_w_gm : u_dend_w gm_dblocks gm_d_end ns.
Proof.
  intros d S s0 W Hin ND. unfold gm_d_end, DInstance.gd_end_of.
  cbn [gm_dblocks DInstance.dblocks dblk map fst] in Hin, ND |- *. unfold ablk in Hin, ND. cbn [fst] in Hin, ND.
  apply NoDup_cons_iff in ND as [D1 ND]. apply NoDup_cons_iff in ND as [D2 ND].
  apply NoDup_cons_iff in ND as [D3 ND]. apply NoDup_cons_iff in ND as [D4 _].
  cbn [In] in D1, D2, D3, D4, Hin.
  apply (free_bindP ns _ s0 (DInstance.dd_b d) _ _ W); [apply Hin; tauto|]. intros s1 W1.
  apply (free_bindP ns _ s1 (DInstance.dd_h d) _ _ W1); [apply in_in_remove; [intros E; apply D4; left; symmetry; exact E| apply Hin; tauto]|].
  intros s2 W2.
  apply (free_bindP ns _ s2 (DInstance.dd_p d) _ _ W2);
    [repeat (apply in_in_remove; [intuition congruence|]); apply Hin; tauto|]. intros s3 W3.
  apply (free_bindP ns _ s3 (DInstance.dd_w d) _ _ W3);
    [repeat (apply in_in_remove; [intuition congruence|]); apply Hin; tauto|]. intros s4 W4.
  apply (free_bindP ns _ s4 (DInstance.dd_s d) _ _ W4);
    [repeat (apply in_in_remove; [intuition congruence|]); apply Hin; tauto|]. intros s5 W5.
  apply ospecP_ret. intros s mo ->. eexists. split; [exact W5|].
  intros x Hx Hn. cbn [In] in Hn. unfold ablk in Hn. cbn [fst] in Hn. repeat (apply in_in_remove; [intuition congruence|]). exact Hx.
Qed.

End CloseI.

(** MUniqHW's [uc_close_w] at the instance: gzclose from the warm heap at a handle in [hci] (at most two calls
    made) reaches only guarded nodes.  A read handle: [prog_gzclose_r_w]; a write handle: [prog_gzclose_w_w],
    its room from [hci] (the file at most OB + 2 * WMAX long, the flush's 9 * FK within the third WMAX, CAP). *)
Section CloseH.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis NS : forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Variables OB WMAX : Z.
Hypothesis WC5 : MWCompTop.wcost 5 23 105 0 <= WMAX.   (* zlib 1.4: wcost takes HB0 = 23 *)
Hypothesis CAP : OB + 3 * WMAX < WFILE_MAX.

Local Ltac rows_guw := first [ exact gm_HDEF | exact gm_HQUIET | exact gm_HRESET | exact gm_DINIT | exact GFUEL
                             | exact NS | exact (gm_u_dinit_w ns NS) | exact (gm_u_dinit_w ns) | exact gm_db_len | exact ib_len_inst
                             | exact gm_ddef_blk | exact gm_dres_blk | exact gm_dpar_blk | exact gm_strerr | lia ].

Theorem guc_close_w : MUniqHW.uc_close_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
  gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns OB WMAX.
Proof.
  intros Y i g s0 Hi Wh s mo [-> Hc]. unfold gzclose.
  destruct (g_mode g =? GZ_READ) eqn:Em.
  - apply Z.eqb_eq in Em.
    exact (prog_gzclose_r_w gm_dblocks gm_iblocks gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params
             gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end ns (u_iend_w_gm ns) g s0 Em Wh s0 mo eq_refl).
  - destruct (g_mode g =? GZ_WRITE) eqn:Ew.
    2:{ unfold gzclose_w. rewrite Ew. exact I. }
    apply Z.eqb_eq in Ew.
    destruct Hc as [[Ho Hok] (Hfd & Hon & _ & _ & Hused & Hx & Hfl)].
    pose proof Hok as Hok'. eapply h_ok_wa in Hok'; [| first [exact Ew | exact gfuel] ..]. destruct Hok' as (Hwa & H0 & _ & _).
    pose proof (Hfl Ew) as Hfl3.
    assert (HP : prog ns (fun s' mo' => (s' = s0 /\ own_g (hblk gm_dblocks gm_iblocks (Some g) ++ Y) s' mo')
                                         /\ MUniqW.hw gm_dblocks gm_iblocks (Some g) s')
                   (gzclose_w (gzops gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
                                     gm_i_init2 gm_i_inflate gm_i_reset gm_i_end) gfuel (Some g))).
    { assert (Hiw : i * WMAX <= 2 * WMAX) by (unfold MWCompTop.wcost in WC5; nia).
      assert (Hpos : x_pos (g_x g) + skp g <= GzContracts.POS_MAX).
      { unfold GzContracts.gz_used in Hused. unfold MWCompTop.skp. cbv [GzContracts.POS_MAX] in *. unfold KMAX in Hused. nia. }
      (* zlib 1.4: gzclose_w's Z_FINISH takes the reserve 3 * HB0 (MWUniqW's prog_gzclose_w_w) *)
      assert (W69 : 3 * 23 <= WMAX) by (unfold MWCompTop.wcost in WC5; lia).
      assert (Hcap : flen s0 (g_fd g) + MWCompTop.obound mi_dbud 23 105 g + 3 * 23 < WFILE_MAX) by (rewrite Hfd; lia).
      eapply prog_gzclose_w_w with (DK := 12) (dvalid := gm_dvalid) (FK := 5) (HB0 := 23) (DW := 105);
        first [ exact (u_dend_w_gm ns) | exact Ew | exact Hwa | exact H0 | exact Hpos | exact Hcap
              | (apply gm_u_dinit_w; first [exact gfuel | exact GFUEL | exact NS | exact vsnprintf])
              | (unfold GzContracts.gz_used in Hused; unfold POS_MAX, KMAX in *; lia)
              | (rewrite Hfd; unfold CAPV in *; unfold MWCompTop.wcost in WC5; lia) | rows_guw | idtac ].
      all: try lia.
      }
    apply (HP s0 mo). split; [split; [reflexivity| exact Ho]|].
    eapply hw_of_wc; [exact (proj1 Hwa)| exact Wh].
Qed.

End CloseH.
