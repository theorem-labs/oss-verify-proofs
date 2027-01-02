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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzInst Require Import GzSt GzModels.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzDP Require DP_Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require Import MOwn MHandle MApiS MOkP MOkPP MUniqA MUniqW MUniqIW MUniqCW MHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require MUniqHW.
(* the rows' handle invariant takes the instance's
   inflate state invariant [gm_isinv] *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require Import MIsInvInst.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzMW Require Import MWarm MWCompTop MWApi MWInst MWInstG MWUniqW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_MWRowsGUW () := KReplay.lz_vm "#$W|C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit4GzMW7MWUniqW<uw_puts_w_ok!s|_6GzInst8GzModels3GDS!svqI!sv`3GzM:MIsInv!s~$gm_isinv!tro;gm_strerror!s~o:gm_d_init2!s}o<!s}$deflate!t~ureset!v}sd_params!s~o8!s~$end!uzsi!wzyi_in!wzxi!wzu!|v$!vzc4GzMW9MWRowsGUW9gm_dvali!wwtdblocks!vvt!s}&:!uyl7!s-&<gm_u_dinit_w!w%sb_len!#6rb7MUniqIW;i!su$_inst!twn!~r$def_blk!s}sres!s}r9!#8o'!s{d6MW!y~$mi_d!#:fb!sw4live!swk7mi_dbudK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes4list01I46Stdlib9micromega:ZM!s1';ZArith!v3$00I!srA0K!sr56VarMap1!t8$!v5>0I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!xW?!u'$1!uj<8B!t\&C!xy@CZ!sT$Checker_sound!tB25Logic2eq!x[/!t\3bool00K!sFA!sf3!t$,0!ttA=!tt0C!yk<4fin!}_A1C5!sc&6!{k%6BinInt1Z2le!zNF5!u983and00!#3xc7!#3x$G7gm_HDEF!swl9gm_HQUIET!zXE5!sIE3!vc<3mul!sC=add!uIqRESET!syl8gm_DINI!sxhUniqW>uw_printf!#QVc4Spec4Prog4bptrI!sq^2Gz6GzDefs4gzst!zwa!#D^%4GzSt4g!thb!ss/3GS!tib3GzM6MUniqA2wh!#4J;6option01I4ELinuxProcessSemantics?!s<25State5Model!tpe8MHarness3hci!z8d5MWApi8hd!#B4$I!tkaW9DInstance6dstate!#5<e9MWCompTop6obou!#Mq`3GzM5MOkPP5progfI!#Kj]3Lib5ITree3Exc3exc!#AS>prod!sF>!yl'!vN`2Gz7GzClose7gzclose!#3Jc5Monad1M!~Sk5gzopsC!#;]68eq_ind_r!#8a<eqbC!#4yg6g_mode!ssi7GZ_READ!steRead9!x%&_r!xzeWrite!sw+w!vw<6eqb_eq!|ic!#R\$CW@prog_!u>+!#TZo;u_iend_w_gm!#DoA2!xMi8GZ_WRITE!v=eHandle5h_own!#8Xk4CAPV!uai4g_f!#6_eApiS5fd_o!u[m3GZP!#J-9x00!#<zP7FdEntry00I45stdpp9bitvector;definitions2bv!#Kk-!#J>3N02!#5mj6gs_fdsC!u>P9fd_insert!zXeDriver7md_fds0C!v6@7Z_to_bvC6!t|I3Sys2Fs5Namei8fs_under!#9Hls_fs!{fb;GzContracts7gz_used!}WmKMAX!#:s<opp!}ti5x_pos!sri3g_x!#5Fj4f!#e0e4MOwn5own_gC!#8E:3a!via!u'0h!#d;a!ss1!#O6b!#H|+7h_ok_wa!suj5wa!#{Rh!}C$8wr_roomb!#Y/=t!t;k9WFILE_!|k64Znat5Nat2Z9is_nonneg!#A4<of_nat!sF<>pow_po!snD3pow!#:B74True00!s_<:pow!t'&!#f%A2K!#^8?!#f%/2!#akC5Psatz06!sOK5!sOK7!sOK2!uf<3nat!sEC1!v+N1!#hg?3!sD@2!#`yE8!#V0C!slG!#g2E7!sIE2!#gUH1!t_F3!x8K3!te>3Pol!tc8!sG0!shD1!#:yh6g_seek!ssmkip!#?enPOS_MAX!#8-c!#Y0+3skp!y%I5!tDd!#cS&!#Oj0w!#Ojo!#~Fz;u_d!#Pj&!#>9b!#\U$4prog!sqc!#bt$W2hwK!#me;1!x#l8hw_of_wc!#ZC75proj1!zZn5wc!#ARf6MWZero4wsrc!}Coroom!tng7MWWrite5wflat!#F@;4neg!#]yb5GzOps4gretK!#bn@!#6Oi>Z_STREAM_ERROR!u5h5gbi!#fj`!#^@,?gz_seek_pending!s}j7gz_com!#N|i8Z_FINISH!sui6g_siz!#chi8g_direct!#sOk_z!#ibc!#Q`&s_z!vQmtrm!}5junr!sph6g!$BLc!|d-fre!y&j5b_ptr!srjg_out!sri4g_in!vLh8gz_!$Kdc!tg-Z_OK!#Wb<fst!{,lpath!#sr;3sum!}3d!v@%7c_!#smc!#Hg1lf!$0`?3!z/l!$?=a!sr,7Z_ERRNOK!#UQ<!#<W_!#ph+HW:u!w8&_w".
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
  intros d inb ao fl. unfold gm_d_deflate, GzModelsRS.gr_d_deflate, DInstance.gd_deflate_of. cbv zeta.
  lazymatch goal with |- context [match ?e with _ => _ end] => destruct e end. reflexivity.
Qed.

Lemma gm_dres_blk : forall d, dblk gm_dblocks (gm_d_reset d) = dblk gm_dblocks d.
Proof. intros d. reflexivity. Qed.

Lemma gm_dpar_blk : forall d ao l st, dblk gm_dblocks (fst (fst (gm_d_params d ao l st))) = dblk gm_dblocks d.
Proof.
  intros d ao l st. unfold gm_d_params, GzModelsRS.gr_d_params, DP_Bridge.gd_params_of. cbv zeta.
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
  intros lv st S s0 W0 N0 L0. unfold gm_d_init2, GzModelsRS.gr_d_init2, DInstance.gd_init2_of, gm_dvalid. cbv zeta.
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
Proof. apply uw_putc_w_ok with (DK := 12); rows_guw. Qed.

Theorem guw_puts : uw_puts_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsGUW ()) [] "##5rp%1p'2g0000p,4CE__g001Fg002Vg003fg005:p,9vsnprintfg006R!sR&O1g007ig009Bg00:Yg00<1!sC/=F!s4/>]!s4/@6g00AM!s9+p,5gfuelp,2nsg00Bbg00D7g00ENg00Feg00HEg00IZg00Jng00LEg00M\p,2NSg00!s}$PBg00QSg00RcS10g00SAS11Q11g00SfS12g00TKS13O1O1S14!s,%5g00U0S16g00UPS17!ss$V<S18Q!s3'\S19g00W:S1:!s8$WXS1;Q!s3&X6S1<g00XZS1=!s;'YES1>g00YdS1?Q1?g00ZDS1@g00ZdS1AQ1:g00[OS1BQ1:Q10Q!tf$2g00\2S1CQ!s>&5O2S1DO4g00\YS1EO7g00]9Q!t8&Q1@O2S!x#$][f0f2g00^Mg00^gS1Gg00_GS1H!s}$_gQ!s8$`Af0f2O2Q1HO3dg00`m!t[%aLS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00ajS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+bF!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+bjQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00cEg00dVp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00ei!wf-!uc%!y#&S!zm$fL!s@$RQ1DO3O3!u$-QO2!t}Eg00foQ1Sg00gLQ1P!zN$O2!sd$!wR-gig00i<!#4:'O[o").
Qed.

Theorem guw_fwrite : uw_fwrite_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. apply uw_fwrite_w_ok with (DK := 12); rows_guw. Qed.

Theorem guw_flush : uw_flush_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. apply uw_flush_w_ok with (DK := 12); rows_guw. Qed.

Theorem guw_setparams : uw_setparams_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. apply uw_setparams_w_ok with (DK := 12); rows_guw. Qed.

Theorem guw_printf : uw_printf_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsGUW ()) [] "##5rp%1p'2g00jNp,4CE__g001Fg002Vg003fg005:p,9vsnprintfg006R!sR&O1g007ig009Bg00:Yg00<1!sC/=F!s4/>]!s4/@6g00AM!s9+p,5gfuelp,2nsg00Bbg00D7g00ENg00Feg00HEg00IZg00Jng00LEg00M\p,2NSg00!s}$PBg00QSg00RcS10g00SAS11Q11g00SfS12g00TKS13O1O1S14!s,%5g00U0S16g00UPS17!ss$V<S18Q!s3'\S19g00W:S1:!s8$WXS1;Q!s3&X6S1<g00XZS1=!s;'YES1>g00YdS1?Q1?g00ZDS1@g00ZdS1AQ1:g00[OS1BQ1:Q10Q!tf$2g00\2S1CQ!s>&5O2S1DO4g00\YS1EO7g00]9Q!t8&Q1@O2S!x#$][f0f2g00^Mg00^gS1Gg00_GS1H!s}$_gQ!s8$`Af0f2O2Q1HO3dg00`m!t[%aLS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00ajS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+bF!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+bjQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00cEg00dVp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00ei!wf-!uc%!y#&S!zm$fL!s@$RQ1DO3O3!u$-QO2!t}Eg00foQ1Sg00gLQ1P!zN$O2!sd$!wR-gig00i<!#4:'O[o").
Qed.

End RowsGUW.

(* ------------------------------------------------------------------------- *)
(* inflateEnd / deflateEnd from the warm heap (PROG_G's UC_CLOSE_W) *)
(* ------------------------------------------------------------------------- *)

Section CloseI.
Context {CE__ : Ceiling}.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.

(** inflateEnd frees its blocks.  zlib 1.4: GzModels' inflate is IRealS's, whose state holds
    its window (when allocated) besides itself; inflateEnd frees nothing on a bad state, else the window, then the
    state (distinct: MUniqCW's [u_iend_w] at 1.4). *)
Lemma u_iend_w_gm : u_iend_w gm_iblocks gm_i_end ns.
Proof.
  intros i S s0 W Hin ND. unfold gm_i_end, GzModelsRS.gr_i_end, IRealS.gi_end_of.
  unfold gm_iblocks, GzModelsRS.gr_iblocks, iblk, IRealS.iblocks in Hin, ND |- *.
  lazymatch goal with |- ospecP _ _ (if ?b then _ else _) _ => destruct b end.
  { apply ospecP_ret. intros s mo ->. exists S. split; [exact W| intros x Hx _; exact Hx]. }
  destruct (IRealS.ii_w i) as [w|] eqn:Ew; cbn [map ablk fst In] in Hin, ND |- *.
  - (* the window, then the state *)
    apply NoDup_cons_iff in ND as [D1 _]. cbn [In] in D1.
    apply (free_bindP ns S s0 w _ _ W (Hin _ (or_intror (or_introl eq_refl)))). intros s1 W1.
    apply (free_bindP ns _ s1 (IRealS.ii_s i) _ _ W1).
    { apply in_in_remove; [intros E; apply D1; left; symmetry; exact E| apply Hin; left; reflexivity]. }
    intros s2 W2. apply ospecP_ret. intros s mo ->. eexists. split; [exact W2|].
    intros x Hx Hn. apply in_in_remove; [intros E; apply Hn; left; symmetry; exact E|].
    apply in_in_remove; [intros E; apply Hn; right; left; symmetry; exact E| exact Hx].
  - (* no window: the state *)
    eapply ospecP_bind with (Q1 := fun _ s _ => s = s0); [apply ospecP_ret; intros s mo ->; reflexivity|].
    intros u.
    apply (free_bindP ns S s0 (IRealS.ii_s i) _ _ W (Hin _ (or_introl eq_refl))). intros s1 W1.
    apply ospecP_ret. intros s mo ->. exists (remove cptr_eq_dec (fst (fst (IRealS.ii_s i))) S). split; [exact W1|].
    intros x Hx Hn. apply in_in_remove; [| exact Hx]. intros E. apply Hn. left. symmetry. exact E.
Qed.

(** deflateEnd frees its five blocks, each live once. *)
Lemma u_dend_w_gm : u_dend_w gm_dblocks gm_d_end ns.
Proof.
  intros d S s0 W Hin ND. unfold gm_d_end, GzModelsRS.gr_d_end, DInstance.gd_end_of.
  unfold gm_dblocks, GzModelsRS.gr_dblocks in Hin, ND |- *.
  cbn [DInstance.dblocks dblk map fst] in Hin, ND |- *. unfold ablk in Hin, ND. cbn [fst] in Hin, ND.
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
  ltac2:(KReplay.run1z (kr_t_MWRowsGUW ()) [] "#%Ndp%1p%2p%3p%4p'2g00V<S10g00kfS11O1g00W:S12g00m1g00n>S13g001FS14g002VS15O3S16g00oKS17g00bjS18g00ajS19g00aLS1:f2O2Q19f2g00RcS1;g00SAS1<g00TKS1=O1O1S1>O2S1?O2g010YQ14Q15g00D7S1@g00ENS1Ag011cS1BQ16f2O2f1O6Q17g012ES1CQ!tI$_gS1DQ17f1f4O3g013;S1Ep,4CE__!s}+3fS1FQ1@Q!s{$4Hg015XS1GQ13!uq$O1S1Hg00PBS1Ig00QSS1JO4S1Kg016kS1LQ!sS&Q15Q1JQ!uL%fS1MQ!s%&<Q!uP'NO1S1O!s2%PQ1;!sE'<!s/'M!sQ+QO1S1RO1!s$%S1SO5S1Tp,2OBp,4WMAXf7f6Q!uy%5O2f1f0O?O2S1UQ18Q!up%2f5O3Q!uk2Q!uf'Q1KQ!sy28f7!sy&6O2f2f1O?g018=S1Vp,2nsg019Ig01:YS1WQ1Wg01;9Q16O1S1XQ12O2S1YQ17O2O1S1Zg01;[S1[g01<jS1\Q17O1Q13!wD'1>3!wV35:S1]p,9vsnprintfg006RS1^!sO&!w[$7iS1_g009BS1`g00:YS1ag00<1S1b!sO/=FS1c!s7/>]S1d!s7/@6S1eg00AMS1f!s?+O>S1gp,5gfuel!v0&7O2f3O8f2O4f0!w#&4f7!yq$?AS1hQ17f8Q17!w7O<f;!t,&:O2S1if0f5O?Q!w5&Q1ZQ1[Q!vW3Q!tj4;!{j$8f6O4pB1000i201spB0120!t]O;f:!sx&9O2f8f4!xn$?_S1jg01@<S1k!tT+f:O4g01AIS1lO2g00^gS1mg00^MS1nQ1mf0O2S1o!vI$mQ1jQ!sc/;O4Q1lO2f0O3!sE$!sK7=O4S1p!sN-!v5-m!v5%Q1YO2S1qf1g01BW!vJ7!uH&>O2S1rO6g01CgS1s!vuArO7n010!s#$20000f=O1f9O4i212EmpB1121f1!u-9<!uS&S1tg00_GS1uO3Q12!s%$8!sZ+!}j$2Q!sC%DQ1!}$%3!x0%S1v!s;&1!ur%!s['2f1!s[&S1w!sR%Q1w!sR&3f2!sg'g01E8!t1%f1n20!uD'1!uE$!y:$21m!y:$2i231n!s1$3S1x!tx'v!u\$2!s+$3S1yf0!u\0>O4S1zQ1lf1!u7'Q!s6$!{y$EX!z42!z1%!~:0Q!~5-Q1_Q1`Q1aQ!}y-Q!}t-Q!}o-Q1eQ!}e-!#4J&G1!s9&!s7$O2f?f>f0f<f>f:Q1nQ17f>O2OIpB2121i241H!s1$4!uq$!x;+tg01HHS1{O3!xH$pg01HhS1|O2!sF$!{9/zQ1|!{+B@O4!sK$S1}!{+4s!~;FAO2S1~f@O8f<O4i252Ew!wZ$5!z>;?!t@'20!yt&xQ!x,4AO4S21Q1|!x,-!s6$O3Q18g01J7S22!x38KQ1FQ1TfDg01KE!#3H-O2S23!u-&BO2fAf=O=!{Z'2g01LSS24!tS,BO4!#;N&!#;?$25!tM'M^S26fAQ25g01NjS27!s@'P7S2!s-$QS29Q29!t'$0!#:,$QIg01QlS2:!#<H&!s%/!t2&;O1S2<!#<I%2=O1S2>O1Q29O2O1S2?g01RJS2@fBO1g01SYg01TQg01UaQ2>Q25!x`%S2AO3i261e!yV$6O!~<,g01VGS2Bg01WES2CfAO1Q27O2Q!yl%8Q19g01XSS2D!v+0g00foS2EfCg01YfS2FO2!s~&9g01[4S2GfC!te$[QS2Hg01\]S2I!sk0O1O2!}G'k!w32!xM$9g00gLS2Jg01]gS2KfB!uL$Q!#@]4PQ1SfCO6O2Q2J!xY$Q2EfD!x^+O2O2!#3w$!s2%!s$%!{KTCO2fBO8f>O4f8Q!z6BFQ!y{+DO2fCf?!y{$g01_4S2L!sb&g01`?S2MQ11g01`\S2N!su1!sg$EO2S2OO5fGO3fDf@O4g01aiS2P!sS'!{T+Q2OQ23O8!{6+Q!{1/FO4Q!z|&Q26fEQ25Q!zr&Q28Q!zh+2?Q2@fFO1Q2AO3!yP4Q2BQ2CfE!yF5Q!yA/!t<$EfGQ!y7/Q2GfGO1Q2HQ!y$/F!y$<F!y$,Q2JQ2KfF!xv@G!xv3H!xvsGO2S2QfFO8fB!#@[&f0Q!xC+Q!x>$Q!x922QO5fIO3fF!{K$!x&5G!t,&HO2!x1>I!x11H!x1AI!x1BH!x1B!t<$EfJ!x14J!x15I!x1<I!x14I!x1@J!x13K!x1D!vI7J!vI1I!vIAJ!vIBI!vIB!t<$EfK!vI4K!vI5J!vI<J!vI4J!vI@K!vI3L!vI@!{RTKO2fJO8fF!#Jp'!w&1L!w&1L!w&AM!w&BL!w&BM!w&%N!w&4N!w&5M!w&<M!w&4M!w&@N!w&3O!w&B!v%$M!v%AN!v%BM!v%BN!v%%O!v%4O!v%5N!v%<N!v%4N!v%@O!v%3P!v%>!z'TOO2fNO8fJ!z'$26fO!vbAQ!vbBP!vbBQ!vb%R!vb4R!vb5Q!vb<Q!vb4Q!vb@R!vb3S!vb@!uo7R!uoBQ!uoBR!uo%S!uo4S!uo5R!uo<R!uo4R!uo@S!uo3T!uo<!yQTSO2fRO8fN!yQ%!vP4T!vPBT!vPBU!vP%V!vP4V!vP5U!vP<U!vP4U!vP@V!vP3W!vP>!uG1U!uGBV!uG%W!uG4W!uG5V!uG<V!uG4V!uG@W!uG3X!uG:!xoTWO2fVO8fR!#:G'!v$'W!v$BY!v$%Z!v$4Z!v$5Y!v$<Y!v$4Y!v$@Z!v$3[!v$<!u$4Z!u$%[!u$4[!u$5Z!u$<Z!u$4Z!u$@[!u$3\!u$8!x$T[O2fZO8fV!x$%!ua1\!ua%]!ua4^!ua5]!ua<]!ua4]!ua@^!ua3_!ua:!t\'_!t\5^!t\<^!t\4^!t\@_!t\3`!t\6!w=T_O2f^O8fZ!w=+Gfa!u=5`!u=<a!u=4a!u=@b!u=3c!u=6fI!#M05a!u%&b!#M0%g01c6!sK'F!uN,HQ1I!t>-fcQ23fQf0O>!#T$$dES2R!s^'!sS&fcO6!#6:'g01eRS2Sfb!#Fc/cO4S2TQ1:O3!#]B%8!uk,bQ2T!uk&4!uf0c!uf%3O2g01fcS2UQ23g01g?S2VO2S2WO!#=y+!te4d!te-Q2Sfc!t`0dO4S2X!t`:cQ2X!t`8d!t`+Q!tK%!yKTeO2fdO8f`!#<U$!u+4f!u+2f!u+0gO4S2Y!u+:fQ2Y!u+8g!u+5!t0-g!t00hO4S2Z!t0:gQ2Z!t08h!t01!v4TiO2fhO8fd!#9r-Sfi!ti0jO4!tf:j!sN0kO4!ts8k!ts3!sh-k!sh0l!sh:l!sh/!u[TmO2flO8fh!#36'!tI$m!tI0n!tI:n!tI/f>f^O1!si,o!#3=?p!#3=2q!#3=/g01hQS2[!t|'!t#%1:g01i6S2\!s>,O2S2]g01iVQ1>Q1;!#zl&!s%+!#eP%^!s,%_O1S2`O1S2aO2S2bQ2UQ1:Q1>O2!t0%Q2aO2!s<%g01j>Q1>!s9$S2c!#4|&!s+%S2d!sX&1>O2S2eg01j[S2fg01k7!s]%!#pc$!#oY$72HapB0127S2gQ2eQ2f!t@'!t$+S2hpB1!sI$ip-0Q12!s%/g01k[S2jg00UPS2kg01l;S2lg01lgS2m!sI%mPS2n!s1%n9S2o!sb$;!#~%,<Q2^O1S2p!#}z&O2Q!sX+bS2q!s1%oKS2rQ!s%-g01ojS2s!vg%tO1S2uO1S2v!wK%wQ!s`$Q2uO2S2xO3O3Q!tb$!t'%Q!sG,sO2S2yO3!s?'!tq/!s%~!s%l2=!vX+!s$~!s$%S2z!s3+!vh+x!vh'tO2S2{O3!s$%g020IS2|O2g00U0S2}Q2kO1O3Q10!s0$g0215S2~!sb$~!xU$0V\S30Q12O1f!s;+21SS31Q12f4O2S32f5Q!sJ&O4O4f1!sN%!s:'f3!s6'!sY$5O2S33!sY1O4g00WXS34!s9$g0221S35g00XZS36!s;&0YES37g00YdS38Q38g00ZDS39Q35Q!sL&Q37Q!sB$Q39g00X6S3:!sB:ZdS3;!u[%[OS3<!y|$:O2S3=g00\2S3>Q!s<&>O2S3?!tt$\YS3@O7g022US3AQ38O1!tN<237!s?7O5Q!s`+!tl8Q!tg$Q3=Q3>g023[!s4$?Q2:Q2`O1O3S3BO4Q3@O7O8O8S3CQ!tYA!t6@g024>S3!#Cq$<Q1NO1O!s;$aS3EQ!s>&OO2!t@&S3F!t<Bg00bFS3G!v3:5HS3H!sB7f7O6!v0B!t[%=O2S3IQ3>Q3?!u~'7!uya0fLS3J!t2$J!s7%eiS3K!s7$!xs%SO2S3LQ3=O3Q!s?0;Q1MQ2;!}E$3MO!s>/NO1S3NO2S3OO3!s^22!{p$P!sT'PO2S3QO3S3RO3S3S!uT$!wZ+=O1O2S3T!ud&!ub_!uW%Q3B!tv,2;O1S3UO2O3!tE-M!tE+V!xi+W!zxJ!u^%IQ3T!sy&!s7%?!s7$!zy-!s$%g00]9!su,9O2S3Xg00][f0f2Q1nQ1mQ1u!#KW%mg00`Af0!$<d$uO3dg00`m!u&$:f1O3O4S3Yi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;i2<4__x2!s4$<i2=4__x!#\5$=i2>4__x!$&y$>i2?4__x5!s4$?i2@4__p!sl%@!#=94Q2eQ2h!#=c%3Z!#Mv$f4!$:l$8f7Q1?!#?O$2J!s%$EQ1SQ1:O2Q2EQ3MQ3NO2!s3%25!yI&[O2S3\f4!s^,cQ3UO2f6O2S3]!s;$Ef5f6!s^%1>f6!#N7+!s+>12;!s+$<!s+$=!s+$>!s+$?!s+$@!#D>$1:fvO2Q1|!#P4/uO4Q!#Bd-!#CC%fvf1fcfsp,3WC5p,5GFUELO;i2A7__arith!wT$Ai2B6__sat6!s6$Bi2C!s6%7!s6$Ci2D4cstr!s4$D!uZ&r!#DQ'!u_%!#D`,Q!#DY/2]Q2bQ2dQ2gQ!#B#6!wo$jQ2kQ2l!#@20!#?q&2z!|#%^!#AP&25l!s-%6UQ!}i,g0276!s>%7WS3_!sd&!|e%Q1=Q!s9&:O2O4O3O2S3`Q!#AR6!#A9~!#A9v!s%,M!sA@MQ2_!#66$a!#@j53b!s;5!s$~!s$/!w@'3`Q!#Aw$!wV0!xf'!sE$y!wu>M!s%@!v4=!s%~!s%D!w{D!u&~!u&K!yE7!s$iS3c!sKE!s$~!s$7!#M94rQ2s!#40$d!z<%!#3,~!#3,~!#3,,!s%><Q!w\~!w\Y!~i+dQ!wJ%!s$'Q2|O2Q!#Mr3Q!#Mm,!#L~&2f6!#Lt+!#Mu&Q33!s=/!#MfC6O2S3e!sY1O4Q!#Ma%!#DO;!#JPDF!#E;f!#D0$S3f!#D3,D!uy$<O2S3g!#EZ+3bO1S3hO2!#DN'!tND!#K#7Q!#Jz98!#JzCg!#JoR!#G3J!us%B!#Fu3Q3XQ3Y!#Ew$!#Ek$!#Eb$!#EZ$!#ER$!#EJ$!#EB$!#E:&E4__x6!s4$E!#E@;12Q!#E7'5f6!#kx&f2f3O2S3iQ2Ef5Q!w7$2Q18f9Q19f6Q1>!s7$!#Dg%J!#Dg$S3jQ!#]v2!#DcWE!#Di1w!#Di4vO4fw!#Dk/Q1!#IR$jg0288S3!sS1!#GE$1:g029ES3l!sC0!$RH0!#oL2vO4O1f1fdfIft!#Ed'<!#EY$!#EO$!#EE$!#E=,J!sk3rO4O1S3m!tt+Q!to/r!to,Q!tj/r!tj3O2g02:RS3nO2e!t8&3mg02;e!sY+3O2Q3nO2S3oeQ3o!#FS>!|q$!#42$!#40'!#36$1O2!~{D!{4@!#QP$I!}[4!s[@R!s[0!{aC!vg$9Q3\!$VE$9Q3[f1!z=-12;f0!#IU%!#Jj$O2!w|?3!#|U+Q1h!v:$5!s+$U!#N#&Kft!t:%!#h]8uO6O2Q3[O2Q2VO2i2F1z!ty$F!wKC!s%8!#J{2w!s/'!#=t$vO2!s7'x!s/&3d!#E?%!#9YQef8!#9Y6!#9@%4!y&&8O2!#9`/!sL18!sL&7O2O4f3Q33!#9XG!x~F!#Vf$QO2S3p!#X$g!#9W$gQ3pO3S3q!#Vx0p!#9PL!#7uE!#:~$!#:j$^O2S3rQ3q!t0j!v6%RO2Q!#_g'2p!#_g'!#=-fr!v6'P!v6%3g02=4S3sQ!#[3'!~8JJ!v2'RO3Q!sf/!#;-b!#:~$i2G4__x7!s4$Gi2H4__x8!s4$HQ!|n;!#38$3!#Xa%Ef6f4!#XL'4!#;7$9Q3iQ2Jf6Q2Ef7f5!#}+&DQ12f9f:O3!~|%f8!#Yd$!{d$2!#Y<$UQ2JQ3j!~n$f7!#;]kG!s+$Hf0!#;Y2xO4fyp,!$\{+Q2V!#4X:xO6Q2KfwQ25O2f4f6f7ffp,3CAPO=!#5z$i2I7!#YC$0!s7$Ii2J!s7&1!s7$J!#68%!#x2-tO4S3tfWO6!#64/sQ3t!#65<t!#650g02=[!$XN1!$dey!#78$!$dm%0Bb!$u_&2?5!$dx'!sJ-O3g00HEg00IZg00Jng00LEg00M\p,2NS!$,<,!#Mt$QO1O1S3u!#<S4!#63$!#5t+!|K@!#gO'!#[X$!#n0'3uO2S3v!}@+!|N9Q19!sc'!sX$f!x>%AQ3N!tfEG!#3BU=!tp$O!te+!sS@O!sS0!u<?8!#D<$Q3N!}P&N!#co%!uG'g00cEg00dV!#C+&!yw%!wDb!uE%Q!w+G:Q1P!w#-!tFa!#6x'!#6:$QQ3v!#m4$>Q3L!t\F!#f}$2!|t$3u!#4f$S!vL0gig00i<!{w+g02@M!$mY1wfuftfcf>f:f2f0Oci2K4Hc!#j>%Ki2L3W6!tD%Li2M4Hpos!s4$Mi2N3Hiw!s3$Ng02AdS3wQ17!$,1%YQ17Q1C!xF$!$1&$7f1frO3!$^'B!$,I$sO2S3xO5fuO3f1f0O4O2g02BoS3y!sU03xf1O6O2i2O3mo'pB012Oi2P2s!s2%P!$-aHqO2O7O5f0fqfmg02D9S3z!u0,qfqO3S3{!u3IrO2S3|O5ftO3fqfmO4S3}O2Q!u13|fqO6Q3zQ3{Q3}!$qy%qO2fZO4g02DT!t&1!$6$&rfqg02Efg02FA!sI'!sC+O6Q18g02GR!#JQ+!s8%H_!#KY1!}%+m!v{$J2!#K'-!}1$;O3foO;O4O3i2Q2HP!x]$Qi2R4Hfl3!s4$Ri2S3_H0!w5$Si2T2_H!s2$T!$wE$!$wC/!s/&!sF$4i2U2!s^&U!sREV3Hw!$/C$V!sS+1!sS3i2W4Hok'!th$W!s+%i2X3Hfl!sa$Xi2Y2Hx!s2$Y!sm=!tB'Z5Hused!s5$Z!sUC!uw%!sLHT!tIE[3Ho!$zS$[!sSE\3Hf!tt%\!sSE]3Hok!s3$]i2^2Ho!s2$^!wH21!s_3!sF'1!t#62125!s+$!uU%5!$:h&0!$MP%hQ1mQ1{!s+$!%$t0qg02KAS3~f0O1g02K_S40!%$v8Yg02LiS41Q1XQ12Q1~g02MIO4O7g02N^S42!s_9WQ16Q12O2S43!sm%Oi!~r?fAO7Q43!s_+Q1qf0Q!t+:!sy'Q@!sy@1g02ROO8!s~L38Q1YQ!%+7'38O2S44Q3~!#XR$S^!~',1!#V^%O1!ss>38Q1mQ44!se%Tk!se5!sc@g02V:!s:&44g02WG!s4%g02XQ!ss0O3g02Y^!sr:O6S45!t9;12!t9%Zh!sE7f0O!vU$!y7:38Q3@O7S46!$;U$O9Q45i2_1xi2`1di2a1i!{E$12_0003001112`1012a!tE%\4S47!t&7g02]?S48Q13g02^K!uf,2O4O2O!t@-6!#Zq,100Q38Q!sz9Q!su'_W!suR!vZ:6!zG%`b!vZ82g02b0S49Q3AQ1!#Ud%1O8Q16!zAA!u4:1B!u4%c;!s=$!sw%g02cX!uD,0!#zo$O6!u,=g02deS4:!#Ns$O2S4;!u=%eD!tE8!#KU-1O4O6Q4;!u6`fQ!wD4!t|$!#43:Q!#4-'3AQ16O1Q!u3'Q12f!#c-+f6g02g^S4!$1/&g02h<S4=!t=,7O4!sU,9Q!sP+Q!sK/:O4Q49!#a^0!s41g02iHi2b2rc!{E&b00021012F!s'$O4O7!yh'pB012b!s-$!s6$i2c2g!$-S$c!s</d2x0i2e2g2i2f2r!#8f$12d!#8F$12e12f!s\$_O9i2g2g1i2h2r1!sN3g12h!sN'!u,01f@O1!%1i$i1b!sI$ig02jVQ1}!~G%!$K+Q@O2f?O8f;O4!%-0$5n0112i01!|I$1f0O1!#:H,i!sJ$1!sJ:!s+%i!%?QNif9O8f5O4ei2j2Hc!t-$jf5f0!~-$!#<0,!#@r<k2m!#<|$!#=6$0Q!#Gy7U!sI0!%A9G3!#F^$ei2l2W!wW%li2m2H!u}%mi2n2s!tU%ni2o1g!s1$!tZ%ai2p1Y!s1$pg02k!%-<2!%Ag/!#T{~!#T{&!#XT-OGeo").
Qed.

End CloseH.
