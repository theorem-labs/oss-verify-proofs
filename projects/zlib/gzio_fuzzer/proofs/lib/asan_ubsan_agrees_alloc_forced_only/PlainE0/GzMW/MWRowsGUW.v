(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Prog Malloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require DP_Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MApiS MOkP MOkPP MUniqA MUniqW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MUniqIW MUniqCW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require MUniqHW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWarm.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MIsInvInstL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWCompTop MWApi MWInst MWInstG MWUniqW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MWRowsGUW () := KReplay.lz_vm "#$tbC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4GzMW7MWUniqW<uw_putc_w_okC:!t4m7PlainE06GzInst9GzModelsL3GDS!t7~!t7/I!t7x3GzM;MIsInvInstL8gm_isinv!uL~!uL,;gm_strerror!t?~!t?,:gm_d_init2!t>~!t>,<!t>$deflate!uX~!uX3reset!x1~!x11d_params!t?~!t?,8!t?$end!vm~!vm1i!yG~!yG7i_in!yG~!yG6i!yG~!yG38!t>$!x-z4GzMW9MWRowsGUW9gm_dvali!yC~!yC2dblocks!x%~!x%2!t>&;!vk~!vk%7!s-&<gm_u_dinit_w!x3~!x30b_len!#;Gz7MUniqIW;i!t5$_inst!uO~!uO';gm_ddef_blk!t=~!t=0res!t=~!t=/9!#=r'!#Cvs6MWInst8mi_dsinv!t/~_dlive!t/{7mi_dbudK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes4list01I46Stdlib9micromega:ZM!s1';ZArith!vC$00I!srA0K!sr56VarMap1!t8$!v5>0I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!xW?!u'$1!uj<8B!t\&C!xy@CZ!sT$Checker_sound!tB25Logic2eq!x[/!t\3bool00K!sFA!sf3!t$,0!ttA=!tt0C!yk<4fin!}_A1C5!sc&6!{k%6BinInt1Z2le!zNF5!u983and00!#S:vInstG7gm_HDEF!t/|9gm_HQUIET!zxE5!sIE3!w'<3mul!sC=add!uY~m_HRESET!t1|8gm_DINIT!#Y3~_puts!#Y3$!t4{>uw_fwrite!t6~iqW=uw_flush!t5~iqWAuw_set!#R]$!#\e{!#CO6par_bl!wo~uw_printf!v`uSpec4Prog4bptrI!t%n2Gz6GzDefs4gzst!#66p!#N>%4GzSt4g!u0r!t'/3GS!u1r3GzM6MUniqA2wh!#<9;6option01I4ELinuxProcessSemantics?!s<25State5Model!u$u8MHarness3hci!{Pt5MWApi8hd!#Jc$I!u3qW9DInstance6dstate!#=[u9MWCompTop6obound!wHs5MOkPP5progfI!#50m3Lib5ITree3Exc3exc!#JJ>prod!sF>!zt'!v~p2Gz7GzClose7gzclose!#5Zs5Monad1M!#4Sz5gzopsC!#E+68eq_ind_r!#Ah<eqbC!#7Aw6g_mode!t'y7GZ_READ!t+uRead9!xy&_r!z&uWrite!t/+w!w_<6eqb_eq!#^K~iqCW@prog_!uf+!#`y~!#`y';u_iend_w_gm!#OVA2!yUy8GZ_WRITE!#6Hr7MHandle5h_own!#;p{4CAPV!v9y4g_f!#9WuApiS5fd_o!v3}3GZP!#Uu9x00!#@zP7FdEntry00I45stdpp9bitvector;definitions2bv!#WZ-!#V,3N!{$q!#8E-6gs_fdsC!uNP9fd_insert!{`uDriver7md_fds0C!vV@7Z_to_bvC6!u4I3Sys2Fs5Namei8fs_under!#<@|s_fs!|nr;GzContracts7gz_used!#3#|KMAX!#>3<opp!#3Dx5x_pos!t&y3g_x!#7Vz4fle!#4Hs4MOwn5own_gC!#;,:3a!wQq!uK0h!#V9q!t'1!#Yhv!#Nl$7h_ok_wa!t,z5wa!u2r!#3C-8wr_roomb!#gN=t!tK{9WFILE_!~[64Znat5Nat2Z9is_nonneg!#ET<of_nat!sF<>pow_po!snD3pow!#=&74True00!s_<:pow!t'&!#tXA2K!#lg?!#tX/2!#pBC5Psatz06!sOK5!sOK7!sOK2!uf<3nat!sEC1!v+N1!#w>?3!sD@2!#oPE8!#\pC!slG!#uaE7!sIE2!#v+H1!t_F3!x8K3!te>3Pol!tc8!sG0!shD1!#<Yx6g_seek!t'}kip!#B=~POS_MAX!#96s!#_p+3skp!yiI5!tTt!#l'&!#Tj0w!#Tj~!#Tj'!$7}~!$7}6;u_d!#V&&!#@Yr!#c}$4prog!t%s!#kL$W2hwK!#~+;1!y/|8hw_of_wc!#aK75proj1!|&~5wc!#DJv6MWZero4wsrc!#3C~room!#yDyWrite5wflat!#J0;4neg!#eir5GzOps4gretK!#kF@!#9Gy>Z_STREAM_ERROR!uUx5gbi!#p&p!#f0,?gz_seek_pending!t5z7gz_com!#TLy8Z_FINISH!t,y6g_siz!#l`y8g_direct!$#/{_z!#sbs!#W`&s_z!w9}trm!#35yunr!t$x6g!$Z9$!~dyfre!zBz5b_ptr!t&zg_out!t&y4g_in!w4x8gz_!$en$!u/yZ_OK!#^z<fst!|e|path!$#r;3sum!#33s!vp%7c_!$#ms!#O?1lf!$Ew?3!{G|!$U<q!t&,7Z_ERRNOK!#\Y<!#@go!#|0+HW:u!wx&_w".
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
Proof. ltac2:(KReplay.run1z_chk (kr_t_MWRowsGUW ()) [] "##5rp%1p'2g0000p,4CE__g001Vg003?g004hg006Up,9vsnprintfg008F!sR&O1g00:6g00;hg00=Xg00?I!sC/A7!s4/Bg!s4/DYg00F!sU,p,5gfuelp,2nsg00H7g00Idg00KTg00MDg00O<g00Pig00RUg00TDg00V3p,2NSg00W`g00YAg00Zbg00\BS10g00\`S11Q11g00]ES12g00]jS13O1O1S14!s,%5g00^OS16g00^oS17!tr$_[S18Q!s3&`;S19g00`YS1:!s8$a7S1;Q!s3'US1<g00b9S1=!s;'bdS1>g00cCS1?Q1?g00ccS1@g00dCS1AQ1:g00dnS1BQ1:Q10Q!tf$2g00eQS1CQ!s>&5O2S1DO4g00f8S1EO7g00fXQ!t8&Q1@O2S1Fg00g:f0f2g00glg00hFS1Gg00hfS1H!s}$iFQ!s8$i`f0f2O2Q1HO3dg00jL!t[%jkS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00kIS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+ke!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+lIQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00ldg00nEp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00oh!wf-!uc%!y#&SO2g010K!s@$RQ1DO3O3!u$-QO2!t}Eg010nQ1Sg011KQ1P!zN$O2!sd$!wR,11hg013K!#4:'O[o").
Qed.

Theorem guw_puts : uw_puts_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsGUW ()) [] "##5rp%1p'2g014mp,4CE__g001Vg003?g004hg006Up,9vsnprintfg008F!sR&O1g00:6g00;hg00=Xg00?I!sC/A7!s4/Bg!s4/DYg00F!sU,p,5gfuelp,2nsg00H7g00Idg00KTg00MDg00O<g00Pig00RUg00TDg00V3p,2NSg00W`g00YAg00Zbg00\BS10g00\`S11Q11g00]ES12g00]jS13O1O1S14!s,%5g00^OS16g00^oS17!tr$_[S18Q!s3&`;S19g00`YS1:!s8$a7S1;Q!s3'US1<g00b9S1=!s;'bdS1>g00cCS1?Q1?g00ccS1@g00dCS1AQ1:g00dnS1BQ1:Q10Q!tf$2g00eQS1CQ!s>&5O2S1DO4g00f8S1EO7g00fXQ!t8&Q1@O2S1Fg00g:f0f2g00glg00hFS1Gg00hfS1H!s}$iFQ!s8$i`f0f2O2Q1HO3dg00jL!t[%jkS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00kIS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+ke!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+lIQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00ldg00nEp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00oh!wf-!uc%!y#&SO2g010K!s@$RQ1DO3O3!u$-QO2!t}Eg010nQ1Sg011KQ1P!zN$O2!sd$!wR,11hg013K!#4:'O[o").
Qed.

Theorem guw_fwrite : uw_fwrite_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsGUW ()) [] "##5rp%1p'2g016Sp,4CE__g001Vg003?g004hg006Up,9vsnprintfg008F!sR&O1g00:6g00;hg00=Xg00?I!sC/A7!s4/Bg!s4/DYg00F!sU,p,5gfuelp,2nsg00H7g00Idg00KTg00MDg00O<g00Pig00RUg00TDg00V3p,2NSg00W`g00YAg00Zbg00\BS10g00\`S11Q11g00]ES12g00]jS13O1O1S14!s,%5g00^OS16g00^oS17!tr$_[S18Q!s3&`;S19g00`YS1:!s8$a7S1;Q!s3'US1<g00b9S1=!s;'bdS1>g00cCS1?Q1?g00ccS1@g00dCS1AQ1:g00dnS1BQ1:Q10Q!tf$2g00eQS1CQ!s>&5O2S1DO4g00f8S1EO7g00fXQ!t8&Q1@O2S1Fg00g:f0f2g00glg00hFS1Gg00hfS1H!s}$iFQ!s8$i`f0f2O2Q1HO3dg00jL!t[%jkS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00kIS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+ke!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+lIQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00ldg00nEp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00oh!wf-!uc%!y#&SO2g010K!s@$RQ1DO3O3!u$-QO2!t}Eg010nQ1Sg011KQ1P!zN$O2!sd$!wR,11hg013K!#4:'O[o").
Qed.

Theorem guw_flush : uw_flush_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsGUW ()) [] "##5rp%1p'2g018;p,4CE__g001Vg003?g004hg006Up,9vsnprintfg008F!sR&O1g00:6g00;hg00=Xg00?I!sC/A7!s4/Bg!s4/DYg00F!sU,p,5gfuelp,2nsg00H7g00Idg00KTg00MDg00O<g00Pig00RUg00TDg00V3p,2NSg00W`g00YAg00Zbg00\BS10g00\`S11Q11g00]ES12g00]jS13O1O1S14!s,%5g00^OS16g00^oS17!tr$_[S18Q!s3&`;S19g00`YS1:!s8$a7S1;Q!s3'US1<g00b9S1=!s;'bdS1>g00cCS1?Q1?g00ccS1@g00dCS1AQ1:g00dnS1BQ1:Q10Q!tf$2g00eQS1CQ!s>&5O2S1DO4g00f8S1EO7g00fXQ!t8&Q1@O2S1Fg00g:f0f2g00glg00hFS1Gg00hfS1H!s}$iFQ!s8$i`f0f2O2Q1HO3dg00jL!t[%jkS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00kIS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+ke!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+lIQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00ldg00nEp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00oh!wf-!uc%!y#&SO2g010K!s@$RQ1DO3O3!u$-QO2!t}Eg010nQ1Sg011KQ1P!zN$O2!sd$!wR,11hg013K!#4:'O[o").
Qed.

Theorem guw_setparams : uw_setparams_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsGUW ()) [] "##5wp%1p'2g019bp,4CE__g001Vg003?g004hg006Up,9vsnprintfg008F!sR&O1g00:6g00;hg00=Xg00?I!sC/A7!s4/Bg!s4/DYg00F!sU,p,5gfuelp,2nsg00H7g00Idg00KTg00MDg00O<g00Pig00RUg00TDg01;Mg00V3p,2NSg00W`g00YAg00Zbg00\BS10g00\`S11Q11g00]ES12g00]jS13O1O1S14!s,%5g00^OS16g00^oS17!tw$_[S18Q!s3&`;S19g00`YS1:!s8$a7S1;Q!s3'US1<g00b9S1=!s;'bdS1>g00cCS1?Q1?g00ccS1@g00dCS1AQ1:g00dnS1BQ1:Q10Q!tf$2g00eQS1CQ!s>&5O2S1DO4g00f8S1EO7g00fXQ!t8&Q1@O2S1Fg00g:f0f2g00glg00hFS1Gg00hfS1H!s}$iFQ!s8$i`f0f2O2Q1HO3dg00jL!t[%jkS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00kIS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+ke!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+lIQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00ldg00nEp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00oh!wf-!uc%!y#&SO2g010K!s@$RQ1DO3O3!u$-QO2!t}Eg010nQ1Sg011KQ1P!zN$O2!sd$!wR,11hg013K!#4?'O\o").
Qed.

Theorem guw_printf : uw_printf_w gm_dblocks gm_iblocks (hd_dsinv mi_dsinv mi_dlive mi_dbud)
  (MWCompTop.obound mi_dbud 23 105) (MWCompTop.wcost 5 23 105) gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset
  gm_d_params gm_d_end gm_i_init2 gm_i_inflate gm_i_reset gm_i_end gfuel ns gm_dvalid.
Proof. ltac2:(KReplay.run1z (kr_t_MWRowsGUW ()) [] "##5rp%1p'2g01=<p,4CE__g001Vg003?g004hg006Up,9vsnprintfg008F!sR&O1g00:6g00;hg00=Xg00?I!sC/A7!s4/Bg!s4/DYg00F!sU,p,5gfuelp,2nsg00H7g00Idg00KTg00MDg00O<g00Pig00RUg00TDg00V3p,2NSg00W`g00YAg00Zbg00\BS10g00\`S11Q11g00]ES12g00]jS13O1O1S14!s,%5g00^OS16g00^oS17!tr$_[S18Q!s3&`;S19g00`YS1:!s8$a7S1;Q!s3'US1<g00b9S1=!s;'bdS1>g00cCS1?Q1?g00ccS1@g00dCS1AQ1:g00dnS1BQ1:Q10Q!tf$2g00eQS1CQ!s>&5O2S1DO4g00f8S1EO7g00fXQ!t8&Q1@O2S1Fg00g:f0f2g00glg00hFS1Gg00hfS1H!s}$iFQ!s8$i`f0f2O2Q1HO3dg00jL!t[%jkS1If1O3O4S1Ji204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00kIS1K!u@'!u0$f0i237__arith!sN$3!sF$2Q11Q!wN'LO1S1MQ16!w5$Q!w=&Q19!uW&!w-+ke!ul,>Q!vt$Q1@Q1<!s=9A!v^$!vd%IO2S1NQ!vu,MO2S1OO4Q1EO7!siBO!s^$!sS'O7Q1FQ1J!v6%!v&%!uy+lIQ1KQ1I!t/$!s1$M!s1$O2f!sQ%3g00ldg00nEp,5GFUEL!v0'2Q1LO1!v2%P!vE-1!s/$!zl$!sE'Q!vLC!uHB!v$/PO2S1R!v$+!uQ9!uL'P!u?,!tQ`g00oh!wf-!uc%!y#&SO2g010K!s@$RQ1DO3O3!u$-QO2!t}Eg010nQ1Sg011KQ1P!zN$O2!sd$!wR,11hg013K!#4:'O[o").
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
  ltac2:(KReplay.run1z (kr_t_MWRowsGUW ()) [] "#%Ndp%1p%2p%3p%4p'2g00_[S10g01>dS11O1g00`YS12g01@?g01A\S13g001VS14g003?S15O3S16g01C9S17g00lIS18g00kIS19g00jkS1:f2O2Q19f2g00\BS1;g00\`S1<g00]jS1=O1O1S1>O2S1?O2g01DWQ14Q15g00IdS1@g00KTS1Ag01F1S1BQ16f2O2f1O6Q17g01FSS1CQ!tI$iFS1DQ17f1f4O3g01GIS1Ep,4CE__!s}+4hS1FQ1@Q!s{$Hfg01JFS1GQ13!uq$W`S1Hg00YAS1Ig00ZbS1JO4S1Kg01KiS1LQ!sS&Q15Q1JQ!uL$]ES1MQ!s%&<Q!uP'NO1S1O!s2%PQ1;!sE'<!s/'M!sQ+QO1S1RO1!s$%S1SO5S1Tp,2OBp,4WMAXf7f6Q!uy%5O2f1f0O?O2S1UQ18Q!up%2f5O3Q!uk2Q!uf'Q1KQ!sy28f7!sy&6O2f2f1O?g01MKS1Vp,2nsg01Ngg01PGS1WQ1Wg01PgQ16O1S1XQ12O2S1YQ17O2O1S1Zg01QIS1[g01RhS1\Q17O1Q13!wD'1TA!wV36US1]p,9vsnprintfg008FS1^!sO&!w[$:6S1_g00;hS1`g00=XS1ag00?IS1b!sO/A7S1c!s7/BgS1d!s7/DYS1eg00FIS1f!s?+O>S1gp,5gfuel!v0&7O2f3O8f2O4f0!w#&4f7!yq$U_S1hQ17f8Q17!w7O<f;!t,&:O2S1if0f5O?Q!w5&Q1ZQ1[Q!vW3Q!tj4;!{j$8f6O4pB1000i201spB0120!t]O;f:!sx&9O2f8f4!xn$V=S1jg01VZS1k!tT+f:O4g01X7S1lO2g00hFS1mg00glS1nQ1mf0O2S1o!vI$mQ1jQ!sc/;O4Q1lO2f0O3!sE$!sK7=O4S1p!sN-!v5-m!v5%Q1YO2S1qf1g01YU!vJ7!uH&>O2S1rO6g01[5S1s!vuArO7n010!s#$20000f=O1f9O4i212EmpB1121f1!u-9<!uS&S1tg00hfS1uO3Q12!s%$8!sZ+!}j$2Q!sC%DQ1!}$%3!x0%S1v!s;&1!ur%!s['2f1!s[&S1w!sR%Q1w!sR&3f2!sg'g01\V!t1%f1n20!uD'1!uE$!y:$21m!y:$2i231n!s1$3S1x!tx'v!u\$2!s+$3S1yf0!u\0>O4S1zQ1lf1!u7'Q!s6$!{y$]6!z42!z1%!~:0Q!~5-Q1_Q1`Q1aQ!}y-Q!}t-Q!}o-Q1eQ!}e-!#4J&^g!s9&!s7$O2f?f>f0f<f>f:Q1nQ17f>O2OIpB2121i241H!s1$4!uq$!x;+tg01`VS1{O3!xH$pg01a6S1|O2!sF$!{9/zQ1|!{+B@O4!sK$S1}!{+4s!~;FAO2S1~f@O8f<O4i252Ew!wZ$5!z>;?!t@'20!yt&xQ!x,4AO4S21Q1|!x,-!s6$O3Q18g01bUS22!x38KQ1FQ1TfDg01d3!#3H-O2S23!u-&BO2fAf=O=!{Z'2g01eQS24!tS,BO4!#;N&!#;?$25!tM'flS26fAQ25g01hHS27!s@'ieS28g01j?S29Q29!t'$0!#:,$k7g01kZS2:!#<H&!s%/!t2&;O1S2<!#<I%2=O1S2>O1Q29O2O1S2?g01l8S2@fBO1g01mWg01nOg01ooQ2>Q25!x`%S2AO3i261e!yV$6O!~<,g020US2Bg021SS2CfAO1Q27O2Q!yl%8Q19g0231S2D!v+0g010nS2EfCg024TS2FO2!s~&9g0262S2GfCO1g026OS2Hg027kS2I!sk0O1O2!}G'k!w32!xM$9g011KS2Jg029ES2KfB!uL$Q!#@]4PQ1SfCO6O2Q2J!xY$Q2EfD!x^+O2O2!#3w$!s2%!s$%!{KTCO2fBO8f>O4f8Q!z6BFQ!y{+DO2fCf?!y{$g02:bS2L!sb&g02<=S2MQ11g02<ZS2N!su1!sg$EO2S2OO5fGO3fDf@O4g02>7S2P!sS'!{T+Q2OQ23O8!{6+Q!{1/FO4Q!z|&Q26fEQ25Q!zr&Q28Q!zh+2?Q2@fFO1Q2AO3!yP4Q2BQ2CfE!yF5Q!yA/!t<$EfGQ!y7/Q2GfGO1Q2HQ!y$/F!y$<F!y$,Q2JQ2KfF!xv@G!xv3H!xvsGO2S2QfFO8fB!#@[&f0Q!xC+Q!x>$Q!x922QO5fIO3fF!{K$!x&5G!t,&HO2!x1>I!x11H!x1AI!x1BH!x1B!t<$EfJ!x14J!x15I!x1<I!x14I!x1@J!x13K!x1D!vI7J!vI1I!vIAJ!vIBI!vIB!t<$EfK!vI4K!vI5J!vI<J!vI4J!vI@K!vI3L!vI@!{RTKO2fJO8fF!#Jp'!w&1L!w&1L!w&AM!w&BL!w&BM!w&%N!w&4N!w&5M!w&<M!w&4M!w&@N!w&3O!w&B!v%$M!v%AN!v%BM!v%BN!v%%O!v%4O!v%5N!v%<N!v%4N!v%@O!v%3P!v%>!z'TOO2fNO8fJ!z'$26fO!vbAQ!vbBP!vbBQ!vb%R!vb4R!vb5Q!vb<Q!vb4Q!vb@R!vb3S!vb@!uo7R!uoBQ!uoBR!uo%S!uo4S!uo5R!uo<R!uo4R!uo@S!uo3T!uo<!yQTSO2fRO8fN!yQ%!vP4T!vPBT!vPBU!vP%V!vP4V!vP5U!vP<U!vP4U!vP@V!vP3W!vP>!uG1U!uGBV!uG%W!uG4W!uG5V!uG<V!uG4V!uG@W!uG3X!uG:!xoTWO2fVO8fR!#:G'!v$'W!v$BY!v$%Z!v$4Z!v$5Y!v$<Y!v$4Y!v$@Z!v$3[!v$<!u$4Z!u$%[!u$4[!u$5Z!u$<Z!u$4Z!u$@[!u$3\!u$8!x$T[O2fZO8fV!x$%!ua1\!ua%]!ua4^!ua5]!ua<]!ua4]!ua@^!ua3_!ua:!t\'_!t\5^!t\<^!t\4^!t\@_!t\3`!t\6!w=T_O2f^O8fZ!w=+Gfa!u=5`!u=<a!u=4a!u=@b!u=3c!u=6fI!#M05a!u%&b!#M0%g02?T!sK'F!uN,HQ1I!t>-fcQ23fQf0O>!#T$$A3S2R!s^'!sS&fcO6!#6:'g02BPS2Sfb!#Fc/cO4S2TQ1:O3!#]B%8!uk,bQ2T!uk&4!uf0c!uf%3O2g02D1S2UQ23g02DMS2VO2S2WO!#=y+!te4d!te-Q2Sfc!t`0dO4S2X!t`:cQ2X!t`8d!t`+Q!tK%!yKTeO2fdO8f`!#<U$!u+4f!u+2f!u+0gO4S2Y!u+:fQ2Y!u+8g!u+5!t0-g!t00hO4S2Z!t0:gQ2Z!t08h!t01!v4TiO2fhO8fd!#9r-Sfi!ti0jO4!tf:j!sN0kO4!ts8k!ts3!sh-k!sh0l!sh:l!sh/!u[TmO2flO8fh!#36'!tI$m!tI0n!tI:n!tI/f>f^O1!si,o!#3=?p!#3=2q!#3=/g02EoS2[!t|'!t#%1:g02FTS2\!s>,O2S2]g02G4Q1>Q1;!#zl&!s%+!#eP%^!s,%_O1S2`O1S2aO2S2bQ2UQ1:Q1>O2!t0%Q2aO2!s<%g02G\Q1>!s9$S2c!#4|&!s+%S2d!sX&1>O2S2eg02H9S2fg02HU!s]%!#pc$!#oY$72HapB0127S2gQ2eQ2f!t@'!t$+S2hpB1!sI$ip-0Q12!s%/g02I9S2jg00^oS2kg02IYS2lg02JES2m!sI%JnS2n!s1%KWS2o!sb$;!#~%,<Q2^O1S2p!#}z&O2Q!sX'L@S2q!s1&iS2rQ!s%-g02MHS2s!vg%tO1S2uO1S2v!wK%wQ!s`$Q2uO2S2xO3O3Q!tb$!t'%Q!sG,sO2S2yO3!s?'!tq/!s%~!s%l2=!vX+!s$~!s$%S2z!s3+!vh+x!vh'tO2S2{O3!s$%g02MgS2|O2g00^OS2}Q2kO1O3Q10!s0$g02NSS2~!sb$~!xU$0`;S30Q12O1f!s;+2O1S31Q12f4O2S32f5Q!sJ&O4O4f1!sN%!s:'f3!s6'!sY$5O2S33!sY1O4g00a7S34!s9$g02OOS35g00b9S36!s;&0bdS37g00cCS38Q38g00ccS39Q35Q!sL&Q37Q!sB$Q39g00aUS3:!sB:dCS3;!u[%dnS3<!y|$:O2S3=g00eQS3>Q!s<&>O2S3?!tt$f8S3@O7g02P3S3AQ38O1!tN<2PU!s?7O5Q!s`+!tl8Q!tg$Q3=Q3>g02Q9!s4$?Q2:Q2`O1O3S3BO4Q3@O7O8O8S3CQ!tYA!t6@g02Q\S3!#Cq$<Q1NO1O2g02R?S3EQ!s>&OO2!t@&S3F!t<Bg00keS3G!v3:RfS3H!sB7f7O6!v0B!t[%=O2S3IQ3>Q3?!u~'7!uya10KS3J!t2$J!y'%ohS3K!s7$!xs%SO2S3LQ3=O3Q!s?0;Q1MQ2;!}E$3MO!s>/NO1S3NO2S3OO3!s^22!{p$P!sT'PO2S3QO3S3RO3S3S!uT$!wZ+=O1O2S3T!ud&!ub_!uW%Q3B!tv,2;O1S3UO2O3!tE-M!tE+V!xi+W!zxJ!u^%IQ3T!sy&!s7%?!s7$!zy-!s$%g00fX!su,9O2S3Xg00g:f0f2Q1nQ1mQ1u!#KW%mg00i`f0!$<d$uO3dg00jL!u&$:f1O3O4S3Yi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;i2<4__x2!s4$<i2=4__x!#\5$=i2>4__x!$&y$>i2?4__x5!s4$?i2@4__p!sl%@!#=94Q2eQ2h!#=c%3Z!#Mv$f4!$:l$8f7Q1?!#?O$2J!s%$EQ1SQ1:O2Q2EQ3MQ3NO2!s3%25!yI&[O2S3\f4!s^,cQ3UO2f6O2S3]!s;$Ef5f6!s^%1>f6!#N7+!s+>12;!s+$<!s+$=!s+$>!s+$?!s+$@!#D>$1:fvO2Q1|!#P4/uO4Q!#Bd-!#CC%fvf1fcfsp,3WC5p,5GFUELO;i2A7__arith!wT$Ai2B6__sat6!s6$Bi2C!s6%7!s6$Ci2D4cstr!s4$D!uZ&r!#DQ'!u_%!#D`,Q!#DY/2]Q2bQ2dQ2gQ!#B#6!wo$jQ2kQ2l!#@20!#?q&2z!|#%^!#AP'S!#3<$2T!$5e$!}i%g02TT!s>%U5S3_!sd&!|e%Q1=Q!s9&:O2O4O3O2S3`Q!#AR6!#A9~!#A9v!s%,M!sA@MQ2_!#66$a!#@j53b!s;5!s$~!s$/!w@'3`Q!#Aw$!wV0!xf'!sE$y!wu>M!s%@!v4=!s%~!s%D!w{D!u&~!u&K!yE7!s$iS3c!sKE!s$~!s$7!#M94rQ2s!#40$d!z<%!#3,~!#3,~!#3,,!s%><Q!w\~!w\Y!~i+dQ!wJ%!s$'Q2|O2Q!#Mr3Q!#Mm,!#L~&2f6!#Lt+!#Mu&Q33!s=/!#MfC6O2S3e!sY1O4Q!#Ma%!#DO;!#JPDF!#E;f!#D0$S3f!#D3,D!uy$<O2S3g!#EZ+3bO1S3hO2!#DN'!tND!#K#7Q!#Jz98!#JzCg!#JoR!#G3J!us%B!#Fu3Q3XQ3Y!#Ew$!#Ek$!#Eb$!#EZ$!#ER$!#EJ$!#EB$!#E:&E4__x6!s4$E!#E@;12Q!#E7'5f6!#kx&f2f3O2S3iQ2Ef5Q!w7$2Q18f9Q19f6Q1>!s7$!#Dg%J!#Dg$S3jQ!#]v2!#DcWE!#Di1w!#Di4vO4fw!#Dk/Q1m!uG$jg02UVS3!sS1!#GE$1:g02W3S3l!sC0!$RH0!#oL2vO4O1f1fdfIft!#Ed'<!#EY$!#EO$!#EE$!#E=,J!sk3rO4O1S3m!tt+Q!to/r!to,Q!tj/r!tj3O2g02XPS3nO2e!t8&3mg02Z!sY,3O2Q3nO2S3oeQ3o!#FS>!|q$!#42$!#40'!#36$1O2!~{D!{4@!#QP$I!}[4!s[@R!s[0!{aC!vg$9Q3\!$VE$9Q3[f1!z=-12;f0!#IU%!#Jj$O2!w|?3!#|U+Q1h!v:$5!s+$U!#N#&Kft!t:%!#h]8uO6O2Q3[O2Q2VO2i2F1z!ty$F!wKC!s%8!#J{2w!s/'!#=t$vO2!s7'x!s/&3d!#E?%!#9YQef8!#9Y6!#9@%4!y&&8O2!#9`/!sL18!sL&7O2O4f3Q33!#9XG!x~F!#Vf$QO2S3p!#X$g!#9W$gQ3pO3S3q!#Vx0p!#9PL!#7uE!#:~$!#:j$^O2S3rQ3q!t0j!v6%RO2Q!#_g'2p!#_g'!#=-fr!v6'P!v6%3g02[RS3sQ!#[3'!~8JJ!v2'RO3Q!sf/!#;-b!#:~$i2G4__x7!s4$Gi2H4__x8!s4$HQ!|n;!#38$3!#Xa%Ef6f4!#XL'4!#;7$9Q3iQ2Jf6Q2Ef7f5!#}+&DQ12f9f:O3!~|%f8!#Yd$!{d$2!#Y<$UQ2JQ3j!~n$f7!#;]kG!s+$Hf0!#;Y2xO4fyp,!$\{+Q2V!#4X:xO6Q2KfwQ25O2f4f6f7ffp,3CAPO=!#5z$i2I7!#YC$0!s7$Ii2J!s7&1!s7$J!#68%!#x2-tO4S3tfWO6!#64/sQ3t!#65<t!#650g02\9!$XN1!$dey!#78$!$dm%0H7!$u_&2]!sg'!sJ0O3g00O<g00Pig00RUg00TDg00V3p,2NS!$,<,!#Mt$QO1O1S3u!#<S4!#63$!#5t+!|K@!#gO'!#[X$!#n0'3uO2S3v!}@+!|N9Q19!sc'!sX$f!x>%AQ3N!tfEG!#3BU=!tp$O!te+!sS@O!sS0!u<?8!#D<$Q3N!}P&N!#co%!uG'g00ldg00nE!#C+&!yw%!wDb!uE%Q!w+G:Q1P!w#-!tFa!#6x'!#6:$QQ3v!#m4$>Q3L!t\F!#f}$2!|t$3u!#4f$S!vL/11hg013K!{w+g02_S!$mY1wfuftfcf>f:f2f0Oci2K4Hc!#j>%Ki2L3W6!tD%Li2M4Hpos!s4$Mi2N3Hiw!s3$Ng02aBS3wQ17!$,1%YQ17Q1C!xF$!$1&$7f1frO3!$^'B!$,I$sO2S3xO5fuO3f1f0O4O2g02b]S3y!sU03xf1O6O2i2O3mo'pB012Oi2P2s!s2%P!$-aHqO2O7O5f0fqfmg02d7S3z!u0,qfqO3S3{!u3IrO2S3|O5ftO3fqfmO4S3}O2Q!u13|fqO6Q3zQ3{Q3}!$qy%qO2fZO4g02dR!t&1!$6$&rfqg02f4g02fO!sI'!sC+O6!$:P$h0!#JQ+!s8%iM!#KY1!}%+m!v{$k!sX-!#;P$f;O3foO;O4O3i2Q2HP!x]$Qi2R4Hfl3!s4$Ri2S3_H0!w5$Si2T2_H!s2$T!$wE$!$wC/!s/&!sF$4i2U2!s^&U!sREV3Hw!$/C$V!sS+1!sS3i2W4Hok'!th$W!s+%i2X3Hfl!sa$Xi2Y2Hx!s2$Y!sm=!tB'Z5Hused!s5$Z!sUC!uw%!sLHT!tIE[3Ho!$zS$[!sSE\3Hf!tt%\!sSE]3Hok!s3$]i2^2Ho!s2$^!wH21!s_3!sF'1!t#62125!s+$!uU%5!$:h&0!$MP%hQ1mQ1{!s+$!%$t0qg02lOS3~f0O1g02lmS40!%$v8Yg02nGS41Q1XQ12Q1~g02ngO4O7g030LS42!s_9WQ16Q12O2S43!sm$31g!~r?fAO7Q43!s_+Q1qf0Q!t+:!sy'3N!sy@1g034mO8!s~L38Q1YQ!%+7'38O2S44Q3~Q1jg036L!~',1!#V^%O1!ss>38Q1mQ44!se%7i!se5!sc@g039H!s:&44g03:e!s4%g03<?!ss0O3g03=\!sr:O6S45!t9;12!t9%?6!sE7f0O!vU$!y7:38Q3@O7S46!$;U$O9Q45i2_1xi2`1di2a1i!{E$12_0003001112`1012a!tE%@RS47!t&7g03AmS48Q13g03C!#[@,2O4O2O!t@-6!#Zq,100Q38Q!sz9Q!su'De!suR!vZ:6!zG%F@!vZ82g03G^S49Q3AQ1!#Ud%1O8Q16!zAA!u4:1B!u4%I9!s=$!sw%g03IV!uD,0!#zo$O6!u,=g03K3S4:!#Ns$O2S4;!u=%KR!tE8!#KU-1O4O6Q4;!u6`Lo!wD4!t|$!#43:Q!#4-'3AQ16O1Q!u3'Q12f!#c-+f6g03NLS4!$1/&g03NjS4=!t=,7O4!sU,9Q!sP+Q!sK/:O4Q49!#a^0!s41g03PFi2b2rc!{E&b00021012F!s'$O4O7!yh'pB012b!s-$!s6$i2c2g!$-S$c!s</d2x0i2e2g2i2f2r!#8f$12d!#8F$12e12f!s\$_O9i2g2g1i2h2r1!sN3g12h!sN'!u,01f@O1!%1i$i1b!sI$ig03QdQ1}!~G%!$K+Q@O2f?O8f;O4!%-0$5n0112i01!|I$1f0O1!#:H,i!sJ$1!sJ:!s+%i!%?QNif9O8f5O4ei2j2Hc!t-$jf5f0!~-$!#<0,!#@r<k2m!#<|$!#=6$0Q!#Gy7U!sI0!%A9G3!#F^$ei2l2W!wW%li2m2H!u}%mi2n2s!tU%ni2o1g!s1$!tZ%ai2p1Y!s1$pg03R@!#Tl1!%Ag/!#T{~!#T{&!#XT-OGeo").
Qed.

End CloseH.
