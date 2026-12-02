(*            (MokTopA arms 20-24's tick frame, MokLogicA r5's TICK_T; DEV           , on        's kit r3b MokTickKitA):
   [TK] bounds for the inflate group's zmodel calls and arms.
   - [TK_runN]: a zliftD call with a run lemma (ArmPendP.run_lemmaN n) moves the counter by at most n, from ANY state
     (both of run_lemmaN's cases end at ticks k t, k <= n);
   - [TK_bend]: inflateBackEnd frees only (ZArmsInf5.inflateBackEnd_runF): 0;
   - [TK_want_inf]: want_inf at 1 (its inflateInit2, ZWantI.inflateInit2_runN; new_stream / hget / hput at 0);
   - [TK_hm] / [TK_icopy]: inflate_hm at 1, inflateCopy at 2, from ANY stream (MokInfTicksZ: their run lemmas need the
     slot's stream OI_D, and TICK_T quantifies over every state);
   - TICK_T for arms 20 (inf_push, at 2), 21 (inf_query, 1), 22 (inf_sync, 1), 23 (inf_copy, 3), 24 (inf_back, 1);
   - TICK_T for arms 14 (inf_new, 1), 15 (inf_reset, 1: Reset2 frees only), 16 (inf_setdict, 2: MokInfTicksZ's
     setdict bound from any stream), 17 (inf_getdict, 1), 18 (inf_header, 1), 19 (inf_prime, 1).
   NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateApi2 InflateHead InfBack
  InflateSync.
Import -(notations) ZIface InflateState Inflate InflateApi2 InflateHead InfBack InflateSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZWantI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsInf2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsInf5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA MokTickKitA MokInfTicksZ.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section InfTick.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).

  Local Notation TK := MokTickKitA.TK.
  Local Notation ZSTEP := (ZArmsGen.z_stepD_all (amallocD RESV) afreeD psa_so set_so_psa).
  Local Notation ZLIFT m := (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD ZHooksD.req_fa ZHooksD.G0 m).
  Local Notation WANT_INF := (ZArmsGen.want_inf (amallocD RESV) afreeD psa_so set_so_psa).

  Local Ltac tk_if := cbv beta zeta; match goal with |- MokTickKitA.TK (if ?b then _ else _) _ => destruct b end.
  Local Ltac tk_ret := apply (MokTickKitA.TK_mono _ 0); [apply MokTickKitA.TK_ret'| lia].

  (** a zliftD call with a run lemma: at most n ticks, from any state *)
  Lemma TK_runN : forall n {A0} req garb (m : ZIface.zhooks ZHooksD.zghost -> ZIface.SM ZHooksD.zghost A0) Rf Rs,
    ArmPendP.run_lemmaN n req garb m Rf Rs -> 0 <= n ->
    TK (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD (A:=A0) req garb m) n.
  Proof.
    intros n A0 req garb m Rf Rs RUN Hn. apply MokTickKitA.TK_zlift; [exact Hn|].
    intros t sc cf a g E.
    destruct (RUN t sc cf) as (a2 & g2 & E2 & _ & _ & CASES).
    rewrite E2 in E. injection E as <- <-.
    destruct CASES as [[LT _]|(_ & LEN & Htk & _)].
    - destruct LT as [_ _ (k & Htk & Hk) _ _ _]. exists k. split; [exact Htk| exact Hk].
    - exists (length (ZHooksD.zg_log g2)). split; [exact Htk| exact LEN].
  Qed.

  (** a zliftD call that frees only (a run_lemmaF): the counter stays.  zlib 1.4 (      ,           ): for the hooked
      inflateReset (arm 15) and the hooked inflateSync (arm 22) *)
  Lemma TK_runF : forall {A0} (m : ZIface.zhooks ZHooksD.zghost -> ZIface.SM ZHooksD.zghost A0) RF,
    ArmGrowP.run_lemmaF ZHooksD.req_fa ZHooksD.G0 m RF ->
    TK (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD (A:=A0) ZHooksD.req_fa ZHooksD.G0 m) 0.
  Proof.
    intros A0 m RF RUN. apply MokTickKitA.TK_zlift; [lia|]. intros t sc cf a g E.
    destruct (RUN t sc cf) as (a2 & g2 & F & E2 & _ & _ & Htk & _).
    rewrite E2 in E. injection E as <- <-. exists 0%nat. split; [| lia]. rewrite Htk. reflexivity.
  Qed.

  (** inflateBackEnd frees only: the counter stays *)
  Lemma TK_bend : forall s z, TK (ZLIFT (fun hk => inflateBackEnd_m hk s z)) 0.
  Proof.
    intros s z. apply MokTickKitA.TK_zlift; [lia|]. intros t sc cf a g E.
    destruct (ZArmsInf5.inflateBackEnd_runF s z t sc cf) as (a2 & g2 & F & E2 & _ & _ & Htk & _).
    rewrite E2 in E. injection E as <- <-. exists 0%nat. split; [| lia]. rewrite Htk. reflexivity.
  Qed.

  Lemma TK_note_msg : forall z, TK (ZArmsGen.note_msg (ptr:=aptr) psa_so set_so_psa z) 0.
  Proof.
    intros z. unfold ZArmsGen.note_msg, DslZlibD.znote, DslZlibD.zreport.
    tk_if; [apply MokTickKitA.TK_note| apply MokTickKitA.TK_report].
  Qed.

  (** want_inf: its inflateInit2 at most 1 tick *)
  Lemma TK_want_inf : TK WANT_INF 1.
  Proof.
    unfold ZArmsGen.want_inf, DslZlibD.znote. cbv zeta.
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_hget| |lia]. intros g.
    destruct g as [[slot e]|].
    { destruct (h_p e) as [[]|]; cbv beta iota; tk_ret. }
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_zalloc| |lia]. intros ok.
    tk_if; [tk_ret|].
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_choice| |lia]. intros bs.
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_choice| |lia]. intros md. cbv zeta.
    apply MokTickKitA.TK_bind_r; [apply (TK_runN 1 _ _ _ _ _ (ZWantI.inflateInit2_runN _ _)); lia|].
    intros [os zr]. cbv beta iota.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note|]. intros _.
    destruct os as [st|]; [|apply MokTickKitA.TK_ret'].
    tk_if; [|apply MokTickKitA.TK_ret'].
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_hput| intros slot; apply MokTickKitA.TK_ret'].
  Qed.

  (* =============================================================================================================== *)
  (** ** Arms 21, 22, 24 *)
  (* =============================================================================================================== *)
  Lemma TK_arm21 : TK (ZSTEP 21%N) 1.
  Proof.
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_query_r2, DslZlibD.znote. cbv zeta.
    apply MokTickKitA.TK_bind_r; [apply TK_want_inf|]. intros w.
    destruct w as [[[[slot hn] z] st]|]; [|apply MokTickKitA.TK_ret'].
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note| intros _; apply MokTickKitA.TK_ret'].
  Qed.

  Lemma TK_arm22 : TK (ZSTEP 22%N) 1.
  Proof.
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_sync_r2, DslZlibD.znote. cbv zeta.
    apply MokTickKitA.TK_bind_r; [apply TK_want_inf|]. intros w.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_tget|]. intros t.
    destruct w as [[[[slot hn] z] st]|]; [|apply MokTickKitA.TK_ret'].
    tk_if; [apply MokTickKitA.TK_ret'|].
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_stage|]. intros inb. cbv zeta.
    (* zlib 1.4 (      ): inflateSync under the hooks: frees only (ZArmsInf2.inflateSync14_runF), no tick *)
    apply MokTickKitA.TK_bind0; [apply (TK_runF _ _ (ZArmsInf2.inflateSync14_runF st (mkZCall inb 0 z)))|].
    intros [st' zr]. cbv beta iota.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_hstore|]. intros _.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note|]. intros _.
    apply MokTickKitA.TK_bind0; [apply TK_note_msg| intros _; apply MokTickKitA.TK_ret'].
  Qed.

  Lemma TK_arm24 : TK (ZSTEP 24%N) 1.
  Proof.
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_back, DslZlibD.znote. cbv zeta.
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_choice| |lia]. intros wbc.
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_flag| |lia]. intros prefeed.
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_tget| |lia]. intros t.
    tk_if; [tk_ret|].
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_stage| |lia]. intros inb. cbv zeta.
    apply MokTickKitA.TK_bind_r; [apply (TK_runN 1 _ _ _ _ _ (ZArmsInf5.inflateBackInit_runN _ _)); lia|].
    intros [[os z1] rc0]. cbv beta iota.
    destruct os as [st|].
    2: { apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note| intros _; apply MokTickKitA.TK_ret']. }
    tk_if.
    { apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note| intros _; apply MokTickKitA.TK_ret']. }
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_tget|]. intros t1. cbv zeta.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_tput|]. intros _.
    apply MokTickKitA.TK_bind0; [apply TK_bend|]. intros [u' rce]. cbv beta iota.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note|]. intros _.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note| intros _; apply MokTickKitA.TK_ret'].
  Qed.

  (* =============================================================================================================== *)
  (** ** Arms 20 and 23: the calls on a slot's stream, from any stream *)
  (* =============================================================================================================== *)
  Lemma TK_hm : forall st zc flush hd, TK (ZLIFT (fun hk => inflate_hm ivar_16 hk st zc flush hd)) 1.
  Proof.
    intros st zc flush hd. apply MokTickKitA.TK_zlift; [lia|]. intros t sc cf a g E.
    exact (MokInfTicksZ.inflate_hm_ticks st zc flush hd t sc cf a g E).
  Qed.

  Lemma TK_icopy : forall st, TK (ZLIFT (fun hk => Api14.inflateCopy14_m hk st)) 2.
  Proof.
    intros st. apply MokTickKitA.TK_zlift; [lia|]. intros t sc cf a g E.
    exact (MokInfTicksZ.inflateCopy_ticks st t sc cf a g E).
  Qed.

  Lemma TK_hd_get : forall id, TK (ZArmsGen.hd_get (St:=PStateA) (ptr:=aptr) id) 0.
  Proof.
    intros id. unfold ZArmsGen.hd_get.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_tget| intros t; apply MokTickKitA.TK_ret'].
  Qed.

  Lemma TK_hd_put_sync : forall id h, TK (ZArmsGen.hd_put_sync (St:=PStateA) (ptr:=aptr) id h) 0.
  Proof.
    intros id h. unfold ZArmsGen.hd_put_sync, ZArmsGen.hd_put. tk_if; [apply MokTickKitA.TK_ret'|].
    apply MokTickKitA.TK_bind0.
    - apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_tget| intros t; apply MokTickKitA.TK_tput].
    - intros _. apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_tget| intros t; apply MokTickKitA.TK_tput].
  Qed.

  Lemma TK_note_counters : forall z, TK (ZArmsGen.note_counters (ptr:=aptr) psa_so set_so_psa z) 0.
  Proof. intros z. unfold ZArmsGen.note_counters, DslZlibD.znote. apply MokTickKitA.TK_note. Qed.

  Lemma TK_report_ihdr : forall what, TK (ZArmsGen.report_ihdr (ptr:=aptr) psa_so set_so_psa what) 0.
  Proof.
    intros what. unfold ZArmsGen.report_ihdr, DslZlibD.znote, DslZlibD.zreport.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_tget|]. intros t.
    tk_if; [apply MokTickKitA.TK_ret'|]. cbv zeta.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note|]. intros _.
    apply MokTickKitA.TK_bind0; [destruct (ib_extra _); [apply MokTickKitA.TK_report| apply MokTickKitA.TK_ret']|].
    intros _.
    apply MokTickKitA.TK_bind0; [destruct (ib_name _); [apply MokTickKitA.TK_report| apply MokTickKitA.TK_ret']|].
    intros _. destruct (ib_comm _); [apply MokTickKitA.TK_report| apply MokTickKitA.TK_ret'].
  Qed.

  Lemma TK_arm20 : TK (ZSTEP 20%N) 2.
  Proof.
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_push, DslZlibD.znote, DslZlibD.zreport. cbv zeta.
    apply (MokTickKitA.TK_bind _ _ 1 1 2); [apply TK_want_inf| |lia|lia]. intros w.
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_tget| |lia]. intros t.
    destruct w as [[[[slot hn] z] st]|]; [|tk_ret].
    tk_if; [tk_ret|].
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_stage| |lia]. intros inb.
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_bounded| |lia]. intros oc.
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_choice| |lia]. intros fl. cbv zeta.
    apply MokTickKitA.TK_bind_l; [apply TK_hd_get| |lia]. intros hd.
    apply MokTickKitA.TK_bind_r; [apply TK_hm|]. intros [[st' zr] hd']. cbv beta iota zeta.
    apply MokTickKitA.TK_bind0; [apply TK_hd_put_sync|]. intros _.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_hstore|]. intros _.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note|]. intros _.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_report|]. intros _.
    apply MokTickKitA.TK_bind0; [apply TK_note_counters|]. intros _.
    apply MokTickKitA.TK_bind0; [apply TK_note_msg|]. intros _.
    apply MokTickKitA.TK_bind0; [apply TK_report_ihdr|]. intros _.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_keep| intros _; apply MokTickKitA.TK_ret'].
  Qed.

  Lemma TK_arm23 : TK (ZSTEP 23%N) 3.
  Proof.
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_copy, DslZlibD.znote. cbv zeta.
    apply (MokTickKitA.TK_bind _ _ 1 2 3); [apply TK_want_inf| |lia|lia]. intros w.
    destruct w as [[[[slot hn] z] st]|]; [|tk_ret].
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_zalloc| |lia]. intros ok.
    tk_if; [tk_ret|].
    apply MokTickKitA.TK_bind_r; [apply TK_icopy|]. intros [od rc0]. cbv beta iota.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note|]. intros _.
    destruct od as [dd|]; [|apply MokTickKitA.TK_ret'].
    tk_if; [|apply MokTickKitA.TK_ret'].
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_hput| intros _; apply MokTickKitA.TK_ret'].
  Qed.

  (* =============================================================================================================== *)
  (** ** Arms 14-19 *)
  (* =============================================================================================================== *)
  Lemma TK_reset2 : forall st z nwb, TK (ZLIFT (fun hk => inflateReset2_m hk st z nwb)) 0.
  Proof.
    intros st z nwb. apply MokTickKitA.TK_zlift; [lia|]. intros t sc cf a g E.
    destruct (ZArmsInf2.inflateReset2_runF st z nwb t sc cf) as (a2 & g2 & F & E2 & _ & _ & Htk & _).
    rewrite E2 in E. injection E as <- <-. exists 0%nat. split; [| lia]. rewrite Htk. reflexivity.
  Qed.

  Lemma TK_setdict : forall st zc dict, TK (ZLIFT (fun hk => inflateSetDictionary_m hk st zc dict)) 1.
  Proof.
    intros st zc dict. apply MokTickKitA.TK_zlift; [lia|]. intros t sc cf a g E.
    exact (MokInfTicksZ.inflateSetDictionary_ticks st zc dict t sc cf a g E).
  Qed.

  Lemma TK_hd_new : forall h, TK (ZArmsGen.hd_new (St:=PStateA) (ptr:=aptr) h) 0.
  Proof.
    intros h. unfold ZArmsGen.hd_new. apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_tget|]. intros t.
    destruct (zt_new_head t h) as [id t']. cbv beta iota.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_tput| intros _; apply MokTickKitA.TK_ret'].
  Qed.

  Lemma TK_tgput : forall (f : zt -> zt),
    TK (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.tget (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj)) (fun t => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.tput (St:=PStateA) (ptr:=aptr) (T:=zt) (H:=zobj) (f t))) 0.
  Proof. intros f. apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_tget| intros t; apply MokTickKitA.TK_tput]. Qed.

  Lemma TK_ib_put : forall id b, TK (ZArmsGen.ib_put (St:=PStateA) (ptr:=aptr) id b) 0.
  Proof. intros id b. unfold ZArmsGen.ib_put. apply TK_tgput. Qed.

  Lemma TK_hd_put : forall id h, TK (ZArmsGen.hd_put (St:=PStateA) (ptr:=aptr) id h) 0.
  Proof. intros id h. unfold ZArmsGen.hd_put. apply TK_tgput. Qed.

  Lemma TK_arm14 : TK (ZSTEP 14%N) 1.
  Proof.
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_new, DslZlibD.znote. cbv zeta.
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_choice| |lia]. intros bs.
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_choice| |lia]. intros md. cbv zeta.
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_flag| |lia]. intros plain.
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_zalloc| |lia]. intros ok.
    tk_if; [tk_ret|]. cbv zeta.
    apply MokTickKitA.TK_bind_r; [apply (TK_runN 1 _ _ _ _ _ (ZWantI.inflateInit2_runN _ _)); lia|].
    intros [os zr]. cbv beta iota.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note|]. intros _.
    destruct os as [st|].
    - tk_if.
      + apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_hput| intros _; apply MokTickKitA.TK_ret'].
      + apply MokTickKitA.TK_bind0; [apply TK_note_msg| intros _; apply MokTickKitA.TK_ret'].
    - apply MokTickKitA.TK_bind0; [apply TK_note_msg| intros _; apply MokTickKitA.TK_ret'].
  Qed.

  Lemma TK_arm15 : TK (ZSTEP 15%N) 1.
  Proof.
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_reset_r2, DslZlibD.znote. cbv zeta.
    apply MokTickKitA.TK_bind_r; [apply TK_want_inf|]. intros w.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_choice|]. intros which.
    destruct w as [[[[slot hn] z] st]|]; [|apply MokTickKitA.TK_ret']. cbv zeta.
    apply MokTickKitA.TK_bind0.
    - destruct (which =? 0)%N.
      + (* zlib 1.4 (      ): inflateReset under the hooks: frees only *)
        apply MokTickKitA.TK_bind0; [apply (TK_runF _ _ (ZArmsInf2.inflateResetH_runF st z))|].
        intros [[st' z'] rc0]. cbv beta iota. apply MokTickKitA.TK_ret'.
      + apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_choice|]. intros bs.
        apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_choice|]. intros md. cbv zeta.
        apply MokTickKitA.TK_bind0; [apply TK_reset2|]. intros [[st' z'] rc0]. cbv beta iota.
        tk_if; apply MokTickKitA.TK_ret'.
    - intros [[[[st' z'] rc0] wb'] hn']. cbv beta iota.
      apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_hstore|]. intros _.
      apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note| intros _; apply MokTickKitA.TK_ret'].
  Qed.

  Lemma TK_arm16 : TK (ZSTEP 16%N) 2.
  Proof.
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_setdict, DslZlibD.znote. cbv zeta.
    apply (MokTickKitA.TK_bind _ _ 1 1 2); [apply TK_want_inf| |lia|lia]. intros w.
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_tget| |lia]. intros t.
    destruct w as [[[[slot hn] z] st]|]; [|tk_ret].
    tk_if; [tk_ret|].
    apply MokTickKitA.TK_bind_l; [apply MokTickKitA.TK_stage| |lia]. intros dct.
    apply MokTickKitA.TK_bind_r; [apply TK_setdict|]. intros [st' zr]. cbv beta iota.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_hstore|]. intros _.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note|]. intros _.
    apply MokTickKitA.TK_bind0; [apply TK_note_msg| intros _; apply MokTickKitA.TK_ret'].
  Qed.

  Lemma TK_arm17 : TK (ZSTEP 17%N) 1.
  Proof.
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_getdict, DslZlibD.znote, DslZlibD.zreport. cbv zeta.
    apply MokTickKitA.TK_bind_r; [apply TK_want_inf|]. intros w.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_tget|]. intros t.
    destruct w as [[[[slot hn] z] st]|]; [|apply MokTickKitA.TK_ret'].
    tk_if; [apply MokTickKitA.TK_ret'|].
    destruct (inflateGetDictionary_m st) as [rc0 dct]. cbv beta iota.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note|]. intros _.
    apply MokTickKitA.TK_bind0.
    - tk_if; [apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_report| intros _; apply MokTickKitA.TK_keep]| apply MokTickKitA.TK_ret'].
    - intros _. apply MokTickKitA.TK_ret'.
  Qed.

  Lemma TK_arm18 : TK (ZSTEP 18%N) 1.
  Proof.
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_header, DslZlibD.znote. cbv zeta.
    apply MokTickKitA.TK_bind_r; [apply TK_want_inf|]. intros w.
    destruct w as [[[[slot hn] z] st]|]; [|apply MokTickKitA.TK_ret'].
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_zalloc|]. intros ok.
    tk_if; [apply MokTickKitA.TK_ret'|].
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_bounded|]. intros em.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_bounded|]. intros nm.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_bounded|]. intros cm.
    apply MokTickKitA.TK_bind0; [tk_if; [apply MokTickKitA.TK_ret'| apply MokTickKitA.TK_zalloc]|]. intros eok.
    apply MokTickKitA.TK_bind0; [tk_if; [apply MokTickKitA.TK_ret'| apply MokTickKitA.TK_zalloc]|]. intros nok.
    apply MokTickKitA.TK_bind0; [tk_if; [apply MokTickKitA.TK_ret'| apply MokTickKitA.TK_zalloc]|]. intros cok. cbv zeta.
    apply MokTickKitA.TK_bind0; [apply TK_hd_new|]. intros hid.
    apply MokTickKitA.TK_bind0; [apply TK_ib_put|]. intros _.
    lazymatch goal with |- context [inflateGetHeader_m st hid ?hh] =>
      destruct (inflateGetHeader_m st hid hh) as [[st' rc0] h'] end.
    cbv beta iota.
    apply MokTickKitA.TK_bind0; [apply TK_hd_put|]. intros _.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_hstore|]. intros _.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note|]. intros _.
    tk_if; [|apply MokTickKitA.TK_ret'].
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_tget|]. intros t.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_tput| intros _; apply MokTickKitA.TK_ret'].
  Qed.

  Lemma TK_arm19 : TK (ZSTEP 19%N) 1.
  Proof.
    cbn [ZArmsGen.z_stepD_all]. unfold ZArmsGen.op_inf_prime, DslZlibD.znote. cbv zeta.
    apply MokTickKitA.TK_bind_r; [apply TK_want_inf|]. intros w.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_choice|]. intros b.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_u16|]. intros value. cbv zeta.
    destruct w as [[[[slot hn] z] st]|]; [|apply MokTickKitA.TK_ret'].
    destruct (inflatePrime_m st (-1 + Z.of_N b) value) as [st' rc0]. cbv beta iota.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_hstore|]. intros _.
    apply MokTickKitA.TK_bind0; [apply MokTickKitA.TK_note| intros _; apply MokTickKitA.TK_ret'].
  Qed.

  Theorem TICK_T_14 : MokLogicA.TICK_T ZSTEP 14%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK _ 14%N 1); [exact TK_arm14| lia]. Qed.
  Theorem TICK_T_15 : MokLogicA.TICK_T ZSTEP 15%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK _ 15%N 1); [exact TK_arm15| lia]. Qed.
  Theorem TICK_T_16 : MokLogicA.TICK_T ZSTEP 16%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK _ 16%N 2); [exact TK_arm16| lia]. Qed.
  Theorem TICK_T_17 : MokLogicA.TICK_T ZSTEP 17%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK _ 17%N 1); [exact TK_arm17| lia]. Qed.
  Theorem TICK_T_18 : MokLogicA.TICK_T ZSTEP 18%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK _ 18%N 1); [exact TK_arm18| lia]. Qed.
  Theorem TICK_T_19 : MokLogicA.TICK_T ZSTEP 19%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK _ 19%N 1); [exact TK_arm19| lia]. Qed.
  Theorem TICK_T_20 : MokLogicA.TICK_T ZSTEP 20%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK _ 20%N 2); [exact TK_arm20| lia]. Qed.
  Theorem TICK_T_23 : MokLogicA.TICK_T ZSTEP 23%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK _ 23%N 3); [exact TK_arm23| lia]. Qed.
  Theorem TICK_T_21 : MokLogicA.TICK_T ZSTEP 21%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK _ 21%N 1); [exact TK_arm21| lia]. Qed.
  Theorem TICK_T_22 : MokLogicA.TICK_T ZSTEP 22%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK _ 22%N 1); [exact TK_arm22| lia]. Qed.
  Theorem TICK_T_24 : MokLogicA.TICK_T ZSTEP 24%N.
  Proof. apply (MokTickKitA.TICK_T_of_TK _ 24%N 1); [exact TK_arm24| lia]. Qed.
End InfTick.
