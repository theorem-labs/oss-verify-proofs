(*                  , zlib 1.4: the HOOKED inflateSync row's cut for the plain image's walk (DP/Zi/ZiSyncP), split
   out of ZiSyncLemP so the two search loops there are not recompiled with every change here.
   The RUNS of the row: InflateSync.V14.inflateSync_m cut as the machine runs it (sync14_buf / sync14_miss /
   sync14_hit) and the hooked reset's run (sync14_reset_run). The states of the cut, the twins' SEQ and the
   representation after the tail are DP/Zi/ZiSyncFinP's. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq InflateSync InflateInvW.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP ZRepP ZRepLawsP RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as the plain arms use *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZSeqSync.
(* the V14 fixpoints against 1.3.1's, the hooked reset's shape (the lead's InflateCarrier14); the run rules under the
   logging hooks and the reset's run (s4's ZLogFacts / ZArmsInf2) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog InflateCarrier14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsInf1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsInf2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP.   (*      ZiStmtDP ZiStmt2DP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require IS6P ZiRepP ZiLawsP ZiEndWalkP ZiEndWalkPProof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiKillP.   (*      ZiKillP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiApiKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiResetU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiReset2Rep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiUpdU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarReq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiReset2RepP ZiReset2KitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiSyncLemP ZiSyncFinP.

(* ===================================================================== *)
(** ** zlib 1.4 (                 ): the HOOKED row InflateSync.V14.inflateSync_m, cut as the machine runs it.
    Its first half is 1.3.1's ([pre_sync] is V14.sync_enter's text); then the input search; then either
    Z_DATA_ERROR (no hook is run), or the hooked inflateReset, which both images CALL (`jal inflateReset`), and a
    tail that puts the totals and the flags back, masks the restored wrap and makes a never-seen window size 15.
    The tail's window free is never run where "wbits = 0 -> no window" holds after the reset, so under the logging
    hooks the whole row's run is the reset's run with another answer ([sync14_hit]): that is what
    DU/Zc/ZcLift.zliftD_seq needs to take the reset as a call. *)
(* ===================================================================== *)
Lemma enter14_pre : forall s, InflateSync.V14.sync_enter s = pre_sync s.
Proof.
  intros s. unfold InflateSync.V14.sync_enter, pre_sync. destruct (negb (is_mode s =? SYNC)); [| reflexivity].
  cbv zeta. rewrite InflateCarrier14.v14_drain_eq.
  match goal with |- context [InflateSync.sync_drain ?f ?t []] => destruct (InflateSync.sync_drain f t []) as [dd buf] end.
  unfold InflateSync.V14.syncsearch, InflateSync.syncsearch. rewrite InflateCarrier14.v14_loop_eq. reflexivity.
Qed.

(* sync14_s / sync14_z: DP/Zi/ZiSyncFinP *)

(** nothing to search: Z_BUF_ERROR, the state untouched *)
Lemma sync14_buf : forall St (hooks : ZIface.zhooks St) s inb z (g : St),
  Inflate.inflateStateCheck s = false -> (ZIface.zlength inb =? 0) && (is_bits s <? 8) = true ->
  InflateSync.V14.inflateSync_m ivar_16 hooks s (ZIface.mkZCall inb 0 z) g
  = Prog.MRet ((s, ZIface.mkZRet 0 [] z Z_BUF_ERROR), g).
Proof.
  intros St hooks s inb z g CK NB. unfold InflateSync.V14.inflateSync_m. cbv zeta. cbn [zc_strm zc_input].
  rewrite CK, NB. reflexivity.
Qed.

(** no full match: Z_DATA_ERROR, the searched state *)
Lemma sync14_miss : forall St (hooks : ZIface.zhooks St) s inb z (g : St) G N,
  Inflate.inflateStateCheck s = false -> (ZIface.zlength inb =? 0) && (is_bits s <? 8) = false ->
  InflateSync.syncsearch (is_have (pre_sync s)) inb = (G, N) -> G <> 4 ->
  InflateSync.V14.inflateSync_m ivar_16 hooks s (ZIface.mkZCall inb 0 z) g
  = Prog.MRet ((sync14_s s G, ZIface.mkZRet N [] (sync14_z z N) Z_DATA_ERROR), g).
Proof.
  intros St hooks s inb z g G N CK NB ES NG. unfold InflateSync.V14.inflateSync_m. cbv zeta. cbn [zc_strm zc_input].
  rewrite CK, NB. cbv beta iota. rewrite enter14_pre.
  unfold InflateSync.V14.syncsearch. rewrite InflateCarrier14.v14_loop_eq.
  unfold InflateSync.syncsearch in ES. rewrite ES. cbv beta iota.
  change (is_have (iset_have (pre_sync s) G)) with G.
  rewrite (proj2 (Z.eqb_neq G 4) NG). reflexivity.
Qed.

(* sync14_w / sync14_fin / sync14_zfin: DP/Zi/ZiSyncFinP *)

(** the sync row runs at the variant ivar_16, the driver's OP_INF_RESET row (inflateResetH_m, the call's contract) at
    ivar_ref; the reset reads the variant's iv_aux only, which the two share. By lemma, not by conversion (a `change`
    across the two variants has to unfold the whole reset) *)
Lemma reset_iv16 : forall s z, Inflate.inflateReset ivar_16 s z = Inflate.inflateReset ivar_ref s z.
Proof.
  intros s z. unfold Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp.
  change (iv_aux ivar_16) with (iv_aux ivar_ref). reflexivity.
Qed.

Lemma resetH_iv16 : forall St (hooks : ZIface.zhooks St) s z,
  InflateSync.inflateResetH ivar_16 hooks s z = InflateSync.inflateResetH ivar_ref hooks s z.
Proof.
  intros St hooks s z. unfold InflateSync.inflateResetH.
  destruct (Inflate.inflateStateCheck s); [reflexivity|].
  match goal with |- ZIface.sbind ?X ?K1 = ZIface.sbind ?X ?K2 =>
    assert (EK : K1 = K2); [| rewrite EK; reflexivity] end.
  apply FunctionalExtensionality.functional_extensionality. intros s1. cbv zeta.
  rewrite reset_iv16. reflexivity.
Qed.

(** a full match, under the logging hooks: the row's run is the hooked reset's run with the tail's answer *)
Lemma sync14_hit : forall s inb z N (g : zghost) s3 z3 rc3 g3,
  Inflate.inflateStateCheck s = false -> (ZIface.zlength inb =? 0) && (is_bits s <? 8) = false ->
  InflateSync.syncsearch (is_have (pre_sync s)) inb = (4, N) ->
  InflateSync.inflateResetH_m (hooksD req_fa G0) (sync14_s s 4) (sync14_z z N) g = Prog.MRet ((s3, z3, rc3), g3) ->
  (is_wbits s3 = 0 -> is_window_blk s3 = None) ->
  InflateSync.V14.inflateSync_m ivar_16 (hooksD req_fa G0) s (ZIface.mkZCall inb 0 z) g
  = Prog.MRet ((sync14_fin (is_flags (pre_sync s)) s3, ZIface.mkZRet N [] (sync14_zfin (sync14_z z N) z3) Z_OK), g3).
Proof.
  intros s inb z N g s3 z3 rc3 g3 CK NB ES ER WN.
  unfold InflateSync.V14.inflateSync_m. cbv zeta. cbn [zc_strm zc_input].
  rewrite CK, NB. cbv beta iota. rewrite enter14_pre.
  unfold InflateSync.V14.syncsearch. rewrite InflateCarrier14.v14_loop_eq.
  unfold InflateSync.syncsearch in ES. rewrite ES. cbv beta iota.
  change (is_have (iset_have (pre_sync s) 4) =? 4) with true. change (negb true) with false. cbv beta iota.
  rewrite resetH_iv16.
  change (InflateSync.inflateResetH ivar_ref (hooksD req_fa G0) (iset_have (pre_sync s) 4)
            (ZIface.zs_set_total_in (ZIface.wrap64 (zs_total_in z + N)) z))
    with (InflateSync.inflateResetH_m (hooksD req_fa G0) (sync14_s s 4) (sync14_z z N)).
  rewrite (ZLogFacts.sbind_run _ _ _ _ _ ER). cbv beta iota zeta.
  change (is_flags (iset_have (pre_sync s) 4)) with (is_flags (pre_sync s)).
  set (fl := is_flags (pre_sync s)).
  assert (EWB : forall w, is_wbits (iset_wrap (iset_flags s3 fl) w) = is_wbits s3) by (intros w; reflexivity).
  assert (EWN : forall w, is_window_blk (iset_wrap (iset_flags s3 fl) w) = is_window_blk s3) by (intros w; reflexivity).
  assert (EX : forall w, iset_wbits (iset_wrap (iset_flags s3 fl) w) (is_wbits s3) = iset_wrap (iset_flags s3 fl) w)
    by (intros w; destruct s3; reflexivity).
  unfold sync14_fin, sync14_w, sync14_zfin, sync14_z, w15.
  destruct (fl =? -1) eqn:EF; cbv beta iota; rewrite EWB;
    (destruct (Z.eqb_spec (is_wbits s3) 0) as [W0|W0];
     [ rewrite EWN, (WN W0); unfold ZIface.sbind, ZIface.sret; cbn [Prog.mbind fst snd]; cbv beta iota; reflexivity
     | unfold ZIface.sbind, ZIface.sret; cbn [Prog.mbind fst snd]; cbv beta iota; rewrite EX; reflexivity ]).
Qed.

(** the hooked reset's own run from a ghost, with what the tail and the sequencing need of it: Z_OK, the ghost's
    schedule and configuration kept, and no window where the result's wbits is 0 *)
Lemma sync14_reset_run : forall st z (g : zghost),
  Inflate.inflateStateCheck st = false -> (is_wbits st = 0 -> is_window_blk st = None) ->
  exists s3 z3 g3,
    InflateSync.inflateResetH_m (hooksD req_fa G0) st z g = Prog.MRet ((s3, z3, Z_OK), g3)
    /\ zg_sched32 g3 = zg_sched32 g /\ zg_cfg g3 = zg_cfg g
    /\ (is_wbits s3 = 0 -> is_window_blk s3 = None).
Proof.
  intros st z g CK WZ.
  destruct (ZArmsInf2.inflateResetH_any ivar_ref ZArmsInf2.ireset_shape st z g CK) as (s3 & z3 & F & E1 & _ & _ & _ & _ & _).
  exists s3, z3. eexists. split; [exact E1|]. cbn [zg_sched32 zg_cfg]. split; [reflexivity|]. split; [reflexivity|].
  intros W0.
  destruct (InflateCarrier14.resetH_shape ivar_ref _ _ _ _ _ _ _ _ _ E1) as [(CT & _)|(_ & s1 & HS1 & HK & ER)];
    [rewrite CK in CT; discriminate CT|].
  (* the pure reset keeps the window id and takes wbits from its argument, which holds the requested size *)
  pose proof (InflateCarrier14.reset_wblk _ _ _ _ _ _ ER) as EWk.
  change (is_window_blk (iset_wrap (iset_wbits s1 (is_reqbits st)) (is_reqwrap st))) with (is_window_blk s1) in EWk.
  assert (CK1 : Inflate.inflateStateCheck (iset_wrap (iset_wbits s1 (is_reqbits st)) (is_reqwrap st)) = false).
  { destruct HS1 as [->| ->]; [rewrite ZArmsInf2.icheck_resetH, ZArmsInf2.icheck_wbitsH; exact CK
                               | rewrite ZArmsInf2.icheck_resetH, ZArmsInf2.icheck_wbitsH, ZArmsInf2.icheck_nowin; exact CK]. }
  destruct (ZArmsInf2.ireset_shape _ z CK1) as (s3' & z3' & ER' & KP & _).
  rewrite ER in ER'. injection ER' as <- _.
  unfold ZArmsInf1.ikp in KP. injection KP as _ _ _ EWb.
  change (is_wbits (iset_wrap (iset_wbits s1 (is_reqbits st)) (is_reqwrap st))) with (is_reqbits st) in EWb.
  rewrite EWk. destruct (is_window_blk s1) as [bk|] eqn:EB; [exfalso| reflexivity].
  (* the destruct put `Some bk` for the window id in HK too *)
  assert (ERB : is_wbits st = is_reqbits st) by (apply HK; discriminate).
  assert (E1s : s1 = st) by (destruct HS1 as [E|E]; [exact E| rewrite E in EB; cbv in EB; discriminate EB]).
  rewrite E1s in EB.
  assert (WS0 : is_wbits st = 0) by exact (eq_trans ERB (eq_trans (eq_sym EWb) W0)).
  pose proof (eq_trans (eq_sym EB) (WZ WS0)) as Y. discriminate Y.
Qed.

(** what the tail's twins need of the reset's result: no codes (next = 0) and the entry's check (the reset writes
    neither the check nor, before next := 0, anything the codes' tie reads) *)
Lemma reset_next_check : forall iv t z a b c, Inflate.inflateReset iv t z = (a, b, c) ->
  Inflate.inflateStateCheck t = false -> is_next a = 0 /\ is_check a = is_check t.
Proof.
  intros iv t z a b c E CK. unfold Inflate.inflateReset, Inflate.inflateResetKeep, Inflate.auxp in E. cbv zeta in E.
  change (Inflate.inflateStateCheck (iset_wnext (iset_whave (iset_wsize t 0) 0) 0)) with (Inflate.inflateStateCheck t) in E.
  revert CK E. destruct (Inflate.inflateStateCheck t); intros CK E; [discriminate CK|].
  destruct (iv_aux iv); injection E as <- _ _; split; reflexivity.
Qed.

Lemma sync14_reset_facts : forall st z (g : zghost) s3 z3 rc3 g3,
  Inflate.inflateStateCheck st = false ->
  InflateSync.inflateResetH_m (hooksD req_fa G0) st z g = Prog.MRet ((s3, z3, rc3), g3) ->
  is_next s3 = 0 /\ is_check s3 = is_check st.
Proof.
  intros st z g s3 z3 rc3 g3 CK E1.
  destruct (InflateCarrier14.resetH_shape ivar_ref _ _ _ _ _ _ _ _ _ E1) as [(CT & _)|(_ & s1 & HS1 & _ & ER)];
    [rewrite CK in CT; discriminate CT|].
  assert (CK1 : Inflate.inflateStateCheck (iset_wrap (iset_wbits s1 (is_reqbits st)) (is_reqwrap st)) = false).
  { destruct HS1 as [->| ->]; [rewrite ZArmsInf2.icheck_resetH, ZArmsInf2.icheck_wbitsH; exact CK
                               | rewrite ZArmsInf2.icheck_resetH, ZArmsInf2.icheck_wbitsH, ZArmsInf2.icheck_nowin; exact CK]. }
  destruct (reset_next_check _ _ _ _ _ _ ER CK1) as (NX & EC).
  split; [exact NX|]. rewrite EC. destruct HS1 as [->| ->]; reflexivity.
Qed.

(* the tail's lemmas, the twins' SEQ and the requested pair's lemmas live in DP/Zi/ZiSyncFinP *)
