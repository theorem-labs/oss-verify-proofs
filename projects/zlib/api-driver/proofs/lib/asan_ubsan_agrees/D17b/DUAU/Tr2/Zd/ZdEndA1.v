(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* the NON-WALK part of the both twin of                  under the split by name; the walk [ade_hfreeA] is in ZdEndA1W.v. From       's converted text          (its split), taken over by           's seat B: the three notation lines that the split left behind after [End Kit] are gone (they belong to the walk part's Section). *)
(*              (ASan deflate, deflateEnd's kill, part 1,           ): the kit of the deflateEnd walk in implMDA form.
   - the model: deflateEnd on a legal state logs its frees (deflateEnd_runA), replayed in issue order (de_freesA);
   - the block bookkeeping: a free removes the block the D-state's table names from the heap list
     (lb_remove_lremA, over the arm statements' list shape [map to_ablock (LO ++ LBL) ++ FK]);
   - [ade_hfreeA] (in ZdEndA1W): ONE free, from fa_zfree_hook's entry (a0 = opaque, a1 = the block's address + 32,
     ra = the call's ra) to the caller's ra: the hook's path to free (on the both image seven instructions: beqz a1;
     li a0,32; beq a1,a0; li a0,31; bgeu a0,a1; addi a0,a1,-32; j free) and the heap interface's AI_free, implementing [replayD (ZF b :: rest)] up to [replayD rest] at the table without b. The
     unwinder stops at once (s0 = strm + 56 lies below sp, in the heap), so free records the trace [AFREE_PC; ra]. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpKitE0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation hb_ids := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.hb_ids.
#[local] Abbreviation lb_remove := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.lb_remove.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.

(* ===================================================================== *)
(** ** The model                                                          *)
(* ===================================================================== *)
(** the ids deflateEnd frees, in issue order (the replay's) *)
Definition de_freesA (ds : deflate_state) : list N :=
  oblkA (ds_pending_buf_blk ds) ++ oblkA (ds_head_blk ds) ++ oblkA (ds_prev_blk ds) ++ oblkA (ds_window_blk ds)
  ++ [ds_self_blk ds].

(** deflateEnd on a legal state: the frees (newest first) and its rc; the tick untouched (U's deflateEnd_run) *)
Lemma deflateEnd_runA : forall (req garb : Z -> Z -> Z) ds zc (g : zghost), Deflate.deflateStateCheck ds = false ->
  Deflate.deflateEnd_m (hooksD req garb) ds zc g
  = Prog.MRet (zret0 (zc_strm zc) (if ds_status ds =? BUSY_STATE then Z_DATA_ERROR else Z_OK),
               mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (ZLogFacts.dend_frees ds ++ zg_log g)).
Proof.
  intros req garb ds zc g C. unfold Deflate.deflateEnd_m. rewrite C.
  unfold Deflate.deflateEnd_core, Deflate.try_free, ZLogFacts.dend_frees, ZLogFacts.ofree.
  destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); reflexivity.
Qed.

Lemma rev_dend_freesA : forall ds, rev (ZLogFacts.dend_frees ds) = map ZF (de_freesA ds).
Proof.
  intros ds. unfold ZLogFacts.dend_frees, de_freesA, ZLogFacts.ofree, oblkA.
  destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); reflexivity.
Qed.

(* ===================================================================== *)
(** ** The block bookkeeping                                              *)
(* ===================================================================== *)
(** the table's entry for b and the library list's block at the same position *)
Lemma bmapA_lookup : forall bl LBL b blk, lbl_relA bl LBL -> bmapA bl LBL b = Some blk ->
  blk_lookup b bl = Some (fst (fst blk), ab3_size blk).
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] b blk Hr H; cbn in Hr, H |- *; try discriminate H; try contradiction.
  destruct Hr as (E1 & E2 & Hr). destruct (i =? b)%N; [injection H as <-; rewrite E1, E2; reflexivity|].
  exact (IH LBL b blk Hr H).
Qed.

Lemma lremA_split : forall bl LBL b blk, lbl_relA bl LBL -> bmapA bl LBL b = Some blk ->
  exists L1 L2, LBL = L1 ++ blk :: L2 /\ lremA b bl LBL = L1 ++ L2.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk0 LBL] b blk Hr H; cbn in Hr, H |- *; try discriminate H; try contradiction.
  destruct Hr as (_ & _ & Hr). destruct (i =? b)%N.
  - injection H as <-. exists [], LBL. split; reflexivity.
  - destruct (IH LBL b blk Hr H) as (L1 & L2 & E1 & E2). exists (blk0 :: L1), L2. rewrite E2, E1. split; reflexivity.
Qed.

(** freeing the block the table names: the heap list loses exactly that block *)
Lemma lb_remove_lremA : forall bl LBL b blk (LO : list ablk3) (FK : list ablock),
  lbl_relA bl LBL -> bmapA bl LBL b = Some blk -> List.NoDup (hb_ids (map to_ablock (LO ++ LBL) ++ FK)) ->
  lb_remove (fst (fst blk)) (map to_ablock (LO ++ LBL) ++ FK) = map to_ablock (LO ++ lremA b bl LBL) ++ FK.
Proof.
  intros bl LBL b blk LO FK Hr H ND.
  destruct (lremA_split bl LBL b blk Hr H) as (L1 & L2 & E1 & E2). rewrite E2. subst LBL.
  destruct blk as [[p A] t]. cbn [fst].
  rewrite app_assoc in ND |- *. rewrite app_assoc.
  exact (ASpKitE0.lb_remove_midA p (LO ++ L1) L2 A t FK ND).
Qed.

(** the table after one replayed free: still a relation, still NoDup, the other ids' blocks unchanged *)
Lemma lbl_relA_remove : forall b bl LBL, lbl_relA bl LBL -> lbl_relA (blk_remove b bl) (lremA b bl LBL).
Proof. intros. apply LibRepAP.lbl_relA_rem. assumption. Qed.

Lemma NoDup_blk_remove : forall b (bl : list (N * (aptrA * Z))), List.NoDup (map fst bl) ->
  List.NoDup (map fst (blk_remove b bl)).
Proof. intros b bl ND. rewrite <- LibRepAP.bremA_remove. apply LibRepAP.NoDup_bremA. exact ND. Qed.

(* ===================================================================== *)
(** ** The monad                                                          *)
(* ===================================================================== *)
Section Kit.
  Context {rc : runConstT}.

  (** [modify f ;;; X] at d is X at f d *)
  Lemma implMDA_modify_then : forall {B} RNG (f : DS -> DS) (X : unit -> MDA B) (d : DS) s Q ms,
    implMDA RNG (X tt (f d)) s Q ms -> implMDA RNG (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f) X d) s Q ms.
  Proof.
    intros B RNG f X d s Q ms H. unfold bindD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, modifyD.
    eapply (implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. exact H.
  Qed.

  (** the unwinder at a free whose frame pointer lies below sp, with sp + 16 below the stack's top: it stops at once *)
  Lemma aunw_lowA : forall m L RNG lo PC (sp s0 ra : word),
    bv_unsigned s0 <= bv_unsigned sp -> bv_unsigned sp + 16 < al_top L ->
    In [PC; bv_unsigned ra] (al_U L) ->
    rng RNG lo (al_top L - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw m L RNG lo PC sp s0 ra [].
  Proof.
    intros m L RNG lo PC sp s0 ra Hs0 Hsp U2 R. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw.
    left. split; [exact Hsp|]. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uc_stop; lia|].
    split; [cbn; lia|]. split; [exact U2| exact R].
  Qed.
End Kit.
