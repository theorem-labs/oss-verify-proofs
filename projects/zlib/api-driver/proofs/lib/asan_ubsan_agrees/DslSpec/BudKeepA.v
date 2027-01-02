(*         (C, the arm budget;                    ): the arms that file no def stream keep the budget. Every model arm
   of DslSpec/ZArmsGen but the deflate ones (info, compress, uncompress, the inflate arms 14 .. 24, end, checksum,
   mutate) is KR (BudKeepD): it clears slots and files byte objects and inflate streams only, so every def payload after
   it was one before it. The helpers of ZArmsGen / ZArmsD they call are KH or KR here. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD DslZlibD ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export BudKeepD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Helpers.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  Lemma KR_hstore_nondef : forall slot kind p n, (forall z ds, p <> ZO_def z ds) ->
    KR (hstore (St:=St) (ptr:=ptr) slot kind p n).
  Proof.
    intros slot kind p n Np. unfold hstore, DslPrimD.modify.
    apply (KR_modify_set slot (fun _ => {| h_kind := kind; h_p := Some p; h_n := n |})).
    intros _ z ds E. cbn in E. injection E as E. exact (Np z ds E).
  Qed.
  Lemma KH_hd_get : forall id, KH (hd_get (St:=St) (ptr:=ptr) id).
  Proof. intros id. unfold hd_get, DslPrimD.ret. repeat first [apply KH_tget | kh_step]. Qed.
  Lemma KH_hd_put : forall id h, KH (hd_put (St:=St) (ptr:=ptr) id h).
  Proof. intros id h. unfold hd_put. repeat first [apply KH_tget | apply KH_tput | kh_step]. Qed.
  Lemma KH_hd_new : forall h, KH (hd_new (St:=St) (ptr:=ptr) h).
  Proof. intros h. unfold hd_new, DslPrimD.ret. repeat first [apply KH_tget | apply KH_tput | kh_step]. Qed.
  Lemma KH_ib_put : forall id b, KH (ib_put (St:=St) (ptr:=ptr) id b).
  Proof. intros id b. unfold ib_put. repeat first [apply KH_tget | apply KH_tput | kh_step]. Qed.
  Lemma KH_hd_put_sync : forall id h, KH (hd_put_sync (St:=St) (ptr:=ptr) id h).
  Proof.
    intros id h. unfold hd_put_sync, DslPrimD.ret.
    (*                         dispatch on the head, as KH_stage below (the first [...] was 15.4 s cold) *)
    repeat lazymatch goal with
           | |- KH (bindD _ _) => apply KH_bind; [| intros]
           | |- KH (hd_put _ _) => apply KH_hd_put
           | |- KH tget => apply KH_tget
           | |- KH (tput _) => apply KH_tput
           | |- _ => kh_step
           end.
  Qed.
  Lemma KH_report_ihdr : forall what, KH (report_ihdr (ptr:=ptr) get_so set_so what).
  Proof.
    intros what. unfold report_ihdr, znote, zreport, DslPrimD.ret.
    (*                         dispatch on the head, as KH_stage below *)
    repeat lazymatch goal with
           | |- KH (bindD _ _) => apply KH_bind; [| intros]
           | |- KH tget => apply KH_tget
           | |- KH (dsl_note _ _ _ _) => apply KH_note
           | |- KH (dsl_report _ _ _ _ _ _) => apply KH_report
           | |- _ => kh_step
           end.
  Qed.
  Lemma KH_note_msg : forall z, KH (note_msg (ptr:=ptr) get_so set_so z).
  Proof. intros z. unfold note_msg, znote, zreport. repeat first [apply KH_note | apply KH_report | kh_step]. Qed.
  Lemma KH_note_counters : forall z, KH (note_counters (ptr:=ptr) get_so set_so z).
  Proof. intros z. unfold note_counters, znote. apply KH_note. Qed.
  Lemma KH_stage : forall cap kind, KH (stageD (St:=St) (ptr:=ptr) cap kind).
  Proof.
    intros cap kind. unfold stageD, DslPrimD.ret.
    (*                        (               , P2 base speed;          's lead; proof-only): a dispatch on the head
       (kr_step's style below); the first [...] tried five applies, then kh_step's own, at every step (20.9 s) *)
    repeat lazymatch goal with
           | |- KH (bindD _ _) => apply KH_bind; [| intros]
           | |- KH (dsl_choice _) => apply KH_choice
           | |- KH (dsl_hget _ _) => apply KH_hget
           | |- KH (dsl_take _ _) => apply KH_take
           | |- KH (dsl_bounded _ _) => apply KH_bounded
           | |- KH (dsl_fill _) => apply KH_fill
           | |- _ => kh_step
           end.
  Qed.
  Lemma KR_keep : forall kind p, (kind = K_RAW \/ kind = K_ZBUF) -> KR (keepD dmalloc dfree kind p).
  Proof.
    intros kind p Hk. unfold keepD, DslPrimD.ret. destruct p as [|b p]; [apply KH_KR, KH_ret|].
    apply KR_bind; [apply KH_KR, KH_dup| intros q]. destruct q as [bs|]; [| apply KH_KR, KH_ret].
    apply KR_bind; [| intros; apply KH_KR, KH_ret].
    apply KR_hput. intros z ds E. injection E as E. unfold obj_of_kind in E.
    destruct (kind =? K_ZBUF); discriminate E.
  Qed.
End Helpers.

(** a KR walk through an arm, dispatched on the program's head symbol (no lemma is tried against a head it cannot match,
    and no helper's own binds are opened) *)
Ltac kr_step :=
  lazymatch goal with
  | |- KR (bindD _ _) => apply KR_bind; [| intros]
  | |- KR (if _ then _ else _) => apply KR_if
  | |- KR (match ?x with _ => _ end) => destruct x
  | |- KR (DslPrimD.ret _) => apply KH_KR, KH_ret
  | |- KR (retD _) => apply KH_KR, KH_ret
  | |- KR (unrD) => apply KH_KR, KH_unr
  | |- KR (dsl_hput _ _ _ _ _) =>
      apply KR_hput; intros ? ? E; first [discriminate E | unfold obj_of_kind in E; destruct (_ =? K_ZBUF); discriminate E]
  | |- KR (hstore _ _ _ _) => apply KR_hstore_nondef; intros ? ?; discriminate
  | |- KR (keepD _ _ _ _) => apply KR_keep; first [left; reflexivity | right; reflexivity]
  | |- KR (dsl_hdrop _ _ _) => apply KR_hdrop
  | |- KR (dsl_u8) => apply KH_KR, KH_u8
  | |- KR (dsl_u16) => apply KH_KR, KH_u16
  | |- KR (dsl_u32) => apply KH_KR, KH_u32
  | |- KR (dsl_flag) => apply KH_KR, KH_flag
  | |- KR (dsl_choice _) => apply KH_KR, KH_choice
  | |- KR (dsl_bounded _ _) => apply KH_KR, KH_bounded
  | |- KR (dsl_take _ _) => apply KH_KR, KH_take
  | |- KR (dsl_fill _) => apply KH_KR, KH_fill
  | |- KR (DslPrimD.dsl_zalloc _ _ _) => apply KH_KR, KH_zalloc
  | |- KR (DslPrimD.dsl_dup _ _ _ _) => apply KH_KR, KH_dup
  | |- KR (DslPrimD.dsl_cstr _ _ _) => apply KH_KR, KH_cstr
  | |- KR (dsl_note _ _ _ _) => apply KH_KR, KH_note
  | |- KR (dsl_report _ _ _ _ _ _) => apply KH_KR, KH_report
  | |- KR (tget) => apply KH_KR, KH_tget
  | |- KR (tput _) => apply KH_KR, KH_tput
  | |- KR (dsl_hget _ _) => apply KH_KR, KH_hget
  | |- KR (ZHooksD.zliftD _ _ _ _ _) => apply KH_KR, KH_zlift
  | |- KR (refuseD _ _) => apply KH_KR, KH_refuse
  | |- KR (stageD _ _) => apply KH_KR, KH_stage
  | |- KR (hd_get _) => apply KH_KR, KH_hd_get
  | |- KR (hd_new _) => apply KH_KR, KH_hd_new
  | |- KR (hd_put _ _) => apply KH_KR, KH_hd_put
  | |- KR (ib_put _ _) => apply KH_KR, KH_ib_put
  | |- KR (hd_put_sync _ _) => apply KH_KR, KH_hd_put_sync
  | |- KR (report_ihdr _ _ _) => apply KH_KR, KH_report_ihdr
  | |- KR (note_msg _ _ _) => apply KH_KR, KH_note_msg
  | |- KR (note_counters _ _ _) => apply KH_KR, KH_note_counters
  | |- KR (znote _ _ _) => unfold znote
  | |- KR (zreport _ _ _ _ _) => unfold zreport
  | |- KR (let _ := _ in _) => cbv zeta
  end.
Ltac kr_tac := repeat kr_step.

Section NonDef.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation ZS := (z_stepD_all dmalloc dfree get_so set_so).

  Lemma KR_want_inf : KR (want_inf dmalloc dfree get_so set_so).
  Proof. unfold want_inf. kr_tac. Qed.

  Ltac kr_inf :=
    repeat lazymatch goal with
           | |- KR (want_inf _ _ _ _) => apply KR_want_inf
           | _ => kr_step
           end.

  Lemma KR_op0 : KR (ZS 0). Proof. cbn [z_stepD_all]. unfold op_info_r2. kr_inf. Qed.
  Lemma KR_op1 : KR (ZS 1). Proof. cbn [z_stepD_all]. unfold op_compress. kr_inf. Qed.
  Lemma KR_op2 : KR (ZS 2). Proof. cbn [z_stepD_all]. unfold op_uncompress. kr_inf. Qed.
  Lemma KR_op14 : KR (ZS 14). Proof. cbn [z_stepD_all]. unfold op_inf_new. kr_inf. Qed.
  Lemma KR_op15 : KR (ZS 15). Proof. cbn [z_stepD_all]. unfold op_inf_reset_r2. kr_inf. Qed.
  Lemma KR_op16 : KR (ZS 16). Proof. cbn [z_stepD_all]. unfold op_inf_setdict. kr_inf. Qed.
  Lemma KR_op17 : KR (ZS 17). Proof. cbn [z_stepD_all]. unfold op_inf_getdict. kr_inf. Qed.
  Lemma KR_op18 : KR (ZS 18). Proof. cbn [z_stepD_all]. unfold op_inf_header. kr_inf. Qed.
  Lemma KR_op19 : KR (ZS 19). Proof. cbn [z_stepD_all]. unfold op_inf_prime. kr_inf. Qed.
  Lemma KR_op20 : KR (ZS 20). Proof. cbn [z_stepD_all]. unfold op_inf_push. kr_inf. Qed.
  Lemma KR_op21 : KR (ZS 21). Proof. cbn [z_stepD_all]. unfold op_inf_query_r2. kr_inf. Qed.
  Lemma KR_op22 : KR (ZS 22). Proof. cbn [z_stepD_all]. unfold op_inf_sync_r2. kr_inf. Qed.
  Lemma KR_op23 : KR (ZS 23). Proof. cbn [z_stepD_all]. unfold op_inf_copy. kr_inf. Qed.
  Lemma KR_op24 : KR (ZS 24). Proof. cbn [z_stepD_all]. unfold op_inf_back. kr_inf. Qed.
  Lemma KR_op25 : KR (ZS 25). Proof. cbn [z_stepD_all]. unfold op_end. kr_inf. Qed.
  Lemma KR_op26 : KR (ZS 26). Proof. cbn [z_stepD_all]. unfold op_checksum. kr_inf. Qed.
  Lemma KR_op27 : KR (ZS 27). Proof. cbn [z_stepD_all]. unfold op_mutate. kr_inf. Qed.
End NonDef.
