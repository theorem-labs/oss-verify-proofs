(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzCloseRunS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export SysWfKeepD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Ltac khs_go :=
  repeat lazymatch goal with
         | |- KHSa _ _ (bindD tget _) => apply KHSa_tget; intros ? ?
         | |- KHSa _ _ (bindD _ _) => apply KHSa_bind; [| intros]
         | |- KHSa _ _ (dsl_note _ _ _ _) => apply KHSa_of, KHS_note
         | |- KHSa _ _ (dsl_report _ _ _ _ _ _) => apply KHSa_of, KHS_report
         | |- KHSa _ _ (dsl_choice _) => apply KHSa_of, KHS_choice
         | |- KHSa _ _ (dsl_hget _ _) => apply KHSa_of, KHS_hget
         | |- KHSa _ _ (dsl_take _ _) => apply KHSa_of, KHS_take
         | |- KHSa _ _ (dsl_bounded _ _) => apply KHSa_of, KHS_bounded
         | |- KHSa _ _ (dsl_fill _) => apply KHSa_of, KHS_fill
         | |- KHSa _ _ tget => apply KHSa_of, KHS_tget
          
         | |- KHSa _ _ (ZHooksD.zliftD _ _ _ _ _) => apply KHSa_of, KHS_zlift
         | |- KHSa _ _ (ZHooksS.zliftZC _ _ _ _ _) => apply KHSa_of, KHS_zliftZC
         | |- KHSa _ _ (refuseD _ _) => apply KHSa_of, KHS_refuse
         | |- KHSa _ _ (DslPrimD.dsl_zalloc _ _ _) => apply KHSa_of, KHS_zalloc
         | |- KHSa _ _ (DslPrimD.dsl_dup _ _ _ _) => apply KHSa_of, KHS_dup
         | |- KHSa _ _ (DslPrimD.dsl_cstr _ _ _) => apply KHSa_of, KHS_cstr
         | |- KHSa _ _ (dsl_u8) => apply KHSa_of, KHS_u8
         | |- KHSa _ _ (dsl_u16) => apply KHSa_of, KHS_u16
         | |- KHSa _ _ (dsl_u32) => apply KHSa_of, KHS_u32
         | |- KHSa _ _ (dsl_flag) => apply KHSa_of, KHS_flag
         | |- KHSa _ _ (znote _ _ _) => unfold znote
         | |- KHSa _ _ (zreport _ _ _ _ _) => unfold zreport
         

         | |- KHSa _ _ (tput _) => first [apply KHSa_tput; assumption | khs_step]
         | |- _ => khs_step
         end.

Section Helpers.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Variable I : SysState.sysS -> Prop.    
  #[local] Abbreviation KILL := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).
   
  Hypothesis KW_hclear : forall slot, KW I (dsl_hclear (St:=St) KILL slot).
  Hypothesis KW_hput : forall L kind p n, (forall g, p = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g) ->
    KW I (dsl_hput (St:=St) L KILL kind p n).
  Hypothesis KW_hdrop : forall L kind, KW I (dsl_hdrop (St:=St) L KILL kind).

   
  Lemma KW_let : forall {A B} (v : A) (b : A -> DslMonad.MD St ptr zt zobj B), (forall x, KW I (b x)) -> KW I (let x := v in b x).
  Proof. intros A B v b H. exact (H v). Qed.
   
  Lemma KW_hstore_nongz : forall slot kind p n, (forall g, p <> ZO_gz g) -> KW I (hstore (St:=St) (ptr:=ptr) slot kind p n).
  Proof.
    intros slot kind p n Np. unfold hstore, DslPrimD.modify.
    apply (KW_modify_set I slot(fun _ => {| h_kind := kind; h_p := Some p; h_n := n |})).
    intros _ g E. cbn in E. injection E as E. exfalso. exact (Np g E).
  Qed.
  Lemma KHS_hd_get : forall id, KHS (hd_get (St:=St) (ptr:=ptr) id).
  Proof. intros id. khs_start. unfold hd_get, DslPrimD.ret. khs_go. Qed.
  Lemma KHS_hd_put : forall id h, KHS (hd_put (St:=St) (ptr:=ptr) id h).
  Proof. intros id h0. khs_start. unfold hd_put. khs_go. Qed.
  Lemma KHS_hd_new : forall h, KHS (hd_new (St:=St) (ptr:=ptr) h).
  Proof. intros h0. khs_start. unfold hd_new, DslPrimD.ret. khs_go. Qed.
  Lemma KHS_ib_put : forall id b, KHS (ib_put (St:=St) (ptr:=ptr) id b).
  Proof. intros id b. khs_start. unfold ib_put. khs_go. Qed.
  Lemma KHS_hd_put_sync : forall id h, KHS (hd_put_sync (St:=St) (ptr:=ptr) id h).
  Proof.
    intros id h0. khs_start. unfold hd_put_sync, DslPrimD.ret.
    repeat lazymatch goal with
           | |- KHSa _ _ (hd_put _ _) => apply KHSa_of, KHS_hd_put
           | |- _ => khs_go
           end.
  Qed.
  Lemma KHS_report_ihdr : forall what, KHS (report_ihdr (ptr:=ptr) get_so set_so what).
  Proof. intros what. khs_start. unfold report_ihdr, znote, zreport, DslPrimD.ret. khs_go. Qed.
  Lemma KHS_note_msg : forall z, KHS (note_msg (ptr:=ptr) get_so set_so z).
  Proof. intros z. khs_start. unfold note_msg, znote, zreport. khs_go. Qed.
  Lemma KHS_note_counters : forall z, KHS (note_counters (ptr:=ptr) get_so set_so z).
  Proof. intros z. khs_start. unfold note_counters, znote. khs_go. Qed.
  Lemma KHS_stage : forall cap kind, KHS (stageD (St:=St) (ptr:=ptr) cap kind).
  Proof. intros cap kind. khs_start. unfold stageD, DslPrimD.ret. khs_go. Qed.
   
  Lemma KW_keep : forall kind p, (kind = K_RAW \/ kind = K_ZBUF) -> KW I (keepD dmalloc dfree kind p).
  Proof.
    intros kind p Hk. unfold keepD, DslPrimD.ret. destruct p as [|b p]; [apply KW_ret|].
    apply KW_bind; [apply KW_of_KHS, KHS_dup| intros q]. destruct q as [bs|]; [| apply KW_ret].
    apply KW_bind; [| intros; apply KW_ret].
    apply KW_hput. intros g E. injection E as E. unfold obj_of_kind in E.
    destruct (kind =? K_ZBUF); discriminate E.
  Qed.
End Helpers.

 
Ltac kw_step :=
  lazymatch goal with
  

  | |- KW _ (bindD tget (fun t => bindD (tput (@?F t)) (@?G t))) =>
      first [solve [apply KW_of_KHS; khs_start; khs_go] | apply KW_bind; [| intros]]
  | |- KW _ (bindD _ _) => apply KW_bind; [| intros]
  | |- KW _ (if _ then _ else _) => apply KW_if
  | |- KW _ (match ?x with _ => _ end) => destruct x
  | |- KW _ (DslPrimD.ret _) => apply KW_ret
  | |- KW _ (retD _) => apply KW_ret
  | |- KW _ (unrD) => apply KW_unr
  | |- KW _ (dsl_hput _ _ _ _ _) =>
       
      lazymatch goal with H : forall _ _ _ _, _ -> KW _ (dsl_hput _ _ _ _ _) |- _ => apply H end;
      intros ? E; first [discriminate E | unfold obj_of_kind in E; destruct (_ =? K_ZBUF); discriminate E]
  | |- KW _ (hstore _ _ _ _) => apply KW_hstore_nongz; intros ?; discriminate
  | |- KW _ (keepD _ _ _ _) => apply KW_keep; [assumption ..| first [left; reflexivity | right; reflexivity]]
  | |- KW _ (dsl_hdrop _ _ _) => lazymatch goal with H : forall _ _, KW _ (dsl_hdrop _ _ _) |- _ => apply H end
  | |- KW _ (dsl_hclear _ _) => lazymatch goal with H : forall _, KW _ (dsl_hclear _ _) |- _ => apply H end
  | |- KW _ (dsl_u8) => apply KW_of_KHS, KHS_u8
  | |- KW _ (dsl_u16) => apply KW_of_KHS, KHS_u16
  | |- KW _ (dsl_u32) => apply KW_of_KHS, KHS_u32
  | |- KW _ (dsl_flag) => apply KW_of_KHS, KHS_flag
  | |- KW _ (dsl_choice _) => apply KW_of_KHS, KHS_choice
  | |- KW _ (dsl_bounded _ _) => apply KW_of_KHS, KHS_bounded
  | |- KW _ (dsl_take _ _) => apply KW_of_KHS, KHS_take
  | |- KW _ (dsl_fill _) => apply KW_of_KHS, KHS_fill
  | |- KW _ (DslPrimD.dsl_zalloc _ _ _) => apply KW_of_KHS, KHS_zalloc
  | |- KW _ (DslPrimD.dsl_dup _ _ _ _) => apply KW_of_KHS, KHS_dup
  | |- KW _ (DslPrimD.dsl_cstr _ _ _) => apply KW_of_KHS, KHS_cstr
  | |- KW _ (dsl_note _ _ _ _) => apply KW_of_KHS, KHS_note
  | |- KW _ (dsl_report _ _ _ _ _ _) => apply KW_of_KHS, KHS_report
  | |- KW _ (tget) => apply KW_of_KHS, KHS_tget
  | |- KW _ (dsl_hget _ _) => apply KW_of_KHS, KHS_hget
  | |- KW _ (handle_at _) => apply KW_of_KHS, KHS_handle_at
  | |- KW _ (ZHooksD.zliftD _ _ _ _ _) => apply KW_of_KHS, KHS_zlift
  | |- KW _ (ZHooksS.zliftZC _ _ _ _ _) => apply KW_of_KHS, KHS_zliftZC
  | |- KW _ (refuseD _ _) => apply KW_of_KHS, KHS_refuse
  | |- KW _ (stageD _ _) => apply KW_of_KHS, KHS_stage
  | |- KW _ (hd_get _) => apply KW_of_KHS, KHS_hd_get
  | |- KW _ (hd_new _) => apply KW_of_KHS, KHS_hd_new
  | |- KW _ (hd_put _ _) => apply KW_of_KHS, KHS_hd_put
  | |- KW _ (ib_put _ _) => apply KW_of_KHS, KHS_ib_put
  | |- KW _ (hd_put_sync _ _) => apply KW_of_KHS, KHS_hd_put_sync
  | |- KW _ (report_ihdr _ _ _) => apply KW_of_KHS, KHS_report_ihdr
  | |- KW _ (note_msg _ _ _) => apply KW_of_KHS, KHS_note_msg
  | |- KW _ (note_counters _ _ _) => apply KW_of_KHS, KHS_note_counters
  | |- KW _ (znote _ _ _) => unfold znote
  | |- KW _ (zreport _ _ _ _ _) => unfold zreport
  | |- KW ?I (let x := ?v in @?b x) => apply (KW_let I v b); intros ?
  end.
Ltac kw_tac := repeat kw_step.

Section Ops.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Variable I : SysState.sysS -> Prop.    
  #[local] Abbreviation KILL := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).
  Hypothesis KW_hclear : forall slot, KW I (dsl_hclear (St:=St) KILL slot).
  Hypothesis KW_hput : forall L kind p n, (forall g, p = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g) ->
    KW I (dsl_hput (St:=St) L KILL kind p n).
  Hypothesis KW_hdrop : forall L kind, KW I (dsl_hdrop (St:=St) L KILL kind).
  #[local] Abbreviation ZS := (z_stepD_all dmalloc dfree get_so set_so).

  Lemma KW_want_inf : KW I (want_inf dmalloc dfree get_so set_so).
  Proof using KW_hclear KW_hput KW_hdrop. unfold want_inf. kw_tac. Qed.
  Lemma KW_want_def : KW I (want_def dmalloc dfree get_so set_so).
  Proof using KW_hclear KW_hput KW_hdrop. unfold want_def. kw_tac. Qed.

  Ltac kw_ops :=
    repeat lazymatch goal with
           | |- KW _ (want_inf _ _ _ _) => apply KW_want_inf
           | |- KW _ (want_def _ _ _ _) => apply KW_want_def
           | _ => kw_step
           end.

  Lemma KW_op0 : KW I (ZS 0). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_info_r2. kw_ops. Qed.
  Lemma KW_op1 : KW I (ZS 1). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_compress. kw_ops. Qed.
  Lemma KW_op2 : KW I (ZS 2). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_uncompress. kw_ops. Qed.
  Lemma KW_op3 : KW I (ZS 3). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_def_new. kw_ops. Qed.
  Lemma KW_op4 : KW I (ZS 4). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_def_params_r2. kw_ops. Qed.
  Lemma KW_op5 : KW I (ZS 5). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_def_tune. kw_ops. Qed.
  Lemma KW_op6 : KW I (ZS 6). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_def_setdict. kw_ops. Qed.
  Lemma KW_op7 : KW I (ZS 7). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_def_getdict_r2. kw_ops. Qed.
  Lemma KW_op8 : KW I (ZS 8). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_def_header. kw_ops. Qed.
  Lemma KW_op9 : KW I (ZS 9). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_def_prime. kw_ops. Qed.
  Lemma KW_op10 : KW I (ZS 10). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_def_push_r2. kw_ops. Qed.
  Lemma KW_op11 : KW I (ZS 11). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_def_query. kw_ops. Qed.
  Lemma KW_op12 : KW I (ZS 12). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_def_copy. kw_ops. Qed.
  Lemma KW_op13 : KW I (ZS 13). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_def_reset_r2. kw_ops. Qed.
  Lemma KW_op14 : KW I (ZS 14). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_inf_new. kw_ops. Qed.
  Lemma KW_op15 : KW I (ZS 15). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_inf_reset_r2. kw_ops. Qed.
  Lemma KW_op16 : KW I (ZS 16). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_inf_setdict. kw_ops. Qed.
  Lemma KW_op17 : KW I (ZS 17). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_inf_getdict. kw_ops. Qed.
  Lemma KW_op18 : KW I (ZS 18). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_inf_header. kw_ops. Qed.
  Lemma KW_op19 : KW I (ZS 19). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_inf_prime. kw_ops. Qed.
  Lemma KW_op20 : KW I (ZS 20). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_inf_push. kw_ops. Qed.
  Lemma KW_op21 : KW I (ZS 21). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_inf_query_r2. kw_ops. Qed.
  Lemma KW_op22 : KW I (ZS 22). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_inf_sync_r2. kw_ops. Qed.
  Lemma KW_op23 : KW I (ZS 23). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_inf_copy. kw_ops. Qed.
  Lemma KW_op24 : KW I (ZS 24). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_inf_back. kw_ops. Qed.
  Lemma KW_op25 : KW I (ZS 25). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_end. kw_ops. Qed.
  Lemma KW_op26 : KW I (ZS 26). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_checksum. kw_ops. Qed.
  Lemma KW_op27 : KW I (ZS 27). Proof using KW_hclear KW_hput KW_hdrop. cbn [z_stepD_all]. unfold op_mutate. kw_ops. Qed.
End Ops.
