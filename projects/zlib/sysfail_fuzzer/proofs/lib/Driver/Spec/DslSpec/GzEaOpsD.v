(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzStateS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export SysWfKeepD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section KHLogic.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  #[local] Abbreviation MD := (DslMonad.MD St ptr zt zobj).

   
  Definition KH (Hh : list (handle zobj) -> Prop) {A} (m : MD A) : Prop :=
    dT (fun d : DS => Hh (d_h d)) m (fun _ d => Hh (d_h d)).

  Variable Hh : list (handle zobj) -> Prop.

   
  Lemma KH_of_KHS : forall {A} (m : MD A), KHS m -> KH Hh m.
  Proof.
    intros A m H. apply dT_at. intros d0 H0.
    eapply dT_conseq; [exact (H (d_h d0) (zt_sys (d_t d0)))| intros d ->; split; reflexivity|].
    intros a d [E1 _]. rewrite E1. exact H0.
  Qed.
  Lemma KH_ret : forall {A} (a : A), KH Hh (retD a).
  Proof. intros A a. apply dT_ret. auto. Qed.
  Lemma KH_bind : forall {A B} (m : MD A) (f : A -> MD B), KH Hh m -> (forall a, KH Hh (f a)) -> KH Hh (bindD m f).
  Proof. intros A B m f Hm Hf. eapply dT_bind; [exact Hm| intros a; exact (Hf a)]. Qed.
  Lemma KH_unr : forall {A}, KH Hh (unrD (A:=A)).
  Proof. intros A. apply dT_unr. Qed.
  Lemma KH_if : forall {A} (b : bool) (m1 m2 : MD A), KH Hh m1 -> KH Hh m2 -> KH Hh (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
  Lemma KH_let : forall {A B} (v : A) (b : A -> MD B), (forall x, KH Hh (b x)) -> KH Hh (let x := v in b x).
  Proof. intros A B v b H. exact (H v). Qed.
   
  Lemma KH_modify : forall f, (forall d : DS, Hh (d_h d) -> Hh (d_h (f d))) -> KH Hh (modifyD f).
  Proof. intros f Hf. apply dT_modify. intros d H. exact (Hf d H). Qed.
   
  Lemma KH_tput : forall t, KH Hh (tput (St:=St) (ptr:=ptr) (T:=zt) (H:=zobj) t).
  Proof. intros t. unfold tput, DslPrimD.modify. apply KH_modify. intros d H. destruct d. exact H. Qed.
End KHLogic.

 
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
  Variable Hh : list (handle zobj) -> Prop.    
  Variable G : GzStateS.gzst -> Prop.    
  Hypothesis Hh_set_nongz : forall h i e, Hh h -> (forall g, h_p e <> Some (ZO_gz g)) -> Hh (set_nthN i h e).
  #[local] Abbreviation KILL := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).
  Hypothesis KH_hput : forall L kind p n, (forall g, p = Some (ZO_gz g) -> G g) ->
    KH Hh (dsl_hput (St:=St) L KILL kind p n).

   
  Lemma KH_hstore_nongz : forall slot kind p n, (forall g, p <> ZO_gz g) -> KH Hh (hstore (St:=St) (ptr:=ptr) slot kind p n).
  Proof using Hh_set_nongz.
    intros slot kind p n Np. unfold hstore, DslPrimD.modify. apply KH_modify. intros d H. destruct d. cbn.
    apply Hh_set_nongz; [exact H|]. intros g E. cbn in E. injection E as E. exact (Np g E).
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
   
  Lemma KH_keep : forall kind p, KH Hh (keepD dmalloc dfree kind p).
  Proof using KH_hput.
    intros kind p. unfold keepD, DslPrimD.ret. destruct p as [|b p]; [apply KH_ret|].
    apply KH_bind; [apply KH_of_KHS, KHS_dup| intros q]. destruct q as [bs|]; [| apply KH_ret].
    apply KH_bind; [| intros; apply KH_ret].
    apply KH_hput. intros g E. injection E as E. unfold obj_of_kind in E.
    destruct (kind =? K_ZBUF); discriminate E.
  Qed.
  Lemma KH_keep_cap : forall kind cap p, KH Hh (keep_capD dmalloc dfree kind cap p).
  Proof using KH_hput.
    intros kind cap p. unfold keep_capD, DslPrimD.ret. destruct p as [|b p]; [apply KH_ret|].
    apply KH_bind; [apply KH_of_KHS, KHS_dup| intros q]. destruct q as [bs|]; [| apply KH_ret].
    apply KH_bind; [| intros; apply KH_ret].
    apply KH_hput. intros g E. injection E as E. unfold obj_of_kind in E.
    destruct (kind =? K_ZBUF); discriminate E.
  Qed.
End Helpers.

 
Ltac kh_step :=
  lazymatch goal with
  | |- KH _ (bindD tget (fun t => bindD (tput (@?F t)) (@?G t))) =>
      first [solve [apply KH_of_KHS; khs_start; khs_go] | apply KH_bind; [| intros]]
  | |- KH _ (bindD _ _) => apply KH_bind; [| intros]
  | |- KH _ (if _ then _ else _) => apply KH_if
  | |- KH _ (match ?x with _ => _ end) => destruct x
  | |- KH _ (DslPrimD.ret _) => apply KH_ret
  | |- KH _ (retD _) => apply KH_ret
  | |- KH _ (unrD) => apply KH_unr
  | |- KH _ (dsl_hput _ _ _ _ _) =>
      lazymatch goal with H : forall _ _ _ _, _ -> KH _ (dsl_hput _ _ _ _ _) |- _ => apply H end;
      intros ? E; first [discriminate E | unfold obj_of_kind in E; destruct (_ =? K_ZBUF); discriminate E]
  | |- KH _ (hstore _ _ _ _) => apply KH_hstore_nongz; [assumption| intros ?; discriminate]
  | |- KH _ (keepD _ _ _ _) => eapply KH_keep; eassumption
  | |- KH _ (keep_capD _ _ _ _ _) => eapply KH_keep_cap; eassumption
  | |- KH _ (dsl_hdrop _ _ _) => lazymatch goal with H : forall _ _, KH _ (dsl_hdrop _ _ _) |- _ => apply H end
  | |- KH _ (dsl_hclear _ _) => lazymatch goal with H : forall _, KH _ (dsl_hclear _ _) |- _ => apply H end
  | |- KH _ (tput _) => apply KH_tput
  | |- KH _ (DslPrimD.modify (fun d => sd_h d (forget_fd _ (d_h d)))) =>
      unfold DslPrimD.modify; apply KH_modify; intros [] ?; cbn;
      lazymatch goal with H : forall _ _, _ -> _ (forget_fd _ _) |- _ => apply H; assumption end
  | |- KH _ (dsl_u8) => apply KH_of_KHS, KHS_u8
  | |- KH _ (dsl_u16) => apply KH_of_KHS, KHS_u16
  | |- KH _ (dsl_u32) => apply KH_of_KHS, KHS_u32
  | |- KH _ (dsl_flag) => apply KH_of_KHS, KHS_flag
  | |- KH _ (dsl_choice _) => apply KH_of_KHS, KHS_choice
  | |- KH _ (dsl_bounded _ _) => apply KH_of_KHS, KHS_bounded
  | |- KH _ (dsl_take _ _) => apply KH_of_KHS, KHS_take
  | |- KH _ (dsl_fill _) => apply KH_of_KHS, KHS_fill
  | |- KH _ (DslPrimD.dsl_zalloc _ _ _) => apply KH_of_KHS, KHS_zalloc
  | |- KH _ (DslPrimD.dsl_dup _ _ _ _) => apply KH_of_KHS, KHS_dup
  | |- KH _ (DslPrimD.dsl_cstr _ _ _) => apply KH_of_KHS, KHS_cstr
  | |- KH _ (dsl_note _ _ _ _) => apply KH_of_KHS, KHS_note
  | |- KH _ (dsl_report _ _ _ _ _ _) => apply KH_of_KHS, KHS_report
  | |- KH _ (tget) => apply KH_of_KHS, KHS_tget
  | |- KH _ (dsl_hget _ _) => apply KH_of_KHS, KHS_hget
  | |- KH _ (handle_at _) => apply KH_of_KHS, KHS_handle_at
  | |- KH _ (ZHooksD.zliftD _ _ _ _ _) => apply KH_of_KHS, KHS_zlift
  | |- KH _ (ZHooksS.zliftZC _ _ _ _ _) => apply KH_of_KHS, KHS_zliftZC
  | |- KH _ (refuseD _ _) => apply KH_of_KHS, KHS_refuse
  | |- KH _ (stageD _ _) => apply KH_of_KHS, KHS_stage
  | |- KH _ (hd_get _) => apply KH_of_KHS, KHS_hd_get
  | |- KH _ (hd_new _) => apply KH_of_KHS, KHS_hd_new
  | |- KH _ (hd_put _ _) => apply KH_of_KHS, KHS_hd_put
  | |- KH _ (ib_put _ _) => apply KH_of_KHS, KHS_ib_put
  | |- KH _ (hd_put_sync _ _) => apply KH_of_KHS, KHS_hd_put_sync
  | |- KH _ (report_ihdr _ _ _) => apply KH_of_KHS, KHS_report_ihdr
  | |- KH _ (note_msg _ _ _) => apply KH_of_KHS, KHS_note_msg
  | |- KH _ (note_counters _ _ _) => apply KH_of_KHS, KHS_note_counters
  | |- KH _ (znote _ _ _) => unfold znote
  | |- KH _ (zreport _ _ _ _ _) => unfold zreport
  | |- KH ?Hh (let x := ?v in @?b x) => apply (KH_let Hh v b); intros ?
  end.
Ltac kh_tac := repeat kh_step.

Section Ops.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Variable Hh : list (handle zobj) -> Prop.    
  Variable G : GzStateS.gzst -> Prop.    
  Hypothesis Hh_set_nongz : forall h i e, Hh h -> (forall g, h_p e <> Some (ZO_gz g)) -> Hh (set_nthN i h e).
  Hypothesis Hh_forget_fd : forall h fd, Hh h -> Hh (forget_fd fd h).
  #[local] Abbreviation KILL := (z_killS (zkillD_def dmalloc dfree) (zkillD_inf dmalloc dfree) (zkillD_gz dmalloc dfree)).
   
  Hypothesis KH_hclear : forall slot, KH Hh (dsl_hclear (St:=St) KILL slot).
  Hypothesis KH_hput : forall L kind p n, (forall g, p = Some (ZO_gz g) -> G g) ->
    KH Hh (dsl_hput (St:=St) L KILL kind p n).
  Hypothesis KH_hdrop : forall L kind, KH Hh (dsl_hdrop (St:=St) L KILL kind).
  #[local] Abbreviation ZS := (z_stepD_all dmalloc dfree get_so set_so).

  Lemma KH_want_inf : KH Hh (want_inf dmalloc dfree get_so set_so).
  Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. unfold want_inf. kh_tac. Qed.
  Lemma KH_want_def : KH Hh (want_def dmalloc dfree get_so set_so).
  Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. unfold want_def. kh_tac. Qed.

  Ltac kh_ops :=
    repeat lazymatch goal with
           | |- KH _ (want_inf _ _ _ _) => apply KH_want_inf
           | |- KH _ (want_def _ _ _ _) => apply KH_want_def
           | _ => kh_step
           end.

  Lemma KH_op0 : KH Hh (ZS 0). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_info_r2. kh_ops. Qed.
  Lemma KH_op1 : KH Hh (ZS 1). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_compress. kh_ops. Qed.
  Lemma KH_op2 : KH Hh (ZS 2). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_uncompress. kh_ops. Qed.
  Lemma KH_op3 : KH Hh (ZS 3). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_def_new. kh_ops. Qed.
  Lemma KH_op4 : KH Hh (ZS 4). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_def_params_r2. kh_ops. Qed.
  Lemma KH_op5 : KH Hh (ZS 5). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_def_tune. kh_ops. Qed.
  Lemma KH_op6 : KH Hh (ZS 6). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_def_setdict. kh_ops. Qed.
  Lemma KH_op7 : KH Hh (ZS 7). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_def_getdict_r2. kh_ops. Qed.
  Lemma KH_op8 : KH Hh (ZS 8). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_def_header. kh_ops. Qed.
  Lemma KH_op9 : KH Hh (ZS 9). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_def_prime. kh_ops. Qed.
  Lemma KH_op10 : KH Hh (ZS 10). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_def_push_r2. kh_ops. Qed.
  Lemma KH_op11 : KH Hh (ZS 11). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_def_query. kh_ops. Qed.
  Lemma KH_op12 : KH Hh (ZS 12). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_def_copy. kh_ops. Qed.
  Lemma KH_op13 : KH Hh (ZS 13). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_def_reset_r2. kh_ops. Qed.
  Lemma KH_op14 : KH Hh (ZS 14). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_inf_new. kh_ops. Qed.
  Lemma KH_op15 : KH Hh (ZS 15). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_inf_reset_r2. kh_ops. Qed.
  Lemma KH_op16 : KH Hh (ZS 16). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_inf_setdict. kh_ops. Qed.
  Lemma KH_op17 : KH Hh (ZS 17). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_inf_getdict. kh_ops. Qed.
  Lemma KH_op18 : KH Hh (ZS 18). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_inf_header. kh_ops. Qed.
  Lemma KH_op19 : KH Hh (ZS 19). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_inf_prime. kh_ops. Qed.
  Lemma KH_op20 : KH Hh (ZS 20). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_inf_push. kh_ops. Qed.
  Lemma KH_op21 : KH Hh (ZS 21). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_inf_query_r2. kh_ops. Qed.
  Lemma KH_op22 : KH Hh (ZS 22). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_inf_sync_r2. kh_ops. Qed.
  Lemma KH_op23 : KH Hh (ZS 23). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_inf_copy. kh_ops. Qed.
  Lemma KH_op24 : KH Hh (ZS 24). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_inf_back. kh_ops. Qed.
  Lemma KH_op25 : KH Hh (ZS 25). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_end. kh_ops. Qed.
  Lemma KH_op26 : KH Hh (ZS 26). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_checksum. kh_ops. Qed.
  Lemma KH_op27 : KH Hh (ZS 27). Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. cbn [z_stepD_all]. unfold op_mutate. kh_ops. Qed.

   
  Lemma KH_op28 : KH Hh (@SysArmsS.op_sys_plan St ptr get_so set_so).
  Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. unfold SysArmsS.op_sys_plan. kh_ops. Qed.
  Lemma KH_op29 : KH Hh (@SysArmsS.op_file_set St ptr get_so set_so).
  Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. unfold SysArmsS.op_file_set. kh_ops. Qed.
  Lemma KH_op30 : KH Hh (@SysArmsS.op_file_get St ptr dmalloc dfree get_so set_so).
  Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. unfold SysArmsS.op_file_get. kh_ops. Qed.
  Lemma KH_op31 : KH Hh (@SysArmsS.op_file_unlink St ptr get_so set_so).
  Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. unfold SysArmsS.op_file_unlink. kh_ops. Qed.
  Lemma KH_op32 : KH Hh (@SysArmsS.op_sys_stat St ptr get_so set_so).
  Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. unfold SysArmsS.op_sys_stat. kh_ops. Qed.
  Lemma KH_op33 : KH Hh (@SysArmsS.op_fd_open St ptr dmalloc dfree get_so set_so).
  Proof using Hh_set_nongz KH_hclear KH_hput KH_hdrop. unfold SysArmsS.op_fd_open. kh_ops. Qed.
  Lemma KH_op34 : KH Hh (@SysArmsS.op_fd_close St ptr get_so set_so).
  Proof using Hh_set_nongz Hh_forget_fd KH_hclear KH_hput KH_hdrop. unfold SysArmsS.op_fd_close. kh_ops. Qed.
End Ops.
