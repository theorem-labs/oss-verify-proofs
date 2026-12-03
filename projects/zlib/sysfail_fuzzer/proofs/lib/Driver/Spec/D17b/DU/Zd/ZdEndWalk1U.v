(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require Import ZiEndWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Tr2.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require HookUProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Sp Require A_closeL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdRawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdModelU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdEndWalkU.
Import ListNotations.
Import ITree.Exc.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Definition de_frees (ds : deflate_state) : list N :=
  oblk (ds_pending_buf_blk ds) ++ oblk (ds_head_blk ds) ++ oblk (ds_prev_blk ds) ++ oblk (ds_window_blk ds) ++ [ds_self_blk ds].

Definition dptr (bl : list (N * (bptr * Z))) (LBL : list block) (ob : option N) (P : Z) : Prop :=
  match ob with
  | Some b => exists blk, bmap bl LBL b = Some blk /\ P = blk_addr blk + HOOK_HDR
  | None => P = 0
  end.

Lemma deflateEnd_run : forall (req garb : Z -> Z -> Z) ds zc (g : zghost), Deflate.deflateStateCheck ds = false ->
  Deflate.deflateEnd_m (hooksD req garb) ds zc g
  = Prog.MRet (zret0 (zc_strm zc) (if ds_status ds =? BUSY_STATE then Z_DATA_ERROR else Z_OK),
               mkG (zg_tick g) (zg_sched32 g) (zg_cfg g) (ZLogFacts.dend_frees ds ++ zg_log g)).
Proof.
  intros req garb ds zc g C. unfold Deflate.deflateEnd_m. rewrite C.
  unfold Deflate.deflateEnd_core, Deflate.try_free, ZLogFacts.dend_frees, ZLogFacts.ofree.
  destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); reflexivity.
Qed.

Lemma rev_dend_frees : forall ds, rev (ZLogFacts.dend_frees ds) = map ZF (de_frees ds).
Proof.
  intros ds. unfold ZLogFacts.dend_frees, de_frees, ZLogFacts.ofree, oblk.
  destruct (ds_pending_buf_blk ds), (ds_head_blk ds), (ds_prev_blk ds), (ds_window_blk ds); reflexivity.
Qed.

Lemma map_ZF_oblk : forall ob, map ZF (oblk ob) = oZF ob.
Proof. intros [b|]; reflexivity. Qed.

Lemma brems_app : forall A B (bl : list (N * (bptr * Z))), brems (A ++ B) bl = brems B (brems A bl).
Proof. induction A as [|b A IH]; intros B bl; cbn; [reflexivity| apply IH]. Qed.

Lemma lrems_app : forall A B (bl : list (N * (bptr * Z))) L, lrems (A ++ B) bl L = lrems B (brems A bl) (lrems A bl L).
Proof. induction A as [|b A IH]; intros B bl L; cbn; [reflexivity| apply IH]. Qed.

Lemma In_lb_remove_keep : forall p x L, In x L -> blk_id x <> p -> In x (lb_remove p L).
Proof.
  intros p x L. induction L as [|b L IH]; intros H NE; [destruct H|].
  destruct H as [<-|H].
  - rewrite HookUProof.lb_remove_cons_keep by exact NE. left. reflexivity.
  - destruct (bptr_eqb (blk_id b) p) eqn:E.
    + apply HookUProof.bptr_eqb_true in E. rewrite HookUProof.lb_remove_cons_drop by exact E. apply IH; assumption.
    + rewrite HookUProof.lb_remove_cons_keep by (intros E'; subst p; rewrite HookUProof.bptr_eqb_self in E; discriminate E).
      right. apply IH; assumption.
Qed.

Lemma de_stage : forall (d : DS) LBo L (ob : option N) P (p0 : bptr),
  lbl_rel (d_blocks d) L -> List.NoDup (map fst (d_blocks d)) -> List.NoDup (map blk_id (LBo ++ L)) ->
  dptr (d_blocks d) L ob P ->
  exists p A n, de_slot d (LBo ++ L) ob p A n P
    /\ de_lb (LBo ++ L) ob p = LBo ++ lrems (oblk ob) (d_blocks d) L
    /\ de_d d ob = sd_blocks d (brems (oblk ob) (d_blocks d))
    /\ (forall b, ob = Some b -> bmap (d_blocks d) L b = Some (p, A, n)).
Proof.
  intros d LBo L ob P p0 LR NDB NDL DP. destruct ob as [b|]; cbn [dptr oblk de_slot de_lb de_d lrems brems] in *.
  - destruct DP as (blk & BM & EP). destruct blk as [[p A] n].
    destruct (HookUProof.bmap_facts _ _ _ _ LR BM) as [LKb INb]. cbn [blk_id blk_size] in LKb.
    exists p, A, n. split; [split; [exact LKb|]; split; [apply in_or_app; right; exact INb| exact EP]|].
    rewrite map_app in NDL. apply HookUProof.nodup_app_split in NDL. destruct NDL as [NDL DJ].
    split.
    + rewrite HookUProof.lb_remove_app.
      rewrite (HookUProof.lb_remove_notin' p LBo).
      2: { intros Hp. apply (DJ p Hp). apply in_map_iff. exists (p, A, n). split; [reflexivity| exact INb]. }
      f_equal. rewrite (A_closeL.lrem_lb_remove b (d_blocks d) L (p, A, n) LR BM NDL). reflexivity.
    + split; [rewrite brem_remove; reflexivity|].
      intros b' E. injection E as <-. exact BM.
  - exists p0, 0, 0. split; [exact DP|]. split; [reflexivity|].
    split; [rewrite HookUProof.sd_blocks_id; reflexivity| intros b' E; discriminate E].
Qed.

Lemma lbl_next : forall bl L ob, lbl_rel bl L -> lbl_rel (brems (oblk ob) bl) (lrems (oblk ob) bl L).
Proof. intros bl L [b|] H; cbn; [rewrite brem_remove; apply lbl_rel_rem; exact H| exact H]. Qed.

Lemma blk_remove_keys : forall b (bl : list (N * (bptr * Z))) x, In x (map fst (blk_remove b bl)) -> In x (map fst bl).
Proof.
  intros b bl x. induction bl as [|[i pq] bl IH]; cbn; [tauto|].
  destruct (i =? b)%N; cbn; [tauto|]. intros [H|H]; [left; exact H| right; apply IH; exact H].
Qed.

Lemma nodup_next : forall bl ob, List.NoDup (map fst bl) -> List.NoDup (map fst (brems (oblk ob) bl)).
Proof.
  intros bl [b|] H; cbn; [rewrite brem_remove| exact H].
  induction bl as [|[i pq] bl IH]; cbn in *; [constructor|].
  apply NoDup_cons_iff in H. destruct H as [NI ND].
  destruct (i =? b)%N; [exact ND|]. cbn. constructor; [| apply IH; exact ND].
  intros Hi. apply NI. eapply blk_remove_keys. exact Hi.
Qed.

Lemma bmap_next : forall bl L ob x blk, List.NoDup (map fst bl) -> lbl_rel bl L -> ob <> Some x ->
  bmap bl L x = Some blk -> bmap (brems (oblk ob) bl) (lrems (oblk ob) bl L) x = Some blk.
Proof.
  intros bl L [b|] x blk ND LR NE H; cbn; [| exact H].
  rewrite brem_remove. rewrite bmap_rem; [exact H| exact ND| intros E; apply NE; rewrite E; reflexivity| exact LR].
Qed.

Lemma dptr_next : forall bl L ob ob2 P, List.NoDup (map fst bl) -> lbl_rel bl L ->
  (forall b, ob2 = Some b -> ob <> Some b) -> dptr bl L ob2 P -> dptr (brems (oblk ob) bl) (lrems (oblk ob) bl L) ob2 P.
Proof.
  intros bl L ob [b2|] P ND LR NE DP; cbn [dptr] in *; [| exact DP].
  destruct DP as (blk & BM & EP). exists blk. split; [| exact EP].
  apply bmap_next; [exact ND| exact LR| apply NE; reflexivity| exact BM].
Qed.

Lemma oblk_disj : forall a (l : list N) x, List.NoDup (oblk a ++ l) -> In x l -> a <> Some x.
Proof.
  intros [b|] l x ND Hx E; [| discriminate E]. injection E as ->. cbn in ND.
  apply NoDup_cons_iff in ND. destruct ND as [NI _]. exact (NI Hx).
Qed.

Lemma nodup_drop_oblk : forall a (l : list N), List.NoDup (oblk a ++ l) -> List.NoDup l.
Proof. intros [b|] l ND; cbn in ND; [apply NoDup_cons_iff in ND; exact (proj2 ND)| exact ND]. Qed.

Lemma in_oblk_app : forall a (l : list N) x, a = Some x -> In x (oblk a ++ l).
Proof. intros a l x ->. left. reflexivity. Qed.

Lemma lrem_sub : forall b bl L x, In x (lrem b bl L) -> In x L.
Proof.
  intros b. induction bl as [|[b' pq] bl IH]; intros [|blk L] x H; cbn in H; try exact H.
  destruct (b' =? b)%N; [right; exact H|].
  destruct H as [<-|H]; [left; reflexivity| right; exact (IH L x H)].
Qed.

Lemma lrems_sub : forall F bl L x, In x (lrems F bl L) -> In x L.
Proof. induction F as [|b F IH]; intros bl L x H; cbn in H; [exact H|]. exact (lrem_sub b bl L x (IH _ _ _ H)). Qed.

Section DEW.

  Context {rc : runConstT}.

End DEW.
