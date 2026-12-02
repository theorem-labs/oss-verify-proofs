(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS GzCloseM GzRunNoWf GzCloseRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

Lemma gz_ntick_app : forall l1 l2, GzRunS.gz_ntick (l1 ++ l2) = (GzRunS.gz_ntick l1 + GzRunS.gz_ntick l2)%nat.
Proof. induction l1 as [|[b r|t|b] l1 IH]; intros l2; cbn; rewrite ?IH; reflexivity. Qed.

Lemma gz_ntick_rev : forall l, GzRunS.gz_ntick (rev l) = GzRunS.gz_ntick l.
Proof. induction l as [|[b r|t|b] l IH]; cbn; rewrite ?gz_ntick_app, ?IH; cbn; lia. Qed.

Lemma m32_succ : forall t, 0 <= t -> t + 1 < 2^32 -> m32 (t + 1) = t + 1.
Proof. intros t H1 H2. change (m32 (t + 1)) with (ticks 1 t). rewrite ticks_eq by lia. lia. Qed.

 
Lemma events_ids : forall es t own gr, GzRunS.gz_events_ok t own gr es -> 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^31 ->
  Forall (fun b => t <= Z.of_N b < t + Z.of_nat (GzRunS.gz_ntick es)) (za_list es) /\ List.NoDup (za_list es).
Proof.
  induction es as [|[b r|i|b] es IH]; intros t own gr E Ht Hn; cbn [za_list GzRunS.gz_ntick GzRunS.gz_events_ok] in *.
  - split; constructor.
  - destruct E as [-> E]. rewrite m32_succ in E by lia.
    destruct (IH (t + 1) own _ E ltac:(lia) ltac:(lia)) as [F ND]. split.
    + constructor; [rewrite Z2N.id by lia; lia|]. eapply Forall_impl; [| exact F]. cbv beta. intros b Hb. lia.
    + constructor; [| exact ND]. intros Hin. pose proof (proj1 (Forall_forall _ _) F _ Hin) as Hb. cbv beta in Hb.
      rewrite Z2N.id in Hb by lia. lia.
  - destruct E as [-> E]. rewrite m32_succ in E by lia.
    destruct (IH (t + 1) own _ E ltac:(lia) ltac:(lia)) as [F ND]. split; [| exact ND].
    eapply Forall_impl; [| exact F]. cbv beta. intros b Hb. lia.
  - destruct E as [_ E]. exact (IH t own gr E Ht Hn).
Qed.

 
Theorem KGZ_J_of_run : GzCloseRunNoWf.gzclose_run_nowf_stmt -> KGZ_J.
Proof.
  intros RUN d1 g Hd Ho Hok Hr. unfold zkillD_gzP, zkillD_gz, DslPrimD.ret.
  assert (HG0 : 0 <= GZCLOSE_TICKS_S) by (unfold GZCLOSE_TICKS_S; lia).
  eapply dT_bind with (R := fun _ d => MJ GZCLOSE_TICKS_S d1 d); [| intros a; apply dT_ret; intros d M; exact M].
  unfold ZHooksS.zliftS, DslPrimD.ret, DslPrimD.modify. apply dT_get_bind. cbv beta.
  pose proof (vw_alloc_n _ (di_wf _ Hd)) as Ha. pose proof (dinv_pc d1 Hd) as Hpc.
  destruct (RUN g Hok (ZHooksS.gs0 d1) eq_refl) as (a & gh' & Erun & Hs & Hc & Hev & Htk & Hn & _ & _ & _).
  cbv beta in Erun. rewrite Erun. cbn [ZHooksS.gs_tick ZHooksS.gs0] in Htk, Hev.
  assert (Hn' : Z.of_nat (GzRunS.gz_ntick (ZHooksS.gs_log gh')) <= GZCLOSE_TICKS_S) by (unfold GzCloseM.GZCLOSE_TICKS_S, GZCLOSE_TICKS_S in *; lia).
  unfold GZCLOSE_TICKS_S in Hn', Hr.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq in Htk by lia.    
  pose proof (events_ids _ _ _ _ Hev ltac:(lia) ltac:(rewrite gz_ntick_rev; lia)) as [F ND]. rewrite gz_ntick_rev in F.
  assert (Hids : logIdsOK (d_alloc_n d1) (ZHooksS.gs_tick gh') (rev (ZHooksS.gs_log gh'))) by (split; [rewrite Htk; exact F| exact ND]).
  eapply dT_bind; [apply replay_J|]. intros []. apply dT_at. intros d (ps & _ & ->). apply dT_modify_bind. apply dT_ret. intros d ->.
  pose proof (dinv_zapply_ids d1 (rev (ZHooksS.gs_log gh')) ps (ZHooksS.gs_tick gh') Hd Hids ltac:(lia)) as D'.
  split; [destruct D' as [W L A' H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn in *; assumption|].
  split; [eapply OKG_eqh; [exact Ho| destruct d1; reflexivity]|].
  unfold GZCLOSE_TICKS_S in *. destruct d1; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
 
 
Lemma clear_facts : forall (d : DS) i, dinv d -> DPRE d -> dinv (hclr i d) /\ OKG (hclr i d).
Proof.
  intros d i Hd [_ [Ho _]]. split; [exact (dinv_clear_slot d i Hd)|]. unfold hclr. apply OKG_set; [exact Ho| cbn; intros g E; discriminate E].
Qed.

Lemma ad_kill_def_inst : forall (d : DS) i z ds (s : PState), dinv d -> DPRE d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
  tall (fun p : (unit * DS) * PState => dinv (snd (fst p))) (zkillD_defP z ds (hclr i d) s).
Proof.
  intros d i z ds s Hd Hp _. destruct (clear_facts d i Hd Hp) as [D1 O1].
  eapply tall_mono; [exact (kill_def_J z ds (hclr i d) D1 O1 (hclr i d) s eq_refl)|]. intros p (D & _ & _). exact D.
Qed.

Lemma ad_kill_inf_inst : forall (d : DS) i z st (s : PState), dinv d -> DPRE d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
  tall (fun p : (unit * DS) * PState => dinv (snd (fst p))) (zkillD_infP z st (hclr i d) s).
Proof.
  intros d i z st s Hd Hp _. destruct (clear_facts d i Hd Hp) as [D1 O1].
  eapply tall_mono; [exact (kill_inf_J z st (hclr i d) D1 O1 (hclr i d) s eq_refl)|]. intros p (D & _ & _). exact D.
Qed.

Lemma ad_kill_gz_inst : GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  forall (d : DS) i g (s : PState), dinv d -> DPRE d -> d_alloc_n d + GZCLOSE_TICKS_S < 2^31 ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
    tall (fun p : (unit * DS) * PState => dinv (snd (fst p))) (zkillD_gzP g (hclr i d) s).
Proof.
  intros RUN d i g s Hd Hp Hr Eg. destruct (clear_facts d i Hd Hp) as [D1 O1].
  assert (R1 : d_alloc_n (hclr i d) + GZCLOSE_TICKS_S < 2^31) by (destruct d; exact Hr).
  eapply tall_mono; [exact (KGZ_J_of_run RUN (hclr i d) g D1 O1 (proj1 (proj2 Hp) i g Eg) R1 (hclr i d) s eq_refl)|].
  intros p (D & _ & _). exact D.
Qed.
