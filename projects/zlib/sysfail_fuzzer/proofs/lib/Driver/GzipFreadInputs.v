(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS A_hsiteSA ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof SA_A29_proof SA_A05_proof_2 BoundedRunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation MD := (DslMonad.MD PStateA AsanCtrl.aptr zt zobj).

Section Inputs.
Variables (d:DS) (c:vmc).
Definition byte := U_u8.u8_val c (to_bytes (d_prog d)).
Definition byte_pc := U_u8.u8_pc c.
Definition byte_d := sd_pc d byte_pc.
Definition byte_c := set_pc c byte_pc.
Definition count := H_u16.u16_val byte_c (to_bytes (d_prog d)).
Definition count_pc := H_u16.u16_pc byte_c (to_bytes (d_prog d)).
Definition count_d := sd_pc byte_d count_pc.
Definition count_c := set_pc byte_c count_pc.
Definition overflow := fst (FlagModel.flagD count_d).
Definition final := snd (FlagModel.flagD count_d).
Definition cells := dsl_flag_spec_r2.flag_vmc count_c (to_bytes (d_prog d)).
Definition arguments {T:Type} (body:N->N->bool->MD T) :=
  bindD (DslPrimD.dsl_choice 17) (fun width=>bindD (DslPrimD.dsl_bounded DslZlib.Lz 4096)
     (fun items=>bindD DslPrimD.dsl_flag (body width items))).
Theorem evaluate hp pay cfg :
  vm_rel hp pay cfg d c -> dinv d ->
  (forall T (body:N->N->bool->MD T) s, arguments body d s = body (Z.to_N (byte mod 17)) (Z.to_N (count mod 4097)) overflow final s) /\
  ArmKitPA.mfSA 0 d final /\ dinv final /\ d_h final=d_h d /\ d_t final=d_t d /\ mv_h cells=mv_h c /\ 0<=byte<256 /\ 0<=count<65536.
Proof.
  intros rel inv. pose proof (di_wf _ inv) as wf. pose proof (vw_cur _ wf) as cursor.
  pose proof rel as (_ & _ & cp & _ & fe & _).
  destruct (A_hsiteSA.u8_simA hp pay cfg d c rel wf) as (value & rel_b & wf_b & _).
  change (fst (A_hsiteS.u8DA d)=byte) in value.
  pose proof (SA_A28_proof.choice_state28A d c cp fe) as state. change (snd (A_hsiteS.u8DA d)=byte_d) in state.
  rewrite state in rel_b,wf_b. change (vm_rel hp pay cfg byte_d byte_c) in rel_b.
  destruct (SA_A05_proof_2.cursor16_model05 hp pay cfg byte_d byte_c rel_b wf_b) as (word & bound & range).
  change (0<=count<65536) in range. change (d_pc byte_d<=count_pc<=d_fe byte_d) in bound.
  assert (size_draw:A_hsiteSA.choiceDA 17 d=(Z.to_N (byte mod 17),byte_d)).
  { unfold A_hsiteSA.choiceDA. destruct (A_hsiteS.u8DA d) as [n st]. cbn in value,state. subst n st.
    rewrite Z2N.inj_mod by (try apply U_u8.u8_val_range;lia). reflexivity. }
  assert (count_draw:BoundedRunA.boundedDA 4096 byte_d=(Z.to_N (count mod 4097),count_d)).
  { unfold BoundedRunA.boundedDA;rewrite word. change (((Z.to_N count mod 4097)%N,count_d)=(Z.to_N (count mod 4097),count_d)).
    rewrite Z2N.inj_mod by lia;reflexivity. }
  split.
  - intros T body s. unfold arguments,bindD,mbind. rewrite ArmKitM1SA.dsl_choice_runAg,size_draw.
    cbn [mret fst snd ITree.ebind ITree.bind]. rewrite BoundedRunA.dsl_bounded_evalSA,count_draw.
    cbn [mret fst snd ITree.ebind ITree.bind]. rewrite FlagModel.dsl_flag_run;reflexivity.
  - assert (bpc:d_pc d<=byte_pc<=d_fe d) by (unfold byte_pc;rewrite <-cp,<-fe;apply U_u8.u8_pc_mono;lia).
    assert (bc:ArmKitPA.mfSA 0 d count_d).
    { change 0 with (0+0). eapply ArmKitPA.mf_transA with (d':=byte_d);try lia;apply SA_A29_proof.mf_sd_pc29;assumption || lia. }
    assert (invc:dinv count_d).
    { unfold count_d. apply SA_A28_proof.dinv_sd_pc28A.
      - apply SA_A28_proof.dinv_sd_pc28A;assumption || lia.
      - change (d_op_off d<=count_pc<=d_fe d). change (byte_pc<=count_pc<=d_fe d) in bound;lia. }
    assert (mf:ArmKitPA.mfSA 0 count_d final).
    { apply FlagModel.flagD_mf. pose proof (vw_cur _ (di_wf _ invc));lia. }
    split;[change 0 with (0+0);eapply ArmKitPA.mf_transA;eassumption || lia|]. split;[apply FlagModel.flagD_dinv;exact invc|].
    destruct (BoundedRunA.bounded_simA hp pay cfg 4096 byte_d byte_c rel_b wf_b) as (_ & rel_c & wf_c & _).
    rewrite count_draw in rel_c,wf_c. cbn [snd] in rel_c,wf_c.
    destruct (FlagModel.flag_sim hp pay cfg count_d count_c rel_c wf_c) as (_ & _ & _ & _ & _ & _ & handles & target & _).
    exact (conj handles (conj target (conj eq_refl (conj (U_u8.u8_val_range _ _) range)))).
Qed.
End Inputs.
