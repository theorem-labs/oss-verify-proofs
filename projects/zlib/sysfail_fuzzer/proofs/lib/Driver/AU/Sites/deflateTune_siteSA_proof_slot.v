(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA BlkFactsKA LibRepAP KillKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdDeflRepA ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import deflateTune_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateReset_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdHdrpApiU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import deflateTune_siteSA_proof_agree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Lemma dinv_def_keepS : forall (d : DS) (i : N) z ds' n,
  dinv d -> 0 <= n < 2^64 -> dinv (deflateReset_siteSA.def_slot_setSA d i z ds' n).
Proof.
  intros d i z ds' n D Hn. pose proof (vw_h_len _ (di_wf _ D)) as Hlen. unfold deflateReset_siteSA.def_slot_setSA.
  apply SpinePureSA.dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; unfold K_DEF; lia].
  - rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact (di_h0 _ D)| cbn; unfold K_DEF; intros H; lia].
  - rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; discriminate E].
Qed.
Lemma hs_rel_set_hpS : forall (hp : option DslZlibS.zobj -> Z -> Prop) hs cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> 0 <= pv < 2^64 -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *.
    destruct R1 as (R1a & R1b & R1c & R1d). rewrite EK, EN. split; [exact R1a|]. split; [exact (EP p R1b R1c)|].
    split; [exact R1c| exact R1d].
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.
Lemma vm_rel_sd_hS : forall (hp : option DslZlibS.zobj -> Z -> Prop) PAY CFG (d : DS) c hs,
  vm_rel hp PAY CFG d c -> hs_rel hp hs (mv_h c) -> vm_rel hp PAY CFG (sd_h d hs) c.
Proof.
  intros hp PAY CFG d c hs R H.
  pose proof R as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20
                   & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
  unfold vm_rel. cbn -[zlength]. tauto.
Qed.
Section TuneSlot.
  Context {rc : runConstT}.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation LIB := (librepA ZdRepA.srep_defA srep_infA trepA tfpA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
  #[local] Abbreviation LIBH := (librepAH ZdRepA.srep_defA srep_infA trepA tfpA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
  #[local] Abbreviation AHEAPa := (AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (AMalloc_iface.aci AI).

  Hypothesis REPL : rep_lawsA ZdRepA.srep_defA srep_infA trepA tfpA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA.
  Lemma tune_slot_updateSA : forall (d : DS) (c : vmc) m m' LA LBL HA slot z ds ds' hn pv F,
    LIBH HA m d (pws c) LA LBL -> dinv d -> vm_rel hpA (ac_pay F) (ac_cfg F) d c ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv -> def_blksA ds' = def_blksA ds -> ds_gzhead ds' = ds_gzhead ds ->
    (ZtInvU.def_hdr_ok (d_t d) hn ds -> ZtInvU.def_hdr_ok (d_t d) hn ds') ->
    ZdRepA.srep_defA m' (bmapA (d_blocks d) LBL) HA pv z ds' ->
    keepsA m m' (fun a => statics_rngA a \/ tfpA (d_t d) LA HA a \/ exists j, (j < 16)%nat /\ j <> N.to_nat slot /\
         slot_fpA (bmapA (d_blocks d) LBL) (nth j (pws c) 0) (nth j (d_h d) h_empty) a) ->
    let d' := deflateReset_siteSA.def_slot_setSA d slot z ds' hn in
    LIBH HA m' d' (pws c) LA LBL /\ dinv d' /\ vm_rel hpA (ac_pay F) (ac_cfg F) d' c.
  Proof.
    intros d c m m' LA LBL HA slot z ds ds' hn pv F LX DI REL SLT NTH PWS EBLK EGZ DSTEP SR' AG.
    pose proof (di_wf _ DI) as WF.
    set (i := N.to_nat slot).
    assert (HI : (i < 16)%nat) by (unfold i; lia).
    assert (NTHi : nth i (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |})
      by (unfold i; rewrite <- nthN_nth; exact NTH).
    assert (PWi : nth i (pws c) 0 = pv) by (unfold i; rewrite <- nthN_nth; exact PWS).
    assert (EI : h_p (nth i (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTHi; reflexivity).
    pose proof LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    pose proof (SLOTS i HI) as SRi. unfold slot_repA in SRi. rewrite NTHi in SRi. cbn [h_kind h_p h_n kind_ofA] in SRi.
    destruct SRi as (_ & HPV & ILA & _).
    
    set (eN := {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hn |}).
    assert (LX' : librepAx ZdRepA.srep_defA srep_infA trepA tfpA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA m' (sd_h d (set_nth i (d_h d) eN)) (set_nth i (pws c) pv)
                    LA LBL HA).
    { apply (LibRepAP.LU_SAME_A_ok ZdRepA.srep_defA srep_infA trepA tfpA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA REPL
               m m' d (pws c) LA LBL HA i eN pv LX HI).
      - rewrite EI. unfold eN. cbn [h_p obj_blksA]. rewrite EBLK. apply Permutation_refl.
      - exact AG.
      - unfold slot_repA, eN. cbn [h_kind h_p h_n kind_ofA]. split; [reflexivity|].
        split; [rewrite <- PWi; exact HPV|]. split; [rewrite <- PWi; exact ILA| exact SR'].
      - intros _ a FS TF. apply (SAP i a HI); [left; exists z, ds; exact EI| rewrite PWi; exact FS| exact TF].
      - intros _ j Hj NE Oj. rewrite <- PWi. apply (SWA j i Hj HI NE Oj); [rewrite EI; discriminate| intros [_ (fd & HD)]; rewrite EI in HD; discriminate].
      - apply (zt_slot_ok_refileA d (nth i (d_h d) h_empty) z ds z ds' hn ZTI); [| exact EI| exact EGZ|].
        + apply nth_In. rewrite HL16. exact HI.
        + rewrite NTHi. cbn [h_n]. exact DSTEP.
      - unfold bytes_tfp_newA, eN. cbn [h_p]. exact I. }
    assert (EDN : sd_h d (set_nth i (d_h d) eN) = deflateReset_siteSA.def_slot_setSA d slot z ds' hn)
      by (unfold deflateReset_siteSA.def_slot_setSA, eN, i; rewrite set_nthN_set_nth; reflexivity).
    assert (EPS : set_nth i (pws c) pv = pws c).
    { apply KillKitSA.set_nth_nth_errorA. rewrite <- PWi.
      apply nth_error_nth'. rewrite PL16. exact HI. }
    rewrite EDN, EPS in LX'.
    
    set (dV := deflateReset_siteSA.def_slot_setSA d slot z ds' hn).
    assert (HNR : 0 <= hn < 2^64).
    { pose proof (vw_h _ WF) as HW. rewrite Forall_forall in HW.
      assert (IN : In (nth i (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite (vw_h_len _ WF); exact HI).
      pose proof (HW _ IN) as X. rewrite NTHi in X. unfold h_wf in X. cbn in X. tauto. }

    split; [exact LX'|]. split; [exact (dinv_def_keepS d slot z ds' hn DI HNR)|].
    unfold deflateReset_siteSA.def_slot_setSA. apply vm_rel_sd_hS; [exact REL|].
    pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
    rewrite set_nthN_set_nth. eapply hs_rel_set_hpS; [exact HSR|rewrite HL16; exact HI|exact NTHi|reflexivity|reflexivity|].
    intros pv0 Hpv _. exact Hpv.
  Qed.
End TuneSlot.
