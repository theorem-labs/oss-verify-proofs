(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image Arr RunConst Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA ShadowA StackA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU ASpKitSAU ASpCloseSAU DsFrameSAU ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.

Local Ltac img_below :=
  match goal with
  | VIM : AddrAUS.img_hi <= V_A ?F |- ?a + ?n <= V_A ?F =>
      assert (a + n <= AddrAUS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity); lia
  end.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require QueryStackAU LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
Local Notation librep := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmIcptVuKitSA LibLawsFdSlotA LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A34_fd SA_A34_forget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ForgetScanAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require HclearListS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A34_proof.
Open Scope Z_scope.
Section FD.
  Context {rc:runConstT}.
  Lemma slot_fields m (d:DS) ps LA LBL i fd : librep m d ps LA LBL -> (i<16)%N ->
    h_p (nthN i (d_h d) h_empty)=Some(ZO_fd fd) -> nthN i ps 0=fd+1 /\ h_n (nthN i (d_h d) h_empty)=fd /\
    SysState.FD_BASE<=fd<SysState.FD_BASE+SysState.NFD.
  Proof.
    intros (HA & ST & (TR & SLOTS) & _) IR HD. rewrite !KitFacts.nthN_nth in *.
    destruct (SLOTS (N.to_nat i) ltac:(lia)) as (_ & _ & R). rewrite HD in R. exact R.
  Qed.
  Lemma slot_law : LibLawsFdSlotA.LR_FD_SLOT_lawA librep.
  Proof. intros m d ps LA LBL i fd LR IR HD. destruct (slot_fields m d ps LA LBL i fd LR IR HD) as (P & N & _);auto. Qed.
  Lemma kinds : LawsGlueA.LR_KINDS_lawA librep hp.
  Proof. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_kindsA _ _ LibRepFullA.lib_lawsA_full). Qed.
  Lemma drop : ArmIcptVuKitSA.LR_FD_DROP_lawA librep.
  Proof.
    intros m d ps LA LBL i fd [HA LX] FDI.
    pose proof LX as (ST & (TR & SL) & LB & PM & AP & HL & H16 & P16 & DW & ZI & BT).
    assert (Hi : (i < 16)%nat).
    { destruct (Nat.lt_ge_cases i 16) as [H|H]; [exact H|]. rewrite nth_overflow in FDI by lia. cbn in FDI. discriminate FDI. }
    exists HA.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.LU_SAME_A_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA LibRepFullA.rep_lawsA_full m m d ps LA LBL HA i OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty 0 LX Hi).
    all: try rewrite FDI.
    all: first [ (cbn; apply Permutation_refl)
               | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.keepsA; intros; split; [reflexivity| intros X; exact X])
               | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA; cbn; repeat split; first [exact I| reflexivity])
               | (intros [(z & ds & E)|(z & st & E)]; cbn in E; discriminate E)
               | (intros NE; exfalso; apply NE; reflexivity)
               | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.zt_slot_okA; cbn; repeat split; first [exact I| reflexivity])
               | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bytes_tfp_newA; cbn; repeat split; first [exact I| reflexivity])
               | (cbn; repeat split; first [exact I| reflexivity]) ].
  Qed.
  Lemma identify m (d:DS) c LA LBL i e pv : librep m d (pws c) LA LBL -> length (d_h d)=16%nat ->
    (i<16)%N -> e=nthN i (d_h d) h_empty -> h_kind e=K_FD -> nthN i (pws c) 0=pv ->
    exists fd,h_p e=Some(ZO_fd fd) /\ pv=fd+1 /\ h_n e=fd /\ SysState.FD_BASE<=fd<SysState.FD_BASE+SysState.NFD.
  Proof.
    intros LR HL IR -> HK NP.
    assert (IN:In (nthN i (d_h d) h_empty) (d_h d)) by (rewrite KitFacts.nthN_nth;apply nth_In;lia).
    destruct (kinds m d (pws c) LA LBL (nthN i (d_h d) h_empty) LR IN) as (_ & _ & _ & _ & _ & _ & _ & KF).
    destruct (proj1 KF HK) as (fd & FD). exists fd. split;[exact FD|]. rewrite <-NP;exact (slot_fields m d (pws c) LA LBL i fd LR IR FD).
  Qed.
  Lemma hit m (d:DS) c LA LBL fd i n :
    librep m d (pws c) LA LBL -> hs_rel hp (d_h d) (mv_h c) -> length (d_h d)=16%nat ->
    0<=i<16 -> ForgetScanAU.prior c 6 (fd+1) i -> nth_error (mv_h c) (Z.to_nat i)=Some(6,fd+1,n) ->
    forget_fd fd (d_h d)=forget_slot (N.of_nat (Z.to_nat i)) (d_h d) /\ h_p (nth (Z.to_nat i) (d_h d) h_empty)=Some (ZO_fd fd).
  Proof.
    intros LR HR LEN IR P NTH. split.
    - eapply (SA_A34_fd.sa34_forget_model librep hp kinds slot_law m d c LA LBL fd i n);assumption.
    - pose proof (proj2 (SA_A34_fd.sa34_fd_match librep hp kinds slot_law m d c LA LBL fd (Z.to_nat i) LR HR LEN ltac:(lia)) (ex_intro _ n NTH)) as M.
      unfold S_A34_proof.ff_match in M. apply Bool.andb_true_iff in M as (_ & M). destruct (h_p (nth (Z.to_nat i) (d_h d) h_empty)) as [o|];[|discriminate].
      destruct o;cbn [same_fd] in M;try discriminate. apply Z.eqb_eq in M. congruence.
  Qed.
  Lemma miss m (d:DS) c LA LBL fd : librep m d (pws c) LA LBL -> hs_rel hp (d_h d) (mv_h c) -> length (d_h d)=16%nat ->
    ForgetScanAU.prior c 6 (fd+1) 16 -> forget_fd fd (d_h d)=d_h d.
  Proof.
    intros LR HR LEN N. apply S_A34_proof.forget_first_none. intros j J.
    destruct (S_A34_proof.ff_match K_FD (same_fd fd) (nth j (d_h d) h_empty)) eqn:M;[|reflexivity].
    destruct (proj1 (SA_A34_fd.sa34_fd_match librep hp kinds slot_law m d c LA LBL fd j LR HR LEN ltac:(lia)) M) as (n & E).
    exfalso. apply (N (Z.of_nat j) n ltac:(lia)). rewrite Nat2Z.id;exact E.
  Qed.
End FD.
