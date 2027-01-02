(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_u16 H_hget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ItemFlagFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A45_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A45_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A45_sites.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation ctx45 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_proof.ctx45.
#[local] Abbreviation io45 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_sites.io45.

Tactic Notation "dbg45i" string(tag) := idtac tag; match goal with |- ?G => idtac G end; fail 1.

Section Arm45ClIo.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).

  Lemma IOKZ45_io : forall (F : actxA) (FB : Z) (RNG : footprint) (m m1 : mem) (sv : list word) (bs : list Z),
    ctx45 RESV F FB sv -> io45 F RNG m bs ->
    munch [(ac_s1 F + 80, ac_s1 F + 88)] m m1 -> io45 F RNG m1 bs.
  Proof using Type.
    intros F FB RNG m m1 sv bs CTX IO MU.
    pose proof CTX as (AOK & ESP & BK & LSV & RSV).
    assert (ASITE : actx_siteA (arm_ctxA F FB)) by exact (actx_site_pushA F FB AOK BK).
    assert (VLO : V_A (arm_ctxA F FB) + SA_V_SIZE <= ac_lo (arm_ctxA F FB))
      by first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmReadKitSA.v_belowA; exact ASITE) ].
    pose proof ASITE as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & UZ2 & UZ1 & RVA & VIMA & VAB).
    try change (ac_sp (arm_ctxA F FB)) with (ac_sp F) in *.
    try change (ac_lo (arm_ctxA F FB)) with (ac_lo F) in *.
    try change (V_A (arm_ctxA F FB)) with (V_A F) in *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_sites.io45 in IO |- *.
    destruct IO as (BA & FA & LB).
    assert (SCI : exists cap : Z, Z.of_nat (length bs) <= cap /\ AddrAS.d_sc_io + cap <= AddrAS.img_hi).
    { lazymatch type of LB with
      | _ <= ?cap => exists cap; split; [exact LB| first [ (apply Z.leb_le; vm_compute; reflexivity) ]]
      end. }
    destruct SCI as (cap & LB' & SCI).
    split; [| split; [exact FA| exact LB]].
    eapply bytes_at_transport; [exact BA| exact MU|].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A45_sites.to_bytes_len45.
    first [ (cbn [disjoint_from]; unfold SA_V_SIZE in VLO; unfold ARM_STACK_A, SA_DS_FRAME in *; lia)
          | (cbn [disjoint_from fst snd]; unfold SA_V_SIZE in VLO; unfold ARM_STACK_A, SA_DS_FRAME in *;
             repeat (split; [lia|]); exact I) ].
  Qed.
End Arm45ClIo.
