(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A29_proof SA_A28_proof.
From Stdlib Require Import List NArith ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Frame Cells RunConst Walk MState Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ShadowA RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA ASpPresSAU A_vop_libA KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfPrefixAU GzipPrintfStaticAU GzipPrintfNoteAU ArmInputAU GzipPrintfStringAU SeekOperandModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module P := GzipPrintfPrefixAU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).
Local Notation lr := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation invariant := KeepDefsSAU.astr_okSAU.
Local Notation state := GzipPrintfNoteAU.state.

Definition width (d:DS) c := H_u16.u16_val c (to_bytes (d_prog d)).
Definition pc (d:DS) c := H_u16.u16_pc c (to_bytes (d_prog d)).

Section Width.
  Context {rc:runConstT}.
  Variables (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
    (lo mid:list BvBase.byte) (sv:list word) (value:option (list Z)) (ptr:Z).
  Variables (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 handle s7 raw number old t3 t4 t5 t6:word).
  Variables (fr:bvmap 5 word) (fc:bv 32).
  Local Notation regs link b0 b1 b2 b3 b4 b5 b6 b7 r10 :=
    (arm_regsSAU F FB (wz 2) link (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 b0 b1 b2 b3 b4 b5 b6 b7
       handle s7 raw number r10 (wz (V_A F)) t3 t4 t5 t6).

  Definition ready ms :=
    let dx:=sd_pc d (pc d c) in let cx:=set_pc c (pc d c) in
    exists q b1 b2 b3 b4 b5 b6 b7 mx,
      ms=MS (regs q (wz (width d c)) b1 b2 b3 b4 b5 b6 b7 (wz ptr))
            fr (wz P.width_return) fc None mx (seg_rom psegsAUS) /\
      state F FB R dx s mx cx lo mid sv /\ dinv dx /\ mfSA 0 d dx /\ 0<=width d c<65536 /\
      GzipPrintfStringAU.data value dx cx mx ptr /\
      presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\ (invariant m -> invariant mx).

  Lemma read :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
    state F FB R d s m c lo mid sv -> dinv d -> 0<zlength (d_prog d) ->
    GzipPrintfStringAU.data value d c m ptr -> GzipPrintfStringAU.apart value F ptr ->
    evtF psegsAUS R ready
      (MS (regs ra (wz ptr) a1 a2 a3 a4 a5 a6 a7 old) fr (wz P.string_return) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ok sp bk len (fp & mc & df & dk) inv live data apart. apply P.read_width.
    unfold arm_regsSAU. eapply evtF_cut.
    { eapply (ArmInputAU.read_frame_writes true F FB R d s m c sv lo mid); eassumption. }
    intros ms (q & b1 & b2 & b3 & b4 & b5 & b6 & b7 & mx & -> & cur & bound & mcx & dfx & dkx & mu & wm & pr).
    cbn [ArmInputAU.cursor ArmInputAU.value] in *. fold (pc d c) in cur,mcx. fold (width d c) in bound.
    rewrite (MState.ret_pc_even P.width_return) by (vm_compute; intuition congruence).
    apply evtF_done. exists q,b1,b2,b3,b4,b5,b6,b7,mx.
    split; [reflexivity|]. split; [exact (conj fp (conj mcx (conj dfx dkx)))|].
    split; [apply SA_A28_proof.dinv_sd_pc28A; [exact inv|pose proof (vw_cur _ (di_wf _ inv)); lia]|].
    split; [apply SA_A29_proof.mf_sd_pc29; [lia|exact cur]|]. split; [exact bound|].
    split.
    { destruct value as [bytes|]; [|exact data].
      destruct data as (range & addr & ledger & cell & chars & nul & size).
      split;[exact range|]. split;[exact addr|]. split;[exact ledger|]. split;[|exact (conj chars (conj nul size))].
      eapply rw_cells_transport; [exact cell|exact mu|exact wm|].
      cbn [cells_size csize]. rewrite Nat.add_0_r. exact (proj2 (proj2 apart)). }
    split; [exact pr|]. apply (GzipPrintfStaticAU.after_read F 48 m mx); [exact ok|exact sp|lia|exact mu|exact wm].
  Qed.
End Width.
