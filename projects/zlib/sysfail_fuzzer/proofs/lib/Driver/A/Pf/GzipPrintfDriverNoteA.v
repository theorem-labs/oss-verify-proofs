(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ZBridge Arr FP RunConst Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A48_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA StackA LayoutA SASpFrame RTlsA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A48_walk SA_A48_proof GzipPrintfNoteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Module N := SU_A48_note.

Section Driver.
  Context {rc : runConstT}.
  Theorem driver_note (resv : list (Z * Z)) : forall (F : actxA) (FB : Z) (RNG : ExecF.footprint)
      (d00 : dstate AsanCtrl.aptr zt zobj) (x : Z) (d : dstate AsanCtrl.aptr zt zobj) (s : PStateA) (m : mem) (c : vmc)
      (lo mid : list byte) (sv : list word) (kf wv rcz e : Z)
      (t0 t1 t2 a6 a7 s6 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    SA_A48_proof.ctx48 resv F FB sv -> SA_A48_proof.st48 LR HP AI F FB RNG d s m c lo mid sv
    -> dinv d
    -> arm_roomA d00 -> d_pc d00 <= x -> mfSA 17 (sd_pc d00 x) d
    -> frm0 fc ->
    0 <= kf < 9 -> 0 <= wv <= GzPrintfArmS.ASTR_MAX ->
    -2^31 <= rcz < 2^31 -> -2^31 <= e < 2^31 ->
    ImplA.implMDA RNG
      (znote psa_so set_so_psa
         (DslBytes.s SA_A48_proof.Note48Str.s_fmt ++ udecZ kf ++ DslBytes.s SA_A48_proof.Note48Str.s_w ++ udecZ wv
          ++ DslBytes.s SA_A48_proof.Note48Str.s_rc ++ sdecZ rcz ++ DslBytes.s SA_A48_proof.Note48Str.s_err ++ sdecZ e ++ [10]) d) s
      (SA_A48_proof.note_post48 LR HP AI F FB RNG d m lo mid sv (Z_to_bv 64 (FB + 128)) s6 (Z_to_bv 64 kf) (Z_to_bv 64 wv) (Z_to_bv 64 rcz)
         s10 s11)
      (MS (arm_regsSA F FB (Z_to_bv 64 (FB + 128))
             (Z_to_bv 64 SA_A48_walk.SA48_RET_NOTE) (Z_to_bv 64 (ac_gp F))
             (Z_to_bv 64 RATP_A) t0 t1 t2 (Z_to_bv 64 (V_A F))
             (Z_to_bv 64 SA_A48_walk.SA48_NFMT) (Z_to_bv 64 kf) (Z_to_bv 64 wv)
             (Z_to_bv 64 rcz) (Z_to_bv 64 e) a6 a7 s6 (Z_to_bv 64 kf) (Z_to_bv 64 wv) (Z_to_bv 64 rcz) s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)).

  Proof.
    intros F FB R d0 x d s m c lo mid sv k w r e t0 t1 t2 a6 a7 s6 s10 s11
      t3 t4 t5 t6 FR fc (OK & SP & BK & LS & _) ST DI ROOM DX MF FRM K W RC ER.
    eapply (GzipPrintfNoteA.note F FB R d0 x d s m c lo mid sv k w r e);
      [exact OK|exact SP|exact BK|exact LS|exact ST|exact ROOM|exact MF|
       exact FRM|exact K|exact W|exact RC|exact ER].
  Qed.
End Driver.
