(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA GzUngetcCutsA GzUngetcWalkChkA
  GzUngetcFrameA GzUngetcWalkA GzUngetcCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation evt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcReadyWalkA GzUngetcWalkMainA.
Section Ready.
Context {rc:runConstT}.
Lemma report Q R top lo p size m
    (link gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) fr fc :
  0<=top<2^64 -> 0<p -> 0<size<2^30 -> mem_inv psegsAS m ->
  nrl_geoA 192 top lo -> nrl_fpA R 192 top -> gz_blkA m p -> gz_fpA R p ->
  rw_cells psegsAS m p [C4 (wz(2*size))] -> rw_cells psegsAS m (p+40) [C4 (wz size)] ->
  rw_cells psegsAS m (p+120) [C4 (wz 0)] ->
  rw_cells psegsAS m (top + -112) [C8 (wz (p+120))] ->
  rw_cells psegsAS m (top + -128) [C8 (wz (Z.shiftr p 3 + SHB + 15))] ->
  evt psegsAS R Q (MS (mkR (wz GZUA_RET_ERRROOM) (wz(top + -192)) gp tp t0 t1 t2 s0 (wz p) (wz p)
      (wz (-3)) (wz AddrAS.d_gzread____str__2) a3 (wz(p+120)) (wz(2*size)) (wz(2*size)) a7
      (wz SHB) (wz(Z.shiftr p 3)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAS.f_gz_error) fc None m (seg_rom psegsAS)) ->
  evt psegsAS R Q (MS (mkR link (wz(top + -192)) gp tp t0 t1 t2 s0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7
      (wz SHB) (wz(Z.shiftr p 3)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz GZUA_MAIN) fc None m (seg_rom psegsAS)).
Proof.
  intros width ptr cap valid geo foot block area count capacity err slot shadow diagnostic.
  eapply GzUngetcWalkMainA.gzua_main with (hv:=2*size)(sz:=size)(lo:=lo);
    [exact width|exact ptr|lia|lia|exact valid|exact geo|exact foot|exact block|exact area|exact count|exact capacity|exact slot|intros;lia|intros;lia|].
  intros _ _ v0 v1. eapply GzipUngetcReadyWalkA.room_dispatch with (er:=0)(lo:=lo);
    [exact width|exact ptr|lia|exact valid|exact geo|exact foot|exact block|exact area|exact shadow|exact err|intros;lia|intros;exact diagnostic].
Qed.
End Ready.
