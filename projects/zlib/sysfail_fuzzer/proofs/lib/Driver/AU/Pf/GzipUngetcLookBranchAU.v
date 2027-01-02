(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcRoomReturnAU GzipUngetcRoomWalkAU GzipUngetcServicesAU GzipUngetcLookStatusAU GzipUngetcBufferedEntryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation go := (wz (addr! (AddrAUS.f_gzungetc+0xa0))).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcLookStatus.
Section Exit.
Context {rc:runConstT}.
Lemma child Q R top p ch h m gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  0<gz_size h<2^31 -> -2^31<=gz_err h<2^31 -> 0<=gz_again h<=1 -> 0<=gz_skip h<2^63 ->
  (gz_again h<>0 \/ gz_skip h<>0) -> 0<p -> mem_inv image m -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> gz_blkA m p -> gz_fpA R p ->
  rw_cells image m (p+112) [C8(wz(gz_skip h))] -> rw_cells image m (p+120) [C4(wz(gz_err h))] ->
  rw_cells image m (p+76) [C4(wz(gz_again h))] -> rw_cells image m (p+40) [C4(wz(gz_size h))] ->
  (gz_again h<>0 -> forall z3,ExecF.evtF image R Q (MS (mkR (wz (addr! (AddrAUS.f_gzungetc+0x12c))) (wz(top + -64)) gp tp t0 t1 t2 (wz p) (wz(p+120)) (wz p) (wz 0) (wz 0) z3 a4 a5 a6 a7
    (wz SHB) (wz 0) (wz(shadow_of p+15)) (wz ch) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_error) fc None m (seg_rom image))) ->
  (gz_again h=0 -> 0<gz_skip h -> forall y1 y2 z3,ExecF.evtF image R Q
    (MS (mkR (wz (addr! (AddrAUS.f_gzungetc+0x158))) (wz(top + -64)) gp tp t0 t1 t2 (wz p) (wz(p+120)) (wz p) y1 y2 z3 a4 a5 a6 a7
      (wz SHB) (wz 0) (wz(shadow_of p+15)) (wz ch) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_skip) fc None m (seg_rom image))) ->
  ExecF.evtF image R Q (MS (mkR go (wz(top + -64)) gp tp t0 t1 t2 (wz p) (wz ch) a0 a1 a2 a3 a4 a5 a6 a7
    (wz SHB) (wz 0) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr go fc None m (seg_rom image)).
Proof.
  intros extent er ar sk pending ptr valid footprint block area skip err again size retry seek. zstep.
  eapply GzipUngetcLookStatusAU.status_cases with (err:=gz_err h)(again:=gz_again h)(size:=gz_size h);
    [exact ptr|exact er|lia|exact ar|exact valid|exact footprint|exact block|exact area|exact err|exact again|exact size|intros;lia|].
  intros _ z2 z3. eapply GzipUngetcServicesAU.retry with (again:=gz_again h);
    [exact ptr|exact ar|exact valid|exact footprint|exact block|exact area|exact again|intros;now apply retry|].
  intros clear x1 x2. eapply GzipUngetcServicesAU.seek with (skipped:=gz_skip h);
    [exact ptr|exact sk|exact valid|exact footprint|exact block|exact area|exact skip|intros;now apply seek|intros;tauto].
Qed.
End Exit.
