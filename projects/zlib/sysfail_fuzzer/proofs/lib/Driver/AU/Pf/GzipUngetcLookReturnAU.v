(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcRoomReturnAU GzipUngetcRoomWalkAU GzipUngetcServicesAU GzipUngetcLookStatusAU.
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
Lemma reject Q R top lo p ch h m low ra x0 x1 x2 x3 x4 x5 gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  -1<=ch<=256 -> GzipUngetcLookStatus.stopped ch h -> 0<p -> 0<=top<2^64 ->
  mem_inv image m -> stk image m lo (top + -64) -> nrl_geoA 64 top lo -> nrl_fpA R 64 top -> gz_blkA m p -> gz_fpA R p ->
  rw_cells image m (p+112) [C8(wz(gz_skip h))] -> rw_cells image m (p+120) [C4(wz(gz_err h))] ->
  rw_cells image m (p+76) [C4(wz(gz_again h))] -> rw_cells image m (p+40) [C4(wz(gz_size h))] ->
  -2^31<=gz_err h<2^31 -> 0<=gz_again h<=1 -> 0<=gz_size h<2^31 ->
  rw_cells image m (top + -64) (GzipUngetcRoomReturnAU.saves low ra x0 x1 x2 x3 x4 x5) ->
  (forall b1 b2 b3,ExecF.evtF image R Q (MS (mkR ra (wz top) gp tp t0 t1 t2 x0 x1 (wz(-1)) b1 b2 b3 a4 a5 a6 a7
    x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None m (seg_rom image))) ->
  ExecF.evtF image R Q (MS (mkR go (wz(top + -64)) gp tp t0 t1 t2 (wz p) (wz ch) a0 a1 a2 a3 a4 a5 a6 a7
    (wz SHB) (wz 0) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr go fc None m (seg_rom image)).
Proof.
  intros range [clear stopped] ptr width MI ST geo foot block area skip err again size er ar sz saved finish.
  pose proof (proj1 foot) as RIMG. zstep.
  eapply GzipUngetcLookStatusAU.status_cases with (err:=gz_err h)(again:=gz_again h)(size:=gz_size h);
    [exact ptr|exact er|exact sz|exact ar|exact MI|exact RIMG|exact block|exact area|exact err|exact again|exact size| |].
  - intros _ _ _ _ b1 b2 b3. eapply GzipUngetcRoomReturnAU.rejected_return;try eassumption. intros _;apply finish.
  - intros resumed b2 b3. assert (rest:gz_skip h=0 /\ ch<0) by tauto. destruct rest as [zero neg].
    eapply GzipUngetcServicesAU.retry with (again:=gz_again h);[exact ptr|exact ar|exact MI|exact RIMG|exact block|exact area|
      exact again|intros;contradiction|]. intros _ y1 y2. rewrite zero in skip.
    eapply GzipUngetcServicesAU.seek with (skipped:=0);[exact ptr|lia|exact MI|exact RIMG|exact block|exact area|exact skip|intros;lia|].
    intros _ b1' b2'. eapply GzipUngetcRoomWalkAU.negative;[lia|exact RIMG|].
    eapply GzipUngetcRoomReturnAU.rejected_return;try eassumption. intros _;apply finish.
Qed.
End Exit.
