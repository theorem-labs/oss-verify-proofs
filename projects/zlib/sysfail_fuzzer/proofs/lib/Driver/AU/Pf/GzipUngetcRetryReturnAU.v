(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcBufferedEntryAU GzipUngetcRoomReturnAU GzipUngetcRoomWalkAU GzipUngetcServicesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation go := (wz (addr! (AddrAUS.f_gzungetc+0x12c))).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
Section Exit.
Context {rc:runConstT}.
Lemma reject Q R top lo p ch m low ra x0 x1 x2 x3 x4 x5 gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  -1<=ch<0 -> 0<p -> 0<=top<2^64 -> mem_inv image m -> stk image m lo (top + -64) ->
  nrl_geoA 64 top lo -> nrl_fpA R 64 top -> gz_blkA m p -> gz_fpA R p -> rw_cells image m (p+112) [C8(wz 0)] ->
  rw_cells image m (top + -64) (GzipUngetcRoomReturnAU.saves low ra x0 x1 x2 x3 x4 x5) ->
  (forall b1 b2,ExecF.evtF image R Q (MS (mkR ra (wz top) gp tp t0 t1 t2 x0 x1 (wz(-1)) b1 b2 a3 a4 a5 a6 a7
    x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None m (seg_rom image))) ->
  ExecF.evtF image R Q (MS (mkR go (wz(top + -64)) gp tp t0 t1 t2 (wz p) (wz(p+120)) a0 a1 a2 a3 a4 a5 a6 a7
    (wz SHB) (wz 0) (wz(shadow_of p+15)) (wz ch) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr go fc None m (seg_rom image)).
Proof.
  intros range ptr width MI ST geo foot block area skip saved finish. pose proof (proj1 foot) as RIMG.
  zstep. eapply GzipUngetcServicesAU.seek with (skipped:=0);[exact ptr|lia|exact MI|exact RIMG|exact block|exact area|exact skip|intros;lia|].
  intros _ y1 y2. eapply GzipUngetcRoomWalkAU.negative;[exact range|exact RIMG|].
  eapply GzipUngetcRoomReturnAU.rejected_return;try eassumption. intros _;apply finish.
Qed.
Lemma ready Q R top p ch m gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  0<=ch<2^31 -> 0<p -> mem_inv image m -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  gz_blkA m p -> gz_fpA R p -> rw_cells image m (p+112) [C8(wz 0)] ->
  (forall b1 b2,ExecF.evtF image R Q (MS (mkR go (wz(top + -64)) gp tp t0 t1 t2 (wz p) (wz(p+120)) (wz ch) b1 b2 a3 a4 a5 a6 a7
    (wz SHB) (wz 0) (wz(shadow_of p+15)) (wz ch) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (wz (addr! (AddrAUS.f_gzungetc+0x170))) fc None m (seg_rom image))) ->
  ExecF.evtF image R Q (MS (mkR go (wz(top + -64)) gp tp t0 t1 t2 (wz p) (wz(p+120)) a0 a1 a2 a3 a4 a5 a6 a7
    (wz SHB) (wz 0) (wz(shadow_of p+15)) (wz ch) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr go fc None m (seg_rom image)).
Proof.
  intros range ptr MI RIMG block area skip finish. zstep.
  eapply GzipUngetcServicesAU.seek with (skipped:=0);[exact ptr|lia|exact MI|exact RIMG|exact block|exact area|exact skip|intros;lia|].
  intros _ y1 y2. apply finish.
Qed.
Lemma pending Q R top p ch skipped m gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  0<p -> 0<skipped<2^63 -> mem_inv image m -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  gz_blkA m p -> gz_fpA R p -> rw_cells image m (p+112) [C8(wz skipped)] ->
  (forall b1 b2,ExecF.evtF image R Q (MS (mkR (wz (addr! (AddrAUS.f_gzungetc+0x158))) (wz(top + -64)) gp tp t0 t1 t2 (wz p) (wz(p+120)) (wz p) b1 b2 a3 a4 a5 a6 a7
    (wz SHB) (wz 0) (wz(shadow_of p+15)) (wz ch) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (wz AddrAUS.f_gz_skip) fc None m (seg_rom image))) ->
  ExecF.evtF image R Q (MS (mkR go (wz(top + -64)) gp tp t0 t1 t2 (wz p) (wz(p+120)) a0 a1 a2 a3 a4 a5 a6 a7
    (wz SHB) (wz 0) (wz(shadow_of p+15)) (wz ch) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr go fc None m (seg_rom image)).
Proof.
  intros ptr range valid footprint block area skip next. zstep.
  eapply GzipUngetcServicesAU.seek with (skipped:=skipped);[exact ptr|lia|exact valid|exact footprint|exact block|exact area|exact skip|intros;apply next|intros;lia].
Qed.
Lemma buffered Q R top p ch m gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  0<=ch<2^31 -> 0<p -> mem_inv image m -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  gz_blkA m p -> gz_fpA R p -> rw_cells image m (p+112) [C8(wz 0)] ->
  (forall b1 b2,ExecF.evtF image R Q (MS (mkR go (wz(top + -64)) gp tp t0 t1 t2 (wz p) (wz(p+120)) (wz ch) b1 b2 a3 a4 a5 a6 a7
    (wz SHB) (wz 0) (wz(shadow_of p+15)) (wz ch) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    fr (wz (addr! (AddrAUS.f_gzungetc+0x174))) fc None m (seg_rom image))) ->
  ExecF.evtF image R Q (MS (mkR go (wz(top + -64)) gp tp t0 t1 t2 (wz p) (wz(p+120)) a0 a1 a2 a3 a4 a5 a6 a7
    (wz SHB) (wz 0) (wz(shadow_of p+15)) (wz ch) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr go fc None m (seg_rom image)).
Proof.
  intros range ptr valid footprint block area skip finish.
  eapply ready;try eassumption. intros b1 b2.
  eapply GzipUngetcBufferedEntryAU.advance;[exact range|exact footprint|apply finish].
Qed.
End Exit.
