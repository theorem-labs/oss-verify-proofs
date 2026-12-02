(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcRoomReturnAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation go := (wz (addr! (AddrAUS.f_gzungetc+0x158))).
Section Exit.
Context {rc:runConstT}.
Theorem reject top lo R Q m ch code low (ra x0 x1 x2 x3 x4 x5:word)
   (gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) fr fc :
  -1<=ch<=256 -> (ch<0 \/ code=(-1)) -> 0<=top<2^64 -> mem_inv image m -> stk image m lo (top + -64) ->
  nrl_geoA 64 top lo -> nrl_fpA R 64 top -> rw_cells image m (top + -64) (GzipUngetcRoomReturnAU.saves low ra x0 x1 x2 x3 x4 x5) ->
  (forall b1 b2,ExecF.evtF image R Q (MS (mkR ra (wz top) gp tp t0 t1 t2 x0 x1 (wz (-1)) b1 b2 a3 a4 a5 a6 a7
       x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None m (seg_rom image))) ->
  ExecF.evtF image R Q (MS (mkR go (wz(top + -64)) gp tp t0 t1 t2 s0 s1 (wz code) a1 a2 a3 a4 a5 a6 a7
       s2 s3 s4 (wz ch) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr go fc None m (seg_rom image)).
Proof.
  intros range rejected width MI ST geo foot saved finish. pose proof (proj1 foot) as RIMG.
  destruct (Z_lt_dec ch 0) as [negative|positive].
  - assert (ch=(-1)) by lia. subst ch. zstep. brF_t Bnegative.
    eapply GzipUngetcRoomReturnAU.rejected_return;try eassumption. intros _;apply finish.
  - assert (code=(-1)) by (destruct rejected;lia). subst code. zstep. brF_f_by Bnegative ltac:(lia). clear Bnegative.
    do 4 zstep. brF_f Berror. zstep. eapply GzipUngetcRoomReturnAU.rejected_return;try eassumption. intros _;apply finish.
Qed.
Theorem buffered R Q m p ch sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  0<=ch<2^31 -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
  (forall b1 b2,ExecF.evtF image R Q
    (MS (mkR go sp gp tp t0 t1 t2 (wz p) s1 (wz ch) b1 b2 a3 a4 a5 a6 a7 (wz SHB) s3 s4 (wz ch) s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (wz (addr! (AddrAUS.f_gzungetc+0x174))) fc None m (seg_rom image))) ->
  ExecF.evtF image R Q (MS (mkR go sp gp tp t0 t1 t2 (wz p) s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz SHB) s3 s4 (wz ch)
    s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr go fc None m (seg_rom image)).
Proof.
  intros positive RIMG next. zstep. brF_f_by Bnegative ltac:(lia). clear Bnegative.
  do 4 zstep. brF_t Bsuccess. apply next.
Qed.
End Exit.
