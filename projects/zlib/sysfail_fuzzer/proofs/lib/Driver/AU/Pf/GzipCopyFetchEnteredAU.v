(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLookGuardAU GzipCopyFetchSetupAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.

Module Loop:=GzipCopyFetchSetupAU.
Theorem enter ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc m p top lo R err retry :
  let sp:=top-192 in let saved:=grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  gz_blkA m p -> gz_fpA R p -> shbase_ok psegsAUS m ->
  rw_cells psegsAUS m (p+120) [C4 (wz err)] -> -2^31<=err<2^31 ->
  rw_cells psegsAUS m (p+76) [C4 (wz retry)] -> -2^31<=retry<2^31 -> (err=0 \/ err= -5 \/ retry<>0) ->
  mem_inv psegsAUS m -> stk psegsAUS m lo top ->
  nrl_geoA 192 top lo -> nrl_fpA R 192 top -> (p+248<=sp \/ top<=p) ->
  evtF psegsAUS R (fun ms=>exists mf j b0 b1 b2 b3 b4 b5 b6 b7 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11,
     ms=MS (mkR ra (wz sp) gp tp t0 t1 t2 (wz p) k1 b0 b1 b2 b3 b4 b5 b6 b7 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 t3 t4 t5 t6)
       fr (wz (AddrAUS.f_gz_fetch+324)) fc None mf (seg_rom psegsAUS) /\
     rw_cells psegsAUS mf sp (CB 88 j::saved) /\ munch [(sp,top)] m mf /\ wmono psegsAUS m mf /\
     mem_inv psegsAUS mf /\ stk psegsAUS mf lo sp /\
     Loop.registers p k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 /\ Loop.locals p sp mf)
   (MS (mkR ra (wz top) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_fetch) fc None m (seg_rom psegsAUS)).
Proof.
  intros sp saved block fp base error er again rr pass valid stack geo cover apart. eapply evtF_cut.
  - eapply GzipFetchLookGuardAU.enter;eassumption.
  - intros mid (j & mf & b0 & b1 & b2 & -> & save & writes & wm & inv & low & hand).
    eapply evtF_mono;[eapply Loop.prepare;[reflexivity|exact hand|exact fp|exact geo|exact cover|exact inv|exact apart|exact save]|].
    intros last (mx & j' & x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 &
      -> & cells & w2 & mono & mi & regs & locals).
    do 21 eexists;split;[reflexivity|]. split;[exact cells|]. split;[eapply munch_trans;eassumption|].
    split;[eapply wmono_trans;eassumption|]. split;[exact mi|]. split;[|exact (conj regs locals)].
    eapply A_dkitF.stk_wmonoA;[exact low|exact (proj2 (proj2 (proj2 (proj2 geo))))|exact mono].
Qed.
