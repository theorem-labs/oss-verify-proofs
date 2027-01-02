(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Definition room_return := (addr! (AddrAUS.f_gzungetc+0x1dc)).
Definition rejected := (addr! (AddrAUS.f_gzungetc+0x1e4)).
Definition saves (low:list byte) (ra x0 x1 x2 x3 x4 x5:word) :=
  [CB 8 low;C8 x5;C8 x4;C8 x3;C8 x2;C8 x1;C8 x0;C8 ra].

Section Return.
Context {rc:runConstT}.
Lemma restore entry (at_entry:entry=room_return \/ entry=rejected) top lo Q R m low (ra x0 x1 x2 x3 x4 x5:word)
    (link gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  0<=top<2^64 -> mem_inv psegsAUS m -> stk psegsAUS m lo (top + -64) ->
  nrl_geoA 64 top lo -> nrl_fpA R 64 top -> rw_cells psegsAUS m (top + -64) (saves low ra x0 x1 x2 x3 x4 x5) ->
  (stk psegsAUS m lo top -> ExecF.evtF psegsAUS R Q
    (MS (mkR ra (wz top) gp tp t0 t1 t2 x0 x1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
      x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS R Q
    (MS (mkR link (wz (top + -64)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz entry) fc None m (seg_rom psegsAUS)).
Proof.
  intros bounds MI ST (space & alignment & high & lower & above) (RIMG & RSTK) FR K.
  unfold room_return,rejected,saves in *. unfold HIGHMEM_LO in lower.
  destruct at_entry as [->| ->];[do 10 zstep|do 9 zstep];release_frame FR ST top;zstep;apply K;exact ST.
Qed.
Definition error_return := restore room_return (or_introl eq_refl).
Definition rejected_return := restore rejected (or_intror eq_refl).
End Return.
