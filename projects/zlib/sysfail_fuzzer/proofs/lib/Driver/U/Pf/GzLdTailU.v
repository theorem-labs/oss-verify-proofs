(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require StrErrorStmtSU.
Import ListNotations.
Open Scope Z_scope.

Section Tail.
  Hypothesis STR : StrErrorStmtSU.strerrorSU_stmt.

  

  Lemma gz_load_strerr : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       L c : word) (p e : Z),
    - 2 ^ 31 <= e < 2 ^ 31 -> 48 <= bv_unsigned x4 ->
    ro_cells psegsUS m (bv_unsigned x4 - 48) [C8 L] -> ro_cells psegsUS m (bv_unsigned L + 40) [C8 c] ->
    mem_inv psegsUS m ->
    (forall a2v y11 : word,
       AddrUS.d_errmsgstr <= bv_unsigned a2v ->
       bv_unsigned a2v + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AddrUS.d_errmsgstr + AddrUS.dz_errmsgstr ->
       bytes_at psegsUS m (bv_unsigned a2v) (map (Z_to_bv 8) (StrError.strerror_m e ++ [0])) ->
       evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x100))) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) x9
                            (Z_to_bv 64 p) (Z_to_bv 64 (-1)) a2v x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                            x26 x27 x28 x29 x30 x31)
                       F (Z_to_bv 64 (addr! AddrUS.f_gz_error)) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) x9 (Z_to_bv 64 e) x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0xec))) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q m F fc x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
      x30 x31 L c p e ER TP LL LC MI K.
     
    zstep.
    pose proof (STR (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0xf0))) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 p) x9 (Z_to_bv 64 e)
                  x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m e L c
                  eq_refl ER TP LL LC MI) as S1.
    eapply evt_cut; [exact S1 |].
    intros ms' POST. unfold StrErrorStmtSU.strerrorSU_post in POST.
    destruct POST as (a0' & a1' & a2' & -> & B0 & B1 & BY).
    rewrite (ret_pc_even (addr! (AddrUS.f_gz_load + 0xf0))) by lia.
     
    zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.
End Tail.
