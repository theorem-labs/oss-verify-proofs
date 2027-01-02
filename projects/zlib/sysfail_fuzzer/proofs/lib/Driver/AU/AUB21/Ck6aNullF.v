(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require NullCombined.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CkAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CkAShadow. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CkAIface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CrcA_z.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AUB21 Require Import RegsEqv0. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Import CkBridgeA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Import CkLayerA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Import Ck6aStmtF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Import Ck6aProofF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.

Section FXG. Context {fx : OP.FPState}.

 
Definition crc32_null_run6aF : Prop :=
  forall (RNG : ExecF.footprint) (mem : word -> option byte) (regs : bvmap 5 word) (usp : Z) (ra : word),
    HIGHMEM_LO + CRC_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - CRC_FR6A) CRC_FR6A ->
    Mem.mem_inv s6a_segs mem -> stk_shz0 s6a_segs mem usp CRC_FR6A ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp -> reg_get regs 11 = zw 0 ->
    ExecF.rng RNG (usp - CRC_FR6A) CRC_FR6A ->
    exists regs' mem',
      ExecF.mstepsF s6a_segs RNG (mkst regs (zw A6A_CRC32) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw 0
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp CRC_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp CRC_FR6A.

Theorem crc32_null_run6aF_ok : crc32_null_run6aF.
Proof.
  unfold crc32_null_run6aF.
  intros RNG mem regs usp ra Hs1 Hs2 Hmap MI SZ0 Hret H1 H2 H11 FK.
  pose proof Hs1 as Hs1'. unfold HIGHMEM_LO, CRC_FR6A in Hs1'. unfold CRC_FR6A in FK.
  assert (SP : bv_unsigned (reg_get regs 2) = usp) by (rewrite H2; apply Mem.wa_unsigned; lia).
  pose proof (stk_of_mapped mem (usp - 144) 144 ltac:(lia) ltac:(lia) Hmap) as ST.
  replace (usp - 144 + 144) with usp in ST by lia.
  pose proof (Contracts.Checksum.NullCombined.crc32_null RNG
                (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
                (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
                (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
                (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
                (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
                (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31)
                (@OP.fp_regs fx) (@OP.fp_csr fx) mem (usp - 144)
                MI ltac:(rewrite SP; exact ST) ltac:(rewrite SP; unfold CkAIface.CK_CRC32Z_STACK; lia)
                ltac:(unfold Shadow.KHIGH; lia) H11 ltac:(rewrite SP; replace (usp - (usp - 144)) with 144 by lia; exact FK))
    as K.
  destruct (finish_frame6aF 144 regs AddrAUS.f_crc32 mem RNG 0 usp ra H1 Hret H2 Hs1 Hs2 ltac:(lia) SZ0 K)
    as (r & m' & RUN & E10 & REST).
  exists r, m'. split; [exact RUN|]. split; [exact E10 | exact REST].
Qed.

End FXG.
