(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.



Definition ck_tabs_rngF (RNG : footprint) : Prop :=
  win_shad_rng RNG AddrAUS.d_crc_table 1024 /\ win_shad_rng RNG AddrAUS.d_crc_braid_table 4096
  /\ win_shad_rng RNG AddrAUS.d_x2n_table 128
  /\ rng RNG (AddrAUS.img_lo / 8 + 2147450880) ((AddrAUS.img_hi - AddrAUS.img_lo) / 8).

 
Definition adler32_run6aF : Prop :=
  forall (RNG : footprint) (mem : word -> option byte) (regs : bvmap 5 word) (adler P : Z) (d : list byte) (usp : Z)
         (ra : word),
    rdn s6a_segs mem (zw P) (length d) = Some d ->
    0 <= adler < 2 ^ 64 -> adler_canon adler -> 1 <= P -> Z.of_nat (length d) < 2 ^ 32 ->
    HIGHMEM_LO + ADLER_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - ADLER_FR6A) ADLER_FR6A ->
    amem_rng P (Z.of_nat (length d)) -> (P + Z.of_nat (length d) <= usp - ADLER_FR6A \/ usp <= P) ->
    Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem -> stk_shz0 s6a_segs mem usp ADLER_FR6A ->
    (1 <= Z.of_nat (length d) -> shz s6a_segs mem P (Z.of_nat (length d))) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw adler -> reg_get regs 11 = zw P -> reg_get regs 12 = zw (Z.of_nat (length d)) ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (usp - ADLER_FR6A) ADLER_FR6A -> rng RNG P (Z.of_nat (length d)) ->
    (1 <= Z.of_nat (length d) -> win_shad_rng RNG P (Z.of_nat (length d))) ->
    exists regs' mem',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_ADLER32) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw (adler32_z_spec adler P d)
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp ADLER_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp ADLER_FR6A.

 
Definition crc32_run6aF : Prop :=
  forall (RNG : footprint) (mem : word -> option byte) (regs : bvmap 5 word) (crc P : Z) (d : list byte) (usp : Z)
         (ra : word),
    rdn s6a_segs mem (zw P) (length d) = Some d ->
    0 <= crc < 2 ^ 64 -> 1 <= P -> Z.of_nat (length d) < 2 ^ 32 ->
    HIGHMEM_LO + CRC_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - CRC_FR6A) CRC_FR6A ->
    amem_rng P (Z.of_nat (length d)) -> (P + Z.of_nat (length d) <= usp - CRC_FR6A \/ usp <= P) ->
    Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem -> ck_tabs_shz0 mem -> stk_shz0 s6a_segs mem usp CRC_FR6A ->
    (1 <= Z.of_nat (length d) -> shz s6a_segs mem P (Z.of_nat (length d))) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw crc -> reg_get regs 11 = zw P -> reg_get regs 12 = zw (Z.of_nat (length d)) ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (usp - CRC_FR6A) CRC_FR6A -> rng RNG P (Z.of_nat (length d)) ->
    (1 <= Z.of_nat (length d) -> win_shad_rng RNG P (Z.of_nat (length d))) -> ck_tabs_rngF RNG ->
    exists regs' mem',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_CRC32) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw (crc32_upd crc (map (fun b : byte => bv_unsigned b) d))
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp CRC_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp CRC_FR6A.

End FXG.
