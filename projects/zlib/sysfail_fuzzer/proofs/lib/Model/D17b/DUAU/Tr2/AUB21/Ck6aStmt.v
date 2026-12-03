(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import Segs6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Abbreviation A6A_ADLER32 := AddrAU.f_adler32%Z.
Abbreviation A6A_ADLER32Z := AddrAU.f_adler32_z%Z.
Abbreviation A6A_CRC32 := AddrAU.f_crc32%Z.
Abbreviation A6A_CRC32Z := AddrAU.f_crc32_z%Z.
Abbreviation A6A_ADLCOMB := AddrAU.f_adler32_combine%Z.
Abbreviation A6A_CRCCOMB := AddrAU.f_crc32_combine%Z.
Abbreviation A6A_CRCGEN := AddrAU.f_crc32_combine_gen%Z.
Abbreviation A6A_CRCOP := AddrAU.f_crc32_combine_op%Z.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition ck_clob6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Definition ADLER_FR6A : Z := 176.
Definition CRC_FR6A : Z := 144.
Definition COMB_FR6A : Z := 16.

 
Definition ck_tabs_shz0 (m : word -> option byte) : Prop :=
  shz0 s6a_segs m AddrAU.d_crc_table 1024 /\ shz0 s6a_segs m AddrAU.d_crc_braid_table 4096
  /\ shz0 s6a_segs m AddrAU.d_x2n_table 128.

 
Definition adler32_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (adler P : Z) (d : list byte) (usp : Z) (ra : word),
    rdn s6a_segs mem (zw P) (length d) = Some d ->
    0 <= adler < 2 ^ 64 -> adler_canon adler -> 1 <= P -> Z.of_nat (length d) < 2 ^ 32 ->
    HIGHMEM_LO + ADLER_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - ADLER_FR6A) ADLER_FR6A ->
    amem_rng P (Z.of_nat (length d)) -> (P + Z.of_nat (length d) <= usp - ADLER_FR6A \/ usp <= P) ->
    Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem -> stk_shz0 s6a_segs mem usp ADLER_FR6A ->
    (1 <= Z.of_nat (length d) -> shz s6a_segs mem P (Z.of_nat (length d))) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw adler -> reg_get regs 11 = zw P -> reg_get regs 12 = zw (Z.of_nat (length d)) ->
    exists regs' mem',
      msteps s6a_segs (mkst regs (zw A6A_ADLER32) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw (adler32_z_spec adler P d)
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp ADLER_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp ADLER_FR6A.

 
Definition adler32_z_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (adler P : Z) (d : list byte) (usp : Z) (ra : word),
    rdn s6a_segs mem (zw P) (length d) = Some d ->
    0 <= adler < 2 ^ 64 -> adler_canon adler -> 1 <= P ->
    HIGHMEM_LO + ADLER_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - ADLER_FR6A) ADLER_FR6A ->
    amem_rng P (Z.of_nat (length d)) -> (P + Z.of_nat (length d) <= usp - ADLER_FR6A \/ usp <= P) ->
    Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem -> stk_shz0 s6a_segs mem usp ADLER_FR6A ->
    (1 <= Z.of_nat (length d) -> shz s6a_segs mem P (Z.of_nat (length d))) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw adler -> reg_get regs 11 = zw P -> reg_get regs 12 = zw (Z.of_nat (length d)) ->
    exists regs' mem',
      msteps s6a_segs (mkst regs (zw A6A_ADLER32Z) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw (adler32_z_spec adler P d)
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp ADLER_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp ADLER_FR6A.

 
Definition adler32_null_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (usp : Z) (ra : word),
    HIGHMEM_LO + ADLER_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - ADLER_FR6A) ADLER_FR6A ->
    Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem -> stk_shz0 s6a_segs mem usp ADLER_FR6A ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp -> reg_get regs 11 = zw 0 -> reg_get regs 12 = zw 0 ->
    exists regs' mem',
      msteps s6a_segs (mkst regs (zw A6A_ADLER32) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw 1
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp ADLER_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp ADLER_FR6A.

 
Definition crc32_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (crc P : Z) (d : list byte) (usp : Z) (ra : word),
    rdn s6a_segs mem (zw P) (length d) = Some d ->
    0 <= crc < 2 ^ 64 -> 1 <= P -> Z.of_nat (length d) < 2 ^ 32 ->
    HIGHMEM_LO + CRC_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - CRC_FR6A) CRC_FR6A ->
    amem_rng P (Z.of_nat (length d)) -> (P + Z.of_nat (length d) <= usp - CRC_FR6A \/ usp <= P) ->
    Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem -> ck_tabs_shz0 mem -> stk_shz0 s6a_segs mem usp CRC_FR6A ->
    (1 <= Z.of_nat (length d) -> shz s6a_segs mem P (Z.of_nat (length d))) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw crc -> reg_get regs 11 = zw P -> reg_get regs 12 = zw (Z.of_nat (length d)) ->
    exists regs' mem',
      msteps s6a_segs (mkst regs (zw A6A_CRC32) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw (crc32_upd crc (map (fun b : byte => bv_unsigned b) d))
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp CRC_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp CRC_FR6A.

 
Definition crc32_z_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (crc P : Z) (d : list byte) (usp : Z) (ra : word),
    rdn s6a_segs mem (zw P) (length d) = Some d ->
    0 <= crc < 2 ^ 64 -> 1 <= P ->
    HIGHMEM_LO + CRC_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - CRC_FR6A) CRC_FR6A ->
    amem_rng P (Z.of_nat (length d)) -> (P + Z.of_nat (length d) <= usp - CRC_FR6A \/ usp <= P) ->
    Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem -> ck_tabs_shz0 mem -> stk_shz0 s6a_segs mem usp CRC_FR6A ->
    (1 <= Z.of_nat (length d) -> shz s6a_segs mem P (Z.of_nat (length d))) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw crc -> reg_get regs 11 = zw P -> reg_get regs 12 = zw (Z.of_nat (length d)) ->
    exists regs' mem',
      msteps s6a_segs (mkst regs (zw A6A_CRC32Z) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw (crc32_upd crc (map (fun b : byte => bv_unsigned b) d))
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp CRC_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp CRC_FR6A.

 
Definition crc32_null_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (usp : Z) (ra : word),
    HIGHMEM_LO + CRC_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - CRC_FR6A) CRC_FR6A ->
    Mem.mem_inv s6a_segs mem -> stk_shz0 s6a_segs mem usp CRC_FR6A ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp -> reg_get regs 11 = zw 0 ->
    exists regs' mem',
      msteps s6a_segs (mkst regs (zw A6A_CRC32) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw 0
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp CRC_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp CRC_FR6A.

 
Definition crc32_combine_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (crc1 crc2 len2 usp : Z) (ra : word),
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
    HIGHMEM_LO + COMB_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - COMB_FR6A) COMB_FR6A ->
    Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem -> ck_tabs_shz0 mem -> stk_shz0 s6a_segs mem usp COMB_FR6A ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw crc1 -> reg_get regs 11 = zw crc2 -> reg_get regs 12 = zw len2 ->
    exists regs' mem',
      msteps s6a_segs (mkst regs (zw A6A_CRCCOMB) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw (crc32_combine crc1 crc2 len2)
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp COMB_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp COMB_FR6A.

 
Definition crc32_combine_gen_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (len2 usp : Z) (ra : word),
    0 <= len2 < 2 ^ 63 ->
    HIGHMEM_LO + COMB_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - COMB_FR6A) COMB_FR6A ->
    Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem -> ck_tabs_shz0 mem -> stk_shz0 s6a_segs mem usp COMB_FR6A ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp -> reg_get regs 10 = zw len2 ->
    exists regs' mem',
      msteps s6a_segs (mkst regs (zw A6A_CRCGEN) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw (crc32_combine_gen len2)
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp COMB_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp COMB_FR6A.

 
Definition adler32_combine_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (ad1 ad2 len2 : Z) (ra : word),
    0 <= ad1 < 2 ^ 64 -> 0 <= ad2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
    Mem.mem_inv s6a_segs mem -> ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 10 = zw ad1 -> reg_get regs 11 = zw ad2 -> reg_get regs 12 = zw len2 ->
    exists regs',
      msteps s6a_segs (mkst regs (zw A6A_ADLCOMB) mem s6a_rom) (mkst regs' ra mem s6a_rom)
      /\ reg_get regs' 10 = zw (adler32_combine_model ad1 ad2 len2)
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r).

 
Definition crc32_combine_op_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (crc1 crc2 op : Z) (ra : word),
    0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= op < 2 ^ 64 -> op mod 2 ^ 32 <> 0 ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 10 = zw crc1 -> reg_get regs 11 = zw crc2 -> reg_get regs 12 = zw op ->
    exists regs',
      msteps s6a_segs (mkst regs (zw A6A_CRCOP) mem s6a_rom) (mkst regs' ra mem s6a_rom)
      /\ reg_get regs' 10 = zw (crc32_combine_op crc1 crc2 op)
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r).

End FXG.
