(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*         (ASan line,           ;          's decision       ): the ASan twins of the checksum call contracts, for
   D6A/Callee6a. Statements only. They are D6U's shapes (Callee6u.adler32_run6u, Crc6u.crc32_run6u / crc32_null_run6u,
   memcpy_run6u's for the frameless leaves) over D6A/Segs6a, with addresses from DUA/AddrA and the ASan premises from
   the frozen layer (DUA/ShadowA, DUA/StackA r2). No frame here holds an array, so each is a real-stack frame: stk_shz0
   at the call and again at the return, and the memory effect inside stk_out.
   Where the text differs from U's, the ASan code or the kit walk underneath (AU21e/CkA) forces it:
   - the frames: adler32 / adler32_z 160, crc32 / crc32_z 144, crc32_combine / crc32_combine_gen 16 (U: 128 / 112 / 0);
   - the stack window lies in ASan's HighMem (HIGHMEM_LO + FR <= usp <= 2^47), and each buffer is an amem_rng range
     (DUA/LayoutA), below the frame or at / above usp as in U (for every len, not only len >= 1);
   - Lib.Mem.mem_inv (no overlay byte on a read-only segment) at the call, and again at the return;
   - shbase_ok (the shadow base, read through its .got slot), and shz of a non-empty buffer;
   - crc32 / crc32_z and the two combine functions with a frame also read the crc tables' shadow (ck_tabs_shz0). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface AdlerModel DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the registers a checksum function may change (D6U/Callee6u.c_clob) *)
Definition ck_clob6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Definition ADLER_FR6A : Z := 176.
Definition CRC_FR6A : Z := 144.
Definition COMB_FR6A : Z := 16.

(* the shadow of the three crc tables is all zero: crc_table (1 KiB), crc_braid_table (4 KiB), x2n_table (128 bytes) *)
Definition ck_tabs_shz0 (m : word -> option byte) : Prop :=
  shz0 s6a_segs m AddrAU.d_crc_table 1024 /\ shz0 s6a_segs m AddrAU.d_crc_braid_table 4096
  /\ shz0 s6a_segs m AddrAU.d_x2n_table 128.

(** adler32(adler, P, len) over the bytes d at P *)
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

(** adler32_z: as adler32, with a 64-bit length *)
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

(** adler32(adler, NULL, 0) = 1 *)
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

(** crc32(crc, P, len) over the bytes d at P *)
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

(** crc32_z: as crc32, with a 64-bit length *)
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

(** crc32(crc, NULL, len) = 0 *)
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

(** crc32_combine (a 16-byte frame on ASan) *)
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

(** crc32_combine_gen (a 16-byte frame on ASan) *)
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

(** adler32_combine: a leaf (no frame, no store, no shadow read); memory unchanged *)
Definition adler32_combine_run6a : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (ad1 ad2 len2 : Z) (ra : word),
    0 <= ad1 < 2 ^ 64 -> 0 <= ad2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
    Mem.mem_inv s6a_segs mem -> ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 10 = zw ad1 -> reg_get regs 11 = zw ad2 -> reg_get regs 12 = zw len2 ->
    exists regs',
      msteps s6a_segs (mkst regs (zw A6A_ADLCOMB) mem s6a_rom) (mkst regs' ra mem s6a_rom)
      /\ reg_get regs' 10 = zw (adler32_combine_model ad1 ad2 len2)
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r).

(** crc32_combine_op: a leaf; memory unchanged *)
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
