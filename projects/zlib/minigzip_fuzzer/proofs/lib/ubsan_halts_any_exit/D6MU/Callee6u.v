(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
(* tablify: table AddrU.v md5 2c3571dad6e5a6a6ffb77c3388fb46c0 *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface AdlerModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Abbreviation A6U_MEMCPY := AddrU.f_memcpy%Z.
Abbreviation A6U_MEMSET := AddrU.f_memset%Z.
Abbreviation A6U_ADLER32 := AddrU.f_adler32%Z.
Abbreviation A6U_CRC32 := AddrU.f_crc32%Z.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(* [comment removed for export] *)
Definition IMG6U_LO : Z := AddrU.img_lo.
Definition IMG6U_HI : Z := AddrU.img_hi.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition memcpy_clob : list reg := [5; 6; 7; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Definition memcpy_run6u : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (dst src : Z) (n : nat) (bs : list byte) (ra : word),
    rdn s6u_segs mem (zw src) n = Some bs ->
    0 <= dst -> dst + Z.of_nat n < 2 ^ 64 -> 0 <= src -> src + Z.of_nat n < 2 ^ 64 ->
    (dst + Z.of_nat n <= src \/ src + Z.of_nat n <= dst) ->
    mapped mem dst (Z.of_nat n) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 10 = zw dst -> reg_get regs 11 = zw src ->
    reg_get regs 12 = zw (Z.of_nat n) ->
    exists regs',
      msteps s6u_segs (mkst regs (zw A6U_MEMCPY) mem s6u_rom) (mkst regs' ra (wbytes mem (zw dst) bs) s6u_rom)
      /\ reg_get regs' 10 = zw dst
      /\ (forall r : reg, reg_in r memcpy_clob = false -> getr regs' r = getr regs r).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition memset_clob : list reg := [5; 6; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Definition memset_run6u : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (dst c n : Z) (ra : word),
    0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 -> 0 <= c < 2 ^ 64 ->
    mapped mem dst n -> ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 10 = zw dst -> reg_get regs 11 = zw c -> reg_get regs 12 = zw n ->
    exists regs' mem',
      msteps s6u_segs (mkst regs (zw A6U_MEMSET) mem s6u_rom) (mkst regs' ra mem' s6u_rom)
      /\ reg_get regs' 10 = zw dst
      /\ (forall r : reg, reg_in r memset_clob = false -> getr regs' r = getr regs r)
      /\ filled mem' dst (dst + n) (ms_bb c)
      /\ same_outside mem mem' dst (dst + n)
      /\ (forall x, mem x <> None -> mem' x <> None).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition c_clob : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
Definition ADLER_FR6U : Z := 128.

(* [comment removed for export] *)
(*         (E14, 2026-10-30,             's          ): DU/Ck's read-only window (the adler32 constant and the crc
   tables; CkStmtDU.img_okDU), which crc32_z reads through the overlay. Stated over words, as rom_local6u's first
   conjunct: a [Z_to_bv 64 i] under the binder makes vm_compute's read-back of a section's [HRL : rom_local6u ROM]
   blow up (Defl6u_1.mask_cell went from 20 s to over 30 min). *)
Definition crc_ro6u (m : word -> option byte) : Prop :=
  forall x : word, (AddrU.a_adler32_z_1 <= bv_unsigned x < AddrU.a_inflate_1)%Z -> m x = None.   (* pc-inflate U5 (b): the window starts at adler32_z's datum (the dsl's adler32_combine_1, the same datum) *)

Definition rom_local6u (ROM : (word -> option byte) -> Prop) : Prop :=
  (forall m m' : word -> option byte,
    ROM m -> (forall x : word, IMG6U_LO <= bv_unsigned x < IMG6U_HI -> m' x = m x) -> ROM m')
  /\ (forall m, ROM m -> crc_ro6u m).

Definition adler32_run6u (ROM : (word -> option byte) -> Prop) : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (adler P : Z) (d : list byte) (usp : Z) (ra : word),
    rdn s6u_segs mem (zw P) (length d) = Some d ->
    0 <= adler < 2 ^ 64 -> adler_canon adler -> 1 <= P -> P + Z.of_nat (length d) < 2 ^ 64 -> Z.of_nat (length d) < 2 ^ 32 ->
    ADLER_FR6U <= usp -> usp < 2 ^ 63 -> mapped mem (usp - ADLER_FR6U) ADLER_FR6U ->
    (1 <= Z.of_nat (length d) -> P + Z.of_nat (length d) <= usp - ADLER_FR6U \/ usp <= P) ->
    ROM mem -> ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw adler -> reg_get regs 11 = zw P -> reg_get regs 12 = zw (Z.of_nat (length d)) ->
    exists regs' mem',
      msteps s6u_segs (mkst regs (zw A6U_ADLER32) mem s6u_rom) (mkst regs' ra mem' s6u_rom)
      /\ reg_get regs' 10 = zw (adler32_z_spec adler P d)
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r c_clob = false -> getr regs' r = getr regs r)
      /\ agree_out [(usp - ADLER_FR6U, ADLER_FR6U)] mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None).
End FXG.
