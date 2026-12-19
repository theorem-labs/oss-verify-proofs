(*        (E12, 2026-10-30): the crc32 callee contracts that inflate's gzip modes need, in the shape of
   D6MU.Callee6u.adler32_run6u:
   - crc32(crc, buf, len), with the buffer on either side of the callee's 112-byte frame (CRC2 / CRC4 store their bytes
     in inflate's own frame, above it; crc_input reads the input, below it);
   - crc32(_, NULL, _) = 0 (HEAD's gzip branch and HCRC's check reset).
   The result is the implementation model cks.CkModel.crc32_z_model, as DU/Ck's DU_crc32_stmt states it;
   Common/CkZAgree.crc32_z_agree turns it into the inflate model's icrc32_upd. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.cks Require Import CkModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6MU Require Import Segs6u Callee6u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** crc32's frame below the caller's sp *)
Definition CRC_FR6J : Z := 112.

Definition crc32_run6j (ROM : (word -> option byte) -> Prop) : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (crc P : Z) (d : list byte) (usp : Z) (ra : word),
    rdn s6u_segs mem (zw P) (length d) = Some d ->
    0 <= crc < 2 ^ 64 -> 1 <= P -> P + Z.of_nat (length d) < 2 ^ 64 -> Z.of_nat (length d) < 2 ^ 32 ->
    CRC_FR6J <= usp -> usp < 2 ^ 63 -> mapped mem (usp - CRC_FR6J) CRC_FR6J ->
    (1 <= Z.of_nat (length d) -> P + Z.of_nat (length d) <= usp - CRC_FR6J \/ usp <= P) ->
    ROM mem -> ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw crc -> reg_get regs 11 = zw P -> reg_get regs 12 = zw (Z.of_nat (length d)) ->
    exists regs' mem',
      msteps s6u_segs (mkst regs (zw A6U_CRC32) mem s6u_rom) (mkst regs' ra mem' s6u_rom)
      /\ reg_get regs' 10 = zw (crc32_z_model P crc (map bv_unsigned d))
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r c_clob = false -> getr regs' r = getr regs r)
      /\ agree_out [(usp - CRC_FR6J, CRC_FR6J)] mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None).

Definition crc32_null_run6j (ROM : (word -> option byte) -> Prop) : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (usp : Z) (ra : word),
    CRC_FR6J <= usp -> usp < 2 ^ 63 -> mapped mem (usp - CRC_FR6J) CRC_FR6J ->
    ROM mem -> ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp -> reg_get regs 11 = zw 0 ->
    exists regs' mem',
      msteps s6u_segs (mkst regs (zw A6U_CRC32) mem s6u_rom) (mkst regs' ra mem' s6u_rom)
      /\ reg_get regs' 10 = zw 0
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r c_clob = false -> getr regs' r = getr regs r)
      /\ agree_out [(usp - CRC_FR6J, CRC_FR6J)] mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None).
End FXG.
