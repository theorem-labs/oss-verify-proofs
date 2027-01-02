(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (ASan deflate() G1; for        , who owns the F-form checksums): adler32(0, Z_NULL, 0), the call
   deflate()'s INIT stage makes after the zlib header (strm->adler = adler32(0L, Z_NULL, 0)), in the footprint form:
   AUB21/Ck6aStmt.adler32_null_run6a with the caller's footprint RNG first in the binders, mstepsF for msteps, and
   AUB21/Ck6aStmtF's rng facts for the image and the frame, as unit-d's CkNullF6a.crc32_null_run6aF does for crc32
   (adler32_z with a NULL buffer returns 1; no buffer read). Statement only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** adler32(adler, Z_NULL, 0) = 1, in the footprint form *)
Definition adler32_null_run6aF : Prop :=
  forall (RNG : footprint) (mem : word -> option byte) (regs : bvmap 5 word) (usp : Z) (ra : word),
    HIGHMEM_LO + ADLER_FR6A <= usp -> usp <= 2 ^ 47 -> mapped mem (usp - ADLER_FR6A) ADLER_FR6A ->
    Mem.mem_inv s6a_segs mem -> shbase_ok s6a_segs mem -> stk_shz0 s6a_segs mem usp ADLER_FR6A ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp -> reg_get regs 11 = zw 0 -> reg_get regs 12 = zw 0 ->
    rng RNG IMG6A_RLO IMG6A_RLEN -> rng RNG (usp - ADLER_FR6A) ADLER_FR6A ->
    exists regs' mem',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_ADLER32) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw 1
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r ck_clob6a = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out usp ADLER_FR6A) mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ Mem.mem_inv s6a_segs mem' /\ stk_shz0 s6a_segs mem' usp ADLER_FR6A.

End FXG.
