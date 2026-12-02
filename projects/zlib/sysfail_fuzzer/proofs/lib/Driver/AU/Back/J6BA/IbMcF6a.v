(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Definition asan_memcpy_run6aM : Prop :=
  forall (RNG : footprint) (mem : word -> option byte) (regs : bvmap 5 word) (dst src : Z) (n : nat) (bs : list byte)
         (ra : word) (sp : Z),
    rdn s6a_segs mem (zw src) n = Some bs ->
    0 <= dst -> dst + Z.of_nat n < 2 ^ 64 -> 0 <= src -> src + Z.of_nat n < 2 ^ 64 ->
    (dst + Z.of_nat n <= src \/ src + Z.of_nat n <= dst) ->
    mapped mem dst (Z.of_nat n) ->
    (0 < Z.of_nat n -> shz s6a_segs mem src (Z.of_nat n) /\ shz s6a_segs mem dst (Z.of_nat n)
                       /\ asan_win mem src (Z.of_nat n) /\ asan_win mem dst (Z.of_nat n)) ->
    rt_cellsA mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs mem ->
    HIGHMEM_LO <= sp - AM_STK -> sp <= 2 ^ 47 -> stk_shz0 s6a_segs mem sp AM_STK -> mapped mem (sp - AM_STK) AM_STK ->
    (dst + Z.of_nat n <= sp - AM_STK \/ sp <= dst) -> (src + Z.of_nat n <= sp - AM_STK \/ sp <= src) ->
    ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw sp ->
    reg_get regs 10 = zw dst -> reg_get regs 11 = zw src -> reg_get regs 12 = zw (Z.of_nat n) ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - AM_STK) AM_STK -> rng RNG src (Z.of_nat n) -> rng RNG dst (Z.of_nat n) ->
    (0 < Z.of_nat n -> win_sh RNG src (Z.of_nat n) /\ win_sh RNG dst (Z.of_nat n)) ->
    exists regs' mem',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_ASAN_MEMCPY) mem s6a_rom) (mkst regs' ra mem' s6a_rom)
      /\ reg_get regs' 10 = zw dst /\ reg_get regs' 2 = zw sp
      /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr regs' r = getr regs r)
      /\ agree_out (stk_out sp AM_STK) (wbytes mem (zw dst) bs) mem'
      /\ stk_shz0 s6a_segs mem' sp AM_STK
      /\ (forall x, mem x <> None -> mem' x <> None)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs mem'.
End FXG.
