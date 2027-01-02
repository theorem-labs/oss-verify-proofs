(* reloc14 dcd090ed10a67831208b55012921253f *)
(* mmap-port (A-RT, ASan line,           ;           's ask       ): the program's memcpy through ASan's interceptor
   (uninstrumented code, e.g.                 , calls memcpy, which is __interceptor_trampoline_memcpy, one `j` into
   ___interceptor_memcpy), in D6A/CalleeF6a's footprint form: asan_memcpy_run6aF's premises and post, plus the cells the
   interceptor reads that rt_cellsA does not hold as writable cells (rt_imem_slots). Statements only: the proof is
   D6A/AsanCalleeIF6a over the u2h-s16 tree's AsanW/I_memcpy. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Frame MState PropExec RunConst Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA Callee6a CalleeF6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Abbreviation A6A_IMEMCPY_TR := AddrA.f___interceptor_trampoline_memcpy%Z.

Section FXG.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

(* the interceptor's cells: the .got slot naming replace_intrin_cached, asan_inited and replace_intrin_cached, and
   REAL(memcpy) / REAL(memset), as writable cells (ARep.arep_rt has all three) *)
Definition rt_imem_slots (mem : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells s6a_segs mem AddrA.a___asan_memcpy_1 [C8 (Z_to_bv 64 AddrA.d__ZN6__asan21replace_intrin_cachedE)]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells s6a_segs mem AddrA.d__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells s6a_segs mem AddrA.d__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 AddrA.f_memcpy); C8 (Z_to_bv 64 AddrA.f_memset)].

(** memcpy(dst, src, n) through the interceptor, in the footprint form *)
Definition imemcpy_run6aF : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (dst src : Z) (n : nat) (bs : list byte),
    rdn s6a_segs mem (zw src) n = Some bs ->
    0 <= dst -> dst + Z.of_nat n < 2 ^ 64 -> 0 <= src -> src + Z.of_nat n < 2 ^ 64 ->
    0 < Z.of_nat n -> (dst + Z.of_nat n <= src \/ src + Z.of_nat n <= dst) ->
    mapped mem dst (Z.of_nat n) ->
    (0 < Z.of_nat n -> shz s6a_segs mem src (Z.of_nat n) /\ shz s6a_segs mem dst (Z.of_nat n)
                       /\ asan_win mem src (Z.of_nat n) /\ asan_win mem dst (Z.of_nat n)) ->
    rt_cellsA mem -> rt_imem_slots mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs mem ->
    HIGHMEM_LO <= bv_unsigned sp - AM_STK -> bv_unsigned sp <= 2 ^ 47 ->
    stk_shz0 s6a_segs mem (bv_unsigned sp) AM_STK -> mapped mem (bv_unsigned sp - AM_STK) AM_STK ->
    (dst + Z.of_nat n <= bv_unsigned sp - AM_STK \/ bv_unsigned sp <= dst) ->
    (src + Z.of_nat n <= bv_unsigned sp - AM_STK \/ bv_unsigned sp <= src) ->
    a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 src -> a2 = Z_to_bv 64 (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->   (* the image range; 11-15: its img_lo and img_hi - img_lo as literals *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (bv_unsigned sp - AM_STK) AM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG src (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG dst (Z.of_nat n) ->
    (0 < Z.of_nat n -> win_shad_rng RNG src (Z.of_nat n) /\ win_shad_rng RNG dst (Z.of_nat n)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs RNG
      (asan_memcpyF_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem dst bs)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         FR (Z_to_bv 64 A6A_IMEMCPY_TR) fc None mem
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs)).

End FXG.
