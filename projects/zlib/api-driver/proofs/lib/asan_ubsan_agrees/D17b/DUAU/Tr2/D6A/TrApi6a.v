(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*                    (ASan deflate kit): the trees.c contracts deflate.c calls, on the dsl ASan image. So far
   _tr_flush_bits only (flush_pending's callee): D6U/TrApi6u.tr_flush_bits_run6u's text over BR6a, plus what the ASan
   code adds. On ASan it has a 16-byte real-stack frame (it saves ra) and bi_flush inlined; its loads and stores are
   checked against the shadow of the state and of the pending buffer, read through shbase_ok's .got slot. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the state's alignment and nonzero pointers (D6U/TrApi6u.UBT) *)
Record UBT (S : Z) (p : ds_ptrs) : Prop := UBT_ {
  ubt_S8 : S mod 8 = 0;
  ubt_S1 : 0 < S;
  ubt_pb1 : 0 < p_pending_buf p;
  ubt_win1 : 0 < p_window p;
  ubt_strm1 : 0 < p_strm p;
  ubt_strm8 : p_strm p mod 8 = 0 }.

End FXG.
Ltac open_ubt H :=
  pose proof (ubt_S8 _ _ H) as US8; pose proof (ubt_S1 _ _ H) as US1;
  pose proof (ubt_pb1 _ _ H) as UPB1; pose proof (ubt_win1 _ _ H) as UWIN1;
  pose proof (ubt_strm1 _ _ H) as USTRM1; pose proof (ubt_strm8 _ _ H) as USTRM8.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* a0 - a7, t0 and t1 (the slow-path compare); ra and sp are restored *)
(* b4, the both image: bi_flush (the body of _tr_flush_bits here) also writes t2, t3, t4, t5 = x7, x28, x29, x30 on its returning paths (both-patched.dis l.129438-      ); the ASan list was [5; 6; 10 .. 17].                  *)
Definition FB_CLOB6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30]%bv.
Definition FB_FRAME6a : Z := 16.
Definition A6A_TR_FLUSH_BITS : Z := AddrAU.f__tr_flush_bits.

Definition tr_flush_bits_run6a : Prop :=
  forall (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word) (sp : Z),
    BRH F S p PBL -> ret_ok ra -> BR6a F mem0 S p PBL mem ds -> BINV PBL ds ->
    ds_pending (tr_flush_bits ds) <= PBL -> UBT S p ->
    shbase_ok s6a_segs mem -> shz0 s6a_segs mem S dsl_SIZE -> shz0 s6a_segs mem (p_pending_buf p) PBL ->
    amem_rng S dsl_SIZE -> amem_rng (p_pending_buf p) PBL -> 0 < PBL ->
    call_frame F mem S (p_pending_buf p) PBL sp FB_FRAME6a -> HIGHMEM_LO + FB_FRAME6a <= sp -> sp <= 2 ^ 47 ->
    getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
    exists R m',
      msteps s6a_segs (mkst regs (zw A6A_TR_FLUSH_BITS) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ BR6a F mem0 S p PBL m' (tr_flush_bits ds)
      /\ (forall r : reg, reg_in r FB_CLOB6a = false -> getr R r = getr regs r).

End FXG.
