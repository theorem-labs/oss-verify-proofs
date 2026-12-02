(*                        (              ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/D6A/TrAlignApi6a.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/D6A/TrAlignApi6a.v (0 replay lines;
   BYTECMP: the zlib functions of api-driver.asan are RELOC-UB, same size as 11-15), then            's substall
   hand rows (declines_a1's real rows),            and           ; the 11-15 AddrA sums are kept as written.
   Hand row: the 11-15 image range literal (decimals) is the span form rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
   (                 ). Same names. *)
(*                    (ASan deflate kit): the contract of _tr_align on the dsl ASan image (deflate()'s Z_PARTIAL_FLUSH
   path calls it), D6U/TrAlign6u.tr_align_run6u's text over BR6a plus what the ASan code adds, in the footprint form
   (                ), with TrApi6a.tr_flush_bits_run6a's ASan premises. On ASan it has a 16-byte real-stack frame (it
   saves ra) and bi_flush inlined; its loads and stores are checked against the shadow of the state and of the pending
   buffer, read through shbase_ok's .got slot. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a TreesApi6a TrApi6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* a0 - a7, t0 - t3; ra and sp are restored *)
Definition TA_CLOB6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28]%bv.
Definition A6A_TR_ALIGN : Z := AddrA.f__tr_align.

(* the footprint the run touches: the image (the shadow-base cells), the frame, the state and its shadow, the pending
   buffer and its shadow *)
Definition tr_align_run6aF : Prop :=
  forall (RNG : footprint) (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word) (sp : Z),
    BRH F S p PBL -> ret_ok ra -> BR6a F mem0 S p PBL mem ds -> BINV PBL ds ->
    ds_pending (tr_align ds) <= PBL -> UBT S p ->
    shbase_ok s6a_segs mem -> shz0 s6a_segs mem S dsl_SIZE -> shz0 s6a_segs mem (p_pending_buf p) PBL ->
    amem_rng S dsl_SIZE -> amem_rng (p_pending_buf p) PBL -> 0 < PBL ->
    call_frame F mem S (p_pending_buf p) PBL sp FB_FRAME6a -> HIGHMEM_LO + FB_FRAME6a <= sp -> sp <= 2 ^ 47 ->
    getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG (sp - FB_FRAME6a) FB_FRAME6a ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) ->
    rng RNG (p_pending_buf p) PBL -> rng RNG (shadow_of (p_pending_buf p)) (Z.of_nat (nshz (p_pending_buf p) PBL)) ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_TR_ALIGN) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ BR6a F mem0 S p PBL m' (tr_align ds)
      /\ (forall r : reg, reg_in r TA_CLOB6a = false -> getr R r = getr regs r).

End FXG.
