(* RETARGET     (                             ): 1 place(s) where the 11-15 image range [       ,         ) or its shadow stood in DECIMAL (rng RNG 65536         / rng RNG                  , or the IMG6A_* Definitions) -> the AU image by name: rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) and rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo), as       ArmStmtA / SpineStmtA. *)
(*            (shared C5               , rules                ):                                  ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*                    (ASan deflate kit): TrApi6a.tr_flush_bits_run6a (_tr_flush_bits on the dsl ASan image,
   flush_pending's callee) in the footprint form (                ), as TrAlignApi6a.tr_align_run6aF: RNG first, the
   run as mstepsF over RNG, and one rng fact per object the run touches. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the footprint the run touches: the image (the shadow-base cells), the frame, the state and its shadow, the pending
   buffer and its shadow *)
Definition tr_flush_bits_run6aF : Prop :=
  forall (RNG : footprint) (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word) (sp : Z),
    BRH F S p PBL -> ret_ok ra -> BR6a F mem0 S p PBL mem ds -> BINV PBL ds ->
    ds_pending (tr_flush_bits ds) <= PBL -> UBT S p ->
    shbase_ok s6a_segs mem -> shz0 s6a_segs mem S dsl_SIZE -> shz0 s6a_segs mem (p_pending_buf p) PBL ->
    amem_rng S dsl_SIZE -> amem_rng (p_pending_buf p) PBL -> 0 < PBL ->
    call_frame F mem S (p_pending_buf p) PBL sp FB_FRAME6a -> HIGHMEM_LO + FB_FRAME6a <= sp -> sp <= 2 ^ 47 ->
    getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
    rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp - FB_FRAME6a) FB_FRAME6a ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) ->
    rng RNG (p_pending_buf p) PBL -> rng RNG (shadow_of (p_pending_buf p)) (Z.of_nat (nshz (p_pending_buf p) PBL)) ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_TR_FLUSH_BITS) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ BR6a F mem0 S p PBL m' (tr_flush_bits ds)
      /\ (forall r : reg, reg_in r FB_CLOB6a = false -> getr R r = getr regs r).

End FXG.
