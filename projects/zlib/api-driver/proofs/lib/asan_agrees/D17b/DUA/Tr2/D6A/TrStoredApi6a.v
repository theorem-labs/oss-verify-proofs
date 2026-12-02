(*             (            ,    ): the 11-15 image bound literal of `rng RNG` is written in the approved span form
   `rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)` (as r2 BtFrameFk6a / DeflKitF6a dkf_open) *)
(*            (shared C5               , rules               ):                                 ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 c42ac4d4f6927191bad494ff7bab3ead *)
(*                    (ASan deflate kit): the contract of _tr_stored_block on the dsl ASan image (deflate_stored and
   _tr_flush_block call it), D6U/TrApi6u.tr_stored_block_run6u's text over BR6a plus what the ASan code adds, in the
   footprint form (                ): the run is mstepsF over the caller's footprint RNG, with one rng fact per object
   the run touches. On ASan it is its own function with a 32-byte real-stack frame (ra, s0 - s2) and bi_windup inlined;
   every load and store of the state and the pending buffer is behind a shadow check, and it copies the block with
   __asan_memcpy (CalleeFk6a.asan_memcpy_run6aFk), whose 4 KiB runtime window lies below the frame (zero shadow before
   and after). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* the temporaries and arguments (with __asan_memcpy's); ra, sp, s0 - s2 are restored *)
Definition SB_CLOB6a : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.
Definition SB_FRAME6a : Z := 32.
Definition A6A_TR_STORED_BLOCK : Z := AddrA.f__tr_stored_block.

(* the copied bytes (stored_len <> 0): U's tsb_src6u, plus their shadow for __asan_memcpy *)
Definition tsb_src6a (F : franges) (mem : word -> option byte) (p : ds_ptrs) (ds : deflate_state)
           (buf : option Z) (bufp stored_len : Z) : Prop :=
  stored_len <> 0 ->
  exists off, buf = Some off /\ bufp = p_window p + off /\ 0 <= off
    /\ off + stored_len <= arr_len (ds_window ds)
    /\ cells s6a_segs mem (p_window p) 1 1 (arr_len (ds_window ds)) (arr_get (ds_window ds))
    /\ (forall j, off <= j < off + stored_len -> 0 <= arr_get (ds_window ds) j < 256)
    /\ 0 <= p_window p /\ p_window p + arr_len (ds_window ds) <= 2 ^ 63
    /\ disj_franges F (p_window p) (arr_len (ds_window ds))
    /\ shz0 s6a_segs mem (p_window p) (arr_len (ds_window ds)) /\ rwin mem (p_window p) (arr_len (ds_window ds)).

(* the footprint the run touches: the image (the shadow-base cells and __asan_memcpy's), the frame with __asan_memcpy's
   window below it, the state and its shadow, the pending buffer and the shadow of its 64-byte windows, and for a
   non-empty block the source with the shadow of its windows *)
Definition tr_stored_block_run6aF : Prop :=
  forall (RNG : footprint) (F : franges) (mem0 mem : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
         (ds : deflate_state) (ra : word) (regs : bvmap 5 word)
         (sp : Z) (buf : option Z) (bufp stored_len last : Z),
    asan_memcpy_run6aFk ->
    (* zlib 1.4 (mmap-port           ): bi_windup also stores bi_used (S + 5944); U's TrApi6u.tr_stored_block_run6u *)
    BRH F S p PBL -> sub_franges F (S + 5944) 4 -> ret_ok ra -> BR6a F mem0 S p PBL mem ds -> BINV PBL ds ->
    ds_pending (tr_stored_block ds buf stored_len last) <= PBL ->
    0 <= last <= 1 -> 0 <= stored_len < 2 ^ 32 -> 0 < PBL ->
    call_frame F mem S (p_pending_buf p) PBL sp (SB_FRAME6a + AM_STK) ->
    (forall x, in_franges F x -> ~ (IMG6A_LO <= x < IMG6A_HI)) ->
    tsb_src6a F mem p ds buf bufp stored_len -> UBT S p ->
    rt_cellsA mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs mem ->
    shz0 s6a_segs mem S dsl_SIZE -> shz0 s6a_segs mem (p_pending_buf p) PBL ->
    amem_rng S dsl_SIZE -> amem_rng (p_pending_buf p) PBL -> rwin mem (p_pending_buf p) PBL ->
    stk_shz0 s6a_segs mem (sp - SB_FRAME6a) AM_STK ->
    HIGHMEM_LO <= sp - SB_FRAME6a - AM_STK -> sp <= 2 ^ 47 ->
    getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw stored_len ->
    getr regs 13 = zw last -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG (sp - SB_FRAME6a - AM_STK) (SB_FRAME6a + AM_STK) ->
    rng RNG S dsl_SIZE -> rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) ->
    rng RNG (p_pending_buf p) PBL -> win_shad_rng RNG (p_pending_buf p) PBL ->
    (stored_len <> 0 -> rng RNG bufp stored_len /\ win_shad_rng RNG bufp stored_len) ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw A6A_TR_STORED_BLOCK) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ BR6a F mem0 S p PBL m' (tr_stored_block ds buf stored_len last)
      /\ stk_shz0 s6a_segs m' (sp - SB_FRAME6a) AM_STK
      /\ (forall r : reg, reg_in r SB_CLOB6a = false -> getr R r = getr regs r).

End FXG.
