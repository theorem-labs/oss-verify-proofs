(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* BOTH-image text Both/DUA/Zd/ZdStmtA.v (b5 (                ), seat of             ,           ), handed in in
                      NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a contract text's twin, NOT built, NOT a delivery
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*              (ASan deflate, the whole-call statements of the deflate API, r1 for          's fit,           ,
             lean (i); r1: deflateSetDictionary's dictionary premises, dictLength < 2^31 and the slice facts of
   max 1 |d| bytes): the ASan twin of                's preamble and of its deflateSetDictionary_stmtU, over
   pc-inflate's ZdRepA srep_defA, in the footprint form (evtF over the caller's RNG). What differs from U:
   - [zd_preA] adds rt_cellsA and the zero shadow of the stack window the call and its callees use (fill_window's
     4416 bytes below setdict's 288-byte frame), and places the stack in HighMem above the image;
   - [zd_retA] keeps rt_cellsA and that shadow in the post;
   - the footprint and the runtime's shadow windows: [zd_fpA] names the image and its shadow, the stack window, and for
     the z_stream, every block of the stream and the call's buffer, each slice's shadow facts in A_ksiteA.blk_factsK's
     form (shz, asan_win, rng, win_shad_rng), which an arm gets from AHEAP for live blocks;
   - [ck_tabs_shz0]: the crc tables' zero shadow (fill_window's SHW reads it; glob_shzA gives it).
   Statement only.
   zlib 1.4 (                 ; STATEMENT CHANGE on the lead's 1.4 model row, board       ): deflateSetDictionary is
   stated over                                           , which is what the 1.4 binary computes (the U twin
   DU/Zd/ZdStmt2DU names the same row); the 1.3.1 row Deflate.deflateSetDictionary_m is false at 1.4. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

Definition A_DEFLATESETDICTIONARY : Z := AddrAU.f_deflateSetDictionary.

(** the stack a deflateSetDictionary call uses below its sp, in the BOTH image: its 288-byte frame and fill_window's
                                                                                                              
    inlined it) and the runtime window of __asan_memcpy under it (4096); adler32_z's 176-byte frame and
    __asan_memset's own window fit inside (b5:                     on the both listing,                  ). The ASan
    text had 304 + 4416 = 4720; the both sum is 4752, 32 more *)
Definition SD_STACK_A : Z := 288 + 4464.

(** the memory a deflate stream occupies: its z_stream and the blocks its ids name *)
Definition strm_ivlsA (L : N -> option ablk3) (pv : Z) (ds : deflate_state) : list (Z * Z) :=
  (pv, pv + 112) :: ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA ds).

(** the common PRE of a library call: the memory invariant and the runtime's cells, the free stack [lo, sp) in HighMem
    above the image with STK bytes of room and their shadow zero, alignment, ra *)
Definition zd_preA (m : mem) (lo : Z) (sp ra : word) (fc : bv 32) (STK : Z) : Prop :=
  mem_inv psegs m /\ rt_cellsA m /\ stk psegs m lo (bv_unsigned sp) /\ lo + STK <= bv_unsigned sp
  /\ AddrAU.img_hi <= lo /\ HIGHMEM_LO <= lo /\ bv_unsigned sp <= 2 ^ 47 /\ bv_unsigned sp mod 16 = 0
  /\ stk_shz0 psegs m (bv_unsigned sp) STK
  /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc.

(** the stream lies apart from the free stack *)
Definition stk_apartA (L : N -> option ablk3) (pv : Z) (ds : deflate_state) (lo : Z) (sp : word) : Prop :=
  Forall (fun iv => fst iv >= bv_unsigned sp \/ snd iv <= lo) (strm_ivlsA L pv ds).

(** a slice's shadow facts (A_ksiteA.blk_factsK's conclusion): unpoisoned, accepted by the runtime's checks, in the
    footprint with its shadow windows *)
Definition slice_okA (RNG : footprint) (m : mem) (A k : Z) : Prop :=
  forall P n, A <= P -> P + n <= A + k -> 0 < n ->
    shz psegs m P n /\ Callee6a.asan_win m P n /\ rng RNG P n /\ CalleeF6a.win_shad_rng RNG P n.

(** the footprint: the image and its shadow, the stack window, the z_stream, every block of the stream *)
Definition zd_fpA (RNG : footprint) (m : mem) (L : N -> option ablk3) (pv : Z) (ds : deflate_state) (sp : word)
    (STK : Z) : Prop :=
  rng RNG Ck6aStmtF.IMG6A_RLO Ck6aStmtF.IMG6A_RLEN /\ rng RNG Ck6aStmtF.IMGSH6A_RLO Ck6aStmtF.IMGSH6A_RLEN
  /\ rng RNG (bv_unsigned sp - STK) STK
  /\ slice_okA RNG m pv 112
  /\ (forall b blk, In b (LibRepA.def_blksA ds) -> L b = Some blk -> slice_okA RNG m (snd (fst blk)) (snd blk)).

(** the common POST: back at ra with a0 = [rcv], the callee-saved registers / sp / gp / tp / F kept, frm0; memory changed
    only inside [W] and the stack below sp; the runtime's cells and the stack window's zero shadow kept *)
Definition zd_retA (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z)
    (W : list (Z * Z)) (STK : Z) (m : mem) (rcv : Z) (P : mem -> Prop) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ frm0 fc' /\ -2^31 <= rcv < 2^31
    /\ munch (W ++ [(lo, bv_unsigned sp)]) m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ rt_cellsA m'
    /\ stk psegs m' lo (bv_unsigned sp) /\ stk_shz0 psegs m' (bv_unsigned sp) STK
    /\ P m'.

Section ZdStmtA.
Context {rc : runConstT}.

(** deflateSetDictionary(strm = pv, dictionary = dp holding [d], dictLength = |d|), OP_DEF_SETDICT (U's
    deflateSetDictionary_stmtU, ASan) *)
Definition deflateSetDictionary_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv dp : Z) (d : list Z) (z : zstrm) (ds : deflate_state),
    ZdRepA.srep_defA m L HA pv z ds -> zd_preA m lo sp ra fc SD_STACK_A -> stk_apartA L pv ds lo sp ->
    zd_fpA RNG m L pv ds sp SD_STACK_A -> Ck6aStmt.ck_tabs_shz0 m ->
    (* the dictionary: its bytes, apart from the stack, the stream and its blocks, with its shadow facts (r1: at least
       its first byte's, which the walk's checks read also on an empty dictionary; dictLength a uInt the RISC-V ABI
       sign-extends, so below 2^31) *)
    bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun b => 0 <= b < 256) d -> zlength d < 2^31 -> 0 < dp ->
    (dp + zlength d <= lo \/ bv_unsigned sp <= dp) ->
    (forall a, dp - 1 <= a < dp + zlength d -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a) ->
    slice_okA RNG m dp (Z.max 1 (zlength d)) ->
    evtF psegs RNG
      (fun ms' => let '(ds', zr) := Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) d in
         zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (strm_ivlsA L pv ds) SD_STACK_A m (zr_rc zr)
           (fun m' => ZdRepA.srep_defA m' L HA pv (zr_strm zr) ds') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength d)) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATESETDICTIONARY) fc None m (seg_rom psegs)).

End ZdStmtA.
