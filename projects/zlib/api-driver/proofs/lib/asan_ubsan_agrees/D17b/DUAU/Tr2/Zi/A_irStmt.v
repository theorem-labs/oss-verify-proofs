(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Zi/A_irStmt.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Zi/A_irStmt.v (            unreplayed edition, md5
   a34a0a1f590b04c8141da6f1ba10e551) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* RETARGET r1 (           ,                    +              ): rng RNG                  (the 11-15 image [img_lo, img_hi)) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo). *)
(* reloc14 ea785308331cec6bb8314d863ee783a1 *)
(* BOTH-image text Both/DUA/Zi/A_irStmt.v (b5 (                ), seat of             ,           ), handed in in
                     NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5 (                ), seat of             ,           ): the both twin of                  , NOT built,
   NOT a delivery. Made by                     (rules                       ) from the ASan template, by
                             section 3 and             's        of        
   - the Require lines and module paths of bound texts gain `.Both.`; the image's length          ->         ;
   - [airA] (entry to return, nothing freed) KEEPS ITS TEXT: its memset premises are no longer used by the both code
     (there is no __asan_memset call: the 16 bytes at strm + 40 are stored inline) and stay as premises a caller
     supplies;
   - A_IR_RA_MS has NO both value and leaves; A_IR_RA_ZF = + 0x198 (`jalr a2` at + 0x194, both listing l.112100);
   - [airA_frame]: FIVE spills at sp - 144 + 0 / 8 / 16 / 24 / 32 (shadow (S + 88), S + 88, shadow (S + 68), the mode
     constant, strm; l.112088-      ) and no unused bytes: the binder `jk` leaves;
   - [airA_fr] / [airA_zf]: the register file at the zfree hook's entry and return is the both code's: s0 = -2
     (`li s0,-2`, l.112013), s1 / s2 / s3 = strm + 64 / 72 / 56, s4 = S + 68, s5 = S + 64, s6 = shadow (S + 64),
     s7 = SHB, s8 / s9 / s10 = the shadow of s1 / s2 / s3, s11 = S; a2 = zfree, a3 = S + 88, a4 = shadow (S + 68),
     a5 = shadow (S + 88), a6 = the mode constant (l.112019-      ).
   The comment below is the ASan template's and describes the ASan image. *)
(* pc-inflate (ASan inflate API ring,           item 2): inflateReset on the dsl ASan image in the footprint form, in
   inflateInit_'s cut (concrete cells, the shadow checks, __asan_memset taken by mmap-port's footprint contract
   CalleeF6a.asan_memset_run6aF).
   zlib 1.4 (                 ; the     's        of         restated to the 1.4 code). Read off the 1.4 ASan image
   (                                ,         ..        ; 144-byte frame). The body:
   - inflateStateCheck (as in inflateResetKeep, A_irkStmt);
   - NEW in 1.4: if (state->wbits != state->reqbits) { if (state->window != NULL) { ZFREE(strm, state->window);
     state->window = NULL; }  state->wbits = state->reqbits; }      (S + 68 against S + 64; the window at S + 88;
     the free is `jalr a3` at + 0x174 with a0 = opaque, a1 = window, and a3 / a5 / a6 / a0 spilled to 8 .. 32(sp));
   - NEW in 1.4: state->wrap = state->reqwrap                        (S + 16 := S + 20);
   - wsize, whave, wnext := 0                                         (S + 72, S + 76, S + 80);
   - inflateResetKeep inlined: inflateStateCheck again, then A_irkStmt's body on the 1.4 layout (total, total_in,
     data_type := 0, the memset of total_out and msg at + 0x2f0, adler := wrap & 1 when wrap, the reset stores),
     return Z_OK.
   Three pieces, each on a live stream (every check passes), as A_irkStmt's:
   - [airA]: nothing is freed (wbits = reqbits, or no window): entry to return, one machine piece;
   - [airA_fr]: wbits <> reqbits with a window: entry to the zfree hook's entry;
   - [airA_zf]: from the hook's return (A_IR_RA_ZF) to the return.
   The 1.3.1 statement was the single piece airA with a 64-byte frame and no requested pair. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_irkStmt.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.

Definition A_IR : Z := AddrAU.f_inflateReset.
(* both image: there is NO `jal __asan_memset` (A_IR_RA_MS has no both value); the window free is `jalr a2` (zfree)
   at + 0x194, with s0 = -2 *)
Definition A_IR_RA_ZF : Z := AddrAU.f_inflateReset + 0x198.           (** after the zfree hook call (jalr a2) *)
(** the mode test's constant, kept in a6 across the function: -16180 (lui         ; add 204), as the 64-bit word the stepper holds *)
Definition A_IR_K : Z := 18446744073709535436.   (* 2 ^ 64 - 16180 *)

(** where things lie: A_irkStmt's placement with the 144-byte frame (zlib 1.4; 1.3.1: 64) *)
Definition airA_geo (sp lo pv S : Z) : Prop :=
  lo + 144 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 144 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrAU.img_hi <= pv
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 7176 /\ (S + 7176 <= lo \/ sp <= S) /\ AddrAU.img_hi <= S
  /\ (pv + 112 <= S \/ S + 7176 <= pv) /\ AddrAU.img_hi <= lo.

(** the footprint: the image, the frame with the memset stack window, the z_stream and the state with their shadow *)
Definition airA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (sp - 144 - AM_STK) (144 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG S 7176 /\ rng RNG (shadow_of S) 897.

(** the frame at sp - 144 around the zfree call (both image): the FIVE spills (the window field's shadow address, the
    window field's address, the wbits field's shadow address, the mode constant, strm), then s11 .. s0 and ra; no
    unused bytes *)
Definition airA_frame (sp : Z) (m : mem) (pv S : Z)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 144)
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 88))); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (S + 88)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 68)));
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 A_IR_K); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv);
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x27; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x26; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x25; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x24; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x23; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x22; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x21; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1].

Section Stmts.
Context {rc : runConstT}.

(** the cells inflateReset reads or writes, as it finds them: the z_stream's (total_in; total_out, msg, state,
    zalloc, zfree; opaque; data_type; adler), A_irkStmt's state groups, the requested wrap (S + 20), the requested
    bits with wbits and the three window counters (S + 64 .. S + 84), the window pointer (S + 88), and the shadow *)
Definition airA_cells (m : mem) (pv S : Z) (tin tout msg zah zfh opq dt adl : Z)
    (mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z) (rqw rqb wb wsz whv wnx W : Z) : Prop :=
  rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 tin)]
  /\ rw_cells psegs m (pv + 40) [C8 (Z_to_bv 64 tout); C8 (Z_to_bv 64 msg); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah);
                                 C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq); C4 (Z_to_bv 64 dt)]
  /\ rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 adl)]
  /\ shz0 psegs m pv 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m (pv + 40) 16
  /\ airk_state0 m pv S mode last wrap hd fl dm tot head hold bits lc dc nx sane back
  /\ rw_cells psegs m (S + 20) [C4 (Z_to_bv 64 rqw)]
  /\ rw_cells psegs m (S + 64) [C4 (Z_to_bv 64 rqb); C4 (Z_to_bv 64 wb); C4 (Z_to_bv 64 wsz); C4 (Z_to_bv 64 whv);
                                C4 (Z_to_bv 64 wnx)]
  /\ rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)]
  /\ shz0 psegs m S 7176.

(** the cells as inflateReset leaves them: total_in 0, total_out and msg 16 zero bytes (one memset), data_type 0,
    adler := reqwrap & 1 when reqwrap <> 0; the state reset (A_irkStmt.airk_state1) at wrap := reqwrap; wbits :=
    reqbits and the three counters 0; the window pointer W' *)
Definition airA_cells1 (m : mem) (pv S : Z) (zah zfh opq adl rqw rqb W' : Z) : Prop :=
  rw_cells psegs m (pv + 16) [C8 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 40) [CB 16 (repeat (Z_to_bv 8 0) 16); C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah);
                                 C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq); C4 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (pv + 96) [C8 (Z_to_bv 64 (if rqw =? 0 then adl else Z.land rqw 1))]
  /\ shz0 psegs m pv 112
  /\ airk_state1 m pv S rqw
  /\ rw_cells psegs m (S + 20) [C4 (Z_to_bv 64 rqw)]
  /\ rw_cells psegs m (S + 64) [C4 (Z_to_bv 64 rqb); C4 (Z_to_bv 64 rqb); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                                C4 (Z_to_bv 64 0)]
  /\ rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W')]
  /\ shz0 psegs m S 7176.

(** the value facts every piece takes: the hooks non-NULL, the counters words, a valid mode, and the requested pair
    and wbits non-negative ints (CARw gives 0 <= reqwrap < 8, CARq and CAR give reqbits, wbits <= 15) *)
Definition airA_vals (tin tout msg zah zfh opq adl mode rqw rqb wb W : Z) : Prop :=
  0 < zah < 2 ^ 64 /\ 0 < zfh < 2 ^ 64 /\ 0 <= tin < 2 ^ 64 /\ 0 <= tout < 2 ^ 64 /\ 0 <= msg < 2 ^ 64
  /\ 0 <= opq < 2 ^ 64 /\ 0 <= adl < 2 ^ 64 /\ 16180 <= mode <= 16211
  /\ 0 <= rqw < 2 ^ 31 /\ 0 <= rqb < 2 ^ 31 /\ 0 <= wb < 2 ^ 31 /\ 0 <= W < 2 ^ 64.

(** [airA]: inflateReset on a live stream with nothing to free (wbits = reqbits, or the window pointer NULL), entry
    to return: Z_OK and airA_cells1 with the window pointer unchanged; every address outside the frame, its memset
    window and shadow, and the written groups unchanged *)
Definition airA : Prop :=
  CalleeF6a.asan_memset_run6aF ->
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (tin tout msg zah zfh opq dt adl : Z) (mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z)
         (rqw rqb wb wsz whv wnx W : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    airA_geo sp lo pv S -> airA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m -> stk_shz0 psegs m (sp - 144) AM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG (pv + 40) 16 ->
    airA_cells m pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
      rqw rqb wb wsz whv wnx W ->
    airA_vals tin tout msg zah zfh opq adl mode rqw rqb wb W ->
    (wb = rqb \/ W = 0) ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 144 - AM_STK, sp); (shadow_of (sp - 144 - AM_STK), shadow_of (sp - 144)); (pv + 16, pv + 24);
              (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36);
              (S + 48, S + 64); (S + 68, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168);
              (S + 7160, S + 7168)] m m' ->
       wmono psegs m m' ->
       mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp -> stk_shz0 psegs m' (sp - 144) AM_STK ->
       airA_cells1 m' pv S zah zfh opq adl rqw rqb W ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IR) fc None m (seg_rom psegs)).

(** [airA_fr]: inflateReset on a live stream whose wbits differs from the requested bits, with a window: entry to
    the zfree hook's entry, a0 = opaque, a1 = the window, ra = A_IR_RA_ZF; nothing written outside the frame.
    The registers the rest of the function reads (both image): s0 = -2, s1 / s2 / s3 = strm + 64 / 72 / 56,
    s4 = S + 68, s5 = S + 64, s6 = shadow (S + 64), s7 = SHB, s8 / s9 / s10 = the shadow of s1 / s2 / s3, s11 = S *)
Definition airA_fr : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (tin tout msg zah zfh opq dt adl : Z) (mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z)
         (rqw rqb wb wsz whv wnx W : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    airA_geo sp lo pv S -> airA_fp RNG sp pv S ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    airA_cells m pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
      rqw rqb wb wsz whv wnx W ->
    airA_vals tin tout msg zah zfh opq adl mode rqw rqb wb W -> zfh mod 2 = 0 ->
    wb <> rqb -> W <> 0 ->
    (forall (m' : mem),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 144, sp)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 144) ->
       airA_frame sp m' pv S x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       airA_cells m' pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
         rqw rqb wb wsz whv wnx W ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_IR_RA_ZF) (Z_to_bv 64 (sp - 144)) x3 x4 x5 x6 x7 (Z_to_bv 64 (-2)) (Z_to_bv 64 (pv + 64))
                  (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 zfh) (Z_to_bv 64 (S + 88))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 68))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 88))) (Z_to_bv 64 A_IR_K) x17
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (S + 68)) (Z_to_bv 64 (S + 64))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 64))) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64)))
                  (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 56))) (Z_to_bv 64 S) x28 x29 x30 x31)
             F (Z_to_bv 64 zfh) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IR) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

(** [airA_zf]: back from zfree(opaque, window) at A_IR_RA_ZF, the callee-saved registers as airA_fr left them:
    window := NULL, wbits := reqbits, then the rest of inflateReset; return Z_OK and airA_cells1 with the window
    pointer NULL *)
Definition airA_zf : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF ->
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (tin tout msg zah zfh opq dt adl : Z) (mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z)
         (rqw rqb wb wsz whv wnx W : Z)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    airA_geo sp lo pv S -> airA_fp RNG sp pv S ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 144) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 144) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG (pv + 40) 16 ->
    airA_frame sp m pv S x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    airA_cells m pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
      rqw rqb wb wsz whv wnx W ->
    airA_vals tin tout msg zah zfh opq adl mode rqw rqb wb W ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 144 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, sp); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 144 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 144)); (pv + 16, pv + 24);
              (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 20); (S + 24, S + 36);
              (S + 48, S + 64); (S + 68, S + 84); (S + 88, S + 108); (S + 120, S + 136); (S + 160, S + 168);
              (S + 7160, S + 7168)] m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp - 144) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK ->
       airA_cells1 m' pv S zah zfh opq adl rqw rqb 0 ->
       Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 144)) y3 y4 y5 y6 y7 (Z_to_bv 64 (-2)) (Z_to_bv 64 (pv + 64))
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (S + 68)) (Z_to_bv 64 (S + 64))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 64))) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 64)))
               (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 56))) (Z_to_bv 64 S) y28 y29 y30 y31)
          F (Z_to_bv 64 A_IR_RA_ZF) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
End Stmts.
