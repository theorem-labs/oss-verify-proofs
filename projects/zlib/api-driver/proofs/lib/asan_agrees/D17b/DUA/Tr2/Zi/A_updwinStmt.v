(*                          (            ,        row 33): r2 port of         D17b/DUA/Zi/A_updwinStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_updwinStmt. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        A_updwinStmt.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* pc-inflate (ASan (B),                      item 2;           fits): updatewindow(strm, end, copy) on the set-16 dsl
(* reloc_lits: moved to the unpatched link (         ) *)
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   ASan image (AddrA.f_updatewindow, [a1115], 1184 bytes; map asanB/A-updatewindow.s) in the footprint form
   (                     ): the twin of        's                 + H_uwrunU, cut at the same points, so the strm->zalloc
   call (dsl.c's fa_zalloc_hook, a heap action) stays with the caller. Every piece is a machine contract with no
   syscall: `evtF psegs RNG Q ms` from a continuation, one rng premise per object (uwA_fp).
   The ASan body differs from U's only by the shadow checks (all pass: shz0 on the z_stream's fields 56 .. 88 and on the
   state's window block S + 56 .. S + 80), the 112-byte frame (s0 .. s11, ra) and __asan_memcpy (mmap-port's
   D6A/CalleeR6a.asan_memcpy_run6aR,             the destination as rw_cells; a premise) for musl's memcpy.
   Statements only; the walk is DUA/Zi/A_updwinF. uw_cells / lblit / uw_out are DU's (H_updwinU / H_uwrunU), byte for
   byte, restated here so no U image file enters the ASan cone. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: rng / evtF *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win.

Definition A_UW : Z := AddrA.f_updatewindow.                        (** [a1115] *)
Definition A_UW_RA_ZA : Z := AddrA.f_updatewindow + 0xd8.           (** [a1115]: the ra of [jalr a3] (strm->zalloc) *)
Definition A_UW_WIN : Z := AddrA.f_updatewindow + 0xf0.             (** [a1115]: the window is set *)

(** zlib 1.4 (                 ,                 ): the state's window block is S + 68 .. S + 96: wbits, wsize, whave,
    wnext (4 bytes each) at S + 68, 4 bytes of padding at S + 84 (never read or written), and the window pointer at
    S + 88 (updatewindow's `add s3,s6,88`; J6S/ISLayout's isl_window). So the block is two pieces: [uw_cells] at
    S + 68 and the pointer at S + 88 ([uw_blk]). (1.3.1: one piece [C4; C4; C4; C4; C8] from S + 56.) *)
Definition uw_cells (wbits wsize whave wnext : Z) : list cell :=
  [C4 (Z_to_bv 64 wbits); C4 (Z_to_bv 64 wsize); C4 (Z_to_bv 64 whave); C4 (Z_to_bv 64 wnext)].
Definition uw_blk (m : mem) (S wbits wsize whave wnext win : Z) : Prop :=
  rw_cells psegs m (S + 68) (uw_cells wbits wsize whave wnext) /\ rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 win)].

(** DU's H_uwrunU.lblit / uw_out: updatewindow's result on byte lists, given the window set *)
Definition lblit (bs : list byte) (o : nat) (src : list byte) : list byte :=
  firstn o bs ++ src ++ skipn (o + length src) bs.
Definition uw_out (wbits wsize whave wnext copy : Z) (bs dcb : list byte) : Z * Z * list byte :=
  let ws := 2 ^ wbits in
  let wh := if wsize =? 0 then 0 else whave in
  let wn := if wsize =? 0 then 0 else wnext in
  if ws <=? copy then (ws, 0, skipn (Z.to_nat (copy - ws)) dcb)
  else if copy <=? ws - wn then ((if wh <? ws then wh + copy else wh), (if wn + copy =? ws then 0 else wn + copy),
                                lblit bs (Z.to_nat wn) dcb)
  else (ws, copy - (ws - wn), lblit (lblit bs (Z.to_nat wn) (firstn (Z.to_nat (ws - wn)) dcb)) 0 (skipn (Z.to_nat (ws - wn)) dcb)).

(** the frame at sp - 112: 8 spare bytes, then s11 .. s0 and ra *)
Definition uwA_frame (sp : Z) (m : mem) (junk : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  rw_cells psegs m (sp - 112) [CB 8 junk; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20;
                               C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(** where things lie: the frame and __asan_memcpy's stack window [sp - 112 - AM_STK, sp - 112) on the thread stack in
    HighMem; the z_stream pv and the state S (application memory: LowMem or HighMem) apart from both and from each
    other's fields *)
Definition uwA_geo (sp lo pv S : Z) : Prop :=
  lo + 112 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 112 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 96 /\ (S + 96 <= lo \/ sp <= S)
  /\ (pv + 88 <= S + 68 \/ S + 96 <= pv + 56) /\ AddrA.img_hi <= S /\ AddrA.img_hi <= lo.

(** the footprint every piece runs in: the image, the frame with the memcpy stack window, the z_stream's fields
    56 .. 88 (state, zalloc, zfree, opaque) and the state's window block, with their shadow *)
Definition uwA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 112 - AM_STK) (112 + AM_STK)
  /\ rng RNG (pv + 56) 32 /\ rng RNG (shadow_of (pv + 56)) 4
  /\ rng RNG (S + 68) 28 /\ rng RNG (shadow_of (S + 68)) 4.

Section Stmts.
Context {rc : runConstT}.

(** [auwA_enter0]: the prologue, the checks, window = NULL: at strm->zalloc's entry with a0 = opaque, a1 = 1 << wbits,
    a2 = 1, ra = A_UW_RA_ZA (U: uwU_enter0) *)
Definition auwA_enter0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (e copy wbits wsize whave wnext opq zah : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    uwA_geo sp lo pv S -> uwA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 zah)] ->
    rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    uw_blk m S wbits wsize whave wnext 0 ->
    shz0 psegs m (pv + 56) 32 -> shz0 psegs m (S + 68) 28 ->
    0 <= wbits < 31 -> 0 <= opq < 2 ^ 64 -> 0 <= zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 <= e < 2 ^ 64 -> 0 <= copy < 2 ^ 64 ->
    (forall (m' : mem) (junk : list byte),
       munch [(sp - 112, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 112) ->
       uwA_frame sp m' junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m' (pv + 64) [C8 (Z_to_bv 64 zah)] ->
       rw_cells psegs m' (pv + 80) [C8 (Z_to_bv 64 opq)] ->
       uw_blk m' S wbits wsize whave wnext 0 ->
       shz0 psegs m' (pv + 56) 32 -> shz0 psegs m' (S + 68) 28 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_UW_RA_ZA) (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 e)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (2 ^ wbits)) (Z_to_bv 64 1) (Z_to_bv 64 zah) (Z_to_bv 64 0) x15 x16 x17
                  (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) x20 (Z_to_bv 64 SHB) (Z_to_bv 64 S) x23
                  (Z_to_bv 64 (shadow_of (S + 88))) x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 zah) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 e) (Z_to_bv 64 copy) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_UW) fc None m (seg_rom psegs)).

(** [auwA_enterW]: the prologue, the checks, the window already set (W <> 0): at A_UW_WIN (U: uwU_enterW). From here
    on only s1 = end, s2 = copy, s3 = S + 88, s5 = SHB, s6 = S, s8 = shadow_of (S + 88) matter. *)
Definition auwA_enterW : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (e copy wbits wsize whave wnext W : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    uwA_geo sp lo pv S -> uwA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] ->
    uw_blk m S wbits wsize whave wnext W ->
    shz0 psegs m (pv + 56) 32 -> shz0 psegs m (S + 68) 28 ->
    0 < W < 2 ^ 64 -> 0 <= e < 2 ^ 64 -> 0 <= copy < 2 ^ 64 ->
    (forall (m' : mem) (junk : list byte) (a0 a2 a3 : word),
       munch [(sp - 112, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 112) ->
       uwA_frame sp m' junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 S)] ->
       uw_blk m' S wbits wsize whave wnext W ->
       shz0 psegs m' (pv + 56) 32 -> shz0 psegs m' (S + 68) 28 ->
       evtF psegs RNG Q
         (MS (mkR x1 (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 e)
                  a0 (Z_to_bv 64 W) a2 a3 x14 x15 x16 x17
                  (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) x20 (Z_to_bv 64 SHB) (Z_to_bv 64 S) x23
                  (Z_to_bv 64 (shadow_of (S + 88))) x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 A_UW_WIN) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 e) (Z_to_bv 64 copy) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_UW) fc None m (seg_rom psegs)).

(** [auwA_za0]: back from strm->zalloc with NULL: state->window = NULL; the epilogue; return 1 (U: uwU_za0) *)
Definition auwA_za0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (e copy wbits wsize whave wnext : Z) (junk : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y20 y23 y25 y26 y27 y28 y29 y30 y31 : word),
    uwA_geo sp lo pv S -> uwA_fp RNG sp pv S ->
    stk psegs m lo (sp - 112) -> mem_inv psegs m ->
    uwA_frame sp m junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    uw_blk m S wbits wsize whave wnext 0 -> shz0 psegs m (S + 68) 28 ->
    (forall (m' : mem) (a1 a2 : word),
       munch [(S + 88, S + 96)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       uw_blk m' S wbits wsize whave wnext 0 -> shz0 psegs m' (S + 68) 28 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 1) a1 a2 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 e) (Z_to_bv 64 0) y11 y12 y13 y14
               y15 y16 y17 (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) y20 (Z_to_bv 64 SHB) (Z_to_bv 64 S) y23
               (Z_to_bv 64 (shadow_of (S + 88))) y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_UW_RA_ZA) fc None m (seg_rom psegs)).

(** [auwA_zaW]: back from strm->zalloc with the grant W: state->window = W; at A_UW_WIN (U: uwU_zaW) *)
Definition auwA_zaW : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (e copy wbits wsize whave wnext W : Z)
         (y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y20 y23 y25 y26 y27 y28 y29 y30 y31 : word),
    uwA_geo sp lo pv S -> uwA_fp RNG sp pv S -> 0 < W < 2 ^ 64 ->
    uw_blk m S wbits wsize whave wnext 0 -> shz0 psegs m (S + 68) 28 ->
    (forall (m' : mem) (a0 a2 : word),
       munch [(S + 88, S + 96)] m m' -> wmono psegs m m' ->
       uw_blk m' S wbits wsize whave wnext W -> shz0 psegs m' (S + 68) 28 ->
       evtF psegs RNG Q
         (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 e) a0 (Z_to_bv 64 W) a2 y13 y14
                  y15 y16 y17 (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) y20 (Z_to_bv 64 SHB) (Z_to_bv 64 S) y23
                  (Z_to_bv 64 (shadow_of (S + 88))) y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 A_UW_WIN) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 e) (Z_to_bv 64 W) y11 y12 y13 y14
               y15 y16 y17 (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) y20 (Z_to_bv 64 SHB) (Z_to_bv 64 S) y23
               (Z_to_bv 64 (shadow_of (S + 88))) y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_UW_RA_ZA) fc None m (seg_rom psegs)).

(** [auwA_from_win]: A_UW_WIN to the return: wsize = 1 << wbits (and whave = wnext = 0) if it was 0, then one or two
    __asan_memcpy calls into the window and the counters; return 0 (U: H_uwrunU.uw_from_win). [MEMCPYF] is mmap-port's
    footprint contract; the window and the copied bytes [end - copy, end) come with what __asan_memcpy asks of them
    (shz / asan_win / win_shad_rng; for a heap block the caller draws them from AI_block,          's
    win_shad_rng_blk). *)
Definition auwA_from_win : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR ->
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (e copy wbits wsize whave wnext W : Z) (bs dcb junk : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y23 y25 y26 y27 y28 y29 y30 y31 : word),
    uwA_geo sp lo pv S -> uwA_fp RNG sp pv S ->
    stk psegs m lo (sp - 112) -> mem_inv psegs m -> rt_cellsA m -> stk_shz0 psegs m (sp - 112) AM_STK ->
    uwA_frame sp m junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    uw_blk m S wbits wsize whave wnext W -> shz0 psegs m (S + 68) 28 ->
    rw_cells psegs m W [CB (Z.to_nat (2 ^ wbits)) bs] ->
    bytes_at psegs m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
    0 <= wbits <= 15 -> (wsize = 0 \/ wsize = 2 ^ wbits) -> 0 <= whave <= wsize -> 0 <= wnext <= wsize ->
    0 <= copy < 2 ^ 31 -> copy <= e -> e < 2 ^ 64 ->
    (* the window: a heap object apart from the stack, the state's block and the copied bytes *)
    0 < W -> AddrA.img_hi <= W -> amem_rng W (2 ^ wbits) -> (W + 2 ^ wbits <= sp - 112 - AM_STK \/ sp <= W) ->
    (W + 2 ^ wbits <= S + 68 \/ S + 96 <= W) -> (copy = 0 \/ W + 2 ^ wbits <= e - copy \/ e <= W) ->
    shz0 psegs m W (2 ^ wbits) -> asan_win m W (2 ^ wbits) ->
    rng RNG W (2 ^ wbits) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG W (2 ^ wbits) ->
    (* the copied bytes: where they lie and their footprint at every copy (copy = 0 still calls __asan_memcpy) *)
    (e <= sp - 112 - AM_STK \/ sp <= e - copy) -> rng RNG (e - copy) copy ->
    (0 < copy ->
       amem_rng (e - copy) copy /\ (e <= sp - 112 - AM_STK \/ sp <= e - copy) /\ (e <= S + 68 \/ S + 96 <= e - copy)
       /\ shz psegs m (e - copy) copy /\ asan_win m (e - copy) copy
       /\ rng RNG (e - copy) copy /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG (e - copy) copy) ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (wh' wn' : Z) (bs' : list byte),
       uw_out wbits wsize whave wnext copy bs dcb = (wh', wn', bs') ->
       munch [(sp - 112 - AM_STK, sp - 112); (shadow_of (sp - 112 - AM_STK), shadow_of (sp - 112)); (S + 68, S + 96);
              (W, W + 2 ^ wbits)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp -> stk_shz0 psegs m' (sp - 112) AM_STK ->
       uw_blk m' S wbits (2 ^ wbits) wh' wn' W ->
       rw_cells psegs m' W [CB (Z.to_nat (2 ^ wbits)) bs'] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 e) y10 y11 y12 y13 y14
               y15 y16 y17 (Z_to_bv 64 copy) (Z_to_bv 64 (S + 88)) y20 (Z_to_bv 64 SHB) (Z_to_bv 64 S) y23
               (Z_to_bv 64 (shadow_of (S + 88))) y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_UW_WIN) fc None m (seg_rom psegs)).

End Stmts.
