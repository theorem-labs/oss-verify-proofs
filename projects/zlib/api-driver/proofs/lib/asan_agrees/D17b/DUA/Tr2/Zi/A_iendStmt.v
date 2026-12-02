(*                          (            ,        row 33): r2 port of         D17b/DUA/Zi/A_iendStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_iendStmt. *)
(* pc-inflate (ASan (B),                      item 2): inflateEnd on the set-16 dsl ASan image ([a1115], 131 insns), in
   the footprint form, cut as updatewindow is (note-iieA-cut-ask-0502): machine pieces in evtF, and the arm runs the zfree
   hook (A_hookStmt.zfree_hookA) in implMDA between them. The body (asanB/A-inflateEnd.s): inflateStateCheck (strm,
   zalloc, zfree, state <> NULL; state->strm = strm; HEAD <= mode <= SYNC), then zfree(opaque, window) if window <> NULL,
   then zfree(opaque, state), then strm->state = NULL and return Z_OK. Every field read is shadow-checked; zfree is
   called through `jalr`, so the pieces stop at the hook's entry with ra the return address.
   The call is made with s0 = strm + 56: for a z_stream below sp (a heap block) ASan's unwinder stops at once at the
   hook's tail call into free (the caller's aunw premise of zfree_hookA, by A_zallocA.aunw_low).
   Release path (          ,               ): aieA_zfs, the piece after the state's free, takes aieA_fpz (NEW), which
   drops the freed state's range and shadow. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

Definition A_IE : Z := AddrA.f_inflateEnd.                       (** [a1115] *)
Definition A_IE_RA_W : Z := AddrA.f_inflateEnd + 0x128.          (** [a1115]: the ra of zfree(opaque, window) *)
Definition A_IE_RA_S : Z := AddrA.f_inflateEnd + 0x15c.          (** [a1115]: the ra of zfree(opaque, state) *)
Definition IE_HEAD : Z := 16180.   (** InflateState.HEAD *)
Definition IE_SYNC : Z := 16211.   (** InflateState.SYNC *)

(** the frame at sp - 64: s6 .. s0 and ra *)
Definition aieA_frame (sp : Z) (m : mem) (x1 x8 x9 x18 x19 x20 x21 x22 : word) : Prop :=
  rw_cells psegs m (sp - 64) [C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

(** the z_stream's fields 56 .. 88: state, zalloc, zfree, opaque *)
Definition aie_strm (S zah zfh opq : Z) : list cell :=
  [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq)].

(** where things lie: the frame on the thread stack in HighMem; the z_stream pv and the state S (application memory)
    apart from it and from each other's read fields *)
Definition aieA_geo (sp lo pv S : Z) : Prop :=
  lo + 64 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 64
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 96 /\ (S + 96 <= lo \/ sp <= S)
  /\ (pv + 88 <= S \/ S + 96 <= pv + 56) /\ AddrA.img_hi <= S /\ AddrA.img_hi <= pv /\ AddrA.img_hi <= lo.

(** zlib 1.4 (                 , the     's              ): the state's first 96 bytes (was 80): inflateEnd reads
    state->window at S + 88 (add a1,a1,88 at [a1115]) after an ASan check of that address, whose shadow byte is
    index 11 of S's shadow.
    the footprint: the image, the frame, the z_stream's fields 56 .. 88 and the state's first 96 bytes, with their
    shadow *)
Definition aieA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 64) 64
  /\ rng RNG (pv + 56) 32 /\ rng RNG (shadow_of (pv + 56)) 4
  /\ rng RNG S 96 /\ rng RNG (shadow_of S) 12.

(** release path (              ): the footprint after the state's free - the image, the frame, the z_stream's fields
    56 .. 88 and their shadow. The freed state's range and shadow are not carried across the free's fpk *)
Definition aieA_fpz (RNG : footprint) (sp pv : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 64) 64
  /\ rng RNG (pv + 56) 32 /\ rng RNG (shadow_of (pv + 56)) 4.

Section Stmts.
Context {rc : runConstT}.

(** [aieA_enterW]: the prologue and inflateStateCheck, window W <> NULL: at the zfree hook's entry with a0 = opaque,
    a1 = W, ra = A_IE_RA_W; s0 = pv + 56, s1 = pv + 72, s2 = pv + 80, s3 = SHB, s4 / s5 their shadow, s6 = pv *)
Definition aieA_enterW : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh opq mode W : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    aieA_geo sp lo pv S -> aieA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 56) (aie_strm S zah zfh opq) ->
    rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] -> rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
    shz0 psegs m (pv + 56) 32 -> shz0 psegs m S 96 ->
    0 < zah < 2 ^ 64 -> 0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> IE_HEAD <= mode <= IE_SYNC ->
    0 < W < 2 ^ 64 ->
    (forall (m' : mem),
       munch [(sp - 64, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 64) ->
       aieA_frame sp m' x1 x8 x9 x18 x19 x20 x21 x22 ->
       rw_cells psegs m' (pv + 56) (aie_strm S zah zfh opq) ->
       rw_cells psegs m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] -> rw_cells psegs m' (S + 88) [C8 (Z_to_bv 64 W)] ->
       shz0 psegs m' (pv + 56) 32 -> shz0 psegs m' S 96 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_IE_RA_W) (Z_to_bv 64 (sp - 64)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
                  (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 opq) (Z_to_bv 64 zfh) x14 x15 x16 x17
                  (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 72)))
                  (Z_to_bv 64 pv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 zfh) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IE) fc None m (seg_rom psegs)).

(** [aieA_enter0]: the same with window = NULL: at the zfree hook's entry for the state, a0 = opaque, a1 = S,
    ra = A_IE_RA_S (s6 is the caller's) *)
Definition aieA_enter0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh opq mode : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    aieA_geo sp lo pv S -> aieA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 56) (aie_strm S zah zfh opq) ->
    rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] -> rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 0)] ->
    shz0 psegs m (pv + 56) 32 -> shz0 psegs m S 96 ->
    0 < zah < 2 ^ 64 -> 0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> IE_HEAD <= mode <= IE_SYNC ->
    (forall (m' : mem) (a3 : word),
       munch [(sp - 64, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 64) ->
       aieA_frame sp m' x1 x8 x9 x18 x19 x20 x21 x22 ->
       rw_cells psegs m' (pv + 56) (aie_strm S zah zfh opq) ->
       rw_cells psegs m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] -> rw_cells psegs m' (S + 88) [C8 (Z_to_bv 64 0)] ->
       shz0 psegs m' (pv + 56) 32 -> shz0 psegs m' S 96 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_IE_RA_S) (Z_to_bv 64 (sp - 64)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
                  (Z_to_bv 64 opq) (Z_to_bv 64 S) (Z_to_bv 64 zfh) a3 x14 x15 x16 x17
                  (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 72)))
                  x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 zfh) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IE) fc None m (seg_rom psegs)).

(** [aieA_zfw]: back from zfree(opaque, window) at A_IE_RA_W: at the zfree hook's entry for the state, a0 = opaque,
    a1 = S, ra = A_IE_RA_S; the memory is not written *)
Definition aieA_zfw : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh opq : Z)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    aieA_geo sp lo pv S -> aieA_fp RNG sp pv S -> mem_inv psegs m ->
    rw_cells psegs m (pv + 56) (aie_strm S zah zfh opq) -> shz0 psegs m (pv + 56) 32 ->
    0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 -> 0 <= opq < 2 ^ 64 ->
    (forall (a3 : word),
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_IE_RA_S) (Z_to_bv 64 (sp - 64)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
                  (Z_to_bv 64 opq) (Z_to_bv 64 S) (Z_to_bv 64 zfh) a3 y14 y15 y16 y17
                  (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 72)))
                  (Z_to_bv 64 pv) y23 y24 y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 zfh) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 64)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 72)))
               (Z_to_bv 64 pv) y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_IE_RA_W) fc None m (seg_rom psegs)).

(** [aieA_zfs]: back from zfree(opaque, state) at A_IE_RA_S: strm->state = NULL; the epilogue; return Z_OK *)
Definition aieA_zfs : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
         (x1 x8 x9 x18 x19 x20 x21 x22 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    aieA_geo sp lo pv S -> aieA_fpz RNG sp pv ->   (* release path: S has been freed *)
    stk psegs m lo (sp - 64) -> mem_inv psegs m ->
    aieA_frame sp m x1 x8 x9 x18 x19 x20 x21 x22 ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] -> shz0 psegs m (pv + 56) 32 ->
    (forall (m' : mem) (a1 : word),
       munch [(pv + 56, pv + 64)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 0)] -> shz0 psegs m' (pv + 56) 32 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) a1 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 x22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 64)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72))
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 72)))
               y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_IE_RA_S) fc None m (seg_rom psegs)).
End Stmts.
