(* reloc14 715306af4a1fa9a15b1518d9d4dae6a9 *)
(*                          (            ,        row 33): r2 port of         D17b/DUA/Zi/A_i2Stmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2Stmt. *)
(* pc-inflate (ASan inflate API ring,           item 2): inflateInit2_ on the dsl ASan image, cut as inflateInit_ was:
   machine pieces in evtF, the zalloc / zfree hooks (A_hookStmt) in implMDA and the call into inflateReset
   (A_irStmt.airA) between them.
   zlib 1.4 (                 ; the     's        of         restated to the 1.4 code). Read off the 1.4 ASan image
   (                                , [a1115] .. [a1115]; inflateInit_ is a four-instruction jump into it,
   A_iinitStmt.aiiA_jump). The body:
   - the checks (version <> NULL, version[0] = '1' through a 1-byte shadow check, stream_size = 112, strm <> NULL),
     msg := NULL, the zalloc / zfree defaults skipped (the hooks are set), then strm->zalloc(opaque, 1, 7176)
     (ra + 0x13c);
   - NULL: return Z_MEM_ERROR;
   - NEW in 1.4: __asan_memset(S + 8, 0, 7168) (`jal` at + 0x158): the state after its first 8 bytes is zero, so
     window = NULL and every counter is 0 without a store (the model's is_of_oracle .. (fun _ => 0));
   - the state S: strm->state, state->strm, mode := HEAD; inflateReset2 inlined without its window free (window is
     NULL): the zalloc / zfree re-check, the windowBits reading of A_ir2Stmt (ir2_wrap / ir2_bits / ir2_ok);
     refused: zfree(opaque, S) (ra + 0x2a8), state := NULL, return Z_STREAM_ERROR; accepted: wrap and reqwrap (S + 16,
     S + 20), wbits and reqbits (S + 68, S + 64) := the new values (reqwrap / reqbits NEW in 1.4), then
     `jal inflateReset` (ra + 0x280), and its Z_OK is returned.
   Every strm and state store is shadow-checked. The frame is 112 bytes (1.3.1: 96), s11 saved too. The memset is
   mmap-port's contract in the R form (D6A/CalleeR6a.asan_memset_run6aR), as deflateInit2_'s (DUA/Zd/A_diStmt). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_iinitStmt A_irStmt A_ir2Stmt.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.

Definition A_I2 : Z := AddrA.f_inflateInit2_.                        (** [a1115] *)
Definition A_I2_RA_ZA : Z := AddrA.f_inflateInit2_ + 0x13c.          (** [a1115]: the ra of strm->zalloc(opaque, 1, 7176) *)
Definition A_I2_RA_MS : Z := AddrA.f_inflateInit2_ + 0x15c.          (** [a1115]: after jal __asan_memset *)
Definition A_I2_RA_IR : Z := AddrA.f_inflateInit2_ + 0x280.          (** [a1115]: the ra of inflateReset(strm) *)
Definition A_I2_RA_ZF : Z := AddrA.f_inflateInit2_ + 0x2a8.          (** [a1115]: the ra of strm->zfree(opaque, S) *)

(** the frame at sp - 112: 8 unused bytes, then s11 .. s0 and ra *)
Definition ai2A_frame (sp : Z) (m : mem) (jk : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    : Prop :=
  rw_cells psegs m (sp - 112) [CB 8 jk; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19;
                               C8 x18; C8 x9; C8 x8; C8 x1].

(** where things lie: the frame, and below it inflateReset's 144-byte frame with __asan_memset's stack window (the
    state's memset uses the window right below this frame, which that range covers), on the thread stack in HighMem;
    the z_stream pv (application memory) apart from them *)
Definition ai2A_geo (sp lo pv : Z) : Prop :=
  lo + 112 + 144 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 112 - 144 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ AddrA.img_hi <= pv /\ AddrA.img_hi <= lo.

(** the footprint every piece runs in: the image, the frames with the memset stack window, the z_stream and its shadow *)
Definition ai2A_fp (RNG : footprint) (sp pv : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 112 - 144 - AM_STK) (112 + 144 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14.

(** the state block S the zalloc hook granted: placement and footprint, with the shadow window __asan_memset checks
    around S + 8 (zlib 1.4) *)
Definition ai2A_state (RNG : footprint) (sp pv S : Z) : Prop :=
  0 < S /\ S mod 8 = 0 /\ amem_rng S II_STATE_SIZE /\ AddrA.img_hi <= S
  /\ (S + II_STATE_SIZE <= sp - 112 - 144 - AM_STK \/ sp <= S) /\ (pv + 112 <= S \/ S + II_STATE_SIZE <= pv)
  /\ rng RNG S II_STATE_SIZE /\ rng RNG (shadow_of S) (II_STATE_SIZE / 8)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG (S + 8) (II_STATE_SIZE - 8).

(** zlib 1.4: the state as inflateInit2_ leaves it, every byte named. [ai2_z n]: n zero bytes (what the memset left).
    [ai2_zstate pv]: before the windowBits stores (state->strm, mode HEAD, zeros); [ai2_fresh pv wr bits]: with wrap =
    reqwrap = wr (S + 16, S + 20) and reqbits = wbits = bits (S + 64, S + 68). The cuts are at 8, 12, 16, 20, 24, 64,
    68, 72, then at lens (168), work (808), codes (1384; its 5776 bytes in two halves, at 4272: a nat literal above
    5000 is opaque to lia, and the stepper needs each piece's size) and sane (7160) *)
Definition ai2_z (n : nat) : cell := CB n (repeat (Z_to_bv 8 0) n).
Definition ai2_zstate (pv : Z) : list cell :=
  [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 16180); ai2_z 4; ai2_z 4; ai2_z 4; ai2_z 40; ai2_z 4; ai2_z 4; ai2_z 96;
   ai2_z 640; ai2_z 576; ai2_z 2888; ai2_z 2888; ai2_z 16].
Definition ai2_fresh (pv wr bits : Z) : list cell :=
  [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 16180); ai2_z 4; C4 (Z_to_bv 64 wr); C4 (Z_to_bv 64 wr); ai2_z 40;
   C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 bits); ai2_z 96; ai2_z 640; ai2_z 576; ai2_z 2888; ai2_z 2888; ai2_z 16].

Section Stmts.
Context {rc : runConstT}.

(** [ai2A_enter]: the prologue, the checks, msg := NULL: at strm->zalloc's entry with a0 = opaque, a1 = 1, a2 = 7176,
    ra = A_I2_RA_ZA; s0 = pv + 80, s1 = pv + 72, s3 = pv, s4 = pv + 64, s6 = SHB, s7 / s8 / s10 the shadow of s1 / s0 /
    s4, s11 = windowBits. The version string's first byte '1' at VER is read through its 1-byte shadow check. *)
Definition ai2A_enter : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (VER vk msg st zah zfh opq w : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ai2A_geo sp lo pv -> ai2A_fp RNG sp pv ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 48) (aii_strm msg st zah zfh opq) -> shz0 psegs m pv 112 ->
    0 <= msg < 2 ^ 64 -> 0 <= st < 2 ^ 64 -> 0 < zah < 2 ^ 64 -> zah mod 2 = 0 -> 0 < zfh < 2 ^ 64 -> 0 <= opq < 2 ^ 64 ->
    AddrA.img_lo <= VER < AddrA.img_hi -> bytes_at psegs m VER [Z_to_bv 8 49] ->
    u8ro psegs m (shadow_of VER) [Z_to_bv 8 vk] -> addr_ok VER vk -> 0 <= vk < 256 ->
    rng RNG VER 1 -> rng RNG (shadow_of VER) 1 ->
    (forall (m' : mem) (jk : list byte) (a4 a5 a6 : word),
       munch [(sp - 112, sp); (pv + 48, pv + 56)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' ->
       stk psegs m' lo (sp - 112) ->
       ai2A_frame sp m' jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' (pv + 48) (aii_strm 0 st zah zfh opq) -> shz0 psegs m' pv 112 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_I2_RA_ZA) (Z_to_bv 64 (sp - 112)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (pv + 72))
                  (Z_to_bv 64 opq) (Z_to_bv 64 1) (Z_to_bv 64 II_STATE_SIZE) (Z_to_bv 64 zah) a4 a5 a6 x17
                  x18 (Z_to_bv 64 pv) (Z_to_bv 64 (pv + 64)) x21 (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (pv + 72)))
                  (Z_to_bv 64 (shadow_of (pv + 80))) x25 (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 w) x28 x29 x30 x31)
             F (Z_to_bv 64 zah) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 VER) (Z_to_bv 64 112)
               x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_I2) fc None m (seg_rom psegs)).

(** [ai2A_za0]: back from strm->zalloc with NULL: the epilogue; return Z_MEM_ERROR *)
Definition ai2A_za0 : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (jk : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    ai2A_geo sp lo pv -> ai2A_fp RNG sp pv ->
    stk psegs m lo (sp - 112) -> mem_inv psegs m ->
    ai2A_frame sp m jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    (stk psegs m lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (-4)) y11 y12 y13 (Z_to_bv 64 (-4)) y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_I2_RA_ZA) fc None m (seg_rom psegs)).

(** [ai2A_zaS]: back from strm->zalloc with the state S (7176 junk bytes [body], zero shadow): the memset, the state
    set-up and inflateReset2's reading of windowBits w; refused (Kbad): at strm->zfree's entry with a0 = opaque,
    a1 = S, ra = A_I2_RA_ZF, the state ai2_zstate; accepted (Kgo): the pair and the requested pair written (ai2_fresh),
    at inflateReset's entry with a0 = strm, ra = A_I2_RA_IR. Both continuations: s0 = pv + 80, s1 = pv + 72, s2 = S,
    s3 = pv + 56, s4 = -2, s5 = S + 8, s6 = SHB, s7 / s8 / s9 / s10 the shadow of s1 / s0 / s3 / pv + 64, s11 = w; the
    temporaries are the memset's. The zero shadow of the stack below the frame (the memset's window and inflateReset's
    frame and window: 144 + AM_STK bytes) is taken and handed on. *)
Definition ai2A_zaS : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memset_run6aR ->
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S w : Z) (Q : machine_state -> Prop) (m : mem)
         (st zah zfh opq : Z) (body jk : list byte)
         (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y21 y25 y28 y29 y30 y31 : word),
    ai2A_geo sp lo pv -> ai2A_fp RNG sp pv -> ai2A_state RNG sp pv S ->
    stk psegs m lo (sp - 112) -> mem_inv psegs m -> rt_cellsA m -> stk_shz0 psegs m (sp - 112) (144 + AM_STK) ->
    ai2A_frame sp m jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (pv + 48) (aii_strm 0 st zah zfh opq) -> shz0 psegs m pv 112 ->
    0 < zah < 2 ^ 64 -> 0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> - 2 ^ 31 <= w < 2 ^ 31 ->
    rw_cells psegs m S [CB (Z.to_nat II_STATE_SIZE) body] -> length body = Z.to_nat II_STATE_SIZE ->
    shz0 psegs m S II_STATE_SIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m (S + 8) (II_STATE_SIZE - 8) ->
    (* Kbad: windowBits refused *)
    (~ ir2_ok w ->
     forall (m' : mem) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 112 - AM_STK, sp); (shadow_of (sp - 112 - AM_STK), shadow_of (sp - 112)); (pv + 56, pv + 64);
              (S, S + II_STATE_SIZE)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 112) -> stk_shz0 psegs m' (sp - 112) (144 + AM_STK) ->
       ai2A_frame sp m' jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' (pv + 48) (aii_strm 0 S zah zfh opq) -> shz0 psegs m' pv 112 ->
       rw_cells psegs m' S (ai2_zstate pv) -> shz0 psegs m' S II_STATE_SIZE ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_I2_RA_ZF) (Z_to_bv 64 (sp - 112)) y3 y4 t0 t1 t2 (Z_to_bv 64 (pv + 80))
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 opq) (Z_to_bv 64 S) (Z_to_bv 64 zfh) a3 a4 a5 a6 a7
                  (Z_to_bv 64 S) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (-2)) (Z_to_bv 64 (S + 8)) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (pv + 80)))
                  (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 64)))
                  (Z_to_bv 64 w) t3 t4 t5 t6)
             F (Z_to_bv 64 zfh) fc None m' (seg_rom psegs))) ->
    (* Kgo: windowBits accepted *)
    (ir2_ok w ->
     forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 112 - AM_STK, sp); (shadow_of (sp - 112 - AM_STK), shadow_of (sp - 112)); (pv + 56, pv + 64);
              (S, S + II_STATE_SIZE)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 112) -> stk_shz0 psegs m' (sp - 112) (144 + AM_STK) ->
       ai2A_frame sp m' jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
       rw_cells psegs m' (pv + 48) (aii_strm 0 S zah zfh opq) -> shz0 psegs m' pv 112 ->
       rw_cells psegs m' S (ai2_fresh pv (ir2_wrap w) (ir2_bits w)) -> shz0 psegs m' S II_STATE_SIZE ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_I2_RA_IR) (Z_to_bv 64 (sp - 112)) y3 y4 t0 t1 t2 (Z_to_bv 64 (pv + 80))
                  (Z_to_bv 64 (pv + 72)) (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 S) (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (-2)) (Z_to_bv 64 (S + 8)) (Z_to_bv 64 SHB)
                  (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (pv + 80)))
                  (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 (shadow_of (pv + 64)))
                  (Z_to_bv 64 w) t3 t4 t5 t6)
             F (Z_to_bv 64 A_IR) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 (pv + 72))
               (Z_to_bv 64 S) y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 pv) (Z_to_bv 64 (pv + 64)) y21 (Z_to_bv 64 SHB)
               (Z_to_bv 64 (shadow_of (pv + 72))) (Z_to_bv 64 (shadow_of (pv + 80))) y25
               (Z_to_bv 64 (shadow_of (pv + 64))) (Z_to_bv 64 w) y28 y29 y30 y31)
          F (Z_to_bv 64 A_I2_RA_ZA) fc None m (seg_rom psegs)).

(** [ai2A_zf]: back from strm->zfree(opaque, S) (windowBits refused): strm->state := NULL; return Z_STREAM_ERROR *)
Definition ai2A_zf : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (sv : Z) (jk : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y21 y22 y23 y24 y26 y27 y28 y29 y30 y31 : word),
    ai2A_geo sp lo pv -> ai2A_fp RNG sp pv ->
    stk psegs m lo (sp - 112) -> mem_inv psegs m ->
    ai2A_frame sp m jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 sv)] -> shz0 psegs m pv 112 ->
    (forall (m' : mem),
       munch [(pv + 56, pv + 64)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 0)] -> shz0 psegs m' pv 112 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 (-2)) y11 y12 y13 (Z_to_bv 64 (-2)) y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (-2)) y21 y22 y23 y24 (Z_to_bv 64 (shadow_of (pv + 56))) y26 y27
               y28 y29 y30 y31)
          F (Z_to_bv 64 A_I2_RA_ZF) fc None m (seg_rom psegs)).

(** [ai2A_ir]: back from inflateReset with Z_OK: return Z_OK *)
Definition ai2A_ir : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (jk : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
         (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    ai2A_geo sp lo pv -> ai2A_fp RNG sp pv ->
    stk psegs m lo (sp - 112) -> mem_inv psegs m ->
    ai2A_frame sp m jk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    (stk psegs m lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 (Z_to_bv 64 0) y15 y16 y17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_I2_RA_IR) fc None m (seg_rom psegs)).
End Stmts.
