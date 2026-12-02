(* reloc14 35cad7a8fe98b1b93d11603626cc6536 *)
(*                          (            ,        row 33): r2 port of         D17b/DUA/Zi/A_igdStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdStmt. *)
(* pc-inflate (ASan inflate API ring,           item 2): inflateGetDictionary on the dsl ASan image
   (AddrA.f_inflateGetDictionary, 158 instructions), one machine piece in evtF, entry to return, with concrete cells;
   __asan_memcpy is taken by mmap-port's footprint contract (D6A/CalleeR6a.asan_memcpy_run6aR, as updatewindow takes it).
   The body: inflateStateCheck (A_irStmt's 64-byte frame); if whave and dictionary are nonzero:
   memcpy(dictionary, window + wnext, whave - wnext) and memcpy(dictionary + whave - wnext, window, wnext); if
   dictLength is nonzero: *dictLength := whave; return Z_OK.
   r1 (          ,        's        /        asks for dsl_serialize's K_INF call):
   - dictLength's shadow is `shz psegs m L 4` (a zero byte, or a last-granule byte past L + 3: the store's slow path),
     not a zero byte; K_INF passes &dlen in a fake frame that unpoisons only 4 bytes;
   - agd_apart asks the block to lie above the image's runtime-data pages (AGD_RT_HI, the bound of
     A_hclearA.rt_cellsA_munch), not above the whole image; K_INF's dictionary is dsl.c's static ser_win;
   - (              ) the window's premises hold only when whave <> 0: the window is NULL until inflate first writes
     it, and the code reads it only in the copies. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_irStmt A_leafStmt.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.
Local Notation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win.
Local Notation win_shad_rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng.

Definition A_IGD : Z := AddrA.f_inflateGetDictionary.
(** the end of the image's runtime-data pages, whose cells rt_cellsA reads (A_hclearA.rt_cellsA_munch's upper bound) *)
Definition AGD_RT_HI : Z := (AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE + 0x6c0).

(** zlib 1.4 (                 ; the     's        of       ; the 1.4 ASan image [a1115] .. [a1115]):
    inflateGetDictionary keeps its 64-byte frame, so its placement and footprint are stated here (A_irStmt's airA_geo /
    airA_fp are inflateReset's 144-byte ones at 1.4); whave and wnext are at S + 76 / S + 80 and the window pointer at
    S + 88 (1.3.1: one group at S + 64) *)
Definition agdA_geo (sp lo pv S : Z) : Prop :=
  lo + 64 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 64 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrA.img_hi <= pv
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 7176 /\ (S + 7176 <= lo \/ sp <= S) /\ AddrA.img_hi <= S
  /\ (pv + 112 <= S \/ S + 7176 <= pv) /\ AddrA.img_hi <= lo.
Definition agdA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 64 - AM_STK) (64 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG S 7176 /\ rng RNG (shadow_of S) 897.

(** the dictionary the two copies leave: the window's bytes from wnext to whave, then its first wnext bytes *)
Definition agd_dict (whave wnext : Z) (wbs : list byte) : list byte :=
  firstn (Z.to_nat (whave - wnext)) (skipn (Z.to_nat wnext) wbs) ++ firstn (Z.to_nat wnext) wbs.

(** a block of application memory [P, P + n) apart from the frame and memset window below sp, the z_stream and the
    state, with its footprint (A_irStmt's placement) *)
Definition agd_apart (sp pv S P n : Z) : Prop :=
  0 < P /\ amem_rng P n /\ AGD_RT_HI <= P /\ (P + n <= sp - 64 - AM_STK \/ sp <= P)
  /\ (P + n <= pv \/ pv + 112 <= P) /\ (P + n <= S \/ S + 7176 <= P).

Section Stmts.
Context {rc : runConstT}.

(** [agdA]: inflateGetDictionary(strm, dictionary D, dictLength L) on a live stream; the window W, when whave <> 0,
    holds wbs (whave <= its length); D, when copied into, has whave writable bytes; L, when nonzero, is a 4-byte cell,
    addressable (shz) *)
Definition agdA : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR ->
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S D L : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh mode whave wnext W dl : Z) (wbs jd : list byte)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    agdA_geo sp lo pv S -> agdA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m -> stk_shz0 psegs m (sp - 64) AM_STK ->
    alfA_live m pv S zah zfh mode ->
    rw_cells psegs m (S + 76) [C4 (Z_to_bv 64 whave); C4 (Z_to_bv 64 wnext)] ->
    rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= wnext <= whave -> whave <= Z.of_nat (length wbs) -> Z.of_nat (length wbs) <= 32768 -> 0 <= D < 2 ^ 64 -> 0 <= L < 2 ^ 64 ->
    (* the window, when it holds bytes (the code reads it only then) *)
    (0 < whave ->
       rw_cells psegs m W [CB (length wbs) wbs] /\ agd_apart sp pv S W (Z.of_nat (length wbs))
       /\ shz0 psegs m W (Z.of_nat (length wbs)) /\ asan_win m W (Z.of_nat (length wbs))
       /\ rng RNG W (Z.of_nat (length wbs)) /\ win_shad_rng RNG W (Z.of_nat (length wbs))) ->
    (* the dictionary, when the copies run *)
    (D <> 0 -> 0 < whave ->
       rw_cells psegs m D [CB (Z.to_nat whave) jd] /\ agd_apart sp pv S D whave
       /\ (D + whave <= W \/ W + Z.of_nat (length wbs) <= D)
       /\ shz psegs m D whave /\ asan_win m D whave /\ rng RNG D whave /\ win_shad_rng RNG D whave) ->
    (* dictLength, when nonzero *)
    (L <> 0 ->
       rw_cells psegs m L [C4 (Z_to_bv 64 dl)] /\ shz psegs m L 4 /\ agd_apart sp pv S L 4
       /\ (0 < whave -> L + 4 <= W \/ W + Z.of_nat (length wbs) <= L) /\ (L + 4 <= D \/ D + whave <= L)
       /\ rng RNG L 4 /\ rng RNG (shadow_of L) 1) ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 64 - AM_STK, sp); (shadow_of (sp - 64 - AM_STK), shadow_of (sp - 64)); (D, D + whave); (L, L + 4)]
         m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       stk_shz0 psegs m' (sp - 64) AM_STK -> alfA_live m' pv S zah zfh mode ->
       rw_cells psegs m' (S + 76) [C4 (Z_to_bv 64 whave); C4 (Z_to_bv 64 wnext)] ->
       rw_cells psegs m' (S + 88) [C8 (Z_to_bv 64 W)] ->
       (D <> 0 -> 0 < whave -> rw_cells psegs m' D [CB (Z.to_nat whave) (agd_dict whave wnext wbs)]) ->
       (L <> 0 -> rw_cells psegs m' L [C4 (Z_to_bv 64 whave)]) ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 D) (Z_to_bv 64 L) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IGD) fc None m (seg_rom psegs)).
End Stmts.
