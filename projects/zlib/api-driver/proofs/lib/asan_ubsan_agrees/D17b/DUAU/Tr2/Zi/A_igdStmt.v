(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* BOTH-image text Both/DUA/Zi/A_igdStmt.v (b5 (                ), seat of             ,           ), handed in in
                     NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5 (                ), seat of             ,           ): the both twin of                   , NOT built,
   NOT a delivery. Made by                     (rules                        ) from the ASan template: Require lines
   and module paths of bound texts gain `.Both.`; the frame 64 -> 80 (both listing l.120294) at nine places; the
   image's length <11-15 addr> -> <11-15 addr>; AGD_RT_HI <11-15 addr> -> <11-15 addr> (seat b6's              ); the NEW PREMISE
   `L mod 4 = 0` on dictLength (the both code traps on an unaligned one, l.120411-      ). The statement's form
   (one machine piece, entry to return) is the template's. The comments below are the template's. *)
(* reloc14 35cad7a8fe98b1b93d11603626cc6536 *)
(* pc-inflate (ASan inflate API ring,           item 2): inflateGetDictionary on the dsl ASan image
   (AddrAU.f_inflateGetDictionary, 158 instructions), one machine piece in evtF, entry to return, with concrete cells;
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_irStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_leafStmt.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
Local Notation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
Local Notation win_shad_rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.

Definition A_IGD : Z := AddrAU.f_inflateGetDictionary.
(** the end of the image's runtime-data pages, whose cells rt_cellsA reads (A_hclearA.rt_cellsA_munch's upper bound).
    RETARGET r1 (                      ): the AU A_hclearA (           ,         ) widened rt_cellsA_munch's window to
    [AddrAU.seg2_lo, AddrAU.seg3_hi) (all RW segments), so this upper bound is AddrAU.seg3_hi; the 11-15 literal is not
    mapped through the symbol that happened to contain it. *)
Definition AGD_RT_HI : Z := AddrAU.seg3_hi.

(** zlib 1.4 (                 ; the     's        of       ; the 1.4 ASan image <11-15 addr> .. <11-15 addr>):
    inflateGetDictionary keeps its 64-byte frame, so its placement and footprint are stated here (A_irStmt's airA_geo /
    airA_fp are inflateReset's 144-byte ones at 1.4); whave and wnext are at S + 76 / S + 80 and the window pointer at
    S + 88 (1.3.1: one group at S + 64) *)
Definition agdA_geo (sp lo pv S : Z) : Prop :=
  lo + 80 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 80 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrAU.img_hi <= pv
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 7176 /\ (S + 7176 <= lo \/ sp <= S) /\ AddrAU.img_hi <= S
  /\ (pv + 112 <= S \/ S + 7176 <= pv) /\ AddrAU.img_hi <= lo.
Definition agdA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (sp - 80 - AM_STK) (80 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG S 7176 /\ rng RNG (shadow_of S) 897.

(** the dictionary the two copies leave: the window's bytes from wnext to whave, then its first wnext bytes *)
Definition agd_dict (whave wnext : Z) (wbs : list byte) : list byte :=
  firstn (Z.to_nat (whave - wnext)) (skipn (Z.to_nat wnext) wbs) ++ firstn (Z.to_nat wnext) wbs.

(** a block of application memory [P, P + n) apart from the frame and memset window below sp, the z_stream and the
    state, with its footprint (A_irStmt's placement) *)
Definition agd_apart (sp pv S P n : Z) : Prop :=
  0 < P /\ amem_rng P n /\ AGD_RT_HI <= P /\ (P + n <= sp - 80 - AM_STK \/ sp <= P)
  /\ (P + n <= pv \/ pv + 112 <= P) /\ (P + n <= S \/ S + 7176 <= P).

Section Stmts.
Context {rc : runConstT}.

(** [agdA]: inflateGetDictionary(strm, dictionary D, dictLength L) on a live stream; the window W, when whave <> 0,
    holds wbs (whave <= its length); D, when copied into, has whave writable bytes; L, when nonzero, is a 4-byte cell,
    addressable (shz) *)
Definition agdA : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR ->
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S D L : Z) (Q : machine_state -> Prop) (m : mem)
         (zah zfh mode whave wnext W dl : Z) (wbs jd : list byte)
         (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    agdA_geo sp lo pv S -> agdA_fp RNG sp pv S ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 80) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_leafStmt.alfA_live m pv S zah zfh mode ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 76) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 whave); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 wnext)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 W)] ->
    0 <= wnext <= whave -> whave <= Z.of_nat (length wbs) -> Z.of_nat (length wbs) <= 32768 -> 0 <= D < 2 ^ 64 -> 0 <= L < 2 ^ 64 ->
    (* the window, when it holds bytes (the code reads it only then) *)
    (0 < whave ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (length wbs) wbs] /\ agd_apart sp pv S W (Z.of_nat (length wbs))
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W (Z.of_nat (length wbs)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m W (Z.of_nat (length wbs))
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG W (Z.of_nat (length wbs)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG W (Z.of_nat (length wbs))) ->
    (* the dictionary, when the copies run *)
    (D <> 0 -> 0 < whave ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m D [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat whave) jd] /\ agd_apart sp pv S D whave
       /\ (D + whave <= W \/ W + Z.of_nat (length wbs) <= D)
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m D whave /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m D whave /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG D whave /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG D whave) ->
    (* dictLength, when nonzero *)
    (L <> 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m L [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 dl)] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m L 4 /\ L mod 4 = 0 /\ agd_apart sp pv S L 4
       /\ (0 < whave -> L + 4 <= W \/ W + Z.of_nat (length wbs) <= L) /\ (L + 4 <= D \/ D + whave <= L)
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG L 4 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of L) 1) ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 80 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, sp); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 80 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 80)); (D, D + whave); (L, L + 4)]
         m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp - 80) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_leafStmt.alfA_live m' pv S zah zfh mode ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S + 76) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 whave); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 wnext)] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 W)] ->
       (D <> 0 -> 0 < whave -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' D [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat whave) (agd_dict whave wnext wbs)]) ->
       (L <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' L [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 whave)]) ->
       Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 D) (Z_to_bv 64 L) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IGD) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
End Stmts.
