(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* RETARGET (         ,              ,            's        rules):               's two             rows on the footprint
   line of abeA_fp (the image start -> AddrAU.img_lo, the image length -> AddrAU.img_hi - AddrAU.img_lo); A_IBE_RA keeps its
   offset: inflateBackEnd is `equal` to the 11-15 build on the AU pin (ByteCompare archive          , 49/49 instructions),
   and the AU listing has the zfree call `jalr a3` at inflateBackEnd + 0x80 (          dis/au-inflateBackEnd.dis); the
   11-15 absolute pcs in the comments are removed (symbol + offset only). *)
(* BOTH-image text Both/DUA/Zi/A_ibeStmt.v (b5 (                ), seat of             ,           ), handed in in
                      NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a statement text's twin by conversion: Require lines, judged literals, call return addresses
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* pc-inflate (ASan inflate API ring,           item 2): inflateBackEnd on the set-16 dsl ASan image (46
   instructions there), cut as inflateEnd is (A_iendStmt): machine pieces in evtF, the arm runs the zfree hook
   (A_hookStmt.zfree_hookA) in implMDA between them. The body (asanB/A-inflateBackEnd.s): strm, state and zfree
   non-NULL (each 8-byte field read through its shadow byte; no mode check), zfree(opaque, state) through `jalr`, then
   strm->state := NULL and return Z_OK (the shadow byte just read is the 0 returned). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Definition A_IBE : Z := AddrAU.f_inflateBackEnd.
Definition A_IBE_RA : Z := AddrAU.f_inflateBackEnd + 0x84.            (** the ra of zfree(opaque, state) *)

(** the frame at sp - 32: 8 unused bytes, then s1, s0 and ra *)
Definition abeA_frame (sp : Z) (m : mem) (jk : list byte) (x1 x8 x9 : word) : Prop :=
  rw_cells psegs m (sp - 32) [CB 8 jk; C8 x9; C8 x8; C8 x1].

(** where things lie: the frame on the thread stack; the z_stream apart from it *)
Definition abeA_geo (sp lo pv : Z) : Prop :=
  lo + 32 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 32
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrAU.img_hi <= pv
  /\ AddrAU.img_hi <= lo.

(** the footprint: the image, the frame, the z_stream and its shadow *)
Definition abeA_fp (RNG : footprint) (sp pv : Z) : Prop :=
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (sp - 32) 32 /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14.

Section Stmts.
Context {rc : runConstT}.

(** [abeA_enter]: the prologue and the checks: at the zfree hook's entry with a0 = opaque, a1 = S (the state),
    ra = A_IBE_RA; s0 = pv + 56, s1 = its shadow address *)
Definition abeA_enter : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (S zfh opq : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    abeA_geo sp lo pv -> abeA_fp RNG sp pv ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq)] ->
    shz0 psegs m pv 112 ->
    0 < S < 2 ^ 64 -> 0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 -> 0 <= opq < 2 ^ 64 ->
    (forall (m' : mem) (jk : list byte) (a2 a4 a5 : word),
       munch [(sp - 32, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 32) ->
       abeA_frame sp m' jk x1 x8 x9 ->
       rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m' (pv + 72) [C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq)] ->
       shz0 psegs m' pv 112 ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_IBE_RA) (Z_to_bv 64 (sp - 32)) x3 x4 x5 x6 x7 (Z_to_bv 64 (pv + 56))
                  (Z_to_bv 64 (shadow_of (pv + 56))) (Z_to_bv 64 opq) (Z_to_bv 64 S) a2 (Z_to_bv 64 zfh) a4 a5 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 zfh) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IBE) fc None m (seg_rom psegs)).

(** [abeA_zf]: back from zfree(opaque, state): strm->state := NULL; return Z_OK *)
Definition abeA_zf : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv : Z) (Q : machine_state -> Prop) (m : mem)
         (sv : Z) (jk : list byte) (x1 x8 x9 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    abeA_geo sp lo pv -> abeA_fp RNG sp pv ->
    stk psegs m lo (sp - 32) -> mem_inv psegs m -> abeA_frame sp m jk x1 x8 x9 ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 sv)] -> shz0 psegs m pv 112 ->
    (forall (m' : mem),
       munch [(pv + 56, pv + 64)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 0)] -> shz0 psegs m' pv 112 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 32)) y3 y4 y5 y6 y7 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (shadow_of (pv + 56)))
               y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_IBE_RA) fc None m (seg_rom psegs)).
End Stmts.
