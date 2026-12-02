(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Zi/A_ir2Stmt.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Zi/A_ir2Stmt.v (            unreplayed edition, md5
   88c55c018a7a0f272836daebc974ae37) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_ir2Stmt.v (b5 (                ), seat of             ,           ), handed in in
                     NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5 (                ), seat of             ,           ): the both twin of                   , NOT built,
   NOT a delivery. Made by                     (rules                        ) from the ASan template: the Require
   lines of bound texts gain `.Both.`; A_IR2_RA_ZF + 0x184 -> + 0x1a0 (both listing l.112562-      ); the composite
   statement air2A_run is ADDED at the end (                          section 2, for seat b3). Every other statement
   keeps its text: the both inflateReset2 has the ASan frame and register roles (the same file, section 1).
   The comment below is the ASan template's and describes the ASan image. *)
(* pc-inflate (ASan inflate API ring,           item 2): inflateReset2 on the dsl ASan image in the footprint form,
   cut as inflateEnd is: machine pieces in evtF, the arm runs the zfree hook (A_hookStmt.zfree_hookA) in implMDA
   between them.
   zlib 1.4 (                 ; the     's        of         restated to the 1.4 code). Read off the 1.4 ASan image
   (                                ,         ..        ): the 1.3.1 instructions on the 1.4 layout, plus two stores.
   The body:
   - inflateStateCheck (as in inflateResetKeep, A_irkStmt);
   - windowBits w: w < 0 -> (w < -15: Z_STREAM_ERROR), wrap 0, w := -w; else wrap (w >> 4) + 5, and w &= 15 if w < 48;
     then w <> 0 and w not in 8 .. 15: Z_STREAM_ERROR (ir2_wrap / ir2_bits / ir2_ok below);
   - window <> NULL (S + 88) and wbits (S + 68) <> w: zfree(opaque, window) through `jalr` (ra + 0x184), window := NULL;
   - wrap (S + 16) and, NEW in 1.4, reqwrap (S + 20) := the new wrap; wbits (S + 68) and, NEW in 1.4, reqbits (S + 64)
     := the new bits; the frame popped, a tail call (`j`) into inflateReset with a0 = strm.
   [air2A_enter] runs from entry to one of three places, each its own continuation: the error return (Kbad), inflateReset's
   entry when nothing is freed (Kgo), the zfree hook's entry (KW); [air2A_zf] runs from the hook's return to
   inflateReset's entry. The go continuations state every cell A_irStmt.airA reads (A_irStmt.airA_cells with the
   requested pair equal to the pair, so inflateReset frees nothing), so airA_ok composes after them.
   The 1.3.1 statement had its own cell list (wbits at S + 56, the window at S + 72, no requested pair). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_irkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_irStmt.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.

Definition A_IR2 : Z := AddrAU.f_inflateReset2.                       (**         *)
Definition A_IR2_RA_ZF : Z := AddrAU.f_inflateReset2 + 0x1a0.         (** the ra of zfree(opaque, window) *)

(** inflateReset2's reading of windowBits (zlib inflate.c) *)
Definition ir2_wrap (w : Z) : Z := if w <? 0 then 0 else Z.shiftr w 4 + 5.
Definition ir2_bits (w : Z) : Z := if w <? 0 then - w else if w <? 48 then Z.land w 15 else w.
Definition ir2_ok (w : Z) : Prop := (w < 0 -> -15 <= w) /\ (ir2_bits w = 0 \/ 8 <= ir2_bits w <= 15).

(** the frame at sp - 80: 8 unused bytes, then s7 .. s0 and ra *)
Definition air2A_frame (sp : Z) (m : mem) (jk : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 : word) : Prop :=
  rw_cells psegs m (sp - 80) [CB 8 jk; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Section Stmts.
Context {rc : runConstT}.

(** what inflateReset2 takes and hands to inflateReset: A_irStmt.airA_cells (the z_stream and state cells inflateReset
    reads, the requested pair, wbits and the window counters, the window pointer, the shadow) and the zero shadow of
    __asan_memset's stack window below inflateReset's 144-byte frame *)
Definition air2A_cells (m : mem) (sp pv S : Z) (tin tout msg zah zfh opq dt adl : Z)
    (mode last wrap hd fl dm tot head hold bits lc dc nx sane back rqw rqb wb wsz whv wnx W : Z) : Prop :=
  stk_shz0 psegs m (sp - 144) AM_STK
  /\ airA_cells m pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
       rqw rqb wb wsz whv wnx W.

(** [air2A_enter]: entry, a0 = strm, a1 = windowBits w (sign-extended), on a live stream; to Kbad / Kgo / KW *)
Definition air2A_enter : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S w : Z) (Q : machine_state -> Prop) (m : mem)
         (tin tout msg zah zfh opq dt adl : Z) (mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z)
         (rqw rqb wb wsz whv wnx W : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    airA_geo sp lo pv S -> airA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    air2A_cells m sp pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
      rqw rqb wb wsz whv wnx W ->
    0 < zah < 2 ^ 64 -> 0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 -> 16180 <= mode <= 16211 -> - 2 ^ 31 <= w < 2 ^ 31 ->
    (*             wbits a uInt, read (lw) only with a window *)
    0 <= wb < 2 ^ 32 -> (W <> 0 -> wb < 2 ^ 31) -> 0 <= W < 2 ^ 64 ->
    (* Kbad: windowBits refused, nothing written outside the frame; return Z_STREAM_ERROR *)
    (~ ir2_ok w ->
     forall (m' : mem) (a1 a2 a3 a4 a5 a6 a7 : word),
       munch [(sp - 80, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    (* Kgo: nothing to free; wrap, reqwrap, wbits and reqbits written, at inflateReset's entry with a0 = strm *)
    (ir2_ok w -> W = 0 \/ wb = ir2_bits w ->
     forall (m' : mem) (a1 a2 a3 a4 a5 a6 a7 : word),
       munch [(sp - 80, sp); (S + 16, S + 24); (S + 64, S + 72)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rt_cellsA m' -> stk psegs m' lo sp ->
       air2A_cells m' sp pv S tin tout msg zah zfh opq dt adl mode last (ir2_wrap w) hd fl dm tot head hold bits lc dc nx
         sane back (ir2_wrap w) (ir2_bits w) (ir2_bits w) wsz whv wnx W ->
       evtF psegs RNG Q
         (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 A_IR) fc None m' (seg_rom psegs))) ->
    (* KW: the window to free; at the zfree hook's entry, a0 = opaque, a1 = W, ra = A_IR2_RA_ZF; s0 = S + 68,
       s1 = S + 88, s2 = SHB, s3 = S, s4 = the new wrap, s5 = shadow_of (S + 88), s6 = the new wbits, s7 = strm *)
    (ir2_ok w -> W <> 0 -> wb <> ir2_bits w ->
     forall (m' : mem) (jk : list byte) (a2 a3 a4 a5 a6 a7 : word),
       munch [(sp - 80, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo (sp - 80) ->
       air2A_frame sp m' jk x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
       air2A_cells m' sp pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
         rqw rqb wb wsz whv wnx W ->
       evtF psegs RNG Q
         (MS (mkR (Z_to_bv 64 A_IR2_RA_ZF) (Z_to_bv 64 (sp - 80)) x3 x4 x5 x6 x7 (Z_to_bv 64 (S + 68)) (Z_to_bv 64 (S + 88))
                  (Z_to_bv 64 opq) (Z_to_bv 64 W) a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 SHB) (Z_to_bv 64 S) (Z_to_bv 64 (ir2_wrap w)) (Z_to_bv 64 (shadow_of (S + 88)))
                  (Z_to_bv 64 (ir2_bits w)) (Z_to_bv 64 pv) x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 zfh) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IR2) fc None m (seg_rom psegs)).

(** [air2A_zf]: back from zfree(opaque, window) at A_IR2_RA_ZF: window := NULL, wrap, reqwrap, wbits and reqbits
    written, the frame popped, at inflateReset's entry with a0 = strm *)
Definition air2A_zf : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S w : Z) (Q : machine_state -> Prop) (m : mem)
         (jk : list byte) (tin tout msg zah zfh opq dt adl : Z)
         (mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z)
         (rqw rqb wb wsz whv wnx W : Z) (x1 x8 x9 x18 x19 x20 x21 x22 x23 : word)
         (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    airA_geo sp lo pv S -> airA_fp RNG sp pv S ->
    stk psegs m lo (sp - 80) -> mem_inv psegs m -> rt_cellsA m ->
    air2A_frame sp m jk x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
    air2A_cells m sp pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
      rqw rqb wb wsz whv wnx W ->
    ir2_ok w -> - 2 ^ 31 <= w < 2 ^ 31 ->
    (forall (m' : mem) (a1 a2 a3 a4 a5 a6 a7 : word),
       munch [(sp - 80, sp); (S + 16, S + 24); (S + 64, S + 72); (S + 88, S + 96)] m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       air2A_cells m' sp pv S tin tout msg zah zfh opq dt adl mode last (ir2_wrap w) hd fl dm tot head hold bits lc dc nx
         sane back (ir2_wrap w) (ir2_bits w) (ir2_bits w) wsz whv wnx 0 ->
       evtF psegs RNG Q
         (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                  x18 x19 x20 x21 x22 x23 y24 y25 y26 y27 y28 y29 y30 y31) F (Z_to_bv 64 A_IR) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR y1 (Z_to_bv 64 (sp - 80)) y3 y4 y5 y6 y7 (Z_to_bv 64 (S + 68)) (Z_to_bv 64 (S + 88))
               y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 SHB) (Z_to_bv 64 S) (Z_to_bv 64 (ir2_wrap w)) (Z_to_bv 64 (shadow_of (S + 88)))
               (Z_to_bv 64 (ir2_bits w)) (Z_to_bv 64 pv) y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 A_IR2_RA_ZF) fc None m (seg_rom psegs)).

(** [air2A_run] (NEW in the both layer; no machine step in its proof: [air2A_enter]'s go continuation, then
    A_irStmt.airA): inflateReset2(strm, w) on a live stream with nothing to free (the window pointer NULL, or wbits
    already the new bits) and w accepted, from the entry to the return: Z_OK, the cells as inflateReset leaves them
    at the pair (ir2_wrap w, ir2_bits w). The store set is the union of the two pieces'. *)
Definition air2A_run : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF ->
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S w : Z) (Q : machine_state -> Prop) (m : mem)
         (tin tout msg zah zfh opq dt adl : Z) (mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z)
         (rqw rqb wb wsz whv wnx W : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irStmt.airA_geo sp lo pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irStmt.airA_fp RNG sp pv S ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG (pv + 40) 16 ->
    air2A_cells m sp pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
      rqw rqb wb wsz whv wnx W ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irStmt.airA_vals tin tout msg zah zfh opq adl mode (ir2_wrap w) (ir2_bits w) (ir2_bits w) W ->
    zfh mod 2 = 0 -> - 2 ^ 31 <= w < 2 ^ 31 -> 0 <= wb < 2 ^ 32 -> (W <> 0 -> wb < 2 ^ 31) ->
    ir2_ok w -> (W = 0 \/ wb = ir2_bits w) ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 144 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, sp); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 144 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 144)); (pv + 16, pv + 24);
              (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 24); (S + 24, S + 36);
              (S + 48, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168);
              (S + 7160, S + 7168)] m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp - 144) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irStmt.airA_cells1 m' pv S zah zfh opq adl (ir2_wrap w) (ir2_bits w) W ->
       Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IR2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
End Stmts.
