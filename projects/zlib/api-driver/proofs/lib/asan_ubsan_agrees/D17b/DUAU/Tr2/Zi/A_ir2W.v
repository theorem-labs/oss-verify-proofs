(*                      (              writer;                    /       ; TOP PATH: AU_A21 / AU_A23 PS_inflateInit2_A): D17b/DUAU/Tr2/Zi/A_ir2W.v =
   11-15 BOTH ROUTE (                   /       ; the statements carry inflateInit2_'s frame, which differs ASan vs AU: AddrA fz 1004 vs AddrAU fz 704): port_r4 +             + retarget_r5 +             (                  bundle) of the unreplayed Both text                                                                 md5                                  (replay guard   ; port_r4 printed no report; retarget_r5 no FIXED / REVIEW line). PER-FUNCTION DIS COMPARE AU r2 pin twin vs the 11-15 Both asan-ubsan build (                                 ): inflateInit2_ (704 bytes, 176 instructions) and inflateReset2 (812, 203) EQUAL up to addresses; every differing low half has the same target on both (the .got slot of __asan_shadow_memory_dynamic_address, zcalloc+0, zcfree+0). The Both split's inflateReset2 walk, which the Both A_i2wA imports (no AU twin existed;                   ). *)
(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_ir2W.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* pc-inflate (ASan inflate API ring,           item 2): inflateReset2's whole call when no window is freed (window
   NULL or wbits unchanged), its tail call into inflateReset included: A_ir2F.air2A_enter_ok's Kgo composed with
   A_irF.airA_ok. The case that frees the window runs the zfree hook in implMDA (A_ir2Stmt's cut) and has no
   whole-call form here.
   zlib 1.4 (                 ): over the 1.4 statements. inflateReset2 leaves wbits = reqbits (it stores both), so the
   inflateReset it jumps to frees nothing (A_irStmt.airA's first case); the post is A_irStmt.airA_cells1 at
   wrap = reqwrap = ir2_wrap w and wbits = reqbits = ir2_bits w, inflateReset's frame is 144 bytes. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_irkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_irStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_ir2Stmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_irF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_ir2F.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.

Lemma ir2_wrap_range : forall w, - 2 ^ 31 <= w < 2 ^ 31 -> 0 <= ir2_wrap w < 2 ^ 31.
Proof.
  intros w H. unfold ir2_wrap. destruct (Z.ltb_spec w 0); [lia|].
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. Z.div_mod_to_equations. lia.
Qed.

(** an accepted windowBits leaves wbits 0 or 8 .. 15 *)
Lemma ir2_bits_range : forall w, ir2_ok w -> 0 <= ir2_bits w < 2 ^ 31.
Proof. intros w [_ [H|H]]; lia. Qed.

Section Stmts.
Context {rc : runConstT}.

(** [air2A_nf]: inflateReset2(strm, w) with no window to free, entry to return: Z_STREAM_ERROR on a refused w (nothing
    written outside the frame); else Z_OK with A_irStmt.airA_cells1 at wrap = reqwrap = ir2_wrap w and wbits = reqbits =
    ir2_bits w (the window pointer kept) *)
Definition air2A_nf : Prop :=
  CalleeF6a.asan_memset_run6aF ->
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S w : Z) (Q : machine_state -> Prop) (m : mem)
         (tin tout msg zah zfh opq dt adl : Z) (mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z)
         (rqw rqb wb wsz whv wnx W : Z)
         (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    airA_geo sp lo pv S -> airA_fp RNG sp pv S ->
    stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    air2A_cells m sp pv S tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx sane back
      rqw rqb wb wsz whv wnx W ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG (pv + 40) 16 ->
    0 < zah < 2 ^ 64 -> 0 < zfh < 2 ^ 64 -> zfh mod 2 = 0 ->
    0 <= tin < 2 ^ 64 -> 0 <= tout < 2 ^ 64 -> 0 <= msg < 2 ^ 64 -> 0 <= opq < 2 ^ 64 -> 0 <= adl < 2 ^ 64 ->
    16180 <= mode <= 16211 -> - 2 ^ 31 <= w < 2 ^ 31 ->
    0 <= wb < 2 ^ 32 -> (W <> 0 -> wb < 2 ^ 31) -> 0 <= W < 2 ^ 64 ->   (*             as A_ir2Stmt.air2A_enter *)
    W = 0 \/ wb = ir2_bits w ->
    (~ ir2_ok w ->
     forall (m' : mem) (a1 a2 a3 a4 a5 a6 a7 : word),
       munch [(sp - 80, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    (ir2_ok w ->
     forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       munch [(sp - 144 - AM_STK, sp); (shadow_of (sp - 144 - AM_STK), shadow_of (sp - 144)); (pv + 16, pv + 24);
              (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104); (S + 8, S + 24); (S + 24, S + 36);
              (S + 48, S + 64); (S + 64, S + 84); (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168);
              (S + 7160, S + 7168)] m m' ->
       wmono psegs m m' ->
       mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp -> stk_shz0 psegs m' (sp - 144) AM_STK ->
       airA_cells1 m' pv S zah zfh opq adl (ir2_wrap w) (ir2_bits w) W ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_IR2) fc None m (seg_rom psegs)).

Lemma air2A_nf_ok : air2A_nf.
Proof.
  unfold air2A_nf.
  intros MSETF RNG F fc sp lo pv S w Q m tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits lc dc nx
    sane back rqw rqb wb wsz whv wnx W
    x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT CELLS WSR ZA ZF ZFE TI0 TO0 MS0 OP0 AD0 MR WR WBR WBW WWR NF KB KA.
  apply (air2A_enter_ok RNG F fc sp lo pv S w Q m tin tout msg zah zfh opq dt adl mode last wrap hd fl dm tot head hold bits
           lc dc nx sane back rqw rqb wb wsz whv wnx W
           x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           GEO FP ST MI RT CELLS ZA ZF ZFE MR WR WBR WBW WWR KB).
  2: { intros _ WN WBN. exfalso. destruct NF; contradiction. }
  intros OK _ m1 a1 a2 a3 a4 a5 a6 a7 MU1 WM1 MI1 RT1 ST1 CELLS1.
  destruct CELLS1 as (SZ01 & AC1).
  pose proof (ir2_wrap_range w WR) as WRR. pose proof (ir2_bits_range w OK) as BRR.
  apply (airA_ok MSETF RNG F fc sp lo pv S Q m1 tin tout msg zah zfh opq dt adl mode last (ir2_wrap w) hd fl dm tot head
           hold bits lc dc nx sane back (ir2_wrap w) (ir2_bits w) (ir2_bits w) wsz whv wnx W
           x1 x3 x4 x5 x6 x7 x8 x9 a1 a2 a3 a4 a5 a6 a7
           x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           GEO FP ST1 MI1 RT1 SZ01 WSR AC1
           ltac:(unfold airA_vals; repeat split; lia) (or_introl eq_refl)).
  intros m2 t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 MU2 WM2 MI2 RT2 ST2 SZ02 C2.
  apply (KA OK m2 t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6).
  - eapply munch_trans; [eapply munch_weaken; [| exact MU1] | eapply munch_weaken; [| exact MU2]];
      unfold sub_fp; intros xx Hxx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *; cbn [outside] in *;
      repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; try exact I; lia.
  - exact (wmono_trans psegs _ _ _ WM1 WM2).
  - exact MI2.
  - exact RT2.
  - exact ST2.
  - exact SZ02.
  - exact C2.
Qed.
End Stmts.
