(*         (Part D, ZI_RESET2_P,           ; set-16 re-cut           ); ZLIB 1.4 RE-CUT (                 ): the
   machine pieces of inflateReset2(strm, windowBits) AND of inflateReset(strm) on the 1.4 PLAIN build, the twin of
   DU/Zi/H_reset2U (whose statements these are, with the P names; the plain code has no alignment traps).
   zlib 1.4 (               P inflateReset2 / inflateReset):
   - inflateReset2 (deflate_slow+0x6f0, 68 instructions) is its own function: the stream checks, the windowBits decode, the
     range test, the window decision (+ 0x8c) and the zfree hook call (+ 0xb0), the FOUR stores wrap / reqwrap /
     reqbits / wbits (+ 0xc0), its epilogue, and a TAIL CALL `j inflateReset`. The refusal exit is + 0xf0.
     Frame (48 bytes at sp - 48): + 0 unused, + 8 s3, + 16 s2, + 24 s1, + 32 s0, + 40 ra. Registers: a0 = strm,
     s0 = the state, s1 = wrap, a1 = wbits, a4 = zfree; across the hook s2 = strm, s3 = wbits.
   - inflateReset (deflate_slow+0x56c, 97 instructions): the stream checks, `lw a3,64 ; lw a1,68 ; beq` (+ 0x70: reqbits
     against wbits), the window test and its OWN zfree hook call (+ 0x88). Then the plain build differs from the
     UBSan one: after the hook (+ 0x8c) it does wrap := reqwrap, wbits := reqbits, window := 0, wsize / whave /
     wnext := 0 itself, re-tests zalloc and joins the body's TAIL at + 0xcc; with nothing freed the body's head
     (+ 0xbc: wrap := reqwrap, wsize / whave / wnext := 0) falls into the tail without the zalloc re-test. The
     tail: the second stream check from zfree on, inflateResetKeep's stores (data_type := 0 is zlib 1.4's), ret.
     Frame (32 bytes at sp - 32): + 0 s2, + 8 s1, + 16 s0, + 24 ra. Registers: s0 = strm, s2 = the state,
     s1 = -16180 (the mode test's offset), a2 = zfree.
   Addresses only through AddrP. The image-free helpers (the decode ir2_wb, ir2_ok, mode_off, srl4_small,
   negw_small, zx32_small, ir2_frees, ir_frees, ir_body_W) are H_reset2U's, cited qualified. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics and lemmas *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require H_reset2U.   (* image-free helpers, qualified only *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac brc :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (if negb (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) then _ else ?e) ?fc ?rv ?m ?ro) =>
      change (evt segs Q (MS R F e fc rv m ro))
  end.
Local Ltac brf := first [brc | let B := fresh "B" in br_f B; try clear B | idtac].
Local Ltac brt := first [brc | let B := fresh "B" in br_t B; try clear B | idtac].

Definition P_IR2 : Z := AddrP.f_inflateReset2.
Definition P_IR2_WIN : Z := (addr! (AddrP.f_inflateReset2 + 0x8c)).     (** windowBits accepted: the window test *)
Definition P_IR2_FREE : Z := (addr! (AddrP.f_inflateReset2 + 0x9c)).    (** the zfree hook call *)
Definition P_IR2_RA_ZF : Z := (addr! (AddrP.f_inflateReset2 + 0xb4)).   (** ra of the zfree hook call *)
Definition P_IR2_SET : Z := (addr! (AddrP.f_inflateReset2 + 0xc0)).     (** the four stores, the epilogue, the tail call *)
Definition P_IR2_ERR : Z := (addr! (AddrP.f_inflateReset2 + 0xf0)).     (** the refusal: a0 := -2, the epilogue, ret *)
Definition P_IR : Z := AddrP.f_inflateReset.
Definition P_IR_WIN : Z := (addr! (AddrP.f_inflateReset + 0x70)).       (** the stream is live: reqbits against wbits *)
Definition P_IR_FREE : Z := (addr! (AddrP.f_inflateReset + 0x84)).      (** inflateReset's own zfree hook call *)
Definition P_IR_RA_ZF : Z := (addr! (AddrP.f_inflateReset + 0x8c)).     (** its ra *)
Definition P_IR_BODY : Z := (addr! (AddrP.f_inflateReset + 0xbc)).      (** wrap := reqwrap and the reset proper *)
Definition P_IR_TAIL : Z := (addr! (AddrP.f_inflateReset + 0xcc)).      (** the second stream check from zfree on *)
Definition P_ZFREE_HOOK : Z := AddrP.f_fa_zfree_hook.

(** the image-free names of the U twin, under this text's name too (a text carried from U to P changes the
    module name only) *)
Notation ir2_wb := H_reset2U.ir2_wb (only parsing).
Notation ir2_ok := H_reset2U.ir2_ok (only parsing).
Notation ir2_frees := H_reset2U.ir2_frees (only parsing).
Notation ir_frees := H_reset2U.ir_frees (only parsing).
Notation ir_body_W := H_reset2U.ir_body_W (only parsing).
Notation mode_off := H_reset2U.mode_off (only parsing).
Notation srl4_small := H_reset2U.srl4_small (only parsing).
Notation negw_small := H_reset2U.negw_small (only parsing).
Notation zx32_small := H_reset2U.zx32_small (only parsing).

Section Ir2P.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z).
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis PV : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64.
  Hypothesis SS : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2^47.
  Hypothesis PVA : pv + 112 <= lo \/ sp <= pv.
  Hypothesis SA : S + 7176 <= lo.

  (** inflateReset2's frame: the lowest 8 bytes are not a save *)
  Definition ir2_frame (m : word -> option byte) (j0 : list byte) (x1 x8 x9 x18 x19 : word) : Prop :=
    rw_cells psegs m (sp + -48) [CB 8 j0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].
  (** inflateReset's frame *)
  Definition ir_frame (m : word -> option byte) (x1 x8 x9 x18 : word) : Prop :=
    rw_cells psegs m (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1].

  (** what an entry reads: the z_stream's state / zalloc / zfree, the state's strm and mode *)
  Definition ir2_pre (m : word -> option byte) (za zf mode : Z) : Prop :=
    stk psegs m lo sp /\ mem_inv psegs m
    /\ rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] /\ rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)]
    /\ rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]
    /\ 0 < za < 2^64 /\ 0 < zf < 2^64 /\ 16180 <= mode <= 16211.

  (** what inflateReset2's entry leaves: its frame, the cells read, below sp only *)
  Definition ir2_mid (m m' : word -> option byte) (j0 : list byte) (x1 x8 x9 x18 x19 : word) (za zf mode : Z) : Prop :=
    munch [(sp - 48, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (sp + -48)
    /\ ir2_frame m' j0 x1 x8 x9 x18 x19
    /\ rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 S)] /\ rw_cells psegs m' (pv + 64) [C8 (Z_to_bv 64 za)]
    /\ rw_cells psegs m' (pv + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegs m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)].

  (** ... and inflateReset's *)
  Definition ir_mid (m m' : word -> option byte) (x1 x8 x9 x18 : word) (za zf mode : Z) : Prop :=
    munch [(sp - 32, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (sp + -32)
    /\ ir_frame m' x1 x8 x9 x18
    /\ rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 S)] /\ rw_cells psegs m' (pv + 64) [C8 (Z_to_bv 64 za)]
    /\ rw_cells psegs m' (pv + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegs m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)].

  (* inflateReset2: the frame, five saves; beqz a0 ; zalloc ; zfree (a4) ; state (s0) ; the back pointer *)
  Local Ltac ir2_prologue m ST :=
    unfold P_IR2, ir2_frame in *;
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH); pose proof PVA as PVA'; pose proof SA as SA';
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption);
    let MU := fresh "MU" in let WM := fresh "WM" in
    pose proof (munch_refl [(sp - 48, sp)] m) as MU; pose proof (wmono_refl psegs m) as WM;
    zstep; carve_frame 48%nat ST; do 5 zstep;
    zstep; brf;                    (* beqz a0 *)
    zstep; zstep; brf;             (* ld a2 = zalloc ; beqz *)
    zstep; zstep; brf;             (* ld a4 = zfree ; beqz *)
    zstep; zstep; brf;             (* ld s0 = state ; beqz *)
    zstep; zstep; brf.             (* ld a2 = state->strm ; bne a2,a0 *)

  Local Ltac ir2_fin K :=
    lazymatch goal with H : rw_cells psegs _ (sp + -48) _ |- _ =>
      eapply K; unfold ir2_mid, ir2_frame;
      repeat match goal with |- _ /\ _ => split end;
      first [exact H| assumption | match goal with |- ?G => idtac "LEFT" G end]
    end.

  (** windowBits accepted: to the window test (+ 0x8c) with s0 = the state, s1 = wrap, a1 = wbits, a4 = zfree *)
  Lemma ir2_enter_ok : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb wr w : Z) (za zf mode : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre m za zf mode -> -2^31 <= wb < 2^31 -> H_reset2U.ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
    (forall (m' : word -> option byte) (j0 : list byte) (z12 z13 : word),
       ir2_mid m m' j0 x1 x8 x9 x18 x19 za zf mode ->
       evt psegs Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 wr) (Z_to_bv 64 pv)
                  (Z_to_bv 64 w) z12 z13 (Z_to_bv 64 zf) x15 x16 x17 x18 x19
                  x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR2_WIN) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 wb) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR) WR OK WOK K.
    unfold P_IR2_WIN in *.
    ir2_prologue m ST.
    (* lw a2 = mode ; lui ; add ; addw ; li a3,31 ; bltu *)
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (H_reset2U.mode_off mode) by lia. brf.
    (* bltz a1 *)
    zstep. unfold H_reset2U.ir2_wb in OK. destruct (Z_lt_le_dec wb 0) as [WN|WP].
    - br_t BN. clear BN. rewrite (proj2 (Z.ltb_lt _ _) WN) in OK. cbv beta iota zeta in OK.
      assert (Ew : (wb <? -15) = false /\ wr = 0 /\ w = - wb) by (repeat split; congruence).
      destruct Ew as (EB & -> & ->). clear OK.
      (* li a2,-15 ; bltu ; li s1,0 ; negw a1 ; add a2,a1,-8 ; li a3,8 ; bgeu *)
      apply Z.ltb_ge in EB. zstep. zstep. br_f B1. zstep. zstep.
      rewrite (H_reset2U.negw_small wb) by lia.
      zstep. zstep. zstep. br_f B2. ir2_fin K.
    - br_f BP. clear BP. rewrite (proj2 (Z.ltb_ge _ _) WP) in OK. cbv beta iota zeta in OK.
      assert (Ew : wr = Z.shiftr wb 4 + 5 /\ w = (if wb <? 48 then Z.land wb 15 else wb)) by (split; congruence).
      destruct Ew as (-> & ->). clear OK.
      (* li a2,48 ; srlw s1,a1,4 ; bgeu a1,a2 *)
      zstep. zstep. rewrite (H_reset2U.srl4_small wb) by lia. zstep.
      destruct (Z_lt_le_dec wb 48) as [W48|W48].
      + rewrite (proj2 (Z.ltb_lt _ _) W48) in WOK, K. cbv beta iota zeta in WOK, K. br_f B1. zstep. zstep. zstep.
        assert (LN : 0 <= Z.land wb 15) by (apply Z.land_nonneg; lia).
        assert (LH : Z.land wb 15 <= 15).
        { change (Z.land wb 15) with (Z.land wb (Z.ones 4)). rewrite (Z.land_ones wb 4) by lia.
          pose proof (Z.mod_pos_bound wb (2^4) ltac:(lia)). change (2^4) with 16 in *. lia. }
        zstep. zstep. zstep.
        destruct (Z.eq_dec (Z.land wb 15) 0) as [L0|L0].
        * br_t B2. zstep. br_t B3. ir2_fin K.
        * br_f B2. ir2_fin K.
      + rewrite (proj2 (Z.ltb_ge _ _) W48) in WOK. cbv beta iota zeta in WOK. lia.
  Qed.

  (** windowBits refused: at the refusal exit (+ 0xf0) *)
  Lemma ir2_enter_bad : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb : Z) (za zf mode : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre m za zf mode -> -2^31 <= wb < 2^31 -> ~ H_reset2U.ir2_ok wb ->
    (forall (m' : word -> option byte) (j0 : list byte) (z9 z11 z12 z13 : word),
       ir2_mid m m' j0 x1 x8 x9 x18 x19 za zf mode ->
       evt psegs Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) z9 (Z_to_bv 64 pv)
                  z11 z12 z13 (Z_to_bv 64 zf) x15 x16 x17 x18 x19
                  x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR2_ERR) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 wb) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR) WR NOK K.
    unfold P_IR2_ERR in *.
    ir2_prologue m ST.
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (H_reset2U.mode_off mode) by lia. brf.
    zstep. unfold H_reset2U.ir2_ok, H_reset2U.ir2_wb in NOK. destruct (Z_lt_le_dec wb 0) as [WN|WP].
    - br_t BN. clear BN. rewrite (proj2 (Z.ltb_lt _ _) WN) in NOK.
      zstep. zstep. destruct (Z_lt_le_dec wb (-15)) as [W15|W15].
      + br_t B1. ir2_fin K.
      + br_f B1. rewrite (proj2 (Z.ltb_ge _ _) W15) in NOK. cbv beta iota zeta in NOK.
        assert (WS : 1 <= - wb <= 7).
        { destruct (Z_le_gt_dec 8 (- wb)) as [G|G]; [exfalso; apply NOK; split; [reflexivity| right; lia]| lia]. }
        zstep. zstep. rewrite (H_reset2U.negw_small wb) by lia.
        zstep. zstep. zstep. br_t B2. zstep. br_f B3. ir2_fin K.
    - br_f BP. clear BP. rewrite (proj2 (Z.ltb_ge _ _) WP) in NOK.
      zstep. zstep. rewrite (H_reset2U.srl4_small wb) by lia. zstep.
      destruct (Z_lt_le_dec wb 48) as [W48|W48].
      + rewrite (proj2 (Z.ltb_lt _ _) W48) in NOK. cbv beta iota zeta in NOK. br_f B1. zstep. zstep. zstep.
        assert (LN : 0 <= Z.land wb 15) by (apply Z.land_nonneg; lia).
        assert (LH : Z.land wb 15 <= 15).
        { change (Z.land wb 15) with (Z.land wb (Z.ones 4)). rewrite (Z.land_ones wb 4) by lia.
          pose proof (Z.mod_pos_bound wb (2^4) ltac:(lia)). change (2^4) with 16 in *. lia. }
        assert (WS : 1 <= Z.land wb 15 <= 7).
        { destruct (Z.eq_dec (Z.land wb 15) 0) as [E0|E0];
            [exfalso; apply NOK; split; [reflexivity| left; exact E0]|].
          destruct (Z_le_gt_dec 8 (Z.land wb 15)) as [G|G]; [exfalso; apply NOK; split; [reflexivity| right; lia]| lia]. }
        zstep. zstep. zstep. br_t B2. zstep. br_f B3. ir2_fin K.
      + rewrite (proj2 (Z.ltb_ge _ _) W48) in NOK. br_t B1. zstep. zstep.
        zstep. zstep. zstep. br_t B2. zstep. br_f B3. ir2_fin K.
  Qed.

  (** the refusal exit (+ 0xf0): a0 := -2 ; five loads ; add sp ; ret *)
  Lemma ir2_err_exit : forall (Q : machine_state -> Prop) (m : word -> option byte) (j0 : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y8 y9 y18 y19 : word),
    stk psegs m lo (sp + -48) -> mem_inv psegs m -> ir2_frame m j0 x1 x8 x9 x18 x19 ->
    (stk psegs m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 y8 y9 x10 x11 x12 x13 x14 x15 x16 x17
               y18 y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_IR2_ERR) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y19. intros ST MI FR K. unfold P_IR2_ERR, ir2_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    do 6 zstep. release_frame FR ST sp. zstep. zstep.
    apply evt_done. apply K. exact ST.
  Qed.

  (** inflateReset2's free decision (1.3.1's): a window is present and the size changes *)

  (** the window test (+ 0x8c .. + 0x98), a2 = the window: kept -> + 0xc0, freed -> + 0x9c *)
  Lemma ir2_win : forall (Q : machine_state -> Prop) (m : word -> option byte) (W w wbits : Z)
      (x1 x2 x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S + 68) [C4 (Z_to_bv 64 wbits)] -> rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> 0 <= w <= 15 ->
    (forall z13 : word, ~ H_reset2U.ir2_frees W w wbits ->
       evt psegs Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 W) z13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR2_SET) fc None m (seg_rom psegs))) ->
    (forall z13 : word, H_reset2U.ir2_frees W w wbits ->
       evt psegs Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 W) z13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR2_FREE) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2_WIN) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros CWB CW WR WBR WWR KK KF. unfold P_IR2_WIN in *.
    destruct SS as (S0 & S8 & SH).
    zstep. zstep. destruct (Z.eq_dec W 0) as [W0|W0].
    - br_t B0. eapply KK. intros (? & _). contradiction.
    - br_f B0. zstep. rewrite (sx32_small wbits) by lia. zstep.
      destruct (Z.eq_dec wbits w) as [EQ|NE].
      + br_t B1. eapply KK. intros (_ & ?). contradiction.
      + br_f B1. eapply KF. split; [exact W0| exact NE].
  Qed.

  (** inflateReset2's zfree hook call (+ 0x9c .. + 0xb0): a0 = opaque, a1 = the window, s2 = strm, s3 = windowBits,
      ra = + 0xb4 *)
  Lemma ir2_free_call : forall (Q : machine_state -> Prop) (m : word -> option byte) (W w opq : Z)
      (x1 x2 x3 x4 x5 x6 x7 x9 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 P_IR2_RA_ZF) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 W)
               (Z_to_bv 64 opq) (Z_to_bv 64 P_ZFREE_HOOK) x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 w) x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_ZFREE_HOOK) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 W) x13
               (Z_to_bv 64 P_ZFREE_HOOK) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2_FREE) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros COP K. unfold P_IR2_FREE, P_IR2_RA_ZF, P_ZFREE_HOOK in *.
    destruct PV as (PV0 & PV8 & PVH).
    (* ld a3 = opaque ; mv s2,a0 ; mv a0,a3 ; mv s3,a1 ; mv a1,a2 ; jalr a4 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    first [exact K| rewrite ret_pc_even by (first [reflexivity| cbn; lia| lia]); exact K
          | match goal with |- ?G => idtac "FREECALL" G end].
  Qed.

  (** back from the hook (+ 0xb4 .. + 0xbc): a1 = windowBits and a0 = strm again, state->window = 0 *)
  Lemma ir2_after_free : forall (Q : machine_state -> Prop) (m : word -> option byte) (w : Z) (W0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S + 88) [C8 W0] -> mem_inv psegs m ->
    (forall m' : word -> option byte,
       munch [(S + 88, S + 96)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S + 88) [C8 (Z_to_bv 64 0)] ->
       evt psegs Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) x12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 pv) (Z_to_bv 64 w) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR2_SET) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 pv) (Z_to_bv 64 w) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (ret_pc (Z_to_bv 64 P_IR2_RA_ZF)) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros CW MI K. unfold P_IR2_RA_ZF, P_IR2_SET in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv a1,s3 ; mv a0,s2 ; sd zero,88(s0) *)
    zstep. zstep. zstep.
    first [eapply K; eassumption | match goal with |- ?G => idtac "AFTERFREE" G end].
  Qed.

  (** the four stores (+ 0xc0 .. + 0xcc: wrap, reqwrap := s1 ; reqbits, wbits := a1), inflateReset2's epilogue, and
      the tail call: at inflateReset's entry with a0 = strm, the caller's sp, ra and saved registers *)
  Lemma ir2_set : forall (Q : machine_state -> Prop) (m : word -> option byte) (w wr : Z) (j0 : list byte)
      (v16 v20 v64 v68 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y18 y19 : word),
    stk psegs m lo (sp + -48) -> mem_inv psegs m -> ir2_frame m j0 x1 x8 x9 x18 x19 ->
    rw_cells psegs m (S + 16) [C4 v16] -> rw_cells psegs m (S + 20) [C4 v20] ->
    rw_cells psegs m (S + 64) [C4 v64] -> rw_cells psegs m (S + 68) [C4 v68] ->
    (forall (m' : word -> option byte),
       munch [(S + 16, S + 24); (S + 64, S + 72)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 16) [C4 (Z_to_bv 64 wr)] -> rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 wr)] ->
       rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 w)] -> rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 w)] ->
       evt psegs Q
         (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) x12 x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 wr) (Z_to_bv 64 pv) (Z_to_bv 64 w)
               x12 x13 x14 x15 x16 x17 y18 y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2_SET) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y19. intros ST MI FR C16 C20 C64 C68 K.
    unfold P_IR2_SET, P_IR, ir2_frame in *.
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(S + 16, S + 24); (S + 64, S + 72)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sw s1,16 ; sw s1,20 ; sw a1,64 ; sw a1,68 *)
    zstep. zstep. zstep. zstep.
    (* five loads ; add sp ; j inflateReset *)
    do 5 zstep. release_frame FR ST sp. zstep. zstep.
    first [eapply K; eassumption | match goal with |- ?G => idtac "IR2SET" G end].
  Qed.

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** inflateReset (zlib 1.4) *)

  Local Ltac ir_fin K :=
    lazymatch goal with H : rw_cells psegs _ (sp + -32) _ |- _ =>
      eapply K; unfold ir_mid, ir_frame;
      repeat match goal with |- _ /\ _ => split end;
      first [exact H| assumption | match goal with |- ?G => idtac "IRLEFT" G end]
    end.

  (** the entry: the frame, four saves, the stream checks, the mode test: to + 0x70 with s0 = strm, s2 = the state,
      s1 = -16180, a2 = zfree *)
  Lemma ir_enter : forall (Q : machine_state -> Prop) (m : word -> option byte) (za zf mode : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre m za zf mode ->
    (forall (m' : word -> option byte) (z11 z13 : word),
       ir_mid m m' x1 x8 x9 x18 za zf mode ->
       evt psegs Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (-16180)) (Z_to_bv 64 (-2))
                  z11 (Z_to_bv 64 zf) z13 x14 x15 x16 x17 (Z_to_bv 64 S) x19
                  x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR_WIN) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR) K.
    unfold P_IR, P_IR_WIN, ir_frame in *.
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH); pose proof PVA as PVA'; pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 32, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* the frame, four saves ; mv s0,a0 ; li a0,-2 ; beqz s0 *)
    zstep. carve_frame 32%nat ST. do 4 zstep.
    zstep. zstep. zstep. brf.
    (* zalloc ; zfree (a2) ; state (s2) ; ld a1 = state->strm ; beq a1,s0 (taken) *)
    zstep. zstep. brf.
    zstep. zstep. brf.
    zstep. zstep. brf.
    zstep. zstep. brt.
    (* lw a1 = mode ; lui ; add s1 ; addw ; li a3,31 ; bltu *)
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (H_reset2U.mode_off mode) by lia. brf.
    ir_fin K.
  Qed.

  (** inflateReset's free decision: the window size differs from the requested one and a window is present *)

  (** reqbits against wbits (+ 0x70 .. + 0xb8): no free -> + 0xbc with wbits := reqbits (a store only when they differ
      and there is no window); a window to free -> + 0x84 *)
  Lemma ir_win : forall (Q : machine_state -> Prop) (m : word -> option byte) (W rb wbits : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S + 64) [C4 (Z_to_bv 64 rb)] -> rw_cells psegs m (S + 68) [C4 (Z_to_bv 64 wbits)] ->
    rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> 0 <= rb < 2^31 -> mem_inv psegs m ->
    (forall (m' : word -> option byte) (z11 : word), ~ H_reset2U.ir_frees W rb wbits ->
       munch [(S + 68, S + 72)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 rb)] ->
       evt psegs Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 z11 x12 (Z_to_bv 64 rb) x14 x15 x16 x17
                  (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR_BODY) fc None m' (seg_rom psegs))) ->
    (H_reset2U.ir_frees W rb wbits ->
       evt psegs Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 W) x12 (Z_to_bv 64 rb) x14 x15 x16 x17
                  (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR_FREE) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR_WIN) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros CRB CWB CW WR WBR RBR MI KK KF. unfold P_IR_WIN, P_IR_BODY, P_IR_FREE in *.
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 68, S + 72)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* lw a3 = reqbits ; lw a1 = wbits ; beq a1,a3 *)
    zstep. rewrite (sx32_small rb) by lia. zstep. rewrite (sx32_small wbits) by lia. zstep.
    destruct (Z.eq_dec wbits rb) as [EQ|NE].
    - br_t B0. subst wbits. eapply KK; [intros (? & _); contradiction| exact MU| exact WM| exact MI| exact CWB].
    - br_f B0.
      (* ld a1 = window ; beqz a1 *)
      zstep. zstep. destruct (Z.eq_dec W 0) as [W0|W0].
      + br_t B1.
        (* + 0xb8: sw a3,68(s2) *)
        zstep.
        first [eapply KK; [intros (_ & ?); contradiction| eassumption| eassumption| eassumption| eassumption]
              | match goal with |- ?G => idtac "IRWIN" G end].
      + br_f B1. eapply KF. split; [exact NE| exact W0].
  Qed.

  (** inflateReset's zfree hook call (+ 0x84 .. + 0x88): a0 = opaque, a1 = the window, ra = + 0x8c *)
  Lemma ir_free_call : forall (Q : machine_state -> Prop) (m : word -> option byte) (W opq : Z)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 P_IR_RA_ZF) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 opq) (Z_to_bv 64 W)
               (Z_to_bv 64 P_ZFREE_HOOK) x13 x14 x15 x16 x17 (Z_to_bv 64 S) x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_ZFREE_HOOK) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 (Z_to_bv 64 W) (Z_to_bv 64 P_ZFREE_HOOK) x13 x14
               x15 x16 x17 (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR_FREE) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros COP K. unfold P_IR_FREE, P_IR_RA_ZF, P_ZFREE_HOOK in *.
    destruct PV as (PV0 & PV8 & PVH).
    (* ld a0 = opaque ; jalr a2 *)
    zstep. zstep.
    first [exact K| rewrite ret_pc_even by (first [reflexivity| cbn; lia| lia]); exact K
          | match goal with |- ?G => idtac "IRFREECALL" G end].
  Qed.

  (** back from the hook, the PLAIN build's own path (+ 0x8c .. + 0xb0): a0 := -2, wrap := reqwrap, wbits := reqbits,
      state->window := 0, wsize / whave / wnext := 0, zalloc read again and tested: to + 0xcc, the body's tail
      (the UBSan build goes back to the body's head instead) *)
  Lemma ir_after_free : forall (Q : machine_state -> Prop) (m : word -> option byte) (rb rqw za : Z)
      (W0 v16 v68 v72 v80 : word)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S + 20) [C4 (Z_to_bv 64 rqw)] -> rw_cells psegs m (S + 64) [C4 (Z_to_bv 64 rb)] ->
    rw_cells psegs m (S + 16) [C4 v16] -> rw_cells psegs m (S + 68) [C4 v68] ->
    rw_cells psegs m (S + 72) [C8 v72] -> rw_cells psegs m (S + 80) [C4 v80] ->
    rw_cells psegs m (S + 88) [C8 W0] -> rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)] ->
    0 <= rb < 2^31 -> 0 <= rqw < 2^31 -> 0 < za < 2^64 -> pv + 112 <= S \/ S + 7176 <= pv -> mem_inv psegs m ->
    (forall (m' : word -> option byte) (z11 z12 z13 : word),
       munch [(S + 88, S + 96); (S + 16, S + 20); (S + 68, S + 72); (S + 72, S + 80); (S + 80, S + 84)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S + 16) [C4 (Z_to_bv 64 rqw)] -> rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 rb)] ->
       rw_cells psegs m' (S + 72) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 80) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (S + 88) [C8 (Z_to_bv 64 0)] ->
       evt psegs Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (-2)) z11 z12 z13 x14 x15 x16 x17
                  (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR_TAIL) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (ret_pc (Z_to_bv 64 P_IR_RA_ZF)) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros C20 CRB C16 C68 C72 C80 CW ZA RBR RQR ZAR PVS MI K. unfold P_IR_RA_ZF, P_IR_TAIL in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 88, S + 96); (S + 16, S + 20); (S + 68, S + 72); (S + 72, S + 80); (S + 80, S + 84)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* li a0,-2 ; lw a1 = reqwrap ; lw a2 = reqbits ; sd zero,88(s2) ; ld a3 = zalloc ; sw a1,16(s2) ; sw a2,68(s2) ;
       sd zero,72(s2) ; sw zero,80(s2) ; bnez a3 (taken) *)
    zstep. zstep. rewrite (sx32_small rqw) by lia. zstep. rewrite (sx32_small rb) by lia.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. brt.
    first [eapply K; eassumption | match goal with |- ?G => idtac "IRAFTERFREEP" G end].
  Qed.

  (** the body's tail (+ 0xcc .. the ret): the second stream check from zfree on (it passes), inflateResetKeep's
      stores (the z_stream's data_type := 0 is zlib 1.4's), a0 := Z_OK, the epilogue, ret. The wrap cell (S + 16)
      already holds the requested wrap [rqw]; the cells of wsize / whave (S + 72) and wnext (S + 80) are carried
      as they are ([v72], [v80]: zero on both paths that reach here); [p96] the adler cell (kept when rqw = 0) *)
  Lemma ir_tail : forall (Q : machine_state -> Prop) (m : word -> option byte) (rqw zf mode : Z)
      (v8 v24 v32 v48 v56 v72 v80 v96 v104 v120 v128 v160 v7160 p16 p40 p48 p88 p96 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 : word),
    stk psegs m lo (sp + -32) -> mem_inv psegs m -> ir_frame m x1 x8 x9 x18 ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] ->
    rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] ->
    rw_cells psegs m (S + 16) [C4 (Z_to_bv 64 rqw)] ->
    rw_cells psegs m (S + 8) [C8 v8] -> rw_cells psegs m (S + 24) [C8 v24] ->
    rw_cells psegs m (S + 32) [C4 v32] -> rw_cells psegs m (S + 48) [C8 v48] -> rw_cells psegs m (S + 56) [C8 v56] ->
    rw_cells psegs m (S + 72) [C8 v72] -> rw_cells psegs m (S + 80) [C4 v80] -> rw_cells psegs m (S + 96) [C8 v96] ->
    rw_cells psegs m (S + 104) [C4 v104] -> rw_cells psegs m (S + 120) [C8 v120] ->
    rw_cells psegs m (S + 128) [C8 v128] -> rw_cells psegs m (S + 160) [C8 v160] ->
    rw_cells psegs m (S + 7160) [C8 v7160] ->
    rw_cells psegs m (pv + 16) [C8 p16] -> rw_cells psegs m (pv + 40) [C8 p40] -> rw_cells psegs m (pv + 48) [C8 p48] ->
    rw_cells psegs m (pv + 88) [C4 p88] -> rw_cells psegs m (pv + 96) [C8 p96] ->
    0 < zf < 2^64 -> 16180 <= mode <= 16211 -> 0 <= rqw < 2^31 ->
    pv + 112 <= S \/ S + 7176 <= pv ->
    (forall (m' : word -> option byte) (z11 z12 z13 z14 z15 : word),
       munch ((sp - 32, sp) :: (H_reset2U.ir_body_W pv S)) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 8) [C8 (Z_to_bv 64 16180)] -> rw_cells psegs m' (S + 16) [C4 (Z_to_bv 64 rqw)] ->
       rw_cells psegs m' (S + 24) [C8 (Z_to_bv 64 18446744069414584320)] ->
       rw_cells psegs m' (S + 32) [C4 (Z_to_bv 64 32768)] ->
       rw_cells psegs m' (S + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 56) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (S + 72) [C8 v72] -> rw_cells psegs m' (S + 80) [C4 v80] ->
       rw_cells psegs m' (S + 96) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 104) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (S + 120) [C8 (Z_to_bv 64 (S + 1384))] -> rw_cells psegs m' (S + 128) [C8 (Z_to_bv 64 (S + 1384))] ->
       rw_cells psegs m' (S + 160) [C8 (Z_to_bv 64 (S + 1384))] ->
       rw_cells psegs m' (S + 7160) [C8 (Z_to_bv 64 18446744069414584321)] ->
       rw_cells psegs m' (pv + 16) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 40) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 88) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (pv + 96) [C8 (if rqw =? 0 then p96 else Z_to_bv 64 (Z.land rqw 1))] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (-16180)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR_TAIL) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y1.
    intros ST MI FR ZS ZF CS0 C16 C8 C24 C32 C48 C56 C72 C80 C96 C104 C120 C128 C160 C7160 P16 P40 P48 P88 P96
      ZFR MR RQR PVS K.
    unfold P_IR_TAIL, H_reset2U.ir_body_W, ir_frame in *.
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 32, sp); (S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 72, S + 84);
                            (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168);
                            (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* ld a1 = zfree ; beqz ; ld a1 = state ; beqz ; ld a2 = strm ; bne *)
    zstep. zstep. brf.
    zstep. zstep. brf.
    zstep. zstep. brf.
    (* lw a2 = mode ; addw a2,s1 ; li a3,31 ; bltu *)
    zstep. rewrite (sx32_small mode) by lia. zstep.
    first [rewrite (H_reset2U.mode_off mode) by lia | match goal with |- context [bv_swrap 32 ?x] => idtac "ADDWP" x end].
    zstep. zstep. brf.
    (* sd zero,48(a1) ; sd zero 16 / 40 / 48 (s0) ; lwu a0 = wrap *)
    zstep. zstep. zstep. zstep. zstep. rewrite (H_reset2U.zx32_small rqw) by lia.
    (* lui a2,2 ; addw a2 ; add a2 = S + 7160 ; sw zero,88(s0) ; beqz a0 *)
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec rqw 0) as [W0|W0].
    - br_t B. rewrite (proj2 (Z.eqb_eq _ _) W0) in K. cbv beta iota in K.
      (* + 0x124: eighteen instructions to the epilogue (          G10 speed,     (2): in sentences of two) *)
      do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
      do 4 zstep. release_frame FR ST sp. zstep. zstep.
      apply evt_done.
      first [eapply K; eassumption | match goal with |- ?G => idtac "IRTAILP0" G end].
    - br_f B. rewrite (proj2 (Z.eqb_neq _ _) W0) in K. cbv beta iota in K.
      (* and a0,a0,1 ; sd a0,96(s0) *)
      zstep. zstep. (*           G10 speed: the eighteen steps in sentences of two *)
      do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
      do 4 zstep. release_frame FR ST sp. zstep. zstep.
      apply evt_done.
      first [eapply K; eassumption | match goal with |- ?G => idtac "IRTAILP1" G end].
  Qed.

  (** the body (+ 0xbc .. the ret), the path with nothing freed: wrap := reqwrap, wsize / whave / wnext := 0 (the plain
      build skips the zalloc re-test here), then the tail. H_reset2U.ir_body's statement.
      [rqw] is the requested wrap read at S + 20; [p96] the adler cell (kept when rqw = 0) *)
  Lemma ir_body : forall (Q : machine_state -> Prop) (m : word -> option byte) (rqw za zf mode : Z)
      (v8 v16 v24 v32 v48 v56 v72 v80 v96 v104 v120 v128 v160 v7160 p16 p40 p48 p88 p96 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 : word),
    stk psegs m lo (sp + -32) -> mem_inv psegs m -> ir_frame m x1 x8 x9 x18 ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)] ->
    rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] ->
    rw_cells psegs m (S + 20) [C4 (Z_to_bv 64 rqw)] ->
    rw_cells psegs m (S + 8) [C8 v8] -> rw_cells psegs m (S + 16) [C4 v16] -> rw_cells psegs m (S + 24) [C8 v24] ->
    rw_cells psegs m (S + 32) [C4 v32] -> rw_cells psegs m (S + 48) [C8 v48] -> rw_cells psegs m (S + 56) [C8 v56] ->
    rw_cells psegs m (S + 72) [C8 v72] -> rw_cells psegs m (S + 80) [C4 v80] -> rw_cells psegs m (S + 96) [C8 v96] ->
    rw_cells psegs m (S + 104) [C4 v104] -> rw_cells psegs m (S + 120) [C8 v120] ->
    rw_cells psegs m (S + 128) [C8 v128] -> rw_cells psegs m (S + 160) [C8 v160] ->
    rw_cells psegs m (S + 7160) [C8 v7160] ->
    rw_cells psegs m (pv + 16) [C8 p16] -> rw_cells psegs m (pv + 40) [C8 p40] -> rw_cells psegs m (pv + 48) [C8 p48] ->
    rw_cells psegs m (pv + 88) [C4 p88] -> rw_cells psegs m (pv + 96) [C8 p96] ->
    0 < za < 2^64 -> 0 < zf < 2^64 -> 16180 <= mode <= 16211 -> 0 <= rqw < 2^31 ->
    pv + 112 <= S \/ S + 7176 <= pv ->
    (forall (m' : word -> option byte) (z11 z12 z13 z14 z15 : word),
       munch ((sp - 32, sp) :: (H_reset2U.ir_body_W pv S)) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 8) [C8 (Z_to_bv 64 16180)] -> rw_cells psegs m' (S + 16) [C4 (Z_to_bv 64 rqw)] ->
       rw_cells psegs m' (S + 24) [C8 (Z_to_bv 64 18446744069414584320)] ->
       rw_cells psegs m' (S + 32) [C4 (Z_to_bv 64 32768)] ->
       rw_cells psegs m' (S + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 56) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (S + 72) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 80) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (S + 96) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (S + 104) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (S + 120) [C8 (Z_to_bv 64 (S + 1384))] -> rw_cells psegs m' (S + 128) [C8 (Z_to_bv 64 (S + 1384))] ->
       rw_cells psegs m' (S + 160) [C8 (Z_to_bv 64 (S + 1384))] ->
       rw_cells psegs m' (S + 7160) [C8 (Z_to_bv 64 18446744069414584321)] ->
       rw_cells psegs m' (pv + 16) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 40) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 88) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (pv + 96) [C8 (if rqw =? 0 then p96 else Z_to_bv 64 (Z.land rqw 1))] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (-16180)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR_BODY) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y1.
    intros ST MI FR ZS ZA ZF CS0 C20 C8 C16 C24 C32 C48 C56 C72 C80 C96 C104 C120 C128 C160 C7160 P16 P40 P48 P88 P96
      ZAR ZFR MR RQR PVS K.
    unfold P_IR_BODY, ir_frame in *.
    pose proof PV as (PV0 & PV8 & PVH). pose proof SS as (S0 & S8 & SH).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl ((sp - 32, sp) :: (H_reset2U.ir_body_W pv S)) m) as MU. unfold H_reset2U.ir_body_W in MU.
    pose proof (wmono_refl psegs m) as WM.
    (* lw a1 = reqwrap ; sw a1,16 (wrap) ; sd zero,72 ; sw zero,80 *)
    zstep. rewrite (sx32_small rqw) by lia. zstep. zstep. zstep.
    match type of MU with munch _ _ ?mm => rename mm into m1 end.
    eapply (ir_tail Q m1 rqw zf mode) with (x1 := x1) (x8 := x8) (x9 := x9) (x18 := x18)
                                              (v72 := Z_to_bv 64 0) (v80 := Z_to_bv 64 0) (p96 := p96).
    (*           G10 speed: the former [; try eassumption; try exact FR] as their own sentences (same goals, same order);
       eassumption skips the continuation goal (a forall, which no hypothesis closes: it is intro'd below), and a cell goal
       first tries the hypotheses at the same address (syntactically), then eassumption *)
    all: try (lazymatch goal with
              | |- forall _, _ => fail
              | |- rw_cells ?p ?mm ?A _ => first [match goal with H : rw_cells p mm A _ |- _ => exact H end | eassumption]
              | _ => eassumption end).
    all: try exact FR.
    intros m' z11 z12 z13 z14 z15 MU' WM' MI' ST' N8 N16 N24 N32 N48 N56 N72 N80 N96 N104 N120 N128 N160 N7160 Q16 Q40 Q48 Q88 Q96.
    apply K; first [assumption
                   | eapply munch_trans; [unfold H_reset2U.ir_body_W; exact MU| exact MU']
                   | eapply wmono_trans; [exact WM| exact WM']
                   | match goal with |- ?G => idtac "IRBODYP" G end].
  Qed.
End Ir2P.
