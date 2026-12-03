(*         (Part D, ZI_RESET2,           ; set-16 re-cut           ); ZLIB 1.4 RE-CUT (                 ): the machine
   pieces of inflateReset2(strm, windowBits) AND of inflateReset(strm) on the 1.4 UBSan build.
   zlib 1.4 (               U inflateReset2 / inflateReset):
   - inflateReset2 (73 instructions) is its own function again: the stream checks, the windowBits decode (wrap, wbits),
     the range test, the window decision and the zfree hook call (+ 0xc0), the FOUR stores wrap / reqwrap / reqbits /
     wbits (+ 0xd0), its epilogue, and a TAIL CALL `j inflateReset`. The refusal exit is + 0x100.
     Frame (48 bytes at sp - 48): + 0 unused, + 8 s3, + 16 s2, + 24 s1, + 32 s0, + 40 ra. Registers: a0 = strm,
     s0 = the state, s1 = wrap, a1 = wbits, a4 = zfree; across the hook s2 = strm, s3 = wbits.
   - inflateReset (97 instructions): the stream checks, `lw a3,64 ; lw a1,68 ; beq` (reqbits against wbits), the window
     test and its OWN zfree hook call (+ 0x98), wbits := reqbits, then (+ 0xac) wrap := reqwrap, wsize / whave / wnext
     := 0, the second stream check, inflateResetKeep's stores (inlined; the z_stream's data_type := 0 is new), ret.
     Frame (32 bytes at sp - 32): + 0 s2, + 8 s1, + 16 s0, + 24 ra. Registers: s0 = strm, s2 = the state,
     s1 = -16180 (the mode test's offset), a2 = zfree until + 0xb4.
   Addresses only through AddrU. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac brc :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (if negb (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) then _ else ?e) ?fc ?rv ?m ?ro) =>
      change (evt segs Q (MS R F e fc rv m ro))
  end.
Local Ltac brv :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (if ?c then ?t else ?e) ?fc ?rv ?m ?ro) =>
      let v := eval vm_compute in c in
      lazymatch v with
      | true => change (evt segs Q (MS R F t fc rv m ro))
      | false => change (evt segs Q (MS R F e fc rv m ro))
      end
  end.
Local Ltac brf := first [brc | let B := fresh "B" in br_f B; try clear B | idtac].
Local Ltac brt := first [brc | let B := fresh "B" in br_t B; try clear B | idtac].

Definition U_IR2 : Z := AddrU.f_inflateReset2.
Definition U_IR2_WIN : Z := (addr! (AddrU.f_inflateReset2 + 0x9c)).     (** windowBits accepted: the window test *)
Definition U_IR2_FREE : Z := (addr! (AddrU.f_inflateReset2 + 0xac)).    (** the zfree hook call *)
Definition U_IR2_RA_ZF : Z := (addr! (AddrU.f_inflateReset2 + 0xc4)).   (** ra of the zfree hook call *)
Definition U_IR2_SET : Z := (addr! (AddrU.f_inflateReset2 + 0xd0)).     (** the four stores, the epilogue, the tail call *)
Definition U_IR2_ERR : Z := (addr! (AddrU.f_inflateReset2 + 0x100)).    (** the refusal: a0 := -2, the epilogue, ret *)
Definition U_IR : Z := AddrU.f_inflateReset.
Definition U_IR_WIN : Z := (addr! (AddrU.f_inflateReset + 0x80)).       (** the stream is live: reqbits against wbits *)
Definition U_IR_FREE : Z := (addr! (AddrU.f_inflateReset + 0x94)).      (** inflateReset's own zfree hook call *)
Definition U_IR_RA_ZF : Z := (addr! (AddrU.f_inflateReset + 0x9c)).     (** its ra *)
Definition U_IR_BODY : Z := (addr! (AddrU.f_inflateReset + 0xac)).      (** wrap := reqwrap and the reset proper *)
Definition U_ZFREE_HOOK : Z := AddrU.f_fa_zfree_hook.

(** the windowBits decode, as the model writes it (Inflate.inflateReset2): (bad, wrap, wbits) *)
Definition ir2_wb (wb : Z) : bool * Z * Z :=
  if wb <? 0 then (wb <? -15, 0, - wb)
  else (false, Z.shiftr wb 4 + 5, if wb <? 48 then Z.land wb 15 else wb).

(** windowBits accepted: not bad, and the window size 0 (keep the stream's) or 8 .. 15 *)
Definition ir2_ok (wb : Z) : Prop :=
  let '(bad, _, w) := ir2_wb wb in bad = false /\ (w = 0 \/ 8 <= w <= 15).

(** [addw a2, mode, -16180], as the stepper renders it (H_isdU's lemma, repeated to keep this file independent of the
    setdict files) *)
Lemma mode_off : forall x, 16180 - 2^31 <= x < 16180 + 2^31 -> bv_swrap 32 (x + 18446744073709535436) = x - 16180.
Proof.
  intros x Hx. replace (x + 18446744073709535436) with ((x - 16180) + 4294967296 * 4294967296) by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  replace (x - 16180 + 4294967296 * 4294967296 + 2147483648) with ((x - 16180 + 2147483648) + 4294967296 * 4294967296) by lia.
  rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
Qed.

(** [srlw s1, a1, 4] on a non-negative int *)
Lemma srl4_small : forall wb, 0 <= wb < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 wb) 4) = Z.shiftr wb 4.
Proof.
  intros wb H. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296. rewrite Z.mod_small by lia.
  assert (R : 0 <= Z.shiftr wb 4 < 2^27).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296.
  change (4294967296 / 2) with 2147483648. rewrite Z.mod_small by lia. lia.
Qed.

(** [negw a1, a1] on windowBits in -15 .. -1 *)
Lemma negw_small : forall wb, -15 <= wb < 0 -> bv_swrap 32 (0 - wb mod 18446744073709551616) = - wb.
Proof.
  intros wb H.
  assert (E : wb mod 18446744073709551616 = wb + 18446744073709551616).
  { rewrite <- (Z_mod_plus_full wb 1). rewrite Z.mod_small by lia. lia. }
  rewrite E. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  replace (0 - (wb + 18446744073709551616) + 2147483648) with ((- wb + 2147483648) + (-4294967296) * 4294967296) by lia.
  rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
Qed.

(** [lwu] of a C4 cell holding a non-negative value *)
Lemma zx32_small : forall e, 0 <= e < 2^32 -> zx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof. intros e He. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Section Ir2U.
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

  (* inflateReset2: the frame, five saves; beqz a0 ; align ; zalloc ; zfree (a4) ; state (s0) ; align ; the back pointer *)
  Local Ltac ir2_prologue m ST :=
    unfold U_IR2, ir2_frame in *;
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH); pose proof PVA as PVA'; pose proof SA as SA';
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption);
    let MU := fresh "MU" in let WM := fresh "WM" in
    pose proof (munch_refl [(sp - 48, sp)] m) as MU; pose proof (wmono_refl psegs m) as WM;
    zstep; carve_frame 48%nat ST; do 5 zstep;
    zstep; brf;
    zstep; rewrite (land7_mod8 pv) by lia; zstep; brf;
    zstep; zstep; brf;
    zstep; zstep; brf;
    zstep; zstep; brf;
    zstep; rewrite (land7_mod8 S) by lia; zstep; brf;
    zstep; zstep; brf.

  Local Ltac ir2_fin K :=
    lazymatch goal with H : rw_cells psegs _ (sp + -48) _ |- _ =>
      eapply K; unfold ir2_mid, ir2_frame;
      repeat match goal with |- _ /\ _ => split end;
      first [exact H| assumption | match goal with |- ?G => idtac "LEFT" G end]
    end.

  (** windowBits accepted: to the window test (+ 0x9c) with s0 = the state, s1 = wrap, a1 = wbits, a4 = zfree *)
  Lemma ir2_enter_ok : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb wr w : Z) (za zf mode : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre m za zf mode -> -2^31 <= wb < 2^31 -> ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
    (forall (m' : word -> option byte) (j0 : list byte) (z12 z13 : word),
       ir2_mid m m' j0 x1 x8 x9 x18 x19 za zf mode ->
       evt psegs Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 wr) (Z_to_bv 64 pv)
                  (Z_to_bv 64 w) z12 z13 (Z_to_bv 64 zf) x15 x16 x17 x18 x19
                  x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR2_WIN) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 wb) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR2) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR) WR OK WOK K.
    unfold U_IR2_WIN in *.
    ir2_prologue m ST.
    (* lw a2 = mode ; lui ; add ; addw ; li a3,31 ; bltu *)
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (mode_off mode) by lia. brf.
    (* bltz a1 *)
    zstep. unfold ir2_wb in OK. destruct (Z_lt_le_dec wb 0) as [WN|WP].
    - br_t BN. clear BN. rewrite (proj2 (Z.ltb_lt _ _) WN) in OK. cbv beta iota zeta in OK.
      assert (Ew : (wb <? -15) = false /\ wr = 0 /\ w = - wb) by (repeat split; congruence).
      destruct Ew as (EB & -> & ->). clear OK.
      (* li a2,-15 ; bltu ; li s1,0 ; negw a1 ; add a2,a1,-8 ; li a3,8 ; bgeu *)
      apply Z.ltb_ge in EB. zstep. zstep. br_f B1. zstep. zstep.
      rewrite (negw_small wb) by lia.
      zstep. zstep. zstep. br_f B2. ir2_fin K.
    - br_f BP. clear BP. rewrite (proj2 (Z.ltb_ge _ _) WP) in OK. cbv beta iota zeta in OK.
      assert (Ew : wr = Z.shiftr wb 4 + 5 /\ w = (if wb <? 48 then Z.land wb 15 else wb)) by (split; congruence).
      destruct Ew as (-> & ->). clear OK.
      (* li a2,48 ; srlw s1,a1,4 ; bgeu a1,a2 *)
      zstep. zstep. rewrite (srl4_small wb) by lia. zstep.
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

  (** windowBits refused: at the refusal exit (+ 0x100) *)
  Lemma ir2_enter_bad : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb : Z) (za zf mode : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre m za zf mode -> -2^31 <= wb < 2^31 -> ~ ir2_ok wb ->
    (forall (m' : word -> option byte) (j0 : list byte) (z9 z11 z12 z13 : word),
       ir2_mid m m' j0 x1 x8 x9 x18 x19 za zf mode ->
       evt psegs Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) z9 (Z_to_bv 64 pv)
                  z11 z12 z13 (Z_to_bv 64 zf) x15 x16 x17 x18 x19
                  x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR2_ERR) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 wb) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR2) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR) WR NOK K.
    unfold U_IR2_ERR in *.
    ir2_prologue m ST.
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (mode_off mode) by lia. brf.
    zstep. unfold ir2_ok, ir2_wb in NOK. destruct (Z_lt_le_dec wb 0) as [WN|WP].
    - br_t BN. clear BN. rewrite (proj2 (Z.ltb_lt _ _) WN) in NOK.
      zstep. zstep. destruct (Z_lt_le_dec wb (-15)) as [W15|W15].
      + br_t B1. ir2_fin K.
      + br_f B1. rewrite (proj2 (Z.ltb_ge _ _) W15) in NOK. cbv beta iota zeta in NOK.
        assert (WS : 1 <= - wb <= 7).
        { destruct (Z_le_gt_dec 8 (- wb)) as [G|G]; [exfalso; apply NOK; split; [reflexivity| right; lia]| lia]. }
        zstep. zstep. rewrite (negw_small wb) by lia.
        zstep. zstep. zstep. br_t B2. zstep. br_f B3. ir2_fin K.
    - br_f BP. clear BP. rewrite (proj2 (Z.ltb_ge _ _) WP) in NOK.
      zstep. zstep. rewrite (srl4_small wb) by lia. zstep.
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

  (** the refusal exit (+ 0x100): a0 := -2 ; five loads ; add sp ; ret *)
  Lemma ir2_err_exit : forall (Q : machine_state -> Prop) (m : word -> option byte) (j0 : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y8 y9 y18 y19 : word),
    stk psegs m lo (sp + -48) -> mem_inv psegs m -> ir2_frame m j0 x1 x8 x9 x18 x19 ->
    (stk psegs m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 y8 y9 x10 x11 x12 x13 x14 x15 x16 x17
               y18 y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_IR2_ERR) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y19. intros ST MI FR K. unfold U_IR2_ERR, ir2_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    do 6 zstep. release_frame FR ST sp. zstep. zstep.
    apply evt_done. apply K. exact ST.
  Qed.

  (** inflateReset2's free decision (1.3.1's): a window is present and the size changes *)
  Definition ir2_frees (W w wbits : Z) : Prop := W <> 0 /\ wbits <> w.

  (** the window test (+ 0x9c .. + 0xa8), a2 = the window: kept -> + 0xd0, freed -> + 0xac *)
  Lemma ir2_win : forall (Q : machine_state -> Prop) (m : word -> option byte) (W w wbits : Z)
      (x1 x2 x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S + 68) [C4 (Z_to_bv 64 wbits)] -> rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> 0 <= w <= 15 ->
    (forall z13 : word, ~ ir2_frees W w wbits ->
       evt psegs Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 W) z13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR2_SET) fc None m (seg_rom psegs))) ->
    (forall z13 : word, ir2_frees W w wbits ->
       evt psegs Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 W) z13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR2_FREE) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR2_WIN) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros CWB CW WR WBR WWR KK KF. unfold U_IR2_WIN in *.
    destruct SS as (S0 & S8 & SH).
    zstep. zstep. destruct (Z.eq_dec W 0) as [W0|W0].
    - br_t B0. eapply KK. intros (? & _). contradiction.
    - br_f B0. zstep. rewrite (sx32_small wbits) by lia. zstep.
      destruct (Z.eq_dec wbits w) as [EQ|NE].
      + br_t B1. eapply KK. intros (_ & ?). contradiction.
      + br_f B1. eapply KF. split; [exact W0| exact NE].
  Qed.

  (** inflateReset2's zfree hook call (+ 0xac .. + 0xc0): a0 = opaque, a1 = the window, s2 = strm, s3 = windowBits,
      ra = + 0xc4 *)
  Lemma ir2_free_call : forall (Q : machine_state -> Prop) (m : word -> option byte) (W w opq : Z)
      (x1 x2 x3 x4 x5 x6 x7 x9 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 U_IR2_RA_ZF) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 W)
               (Z_to_bv 64 opq) (Z_to_bv 64 U_ZFREE_HOOK) x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 w) x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_ZFREE_HOOK) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 W) x13
               (Z_to_bv 64 U_ZFREE_HOOK) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR2_FREE) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros COP K. unfold U_IR2_FREE, U_IR2_RA_ZF, U_ZFREE_HOOK in *.
    destruct PV as (PV0 & PV8 & PVH).
    (* ld a3 = opaque ; mv s2,a0 ; mv a0,a3 ; mv s3,a1 ; mv a1,a2 ; jalr a4 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    first [exact K| rewrite ret_pc_even by (first [reflexivity| cbn; lia| lia]); exact K
          | match goal with |- ?G => idtac "FREECALL" G end].
  Qed.

  (** back from the hook (+ 0xc4 .. + 0xcc): a1 = windowBits and a0 = strm again, state->window = 0 *)
  Lemma ir2_after_free : forall (Q : machine_state -> Prop) (m : word -> option byte) (w : Z) (W0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S + 88) [C8 W0] -> mem_inv psegs m ->
    (forall m' : word -> option byte,
       munch [(S + 88, S + 96)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S + 88) [C8 (Z_to_bv 64 0)] ->
       evt psegs Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) x12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 pv) (Z_to_bv 64 w) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR2_SET) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 pv) (Z_to_bv 64 w) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (ret_pc (Z_to_bv 64 U_IR2_RA_ZF)) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros CW MI K. unfold U_IR2_RA_ZF, U_IR2_SET in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv a1,s3 ; mv a0,s2 ; sd zero,88(s0) *)
    zstep. zstep. zstep.
    first [eapply K; eassumption | match goal with |- ?G => idtac "AFTERFREE" G end].
  Qed.

  (** the four stores (+ 0xd0 .. + 0xdc: wrap, reqwrap := s1 ; reqbits, wbits := a1), inflateReset2's epilogue, and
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
             F (Z_to_bv 64 U_IR) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 wr) (Z_to_bv 64 pv) (Z_to_bv 64 w)
               x12 x13 x14 x15 x16 x17 y18 y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR2_SET) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y19. intros ST MI FR C16 C20 C64 C68 K.
    unfold U_IR2_SET, U_IR, ir2_frame in *.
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

  (** the entry: the frame, four saves, the stream checks, the mode test: to + 0x80 with s0 = strm, s2 = the state,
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
             F (Z_to_bv 64 U_IR_WIN) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR) K.
    unfold U_IR, U_IR_WIN, ir_frame in *.
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH); pose proof PVA as PVA'; pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 32, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* the frame, four saves ; mv s0,a0 ; li a0,-2 ; beqz s0 *)
    zstep. carve_frame 32%nat ST. do 4 zstep.
    zstep. zstep. zstep. brf.
    (* align ; zalloc ; zfree (a2) ; state (s2) ; align ; ld a1 = state->strm ; beq a1,s0 (taken) *)
    zstep. rewrite (land7_mod8 pv) by lia. zstep. brf.
    zstep. zstep. brf.
    zstep. zstep. brf.
    zstep. zstep. brf.
    zstep. rewrite (land7_mod8 S) by lia. zstep. brf.
    zstep. zstep. brt.
    (* lw a1 = mode ; lui ; add s1 ; addw ; li a3,31 ; bltu *)
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (mode_off mode) by lia. brf.
    ir_fin K.
  Qed.

  (** inflateReset's free decision: the window size differs from the requested one and a window is present *)
  Definition ir_frees (W rb wbits : Z) : Prop := wbits <> rb /\ W <> 0.

  (** reqbits against wbits (+ 0x80 .. + 0xa8): no free -> + 0xac with wbits := reqbits (a store only when they differ
      and there is no window); a window to free -> + 0x94 *)
  Lemma ir_win : forall (Q : machine_state -> Prop) (m : word -> option byte) (W rb wbits : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S + 64) [C4 (Z_to_bv 64 rb)] -> rw_cells psegs m (S + 68) [C4 (Z_to_bv 64 wbits)] ->
    rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> 0 <= rb < 2^31 -> mem_inv psegs m ->
    (forall (m' : word -> option byte) (z11 : word), ~ ir_frees W rb wbits ->
       munch [(S + 68, S + 72)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 rb)] ->
       evt psegs Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 z11 x12 (Z_to_bv 64 rb) x14 x15 x16 x17
                  (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR_BODY) fc None m' (seg_rom psegs))) ->
    (ir_frees W rb wbits ->
       evt psegs Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 W) x12 (Z_to_bv 64 rb) x14 x15 x16 x17
                  (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR_FREE) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR_WIN) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros CRB CWB CW WR WBR RBR MI KK KF. unfold U_IR_WIN, U_IR_BODY, U_IR_FREE in *.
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
        (* + 0xa8: sw a3,68(s2) *)
        zstep.
        first [eapply KK; [intros (_ & ?); contradiction| eassumption| eassumption| eassumption| eassumption]
              | match goal with |- ?G => idtac "IRWIN" G end].
      + br_f B1. eapply KF. split; [exact NE| exact W0].
  Qed.

  (** inflateReset's zfree hook call (+ 0x94 .. + 0x98): a0 = opaque, a1 = the window, ra = + 0x9c *)
  Lemma ir_free_call : forall (Q : machine_state -> Prop) (m : word -> option byte) (W opq : Z)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 U_IR_RA_ZF) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 opq) (Z_to_bv 64 W)
               (Z_to_bv 64 U_ZFREE_HOOK) x13 x14 x15 x16 x17 (Z_to_bv 64 S) x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_ZFREE_HOOK) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 (Z_to_bv 64 W) (Z_to_bv 64 U_ZFREE_HOOK) x13 x14
               x15 x16 x17 (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR_FREE) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros COP K. unfold U_IR_FREE, U_IR_RA_ZF, U_ZFREE_HOOK in *.
    destruct PV as (PV0 & PV8 & PVH).
    (* ld a0 = opaque ; jalr a2 *)
    zstep. zstep.
    first [exact K| rewrite ret_pc_even by (first [reflexivity| cbn; lia| lia]); exact K
          | match goal with |- ?G => idtac "IRFREECALL" G end].
  Qed.

  (** back from the hook (+ 0x9c .. + 0xa8): a0 := -2, a3 = reqbits again, state->window := 0, wbits := reqbits *)
  Lemma ir_after_free : forall (Q : machine_state -> Prop) (m : word -> option byte) (rb : Z) (W0 v68 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegs m (S + 64) [C4 (Z_to_bv 64 rb)] -> rw_cells psegs m (S + 68) [C4 v68] ->
    rw_cells psegs m (S + 88) [C8 W0] -> 0 <= rb < 2^31 -> mem_inv psegs m ->
    (forall m' : word -> option byte,
       munch [(S + 68, S + 72); (S + 88, S + 96)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 rb)] -> rw_cells psegs m' (S + 88) [C8 (Z_to_bv 64 0)] ->
       evt psegs Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) x11 x12 (Z_to_bv 64 rb) x14 x15 x16 x17
                  (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR_BODY) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (ret_pc (Z_to_bv 64 U_IR_RA_ZF)) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros CRB C68 CW RBR MI K. unfold U_IR_RA_ZF, U_IR_BODY in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 68, S + 72); (S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* li a0,-2 ; lw a3 = reqbits ; sd zero,88(s2) ; sw a3,68(s2) *)
    zstep. zstep. rewrite (sx32_small rb) by lia. zstep. zstep.
    first [eapply K; eassumption | match goal with |- ?G => idtac "IRAFTERFREE" G end].
  Qed.

  (** the ranges inflateReset's body writes: the state's scalars (NOT reqwrap at S + 20, reqbits at S + 64, wbits at
      S + 68), the z_stream's total_in, total_out / msg, data_type, adler *)
  Definition ir_body_W : list (Z * Z) :=
    [(S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108); (S + 120, S + 136);
     (S + 160, S + 168); (S + 7160, S + 7168);
     (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104)].

  (** the body (+ 0xac .. the ret): wrap := reqwrap, wsize / whave / wnext := 0, the second stream check (it passes),
      inflateResetKeep's stores (the z_stream's data_type := 0 is zlib 1.4's), a0 := Z_OK, the epilogue, ret.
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
       munch ((sp - 32, sp) :: ir_body_W) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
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
          F (Z_to_bv 64 U_IR_BODY) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y1.
    intros ST MI FR ZS ZA ZF CS0 C20 C8 C16 C24 C32 C48 C56 C72 C80 C96 C104 C120 C128 C160 C7160 P16 P40 P48 P88 P96
      ZAR ZFR MR RQR PVS K.
    unfold U_IR_BODY, ir_body_W, ir_frame in *.
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 32, sp); (S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 72, S + 84);
                            (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168);
                            (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    (* lw a1 = reqwrap ; sd zero,72 ; ld a2 = zalloc ; sw a1,16 (wrap) ; sw zero,80 ; beqz a2 *)
    zstep. rewrite (sx32_small rqw) by lia. zstep. zstep. zstep. zstep. zstep. brf.
    (* ld a1 = zfree ; beqz ; ld a1 = state ; beqz ; and ; bnez (trap) ; ld a2 = strm ; bne *)
    zstep. zstep. brf.
    zstep. zstep. brf.
    zstep. rewrite (land7_mod8 S) by lia. zstep. brf.
    zstep. zstep. brf.
    (* lw a2 = mode ; addw a2,s1 ; li a3,31 ; bltu *)
    zstep. rewrite (sx32_small mode) by lia. zstep.
    first [rewrite (mode_off mode) by lia | match goal with |- context [bv_swrap 32 ?x] => idtac "ADDW" x end].
    zstep. zstep. brf.
    (* lui a2,2 ; sd zero,48(a1) ; lwu a0 = wrap *)
    zstep. zstep. zstep. rewrite (zx32_small rqw) by lia.
    (* addw a2 ; add a2 = S + 7160 ; sd zero 16 / 40 / 48 (s0) ; sw zero,88(s0) ; beqz a0 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec rqw 0) as [W0|W0].
    - br_t B. rewrite (proj2 (Z.eqb_eq _ _) W0) in K. cbv beta iota in K.
      (* + 0x124: eighteen instructions to the epilogue *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      do 4 zstep. release_frame FR ST sp. zstep. zstep.
      apply evt_done.
      first [eapply K; eassumption | match goal with |- ?G => idtac "IRBODY0" G end].
    - br_f B. rewrite (proj2 (Z.eqb_neq _ _) W0) in K. cbv beta iota in K.
      (* and a0,a0,1 ; sd a0,96(s0) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      do 4 zstep. release_frame FR ST sp. zstep. zstep.
      apply evt_done.
      first [eapply K; eassumption | match goal with |- ?G => idtac "IRBODY1" G end].
  Qed.
End Ir2U.
