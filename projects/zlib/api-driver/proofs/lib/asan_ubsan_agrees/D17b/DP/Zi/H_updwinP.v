(*                         (1.4 dsl pilot,           s3): re-walked at zlib 1.4 (    zlib-85kb + set-18 at 1.4,
   build s14a); the 1.3.1 text is        's. Changes: labels FULL / RA_MF / EXIT +4; the window block at S + 68 with
   its padding (uw_cells14); the munch ranges; uwP_win_norm's two 4-byte stores. *)
(*         (Part D, ZI_SD_P,           ): the machine pieces of updatewindow(strm, end, copy) on the PLAIN build
   (AddrP.f_updatewindow, 86 instructions), for inflateSetDictionary's call; the twin of                 (the same pieces
   and the same statements up to the frame, the constants and the scratch registers). The plain code has no UBSan checks:
   the prologue, the window grant through strm->zalloc (dsl.c's hook), the wsize = 0 initialisation, the one or two
   memcpy calls, the window counters, the exit.
   Frame (48 bytes at sp - 48): +0 s4, +8 s3, +16 s2, +24 s1, +32 s0, +40 ra. Registers: s0 = end, s1 = copy, s2 = 1 on
   the grant path, then dist (wsize - wnext), then the return value; s3 = the state, s4 = the clipped dist. The state's
   window block at S + 68: wbits, wsize, whave, wnext (4 bytes each), window (8) (H_updwinU.uw_cells). Addresses only
   through AddrP; the image-free helpers are H_updwinU's, cited qualified. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics and lemmas *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require H_updwinU.     (* image-free helpers, qualified only *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** a branch the stepper did not decide: refute the other side by lia (a decided one leaves no [if]) *)
Local Ltac brc :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (if negb (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) then _ else ?e) ?fc ?rv ?m ?ro) =>
      change (evt segs Q (MS R F e fc rv m ro))
  end.
(** a branch whose condition is CLOSED: evaluate it *)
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

Definition P_UW : Z := AddrP.f_updatewindow.
Definition P_UW_RA_ZA : Z := (addr! (AddrP.f_updatewindow + 0x50)).    (** ra of [jalr zalloc] *)
Definition P_UW_WIN : Z := (addr! (AddrP.f_updatewindow + 0x58)).      (** the window is set: a0 = window *)
Definition P_UW_PART : Z := (addr! (AddrP.f_updatewindow + 0x64)).     (** copy < wsize: dist = wsize - wnext *)
Definition P_UW_RA_M1 : Z := (addr! (AddrP.f_updatewindow + 0x94)).    (** ra of the first partial memcpy *)
Definition P_UW_RA_M2 : Z := (addr! (AddrP.f_updatewindow + 0xb0)).    (** ra of the second partial memcpy *)
(*                    read off THIS driver's 1.4 plain image (               P updatewindow): FULL + 0xe0, the full
   memcpy's `jal` at + 0xec, the exit + 0x100 (the 1.4 pilot's build s14a had each 4 bytes later); the window block is
   at S + 68 .. S + 96 (wbits 68, wsize 72, whave 76, wnext 80, padding 84, window 88) *)
Definition P_UW_FULL : Z := (addr! (AddrP.f_updatewindow + 0xe0)).     (** copy >= wsize: the full copy *)
Definition P_UW_RA_MF : Z := (addr! (AddrP.f_updatewindow + 0xf0)).    (** ra of the full memcpy *)
Definition P_UW_EXIT : Z := (addr! (AddrP.f_updatewindow + 0x100)).     (** a0 = s2; epilogue; ret *)
Definition P_ZALLOC_HOOK : Z := AddrP.f_fa_zalloc_hook.
Definition P_MEMCPY_UW : Z := AddrP.f_memcpy.

(** zlib 1.4 (            , 1.4 dsl pilot): the state's window block (S + 68 .. S + 96): wbits, wsize, whave, wnext
    (4 bytes each), 4 bytes of padding, window (8) *)
Definition uw_cells14 (wbits wsize whave wnext : Z) (pad : list byte) (win : Z) : list cell :=
  [C4 (Z_to_bv 64 wbits); C4 (Z_to_bv 64 wsize); C4 (Z_to_bv 64 whave); C4 (Z_to_bv 64 wnext); CB 4 pad;
   C8 (Z_to_bv 64 win)].

(** the same bytes, cut into other cells (H_updwinU's, on the plain image) *)
Lemma rw_cells_reshapeP : forall m A cs1 cs2, rw_cells psegs m A cs1 -> cells_bytes cs2 = cells_bytes cs1 ->
  cells_size cs2 = cells_size cs1 -> cells_wf cs2 -> rw_cells psegs m A cs2.
Proof.
  intros m A cs1 cs2 [[W1 B1] WR] EB ES W2. split; [split; [exact W2| rewrite EB; exact B1]| rewrite ES; exact WR].
Qed.

Section UpdWinP.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z).
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis PV : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64.
  Hypothesis SS : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2^47.
  (** the z_stream and the state lie apart from updatewindow's frame (the state is a heap block below the stack) *)
  Hypothesis PVA : pv + 112 <= lo \/ sp <= pv.
  Hypothesis SA : S + 7176 <= lo.

  (** the frame *)
  Definition uw_frameP (m : word -> option byte) (x1 x8 x9 x18 x19 x20 : word) : Prop :=
    rw_cells psegs m (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

  (** [uwP_enter0]: the prologue, window = NULL: zalloc(opaque, 1 << wbits, 1) through strm->zalloc *)
  Lemma uwP_enter0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (pad : list byte) (e copy wbits wsize whave wnext : Z) (opq : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegs m lo sp -> mem_inv psegs m ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 P_ZALLOC_HOOK)] ->
    rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    rw_cells psegs m (S + 68) (uw_cells14 wbits wsize whave wnext pad 0) ->
    0 <= wbits < 31 -> 0 <= opq < 2^64 -> 0 <= e < 2^64 -> 0 <= copy < 2^64 ->
    (forall m' : word -> option byte,
       munch [(sp - 48, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp + -48) ->
       uw_frameP m' x1 x8 x9 x18 x19 x20 ->
       rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m' (pv + 64) [C8 (Z_to_bv 64 P_ZALLOC_HOOK)] ->
       rw_cells psegs m' (pv + 80) [C8 (Z_to_bv 64 opq)] ->
       rw_cells psegs m' (S + 68) (uw_cells14 wbits wsize whave wnext pad 0) ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 P_UW_RA_ZA) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 e) (Z_to_bv 64 copy)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (2 ^ wbits)) (Z_to_bv 64 1) (Z_to_bv 64 P_ZALLOC_HOOK) x14 x15 x16 x17
                  (Z_to_bv 64 1) (Z_to_bv 64 S) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_ZALLOC_HOOK) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 e) (Z_to_bv 64 copy) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_UW) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros ST MI ZS ZA ZO WC WB OP EB CB K.
    unfold P_UW, P_UW_RA_ZA, P_ZALLOC_HOOK, uw_frameP, uw_cells14 in *.
    destruct PV as (PV0 & PV8 & PVH). destruct SS as (S0 & S8 & SH). pose proof PVA as PVA'. pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 48%nat ST. do 6 zstep.
    do 6 zstep. brf.
    do 5 zstep. rewrite (H_updwinU.zx32_lit wbits) by lia. rewrite (unsigned_lit wbits) by lia. rewrite (H_updwinU.shl1_swrap wbits) by lia.
    zstep. zstep. try rewrite ret_pc_even by (cbn; lia).
    lazymatch goal with H : rw_cells psegs _ (sp + -48) _ |- _ => rename H into FR end.
    eapply K; [exact MU| exact WM| assumption| exact ST| exact FR| exact ZS| exact ZA| exact ZO| exact WC].
  Qed.

  (** [uwP_enterW]: the prologue, the window already set (W <> 0): a0 = W at +0x58 *)
  Lemma uwP_enterW : forall (Q : machine_state -> Prop) (m : word -> option byte) (pad : list byte) (e copy wbits wsize whave wnext W : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegs m lo sp -> mem_inv psegs m ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] ->
    rw_cells psegs m (S + 68) (uw_cells14 wbits wsize whave wnext pad W) ->
    0 < W < 2^64 -> 0 <= e < 2^64 -> 0 <= copy < 2^64 ->
    (forall m' : word -> option byte,
       munch [(sp - 48, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp + -48) ->
       uw_frameP m' x1 x8 x9 x18 x19 x20 ->
       rw_cells psegs m' (pv + 56) [C8 (Z_to_bv 64 S)] ->
       rw_cells psegs m' (S + 68) (uw_cells14 wbits wsize whave wnext pad W) ->
       evt psegs Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 e) (Z_to_bv 64 copy)
                  (Z_to_bv 64 W) (Z_to_bv 64 e) (Z_to_bv 64 pv) x13 x14 x15 x16 x17
                  x18 (Z_to_bv 64 S) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_UW_WIN) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 e) (Z_to_bv 64 copy) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_UW) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros ST MI ZS WC WR EB CB K. unfold P_UW, P_UW_WIN, uw_frameP, uw_cells14 in *.
    destruct PV as (PV0 & PV8 & PVH). destruct SS as (S0 & S8 & SH). pose proof PVA as PVA'. pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 48%nat ST. do 6 zstep.
    do 6 zstep. brt.
    lazymatch goal with H : rw_cells psegs _ (sp + -48) _ |- _ => rename H into FR end.
    eapply K; [exact MU| exact WM| assumption| exact ST| exact FR| exact ZS| exact WC].
  Qed.

  (** [uwP_exit]: +0xfc: a0 = s2; the epilogue; ret (s5 and up are never touched) *)
  Lemma uwP_exit : forall (Q : machine_state -> Prop) (m : word -> option byte) (rv : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y8 y9 y10 y19 y20 : word),
    stk psegs m lo (sp + -48) -> mem_inv psegs m -> uw_frameP m x1 x8 x9 x18 x19 x20 ->
    (stk psegs m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 y8 y9 y10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 rv) y19 y20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_UW_EXIT) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y20. intros ST MI FR K. unfold P_UW_EXIT, uw_frameP in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    do 8 zstep. release_frame FR ST sp. zstep.
    apply evt_done. apply K. exact ST.
  Qed.

  (** [uwP_za0]: back from zalloc with NULL: state->window = NULL; return 1 *)
  Lemma uwP_za0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (pad : list byte) (e copy wbits wsize whave wnext : Z)
      (x1 x8 x9 x18 x19 x20 : word)
      (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -48) -> mem_inv psegs m -> uw_frameP m x1 x8 x9 x18 x19 x20 ->
    rw_cells psegs m (S + 68) (uw_cells14 wbits wsize whave wnext pad 0) ->
    (forall m' : word -> option byte,
       munch [(S + 88, S + 96)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 68) (uw_cells14 wbits wsize whave wnext pad 0) ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 1) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 1) (Z_to_bv 64 S) x20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_UW_RA_ZA) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y31. intros ST MI FR WC K. unfold P_UW_RA_ZA, uw_frameP, uw_cells14 in *.
    destruct SS as (S0 & S8 & SH). pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. zstep. brt.
    eapply uwP_exit; [exact ST| assumption| exact FR|]. intros ST2. apply K; assumption.
  Qed.

  (** [uwP_zaW]: back from zalloc with the grant W: state->window = W; a0 = W at +0x58 *)
  Lemma uwP_zaW : forall (Q : machine_state -> Prop) (m : word -> option byte) (pad : list byte) (e copy wbits wsize whave wnext W : Z)
      (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 < W < 2^64 ->
    rw_cells psegs m (S + 68) (uw_cells14 wbits wsize whave wnext pad 0) ->
    (forall m' : word -> option byte,
       munch [(S + 88, S + 96)] m m' -> wmono psegs m m' ->
       rw_cells psegs m' (S + 68) (uw_cells14 wbits wsize whave wnext pad W) ->
       evt psegs Q
         (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 1) (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 P_UW_WIN) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 1) (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_UW_RA_ZA) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y31. intros WR WC K. unfold P_UW_RA_ZA, P_UW_WIN, uw_cells14 in *.
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. zstep. brf.
    eapply K; assumption.
  Qed.

  (** [uwP_win_full] / [uwP_win_part]: the window in use (wsize <> 0): copy >= wsize -> +0xdc; else -> +0x64. a1 = wsize *)
  Lemma uwP_win_full : forall (Q : machine_state -> Prop) (m : word -> option byte) (pad : list byte) (e copy wbits wsize whave wnext W : Z)
      (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 < wsize < 2^31 -> wsize <= copy < 2^64 ->
    rw_cells psegs m (S + 68) (uw_cells14 wbits wsize whave wnext pad W) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) (Z_to_bv 64 wsize) y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_UW_FULL) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_UW_WIN) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y31. intros WSZ CP WC K. unfold P_UW_WIN, P_UW_FULL, uw_cells14 in *.
    destruct SS as (S0 & S8 & SH).
    zstep. rewrite (sx32_small wsize) by lia. zstep. brf. zstep. brt. exact K.
  Qed.

  Lemma uwP_win_part : forall (Q : machine_state -> Prop) (m : word -> option byte) (pad : list byte) (e copy wbits wsize whave wnext W : Z)
      (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 < wsize < 2^31 -> 0 <= copy < wsize ->
    rw_cells psegs m (S + 68) (uw_cells14 wbits wsize whave wnext pad W) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) (Z_to_bv 64 wsize) y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_UW_PART) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_UW_WIN) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y31. intros WSZ CP WC K. unfold P_UW_WIN, P_UW_PART, uw_cells14 in *.
    destruct SS as (S0 & S8 & SH).
    zstep. rewrite (sx32_small wsize) by lia. zstep. brf. zstep. brf. exact K.
  Qed.

  (** [uwP_win_norm]: the window not in use yet (wsize = 0): wsize = 1 << wbits, whave = wnext = 0 (two 4-byte stores at
      1.4: the fields are no longer 8-aligned); then copy >= wsize -> +0xe0, else -> +0x64. a1 = wsize, a2 = 1 *)
  Lemma uwP_win_norm : forall (Q : machine_state -> Prop) (m : word -> option byte) (pad : list byte) (e copy wbits whave wnext W : Z)
      (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 <= wbits < 31 -> 0 <= copy < 2^64 -> 0 <= whave < 2^32 -> 0 <= wnext < 2^32 -> mem_inv psegs m ->
    rw_cells psegs m (S + 68) (uw_cells14 wbits 0 whave wnext pad W) ->
    (forall m' : word -> option byte,
       munch [(S + 72, S + 84)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (S + 68) (uw_cells14 wbits (2 ^ wbits) 0 0 pad W) ->
       (2 ^ wbits <= copy ->
        evt psegs Q
          (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) (Z_to_bv 64 (2 ^ wbits))
                   (Z_to_bv 64 1) y13 y14 y15 y16 y17 y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
              F (Z_to_bv 64 P_UW_FULL) fc None m' (seg_rom psegs)))
       /\ (copy < 2 ^ wbits ->
        evt psegs Q
          (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) (Z_to_bv 64 (2 ^ wbits))
                   (Z_to_bv 64 1) y13 y14 y15 y16 y17 y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
              F (Z_to_bv 64 P_UW_PART) fc None m' (seg_rom psegs)))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_UW_WIN) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y31. intros WB CP WH WN MI WC K. unfold P_UW_WIN, P_UW_FULL, P_UW_PART, uw_cells14 in *.
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 72, S + 84)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. zstep. brv.
    zstep. zstep. zstep. rewrite (H_updwinU.zx32_lit wbits) by lia. rewrite (unsigned_lit wbits) by lia. rewrite (H_updwinU.shl1_swrap wbits) by lia. zstep.
    zstep. zstep.
    destruct (K _ MU WM MI WC) as [KF KP].
    assert (P2 : 1 <= 2 ^ wbits <= 2 ^ 30) by (split; [pose proof (Z.pow_pos_nonneg 2 wbits ltac:(lia) ltac:(lia)); lia| apply Z.pow_le_mono_r; lia]).
    change (2 ^ 30) with 1073741824 in P2.
    zstep. destruct (Z_lt_ge_dec copy (2 ^ wbits)) as [CL|CG].
    - brt. exact (KP CL).
    - brf. apply KF. lia.
  Qed.

  (** [uwP_full_call]: +0xdc: memcpy(window, end - wsize, wsize) *)
  Lemma uwP_full_call : forall (Q : machine_state -> Prop) (m : word -> option byte) (e copy wsize W : Z)
      (y1 y3 y4 y5 y6 y7 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 < wsize < 2^31 -> wsize < e < 2^64 -> 0 <= copy < 2^64 -> 0 < W < 2^64 ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 P_UW_RA_MF) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W)
               (Z_to_bv 64 (e - wsize)) (Z_to_bv 64 wsize) y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_MEMCPY_UW) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) (Z_to_bv 64 wsize) y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_UW_FULL) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y31. intros WSZ EW CP WR K. unfold P_UW_FULL, P_UW_RA_MF, P_MEMCPY_UW in *.
    zstep. zstep. rewrite (Z.mod_small wsize 4294967296) by lia. zstep. zstep. exact K.
  Qed.

  (** [uwP_part_call]: +0x64: dist = wsize - wnext, clipped to copy; memcpy(window + wnext, end - copy, dist') *)
  Lemma uwP_part_call : forall (Q : machine_state -> Prop) (m : word -> option byte) (pad : list byte) (e copy wbits wsize whave wnext W : Z)
      (y1 y3 y4 y5 y6 y7 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 <= wnext <= wsize -> wsize < 2^31 -> 0 <= copy < wsize -> copy < e < 2^64 -> 0 < W -> W + wsize <= 2^47 ->
    rw_cells psegs m (S + 68) (uw_cells14 wbits wsize whave wnext pad W) ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 P_UW_RA_M1) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 (W + wnext))
               (Z_to_bv 64 (e - copy)) (Z_to_bv 64 (Z.min (wsize - wnext) copy)) y13 y14 y15 y16 y17
               (Z_to_bv 64 (wsize - wnext)) (Z_to_bv 64 S) (Z_to_bv 64 (Z.min (wsize - wnext) copy)) y21
               y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_MEMCPY_UW) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) (Z_to_bv 64 wsize) y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_UW_PART) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y31. intros WN WSZ CP EC WR WH WC K. unfold P_UW_PART, P_UW_RA_M1, P_MEMCPY_UW, uw_cells14 in *.
    destruct SS as (S0 & S8 & SH).
    zstep. try rewrite (H_updwinU.zx32_lit wnext) by lia.
    zstep. try rewrite Z_to_bv_unsigned, (bv_wrap_small 64 wnext) by (unfold bv_modulus; lia).
    rewrite (H_updwinU.swrap32_small (wsize - wnext)) by lia.
    zstep. zstep.
    destruct (Z_lt_ge_dec (wsize - wnext) copy) as [DL|DG].
    - brt. rewrite (Z.min_l (wsize - wnext) copy) in K by lia.
      zstep. zstep. zstep. zstep. rewrite (Z.mod_small copy 4294967296) by lia.
      zstep. zstep. rewrite (Z.mod_small (wsize - wnext) 4294967296) by lia. zstep. exact K.
    - brf. zstep. rewrite (Z.min_r (wsize - wnext) copy) in K by lia.
      zstep. zstep. zstep. zstep. rewrite (Z.mod_small copy 4294967296) by lia.
      zstep. zstep. rewrite (Z.mod_small copy 4294967296) by lia. zstep. exact K.
  Qed.

  (** [uwP_full_ret]: back from the full memcpy: whave = wsize, wnext = 0; return 0 *)
  Lemma uwP_full_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (pad : list byte) (wbits wsize whave wnext W : Z)
      (x1 x8 x9 x18 x19 x20 : word)
      (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (e copy : Z),
    stk psegs m lo (sp + -48) -> mem_inv psegs m -> uw_frameP m x1 x8 x9 x18 x19 x20 ->
    rw_cells psegs m (S + 68) (uw_cells14 wbits wsize whave wnext pad W) -> 0 <= wsize < 2^31 ->
    (forall m' : word -> option byte,
       munch [(S + 76, S + 84)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 68) (uw_cells14 wbits wsize wsize 0 pad W) ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) y10 y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 P_UW_RA_MF)) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until copy. intros ST MI FR WC WSZ K. unfold P_UW_RA_MF, uw_frameP, uw_cells14 in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH). pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(S + 76, S + 84)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. zstep. rewrite (sx32_small wsize) by lia. zstep. zstep.
    eapply uwP_exit; [exact ST| assumption| exact FR|]. intros ST2. apply K; assumption.
  Qed.

  (** [uwP_m2_ret]: back from the second partial memcpy: whave = wsize, wnext = copy'; return 0 *)
  Lemma uwP_m2_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (pad : list byte) (wbits wsize whave wnext W c2 : Z)
      (x1 x8 x9 x18 x19 x20 : word)
      (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (e : Z),
    stk psegs m lo (sp + -48) -> mem_inv psegs m -> uw_frameP m x1 x8 x9 x18 x19 x20 ->
    rw_cells psegs m (S + 68) (uw_cells14 wbits wsize whave wnext pad W) -> 0 <= wsize < 2^31 -> 0 <= c2 < 2^32 ->
    (forall m' : word -> option byte,
       munch [(S + 76, S + 84)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 68) (uw_cells14 wbits wsize wsize c2 pad W) ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 c2) y10 y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 P_UW_RA_M2)) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until e. intros ST MI FR WC WSZ C2 K. unfold P_UW_RA_M2, uw_frameP, uw_cells14 in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH). pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(S + 76, S + 84)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. zstep. rewrite (sx32_small wsize) by lia. zstep. zstep. zstep.
    eapply uwP_exit; [exact ST| assumption| exact FR|]. intros ST2. apply K; assumption.
  Qed.

  (** [uwP_m1_done]: back from the first partial memcpy when it copied everything (dist >= copy, so d = copy):
      wnext += d (0 when it reaches wsize), whave += d when below wsize; return 0 *)
  Lemma uwP_m1_done : forall (Q : machine_state -> Prop) (m : word -> option byte) (pad : list byte) (wbits wsize whave wnext W copy : Z)
      (x1 x8 x9 x18 x19 x20 : word)
      (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (e : Z),
    stk psegs m lo (sp + -48) -> mem_inv psegs m -> uw_frameP m x1 x8 x9 x18 x19 x20 ->
    rw_cells psegs m (S + 68) (uw_cells14 wbits wsize whave wnext pad W) ->
    0 <= wnext <= wsize -> 0 <= whave <= wsize -> wsize < 2^31 -> 0 <= copy <= wsize - wnext ->
    (forall (m' : word -> option byte) (z11 z12 z13 : word),
       munch [(S + 76, S + 84)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 68) (uw_cells14 wbits wsize (if whave <? wsize then whave + copy else whave)
                                            (if wnext + copy =? wsize then 0 else wnext + copy) pad W) ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 y14 y15 y16 y17
                 x18 x19 x20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (wsize - wnext)) (Z_to_bv 64 S) (Z_to_bv 64 copy) y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 P_UW_RA_M1)) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until e. intros ST MI FR WC WN WH WSZ CP K. unfold P_UW_RA_M1, uw_frameP, uw_cells14 in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH). pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(S + 76, S + 84)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    zstep. brt. zstep. rewrite (sx32_small wnext) by lia. zstep. rewrite (sx32_small wsize) by lia.
    zstep. rewrite (sx32_small whave) by lia. zstep.
    rewrite (H_updwinU.swrap32_small (wnext + copy)) by lia.
    zstep. zstep. zstep. zstep.
    rewrite (H_updwinU.andmask_eq (wnext + copy) wsize) by lia.
    zstep. zstep. zstep.
    destruct (Z_lt_ge_dec whave wsize) as [HL|HG].
    - brf. zstep. zstep. zstep.
      replace (whave <? wsize) with true in K by (symmetry; apply Z.ltb_lt; lia).
      eapply uwP_exit; [exact ST| assumption| exact FR|]. intros ST2. apply K; assumption.
    - brt.
      replace (whave <? wsize) with false in K by (symmetry; apply Z.ltb_ge; lia).
      eapply uwP_exit; [exact ST| assumption| exact FR|]. intros ST2. apply K; assumption.
  Qed.

  (** [uwP_m1_more]: back from the first partial memcpy with bytes left (d = wsize - wnext < copy):
      copy' = copy - d; memcpy(window, end - copy', copy') *)
  Lemma uwP_m1_more : forall (Q : machine_state -> Prop) (m : word -> option byte) (pad : list byte) (wbits wsize whave wnext W copy e : Z)
      (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    rw_cells psegs m (S + 68) (uw_cells14 wbits wsize whave wnext pad W) ->
    0 <= wnext <= wsize -> wsize < 2^31 -> wsize - wnext < copy < 2^31 -> copy < e < 2^64 -> 0 < W < 2^64 ->
    evt psegs Q
      (MS (mkR (Z_to_bv 64 P_UW_RA_M2) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 (copy - (wsize - wnext)))
               (Z_to_bv 64 W) (Z_to_bv 64 (e - (copy - (wsize - wnext)))) (Z_to_bv 64 (copy - (wsize - wnext))) y13 y14 y15 y16 y17
               (Z_to_bv 64 (wsize - wnext)) (Z_to_bv 64 S) (Z_to_bv 64 (wsize - wnext)) y21
               y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_MEMCPY_UW) fc None m (seg_rom psegs)) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (wsize - wnext)) (Z_to_bv 64 S) (Z_to_bv 64 (wsize - wnext)) y21
               y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 P_UW_RA_M1)) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA.
    intros until y31. intros WC WN WSZ CP EC WR K. unfold P_UW_RA_M1, P_UW_RA_M2, P_MEMCPY_UW, uw_cells14 in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH).
    zstep. brf. zstep. rewrite (H_updwinU.swrap32_small (copy - (wsize - wnext))) by lia.
    zstep. zstep. zstep. rewrite (Z.mod_small (copy - (wsize - wnext)) 4294967296) by lia.
    zstep. zstep. exact K.
  Qed.
End UpdWinP.
