(*         (Part D, ZI_RESET2_P,           ); ZLIB 1.4 RE-CUT (                 ): the whole machine runs of
   inflateReset2 AND of inflateReset on the 1.4 PLAIN build, from H_reset2P's pieces: DU/Zi/H_ir2RunU's text (same
   statements, same names, over DPImg / AddrP), but for [ir_run_from_free], whose proof follows the plain build's
   own after-free path (H_reset2P.ir_after_free, then the body's tail H_reset2P.ir_tail).
   inflateReset (OP_INF_RESET's call, and inflateReset2's tail call): [ir_run_keep] (no window to free: wbits :=
   reqbits, the body, Z_OK), and the free path in two halves around the zfree hook: [ir_run_to_free] (the entry to the
   hook's entry) and [ir_run_from_free] (the hook's return to the ret).
   inflateReset2: [ir2_run_bad] (windowBits refused: -2, only the frame written), [ir2_run_keep] (accepted, no window
   or the window kept: the four stores, then inflateReset whole, where wbits = reqbits, so it frees nothing),
   [ir2_run_to_free] and [ir2_run_from_free] around its own zfree hook call.
   The memory facts the reset's body needs are bundled: [ir_old] (the cells it overwrites, any values; the wrap cell
   at S + 16 goes beside it, inflateReset2 writes it first) and [ir_new] (what they hold after). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require U2Kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require H_reset2U.   (* image-free helpers, through H_reset2P's abbreviations *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import H_reset2P.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*           G10 speed:      step 1 *)

#[local] Abbreviation mem := (word -> option byte).

(** an accepted windowBits gives a small wrap (0, or 5 .. 7) *)
Lemma ir2_wb_wrap : forall wb wr w, -2^31 <= wb < 2^31 -> ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
  0 <= wr <= 7.
Proof.
  intros wb wr w WR OK WOK. unfold ir2_wb in OK.
  destruct (Z_lt_le_dec wb 0) as [WN|WP].
  - rewrite (proj2 (Z.ltb_lt _ _) WN) in OK. assert (E : wr = 0) by congruence. lia.
  - rewrite (proj2 (Z.ltb_ge _ _) WP) in OK.
    assert (Ew : wr = Z.shiftr wb 4 + 5 /\ w = (if wb <? 48 then Z.land wb 15 else wb)) by (split; congruence).
    destruct Ew as (-> & ->).
    destruct (Z_lt_le_dec wb 48) as [W48|W48].
    + rewrite Z.shiftr_div_pow2 by lia. change (2^4) with 16.
      pose proof (Z.div_pos wb 16 ltac:(lia) ltac:(lia)). assert (wb / 16 < 3) by (apply Z.div_lt_upper_bound; lia). lia.
    + rewrite (proj2 (Z.ltb_ge _ _) W48) in WOK. lia.
Qed.

Lemma munch_cons1 : forall a W (m1 m2 m3 : mem), munch [a] m1 m2 -> munch W m2 m3 -> munch (a :: W) m1 m3.
Proof.
  intros [lo hi] W m1 m2 m3 M1 M2 x Hx. cbn [outside] in Hx. destruct Hx as [Ha Hw].
  rewrite (M2 x Hw). apply M1. cbn [outside]. split; [exact Ha| exact I].
Qed.

(** a munch over a smaller write set is one over a bigger *)
Lemma munch_sub : forall W W' (m m' : mem), (forall x, outside W' x -> outside W x) -> munch W m m' -> munch W' m m'.
Proof. intros W W' m m' H M x Hx. apply M. apply H. exact Hx. Qed.

Section Ir2Run.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z).
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis PV : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64.
  Hypothesis SS : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2^47.
  Hypothesis PVA : pv + 112 <= lo \/ sp <= pv.
  Hypothesis SA : S + 7176 <= lo.
  Hypothesis IMG : AddrP.img_hi <= lo.
  Hypothesis SIMG : S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S.
  Hypothesis PIMG : pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv.
  Hypothesis PVS : pv + 112 <= S \/ S + 7176 <= pv.

  (** the cells inflateReset's body overwrites (but the wrap cell at S + 16), any old values; [p96] the adler cell
      (kept when the requested wrap is 0). zlib 1.4 cells: mode + last (8), havedict + flags (24), dmax (32), total
      (48), head (56), wsize + whave (72), wnext (80), hold (96), bits (104), lencode (120), distcode (128), next (160),
      sane + back (7160); the z_stream's total_in (16), total_out (40), msg (48), data_type (88), adler (96) *)
  Definition ir_old (m : mem) (p96 : word) : Prop :=
    (exists v, rw_cells psegs m (S + 8) [C8 v])
    /\ (exists v, rw_cells psegs m (S + 24) [C8 v]) /\ (exists v, rw_cells psegs m (S + 32) [C4 v])
    /\ (exists v, rw_cells psegs m (S + 48) [C8 v]) /\ (exists v, rw_cells psegs m (S + 56) [C8 v])
    /\ (exists v, rw_cells psegs m (S + 72) [C8 v]) /\ (exists v, rw_cells psegs m (S + 80) [C4 v])
    /\ (exists v, rw_cells psegs m (S + 96) [C8 v]) /\ (exists v, rw_cells psegs m (S + 104) [C4 v])
    /\ (exists v, rw_cells psegs m (S + 120) [C8 v]) /\ (exists v, rw_cells psegs m (S + 128) [C8 v])
    /\ (exists v, rw_cells psegs m (S + 160) [C8 v]) /\ (exists v, rw_cells psegs m (S + 7160) [C8 v])
    /\ (exists v, rw_cells psegs m (pv + 16) [C8 v]) /\ (exists v, rw_cells psegs m (pv + 40) [C8 v])
    /\ (exists v, rw_cells psegs m (pv + 48) [C8 v]) /\ (exists v, rw_cells psegs m (pv + 88) [C4 v])
    /\ rw_cells psegs m (pv + 96) [C8 p96].

  (** the same cells, and the wrap cell, after the body; [rqw] the requested wrap *)
  Definition ir_new (m' : mem) (rqw : Z) (p96 : word) : Prop :=
    rw_cells psegs m' (S + 8) [C8 (Z_to_bv 64 16180)] /\ rw_cells psegs m' (S + 16) [C4 (Z_to_bv 64 rqw)]
    /\ rw_cells psegs m' (S + 24) [C8 (Z_to_bv 64 18446744069414584320)]
    /\ rw_cells psegs m' (S + 32) [C4 (Z_to_bv 64 32768)]
    /\ rw_cells psegs m' (S + 48) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m' (S + 56) [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (S + 72) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m' (S + 80) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (S + 96) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m' (S + 104) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (S + 120) [C8 (Z_to_bv 64 (S + 1384))] /\ rw_cells psegs m' (S + 128) [C8 (Z_to_bv 64 (S + 1384))]
    /\ rw_cells psegs m' (S + 160) [C8 (Z_to_bv 64 (S + 1384))]
    /\ rw_cells psegs m' (S + 7160) [C8 (Z_to_bv 64 18446744069414584321)]
    /\ rw_cells psegs m' (pv + 16) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m' (pv + 40) [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m' (pv + 88) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (pv + 96) [C8 (if rqw =? 0 then p96 else Z_to_bv 64 (Z.land rqw 1))].

  (** ir_old across any step that keeps the struct's cells outside [S + 16, S + 24), [S + 64, S + 72) and
      [S + 88, S + 96) (wrap / reqwrap, reqbits / wbits, the window pointer) and the z_stream's *)
  Lemma ir_old_transport : forall (m m' : mem) p96,
    (forall A cs, rw_cells psegs m A cs ->
       (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 16) \/ (S + 24 <= A /\ A + Z.of_nat (cells_size cs) <= S + 64)
       \/ (S + 72 <= A /\ A + Z.of_nat (cells_size cs) <= S + 88)
       \/ (S + 96 <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176)
       \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
       rw_cells psegs m' A cs) ->
    ir_old m p96 -> ir_old m' p96.
  Proof using.
    intros m m' p96 TR OLD.
    destruct OLD as ((v1 & C1) & (v2 & C2) & (v3 & C3) & (v4 & C4) & (v5 & C5) & (v6 & C6) & (v7 & C7) & (v8 & O8) & (v9 & C9)
                     & (v10 & C10) & (v11 & C11) & (v12 & C12) & (v13 & C13) & (v14 & C14) & (v15 & C15) & (v16 & C16)
                     & (v17 & C17) & C18).
    unfold ir_old. repeat match goal with |- _ /\ _ => split end.
    (*           G10 speed: the eighteen cells in eight sentences (the first six one by one, the next six, the last six),
       each range test's lia over S / pv alone (the cell facts and TR cleared) *)
    1: first [eexists; apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S;
                  first [left; lia| right; left; lia| right; right; left; lia| right; right; right; left; lia
                        | right; right; right; right; lia]]
               | apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S; right; right; right; right; lia]].
    1: first [eexists; apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S;
                  first [left; lia| right; left; lia| right; right; left; lia| right; right; right; left; lia
                        | right; right; right; right; lia]]
               | apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S; right; right; right; right; lia]].
    1: first [eexists; apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S;
                  first [left; lia| right; left; lia| right; right; left; lia| right; right; right; left; lia
                        | right; right; right; right; lia]]
               | apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S; right; right; right; right; lia]].
    1: first [eexists; apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S;
                  first [left; lia| right; left; lia| right; right; left; lia| right; right; right; left; lia
                        | right; right; right; right; lia]]
               | apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S; right; right; right; right; lia]].
    1: first [eexists; apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S;
                  first [left; lia| right; left; lia| right; right; left; lia| right; right; right; left; lia
                        | right; right; right; right; lia]]
               | apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S; right; right; right; right; lia]].
    1: first [eexists; apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S;
                  first [left; lia| right; left; lia| right; right; left; lia| right; right; right; left; lia
                        | right; right; right; right; lia]]
               | apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S; right; right; right; right; lia]].
    1-6: first [eexists; apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S;
                  first [left; lia| right; left; lia| right; right; left; lia| right; right; right; left; lia
                        | right; right; right; right; lia]]
               | apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S; right; right; right; right; lia]].
    all: first [eexists; apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S;
                  first [left; lia| right; left; lia| right; right; left; lia| right; right; right; left; lia
                        | right; right; right; right; lia]]
               | apply TR; [eassumption| cbn [cells_size csize Nat.add]; clear - S; right; right; right; right; lia]].
  Qed.

  Local Ltac msub M :=
    eapply munch_sub; [| exact M];
    let x := fresh "x" in let H := fresh "H" in
    intros x H; unfold ir_body_W in H |- *; cbn [outside] in H |- *; lia.

  (** inflateReset's body with its cells bundled *)
  Lemma ir_body_run : forall (Q : machine_state -> Prop) (m : mem) (rqw za zf mode : Z) (p96 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 : word),
    stk psegs m lo (sp + -32) -> mem_inv psegs m -> ir_frame sp m x1 x8 x9 x18 ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)] ->
    rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] ->
    rw_cells psegs m (S + 20) [C4 (Z_to_bv 64 rqw)] -> (exists v, rw_cells psegs m (S + 16) [C4 v]) -> ir_old m p96 ->
    0 < za < 2^64 -> 0 < zf < 2^64 -> 16180 <= mode <= 16211 -> 0 <= rqw < 2^31 ->
    (forall (m' : mem) (z11 z12 z13 z14 z15 : word),
       munch ((sp - 32, sp) :: ir_body_W pv S) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       ir_new m' rqw p96 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (-16180)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR_BODY) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA PVS.
    intros until y1. intros ST MI FR ZS ZA ZF HC C20 (v16 & O16) OLD ZAR ZFR MR RQR K.
    destruct OLD as ((v8 & O8) & (v24 & O24) & (v32 & O32) & (v48 & O48) & (v56 & O56) & (v72 & O72) & (v80 & O80)
                     & (v96 & O96) & (v104 & O104) & (v120 & O120) & (v128 & O128) & (v160 & O160) & (v7160 & O7160)
                     & (p16 & P16) & (p40 & P40) & (p48 & P48) & (p88 & P88) & P96).
    eapply (ir_body F fc sp lo pv S LO SPH PV SS PVA SA);
      [exact ST| exact MI| exact FR| exact ZS| exact ZA| exact ZF| exact HC| exact C20
      | exact O8| exact O16| exact O24| exact O32| exact O48| exact O56| exact O72| exact O80| exact O96| exact O104
      | exact O120| exact O128| exact O160| exact O7160| exact P16| exact P40| exact P48| exact P88| exact P96
      | exact ZAR| exact ZFR| exact MR| exact RQR| exact PVS|].
    intros m' z11 z12 z13 z14 z15 MU WM MI' ST' N8 N16 N24 N32 N48 N56 N72 N80 N96 N104 N120 N128 N160 N7160 Q16 Q40 Q48 Q88 Q96.
    apply K; [exact MU| exact WM| exact MI'| exact ST'|].
    unfold ir_new. repeat match goal with |- _ /\ _ => split end; assumption.
  Qed.

  (** inflateReset, no window to free (wbits = reqbits, or they differ and there is no window): Z_OK *)
  Lemma ir_run_keep : forall (Q : machine_state -> Prop) (m : mem) (W rb wbits rqw za zf mode : Z) (p96 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre sp lo pv S m za zf mode ->
    rw_cells psegs m (S + 20) [C4 (Z_to_bv 64 rqw)] -> rw_cells psegs m (S + 64) [C4 (Z_to_bv 64 rb)] ->
    rw_cells psegs m (S + 68) [C4 (Z_to_bv 64 wbits)] -> rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> 0 <= rb < 2^31 -> 0 <= rqw < 2^31 ->
    ~ ir_frees W rb wbits -> (exists v, rw_cells psegs m (S + 16) [C4 v]) -> ir_old m p96 ->
    (forall (m' : mem) (z11 z12 z13 z14 z15 : word),
       munch ((sp - 32, sp) :: (S + 68, S + 72) :: ir_body_W pv S) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       stk psegs m' lo sp -> rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 rb)] -> ir_new m' rqw p96 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until x31. intros PRE C20 C64 C68 C88 WRG WBR RBR RQR NF (v16 & O16) OLD K.
    pose proof PRE as (ST0 & MI0 & ZS & ZA & ZF & HC & ZAR & ZFR & MR).
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST0 as [? _]; assumption).
    eapply (ir_enter F fc sp lo pv S LO SPH PV SS PVA SA); [exact PRE|].
    intros m1 z11 z13 (MU1 & WM1 & MI1 & ST1 & FR1 & ZS1 & ZA1 & ZF1 & HC1).
    assert (TR1 : forall A cs, rw_cells psegs m A cs ->
       (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
       rw_cells psegs m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (OLD1 : ir_old m1 p96) by (eapply ir_old_transport; [intros A cs C HA; apply TR1; [exact C| lia]| exact OLD]).
    assert (C20' : rw_cells psegs m1 (S + 20) [C4 (Z_to_bv 64 rqw)]) by (apply TR1; [exact C20| cbn; left; lia]).
    assert (O16' : rw_cells psegs m1 (S + 16) [C4 v16]) by (apply TR1; [exact O16| cbn; left; lia]).
    assert (C64' : rw_cells psegs m1 (S + 64) [C4 (Z_to_bv 64 rb)]) by (apply TR1; [exact C64| cbn; left; lia]).
    assert (C68' : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)]) by (apply TR1; [exact C68| cbn; left; lia]).
    assert (C88' : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)]) by (apply TR1; [exact C88| cbn; left; lia]).
    eapply (ir_win F fc sp lo pv S LO SPH PV SS PVA SA) with (W := W) (rb := rb) (wbits := wbits);
      [exact C64'| exact C68'| exact C88'| exact WRG| exact WBR| exact RBR| exact MI1| |].
    2: { intros FR'. exfalso. exact (NF FR'). }
    intros m2 z11' _ MU2 WM2 MI2 C68n.
    assert (TR2 : forall A cs, rw_cells psegs m1 A cs ->
       (A + Z.of_nat (cells_size cs) <= S + 68 \/ S + 72 <= A) -> rw_cells psegs m2 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU2| exact WM2|]. cbn [disjoint_from]. lia. }
    assert (OLD2 : ir_old m2 p96) by (eapply ir_old_transport; [intros A cs C HA; apply TR2; [exact C| lia]| exact OLD1]).
    assert (ZS2 : rw_cells psegs m2 (pv + 56) [C8 (Z_to_bv 64 S)]) by (apply TR2; [exact ZS1| cbn; lia]).
    assert (ZA2 : rw_cells psegs m2 (pv + 64) [C8 (Z_to_bv 64 za)]) by (apply TR2; [exact ZA1| cbn; lia]).
    assert (ZF2 : rw_cells psegs m2 (pv + 72) [C8 (Z_to_bv 64 zf)]) by (apply TR2; [exact ZF1| cbn; lia]).
    assert (HC2 : rw_cells psegs m2 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]) by (apply TR2; [exact HC1| cbn; lia]).
    assert (C20n : rw_cells psegs m2 (S + 20) [C4 (Z_to_bv 64 rqw)]) by (apply TR2; [exact C20'| cbn; lia]).
    assert (O16n : rw_cells psegs m2 (S + 16) [C4 v16]) by (apply TR2; [exact O16'| cbn; lia]).
    unfold ir_frame in FR1.
    assert (FR2 : ir_frame sp m2 x1 x8 x9 x18).
    { unfold ir_frame. eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2|].
      cbn [disjoint_from cells_size csize Nat.add]. lia. }
    assert (ST2 : stk psegs m2 lo (sp + -32)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
    eapply (ir_body_run Q m2 rqw za zf mode p96);
      [exact ST2| exact MI2| exact FR2| exact ZS2| exact ZA2| exact ZF2| exact HC2| exact C20n| exists v16; exact O16n
      | exact OLD2| exact ZAR| exact ZFR| exact MR| exact RQR|].
    intros m3 a1 a2 a3 a4 a5 MU3 WM3 MI3 ST3 NEW.
    apply K; [| eapply wmono_trans; [exact WM1| eapply wmono_trans; [exact WM2| exact WM3]]| exact MI3| exact ST3| | exact NEW].
    - eapply munch_trans; [msub MU1| eapply munch_trans; [msub MU2| msub MU3]].
    - eapply rw_cells_transport; [exact C68n| exact MU3| exact WM3|].
      unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. lia.
  Qed.

  (** inflateReset, a window to free, first half: the entry to the zfree hook's entry (a0 = opaque, a1 = the window,
      ra = + 0x9c) *)
  Lemma ir_run_to_free : forall (Q : machine_state -> Prop) (m : mem) (W rb wbits za mode opq : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre sp lo pv S m za P_ZFREE_HOOK mode ->
    rw_cells psegs m (S + 64) [C4 (Z_to_bv 64 rb)] -> rw_cells psegs m (S + 68) [C4 (Z_to_bv 64 wbits)] ->
    rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> 0 <= rb < 2^31 -> ir_frees W rb wbits ->
    rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    (forall (m1 : mem) (z13 : word),
       munch [(sp - 32, sp)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 -> stk psegs m1 lo (sp + -32) ->
       ir_frame sp m1 x1 x8 x9 x18 ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 P_IR_RA_ZF) (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (-16180))
                  (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 P_ZFREE_HOOK) z13 x14 x15 x16 x17
                  (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_ZFREE_HOOK) fc None m1 (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until x31. intros PRE C64 C68 C88 WRG WBR RBR FRE COP K.
    pose proof PRE as (ST0 & MI0 & ZS & ZA & ZF & HC & ZAR & ZFR & MR).
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST0 as [? _]; assumption).
    eapply (ir_enter F fc sp lo pv S LO SPH PV SS PVA SA); [exact PRE|].
    intros m1 z11 z13 (MU1 & WM1 & MI1 & ST1 & FR1 & ZS1 & ZA1 & ZF1 & HC1).
    assert (TR1 : forall A cs, rw_cells psegs m A cs ->
       (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
       rw_cells psegs m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (C64' : rw_cells psegs m1 (S + 64) [C4 (Z_to_bv 64 rb)]) by (apply TR1; [exact C64| cbn; left; lia]).
    assert (C68' : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)]) by (apply TR1; [exact C68| cbn; left; lia]).
    assert (C88' : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)]) by (apply TR1; [exact C88| cbn; left; lia]).
    assert (COP' : rw_cells psegs m1 (pv + 80) [C8 (Z_to_bv 64 opq)]) by (apply TR1; [exact COP| cbn; right; lia]).
    eapply (ir_win F fc sp lo pv S LO SPH PV SS PVA SA) with (W := W) (rb := rb) (wbits := wbits);
      [exact C64'| exact C68'| exact C88'| exact WRG| exact WBR| exact RBR| exact MI1| |].
    { intros m2 z11' NF. exfalso. exact (NF FRE). }
    intros _.
    eapply (ir_free_call F fc sp lo pv S LO SPH PV SS PVA SA); [exact COP'|].
    apply K; assumption.
  Qed.

  (** inflateReset, a window to free, second half: from the hook's return (+ 0x8c) to the ret: state->window = 0,
      wbits := reqbits, wrap := reqwrap, wsize / whave / wnext := 0 (the plain build does them right here), the
      body's tail, Z_OK. H_ir2RunU.ir_run_from_free's statement *)
  Lemma ir_run_from_free : forall (Q : machine_state -> Prop) (m : mem) (rb rqw za zf mode : Z) (W0 v68 p96 : word)
      (x1 x8 x9 x18 : word)
      (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -32) -> mem_inv psegs m -> ir_frame sp m x1 x8 x9 x18 ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)] ->
    rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] ->
    rw_cells psegs m (S + 20) [C4 (Z_to_bv 64 rqw)] -> rw_cells psegs m (S + 64) [C4 (Z_to_bv 64 rb)] ->
    rw_cells psegs m (S + 68) [C4 v68] -> rw_cells psegs m (S + 88) [C8 W0] ->
    (exists v, rw_cells psegs m (S + 16) [C4 v]) -> ir_old m p96 ->
    0 < za < 2^64 -> 0 < zf < 2^64 -> 16180 <= mode <= 16211 -> 0 <= rb < 2^31 -> 0 <= rqw < 2^31 ->
    (forall (m' : mem) (z11 z12 z13 z14 z15 : word),
       munch ((sp - 32, sp) :: (S + 68, S + 72) :: (S + 88, S + 96) :: ir_body_W pv S) m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 rb)] -> rw_cells psegs m' (S + 88) [C8 (Z_to_bv 64 0)] ->
       ir_new m' rqw p96 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 y16 y17
                  x18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -32)) y3 y4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 (-16180)) y10 y11 y12 y13 y14 y15
               y16 y17 (Z_to_bv 64 S) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 P_IR_RA_ZF)) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until y31. intros ST MI FR ZS ZA ZF HC C20 C64 C68 C88 (v16 & O16) OLD ZAR ZFR MR RBR RQR K.
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    unfold ir_frame in FR.
    destruct OLD as ((v8 & O8) & (v24 & O24) & (v32 & O32) & (v48 & O48) & (v56 & O56) & (v72 & O72) & (v80 & O80)
                     & (v96 & O96) & (v104 & O104) & (v120 & O120) & (v128 & O128) & (v160 & O160) & (v7160 & O7160)
                     & (p16 & P16) & (p40 & P40) & (p48 & P48) & (p88 & P88) & P96).
    (* the plain build's own path after the hook: wrap := reqwrap, wbits := reqbits, window := 0, wsize / whave /
       wnext := 0, to the body's tail *)
    eapply (ir_after_free F fc sp lo pv S LO SPH PV SS PVA SA) with (rb := rb) (rqw := rqw) (za := za);
      [exact C20| exact C64| exact O16| exact C68| exact O72| exact O80| exact C88| exact ZA| exact RBR| exact RQR
      | exact ZAR| exact PVS| exact MI|].
    intros m1 z11 z12 z13 MU1 WM1 MI1 N16 C68' N72 N80 C88'.
    assert (TR1 : forall A cs, rw_cells psegs m A cs ->
       (A + Z.of_nat (cells_size cs) <= S + 16 \/ (S + 20 <= A /\ A + Z.of_nat (cells_size cs) <= S + 68) \/ S + 96 <= A) ->
       rw_cells psegs m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (ZS1 : rw_cells psegs m1 (pv + 56) [C8 (Z_to_bv 64 S)]) by (apply TR1; [exact ZS| cbn; lia]).
    assert (ZF1 : rw_cells psegs m1 (pv + 72) [C8 (Z_to_bv 64 zf)]) by (apply TR1; [exact ZF| cbn; lia]).
    assert (HC1 : rw_cells psegs m1 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]) by (apply TR1; [exact HC| cbn; lia]).
    assert (O8' : rw_cells psegs m1 (S + 8) [C8 v8]) by (apply TR1; [exact O8| cbn; lia]).
    assert (O24' : rw_cells psegs m1 (S + 24) [C8 v24]) by (apply TR1; [exact O24| cbn; lia]).
    assert (O32' : rw_cells psegs m1 (S + 32) [C4 v32]) by (apply TR1; [exact O32| cbn; lia]).
    assert (O48' : rw_cells psegs m1 (S + 48) [C8 v48]) by (apply TR1; [exact O48| cbn; lia]).
    assert (O56' : rw_cells psegs m1 (S + 56) [C8 v56]) by (apply TR1; [exact O56| cbn; lia]).
    assert (O96' : rw_cells psegs m1 (S + 96) [C8 v96]) by (apply TR1; [exact O96| cbn; lia]).
    assert (O104' : rw_cells psegs m1 (S + 104) [C4 v104]) by (apply TR1; [exact O104| cbn; lia]).
    assert (O120' : rw_cells psegs m1 (S + 120) [C8 v120]) by (apply TR1; [exact O120| cbn; lia]).
    assert (O128' : rw_cells psegs m1 (S + 128) [C8 v128]) by (apply TR1; [exact O128| cbn; lia]).
    assert (O160' : rw_cells psegs m1 (S + 160) [C8 v160]) by (apply TR1; [exact O160| cbn; lia]).
    assert (O7160' : rw_cells psegs m1 (S + 7160) [C8 v7160]) by (apply TR1; [exact O7160| cbn; lia]).
    assert (P16' : rw_cells psegs m1 (pv + 16) [C8 p16]) by (apply TR1; [exact P16| cbn; lia]).
    assert (P40' : rw_cells psegs m1 (pv + 40) [C8 p40]) by (apply TR1; [exact P40| cbn; lia]).
    assert (P48' : rw_cells psegs m1 (pv + 48) [C8 p48]) by (apply TR1; [exact P48| cbn; lia]).
    assert (P88' : rw_cells psegs m1 (pv + 88) [C4 p88]) by (apply TR1; [exact P88| cbn; lia]).
    assert (P96' : rw_cells psegs m1 (pv + 96) [C8 p96]) by (apply TR1; [exact P96| cbn; lia]).
    assert (FR1 : ir_frame sp m1 x1 x8 x9 x18).
    { unfold ir_frame. eapply rw_cells_transport; [exact FR| exact MU1| exact WM1|].
      cbn [disjoint_from cells_size csize Nat.add]. lia. }
    assert (ST1 : stk psegs m1 lo (sp + -32)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    eapply (ir_tail F fc sp lo pv S LO SPH PV SS PVA SA Q m1 rqw zf mode)
      with (x1 := x1) (x8 := x8) (x9 := x9) (x18 := x18) (v72 := Z_to_bv 64 0) (v80 := Z_to_bv 64 0) (p96 := p96);
      [exact ST1| exact MI1| exact FR1| exact ZS1| exact ZF1| exact HC1| exact N16
      | exact O8'| exact O24'| exact O32'| exact O48'| exact O56'| exact N72| exact N80| exact O96'| exact O104'
      | exact O120'| exact O128'| exact O160'| exact O7160'| exact P16'| exact P40'| exact P48'| exact P88'| exact P96'
      | exact ZFR| exact MR| exact RQR| exact PVS|].
    intros m2 a1 a2 a3 a4 a5 MU2 WM2 MI2 ST2 N8 N16' N24 N32 N48 N56 N72' N80' N96 N104 N120 N128 N160 N7160 Q16 Q40 Q48 Q88 Q96.
    apply K; [| eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| exact ST2| | |].
    - eapply munch_trans; [msub MU1| msub MU2].
    - eapply rw_cells_transport; [exact C68'| exact MU2| exact WM2|].
      unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. lia.
    - eapply rw_cells_transport; [exact C88'| exact MU2| exact WM2|].
      unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. lia.
    - unfold ir_new. repeat match goal with |- _ /\ _ => split end; assumption.
  Qed.

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** inflateReset2 *)

  (** windowBits refused: -2; only the frame was written *)
  Lemma ir2_run_bad : forall (Q : machine_state -> Prop) (m : mem) (wb za zf mode : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre sp lo pv S m za zf mode -> -2^31 <= wb < 2^31 -> ~ ir2_ok wb ->
    (forall (m' : mem) (z11 z12 z13 z14 : word),
       munch [(sp - 48, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) z11 z12 z13 z14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 wb) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until x31. intros PRE WR NOK K.
    eapply (ir2_enter_bad F fc sp lo pv S LO SPH PV SS PVA SA); [exact PRE| exact WR| exact NOK|].
    intros m' j0 z9 z11 z12 z13 (MU & WM & MI & ST & FR & _).
    eapply (ir2_err_exit F fc sp lo pv S LO SPH PV SS PVA SA); [exact ST| exact MI| exact FR|].
    intros ST'. apply K; assumption.
  Qed.

  (** the tail of inflateReset2 from its four stores (+ 0xd0) on: wrap, reqwrap := wr and reqbits, wbits := w, its
      epilogue, the tail call, and inflateReset whole (there wbits = reqbits, so nothing is freed): Z_OK.
      [Wc] is what the window pointer cell holds (never read on this path; the piece asks for the cell) *)
  Lemma ir2_tail : forall (Q : machine_state -> Prop) (m : mem) (w wr Wc za zf mode : Z) (j0 : list byte) (p96 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y18 y19 : word),
    stk psegs m lo (sp + -48) -> mem_inv psegs m -> ir2_frame sp m j0 x1 x8 x9 x18 x19 ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)] ->
    rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] ->
    (exists v, rw_cells psegs m (S + 16) [C4 v]) -> (exists v, rw_cells psegs m (S + 20) [C4 v]) ->
    (exists v, rw_cells psegs m (S + 64) [C4 v]) -> (exists v, rw_cells psegs m (S + 68) [C4 v]) ->
    rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 Wc)] -> 0 <= Wc < 2^64 -> ir_old m p96 ->
    0 < za < 2^64 -> 0 < zf < 2^64 -> 16180 <= mode <= 16211 -> 0 <= wr < 2^31 -> 0 <= w <= 15 ->
    (forall (m' : mem) (z11 z12 z13 z14 z15 : word),
       munch ((sp - 48, sp) :: (S + 16, S + 24) :: (S + 64, S + 72) :: ir_body_W pv S) m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 wr)] -> rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 w)] ->
       rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 w)] -> ir_new m' wr p96 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 wr) (Z_to_bv 64 pv) (Z_to_bv 64 w)
               x12 x13 x14 x15 x16 x17 y18 y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2_SET) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until y19.
    intros ST MI FR ZS ZA ZF HC (v16 & O16) (v20 & O20) (v64 & O64) (v68 & O68) C88 WCR OLD ZAR ZFR MR WRR WR K.
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    eapply (ir2_set F fc sp lo pv S LO SPH PV SS PVA SA) with (w := w) (wr := wr);
      [exact ST| exact MI| exact FR| exact O16| exact O20| exact O64| exact O68|].
    intros m1 MU1 WM1 MI1 ST1 N16 N20 N64 N68.
    assert (TR1 : forall A cs, rw_cells psegs m A cs ->
       (A + Z.of_nat (cells_size cs) <= S + 16 \/ (S + 24 <= A /\ A + Z.of_nat (cells_size cs) <= S + 64) \/ S + 72 <= A) ->
       rw_cells psegs m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (OLD1 : ir_old m1 p96) by (eapply ir_old_transport; [intros A cs C HA; apply TR1; [exact C| lia]| exact OLD]).
    assert (ZS1 : rw_cells psegs m1 (pv + 56) [C8 (Z_to_bv 64 S)]) by (apply TR1; [exact ZS| cbn; lia]).
    assert (ZA1 : rw_cells psegs m1 (pv + 64) [C8 (Z_to_bv 64 za)]) by (apply TR1; [exact ZA| cbn; lia]).
    assert (ZF1 : rw_cells psegs m1 (pv + 72) [C8 (Z_to_bv 64 zf)]) by (apply TR1; [exact ZF| cbn; lia]).
    assert (HC1 : rw_cells psegs m1 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]) by (apply TR1; [exact HC| cbn; lia]).
    assert (C88' : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 Wc)]) by (apply TR1; [exact C88| cbn; lia]).
    (* inflateReset from its entry: the requested bits are the window bits now *)
    eapply (ir_run_keep Q m1 Wc w w wr za zf mode p96);
      [unfold ir2_pre; repeat match goal with |- _ /\ _ => split end; first [assumption| lia]
      | exact N20| exact N64| exact N68| exact C88'| exact WCR| lia| lia| exact WRR
      | intros (NE & _); apply NE; reflexivity| exists (Z_to_bv 64 wr); exact N16| exact OLD1|].
    intros m2 a1 a2 a3 a4 a5 MU2 WM2 MI2 ST2 C68n NEW.
    apply K; [| eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| exact ST2| | | exact C68n| exact NEW].
    - eapply munch_trans; [msub MU1| msub MU2].
    - eapply rw_cells_transport; [exact N20| exact MU2| exact WM2|].
      unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. lia.
    - eapply rw_cells_transport; [exact N64| exact MU2| exact WM2|].
      unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. lia.
  Qed.

  (** windowBits accepted, no window or the window kept: Z_OK after the stores and the reset *)
  Lemma ir2_run_keep : forall (Q : machine_state -> Prop) (m : mem) (wb wr w W za zf mode wbits : Z) (p96 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre sp lo pv S m za zf mode -> -2^31 <= wb < 2^31 -> ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
    rw_cells psegs m (S + 68) [C4 (Z_to_bv 64 wbits)] -> rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> ~ ir2_frees W w wbits ->
    (exists v, rw_cells psegs m (S + 16) [C4 v]) -> (exists v, rw_cells psegs m (S + 20) [C4 v]) ->
    (exists v, rw_cells psegs m (S + 64) [C4 v]) -> ir_old m p96 ->
    (forall (m' : mem) (z11 z12 z13 z14 z15 : word),
       munch ((sp - 48, sp) :: (S + 16, S + 24) :: (S + 64, S + 72) :: ir_body_W pv S) m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 wr)] -> rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 w)] ->
       rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 w)] -> ir_new m' wr p96 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 wb) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until x31. intros PRE WR OK WOK C68 C88 WRG WBR NF (v16 & O16) (v20 & O20) (v64 & O64) OLD K.
    pose proof (ir2_wb_wrap wb wr w WR OK WOK) as WRR.
    pose proof PRE as (ST0 & MI0 & ZS & ZA & ZF & HC & ZAR & ZFR & MR).
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST0 as [? _]; assumption).
    eapply (ir2_enter_ok F fc sp lo pv S LO SPH PV SS PVA SA); [exact PRE| exact WR| exact OK| exact WOK|].
    intros m1 j0 z12 z13 (MU1 & WM1 & MI1 & ST1 & FR1 & ZS1 & ZA1 & ZF1 & HC1).
    assert (TR1 : forall A cs, rw_cells psegs m A cs ->
       (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
       rw_cells psegs m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (OLD1 : ir_old m1 p96) by (eapply ir_old_transport; [intros A cs C HA; apply TR1; [exact C| lia]| exact OLD]).
    assert (C68' : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)]) by (apply TR1; [exact C68| cbn; left; lia]).
    assert (C88' : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)]) by (apply TR1; [exact C88| cbn; left; lia]).
    assert (O16' : rw_cells psegs m1 (S + 16) [C4 v16]) by (apply TR1; [exact O16| cbn; left; lia]).
    assert (O20' : rw_cells psegs m1 (S + 20) [C4 v20]) by (apply TR1; [exact O20| cbn; left; lia]).
    assert (O64' : rw_cells psegs m1 (S + 64) [C4 v64]) by (apply TR1; [exact O64| cbn; left; lia]).
    eapply (ir2_win F fc sp lo pv S LO SPH PV SS PVA SA); [exact C68'| exact C88'| exact WRG| exact WBR| lia| |].
    2: { intros z13' FR'. exfalso. exact (NF FR'). }
    intros z13' _.
    eapply (ir2_tail Q m1 w wr W za zf mode j0 p96);
      [exact ST1| exact MI1| exact FR1| exact ZS1| exact ZA1| exact ZF1| exact HC1
      | exists v16; exact O16'| exists v20; exact O20'| exists v64; exact O64'| eexists; exact C68'| exact C88'| exact WRG
      | exact OLD1| exact ZAR| exact ZFR| exact MR| lia| lia|].
    intros m2 a1 a2 a3 a4 a5 MU2 WM2 MI2 ST2 N20 N64 N68 NEW.
    apply K; [| eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| exact ST2| exact N20| exact N64| exact N68| exact NEW].
    eapply munch_trans; [msub MU1| exact MU2].
  Qed.

  (** the window freed, first half: the entry to the zfree hook's entry (a0 = opaque, a1 = the window, ra = + 0xc4) *)
  Lemma ir2_run_to_free : forall (Q : machine_state -> Prop) (m : mem) (wb wr w W za mode wbits opq : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre sp lo pv S m za P_ZFREE_HOOK mode -> -2^31 <= wb < 2^31 -> ir2_wb wb = (false, wr, w) ->
    (w = 0 \/ 8 <= w <= 15) ->
    rw_cells psegs m (S + 68) [C4 (Z_to_bv 64 wbits)] -> rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> ir2_frees W w wbits -> rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    (forall (m1 : mem) (j0 : list byte),
       munch [(sp - 48, sp)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 -> stk psegs m1 lo (sp + -48) ->
       ir2_frame sp m1 j0 x1 x8 x9 x18 x19 ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 P_IR2_RA_ZF) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 wr)
                  (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 W) (Z_to_bv 64 opq) (Z_to_bv 64 P_ZFREE_HOOK) x15 x16 x17
                  (Z_to_bv 64 pv) (Z_to_bv 64 w) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_ZFREE_HOOK) fc None m1 (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 wb) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until x31. intros PRE WR OK WOK C68 C88 WRG WBR FRE COP K.
    pose proof PRE as (ST0 & MI0 & ZS & ZA & ZF & HC & ZAR & ZFR & MR).
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST0 as [? _]; assumption).
    eapply (ir2_enter_ok F fc sp lo pv S LO SPH PV SS PVA SA); [exact PRE| exact WR| exact OK| exact WOK|].
    intros m1 j0 z12 z13 (MU1 & WM1 & MI1 & ST1 & FR1 & ZS1 & ZA1 & ZF1 & HC1).
    assert (TR1 : forall A cs, rw_cells psegs m A cs ->
       (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
       rw_cells psegs m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (C68' : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)]) by (apply TR1; [exact C68| cbn; left; lia]).
    assert (C88' : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)]) by (apply TR1; [exact C88| cbn; left; lia]).
    assert (COP' : rw_cells psegs m1 (pv + 80) [C8 (Z_to_bv 64 opq)]) by (apply TR1; [exact COP| cbn; right; lia]).
    eapply (ir2_win F fc sp lo pv S LO SPH PV SS PVA SA); [exact C68'| exact C88'| exact WRG| exact WBR| lia| |].
    { intros z13' NF. exfalso. exact (NF FRE). }
    intros z13' _.
    eapply (ir2_free_call F fc sp lo pv S LO SPH PV SS PVA SA); [exact COP'|].
    apply (K m1 j0); assumption.
  Qed.

  (** the window freed, second half: from the hook's return (+ 0xc4) to the ret: state->window = 0, the stores, the
      reset, Z_OK *)
  Lemma ir2_run_from_free : forall (Q : machine_state -> Prop) (m : mem) (w wr za zf mode : Z) (W0 p96 : word)
      (j0 : list byte) (x1 x8 x9 x18 x19 : word)
      (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -48) -> mem_inv psegs m -> ir2_frame sp m j0 x1 x8 x9 x18 x19 ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)] ->
    rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] ->
    rw_cells psegs m (S + 88) [C8 W0] ->
    (exists v, rw_cells psegs m (S + 16) [C4 v]) -> (exists v, rw_cells psegs m (S + 20) [C4 v]) ->
    (exists v, rw_cells psegs m (S + 64) [C4 v]) -> (exists v, rw_cells psegs m (S + 68) [C4 v]) -> ir_old m p96 ->
    0 < za < 2^64 -> 0 < zf < 2^64 -> 16180 <= mode <= 16211 -> 0 <= wr < 2^31 -> 0 <= w <= 15 ->
    (forall (m' : mem) (z11 z12 z13 z14 z15 : word),
       munch ((S + 88, S + 96) :: (sp - 48, sp) :: (S + 16, S + 24) :: (S + 64, S + 72) :: ir_body_W pv S) m m' ->
       wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 88) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 wr)] -> rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 w)] ->
       rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 w)] -> ir_new m' wr p96 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 y16 y17
                  x18 x19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 S) (Z_to_bv 64 wr) y10 y11 y12 y13 y14 y15
               y16 y17 (Z_to_bv 64 pv) (Z_to_bv 64 w) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 P_IR2_RA_ZF)) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until y31.
    intros ST MI FR ZS ZA ZF HC C88 (v16 & O16) (v20 & O20) (v64 & O64) (v68 & O68) OLD ZAR ZFR MR WRR WR K.
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    unfold ir2_frame in FR.
    eapply (ir2_after_free F fc sp lo pv S LO SPH PV SS PVA SA); [exact C88| exact MI|].
    intros m1 MU1 WM1 MI1 C88'.
    assert (TR1 : forall A cs, rw_cells psegs m A cs ->
       (A + Z.of_nat (cells_size cs) <= S + 88 \/ S + 96 <= A) -> rw_cells psegs m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (OLD1 : ir_old m1 p96) by (eapply ir_old_transport; [intros A cs C HA; apply TR1; [exact C| lia]| exact OLD]).
    assert (ZS1 : rw_cells psegs m1 (pv + 56) [C8 (Z_to_bv 64 S)]) by (apply TR1; [exact ZS| cbn; lia]).
    assert (ZA1 : rw_cells psegs m1 (pv + 64) [C8 (Z_to_bv 64 za)]) by (apply TR1; [exact ZA| cbn; lia]).
    assert (ZF1 : rw_cells psegs m1 (pv + 72) [C8 (Z_to_bv 64 zf)]) by (apply TR1; [exact ZF| cbn; lia]).
    assert (HC1 : rw_cells psegs m1 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]) by (apply TR1; [exact HC| cbn; lia]).
    assert (O16' : rw_cells psegs m1 (S + 16) [C4 v16]) by (apply TR1; [exact O16| cbn; lia]).
    assert (O20' : rw_cells psegs m1 (S + 20) [C4 v20]) by (apply TR1; [exact O20| cbn; lia]).
    assert (O64' : rw_cells psegs m1 (S + 64) [C4 v64]) by (apply TR1; [exact O64| cbn; lia]).
    assert (O68' : rw_cells psegs m1 (S + 68) [C4 v68]) by (apply TR1; [exact O68| cbn; lia]).
    assert (FR1 : ir2_frame sp m1 j0 x1 x8 x9 x18 x19).
    { unfold ir2_frame. eapply rw_cells_transport; [exact FR| exact MU1| exact WM1|].
      cbn [disjoint_from cells_size csize Nat.add]. lia. }
    assert (ST1 : stk psegs m1 lo (sp + -48)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    eapply (ir2_tail Q m1 w wr 0 za zf mode j0 p96);
      [exact ST1| exact MI1| exact FR1| exact ZS1| exact ZA1| exact ZF1| exact HC1
      | exists v16; exact O16'| exists v20; exact O20'| exists v64; exact O64'| exists v68; exact O68'| exact C88'| lia
      | exact OLD1| exact ZAR| exact ZFR| exact MR| exact WRR| exact WR|].
    intros m2 a1 a2 a3 a4 a5 MU2 WM2 MI2 ST2 N20 N64 N68 NEW.
    apply K; [eapply munch_cons1; [exact MU1| exact MU2]| eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| exact ST2
             | | exact N20| exact N64| exact N68| exact NEW].
    eapply rw_cells_transport; [exact C88'| exact MU2| exact WM2|].
    unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. lia.
  Qed.
End Ir2Run.
