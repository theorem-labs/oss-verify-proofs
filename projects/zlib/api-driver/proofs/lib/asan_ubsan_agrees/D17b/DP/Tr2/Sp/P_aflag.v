(*                          (api r2         , lps         ): D17b/DP/Tr2/Sp/P_aflag.v = the 11-15 D17b/DP/Sp/P_aflag.v (md5                                 ) RETARGETED to the r2 vocabulary
   D17b/DP/Tr2/{PSpFrame, ArmStmtP, PSpInv} (and the Tr2/Sp twins of the retargeted library) by                         ;
   every proof change after the import swap is marked (*         ... *) in place. *)
(* unit-d            (G2 ORIG_S): PROPOSED Orig/ edition r1 of the mover's twin (                                ): lines 1-104 verbatim, the
   image-free operand model ([u8_val] / [u8_pc] / [u8_pre], [flag_*]) that about 55 Orig/ plain texts use; the dsl_flag
   FUNCTION contract ([P_dsl_flag_post] / [P_dsl_flag_spec], the twin's lines 105-183, the only lines naming the dsl_flag entry)
   is cut: in the ORIGINAL plain image dsl_flag is inlined (no symbol in the listing). Its five users are arm texts
   that are re-walked inline anyway (A3P, P_query, A13P, A8P_rx, A8P_rd). NOT COMPILED. *)
(* mmap-port             dsl_flag on the {02, 13, 14} PLAIN build, where it is a real (leaf) function: the P twin of
   DU/Sp/H_flag (same model [flag_*], same post shape; the plain leaf reads its operand byte inline, so it clobbers a4 as
   well and touches no stack). The pure operand model ([u8_val] / [u8_pc] / [u8_pre], [flag_*]) is restated here
   verbatim from DU/Sp/U_u8 and H_flag: those files are bound to the UBSan image. Addresses only through AddrP. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** the operand byte (DU/Sp/U_u8, verbatim)                           *)
(* ===================================================================== *)
Definition u8_val (v : vmc) (payload : list byte) : Z :=
  if mv_pc v <? mv_frame_end v then zbyte_at payload (mv_pc v) else 0.
Definition u8_pc (v : vmc) : Z :=
  if mv_pc v <? mv_frame_end v then mv_pc v + 1 else mv_pc v.

Lemma u8_val_range : forall v payload, 0 <= u8_val v payload < 256.
Proof. intros v payload. unfold u8_val. destruct (mv_pc v <? mv_frame_end v); [apply zbyte_at_range| lia]. Qed.

Lemma u8_pc_mono : forall v, mv_pc v <= mv_frame_end v -> mv_pc v <= u8_pc v <= mv_frame_end v.
Proof. intros v H. unfold u8_pc. destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); lia. Qed.

Lemma u8_wf : forall v, vmc_wf v -> mv_pc v <= mv_frame_end v -> vmc_wf (set_pc v (u8_pc v)).
Proof.
  intros v WF LE. pose proof (u8_pc_mono v LE). destruct WF; split; cbn; try assumption. unfold zu64 in *. lia.
Qed.

(** what a caller needs about V and the payload for ANY operand read *)
Definition u8_pre (vA : Z) (v : vmc) (payload : list byte) : Prop :=
  vmc_wf v /\ vA mod 8 = 0 /\ 0 < vA /\ vA + VSIZE <= 2^64
  /\ Z.of_nat (length payload) = mv_prog_len v /\ mv_pc v <= mv_frame_end v /\ mv_frame_end v <= mv_prog_len v
  /\ 0 < mv_prog v /\ (mv_prog v + mv_prog_len v <= vA \/ vA + VSIZE <= mv_prog v).

Lemma u8_pre_next : forall vA v payload, u8_pre vA v payload -> u8_pre vA (set_pc v (u8_pc v)) payload.
Proof.
  intros vA v payload (WF & AL & VP & VB & PL & LE & FE & PP & SEP). pose proof (u8_pc_mono v LE).
  split; [apply u8_wf; assumption|]. cbn. repeat split; try assumption; lia.
Qed.

Lemma u8_val_obyte : forall v payload, u8_val v payload = fst (obyte (mv_frame_end v) payload (mv_pc v)).
Proof. intros v payload. unfold u8_val, obyte. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.
Lemma u8_pc_obyte : forall v payload, u8_pc v = snd (obyte (mv_frame_end v) payload (mv_pc v)).
Proof. intros v payload. unfold u8_pc, obyte. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.

(* ===================================================================== *)
(** ** the flag model (DU/Sp/H_flag, verbatim)                           *)
(* ===================================================================== *)
(** the reservoir after the optional refill, and the pc *)
Definition flag_bits (v : vmc) (payload : list byte) : Z :=
  if mv_nbits v =? 0 then fst (obyte (mv_frame_end v) payload (mv_pc v)) else mv_bits v.
Definition flag_nbits (v : vmc) : Z := if mv_nbits v =? 0 then 8 else mv_nbits v.
Definition flag_pc (v : vmc) (payload : list byte) : Z :=
  if mv_nbits v =? 0 then snd (obyte (mv_frame_end v) payload (mv_pc v)) else mv_pc v.
(** the bit returned and the record left *)
Definition flag_val (v : vmc) (payload : list byte) : Z := Z.land (flag_bits v payload) 1.
Definition flag_vmc (v : vmc) (payload : list byte) : vmc :=
  set_bits (set_pc v (flag_pc v payload)) (Z.shiftr (flag_bits v payload) 1) (flag_nbits v - 1).

Lemma flag_ranges : forall v payload, vmc_wf v -> mv_pc v <= mv_frame_end v ->
  0 <= flag_bits v payload < 2^32 /\ 1 <= flag_nbits v < 2^32 /\ mv_pc v <= flag_pc v payload <= mv_frame_end v.
Proof.
  intros v payload WF LE. pose proof (wf_bits v WF) as Rb. pose proof (wf_nbits v WF) as Rn. unfold zu32 in Rb, Rn.
  pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) LE) as [R1 P1].
  unfold flag_bits, flag_nbits, flag_pc. destruct (Z.eqb_spec (mv_nbits v) 0); lia.
Qed.

Lemma flag_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_frame_end v -> vmc_wf (flag_vmc v payload).
Proof.
  intros v payload WF LE. pose proof (flag_ranges v payload WF LE) as (Rb & Rn & Rp). pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rfe.
  unfold flag_vmc. set (b := flag_bits v payload) in *. set (nb := flag_nbits v) in *. set (pc := flag_pc v payload) in *.
  assert (0 <= Z.shiftr b 1 < 2^32) by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  destruct WF; split; vmcbn; try assumption; unfold zu64, zu32 in *; lia.
Qed.

Lemma flag_pre_next : forall vA v payload, u8_pre vA v payload -> u8_pre vA (flag_vmc v payload) payload.
Proof.
  intros vA v payload PRE. pose proof PRE as (WF & AL & VP & VB & PL & LE & FE & PP & SEP).
  pose proof (flag_ranges v payload WF LE) as (Rb & Rn & Rp).
  split; [apply flag_wf; assumption|]. unfold flag_vmc. cbn. repeat split; try assumption; lia.
Qed.

Lemma srliw1_small : forall a, 0 <= a < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 a) 1) = Z.shiftr a 1.
Proof.
  intros a Ha. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2^32). rewrite (Z.mod_small a) by lia.
  rewrite Z.shiftr_div_pow2 by lia. apply swrap32_id. split; [apply Z.le_trans with 0; [lia | apply Z.div_pos; lia] | apply Z.div_lt_upper_bound; lia].
Qed.

(** the reservoir invariant every caller keeps (initially bits = nbits = 0): at most 8 pending bits of one byte *)
Definition flag_ok (v : vmc) : Prop := 0 <= mv_bits v < 256 /\ 0 <= mv_nbits v <= 8.
Lemma flag_ok_next : forall v payload, flag_ok v -> mv_pc v <= mv_frame_end v -> flag_ok (flag_vmc v payload).
Proof.
  intros v payload [Hb Hn] LE. pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) LE) as [R1 _].
  unfold flag_ok, flag_vmc, flag_bits, flag_nbits. cbn. rewrite Z.shiftr_div_pow2 by lia.
  destruct (Z.eqb_spec (mv_nbits v) 0); (split; [split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia] | lia]).
Qed.
