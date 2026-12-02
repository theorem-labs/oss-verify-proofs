(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistLN — layer 2: the length/literal decode (pc-inflate,           ; Z1's S2) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistV.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma len_root_entry : forall s ext w here w',
  tab_ok LENS (fun i => cat (is_codes s) (is_lencode s) i) (is_lenbits s) ext = true ->
  (forall i, code_at (w_s w) (is_lencode s) i = cat (is_codes s) (is_lencode s) i) ->
  DECODE1 (is_lencode s) (is_lenbits s) w = ARun here w' ->
  BFr w w' /\ exists i, 0 <= i < 2 ^ is_lenbits s /\ here = cat (is_codes s) (is_lencode s) i.
Proof.
  intros s ext w here w' T Hc E. unfold DECODE1 in E.
  destruct (decode_k_entry 8 (is_lencode s) (fun h => BITSv h (is_lenbits s)) code_bits w here w' E)
    as ((h & Eh) & F).
  destruct (tab_ok_root _ _ _ _ T) as (R1 & _).
  split; [exact F|]. exists (BITSv h (is_lenbits s)). split; [apply BITSv_root; lia|]. rewrite Eh. apply Hc.
Qed.

Lemma len_sub_entry : forall s w last here w',
  (forall i, code_at (w_s w) (is_lencode s) i = cat (is_codes s) (is_lencode s) i) ->
  0 <= code_bits last -> 0 <= code_op last ->
  DECODE2 (is_lencode s) last w = ARun here w' ->
  BFr w w' /\ exists j, 0 <= j < 2 ^ code_op last /\ here = cat (is_codes s) (is_lencode s) (code_val last + j).
Proof.
  intros s w last here w' Hc Hb Ho E. unfold DECODE2 in E.
  destruct (decode_k_entry 8 (is_lencode s)
              (fun hold => code_val last + Z.shiftr (BITSv hold (code_bits last + code_op last)) (code_bits last))
              (fun here => wrap32 (code_bits last + code_bits here)) w here w' E) as ((h & Eh) & F).
  split; [exact F|]. exists (Z.shiftr (BITSv h (code_bits last + code_op last)) (code_bits last)).
  split; [apply shiftr_BITSv_sub; lia|]. rewrite Eh. apply Hc.
Qed.

Lemma len_block_post : forall s ext here i y y' x,
  tab_ok LENS (fun i => cat (is_codes s) (is_lencode s) i) (is_lenbits s) ext = true ->
  0 <= i < 2 ^ is_lenbits s -> here = cat (is_codes s) (is_lencode s) i ->
  (forall i, code_at (w_s y) (is_lencode s) i = cat (is_codes s) (is_lencode s) i) ->
  (if negb (code_op here =? 0) && (Z.land (code_op here) 240 =? 0) then
     let last := here in
     do here <- DECODE2 (is_lencode s) last ;
     DROPBITS (code_bits last) ;;
     add_back ivar_slow (code_bits last) ;;
     aret here
   else aret here) y = ARun x y' ->
  (exists maxb, term_ok LENS maxb x = true)
  /\ ((exists y3 v, BFr y y3 /\ y' = wset_s y3 (iset_back (w_s y3) v)) \/ y' = y).
Proof.
  intros s ext here i y y' x Ts Hi Eh Hc Ey.
  destruct (tab_root_entry LENS _ _ ext i Ts Hi) as (HB & Hr & Hext & CASES).
  cbv beta in HB, CASES. rewrite <- Eh in HB, CASES.
  destruct (negb (code_op here =? 0) && (Z.land (code_op here) 240 =? 0)) eqn:Lk.
  - apply andb_true_iff in Lk. destruct Lk as (Lk1 & Lk2). apply negb_true_iff, Z.eqb_neq in Lk1.
    apply Z.eqb_eq in Lk2.
    destruct CASES as [(NL & TM) | (L1 & BB & V & X & SUB)].
    { exfalso. destruct (term_ok_LENS _ _ TM) as (_ & [(O0 & _) | [(O1 & _) | (I & _)]]).
      - contradiction.
      - destruct (op_base_tests _ O1) as (_ & _ & _ & E240 & _). lia.
      - exact (land64_240 _ I Lk2). }
    cbv zeta in Ey. cbv [abind] in Ey.
    destruct (DECODE2 (is_lencode s) here y) as [h2 y2 | y2 | rc y2] eqn:E2; try discriminate Ey.
    destruct (len_sub_entry s y here h2 y2 Hc ltac:(lia) ltac:(lia) E2) as (F2 & j & Hj & Ej).
    cbv [DROPBITS ur add_back aux us aret] in Ey. cbn [iv_aux ivar_slow] in Ey. injection Ey as <- <-.
    split.
    + destruct (SUB j Hj) as (_ & TM). exists (15 - is_lenbits s). rewrite Ej. exact TM.
    + left. exists (wset_r y2 (irset_bits (irset_hold (w_r y2) (Z.shiftr (ir_hold (w_r y2)) (code_bits here)))
                                          (wrap32 (ir_bits (w_r y2) - code_bits here)))).
      eexists. split; [|reflexivity].
      apply (BFr_trans y y2); [exact F2|]. unfold BFr. cbn. repeat split.
  - cbv [aret] in Ey. injection Ey as <- <-. split; [|right; reflexivity].
    destruct CASES as [(NL & TM) | (L1 & BB & V & X & SUB)]; [exists (is_lenbits s); exact TM|].
    exfalso. destruct (op_link_tests (code_op here) ltac:(lia)) as (_ & _ & E240 & Ne0).
    apply andb_false_iff in Lk. destruct Lk as [Lk | Lk].
    + apply negb_false_iff, Z.eqb_eq in Lk. contradiction.
    + apply Z.eqb_neq in Lk. contradiction.
Qed.

End RtBudS.
