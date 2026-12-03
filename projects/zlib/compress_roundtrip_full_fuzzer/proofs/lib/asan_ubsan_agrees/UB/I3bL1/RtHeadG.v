(* UB twin of                 (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * I3bL1.RtHeadG — RT's gzip header steps at any RT state at HEAD with wrap 6 (gzip) or 7 (auto-detect)
      (              ,           ;        I3b link 1). NEW.

    J1's gzip frame is [31; 139; 8; 0] ++ hd ++ body ++ trailer with |hd| = 6 (MTIME, XFL, OS; FLG = 0). From the
    call's start state, HEAD takes the magic in one step to FLAGS ([gz_head_step]); FLAGS then reads CM / FLG, MTIME
    and XFL / OS and falls through the five flag-off skips to TYPE in one step ([gz_flags_step]): ten bytes in, flags
    8, the CRC start check. Q6GzipEntry's per-arm proof, at an abstract state (each arm a separate lemma whose
    successor is an existential, so no setter tower is ever normalised whole). *)
(* [14] (pc-inflate           , P2 of TrArms road (A)): RT14 by the rename only. 1.4 inf_HEAD14 keeps the gzip-magic
   branch text of 1.3.1, and FLAGS to TYPE steps only arms 1.4 did not change. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Checksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Bits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  BwStream.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  ZBitsIn.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Codec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14.   (* [14] *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZRepro.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZReproL0C.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtHeadZ.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition gzenc (hd rest : list Z) : list Z := [31; 139; 8; 0] ++ hd ++ rest.

Definition BRn (enc : list Z) (nx : Z) : BR :=
  {| br_in := zlist enc; br_have := zlen enc - nx; br_next := nx; br_hold := 0; br_bits := 0 |}.

(** What every header arm keeps. *)
Definition Keep (q q0 : InfSt) : Prop :=
  q_ob q = q_ob q0 /\ q_in q = q_in q0 /\ q_out q = q_out q0 /\ q_ret q = q_ret q0
  /\ h_wrap (s_hdr (q_st q)) = h_wrap (s_hdr (q_st q0))
  /\ h_last (s_hdr (q_st q)) = h_last (s_hdr (q_st q0))
  /\ h_total (s_hdr (q_st q)) = h_total (s_hdr (q_st q0))
  /\ w_whave (s_win (q_st q)) = w_whave (s_win (q_st q0))
  /\ w_wsize (s_win (q_st q)) = w_wsize (s_win (q_st q0))
  /\ t_sane (s_tab (q_st q)) = t_sane (s_tab (q_st q0))
  /\ u_offset (s_cur (q_st q)) = u_offset (s_cur (q_st q0)).

Lemma keep_trans : forall a b c, Keep a b -> Keep b c -> Keep a c.
Proof.
  intros a b c (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11)
    (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11).
  repeat split; congruence.
Qed.

Lemma gzenc_len : forall hd rest, length hd = 6%nat -> zlen (gzenc hd rest) = 10 + zlen rest.
Proof.
  intros hd rest Hl. unfold gzenc. rewrite !zlen_app. unfold zlen at 1 2. rewrite Hl. cbn [length]. lia.
Qed.

End RtBudS.
Ltac brn_close :=
  cbn [qmode qset_br qset_st q_br]; unfold br_initbits, BRn; cbn [br_in br_have br_next br_hold br_bits];
  f_equal; lia.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** ** 1. HEAD: the gzip magic *)

Lemma gz_head_step : forall c st z hd rest n,
  h_mode (s_hdr st) = M_HEAD ->
  (h_wrap (s_hdr st) = 6 \/ h_wrap (s_hdr st) = 7) ->
  length hd = 6%nat ->
  exists q1,
    inf_step14 c (q0r st z (gzenc hd rest) n) = InfCont q1
    /\ h_mode (s_hdr (q_st q1)) = M_FLAGS
    /\ q_br q1 = BRn (gzenc hd rest) 2
    /\ Keep q1 (q0r st z (gzenc hd rest) n).
Proof.
  intros c st z hd rest n Hm Hwr Hl.
  pose proof (gzenc_len hd rest Hl) as Hlen.
  assert (Hr : 0 <= zlen rest) by (unfold zlen; lia).
  assert (Hw0 : (h_wrap (s_hdr st) =? 0) = false) by (destruct Hwr as [E|E]; rewrite E; reflexivity).
  assert (Hw2 : (Z.land (h_wrap (s_hdr st)) 2 =? 0) = false) by (destruct Hwr as [E|E]; rewrite E; reflexivity).
  unfold inf_step14, q_mode. cbn [q0r q_st]. rewrite Hm. cbv iota.
  unfold inf_HEAD14. cbv zeta. cbn [q0r q_st q_br]. rewrite Hw0. cbv beta iota.
  match goal with |- context [inf_nb 16 ?br] =>
    replace br with {| br_in := zlist (gzenc hd rest); br_have := zlen (gzenc hd rest);
                       br_next := 0; br_hold := 0; br_bits := 0 |} by reflexivity end.
  rewrite inf_nb_pull2 by lia.
  replace (zlist (gzenc hd rest) 0) with 31 by reflexivity.
  replace (zlist (gzenc hd rest) (0 + 1)) with 139 by reflexivity.
  cbn [br_hold].
  replace (Z.shiftl 31 0 + Z.shiftl 139 8) with 35615 by reflexivity.
  rewrite Hw2. replace (35615 =? 35615) with true by reflexivity. cbn [negb andb].
  eexists. split; [reflexivity|].
  split; [reflexivity|].
  split; [brn_close|].
  destruct (w_wbits (s_win st) =? 0);
    cbn [qmode qset_br qset_st q_ob q_in q_out q_ret q_st q0r set_mode set_check set_wbits
         s_hdr s_win s_cur s_tab h_wrap h_last h_total w_whave w_wsize t_sane u_offset];
    repeat split; reflexivity.
Qed.

(** ** 2. FLAGS: the three reading arms *)

Lemma gz_flags_arm : forall hd rest q, length hd = 6%nat -> q_br q = BRn (gzenc hd rest) 2 ->
  exists q', inf_FLAGS q = inf_TIME q'
    /\ q_br q' = BRn (gzenc hd rest) 4 /\ h_flags (s_hdr (q_st q')) = 8
    /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q)) /\ Keep q' q.
Proof.
  intros hd rest q Hl Hb.
  pose proof (gzenc_len hd rest Hl) as Hlen.
  assert (Hr : 0 <= zlen rest) by (unfold zlen; lia).
  unfold inf_FLAGS. rewrite Hb. unfold BRn at 1.
  rewrite inf_nb_pull2 by lia.
  replace (zlist (gzenc hd rest) 2) with 8 by reflexivity.
  replace (zlist (gzenc hd rest) (2 + 1)) with 0 by reflexivity.
  cbv zeta. cbn [br_hold].
  replace (Z.shiftl 8 0 + Z.shiftl 0 8) with 8 by reflexivity.
  replace (h_flags (s_hdr (set_flags (q_st q) 8))) with 8 by reflexivity.
  replace (Z.land 8 255 =? Z_DEFLATED) with true by reflexivity.
  replace (Z.land 8 57344 =? 0) with true by reflexivity.
  replace (Z.land 8 512 =? 0) with true by reflexivity.
  cbn [negb andb].
  eexists. split; [reflexivity|].
  split; [brn_close|].
  cbn [qmode qset_br qset_st q_ob q_in q_out q_ret q_st set_mode set_flags
       s_hdr s_win s_cur s_tab h_wrap h_last h_total h_flags h_check w_whave w_wsize t_sane u_offset].
  repeat split; reflexivity.
Qed.

Lemma gz_time_arm : forall hd rest q, length hd = 6%nat -> q_br q = BRn (gzenc hd rest) 4 ->
  h_flags (s_hdr (q_st q)) = 8 ->
  exists q', inf_TIME q = inf_OS q'
    /\ q_br q' = BRn (gzenc hd rest) 8 /\ h_flags (s_hdr (q_st q')) = 8
    /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q)) /\ Keep q' q.
Proof.
  intros hd rest q Hl Hb Hf.
  pose proof (gzenc_len hd rest Hl) as Hlen.
  assert (Hr : 0 <= zlen rest) by (unfold zlen; lia).
  unfold inf_TIME. cbv zeta. rewrite Hb. unfold BRn at 1.
  rewrite inf_nb_pull4 by lia.
  rewrite Hf. replace (Z.land 8 512 =? 0) with true by reflexivity.
  cbn [negb andb].
  eexists. split; [reflexivity|].
  split; [brn_close|].
  cbn [qmode qset_br qset_st q_ob q_in q_out q_ret q_st set_mode
       s_hdr s_win s_cur s_tab h_wrap h_last h_total h_flags h_check w_whave w_wsize t_sane u_offset].
  split; [exact Hf|]. repeat split; reflexivity.
Qed.

Lemma gz_os_arm : forall hd rest q, length hd = 6%nat -> q_br q = BRn (gzenc hd rest) 8 ->
  h_flags (s_hdr (q_st q)) = 8 ->
  exists q', inf_OS q = inf_EXLEN q'
    /\ q_br q' = BRn (gzenc hd rest) 10 /\ h_flags (s_hdr (q_st q')) = 8
    /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q)) /\ Keep q' q.
Proof.
  intros hd rest q Hl Hb Hf.
  pose proof (gzenc_len hd rest Hl) as Hlen.
  assert (Hr : 0 <= zlen rest) by (unfold zlen; lia).
  unfold inf_OS. cbv zeta. rewrite Hb. unfold BRn at 1.
  rewrite inf_nb_pull2 by lia.
  rewrite Hf. replace (Z.land 8 512 =? 0) with true by reflexivity.
  cbn [negb andb].
  eexists. split; [reflexivity|].
  split; [brn_close|].
  cbn [qmode qset_br qset_st q_ob q_in q_out q_ret q_st set_mode
       s_hdr s_win s_cur s_tab h_wrap h_last h_total h_flags h_check w_whave w_wsize t_sane u_offset].
  split; [exact Hf|]. repeat split; reflexivity.
Qed.

(** ** 3. The five flag-off skips *)

End RtBudS.
Ltac skip_facts Hb Hf :=
  cbn [qmode qset_br qset_st q_br q_ob q_in q_out q_ret q_st set_mode set_length
       s_hdr s_win s_cur s_tab h_wrap h_last h_total h_flags h_check w_whave w_wsize t_sane u_offset];
  split; [exact Hb|]; split; [exact Hf|]; repeat split; reflexivity.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma gz_exlen_skip : forall enc q, q_br q = BRn enc 10 -> h_flags (s_hdr (q_st q)) = 8 ->
  exists q', inf_EXLEN q = inf_EXTRA q'
    /\ q_br q' = BRn enc 10 /\ h_flags (s_hdr (q_st q')) = 8
    /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q)) /\ Keep q' q.
Proof.
  intros enc q Hb Hf. unfold inf_EXLEN. cbv zeta. rewrite Hf.
  replace (Z.land 8 1024 =? 0) with true by reflexivity. cbn [negb].
  eexists. split; [reflexivity|]. skip_facts Hb Hf.
Qed.

Lemma gz_extra_skip : forall enc q, q_br q = BRn enc 10 -> h_flags (s_hdr (q_st q)) = 8 ->
  exists q', inf_EXTRA q = inf_NAME q'
    /\ q_br q' = BRn enc 10 /\ h_flags (s_hdr (q_st q')) = 8
    /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q)) /\ Keep q' q.
Proof.
  intros enc q Hb Hf. unfold inf_EXTRA. cbv zeta. rewrite Hf.
  replace (Z.land 8 1024 =? 0) with true by reflexivity. cbn [negb].
  eexists. split; [reflexivity|]. skip_facts Hb Hf.
Qed.

Lemma gz_name_skip : forall enc q, q_br q = BRn enc 10 -> h_flags (s_hdr (q_st q)) = 8 ->
  exists q', inf_NAME q = inf_COMMENT q'
    /\ q_br q' = BRn enc 10 /\ h_flags (s_hdr (q_st q')) = 8
    /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q)) /\ Keep q' q.
Proof.
  intros enc q Hb Hf. unfold inf_NAME. cbv zeta. rewrite Hf.
  replace (Z.land 8 2048 =? 0) with true by reflexivity. cbn [negb].
  eexists. split; [reflexivity|]. skip_facts Hb Hf.
Qed.

Lemma gz_comment_skip : forall enc q, q_br q = BRn enc 10 -> h_flags (s_hdr (q_st q)) = 8 ->
  exists q', inf_COMMENT q = inf_HCRC q'
    /\ q_br q' = BRn enc 10 /\ h_flags (s_hdr (q_st q')) = 8
    /\ h_check (s_hdr (q_st q')) = h_check (s_hdr (q_st q)) /\ Keep q' q.
Proof.
  intros enc q Hb Hf. unfold inf_COMMENT. cbv zeta. rewrite Hf.
  replace (Z.land 8 4096 =? 0) with true by reflexivity. cbn [negb].
  eexists. split; [reflexivity|]. skip_facts Hb Hf.
Qed.

Lemma gz_hcrc_skip : forall enc q, q_br q = BRn enc 10 -> h_flags (s_hdr (q_st q)) = 8 ->
  exists q', inf_HCRC q = InfCont q'
    /\ h_mode (s_hdr (q_st q')) = M_TYPE
    /\ q_br q' = BRn enc 10 /\ h_flags (s_hdr (q_st q')) = 8
    /\ h_check (s_hdr (q_st q')) = crc32_z 0 true 0 [] /\ Keep q' q.
Proof.
  intros enc q Hb Hf. unfold inf_HCRC. cbv zeta. rewrite Hf.
  replace (Z.land 8 512 =? 0) with true by reflexivity. cbn [negb].
  eexists. split; [reflexivity|].
  unfold qcheck.
  cbn [qmode qset_br qset_st qset_z q_br q_ob q_in q_out q_ret q_st q_z set_mode set_check
       s_hdr s_win s_cur s_tab h_mode h_wrap h_last h_total h_flags h_check w_whave w_wsize t_sane u_offset].
  split; [reflexivity|]. split; [exact Hb|]. split; [exact Hf|]. repeat split; reflexivity.
Qed.

(** ** 4. FLAGS to TYPE in one step *)

Lemma gz_flags_step : forall c hd rest q, length hd = 6%nat ->
  h_mode (s_hdr (q_st q)) = M_FLAGS -> q_br q = BRn (gzenc hd rest) 2 ->
  exists q', inf_step14 c q = InfCont q'
    /\ h_mode (s_hdr (q_st q')) = M_TYPE
    /\ q_br q' = BRn (gzenc hd rest) 10 /\ h_flags (s_hdr (q_st q')) = 8
    /\ h_check (s_hdr (q_st q')) = crc32_z 0 true 0 [] /\ Keep q' q.
Proof.
  intros c hd rest q Hl Hm Hb.
  unfold inf_step14, q_mode. rewrite Hm. cbv iota.
  destruct (gz_flags_arm hd rest q Hl Hb) as (q1 & E1 & B1 & F1 & C1 & K1). rewrite E1.
  destruct (gz_time_arm hd rest q1 Hl B1 F1) as (q2 & E2 & B2 & F2 & C2 & K2). rewrite E2.
  destruct (gz_os_arm hd rest q2 Hl B2 F2) as (q3 & E3 & B3 & F3 & C3 & K3). rewrite E3.
  destruct (gz_exlen_skip _ q3 B3 F3) as (q4 & E4 & B4 & F4 & C4 & K4). rewrite E4.
  destruct (gz_extra_skip _ q4 B4 F4) as (q5 & E5 & B5 & F5 & C5 & K5). rewrite E5.
  destruct (gz_name_skip _ q5 B5 F5) as (q6 & E6 & B6 & F6 & C6 & K6). rewrite E6.
  destruct (gz_comment_skip _ q6 B6 F6) as (q7 & E7 & B7 & F7 & C7 & K7). rewrite E7.
  destruct (gz_hcrc_skip _ q7 B7 F7) as (q8 & E8 & M8 & B8 & F8 & C8 & K8). rewrite E8.
  exists q8. split; [reflexivity|]. split; [exact M8|]. split; [exact B8|]. split; [exact F8|].
  split; [exact C8|].
  exact (keep_trans _ _ _ K8 (keep_trans _ _ _ K7 (keep_trans _ _ _ K6 (keep_trans _ _ _ K5
          (keep_trans _ _ _ K4 (keep_trans _ _ _ K3 (keep_trans _ _ _ K2 K1))))))).
Qed.

(** ** 5. The header: two steps *)

Lemma rt_gz_head : forall c st z hd rest n,
  h_mode (s_hdr st) = M_HEAD ->
  (h_wrap (s_hdr st) = 6 \/ h_wrap (s_hdr st) = 7) ->
  length hd = 6%nat ->
  exists q1 q2,
    inf_step14 c (q0r st z (gzenc hd rest) n) = InfCont q1
    /\ h_mode (s_hdr (q_st q1)) = M_FLAGS
    /\ Keep q1 (q0r st z (gzenc hd rest) n)
    /\ inf_step14 c q1 = InfCont q2
    /\ h_mode (s_hdr (q_st q2)) = M_TYPE
    /\ q_br q2 = BRn (gzenc hd rest) 10
    /\ h_flags (s_hdr (q_st q2)) = 8
    /\ h_check (s_hdr (q_st q2)) = crc32_z 0 true 0 []
    /\ Keep q2 (q0r st z (gzenc hd rest) n).
Proof.
  intros c st z hd rest n Hm Hwr Hl.
  destruct (gz_head_step c st z hd rest n Hm Hwr Hl) as (q1 & S1 & M1 & B1 & K1).
  destruct (gz_flags_step c hd rest q1 Hl M1 B1) as (q2 & S2 & M2 & B2 & F2 & C2 & K2).
  exists q1, q2.
  split; [exact S1|]. split; [exact M1|]. split; [exact K1|]. split; [exact S2|]. split; [exact M2|].
  split; [exact B2|]. split; [exact F2|]. split; [exact C2|].
  exact (keep_trans _ _ _ K2 K1).
Qed.

End RtBudS.
