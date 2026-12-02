(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)



From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay RefDeflFast6 RefDeflSlow6 RefDeflSafeS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_defl_path Zg_defl_path Zg_fast_fe Zg_defl_path2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma blocks_path_g2 : forall inp flush R X, blocks_path inp flush R X -> blocks_pathg2 inp flush R X.
Proof.
  intros inp flush R X (OL & AI & LA & STs & HT & HF).
  unfold blocks_pathg2.
  split; [exact OL|]. split; [lia|]. split; [exact LA|]. split; [exact STs|].
  split; [| exact HF].
  intros B. cbv zeta.
  destruct (HT B) as (LV & SG & DT & SS & SBS & SFE & WS & HS & LB & INS & WR & AO & NBD & AO2 & OL1 & NM0 & NM1 & FD).
  rewrite (dblk2_slow X flush ltac:(lia)).
  unfold blk_s2 in *.
  destruct (deflate_slow X flush) as [X1 bs]. cbn [fst snd] in *.
  assert (CORE : 0 <= ds_level X <= 9 /\ 0 <= ds_strategy X <= 1 /\ din_tieg inp X
                 /\ ds_w_size X = 32768 /\ ds_hash_size X = 32768 /\ ds_lit_bufsize X = 16384 /\ ds_wrap X <> 2 /\ ds_wrap X <> 0 /\ - 2 <= ds_wrap X <= 2
                 /\ 0 <= cs_avail_out (ds_strm X) < 2^31
                 /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536)
                 /\ (1 <= ds_level X <= 3 -> fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush)
                 /\ (4 <= ds_level X -> slow_safe X flush /\ sbs_ok (lz_fuel X) X flush /\ slow_fe X flush)).
  { split; [lia|]. split; [lia|]. split; [exact DT|].
    split; [exact WS|]. split; [exact HS|]. split; [exact LB|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact AO|].
    split; [intros E; lia|]. split; [intros E; lia|]. intros _. exact (conj SS (conj SBS SFE)). }
  destruct CORE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C7a & C7b & C8 & C9 & C10 & C11).
  destruct bs; cbn [block_state_eqb orb] in *.
  - 
    refine (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj C7a (conj C7b (conj C8 (conj C9 (conj C10 (conj C11
           (conj OL1 (conj AO2 _))))))))))))))).
    split; [intros _ H0; exact (NM0 (or_introl eq_refl) H0)|].
    split; [intros _ H0; exact (NM1 (or_introl eq_refl) H0)|].
    split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
    split; [intros E; discriminate E| intros E; discriminate E].
  - 
    exfalso. exact (NBD eq_refl).
  - 
    refine (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj C7a (conj C7b (conj C8 (conj C9 (conj C10 (conj C11
           (conj OL1 (conj AO2 _))))))))))))))).
    split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
    split; [intros _ H0; exact (NM0 (or_intror eq_refl) H0)|].
    split; [intros _ H0; exact (NM1 (or_intror eq_refl) H0)|].
    split; [intros E; discriminate E| intros E; discriminate E].
  - 
    refine (conj C1 (conj C2 (conj C3 (conj C4 (conj C5 (conj C6 (conj C7 (conj C7a (conj C7b (conj C8 (conj C9 (conj C10 (conj C11
           (conj OL1 (conj AO2 _))))))))))))))).
    split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
    split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
    split; [intros _; exact (FD eq_refl)| intros E; discriminate E].
Qed.

Lemma body_path_g2 : forall inp flush R X, body_path inp flush R X -> body_pathg2 inp flush R X.
Proof.
  intros inp flush R X (OL & STs & AI & H666a & H666b & H113 & H42).
  unfold body_pathg2.
  split; [exact OL|]. split; [exact STs|]. split; [lia|].
  split; [exact H666a|].
  split; [intros E A; apply blocks_path_g2; exact (H666b E A)|].
  split; [intros E; apply blocks_path_g2; exact (H113 E)|].
  intros E. specialize (H42 E). cbv zeta in H42 |- *.
  destruct H42 as (W & WB & LV & SG & SS & P0 & P1 & LB & AD & AO & FP & ST5 & P5 & OL5 & K1 & K2).
  split; [exact W|]. split; [exact WB|]. split; [clear - LV; lia|]. split; [clear - SG; lia|].
  split; [exact SS|]. split; [exact P0|]. split; [exact P1|]. split; [exact LB|]. split; [exact AD|]. split; [exact AO|].
  split; [exact FP|]. split; [exact ST5|]. split; [exact P5|]. split; [exact OL5|]. split; [exact K1|].
  intros E5. apply blocks_path_g2. exact (K2 E5).
Qed.

Lemma defl_path_g2 : forall inp flush R d, defl_path inp flush R d -> defl_pathg2 inp flush R d.
Proof.
  intros inp flush R d (OL & STs & AI & NI & H666 & HN).
  unfold defl_pathg2. cbv zeta.
  split; [exact OL|]. split; [exact STs|]. split; [lia|]. split; [exact NI|].
  split; [exact H666|].
  intros N6. specialize (HN N6).
  destruct HN as (AO & LF & PD & LB & A0 & HC).
  split; [exact AO|]. split; [exact LF|]. split; [exact PD|]. split; [exact LB|]. split; [exact A0|].
  intros AN. destruct (HC AN) as (HP & HZ).
  split.
  - intros PN. destruct (HP PN) as (FP & S2 & OL2 & K0 & K1).
    split; [exact FP|]. split; [exact S2|]. split; [exact OL2|]. split; [exact K0|].
    intros A2. apply body_path_g2. exact (K1 A2).
  - intros PZ. destruct (HZ PZ) as (RE & NRE).
    split; [exact RE|]. intros NR. apply body_path_g2. exact (NRE NR).
Qed.
