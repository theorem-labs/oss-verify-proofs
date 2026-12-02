(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZCodeLens — CODELENS on one run: the code-length facts the table build needs (pc-inflate,           ;
      Z1's S2)

    - [CLI s]: the counts are in range and every code length read so far is in [0, 15].
    - [FR w w']: the fields that CODELENS's loop leaves alone (window sizes, sane, counts, array lengths, the
      output registers).
    - [CLI_while]: the loop keeps [CLI] and [FR]; it ends in BAD or with every length read.
    - [cl_tables]: with every length read, the two table builds give        's [tab_ok] for LENS and DISTS.
    No [pinv] is needed, so the same facts serve CODELENS reached inside a TABLE or LENLENS trip. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ItCovIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCov.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvArms5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistV.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition CLI (s : inflate_state) : Prop :=
  257 <= is_nlen s <= 286 /\ 1 <= is_ndist s <= 30 /\ 0 <= is_have s <= is_nlen s + is_ndist s
  /\ arr_len (is_lens s) = 320
  /\ (forall i, 0 <= i < is_have s -> 0 <= arr_get (is_lens s) i <= 15).

Definition FR (w w' : iw) : Prop :=
  is_sane (w_s w') = is_sane (w_s w) /\ is_wsize (w_s w') = is_wsize (w_s w) /\ is_whave (w_s w') = is_whave (w_s w)
  /\ is_wnext (w_s w') = is_wnext (w_s w) /\ arr_len (is_codes (w_s w')) = arr_len (is_codes (w_s w))
  /\ arr_len (is_work (w_s w')) = arr_len (is_work (w_s w)) /\ is_nlen (w_s w') = is_nlen (w_s w)
  /\ is_ndist (w_s w') = is_ndist (w_s w)
  /\ ir_out (w_r w') = ir_out (w_r w) /\ ir_put (w_r w') = ir_put (w_r w) /\ ir_left (w_r w') = ir_left (w_r w)
  /\ arr_len (ic_outbuf (w_c w')) = arr_len (ic_outbuf (w_c w)).

Lemma FR_refl : forall w, FR w w.
Proof. intros w. unfold FR. repeat split. Qed.

Lemma FR_trans : forall w1 w2 w3, FR w1 w2 -> FR w2 w3 -> FR w1 w3.
Proof.
  intros w1 w2 w3 (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12)
    (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
  unfold FR. repeat split; congruence.
Qed.

Lemma FR_of_BFr : forall w w', BFr w w' -> FR w w'.
Proof. intros w w' (S & C & P & L & O). unfold FR. rewrite S, C, P, L, O. repeat split. Qed.

Lemma bind_arun : forall {A B} (m : AM A) (f : A -> AM B) w c w',
  abind m f w = ARun c w' -> exists x w1, m w = ARun x w1 /\ f x w1 = ARun c w'.
Proof.
  intros A B m f w c w' E. unfold abind in E. destruct (m w) as [x w1 | w1 | rc w1]; try discriminate E.
  exists x, w1. split; [reflexivity | exact E].
Qed.

Lemma CLI_set1 : forall S v, CLI S -> is_have S < is_nlen S + is_ndist S -> 0 <= v <= 15 ->
  CLI (iset_have (iset_lens S (arr_set (is_lens S) (is_have S) (wrap16 v))) (wrap32 (is_have S + 1)))
  /\ is_have (iset_have (iset_lens S (arr_set (is_lens S) (is_have S) (wrap16 v))) (wrap32 (is_have S + 1)))
     = is_have S + 1.
Proof.
  intros S v (N & D & H & AL & B) Hlt Hv.
  set (L := arr_set (is_lens S) (is_have S) (wrap16 v)).
  assert (Ew : wrap32 (is_have S + 1) = is_have S + 1) by (try apply wrap32_id; lia).
  rewrite Ew. unfold CLI.
  change (is_nlen (iset_have (iset_lens S L) (is_have S + 1))) with (is_nlen S).
  change (is_ndist (iset_have (iset_lens S L) (is_have S + 1))) with (is_ndist S).
  change (is_have (iset_have (iset_lens S L) (is_have S + 1))) with (is_have S + 1).
  change (is_lens (iset_have (iset_lens S L) (is_have S + 1))) with L.
  assert (LL : arr_len L = 320) by (unfold L; rewrite arr_len_set; exact AL).
  split; [| reflexivity].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact LL|].
  intros i Hi. unfold L. rewrite arr_get_set.
  destruct ((is_have S =? i) && arr_inb (is_lens S) (is_have S)) eqn:X.
  - rewrite wrap16_id by lia. lia.
  - apply andb_false_iff in X. destruct X as [X|X].
    + apply Z.eqb_neq in X. apply B. lia.
    + exfalso. assert (I : arr_inb (is_lens S) (is_have S) = true) by (apply arr_inb_spec; lia). congruence.
Qed.

Lemma CLI_rep : forall S lens' copy, CLI S -> 1 <= copy -> is_have S + copy <= is_nlen S + is_ndist S ->
  arr_len lens' = arr_len (is_lens S) ->
  (forall i, 0 <= arr_get (is_lens S) i <= 15 \/ is_have S <= i < is_have S + copy -> 0 <= arr_get lens' i <= 15) ->
  CLI (iset_have (iset_lens S lens') (is_have S + copy)).
Proof.
  intros S lens' copy (N & D & H & AL & B) Hc Hle L1 L2. unfold CLI.
  change (is_nlen (iset_have (iset_lens S lens') (is_have S + copy))) with (is_nlen S).
  change (is_ndist (iset_have (iset_lens S lens') (is_have S + copy))) with (is_ndist S).
  change (is_have (iset_have (iset_lens S lens') (is_have S + copy))) with (is_have S + copy).
  change (is_lens (iset_have (iset_lens S lens') (is_have S + copy))) with lens'.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  intros i Hi. apply L2. destruct (Z_lt_le_dec i (is_have S)); [left; apply B; lia | right; lia].
Qed.

Lemma CLI_body : forall w c w', CLI (w_s w) -> is_mode (w_s w) = CODELENS ->
  is_have (w_s w) < is_nlen (w_s w) + is_ndist (w_s w) -> codelens_body w = ARun c w' ->
  FR w w' /\ (c = true -> is_mode (w_s w') = CODELENS /\ CLI (w_s w') /\ is_have (w_s w) + 1 <= is_have (w_s w'))
  /\ (c = false -> is_mode (w_s w') = BAD).
Proof.
  intros w c w' C Hm Hlt E. pose proof C as (N & D & H & AL & B).
  unfold codelens_body in E.
  apply bind_arun in E. destruct E as (s0 & w0 & E0 & E). unfold gs in E0. injection E0 as <- <-. cbv beta in E.
  apply bind_arun in E. destruct E as (here & w1 & E1 & E).
  unfold DECODE1 in E1. destruct (decode_k_entry _ _ _ _ _ _ _ E1) as (_ & F1). clear E1.
  pose proof (FR_of_BFr _ _ F1) as G1. destruct F1 as (S1 & _).
  destruct w1 as [s1 c1 r1]. cbn [w_s] in S1. subst s1.
  pose proof (code_val_bound here) as VB.
  destruct (Z.ltb_spec (code_val here) 16) as [V16|V16]; cbv beta iota in E.
  - cbv [abind DROPBITS ur gs set_lens us aret wset_r wset_s] in E. cbn [w_s w_c w_r] in E.
    injection E as <- <-.
    destruct (CLI_set1 (w_s w) (code_val here) C Hlt ltac:(lia)) as (X1 & X2).
    split; [apply (FR_trans _ _ _ G1); unfold FR; repeat split|].
    split; [intros _ | intros X; discriminate X].
    split; [exact Hm|]. split; [exact X1|].
    match goal with |- _ <= is_have ?t => assert (G : is_have t = is_have (w_s w) + 1) by exact X2 end. lia.
  - apply bind_arun in E. destruct E as (lc & w2 & E2 & E).
    assert (BLK : FR (mkW (w_s w) c1 r1) w2 /\ ((lc = None /\ is_mode (w_s w2) = BAD)
              \/ (exists len copy, lc = Some (len, copy) /\ 0 <= len <= 15 /\ 1 <= copy <= 138 /\ w_s w2 = w_s w))).
    { destruct (Z.eqb_spec (code_val here) 16) as [V1|V1]; cbv beta iota in E2.
      - apply bind_arun in E2. destruct E2 as (x3 & w3 & E3 & E2). unfold NEEDBITS in E3.
        pose proof (needbits_frame _ _ _ _ _ E3) as F3. pose proof (FR_of_BFr _ _ F3) as G3. destruct F3 as (S3 & _).
        destruct w3 as [s3 c3 r3]. cbn [w_s] in S3. subst s3. clear E3.
        cbv [abind DROPBITS ur gs gr BITS wset_r wset_s aret] in E2. cbn [w_s w_c w_r] in E2.
        destruct (Z.eqb_spec (is_have (w_s w)) 0) as [H0|H0]; cbv beta iota in E2.
        + cbv [go_bad set_msg set_mode uc us abind aret wset_c wset_s] in E2. cbn [w_s w_c w_r] in E2.
          injection E2 as <- <-.
          split; [apply (FR_trans _ _ _ G3); unfold FR; repeat split|]. left. split; reflexivity.
        + injection E2 as <- <-.
          split; [apply (FR_trans _ _ _ G3); unfold FR; repeat split|]. right.
          match goal with |- context [BITSv ?h 2] => pose proof (BITSv_bound h 2 ltac:(lia)) as BV end.
          change (2 ^ 2) with 4 in BV.
          eexists; eexists. split; [reflexivity|]. split; [apply B; lia|]. split; [lia | reflexivity].
      - destruct (Z.eqb_spec (code_val here) 17) as [V2|V2]; cbv beta iota in E2.
        + apply bind_arun in E2. destruct E2 as (x3 & w3 & E3 & E2). unfold NEEDBITS in E3.
          pose proof (needbits_frame _ _ _ _ _ E3) as F3. pose proof (FR_of_BFr _ _ F3) as G3. destruct F3 as (S3 & _).
          destruct w3 as [s3 c3 r3]. cbn [w_s] in S3. subst s3. clear E3.
          cbv [abind DROPBITS ur gs gr BITS wset_r wset_s aret] in E2. cbn [w_s w_c w_r] in E2. injection E2 as <- <-.
          split; [apply (FR_trans _ _ _ G3); unfold FR; repeat split|]. right.
          match goal with |- context [BITSv ?h 3] => pose proof (BITSv_bound h 3 ltac:(lia)) as BV end.
          change (2 ^ 3) with 8 in BV.
          eexists; eexists. split; [reflexivity|]. split; [lia|]. split; [lia | reflexivity].
        + apply bind_arun in E2. destruct E2 as (x3 & w3 & E3 & E2). unfold NEEDBITS in E3.
          pose proof (needbits_frame _ _ _ _ _ E3) as F3. pose proof (FR_of_BFr _ _ F3) as G3. destruct F3 as (S3 & _).
          destruct w3 as [s3 c3 r3]. cbn [w_s] in S3. subst s3. clear E3.
          cbv [abind DROPBITS ur gs gr BITS wset_r wset_s aret] in E2. cbn [w_s w_c w_r] in E2. injection E2 as <- <-.
          split; [apply (FR_trans _ _ _ G3); unfold FR; repeat split|]. right.
          match goal with |- context [BITSv ?h 7] => pose proof (BITSv_bound h 7 ltac:(lia)) as BV end.
          change (2 ^ 7) with 128 in BV.
          eexists; eexists. split; [reflexivity|]. split; [lia|]. split; [lia | reflexivity]. }
    destruct BLK as (G2 & [(-> & M2) | (len & copy & -> & HL & HC & S2)]).
    + cbv [aret] in E. injection E as <- <-. split; [exact (FR_trans _ _ _ G1 G2)|].
      split; [intros X; discriminate X | intros _; exact M2].
    + destruct w2 as [s2 c2 r2]. cbn [w_s] in S2. subst s2.
      cbv beta iota in E. cbv [abind gs] in E. cbn [w_s w_c w_r] in E.
      destruct (Z.ltb_spec (is_nlen (w_s w) + is_ndist (w_s w)) (is_have (w_s w) + copy)) as [OV|OK];
        cbv beta iota in E.
      * cbv [go_bad set_msg set_mode uc us abind aret wset_c wset_s] in E. cbn [w_s w_c w_r] in E. injection E as <- <-.
        split; [apply (FR_trans _ _ _ G1), (FR_trans _ _ _ G2); unfold FR; repeat split|].
        split; [intros X; discriminate X | intros _; reflexivity].
      * destruct (lens_repeat_run copy len (w_s w) c2 r2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HL)
          as (lens' & Elr & L1 & L2 & L3).
        rewrite Elr in E. cbv [aret] in E. injection E as <- <-.
        split; [apply (FR_trans _ _ _ G1), (FR_trans _ _ _ G2); unfold FR; repeat split|].
        split; [intros _ | intros X; discriminate X].
        split; [exact Hm|]. split; [exact (CLI_rep (w_s w) lens' copy C ltac:(lia) ltac:(lia) L1 L2)|].
        match goal with |- _ <= is_have ?t => change (is_have t) with (is_have (w_s w) + copy) end. lia.
Qed.

Lemma CLI_while : forall k w w', CLI (w_s w) -> is_mode (w_s w) = CODELENS -> codelens_while k w = ARun tt w' ->
  FR w w' /\ (is_mode (w_s w') = BAD \/ (is_mode (w_s w') = CODELENS /\ CLI (w_s w')
     /\ (is_nlen (w_s w) + is_ndist (w_s w) <= is_have (w_s w') \/ is_have (w_s w) + Z.of_nat k <= is_have (w_s w')))).
Proof.
  induction k as [|k IH]; intros w w' C Hm E.
  - cbn [codelens_while] in E. unfold aret in E. injection E as <-. split; [apply FR_refl|]. right.
    split; [exact Hm|]. split; [exact C|]. right. cbn [Z.of_nat]. lia.
  - cbn [codelens_while] in E. apply bind_arun in E. destruct E as (s0 & w0 & E0 & E). unfold gs in E0.
    injection E0 as <- <-. cbv beta in E.
    destruct (Z.ltb_spec (is_have (w_s w)) (is_nlen (w_s w) + is_ndist (w_s w))) as [Lt|Ge]; cbv beta iota in E.
    + apply bind_arun in E. destruct E as (c & w1 & E1 & E).
      destruct (CLI_body w c w1 C Hm Lt E1) as (F1 & T1 & B1).
      destruct c.
      * destruct (T1 eq_refl) as (M1 & C1 & H1).
        destruct (IH w1 w' C1 M1 E) as (F2 & R2).
        split; [exact (FR_trans _ _ _ F1 F2)|].
        destruct F1 as (_ & _ & _ & _ & _ & _ & N1 & D1 & _).
        destruct R2 as [R2 | (M2 & C2 & [R2 | R2])]; [left; exact R2 | right | right].
        -- split; [exact M2|]. split; [exact C2|]. left. lia.
        -- split; [exact M2|]. split; [exact C2|]. right. rewrite Nat2Z.inj_succ. lia.
      * unfold aret in E. injection E as <-. split; [exact F1|]. left. exact (B1 eq_refl).
    + unfold aret in E. injection E as <-. split; [apply FR_refl|]. right.
      split; [exact Hm|]. split; [exact C|]. left. lia.
Qed.

(** The two table builds, when every code length has been read (       's [tab_ok_of_shape], as in his
    [P_CODELENS]). *)
Lemma cl_tables : forall s ret1 tbl1 next1 lb1 work1 ret2 tbl2 next2 db2 work2,
  CLI s -> is_have s = is_nlen s + is_ndist s ->
  arr_len (is_codes s) = 1444 -> arr_len (is_work s) = 288 ->
  inflate_table LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s) = (ret1, tbl1, next1, lb1, work1) ->
  ret1 = 0 ->
  inflate_table DISTS (is_lens s) (is_nlen s) (is_ndist s) tbl1 next1 6 work1 = (ret2, tbl2, next2, db2, work2) ->
  ret2 = 0 ->
  tab_ok LENS (cat tbl2 (CDyn 0)) lb1 next1 = true /\ tab_ok DISTS (cat tbl2 (CDyn next1)) db2 (next2 - next1) = true.
Proof.
  intros s ret1 tbl1 next1 lb1 work1 ret2 tbl2 next2 db2 work2 (QN & QD & QH & AL & QL15) HVE Acodes Awork IT1 R1 IT2 R2.
  pose proof (inflate_table_lengths LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s)) as LEN1.
  cbv zeta in LEN1.
  pose proof (tab_ok_of_shape LENS (is_lens s) 0 (is_nlen s) (is_codes s) 0 9 (is_work s) ltac:(lia)
                ltac:(intros i Hi; rewrite Z.add_0_l; apply QL15; lia)
                ltac:(intros X; discriminate X) ltac:(intros X; discriminate X) ltac:(lia) ltac:(lia)
                ltac:(cbn [it_room]; unfold ENOUGH_LENS; rewrite Acodes; lia) ltac:(rewrite Awork; lia)) as TS1.
  rewrite IT1 in LEN1, TS1. cbn [fst snd] in LEN1, TS1. destruct LEN1 as [LT1 LW1].
  destruct (TS1 R1) as (TL1 & BL1 & NX1 & _ & OUT1). cbn [it_room] in NX1. unfold ENOUGH_LENS in NX1.
  pose proof (inflate_table_lengths DISTS (is_lens s) (is_nlen s) (is_ndist s) tbl1 next1 6 work1) as LEN2.
  cbv zeta in LEN2.
  pose proof (tab_ok_of_shape DISTS (is_lens s) (is_nlen s) (is_ndist s) tbl1 next1 6 work1 ltac:(lia)
                ltac:(intros i Hi; apply QL15; lia)
                ltac:(intros X; discriminate X) ltac:(intros _; lia) ltac:(lia) ltac:(lia)
                ltac:(cbn [it_room]; unfold ENOUGH_DISTS; rewrite LT1, Acodes; lia)
                ltac:(rewrite LW1, Awork; lia)) as TS2.
  rewrite IT2 in TS2. cbn [fst snd] in TS2.
  destruct (TS2 R2) as (TD2 & BD2 & NX2 & _ & OUT2).
  split; [| exact TD2].
  apply (tab_ok_ext LENS (cat tbl1 (CDyn 0))). 2:{ replace next1 with (next1 - 0) by lia. exact TL1. }
  intros i Hi. Transparent cat. unfold cat. apply OUT2. lia.
Qed.

End RtBudS.
