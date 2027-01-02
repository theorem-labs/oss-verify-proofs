(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YM02.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YM02.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YM02.v for ffmpeg_AV_CODEC_ID_ANULL_DEC_fuzzer, with its module paths changed, and a `Proof using` line added to its proofs (Rocq's own suggestions), so that .vos builds skip them. *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer/proofs/lib/ProofKit/Reusable/YM02.v: its cpath_ibind_inv, renamed yields_ibind_inv and restated for yields. *)
(* The model's malloc above the mmap threshold returns slot 0 of a fresh mmapped group (sizeclass 63) whose
   reserved tail is under one page: maplen = page_round (n + IB + UNIT) / 4096 and the offset is at most the slack.
   WF bounds reserved only for size-class groups, so aligned_alloc's set_size (32-bit reserved) needs this. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
YO0i YO0f YO0g YO0b YO0s YO0x.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
YO05 YN03 YN2c YN2f.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Lemma yields_ibind_inv {A B} : forall (t : itree astate A) (f : A -> itree astate B) tr b,
  yields (ibind t f) tr b -> exists tr1 a tr2, tr = tr1 ++ tr2 /\ yields t tr1 a /\ yields (f a) tr2 b.
Proof.
induction t as [a' | q s k IH | e]; intros f tr b H; cbn in H.
- exists [], a', tr. cbn. auto.
- destruct tr as [|[q' z] tr]; [destruct H|]. destruct H as (-> & Hc & H).
  destruct (IH z f tr b H) as (tr1 & a & tr2 & -> & H1 & H2).
  exists ((q, z) :: tr1), a, tr2. cbn. auto.
- destruct tr; destruct H.
Qed.

Definition big_slot (n : Z) (r : option sptr * astate) : Prop :=
  match fst r with
  | None => True
  | Some q => exists g am fr, MT (snd r) g = Some (MUsed am) /\ am_last am = 0 /\ am_sc am = 63 /\
      ss_fr (nth_slot am 0) = Some fr /\ fr_kind fr = FUser /\ fr_n fr = n /\ q = frame_ptr am 0 fr /\
      0 <= reserved_of am fr < 4096
  end.

Section a. Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.
Lemma malloc_big_slot : forall A n, WF A -> MMAP_THRESHOLD <= n < 2 ^ 62 -> itok (malloc n A) (big_slot n).
Proof.
intros A n HW Hn.
apply itok_intro; [apply malloc_safe; [exact HW | unfold MMAP_THRESHOLD in Hn; lia] | apply malloc_reqs_ok; [exact HW | unfold MMAP_THRESHOLD in Hn; lia] |].
intros tr [[q|] A'] Hy; unfold big_slot; cbn [fst snd]; [|exact I].
rewrite (malloc_direct_tree n A (proj2 (size_overflow_test n ltac:(unfold MMAP_THRESHOLD in Hn; lia))) (proj1 Hn)) in Hy.
destruct tr as [|[q' z] tr]; cbn in Hy; [contradiction|]. destruct Hy as (_ & _ & Hy).
destruct (negb (negb (z =? 0))).
- unfold ret in Hy. destruct tr; cbn in Hy; [discriminate | contradiction].
- rewrite dm_rest_eq in Hy. apply yields_ibind_inv in Hy as (tr1 & [og s'] & tr2 & _ & _ & H2).
  destruct og as [g|].
  2:{ rewrite dm_k_none in H2. destruct tr2 as [|[? ?] tr2]; cbn in H2; [contradiction|]. destruct H2 as (_ & _ & H2).
      destruct tr2; cbn in H2; [discriminate | contradiction]. }
  rewrite dm_k_some in H2. apply yields_ibind_inv in H2 as (tr3 & [p s6] & tr4 & _ & H3 & H4).
  destruct tr4; cbn in H4; [|contradiction]. injection H4 as -> ->.
  pose proof (dlen_facts n (proj1 Hn)) as (D1 & D2 & D3 & D4 & D5). unfold dlen, dm_len in *.
  set (ML := page_round (n + IB + UNIT)) in *.
  assert (EML : ML / 4096 * 4096 = ML) by (unfold PGSZ in D2; pose proof (Z.div_mod ML 4096 ltac:(lia)); lia).
  assert (ST : stride_of (dm_am (r0 A) n) = ML - UNIT).
  { unfold stride_of, dm_am. cbn [am_last am_maplen]. fold ML.
    rewrite (proj2 (Z.eqb_neq (ML / 4096) 0)) by (pose proof (Z.div_le_lower_bound ML 4096 32 ltac:(lia) ltac:(lia)); lia).
    cbn [Z.eqb andb negb]. lia. }
  set (slack := (stride_of (dm_am (r0 A) n) - IB - n) / UNIT).
  set (off0 := if slack =? 0 then 0 else Z.land (if 0 =? 0 then dm_ctr s' else 0 + 1) 255).
  assert (HS0 : 0 <= slack) by (unfold slack; rewrite ST; unfold IB, UNIT in *; apply Z.div_pos; lia).
  assert (HO0 : 0 <= off0 < 256).
  { unfold off0. destruct (slack =? 0); [lia|]. cbn.
    change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  pose proof (fold_off_ok slack off0 HS0 HO0) as FO.
  rewrite (enframe_eval (dm_A5 n A g s') g (dm_am (r0 A) n) 0 n (dm_ctr s') FUser 0 0) in H3.
  2:{ unfold dm_A5. unfold MT. cbn [st_metas set_mmap_counter]. apply MT_upd_same. }
  2:{ unfold dm_am. cbn. lia. }
  2:{ reflexivity. }
  2:{ exact FO. }
  destruct tr3; cbn in H3; [|contradiction]. unfold enframe_pure in H3. injection H3 as Hp Hs6.
  fold slack in Hp, Hs6. fold off0 in Hp, Hs6.
  set (off := fold_off slack off0) in *.
  set (rs := stride_of (dm_am (r0 A) n) - IB - UNIT * off - n) in *.
  set (hdr := if off =? 0 then (0 + (if 5 <=? rs then 5 else rs) * 32, stride_of (dm_am (r0 A) n) * 0 / UNIT) else (224, off)) in *.
  exists g, (upd_slot (dm_am (r0 A) n) 0 (mkSlot (Some hdr) (Some (mkFrame off n FUser)))), (mkFrame off n FUser).
  split; [rewrite <- Hs6; apply MT_upd_same|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [rewrite <- Hp; reflexivity|].
  unfold reserved_of. cbn [fr_off fr_n].
  change (stride_of (upd_slot (dm_am (r0 A) n) 0 (mkSlot (Some hdr) (Some (mkFrame off n FUser))))) with (stride_of (dm_am (r0 A) n)).
  assert (SL : slack = (ML - UNIT - IB - n) / UNIT) by (unfold slack; rewrite ST; reflexivity).
  rewrite SL in FO. rewrite ST. clearbody off. unfold IB, UNIT in *.
  assert (16 * ((ML - 16 - 4 - n) / 16) <= ML - 16 - 4 - n) by (apply Z.mul_div_le; lia).
  unfold PGSZ in D4. clear -FO H D3 D4. lia.
Qed.
End a.
Print Assumptions malloc_big_slot.
