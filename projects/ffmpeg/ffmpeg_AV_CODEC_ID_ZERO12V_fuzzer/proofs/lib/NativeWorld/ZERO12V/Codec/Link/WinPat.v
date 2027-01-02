(* SPDX-License-Identifier: MIT *)
(* WinPat: symbolic-memory patterns that fit a memory except on a set of addresses (a "hole"), and the symbolic
   store under that weakening.

   A call outcome that rewrites a window of a region (av_frame_move_ref: the 424 bytes of both frames; the decode
   success outcome: the written frame fields) is described by a pattern computed in steps: chunks replaced first,
   then sstores.  The intermediate patterns need not fit the RETURNED memory (a chunk put in by the first step can be
   wrong on the bytes a later sstore rewrites), so the induction invariant is mem_okh: every chunk is right on every
   byte outside the hole H.  sstore_okh: a store whose new chunk is right in the memory shrinks the hole by the
   stored window.  When the hole is empty, mem_okh is mem_ok.  All lemmas are over one fixed memory m (the returned
   one); the call-state memory enters only through sub_okh (a chunk, or a piece of one cut by cut_chunks, moved
   to another memory that agrees on its bytes).  Generic: no address, no decoder fact. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06.
Import ListNotations.
Open Scope Z_scope.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).

Definition chunk_okh (E : env) (m : word -> option byte) (base : Z) (H : Z -> Prop) (c : chunk) : Prop :=
  forall i, 0 <= i < c_len c -> ~ H (base + c_off c + i) ->
  exists b, cbyte zsegs E (base + c_off c) (c_val c) i = Some b /\ mbyte zsegs m (base + c_off c + i) = Some b.
Definition region_okh (E : env) (m : word -> option byte) (H : Z -> Prop) (r : YP09.region) : Prop :=
  let base := base_val E (r_base r) in
  0 <= base + r_lo r /\ base + r_hi r <= 2 ^ 64 /\
  (forall o, r_wlo r <= o < r_whi r -> writable_at zsegs m (base + o)) /\
  Forall (chunk_okh E m base H) (r_chunks r).
Definition mem_okh (E : env) (m : word -> option byte) (H : Z -> Prop) (rs : smem) : Prop :=
  regions_wf rs = true /\ Forall (region_okh E m H) rs /\ pairwise_disjoint E rs.

Lemma chunk_ok_h : forall E m b H c, chunk_ok zsegs E m b c -> chunk_okh E m b H c.
Proof. intros E m b H c Hc i Hi _. exact (Hc i Hi). Qed.
Lemma chunk_okh_ok : forall E m b H c, chunk_okh E m b H c ->
  (forall i, 0 <= i < c_len c -> ~ H (b + c_off c + i)) -> chunk_ok zsegs E m b c.
Proof. intros E m b H c Hc Hn i Hi. exact (Hc i Hi (Hn i Hi)). Qed.
Lemma chunk_okh_mono : forall E m b H H' c, (forall x, H x -> H' x) -> chunk_okh E m b H c -> chunk_okh E m b H' c.
Proof. intros E m b H H' c HH Hc i Hi Hn. apply (Hc i Hi). intros X. exact (Hn (HH _ X)). Qed.

Lemma mem_ok_h : forall E m H rs, mem_ok zsegs E m rs -> mem_okh E m H rs.
Proof.
intros E m H rs (Hw & Ho & Hp). split; [exact Hw|]. split; [|exact Hp].
rewrite Forall_forall in Ho |- *. intros r Hr. destruct (Ho r Hr) as (R1 & R2 & R3 & R4).
split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
rewrite Forall_forall in R4 |- *. intros c Hc. exact (chunk_ok_h _ _ _ _ _ (R4 c Hc)).
Qed.
Lemma mem_okh_ok : forall E m H rs, mem_okh E m H rs -> (forall x, ~ H x) -> mem_ok zsegs E m rs.
Proof.
intros E m H rs (Hw & Ho & Hp) HN. split; [exact Hw|]. split; [|exact Hp].
rewrite Forall_forall in Ho |- *. intros r Hr. destruct (Ho r Hr) as (R1 & R2 & R3 & R4).
split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
rewrite Forall_forall in R4 |- *. intros c Hc. exact (chunk_okh_ok _ _ _ _ _ (R4 c Hc) (fun i _ => HN _)).
Qed.
Lemma mem_okh_mono : forall E m H H' rs, (forall x, H x -> H' x) -> mem_okh E m H rs -> mem_okh E m H' rs.
Proof.
intros E m H H' rs HH (Hw & Ho & Hp). split; [exact Hw|]. split; [|exact Hp].
rewrite Forall_forall in Ho |- *. intros r Hr. destruct (Ho r Hr) as (R1 & R2 & R3 & R4).
split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
rewrite Forall_forall in R4 |- *. intros c Hc. exact (chunk_okh_mono _ _ _ _ _ _ HH (R4 c Hc)).
Qed.

(* ---------- sub-chunks: a chunk c' that describes some of the bytes of c, with the same contents ---------- *)
Definition sub_of (c' c : chunk) : Prop :=
  c_off c <= c_off c' /\ c_off c' + c_len c' <= c_off c + c_len c /\
  forall E base i, 0 <= i < c_len c' ->
    cbyte zsegs E (base + c_off c') (c_val c') i = cbyte zsegs E (base + c_off c) (c_val c) (c_off c' - c_off c + i).
Lemma sub_refl : forall c, sub_of c c.
Proof.
intros c. split; [lia|]. split; [lia|]. intros E base i _. replace (c_off c - c_off c + i) with i by lia. reflexivity.
Qed.
(* THE TRANSFER LEMMA: a sub-chunk of a chunk that is right outside H, in a memory that agrees on its bytes, is right
   outside H' wherever H' excludes H *)
Lemma sub_okh : forall E m m' base H H' c c', chunk_okh E m base H c -> sub_of c' c ->
  (forall i, 0 <= i < c_len c' -> ~ H' (base + c_off c' + i) ->
     ~ H (base + c_off c' + i) /\ mbyte zsegs m' (base + c_off c' + i) = mbyte zsegs m (base + c_off c' + i)) ->
  chunk_okh E m' base H' c'.
Proof.
intros E m m' base H H' c c' Hc (S1 & S2 & S3) Hx i Hi Hn.
destruct (Hx i Hi Hn) as (Hn0 & Hm).
assert (Hj : 0 <= c_off c' - c_off c + i < c_len c) by lia.
replace (base + c_off c' + i) with (base + c_off c + (c_off c' - c_off c + i)) in Hn0, Hm by lia.
destruct (Hc _ Hj Hn0) as (b & B1 & B2). exists b. split.
- rewrite (S3 E base i Hi). exact B1.
- replace (base + c_off c' + i) with (base + c_off c + (c_off c' - c_off c + i)) by lia. rewrite Hm. exact B2.
Qed.

(* every chunk cut_chunks leaves is a sub-chunk of an original one and lies outside the cut window *)
Lemma cut_sub : forall cs off n c', In c' (YP09.cut_chunks cs off n) ->
  exists c, In c cs /\ sub_of c' c /\ (forall i, 0 <= i < c_len c' -> ~ (off <= c_off c' + i < off + n)).
Proof.
induction cs as [|c cs IH]; intros off n c' Hin; cbn [YP09.cut_chunks] in Hin; [destruct Hin|].
destruct ((c_off c + c_len c <=? off) || (off + n <=? c_off c)) eqn:Hd.
- destruct Hin as [<-|Hin].
  + exists c. split; [left; reflexivity|]. split; [apply sub_refl|].
    apply orb_prop in Hd as [Hd|Hd]; apply Z.leb_le in Hd; intros i Hi; lia.
  + destruct (IH off n c' Hin) as (c0 & H1 & H2 & H3). exists c0. split; [right; exact H1 | split; assumption].
- apply orb_false_iff in Hd as [Hd1 Hd2]. apply Z.leb_gt in Hd1. apply Z.leb_gt in Hd2.
  apply in_app_iff in Hin as [Hin|Hin]; [|apply in_app_iff in Hin as [Hin|Hin]].
  + destruct (c_off c <? off) eqn:Hl; [|destruct Hin]. apply Z.ltb_lt in Hl.
    exists c. split; [left; reflexivity|]. unfold sub_of, c_len in Hd1, Hd2 |- *.
    destruct (c_val c) as [w v|l|l|d s l] eqn:Hcv; cbn [In] in Hin; [destruct Hin| | |];
      destruct Hin as [<-|[]]; cbn [c_off c_val cv_len] in *; unfold c_len in *; try rewrite Hcv in *; cbn [cv_len c_val c_off] in *.
    * split; [split; [lia|]; split; [lia|]|].
      { intros E base i Hi. reflexivity. }
      intros i Hi. lia.
    * split; [split; [lia|]; split; [lia|]|].
      { intros E base i Hi. cbn [cbyte]. f_equal. lia. }
      intros i Hi. lia.
    * split; [split; [lia|]; split; [lia|]|].
      { intros E base i Hi. cbn [cbyte]. do 2 f_equal. lia. }
      intros i Hi. lia.
  + destruct (off + n <? c_off c + c_len c) eqn:Hl; [|destruct Hin]. apply Z.ltb_lt in Hl.
    exists c. split; [left; reflexivity|]. unfold sub_of, c_len in Hd1, Hd2, Hl |- *.
    destruct (c_val c) as [w v|l|l|d s l] eqn:Hcv; cbn [In] in Hin; [destruct Hin| | |];
      destruct Hin as [<-|[]]; cbn [c_off c_val cv_len] in *; unfold c_len in *; try rewrite Hcv in *; cbn [cv_len c_val c_off] in *.
    * split; [split; [lia|]; split; [lia|]|].
      { intros E base i Hi. reflexivity. }
      intros i Hi. lia.
    * split; [split; [lia|]; split; [lia|]|].
      { intros E base i Hi. cbn [cbyte]. f_equal. lia. }
      intros i Hi. lia.
    * split; [split; [lia|]; split; [lia|]|].
      { intros E base i Hi. cbn [cbyte]. do 2 f_equal. lia. }
      intros i Hi. lia.
  + destruct (IH off n c' Hin) as (c0 & H1 & H2 & H3). exists c0. split; [right; exact H1 | split; assumption].
Qed.

(* chunks of a well-formed region lie in its extent *)
Lemma chunk_in_extent : forall E r c i, region_wf r = true -> In c (r_chunks r) -> 0 <= i < c_len c ->
  base_val E (r_base r) + r_lo r <= base_val E (r_base r) + c_off c + i < base_val E (r_base r) + r_hi r.
Proof.
intros E r c i Hw Hc Hi. apply region_wf_facts in Hw as (_ & _ & Wc).
pose proof (proj1 (forallb_forall _ _) Wc c Hc) as Hci. apply chunk_inside_facts in Hci. lia.
Qed.

Lemma all_disjoint_In : forall E r rs r', all_disjoint E r rs -> In r' rs -> extent_disjoint E r r'.
Proof.
intros E r rs. induction rs as [|x rs IH]; intros r' H Hin; [destruct Hin|].
cbn [all_disjoint] in H. destruct H as [H1 H2]. destruct Hin as [<-|Hin]; [exact H1 | exact (IH r' H2 Hin)].
Qed.
Lemma pairwise_disjoint_In : forall E rs r1 r2, pairwise_disjoint E rs -> In r1 rs -> In r2 rs -> r1 <> r2 ->
  extent_disjoint E r1 r2.
Proof.
intros E rs. induction rs as [|x rs IH]; intros r1 r2 H H1 H2 Hne; [destruct H1|].
cbn [pairwise_disjoint] in H. destruct H as [Ha Hp].
destruct H1 as [E1|H1]; destruct H2 as [E2|H2].
- exfalso. apply Hne. congruence.
- subst r1. exact (all_disjoint_In E x rs r2 Ha H2).
- subst r2. pose proof (all_disjoint_In E x rs r1 Ha H1) as D. unfold extent_disjoint in *. lia.
- exact (IH r1 r2 Hp H1 H2 Hne).
Qed.

(* ---------- THE STORE STEP ---------- *)
Lemma sstore_okh : forall E m H rs b off sz v rs',
  mem_okh E m H rs -> sstore rs b off sz v = Some rs' ->
  chunk_ok zsegs E m (base_val E b) (mkChunk off (CVal (N.of_nat (nbytes sz)) v)) ->
  mem_okh E m (fun x => H x /\ ~ (base_val E b + off <= x < base_val E b + off + Z.of_nat (nbytes sz))) rs'.
Proof.
intros E m H rs b off sz v rs' (Hwf & Hok & Hpd) Hs Hnew. unfold sstore in Hs.
set (n := Z.of_nat (nbytes sz)) in *. set (cv := CVal (N.of_nat (nbytes sz)) v) in *.
destruct (store_region_shape _ _ _ _ _ _ Hs) as (l1 & r & l2 & -> & -> & Hb & H1 & H2 & H3 & H4).
pose proof (nbytes_pos sz) as Hnb.
assert (Hn : c_len (mkChunk off cv) = n) by (unfold c_len, cv, n; cbn [c_val cv_len]; lia).
pose proof Hwf as Hwf0.
rewrite regions_wf_app in Hwf. apply andb_prop in Hwf as [W1 W2]. cbn [regions_wf] in W2. apply andb_prop in W2 as [Wr W2].
pose proof (region_wf_facts r Wr) as (Wlh & Ww & Wc).
apply Forall_app in Hok as [O1 O2]. apply Forall_cons_iff in O2 as [Or O2].
pose proof (pairwise_disjoint_split E l1 r l2 Hpd) as Hdis. rewrite Forall_forall in Hdis.
set (H' := fun x => H x /\ ~ (base_val E b + off <= x < base_val E b + off + n)).
assert (OTH : forall r', In r' (l1 ++ l2) -> region_wf r' = true -> region_okh E m H r' -> region_okh E m H' r').
{ intros r' Hin Hw' (R1 & R2 & R3 & R4). split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
  rewrite Forall_forall in R4 |- *. intros c Hc.
  apply (sub_okh E m m _ H H' c c (R4 c Hc) (sub_refl c)). intros i Hi Hn'. split; [|reflexivity].
  intros HH. apply Hn'. split; [exact HH|]. intros Hx.
  pose proof (chunk_in_extent E r' c i Hw' Hc Hi) as X. pose proof (Hdis r' Hin) as D. unfold extent_disjoint in D.
  rewrite Hb in D. lia. }
split; [|split].
- rewrite regions_wf_app, W1. cbn [regions_wf andb]. rewrite W2, andb_true_r.
  unfold region_wf in Wr |- *. unfold upd_region. cbn [r_lo r_hi r_wlo r_whi r_chunks].
  apply andb_prop in Wr as [Wa _]. rewrite Wa. cbn [andb forallb].
  apply andb_true_iff. split.
  + unfold chunk_inside. cbn [r_lo r_hi c_off]. rewrite Hn. repeat rewrite andb_true_iff. repeat split; apply Z.leb_le; lia.
  + change (forallb (chunk_inside r) (YP09.cut_chunks (r_chunks r) off n) = true). apply cut_chunks_inside. exact Wc.
- apply Forall_app. split.
  + rewrite Forall_forall in O1 |- *. intros r' Hr'. apply OTH; [apply in_or_app; left; exact Hr' | | exact (O1 r' Hr')].
    rewrite regions_wf_app in Hwf0. apply andb_prop in Hwf0 as [Q _]. exact (regions_wf_In _ _ Q Hr').
  + constructor.
    * destruct Or as (R1 & R2 & R3 & R4). unfold region_okh, upd_region. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks].
      split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. constructor.
      { apply chunk_ok_h. rewrite Hb. exact Hnew. }
      rewrite Forall_forall in R4 |- *. intros c' Hc'. destruct (cut_sub _ _ _ c' Hc') as (c & Hc & Hsub & Hout).
      apply (sub_okh E m m _ H H' c c' (R4 c Hc) Hsub). intros i Hi Hn'. split; [|reflexivity].
      intros HH. apply Hn'. split; [exact HH|]. rewrite <- Hb. specialize (Hout i Hi). lia.
    * rewrite Forall_forall in O2 |- *. intros r' Hr'. apply OTH; [apply in_or_app; right; exact Hr' | | exact (O2 r' Hr')].
      exact (regions_wf_In _ _ W2 Hr').
- eapply pairwise_disjoint_extents; [|exact Hpd]. symmetry. apply map_extent_upd.
Qed.
End NativeWorldImage.
