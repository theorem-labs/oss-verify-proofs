(*         (J2-M1,           ): the session fold. A chain of flush events across calls ([EvChainS], M1Session),
   started from the header in the queue, whose last event is the final block, writes a body that STRICTLY decodes
   to the input the events tile ([m1_body_strict]). This is ZREmitBody.body_decodes over [EvChainS] instead of the
   one-call [EvChain]: [bwo_eq] keeps the bit stream ([bwo_eq_dst]) and the writer's well-formedness, which is all the
   one-call fold reads from its equalities. Each event is taken at its own configuration ([m1_ev_dec]), so the fold
   serves M3's level / strategy changes too. The two strict-decode statements are the landed
   Gap7Bridge.build_accepts_of_kraft_holds and EnoughFitsB14.enough_fits_capped_final. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Bridge OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.EnoughFitsB14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** What the fold reads of one event: sound at its own configuration, a compressing level, and the two tree-state
    bundles the one-call fold takes per event (ZREmitBody's [ZR_SpanGuard] / [ZR_DynEntry]). *)
Definition m1_ev_dec (wrap : Z) (done : list Z) (ev : FlushEv) : Prop :=
  EvOk (d_cfg (fe_s ev)) wrap done ev /\ 0 < dg_level (d_cfg (fe_s ev))
  /\ ZR_SpanGuard ev /\ ZR_DynEntry (d_ts (fe_s ev)).

Lemma m1_ev_dec_append : forall wrap done nd ev, m1_ev_dec wrap done ev -> m1_ev_dec wrap (done ++ nd) ev.
Proof.
  intros wrap done nd ev (HE & Hl & HS & HD). split; [apply evok_append; exact HE|]. auto.
Qed.

(** ** 1. [bwo_eq] *)

Lemma bwo_eq_refl : forall bw out, bwo_eq bw out bw out.
Proof. intros bw out. split; [reflexivity|]. split; intros H; exact H. Qed.

Lemma bwo_eq_trans : forall b1 o1 b2 o2 b3 o3, bwo_eq b1 o1 b2 o2 -> bwo_eq b2 o2 b3 o3 -> bwo_eq b1 o1 b3 o3.
Proof.
  intros b1 o1 b2 o2 b3 o3 (E1 & W1 & Y1) (E2 & W2 & Y2).
  split; [rewrite E2; exact E1|]. split; intros H; [exact (W2 (W1 H)) | exact (Y2 (Y1 H))].
Qed.

Lemma bwo_eq_dst : forall bw out bw' out', bwo_eq bw out bw' out' ->
  bytes_bits out ++ bw_stream bw = bytes_bits out' ++ bw_stream bw'.
Proof. intros bw out bw' out' (E & _ & _). symmetry. exact E. Qed.

Lemma bwo_eq_wf : forall bw out bw' out', bwo_eq bw out bw' out' -> bw_wf bw -> bw_wf bw'.
Proof. intros bw out bw' out' (_ & W & _) H. exact (W H). Qed.

Lemma bwo_eq_bytes : forall bw out bw' out', bwo_eq bw out bw' out' ->
  Forall (fun v => 0 <= v < 256) (out ++ bw_out bw) -> Forall (fun v => 0 <= v < 256) (out' ++ bw_out bw').
Proof. intros bw out bw' out' (_ & _ & Y) H. exact (Y H). Qed.

(** A call's entry drain is a [bwo_eq] step. *)
Lemma flush_pending_bwo : forall s, bw_wf (ts_bw (d_ts s)) ->
  bwo_eq (ts_bw (d_ts s)) (zs_out (d_strm s)) (ts_bw (d_ts (flush_pending s))) (zs_out (d_strm (flush_pending s))).
Proof.
  intros s Hwf. destruct (flush_pending_stream s Hwf) as (Ed & Hwf').
  split; [unfold dst_stream in Ed; exact Ed|]. split; [intros _; exact Hwf'|].
  intros Hb. apply Forall_app in Hb. destruct Hb as (Ho & Hq).
  destruct (flush_pending_bytes s Hq Ho) as (Ho' & Hq'). apply Forall_app. split; [exact Ho' | exact Hq'].
Qed.

(** Inside one call, SwStep's [EvChain] (equalities) is an [EvChainS]. *)
Lemma evchain_S : forall evs bw out avo bw' out' avo',
  EvChain evs bw out avo bw' out' avo' -> EvChainS evs bw out bw' out'.
Proof.
  induction evs as [|ev r IH]; intros bw out avo bw' out' avo' H; cbn [EvChain EvChainS] in *.
  - destruct H as (-> & -> & _). apply bwo_eq_refl.
  - destruct H as (Hb & Ho & _ & Hr). split; [rewrite Hb, Ho; apply bwo_eq_refl | exact (IH _ _ _ _ _ _ Hr)].
Qed.

(** ** 2. Along an [EvChainS] *)

Lemma evchainS_dst : forall evs bw out bw' out', EvChainS evs bw out bw' out' ->
  DstChain evs (bytes_bits out ++ bw_stream bw) (bytes_bits out' ++ bw_stream bw').
Proof.
  induction evs as [|ev r IH]; intros bw out bw' out' H; cbn [EvChainS DstChain] in *.
  - symmetry. apply bwo_eq_dst. exact H.
  - destruct H as (Hb & Hr). split.
    + unfold dst_stream. symmetry. apply bwo_eq_dst. exact Hb.
    + exact (IH _ _ _ _ Hr).
Qed.

Lemma evchainS_snoc : forall evs0 evf bw out bw' out',
  EvChainS (evs0 ++ [evf]) bw out bw' out' ->
  EvChainS evs0 bw out (ts_bw (d_ts (fe_s evf))) (zs_out (d_strm (fe_s evf)))
  /\ bwo_eq (ts_bw (d_ts (flush_block_only (fe_last evf) (fe_s evf))))
            (zs_out (d_strm (flush_block_only (fe_last evf) (fe_s evf)))) bw' out'.
Proof.
  induction evs0 as [|e evs0 IH]; intros evf bw out bw' out' HC.
  - cbn [app EvChainS] in HC. destruct HC as (Hb & HC). cbn [EvChainS] in HC |- *. split; [exact Hb | exact HC].
  - cbn [app EvChainS] in HC. destruct HC as (Hb & HC). destruct (IH _ _ _ _ _ HC) as (H1 & H2).
    split; [cbn [EvChainS]; split; [exact Hb | exact H1] | exact H2].
Qed.

Lemma evchainS_app : forall e1 e2 bw out bw1 out1 bw2 out2,
  EvChainS e1 bw out bw1 out1 -> EvChainS e2 bw1 out1 bw2 out2 -> EvChainS (e1 ++ e2) bw out bw2 out2.
Proof.
  induction e1 as [|ev e1 IH]; intros e2 bw out bw1 out1 bw2 out2 H1 H2.
  - cbn [app]. destruct e2 as [|ev2 e2]; cbn [EvChainS] in H1, H2 |- *.
    + exact (bwo_eq_trans _ _ _ _ _ _ H1 H2).
    + destruct H2 as (Hb & Hr). split; [exact (bwo_eq_trans _ _ _ _ _ _ H1 Hb) | exact Hr].
  - cbn [app EvChainS] in H1 |- *. destruct H1 as (Hb & Hr). split; [exact Hb | exact (IH _ _ _ _ _ _ _ Hr H2)].
Qed.

Lemma evchainS_bytes : forall evs bw out bw' out', EvChainS evs bw out bw' out' ->
  Forall (fun v => 0 <= v < 256) (out ++ bw_out bw) -> Forall (fun v => 0 <= v < 256) (out' ++ bw_out bw').
Proof.
  induction evs as [|ev r IH]; intros bw out bw' out' H Hb; cbn [EvChainS] in H.
  - exact (bwo_eq_bytes _ _ _ _ H Hb).
  - destruct H as (He & Hr). apply (IH _ _ _ _ Hr).
    pose proof (bwo_eq_bytes _ _ _ _ He Hb) as Hs. apply Forall_app in Hs. destruct Hs as (Ho & Hq).
    destruct (flush_block_only_bytes (fe_last ev) (fe_s ev) Hq Ho) as (Ho' & Hq').
    apply Forall_app. split; [exact Ho' | exact Hq'].
Qed.

Lemma chain_bitsS : forall wrap done evs bw out bw' out',
  Forall (m1_ev_dec wrap done) evs ->
  Forall (fun e => fe_last e = 0) evs ->
  Forall (fun b => 0 <= b < 256) done ->
  EvChainS evs bw out bw' out' ->
  bw_wf bw ->
  exists deltas, Forall2 (EvBits done) evs deltas /\ bw_wf bw'.
Proof.
  intros wrap done evs; induction evs as [|ev evs IH]; intros bw out bw' out' HO H0 Hbytes HC Hwf.
  - cbn [EvChainS] in HC. exists []. split; [constructor | exact (bwo_eq_wf _ _ _ _ HC Hwf)].
  - cbn [EvChainS] in HC. destruct HC as (Hb & HC).
    destruct (Forall_inv HO) as (HE & Hl & HS & HD).
    destruct (event_bits (d_cfg (fe_s ev)) wrap done ev Hl HE HS HD Hbytes (bwo_eq_wf _ _ _ _ Hb Hwf))
      as (delta & Hdst & Hwf' & HB0 & _).
    destruct (IH _ _ _ _ (Forall_inv_tail HO) (Forall_inv_tail H0) Hbytes HC Hwf') as (deltas & HF2 & Hwfend).
    exists (delta :: deltas). split; [|exact Hwfend].
    constructor; [apply HB0; exact (Forall_inv H0) | exact HF2].
Qed.

(** ** 3. The fold *)

(** A byte list whose bits start with a byte list's bits starts with that list. *)
Lemma bytes_bits_prefix : forall hdr xs r,
  Forall (fun b => 0 <= b < 256) hdr -> Forall (fun b => 0 <= b < 256) xs ->
  bytes_bits xs = bytes_bits hdr ++ r -> exists body, xs = hdr ++ body.
Proof.
  induction hdr as [|h hdr IH]; intros xs r Hh Hx E.
  - exists xs. reflexivity.
  - destruct xs as [|x xs].
    + exfalso. pose proof (f_equal (@length bool) E) as L.
      rewrite length_app, bytes_bits_length, bytes_bits_cons, length_app, byte_bits_length in L. cbn in L. lia.
    + rewrite !bytes_bits_cons, <- app_assoc in E.
      pose proof (f_equal (read_bits 8%nat) E) as R.
      rewrite (read_bits_byte_bits x _ (Forall_inv Hx)), (read_bits_byte_bits h _ (Forall_inv Hh)) in R.
      injection R as -> E'.
      destruct (IH xs r (Forall_inv_tail Hh) (Forall_inv_tail Hx) E') as (body & ->).
      exists body. reflexivity.
Qed.

Theorem m1_fold_strict : forall wrap done evs0 evf hdr bwE outE,
  Forall (m1_ev_dec wrap done) (evs0 ++ [evf]) ->
  Forall (fun b => 0 <= b < 256) done ->
  Forall (fun b => 0 <= b < 256) hdr ->
  Forall (fun e => fe_last e = 0) evs0 -> fe_last evf = 1 ->
  EvChainS (evs0 ++ [evf]) (mkBW hdr 0 0) [] bwE outE ->
  EvTile (evs0 ++ [evf]) 0 (zlen done) ->
  bw_valid bwE = 0 ->
  exists body, outE ++ bw_out bwE = hdr ++ body /\ Forall (fun b => 0 <= b < 256) body
    /\ m1_body_strict body done.
Proof.
  intros wrap done evs0 evf hdr bwE outE HO Hbytes Hhb H0s Hl1 HC HT HvE.
  assert (HbE : Forall (fun v => 0 <= v < 256) (outE ++ bw_out bwE))
    by (exact (evchainS_bytes _ _ _ _ _ HC Hhb)).
  assert (Hwf0 : bw_wf (mkBW hdr 0 0)).
  { unfold bw_wf. cbn [bw_valid bw_buf]. change Buf_size with 16. change (2 ^ 0) with 1. lia. }
  apply Forall_app in HO. destruct HO as [HO0 HOf]. apply Forall_inv in HOf.
  destruct HOf as (HEf & Hlf & HSf & HDf).
  destruct (evchainS_snoc _ _ _ _ _ _ HC) as (HC0 & Hend).
  rewrite Hl1 in Hend.
  destruct (chain_bitsS wrap done evs0 _ _ _ _ HO0 H0s Hbytes HC0 Hwf0) as (deltas0 & HF2 & Hwfm).
  destruct (event_bits (d_cfg (fe_s evf)) wrap done evf Hlf HEf HSf HDf Hbytes Hwfm)
    as (deltaf & Hdstf & Hwff & _ & HB1).
  destruct (HB1 Hl1) as (HFin & Hmod).
  rewrite Hl1 in Hdstf, Hmod, Hwff.
  (* the two ends of the dst chain *)
  assert (Ed0 : bytes_bits [] ++ bw_stream (mkBW hdr 0 0) = bytes_bits hdr).
  { unfold bw_stream. cbn [bw_out bw_valid bw_buf]. rewrite zwrite_0, app_nil_r. reflexivity. }
  assert (Emid : dst_stream (fe_s evf) = bytes_bits hdr ++ concat deltas0).
  { rewrite <- Ed0. unfold dst_stream. exact (dstchain_concat _ _ _ _ _ HF2 (evchainS_dst _ _ _ _ _ HC0)). }
  assert (Edend : bytes_bits outE ++ bw_stream bwE = dst_stream (fe_s evf) ++ deltaf).
  { rewrite <- Hdstf. unfold dst_stream. symmetry. exact (bwo_eq_dst _ _ _ _ Hend). }
  (* the writer is byte-aligned at the end *)
  assert (EbwE : bw_stream bwE = bytes_bits (bw_out bwE)).
  { unfold bw_stream. rewrite HvE, zwrite_0. apply app_nil_r. }
  assert (Eall : bytes_bits (outE ++ bw_out bwE) = bytes_bits hdr ++ (concat deltas0 ++ deltaf)).
  { rewrite bytes_bits_app, <- EbwE, Edend, Emid, <- app_assoc. reflexivity. }
  destruct (bytes_bits_prefix hdr (outE ++ bw_out bwE) _ Hhb HbE Eall) as (body & Eend).
  assert (Ebits : bytes_bits body = concat deltas0 ++ deltaf).
  { rewrite Eend, bytes_bits_app in Eall. exact (app_inv_head _ _ _ Eall). }
  assert (Hpar : ((length (bytes_bits hdr) + (length (concat deltas0) + length deltaf)) mod 8 = 0)%nat).
  { rewrite Hdstf, Emid, <- app_assoc, !length_app in Hmod. exact Hmod. }
  assert (HDCn : DstChain (evs0 ++ [evf]) (bytes_bits hdr) ((bytes_bits hdr ++ concat deltas0) ++ deltaf)).
  { pose proof (evchainS_dst _ _ _ _ _ HC) as HD. rewrite Ed0, Edend, Emid in HD. exact HD. }
  destruct (dec_blocks evs0 evf deltas0 deltaf done 0 (zlen done) (bytes_bits hdr) HF2 HFin HDCn HT Hpar)
    as (rem & _ & HdecsG & Hrlen).
  pose proof (HdecsG Gap7Bridge.build_accepts_of_kraft_holds EnoughFitsB14.enough_fits_capped_final) as Hdecs.
  change (Z.to_nat 0) with 0%nat in Hdecs. rewrite firstn_O in Hdecs.
  assert (Efn : firstn (Z.to_nat (zlen done)) done = done).
  { unfold zlen. rewrite Nat2Z.id. apply firstn_all. }
  rewrite Efn in Hdecs.
  exists body. split; [exact Eend|].
  split; [rewrite Eend in HbE; apply Forall_app in HbE; exact (proj2 HbE)|].
  exists rem. split; [|exact Hrlen]. rewrite Ebits. exact Hdecs.
Qed.
