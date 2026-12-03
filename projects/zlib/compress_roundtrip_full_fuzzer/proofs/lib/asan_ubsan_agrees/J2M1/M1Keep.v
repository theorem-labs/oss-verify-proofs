(*         (J2-M1,           ): M1_keep at M1Session r5 (class SF0). One Z_NO_FLUSH / Z_FINISH call keeps m1_inv
   from each of the five states, and a Z_STREAM_END answer leaves an ended state:
   - init: the header (M1Hdr / M1Init) makes an open state, then the run (M1Run2);
   - open: the entry drain or the Z_BUF_ERROR corner (M1Frame), then the run;
   - closing: Z_NO_FLUSH is Z_STREAM_ERROR; Z_FINISH drains and writes the trailer (M1Close);
   - fin: drains; Z_STREAM_END once the queue is empty;
   - dead, or closing / fin given new bytes: every call fails, the state stays dead. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1After M1Status M1Run M1Run2 M1Entry M1Init M1Hdr.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma serr_not_end : Z_STREAM_ERROR <> Z_STREAM_END.
Proof. intros E. vm_compute in E. discriminate E. Qed.

Lemma berr_not_end : Z_BUF_ERROR <> Z_STREAM_END.
Proof. intros E. vm_compute in E. discriminate E. Qed.

Lemma app_not_nil : forall (l m : list Z), m <> [] -> l ++ m <> [].
Proof. intros l m H E. apply H. destruct l; [exact E | discriminate E]. Qed.

Lemma app_not_nil_l : forall (l m : list Z), l <> [] -> l ++ m <> [].
Proof. intros l m H E. apply H. destruct l; [reflexivity | discriminate E]. Qed.

(** A drain that leaves room drained the whole queue. *)
Lemma fp_drained : forall s, bw_valid (ts_bw (d_ts s)) = 0 -> 0 <= zs_availout (d_strm s) ->
  zs_availout (d_strm (flush_pending s)) <> 0 -> bw_out (ts_bw (d_ts (flush_pending s))) = [].
Proof.
  intros s Hv Ha Hne. revert Hne. unfold flush_pending, tr_flush_bits. cbv zeta. rewrite (bw_flush_valid0 _ Hv).
  (* the case splits read their terms off the goal: the drain's queue is spelled through [set_bw] there *)
  match goal with |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b) as [Hlt|Hge] end.
  - match goal with |- context [Z.eqb ?a 0] => destruct (Z.eqb_spec a 0) as [E0|E0] end;
      cbn [d_ts d_strm setD_ts setD_strm set_bw ts_bw bw_out zs_availout setZ_out setZ_availout setZ_totalout];
      intros Hne; exfalso; apply Hne; lia.
  - match goal with |- context [Z.eqb ?a 0] => destruct (Z.eqb_spec a 0) as [E0|E0] end;
      cbn [d_ts d_strm setD_ts setD_strm set_bw ts_bw bw_out zs_availout setZ_out setZ_availout setZ_totalout];
      intros Hne.
    + apply zlen_nil. apply Z.eqb_eq. exact E0.
    + apply skipn_all2. unfold zlen. rewrite Nat2Z.id. lia.
Qed.

(** ** 1. Frames of the FINISH_STATE states *)

Lemma m1_fin_ncr : forall wbits t fed ao, m1_fin wbits t fed ->
  m1_fin wbits (next_call_rt t (zs_in (d_strm t) ++ []) ao) fed.
Proof.
  intros wbits t fed ao (Hfr & Hfb & Hob & Hst & Hw & Hla & Hin & Hdn & Hv).
  repeat split; try assumption. cbn [next_call_rt setD_strm setZ_availout setZ_in d_strm zs_in]. rewrite Hin. reflexivity.
Qed.

Lemma m1_fin_lastflush : forall wbits t fed f, m1_fin wbits t fed -> m1_fin wbits (setD_lastflush f t) fed.
Proof. intros wbits t fed f (Hfr & Hfb & Hob & Hst & Hw & Hla & Hin & Hdn & Hv). repeat split; assumption. Qed.

Lemma m1_fin_fp : forall wbits t fed, m1_fin wbits t fed -> m1_fin wbits (flush_pending t) fed.
Proof.
  intros wbits t fed (Hfr & Hfb & Hob & Hst & Hw & Hla & Hin & Hdn & Hv).
  destruct (flush_pending_frame t) as (Els & Ecfg & Ewr & Estat & Ein & Edone & _).
  destruct (flush_pending_cat t Hv) as (Ecat & Hv').
  split; [rewrite Ecat; exact Hfr|]. split; [exact Hfb|]. split; [rewrite Ecat; exact Hob|].
  split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hw|]. split; [rewrite Els; exact Hla|].
  split; [rewrite Ein; exact Hin|]. split; [rewrite Edone; exact Hdn | exact Hv'].
Qed.

Lemma m1_closing_ncr : forall wbits t fed ao, m1_closing wbits t fed ->
  m1_closing wbits (next_call_rt t (zs_in (d_strm t) ++ []) ao) fed.
Proof.
  intros wbits t fed ao (hdr & evs0 & evf & Hh & Hst & Hw & Hla & Hin & H).
  exists hdr, evs0, evf. split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hla|].
  split; [cbn [next_call_rt setD_strm setZ_availout setZ_in d_strm zs_in]; rewrite Hin; reflexivity | exact H].
Qed.

Lemma m1_closing_fp : forall wbits t fed, m1_closing wbits t fed -> m1_closing wbits (flush_pending t) fed.
Proof.
  intros wbits t fed (hdr & evs0 & evf & Hh & Hst & Hw & Hla & Hin & Hdn & Hti & Hck & Hev & H0 & Hl1 & HC & HT & Hv
                      & Hfb).
  destruct (flush_pending_frame t) as (Els & Ecfg & Ewr & Estat & Ein & Edone & Ead & Etin & _).
  destruct (flush_pending_cat t Hv) as (Ecat & Hv').
  assert (Hbuf : bw_buf (ts_bw (d_ts (flush_pending t))) = bw_buf (ts_bw (d_ts t))) by exact (fp_bw0 t Hv).
  assert (Hbwo : bwo_eq (ts_bw (d_ts t)) (zs_out (d_strm t))
                        (ts_bw (d_ts (flush_pending t))) (zs_out (d_strm (flush_pending t)))).
  { split.
    - unfold bw_stream. rewrite Hv, Hv', !zwrite_0, !app_nil_r, <- !bytes_bits_app, Ecat. reflexivity.
    - split.
      + intros Hwf. unfold bw_wf in *. rewrite Hv', Hbuf. rewrite Hv in Hwf. exact Hwf.
      + intros Hb. rewrite Ecat. exact Hb. }
  exists hdr, evs0, evf.
  split; [exact Hh|]. split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hw|].
  split; [rewrite Els; exact Hla|]. split; [rewrite Ein; exact Hin|]. split; [rewrite Edone; exact Hdn|].
  split; [rewrite Etin; exact Hti|].
  split; [unfold CkInv in *; rewrite Ead, Edone; exact Hck|].
  split; [rewrite Ecfg; exact Hev|]. split; [exact H0|]. split; [exact Hl1|].
  split; [exact (evchainS_ext _ _ _ _ _ _ _ HC Hbwo)|]. split; [exact HT|]. split; [exact Hv' | exact Hfb].
Qed.

(** ** 2. dead *)

Lemma keep_deadlike : forall wbits t0 fed flush c t1, m1_wb_ok wbits ->
  d_status t0 = FINISH_STATE -> zs_in (d_strm t0) <> [] -> 0 < zs_availout (d_strm t0) ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) -> deflate flush t0 = DfRet c t1 ->
  m1_inv wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits t0 fed flush c t1 Hw Hst Hin Hav Hfl H.
  destruct (deflate_entry_fin flush t0 c t1 Hfl Hst Hav H)
    as [(_ & -> & ->) | (_ & [(_ & _ & -> & ->) | [(_ & _ & Hb) | (_ & Hb)]])].
  - split; [split; [exact Hw | right; right; right; right; split; assumption] | intros E; exfalso; exact (serr_not_end E)].
  - destruct (flush_pending_frame (setD_lastflush Z_FINISH t0)) as (_ & _ & _ & Estat & Ein & _).
    split; [| intros E; exfalso; exact (ok_not_end E)].
    split; [exact Hw|]. right; right; right; right.
    change (d_status (flush_pending (setD_lastflush Z_FINISH t0)) = FINISH_STATE
            /\ zs_in (d_strm (flush_pending (setD_lastflush Z_FINISH t0))) <> []).
    rewrite Estat, Ein. split; [exact Hst | exact Hin].
  - destruct (flush_pending_frame (setD_lastflush Z_FINISH t0)) as (_ & _ & _ & Estat & Ein & _).
    rewrite (body_fin_in Z_FINISH (flush_pending (setD_lastflush Z_FINISH t0))
               ltac:(rewrite Estat; exact Hst) ltac:(rewrite Ein; exact Hin)) in Hb.
    injection Hb as <- <-.
    split; [| intros E; exfalso; exact (berr_not_end E)].
    split; [exact Hw|]. right; right; right; right.
    unfold m1_dead. rewrite Estat, Ein. split; [exact Hst | exact Hin].
  - rewrite (body_fin_in Z_FINISH (setD_lastflush Z_FINISH t0) Hst Hin) in Hb. injection Hb as <- <-.
    split; [| intros E; exfalso; exact (berr_not_end E)].
    split; [exact Hw|]. right; right; right; right. split; [exact Hst | exact Hin].
Qed.

(** ** 3. fin and closing with no new bytes *)

Lemma keep_fin0 : forall wbits t0 fed flush c t1, m1_wb_ok wbits -> m1_fin wbits t0 fed ->
  0 < zs_availout (d_strm t0) -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) -> deflate flush t0 = DfRet c t1 ->
  m1_inv wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits t0 fed flush c t1 Hw Hf Hav Hfl H.
  pose proof Hf as (_ & _ & _ & Hst & Hwr & Hla & Hin & _ & Hv).
  assert (Hwneg : Z.leb (d_wrap t0) 0 = true) by (rewrite Hwr; apply Z.leb_le; pose proof (m1_wrap_nonneg wbits); lia).
  destruct (deflate_entry_fin flush t0 c t1 Hfl Hst Hav H)
    as [(_ & -> & ->) | (_ & [(_ & _ & -> & ->) | [(_ & Hne & Hb) | (Hbw & Hb)]])].
  - split; [split; [exact Hw | right; right; right; left; exact Hf] | intros E; exfalso; exact (serr_not_end E)].
  - split; [| intros E; exfalso; exact (ok_not_end E)].
    split; [exact Hw|]. right; right; right; left.
    exact (m1_fin_lastflush _ _ _ _ (m1_fin_fp _ _ _ (m1_fin_lastflush _ _ _ _ Hf))).
  - pose proof (m1_fin_fp _ _ _ (m1_fin_lastflush _ _ _ Z_FINISH Hf)) as Hf'.
    pose proof Hf' as (_ & _ & _ & Hst' & Hwr' & Hla' & Hin' & _ & Hv').
    rewrite (body_fin _ Hst' Hin' Hla') in Hb.
    assert (Hwn' : Z.leb (d_wrap (flush_pending (setD_lastflush Z_FINISH t0))) 0 = true)
      by (rewrite Hwr'; apply Z.leb_le; pose proof (m1_wrap_nonneg wbits); lia).
    rewrite Hwn' in Hb. cbv iota in Hb. injection Hb as <- <-.
    split; [split; [exact Hw | right; right; right; left; exact Hf'] |].
    intros _. split; [exact Hf'|].
    apply fp_drained; [exact Hv | exact (Z.lt_le_incl _ _ Hav) | exact Hne].
  - pose proof (m1_fin_lastflush _ _ _ Z_FINISH Hf) as Hf'.
    rewrite (body_fin (setD_lastflush Z_FINISH t0) Hst Hin Hla) in Hb.
    change (d_wrap (setD_lastflush Z_FINISH t0)) with (d_wrap t0) in Hb.
    rewrite Hwneg in Hb. cbv iota in Hb. injection Hb as <- <-.
    split; [split; [exact Hw | right; right; right; left; exact Hf'] |].
    intros _. split; [exact Hf' | exact Hbw].
Qed.

Lemma keep_closing0 : forall wbits t0 fed flush c t1, m1_wb_ok wbits -> m1_closing wbits t0 fed ->
  0 < zs_availout (d_strm t0) -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) -> deflate flush t0 = DfRet c t1 ->
  m1_inv wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits t0 fed flush c t1 Hw Hc Hav Hfl H.
  destruct (Z_lt_le_dec wbits 0) as [Hneg | Hnn];
    [exact (keep_fin0 wbits t0 fed flush c t1 Hw (m1_closing_raw_fin _ _ _ Hneg Hc) Hav Hfl H)|].
  pose proof Hc as (hdr & evs0 & evf & _ & Hst & Hwr & Hla & Hin & _).
  assert (Hwpos : forall t, d_wrap t = m1_wrap wbits -> Z.leb (d_wrap t) 0 = false)
    by (intros t Et; rewrite Et; apply Z.leb_gt; exact (m1_wrap_pos0 wbits Hnn)).
  destruct (deflate_entry_fin flush t0 c t1 Hfl Hst Hav H)
    as [(_ & -> & ->) | (_ & [(_ & _ & -> & ->) | [(_ & Hne & Hb) | (Hbw & Hb)]])].
  - split; [split; [exact Hw | right; right; left; exact Hc] | intros E; exfalso; exact (serr_not_end E)].
  - split; [| intros E; exfalso; exact (ok_not_end E)].
    split; [exact Hw|]. right; right; left.
    exact (m1_closing_lastflush _ _ _ _ (m1_closing_fp _ _ _ (m1_closing_lastflush _ _ _ _ Hc))).
  - pose proof (m1_closing_fp _ _ _ (m1_closing_lastflush _ _ _ Z_FINISH Hc)) as Hc'.
    pose proof Hc' as (hdr' & evs0' & evf' & _ & Hst' & Hwr' & Hla' & Hin' & _).
    rewrite (body_fin _ Hst' Hin' Hla'), (Hwpos _ Hwr') in Hb. cbv iota in Hb.
    destruct (m1_trailer_fin wbits _ fed c t1 Hw Hnn Hc' Hb) as (Hf & He).
    split; [split; [exact Hw | right; right; right; left; exact Hf] | exact He].
  - pose proof (m1_closing_lastflush _ _ _ Z_FINISH Hc) as Hc'.
    rewrite (body_fin (setD_lastflush Z_FINISH t0) Hst Hin Hla) in Hb.
    change (d_wrap (setD_lastflush Z_FINISH t0)) with (d_wrap t0) in Hb.
    rewrite (Hwpos _ Hwr) in Hb. cbv iota in Hb.
    destruct (m1_trailer_fin wbits _ fed c t1 Hw Hnn Hc' Hb) as (Hf & He).
    split; [split; [exact Hw | right; right; right; left; exact Hf] | exact He].
Qed.
