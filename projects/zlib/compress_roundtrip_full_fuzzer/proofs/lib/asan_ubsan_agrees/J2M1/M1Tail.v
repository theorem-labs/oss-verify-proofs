(*         (J2-M1 / J2-M2,           ): the FINISH_STATE states' keeps ONCE, for any session invariant of the shape
   init \/ open \/ closing \/ fin \/ dead (M1's classes, M2, level 0), at every M2 flush:
   - [I] / [O] (init / open) are never read here; [C] (the class's closing state) is read only through five facts:
     its shape (FINISH_STATE, the wrap, no lookahead, no input), its three frames (the next call's input with no new
     bytes, last_flush, the entry drain), and its trailer call ([C_trail], ending in [m1_fin]);
   - a marker flush (Z_PARTIAL / SYNC / FULL_FLUSH, Z_BLOCK) at FINISH_STATE is Z_STREAM_ERROR and changes nothing;
   - [keep_tail_ioc]: from closing, fin or dead, one call keeps the invariant, and Z_STREAM_END leaves an ended state.
   The instance at M1Session's [m1_closing] is [m1c_*] below. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1Run M1Entry M1Keep.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. deflate()'s entry at FINISH_STATE, at every M2 flush *)

Lemma deflate_entry_fin2 : forall flush t c t1,
  m2_flush flush -> d_status t = FINISH_STATE -> 0 < zs_availout (d_strm t) ->
  deflate flush t = DfRet c t1 ->
  (flush <> Z_FINISH /\ c = Z_STREAM_ERROR /\ t1 = t)
  \/ (flush = Z_FINISH
      /\ ((bw_out (ts_bw (d_ts t)) <> [] /\ zs_availout (d_strm (flush_pending (setD_lastflush Z_FINISH t))) = 0
           /\ c = Z_OK /\ t1 = setD_lastflush (-1) (flush_pending (setD_lastflush Z_FINISH t)))
          \/ (bw_out (ts_bw (d_ts t)) <> [] /\ zs_availout (d_strm (flush_pending (setD_lastflush Z_FINISH t))) <> 0
              /\ deflate_body Z_FINISH (flush_pending (setD_lastflush Z_FINISH t)) = DfRet c t1)
          \/ (bw_out (ts_bw (d_ts t)) = [] /\ deflate_body Z_FINISH (setD_lastflush Z_FINISH t) = DfRet c t1))).
Proof.
  intros flush t c t1 Hfl Hst Hav H.
  destruct (Z.eqb_spec flush Z_FINISH) as [EF|EF].
  - right. subst flush.
    destruct (deflate_entry_fin Z_FINISH t c t1 (or_intror eq_refl) Hst Hav H) as [(E & _) | (_ & R)].
    + exfalso. vm_compute in E. discriminate E.
    + split; [reflexivity | exact R].
  - left. split; [exact EF|].
    unfold deflate in H.
    replace (Z.ltb Z_BLOCK flush || Z.ltb flush 0) with false in H
      by (unfold m2_flush in Hfl; destruct Hfl as [-> | [-> | [-> | [-> | [-> | ->]]]]]; reflexivity).
    rewrite Hst in H. change (Z.eqb FINISH_STATE FINISH_STATE) with true in H.
    rewrite (proj2 (Z.eqb_neq flush Z_FINISH) EF) in H. cbn [andb negb] in H. cbv iota in H.
    injection H as <- <-. split; reflexivity.
Qed.

(** ** 2. The keeps *)

Section Tail.
Variables I O C : Z -> DSt -> list Z -> Prop.

Hypothesis C_shape : forall wbits t fed, C wbits t fed ->
  d_status t = FINISH_STATE /\ d_wrap t = m1_wrap wbits /\ ls_lookahead (d_ls t) = 0 /\ zs_in (d_strm t) = [].
Hypothesis C_ncr : forall wbits t fed ao, C wbits t fed ->
  C wbits (next_call_rt t (zs_in (d_strm t) ++ []) ao) fed.
Hypothesis C_lf : forall wbits t fed f, C wbits t fed -> C wbits (setD_lastflush f t) fed.
Hypothesis C_fp : forall wbits t fed, C wbits t fed -> C wbits (flush_pending t) fed.
Hypothesis C_trail : forall wbits t fed c t2, m1_wb_ok wbits -> 0 <= wbits -> C wbits t fed ->
  deflate_trailer t = DfRet c t2 -> m1_fin wbits t2 fed /\ (c = Z_STREAM_END -> m1_ended wbits t2 fed).
(* D1 r7: raw (wrap 0) writes no trailer; its closing state is already fin *)
Hypothesis C_raw : forall wbits t fed, wbits < 0 -> C wbits t fed -> m1_fin wbits t fed.

Definition inv_ioc (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  m1_wb_ok wbits
  /\ (I wbits t fed \/ O wbits t fed \/ C wbits t fed \/ m1_fin wbits t fed \/ m1_dead wbits t fed).

Lemma keep_deadlike_ioc : forall wbits t0 fed flush c t1, m1_wb_ok wbits ->
  d_status t0 = FINISH_STATE -> zs_in (d_strm t0) <> [] -> 0 < zs_availout (d_strm t0) ->
  m2_flush flush -> deflate flush t0 = DfRet c t1 ->
  inv_ioc wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits t0 fed flush c t1 Hw Hst Hin Hav Hfl H.
  destruct (deflate_entry_fin2 flush t0 c t1 Hfl Hst Hav H)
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

Lemma keep_fin0_ioc : forall wbits t0 fed flush c t1, m1_wb_ok wbits -> m1_fin wbits t0 fed ->
  0 < zs_availout (d_strm t0) -> m2_flush flush -> deflate flush t0 = DfRet c t1 ->
  inv_ioc wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits t0 fed flush c t1 Hw Hf Hav Hfl H.
  pose proof Hf as (_ & _ & _ & Hst & Hwr & Hla & Hin & _ & Hv).
  assert (Hwneg : Z.leb (d_wrap t0) 0 = true)
    by (rewrite Hwr; apply Z.leb_le; pose proof (m1_wrap_nonneg wbits); lia).
  destruct (deflate_entry_fin2 flush t0 c t1 Hfl Hst Hav H)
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

Lemma keep_closing0_ioc : forall wbits t0 fed flush c t1, m1_wb_ok wbits -> C wbits t0 fed ->
  0 < zs_availout (d_strm t0) -> m2_flush flush -> deflate flush t0 = DfRet c t1 ->
  inv_ioc wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof.
  intros wbits t0 fed flush c t1 Hw Hc Hav Hfl H.
  destruct (Z_lt_le_dec wbits 0) as [Hneg | Hnn];
    [exact (keep_fin0_ioc wbits t0 fed flush c t1 Hw (C_raw _ _ _ Hneg Hc) Hav Hfl H)|].
  pose proof (C_shape _ _ _ Hc) as (Hst & Hwr & Hla & Hin).
  assert (Hwpos : forall t, d_wrap t = m1_wrap wbits -> Z.leb (d_wrap t) 0 = false)
    by (intros t Et; rewrite Et; apply Z.leb_gt; exact (m1_wrap_pos0 wbits Hnn)).
  destruct (deflate_entry_fin2 flush t0 c t1 Hfl Hst Hav H)
    as [(_ & -> & ->) | (_ & [(_ & _ & -> & ->) | [(_ & Hne & Hb) | (Hbw & Hb)]])].
  - split; [split; [exact Hw | right; right; left; exact Hc] | intros E; exfalso; exact (serr_not_end E)].
  - split; [| intros E; exfalso; exact (ok_not_end E)].
    split; [exact Hw|]. right; right; left.
    exact (C_lf _ _ _ _ (C_fp _ _ _ (C_lf _ _ _ _ Hc))).
  - pose proof (C_fp _ _ _ (C_lf _ _ _ Z_FINISH Hc)) as Hc'.
    pose proof (C_shape _ _ _ Hc') as (Hst' & Hwr' & Hla' & Hin').
    rewrite (body_fin _ Hst' Hin' Hla'), (Hwpos _ Hwr') in Hb. cbv iota in Hb.
    destruct (C_trail wbits _ fed c t1 Hw Hnn Hc' Hb) as (Hf & He).
    split; [split; [exact Hw | right; right; right; left; exact Hf] | exact He].
  - pose proof (C_lf _ _ _ Z_FINISH Hc) as Hc'.
    rewrite (body_fin (setD_lastflush Z_FINISH t0) Hst Hin Hla) in Hb.
    change (d_wrap (setD_lastflush Z_FINISH t0)) with (d_wrap t0) in Hb.
    rewrite (Hwpos _ Hwr) in Hb. cbv iota in Hb.
    destruct (C_trail wbits _ fed c t1 Hw Hnn Hc' Hb) as (Hf & He).
    split; [split; [exact Hw | right; right; right; left; exact Hf] | exact He].
Qed.

Lemma run_finstarted_ioc : forall wbits s' fed c t1, m1_wb_ok wbits ->
  C wbits (setD_status FINISH_STATE s') fed ->
  DfRet Z_OK (if Z.eqb (zs_availout (d_strm (setD_status FINISH_STATE s'))) 0
              then setD_lastflush (-1) (setD_status FINISH_STATE s') else setD_status FINISH_STATE s')
    = DfRet c t1 ->
  inv_ioc wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof using I O C C_lf.
  intros wbits s' fed c t1 Hw Hc H. injection H as <- <-.
  split; [| intros E; exfalso; exact (ok_not_end E)].
  split; [exact Hw|]. right; right; left.
  match goal with |- context [if ?c then _ else _] => destruct c end;
    [apply (C_lf wbits (setD_status FINISH_STATE s') fed (-1))|]; exact Hc.
Qed.

(* D1 r7: at raw, FinishDone answers Z_STREAM_END at once, so the caller says the queue is empty there *)
Lemma run_findone_ioc : forall wbits s' fed c t1, m1_wb_ok wbits ->
  C wbits (setD_status FINISH_STATE s') fed ->
  (wbits < 0 -> bw_out (ts_bw (d_ts s')) = []) ->
  (if negb (Z.eqb Z_FINISH Z_FINISH) then DfRet Z_OK (setD_status FINISH_STATE s')
   else if Z.leb (d_wrap (setD_status FINISH_STATE s')) 0 then DfRet Z_STREAM_END (setD_status FINISH_STATE s')
   else deflate_trailer (setD_status FINISH_STATE s')) = DfRet c t1 ->
  inv_ioc wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof using I O C C_shape C_trail C_raw.
  intros wbits s' fed c t1 Hw Hc Hdr H.
  change (Z.eqb Z_FINISH Z_FINISH) with true in H. cbv iota in H.
  pose proof (C_shape _ _ _ Hc) as (_ & Hwr & _).
  rewrite Hwr in H.
  destruct (Z_lt_le_dec wbits 0) as [Hneg | Hnn].
  - rewrite (m1_wrap_r wbits Hneg) in H. change (Z.leb 0 0) with true in H. cbv iota in H.
    injection H as <- <-.
    pose proof (C_raw _ _ _ Hneg Hc) as Hf.
    split; [split; [exact Hw | right; right; right; left; exact Hf] |].
    intros _. split; [exact Hf | exact (Hdr Hneg)].
  - replace (Z.leb (m1_wrap wbits) 0) with false in H
      by (symmetry; apply Z.leb_gt; exact (m1_wrap_pos0 wbits Hnn)).
    cbv iota in H.
    destruct (C_trail wbits _ fed c t1 Hw Hnn Hc H) as (Hf & He).
    split; [split; [exact Hw | right; right; right; left; exact Hf] | exact He].
Qed.

(** From closing, fin or dead: one call at any M2 flush. *)
Theorem keep_tail_ioc : forall wbits t fed extra ao flush c t1, m1_wb_ok wbits ->
  (C wbits t fed \/ m1_fin wbits t fed \/ m1_dead wbits t fed) ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> m2_flush flush ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  inv_ioc wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof using I O C C_shape C_ncr C_lf C_fp C_trail C_raw.
  intros wbits t fed extra ao flush c t1 Hw Hs Hex Hao Hfl Hstep.
  destruct Hs as [Hc | [Hf | Hd]].
  - pose proof (C_shape _ _ _ Hc) as (Hst & _).
    destruct extra as [|x ex].
    + rewrite app_nil_r.
      exact (keep_closing0_ioc wbits _ fed flush c t1 Hw (C_ncr wbits t fed ao Hc) Hao Hfl Hstep).
    + exact (keep_deadlike_ioc wbits (next_call_rt t (zs_in (d_strm t) ++ x :: ex) ao) _ flush c t1 Hw Hst
               (app_not_nil (zs_in (d_strm t)) (x :: ex) ltac:(discriminate)) Hao Hfl Hstep).
  - pose proof Hf as (_ & _ & _ & Hst & _).
    destruct extra as [|x ex].
    + rewrite app_nil_r.
      exact (keep_fin0_ioc wbits _ fed flush c t1 Hw (m1_fin_ncr wbits t fed ao Hf) Hao Hfl Hstep).
    + exact (keep_deadlike_ioc wbits (next_call_rt t (zs_in (d_strm t) ++ x :: ex) ao) _ flush c t1 Hw Hst
               (app_not_nil (zs_in (d_strm t)) (x :: ex) ltac:(discriminate)) Hao Hfl Hstep).
  - destruct Hd as (Hst & Hin).
    exact (keep_deadlike_ioc wbits (next_call_rt t (zs_in (d_strm t) ++ extra) ao) _ flush c t1 Hw Hst
             (app_not_nil_l (zs_in (d_strm t)) extra Hin) Hao Hfl Hstep).
Qed.
End Tail.

(** ** 3. The instance at M1Session's [m1_closing] *)

Lemma m1c_shape : forall wbits t fed, m1_closing wbits t fed ->
  d_status t = FINISH_STATE /\ d_wrap t = m1_wrap wbits /\ ls_lookahead (d_ls t) = 0 /\ zs_in (d_strm t) = [].
Proof.
  intros wbits t fed (hdr & evs0 & evf & _ & Hst & Hwr & Hla & Hin & _). repeat split; assumption.
Qed.

Lemma m1_flush_m2 : forall f, (f = Z_NO_FLUSH \/ f = Z_FINISH) -> m2_flush f.
Proof. intros f [-> | ->]; unfold m2_flush; auto 6. Qed.
