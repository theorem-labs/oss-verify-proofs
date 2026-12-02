(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState ITree Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDP Require Import DP_Model DP_Bridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_qzd Br_qz Br_dpq DA_ParamsBr E_Pot E_Core E_Inst E_Init.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require DSpecsI.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MStream.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzMW Require Import MWFrame MWComp.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition mi_dsinv (d : dstate gptr) : Prop := dinvq (dd_x d).
Definition mi_dlive (d : dstate gptr) : bool := negb (ds_status (dd_x d) =? FINISH_STATE).
Definition mi_dbud (d : dstate gptr) : Z := ebud (dd_x d).

Lemma mi_dlive_st : forall d, mi_dlive d = true -> ds_status (dd_x d) <> FINISH_STATE.
Proof. intros d E. unfold mi_dlive in E. apply negb_true_iff, Z.eqb_neq in E. exact E. Qed.

(** HDEF *)
Theorem mi_HDEF : forall d inb ao fl,
  mi_dsinv d -> (mi_dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 ->
  defl_post (@dblocks gptr) mi_dsinv mi_dlive mi_dbud 12 5 d inb ao fl (gd_deflate_of d inb ao fl).
Proof.
  intros d inb ao fl HI HL HF Hlen HA.
  assert (HZ : dcall_wf (dcall (ds_strm (dd_x d)) inb ao))
    by exact (dcall_ok _ inb ao (dinvq_zok _ HI) ltac:(lia) Hlen).
  pose proof (dcall_len (ds_strm (dd_x d)) inb ao Hlen) as HL'.
  assert (HA' : zc_avail_out (dcall (ds_strm (dd_x d)) inb ao) < 2 ^ 31) by exact (proj2 HA).
  assert (HF' : 0 <= fl <= ZIface.Z_BLOCK) by exact HF.
  pose proof (gd_E1 gptr d inb ao fl HI HF' Hlen ltac:(lia)) as E1.
  pose proof (Br_dpq.dinvq_core (dd_x d) _ fl HI HZ HF' HL' HA') as C. cbv zeta in C.
  pose proof (DSpecsI.dinvq_live (dd_x d) _ fl HI HZ HF' HL' HA') as LV.
  pose proof (DSpecsI.dinvq_fin_all_in (dd_x d) _ fl HI HZ HF' HL' HA') as FA.
  pose proof (DSpecsI.dinvq_no_se (dd_x d) _ fl HI HZ HF' HL' HA') as NS.
  pose proof (DSpecsI.dinvq_rc4 (dd_x d) _ fl HI HZ HF' HL' HA') as R4. cbv zeta in R4.
  pose proof (DSpecsI.dinvq_all_in (dd_x d) _ fl HI HZ HF' HL' HA') as AI. cbv zeta in AI.
  pose proof (DSpecsI.dinvq_buf_error (dd_x d) _ fl HI HZ HF' HL' HA') as BE.
  unfold gd_deflate_of, call_strm in E1 |- *. cbv zeta in E1 |- *.
  destruct (deflate_core (DeflateState.set_strm (dd_x d) (cstrm_of_call (dcall (ds_strm (dd_x d)) inb ao))) fl)
    as [x1 rc].
  cbn [fst snd] in C, LV, FA, NS, R4, AI, BE. cbv beta iota in E1. cbn [dd_x set_dx] in E1.
  unfold defl_post, mi_dsinv, mi_dlive, mi_dbud. cbv beta iota. cbn [dd_x set_dx].
  destruct C as (C1 & C2 & C3 & C4 & C5 & _).
  change (zlength (zc_input (dcall (ds_strm (dd_x d)) inb ao))) with (zlength (map (fun v => v mod 256) inb))
    in C2, C3, FA, AI.
  unfold zlength in C2, C3, FA, AI. rewrite length_map in C2, C3, FA, AI.
  change (zc_avail_out (dcall (ds_strm (dd_x d)) inb ao)) with ao in C4, AI, BE.
  change (zc_input (dcall (ds_strm (dd_x d)) inb ao)) with (map (fun v => v mod 256) inb) in FA, BE.
  change (fcost 5 fl) with (echarge fl).
  unfold zlen. rewrite length_rev in E1 |- *.
  destruct E1 as [E1a E1b].
  assert (NSx : rc <> ZIface.Z_STREAM_ERROR).
  { apply NS. destruct HL as [HL|HL]; [left; exact (mi_dlive_st d HL) | right; exact HL]. }
  split; [exact C1|].
  split; [reflexivity|].
  split; [intros Hnf Hl; apply negb_true_iff, Z.eqb_neq; exact (LV (mi_dlive_st d Hl) Hnf)|].
  split; [lia|].
  split; [lia|].
  split; [exact E1b|].
  split; [exact E1a|].
  split.
  { unfold GzDefs.Z_OK, GzDefs.Z_STREAM_END, GzDefs.Z_BUF_ERROR, GzDefs.Z_STREAM_ERROR,
      ZIface.Z_OK, ZIface.Z_STREAM_END, ZIface.Z_BUF_ERROR, ZIface.Z_STREAM_ERROR in R4, NSx |- *. lia. }
  split; [intros Hrc Hlt; exact (AI Hrc Hlt)|].
  split.
  { intros Hrc Hl. pose proof (BE Hrc (mi_dlive_st d Hl) (proj1 HA)) as Hm.
    destruct inb as [|v inb']; [reflexivity | discriminate Hm]. }
  intros Hd Hor. apply FA.
  - apply negb_false_iff, Z.eqb_eq in Hd. exact Hd.
  - destruct Hor as [Hl|E]; [left; exact (mi_dlive_st d Hl) | right; subst inb; reflexivity].
Qed.

(** HQUIET *)
Theorem mi_HQUIET : forall d inb ao fl,
  mi_dsinv d -> (mi_dlive d = true \/ fl = Z_FINISH) -> 0 <= fl <= Z_BLOCK ->
  zlen inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 -> (fl = 1 \/ fl = 2 \/ fl = 3) ->
  let '(d1, used, outb, rc) := gd_deflate_of d inb ao fl in 0 < zlen outb < ao -> quiet gd_deflate_of d1 fl.
Proof.
  intros d inb ao fl HI _ _ Hlen HA Hf.
  pose proof (gd_quiet gptr d inb ao fl HI Hlen ltac:(lia) Hf) as Q.
  destruct (gd_deflate_of d inb ao fl) as [[[d1 used] outb] rc]. exact Q.
Qed.

(** HPARAMS *)
Theorem mi_HPARAMS : forall d ao lv st,
  mi_dsinv d -> 0 <= ao < 2 ^ 31 ->
  let '(d', outb, rc) := gd_params_of d ao lv st in
  mi_dsinv d' /\ dblk (@dblocks gptr) d' = dblk (@dblocks gptr) d /\ zlen outb <= ao
  /\ 0 <= mi_dbud d' /\ zlen outb + mi_dbud d' <= mi_dbud d
  /\ (mi_dlive d = true -> mi_dlive d' = true).
Proof.
  intros d ao lv st HI HA.
  pose proof (gd_params_E gptr d ao lv st HI HA) as P.
  pose proof (dparams_dinvq (dd_x d) lv st ao HI HA) as Q.
  pose proof (DA_ParamsBr.dparams_strm (dd_x d) lv st ao) as S.
  pose proof (DA_ParamsBr.dparams_live (dd_x d) lv st ao) as L.
  repeat match type of S with
         | ?A -> _ => let A' := fresh "A" in assert (A' : A) by first [exact (proj1 HI) | exact HA];
                      specialize (S A'); clear A'
         end.
  repeat match type of L with
         | ?A -> _ => let A' := fresh "A" in assert (A' : A) by first [exact (proj1 HI) | exact HA];
                      specialize (L A'); clear A'
         end.
  unfold gd_params_of, call_strm in P |- *. cbv zeta in P, S |- *.
  change (DeflateState.set_strm (dd_x d) (cstrm_of_call (dcall (ds_strm (dd_x d)) [] ao))) with (dp_x0 (dd_x d) ao)
    in P |- *.
  destruct (deflateParams_core (dp_x0 (dd_x d) ao) lv st) as [x1 rc].
  cbn [fst snd] in P, Q, S, L. cbv beta iota in P |- *. cbn [dd_x set_dx] in P.
  unfold mi_dsinv, mi_dlive, mi_dbud. cbn [dd_x set_dx].
  destruct S as (_ & _ & S3 & _). unfold zlen. rewrite length_rev in P |- *. destruct P as [P1 P2].
  split; [exact Q|].
  split; [reflexivity|].
  split; [lia|].
  split; [exact P2|].
  split; [exact P1|].
  intros Hl. apply negb_true_iff, Z.eqb_neq. apply negb_true_iff, Z.eqb_neq in Hl. exact (L Hl).
Qed.

(** HRESET *)
Theorem mi_HRESET : forall d, mi_dsinv d ->
  mi_dsinv (gd_reset_of d) /\ mi_dlive (gd_reset_of d) = true /\ 0 <= mi_dbud (gd_reset_of d) <= 23
  /\ dblk (@dblocks gptr) (gd_reset_of d) = dblk (@dblocks gptr) d.
Proof.
  intros d HI. split; [exact (dinvq_reset_q _ HI)|].
  split; [unfold mi_dlive; apply negb_true_iff, Z.eqb_neq; exact (DSpecsI.dinvq_reset_live _ HI)|].
  split; [unfold mi_dbud; rewrite (gd_reset_E gptr d HI); lia | reflexivity].
Qed.

(** DINIT *)
Section Init.
Context {CE__ : Ceiling}.

Lemma g_malloc_spec_oR : forall X n (R : GSt -> Prop), ghost_only R -> 0 <= n ->
  mspec (fun s mo => own_g X s mo /\ R s) (g_malloc n) (fun r s mo => own_g (oblk r ++ X) s mo /\ R s).
Proof.
  intros X n R HR Hn. eapply mspec_post; [exact (g_malloc_spec_R X n R HR Hn)|].
  intros [p|] s mo [H Hr]; [exact (conj (proj1 H) Hr) | exact (conj H Hr)].
Qed.

Lemma ofree_spec_R : forall X r (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g (oblk r ++ X) s mo /\ R s) (ofree g_free r) (fun _ s mo => own_g X s mo /\ R s).
Proof.
  intros X [p|] R HR; unfold ofree.
  - exact (g_free_spec_R X p R HR).
  - apply mspec_ret. intros s mo H. exact H.
Qed.

Theorem mi_DINIT : forall X lv st (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g X s mo /\ R s) (gd_init2_of g_malloc g_free g_fresh lv st)
  (fun r s mo => (match r with
                  | inl d => own_g (dblk (@dblocks gptr) d ++ X) s mo
                             /\ (mi_dsinv d /\ mi_dlive d = true /\ 0 <= mi_dbud d <= 23)
                  | inr _ => own_g X s mo
                  end) /\ R s).
Proof.
  intros X lv st R HR. unfold gd_init2_of. cbv zeta.
  match goal with |- context [if lv =? ?c then 6 else lv] => generalize (if lv =? c then 6 else lv) as lv' end.
  intros lv'.
  apply mspec_if; intros Hc; [apply mspec_ret; intros s mo H; exact H|].
  assert (Hlv : 0 <= lv' <= 9 /\ 0 <= st <= 4).
  { apply orb_false_iff in Hc as [Hc H4]. apply orb_false_iff in Hc as [Hc H3]. apply orb_false_iff in Hc as [H1 H2].
    apply Z.ltb_ge in H1, H2, H3, H4. unfold GzDefs.Z_FIXED, ZIface.Z_FIXED in *. lia. }
  eapply mspec_bind; [apply g_malloc_spec_oR; [exact HR | lia]|]. intros [p0|]; cbn beta iota;
    [| apply mspec_ret; intros s mo H; exact H].
  eapply mspec_seq with (R := fun s mo => own_g (oblk (Some p0) ++ X) s mo /\ R s).
  { eapply mspec_post; [apply g_fresh_spec|]. intros a s mo H. exact (proj1 H). }
  intros j0.
  eapply mspec_bind; [apply g_malloc_spec_oR; [exact HR | lia]|]. intros rw.
  eapply mspec_seq; [apply ms_ofresh_spec|]. intros jw.
  eapply mspec_bind; [apply g_malloc_spec_oR; [exact HR | lia]|]. intros rp.
  eapply mspec_seq; [apply ms_ofresh_spec|]. intros jp.
  eapply mspec_bind; [apply g_malloc_spec_oR; [exact HR | lia]|]. intros rh.
  eapply mspec_seq; [apply ms_ofresh_spec|]. intros jh.
  eapply mspec_bind; [apply g_malloc_spec_oR; [exact HR | lia]|]. intros rb.
  eapply mspec_seq; [apply ms_ofresh_spec|]. intros jb.
  destruct rw as [pw|], rp as [pp|], rh as [ph|], rb as [pb|]; cbn beta iota.
  1: { apply mspec_ret. intros s mo [H Hr]. split; [| exact Hr]. split.
       - eapply own_g_perm; [| exact H]. unfold dblk, ablk, dblocks, oblk.
         cbn [map app fst dd_s dd_w dd_p dd_h dd_b]. apply ms_perm5.
       - unfold mi_dsinv, mi_dlive, mi_dbud. cbn [dd_x].
         split; [unfold dinitG2_of; exact (dinvq_init _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Hlv) (proj2 Hlv))|].
         split; [reflexivity|]. rewrite dinit_E. lia. }
  all: eapply mspec_seq; [apply ofree_spec_R; exact HR|]; intros _;
       eapply mspec_seq; [apply ofree_spec_R; exact HR|]; intros _;
       eapply mspec_seq; [apply ofree_spec_R; exact HR|]; intros _;
       eapply mspec_seq; [apply ofree_spec_R; exact HR|]; intros _;
       eapply mspec_seq; [apply (g_free_spec_R X p0 R HR)|]; intros _;
       apply mspec_ret; intros s mo H; exact H.
Qed.

(** DEND: deflateEnd frees the five blocks, keeping any ghost-only fact *)
Theorem mi_DEND : forall X (d : dstate gptr) (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g (dblk (@dblocks gptr) d ++ X) s mo /\ R s) (gd_end_of g_free d)
        (fun _ s mo => own_g X s mo /\ R s).
Proof.
  intros X d R HR. unfold gd_end_of.
  apply (mspec_pre _ (fun s mo => own_g (fst (dd_b d) :: fst (dd_h d) :: fst (dd_p d) :: fst (dd_w d)
                                        :: fst (dd_s d) :: X) s mo /\ R s)).
  2: { intros s mo [H Hr]. split; [| exact Hr]. eapply own_g_perm; [| exact H].
       unfold dblk, ablk, dblocks. cbn [map app fst]. apply Permutation_sym, ms_perm5. }
  eapply mspec_seq; [apply (g_free_spec_R _ (dd_b d) R HR)|]; intros _.
  eapply mspec_seq; [apply (g_free_spec_R _ (dd_h d) R HR)|]; intros _.
  eapply mspec_seq; [apply (g_free_spec_R _ (dd_p d) R HR)|]; intros _.
  eapply mspec_seq; [apply (g_free_spec_R _ (dd_w d) R HR)|]; intros _.
  eapply mspec_seq; [apply (g_free_spec_R _ (dd_s d) R HR)|]; intros _.
  apply mspec_ret. intros s mo H. exact H.
Qed.

End Init.
