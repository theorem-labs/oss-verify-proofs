(** * J2Top.S5Fin — S5's two Z_FINISH facts (S3's FIN1 / FIN2) in session form, from J2-M1's RT facts through
      J2Top's session relation (       , 2026-11-03; B6, note b6-fin-price-2028)

    S3 (       ) takes two facts of one S5 Z_FINISH call with room: from a live stream it writes a byte (FIN1); it never
    answers Z_BUF_ERROR, and its Z_OK fills the room (FIN2).  They hold of the states an S5 session reaches from
    deflateInit2's state ([dinitG2_of Gj cs0 lv st]), which is where S3 applies them (Mg3/MgWClose's [dcall_fin], whose
    [wsessF] carries the session); [fin1_sess] / [fin2_sess] state them so.
    - [first_call] / [run_rel_pi] / [sess_next]: J2Top/S5Sess's [m4_sess_b] and [run_rel] with J2Top's [PI] kept, so
      that the next op's RT step is known with the S5 call's code, and RT's output and room are S5's.
    - The RT side is J2-M1's: [M1Junk.M1_calls_junk] at every configuration ([m1_calls_junk_whole]:        's
      M1L0Fin2 [m1_calls_junk_whole_of] at             's M1L0Junk [m1_start0_junk]) gives [Fin1Call] / [Fin2Call] at
      every state a run of M1 calls reaches from the junk entry.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_pat Br_qz Br_qzd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS5Sess MgS5Call.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ZRepro RtSession RtGzK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl IRelCallL0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require IRelCall IRelCallL0T.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require DEntryGzS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require MEntryGz DMatchDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2Top Require Import S5Top S5SessLem S5Step S5Sess.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2Top Require S5JI.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M1 Require M1Junk M1L0Junk M1L0Fin2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzDefs.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. The RT facts at every configuration *)

Theorem m1_calls_junk_whole : M1Junk.M1_calls_junk.
Proof. exact (M1L0Fin2.m1_calls_junk_whole_of M1L0Junk.m1_start0_junk). Qed.

(** ** 2. Reading the session relation *)

Lemma dst_rel_status : forall s t P Q, dst_rel s t P Q -> ds_status s = RD5.d_status t.
Proof. intros s t P Q (Hg & _). unfold geom_rel in Hg. cbv zeta in Hg. tauto. Qed.

Lemma dst_rel_out : forall s t P Q, dst_rel s t P Q -> RD5.zs_out (RD5.d_strm t) = P ++ s5_out s.
Proof.
  intros s t P Q (_ & _ & _ & _ & _ & Hs). rewrite s5_out_eq. unfold strm_rel in Hs. cbv zeta in Hs. tauto.
Qed.

Lemma dst_rel_avail : forall s t P Q, dst_rel s t P Q -> RD5.zs_availout (RD5.d_strm t) = cs_avail_out (ds_strm s).
Proof. intros s t P Q (_ & _ & _ & _ & _ & Hs). unfold strm_rel in Hs. cbv zeta in Hs. tauto. Qed.

Lemma pi_facts : forall x t u P F rest, PI x t u P F rest ->
  dinvq x /\ RD5.d_status t = ds_status x /\ RD5.zs_in (RD5.d_strm t) = u
  /\ RD5.zs_out (RD5.d_strm t) = P ++ s5_out x
  /\ RD5.zs_availout (RD5.d_strm t) = cs_avail_out (ds_strm x)
  /\ zlength u <= zlength F.
Proof.
  intros x t u P F rest ((Q & Hrel) & _ & _ & Hq & Eu & _ & Hdi & _).
  split; [exact Hq|]. split; [symmetry; exact (dst_rel_status _ _ _ _ Hrel)|].
  split; [symmetry; exact Eu|]. split; [exact (dst_rel_out _ _ _ _ Hrel)|].
  split; [exact (dst_rel_avail _ _ _ _ Hrel)|].
  rewrite <- Hdi, Eu. unfold zlength. rewrite length_app. lia.
Qed.

Lemma fin_tail_app_r : forall l1 l2, fin_tail (l1 ++ l2) -> fin_tail l2.
Proof. induction l1 as [|o os IH]; intros l2 H; [exact H|]. cbn [app] in H. destruct H as [_ H]. exact (IH l2 H). Qed.

(** ** 3. The first call, from deflateInit2's state and the junk entry (the opening of [m4_sess_b]) *)

Lemma first_call : forall (Gj : N -> Z -> Z) (lv st : Z) (o : s5op) (rest : list s5op),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> s5_op_ok o -> fin_tail (o :: rest) ->
  zlength (op_extra o) < ZRepro.ZR_MAX_INPUT ->
  RD5.defl_new lv RB.Z_DEFLATED 31 8 st = Some (RD5.deflate_reset (DMatchDefs.cf_geom_s 2 lv st) 2)
  /\ dinvq (dinitG2_of Gj cs0 lv st)
  /\ RD5.d_status (RtGzK.setD_junkk (MEntryGz.jk_of (MEntryGz.dinitG2s Gj lv st))
                     (RD5.deflate_reset (DMatchDefs.cf_geom_s 2 lv st) 2))
     = ds_status (dinitG2_of Gj cs0 lv st)
  /\ RD5.zs_out (RD5.d_strm (RtGzK.setD_junkk (MEntryGz.jk_of (MEntryGz.dinitG2s Gj lv st))
                                (RD5.deflate_reset (DMatchDefs.cf_geom_s 2 lv st) 2))) = []
  /\ RD5.zs_in (RD5.d_strm (RtGzK.setD_junkk (MEntryGz.jk_of (MEntryGz.dinitG2s Gj lv st))
                               (RD5.deflate_reset (DMatchDefs.cf_geom_s 2 lv st) 2))) = []
  /\ s5_out (dinitG2_of Gj cs0 lv st) = []
  /\ exists t1,
       RS5.rt_op_step (to_rt o) (RtGzK.setD_junkk (MEntryGz.jk_of (MEntryGz.dinitG2s Gj lv st))
                                   (RD5.deflate_reset (DMatchDefs.cf_geom_s 2 lv st) 2))
       = RD5.DfRet (snd (s5_call (dinitG2_of Gj cs0 lv st) ([] ++ op_extra o) (op_ao o) (op_flush o))) t1
       /\ PI (fst (s5_call (dinitG2_of Gj cs0 lv st) ([] ++ op_extra o) (op_ao o) (op_flush o))) t1
             (skipn (Z.to_nat (s5_used (fst (s5_call (dinitG2_of Gj cs0 lv st) ([] ++ op_extra o) (op_ao o)
                                              (op_flush o))))) ([] ++ op_extra o))
             ([] ++ s5_out (dinitG2_of Gj cs0 lv st)) ([] ++ op_extra o) rest.
Proof.
  intros Gj lv st o rest Hlv Hst Ho Hft Hin.
  assert (Hst' : 0 <= st <= 4) by (unfold Z_FIXED in Hst; lia).
  set (s0 := RD5.deflate_reset (DMatchDefs.cf_geom_s 2 lv st) 2).
  set (k := MEntryGz.jk_of (MEntryGz.dinitG2s Gj lv st)).
  set (x0 := dinitG2_of Gj cs0 lv st).
  set (t0 := RtGzK.setD_junkk k s0).
  pose proof (MEntryGz.m_rt_new_gzs lv st Hlv Hst') as Hnew.
  pose proof Ho as (Hbe & Hao & Hfl).
  assert (Hcap : Chunk.zlen (op_extra o) < 67108864)
    by (unfold ZRepro.ZR_MAX_INPUT in Hin; unfold Chunk.zlen, zlength in *; lia).
  destruct (DEntryGzS.gz_m4_entry Gj lv st (op_extra o) (op_ao o) Hlv Hst' Hbe Hcap ltac:(lia))
    as (Hrel & Hbi & Hem & _ & _ & _).
  assert (Hq : dinvq x0) by exact (dinvq_init _ _ _ _ _ _ _ _ _ _ cs0 lv st Hlv Hst').
  assert (Hji : S5JI.JI t0 []) by exact (S5JI.ji_start lv st s0 k Hnew).
  assert (Ein0 : RD5.zs_in (RD5.d_strm t0) = []) by reflexivity.
  assert (Hn0 : zlength (RD5.zs_in (RD5.d_strm t0) ++ op_extra o) < 2 ^ 31)
    by (rewrite Ein0; cbn [app]; unfold ZRepro.ZR_MAX_INPUT in Hin; unfold zlength in *; lia).
  assert (Ho0 : zlength ([] ++ s5_out x0) <= 4294967290) by (vm_compute; discriminate).
  assert (Ef0 : RD5.d_status t0 = RD5.FINISH_STATE ->
                RD5.zs_in (RD5.d_strm t0) = [] /\ Forall (fun o' => op_extra o' = []) (o :: rest))
    by (intros E; vm_compute in E; discriminate E).
  split; [exact Hnew|]. split; [exact Hq|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Ein0|]. split; [reflexivity|].
  exact (post_call x0 t0 [] [] [] o rest Hrel Hbi Hem Hq Ho Hft Hbe Hn0 eq_refl eq_refl Hji eq_refl Ho0 eq_refl Ef0).
Qed.

(** ** 4. [run_rel] with the session relation kept at the end *)

Theorem run_rel_pi : forall ops x t u P F xe ue codes outs rest,
  PI x t u P F (ops ++ rest) -> Forall s5_op_ok ops -> fin_tail (ops ++ rest) ->
  zlength F + zlength (s5_fed ops) < ZRepro.ZR_MAX_INPUT ->
  zlength (P ++ s5_out x ++ outs) <= 4294967290 ->
  s5_run x u ops = (xe, ue, codes, outs) ->
  exists t' P', RS5.rt_run (map to_rt ops) t = Some (codes, t') /\ PI xe t' ue P' (F ++ s5_fed ops) rest
    /\ P' ++ s5_out xe = P ++ s5_out x ++ outs.
Proof.
  induction ops as [|o os IH]; intros x t u P F xe ue codes outs rest HP Hok Hft Hin Hout Hrun.
  - cbn [s5_run] in Hrun. injection Hrun as <- <- <- <-.
    exists t, P. split; [reflexivity|]. split.
    + unfold s5_fed. cbn [map concat]. rewrite app_nil_r. exact HP.
    + rewrite app_nil_r. reflexivity.
  - cbn [s5_run] in Hrun.
    destruct (s5_run (fst (s5_call x (u ++ op_extra o) (op_ao o) (op_flush o)))
                (skipn (Z.to_nat (s5_used (fst (s5_call x (u ++ op_extra o) (op_ao o) (op_flush o)))))
                   (u ++ op_extra o)) os) as [[[x2 u2] cs'] out'] eqn:E.
    injection Hrun as <- <- <- <-.
    pose proof (Forall_inv Hok) as Ho. pose proof (Forall_inv_tail Hok) as Hos.
    cbn [app] in HP, Hft. pose proof Hft as [_ Hft2].
    assert (Hfed : s5_fed (o :: os) = op_extra o ++ s5_fed os) by reflexivity.
    rewrite Hfed, zlength_app in Hin.
    pose proof (zlength_nonneg (s5_fed os)) as Z1.
    assert (Hout1 : zlength (P ++ s5_out x) <= 4294967290).
    { eapply Z.le_trans; [|exact Hout]. rewrite app_assoc. apply zlength_prefix. }
    destruct (pi_step x t u P F o (os ++ rest) HP Ho Hft ltac:(lia) Hout1) as (t1 & Hst & HP1).
    destruct (IH _ t1 _ _ _ x2 u2 cs' out' rest HP1 Hos Hft2
                ltac:(rewrite zlength_app; lia) ltac:(rewrite <- !app_assoc; exact Hout) E)
      as (t' & P' & Hr' & HP' & EP').
    exists t', P'. split.
    + cbn [map RS5.rt_run]. rewrite Hst, Hr'. reflexivity.
    + split.
      * rewrite Hfed, app_assoc. exact HP'.
      * rewrite EP'. rewrite <- !app_assoc. reflexivity.
Qed.

(** ** 5. The next op of a session: its RT step, with RT's output and room S5's *)

Lemma sess_next : forall (Gj : N -> Z -> Z) (lv st : Z) (ops : list s5op) (o : s5op) (x : deflate_state)
    (u codes outs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> Forall s5_op_ok ops -> s5_op_ok o -> fin_tail (ops ++ [o]) ->
  s5_run (dinitG2_of Gj cs0 lv st) [] ops = (x, u, codes, outs) ->
  zlength (s5_fed ops) + zlength (op_extra o) < ZRepro.ZR_MAX_INPUT ->
  zlength outs <= 4294967290 ->
  exists s0 k t t1,
    RD5.defl_new lv RB.Z_DEFLATED 31 8 st = Some s0
    /\ RS5.rt_run (map to_rt ops) (RtGzK.setD_junkk k s0) = Some (codes, t)
    /\ RS5.rt_op_step (to_rt o) t = RD5.DfRet (snd (s5_call x (u ++ op_extra o) (op_ao o) (op_flush o))) t1
    /\ dinvq x /\ RD5.d_status t = ds_status x /\ RD5.zs_in (RD5.d_strm t) = u
    /\ zlength u <= zlength (s5_fed ops)
    /\ RD5.zs_out (RD5.d_strm t1)
       = RD5.zs_out (RD5.d_strm t) ++ s5_out (fst (s5_call x (u ++ op_extra o) (op_ao o) (op_flush o)))
    /\ RD5.zs_availout (RD5.d_strm t1) = cs_avail_out (ds_strm (fst (s5_call x (u ++ op_extra o) (op_ao o) (op_flush o)))).
Proof.
  intros Gj lv st ops o x u codes outs Hlv Hst Hok Ho Hft Hrun Hin Hout.
  pose proof (zlength_nonneg (s5_fed ops)) as Z0. pose proof (zlength_nonneg (op_extra o)) as Z0'.
  destruct ops as [|o1 os].
  - cbn [s5_run] in Hrun. injection Hrun as <- <- <- <-.
    assert (Hf0 : zlength (s5_fed []) = 0) by reflexivity.
    destruct (first_call Gj lv st o [] Hlv Hst Ho Hft ltac:(lia))
      as (Hnew & Hq & Est & Eo0 & Ein0 & Eso & t1 & Hst1 & HP1).
    destruct (pi_facts _ _ _ _ _ _ HP1) as (_ & _ & _ & Eo1 & Ea1 & _).
    exists (RD5.deflate_reset (DMatchDefs.cf_geom_s 2 lv st) 2), (MEntryGz.jk_of (MEntryGz.dinitG2s Gj lv st)),
      (RtGzK.setD_junkk (MEntryGz.jk_of (MEntryGz.dinitG2s Gj lv st)) (RD5.deflate_reset (DMatchDefs.cf_geom_s 2 lv st) 2)),
      t1.
    split; [exact Hnew|]. split; [reflexivity|]. split; [exact Hst1|]. split; [exact Hq|]. split; [exact Est|].
    split; [exact Ein0|]. split; [cbn; lia|].
    split; [rewrite Eo1, Eo0, Eso; reflexivity | exact Ea1].
  - cbn [app] in Hft. pose proof Hft as [_ Hft2].
    pose proof (Forall_inv Hok) as Ho1. pose proof (Forall_inv_tail Hok) as Hos.
    assert (Hfed : s5_fed (o1 :: os) = op_extra o1 ++ s5_fed os) by reflexivity.
    rewrite Hfed, zlength_app in Hin. pose proof (zlength_nonneg (s5_fed os)) as Z1.
    pose proof (zlength_nonneg (op_extra o1)) as Z2.
    destruct (first_call Gj lv st o1 (os ++ [o]) Hlv Hst Ho1 Hft ltac:(lia))
      as (Hnew & _ & _ & _ & _ & Eso & t1 & Hst1 & HP1).
    cbn [s5_run] in Hrun.
    set (r1 := s5_call (dinitG2_of Gj cs0 lv st) ([] ++ op_extra o1) (op_ao o1) (op_flush o1)) in *.
    destruct (s5_run (fst r1) (skipn (Z.to_nat (s5_used (fst r1))) ([] ++ op_extra o1)) os)
      as [[[x2 u2] cs'] out'] eqn:E.
    injection Hrun as <- <- <- <-.
    destruct (run_rel_pi os (fst r1) t1 _ _ _ x2 u2 cs' out' [o] HP1 Hos Hft2
                ltac:(cbn [app]; lia)
                ltac:(rewrite Eso; cbn [app]; exact Hout) E) as (t' & P' & Hr' & HP' & EP').
    destruct (pi_facts _ _ _ _ _ _ HP') as (Hq & Est & Ein & Eo' & _ & Hul).
    assert (Hfto : fin_tail [o]) by exact (fin_tail_app_r os [o] Hft2).
    assert (Hin2 : zlength (([] ++ op_extra o1) ++ s5_fed os) + zlength (op_extra o) < ZRepro.ZR_MAX_INPUT)
      by (cbn [app]; rewrite zlength_app; lia).
    assert (Hout2 : zlength (P' ++ s5_out x2) <= 4294967290)
      by (rewrite EP', Eso; cbn [app]; exact Hout).
    destruct (pi_step x2 t' u2 P' _ o [] HP' Ho Hfto Hin2 Hout2) as (t2 & Hst2 & HP2).
    destruct (pi_facts _ _ _ _ _ _ HP2) as (_ & _ & _ & Eo2 & Ea2 & _).
    exists (RD5.deflate_reset (DMatchDefs.cf_geom_s 2 lv st) 2), (MEntryGz.jk_of (MEntryGz.dinitG2s Gj lv st)), t', t2.
    split; [exact Hnew|]. split.
    { cbn [map RS5.rt_run]. rewrite Hst1, Hr'. reflexivity. }
    split; [exact Hst2|]. split; [exact Hq|]. split; [exact Est|]. split; [exact Ein|].
    split.
    { eapply Z.le_trans; [exact Hul|]. rewrite Hfed. cbn [app]. rewrite !zlength_app. lia. }
    split; [rewrite Eo2, Eo'; reflexivity | exact Ea2].
Qed.

(** ** 6. FIN1 / FIN2 in session form *)

Theorem fin2_sess : forall (Gj : N -> Z -> Z) (lv st : Z) (ops : list s5op) (x : deflate_state)
    (u codes outs extra : list Z) (ao : Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> Forall s5_op_ok ops -> fin_tail (ops ++ [mkOp extra ao Z_FINISH]) ->
  s5_run (dinitG2_of Gj cs0 lv st) [] ops = (x, u, codes, outs) ->
  bytes_ok extra -> 0 < ao < 2 ^ 31 ->
  zlength (s5_fed ops) + zlength extra < ZRepro.ZR_MAX_INPUT -> zlength outs <= 4294967290 ->
  (ds_status x <> FINISH_STATE \/ u ++ extra = []) ->
  snd (s5_call x (u ++ extra) ao Z_FINISH) <> Z_BUF_ERROR
  /\ (snd (s5_call x (u ++ extra) ao Z_FINISH) = Z_OK ->
      GzDefs.zlen (s5_out (fst (s5_call x (u ++ extra) ao Z_FINISH))) = ao).
Proof.
  intros Gj lv st ops x u codes outs extra ao Hlv Hst Hok Hft Hrun Hbe Hao Hin Hout Hpre.
  assert (Ho : s5_op_ok (mkOp extra ao Z_FINISH)) by (split; [exact Hbe|]; split; [exact Hao | right; reflexivity]).
  destruct (sess_next Gj lv st ops (mkOp extra ao Z_FINISH) x u codes outs Hlv Hst Hok Ho Hft Hrun Hin Hout)
    as (s0 & k & t & t1 & Hnew & Hrt & Hstep & Hq & Est & Ein & Hul & Eo & Ea).
  cbn [op_extra op_ao op_flush to_rt] in Hstep, Eo, Ea.
  destruct (m1_calls_junk_whole lv 31 st s0 k (map to_rt ops) codes t eq_refl (or_intror eq_refl) Hnew
              (ops_m1 ops Hok) Hrt) as (_ & _ & HF2).
  assert (Hm1 : RtSession.m1_op (RtSession.RtCall extra ao Z_FINISH))
    by exact (Forall_inv (ops_m1 [mkOp extra ao Z_FINISH] ltac:(constructor; [exact Ho | constructor]))).
  assert (Hnd : RD5.d_status t = RD5.FINISH_STATE -> RD5.zs_in (RD5.d_strm t) ++ extra = []).
  { intros E. rewrite Ein. destruct Hpre as [Hs | Hn]; [|exact Hn].
    exfalso. apply Hs. rewrite <- Est, E. reflexivity. }
  destruct (HF2 extra ao _ t1 Hm1 Hnd Hstep) as [Hc | (Hc & Ha0)].
  - split.
    + intros E. rewrite E in Hc. vm_compute in Hc. discriminate Hc.
    + intros E. rewrite E in Hc. vm_compute in Hc. discriminate Hc.
  - split.
    + intros E. rewrite E in Hc. vm_compute in Hc. discriminate Hc.
    + intros _.
      assert (Hul' : GzDefs.zlen (u ++ extra) < 2 ^ 31).
      { unfold GzDefs.zlen, zlength in *. rewrite length_app. unfold ZRepro.ZR_MAX_INPUT in Hin. lia. }
      assert (Hfl : 0 <= Z_FINISH <= Z_BLOCK)
        by (split; apply Z.leb_le; vm_compute; reflexivity).
      destruct (s5_call_facts x (u ++ extra) ao Z_FINISH Hq Hul' ltac:(lia) Hfl) as (_ & _ & Hsum & _).
      rewrite Ha0 in Ea. lia.
Qed.

Theorem fin1_sess : forall (Gj : N -> Z -> Z) (lv st : Z) (ops : list s5op) (x : deflate_state)
    (u codes outs extra : list Z) (ao : Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> Forall s5_op_ok ops -> fin_tail (ops ++ [mkOp extra ao Z_FINISH]) ->
  s5_run (dinitG2_of Gj cs0 lv st) [] ops = (x, u, codes, outs) ->
  bytes_ok extra -> 0 < ao < 2 ^ 31 ->
  zlength (s5_fed ops) + zlength extra < ZRepro.ZR_MAX_INPUT -> zlength outs <= 4294967290 ->
  ds_status x <> FINISH_STATE ->
  0 < GzDefs.zlen (s5_out (fst (s5_call x (u ++ extra) ao Z_FINISH))).
Proof.
  intros Gj lv st ops x u codes outs extra ao Hlv Hst Hok Hft Hrun Hbe Hao Hin Hout Hs.
  assert (Ho : s5_op_ok (mkOp extra ao Z_FINISH)) by (split; [exact Hbe|]; split; [exact Hao | right; reflexivity]).
  destruct (sess_next Gj lv st ops (mkOp extra ao Z_FINISH) x u codes outs Hlv Hst Hok Ho Hft Hrun Hin Hout)
    as (s0 & k & t & t1 & Hnew & Hrt & Hstep & Hq & Est & Ein & Hul & Eo & Ea).
  cbn [op_extra op_ao op_flush to_rt] in Hstep, Eo, Ea.
  destruct (m1_calls_junk_whole lv 31 st s0 k (map to_rt ops) codes t eq_refl (or_intror eq_refl) Hnew
              (ops_m1 ops Hok) Hrt) as (_ & HF1 & _).
  assert (Hm1 : RtSession.m1_op (RtSession.RtCall extra ao Z_FINISH))
    by exact (Forall_inv (ops_m1 [mkOp extra ao Z_FINISH] ltac:(constructor; [exact Ho | constructor]))).
  assert (Hns : RD5.d_status t <> RD5.FINISH_STATE) by (rewrite Est; exact Hs).
  destruct (HF1 extra ao _ t1 Hm1 Hns Hstep) as [_ Hlt].
  rewrite Eo in Hlt. unfold Chunk.zlen, GzDefs.zlen in *. rewrite length_app in Hlt. lia.
Qed.
