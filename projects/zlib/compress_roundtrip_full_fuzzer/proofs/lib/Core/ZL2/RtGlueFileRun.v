(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtGlueFileRun — G6, part 2: streaming-file mode (stream_file) from DH and IH (          ,           ).

    1. The deflate-only run over the file is RtGlueMem's [dcont] at the plan with no finish on the last piece
       ([plf]): stream_file reads the file in the same pieces (a read of st_in bytes at an offset gives the same bytes
       as stream_mem's min-cut piece) and finishes with an empty read.
    2. The real run is mem_run's, with the STOP paths: a failed read of either descriptor, or a STOP inside a step's
       feed or drain.  At a STOP the deflate state is reachable ([dreach], RtGlueReach) and so is the inflate state
       ([ireach]), so run_end(false) passes (DH_END, IH7).
    3. At the end: file_tail (the counters, the second descriptor's buffer empty, one more read at end of file) and
       run_end(true).
    The file holds bytes and is shorter than 2^63 bytes: RtGlueIface's FS_LEN (r4), the glue's one file-size premise,
    passed through and not discharged here.
    4. G7: RT_GLUE, by streaming-file mode (this file) or whole-file mode (RtGlueMemRun's entry_whole_glue).
    r9 (          ,           , RtGlueIface r9): the run is taken at a size class [PE] of the stream (IH2P / IH3P /
    IH4P, [PE enc]).  r8's stream_file_glue / rt_glue use every stream (from r8's IH); the new stream_file_glue64
    splits the file's stream at 2^64 - 6 bytes: enc64 by IH64 (the 64 inflate tops), enclong by IHL (the named
    long-stream premise); rt_glue64 proves RT_GLUE64. *)

From Stdlib Require Import ZArith List Lia Bool Arith Wf_nat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.J1FrameE1
  Core.ZL2.J1FrameE2 Core.ZL2.RtLoop Core.ZL2.RtGlueIface Core.ZL2.RtGlueFuel Core.ZL2.RtGlueDefl Core.ZL2.RtGlueIrun
  Core.ZL2.RtGlueJ1 Core.ZL2.RtGlueFeed Core.ZL2.RtGluePlan Core.ZL2.RtGlueSettings Core.ZL2.RtGlueMem
  Core.ZL2.RtGlueMemRun Core.ZL2.RtGlueReach Core.ZL2.RtGlueFile Core.ZL2.RtGlueIfaceP.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. Small facts *)

(** stream_file's deflate-only run: stream_mem's with no finish on the last piece *)
Definition plf (pl : rt_plan) : rt_plan :=
  mkPlan (p_set pl) (p_file pl) false (p_nd pl) (p_d pl) (p_ni pl) (p_i pl).

Lemma dstep_plf : forall pl k, dstep (plf pl) k = dstep pl k.
Proof. reflexivity. Qed.

Lemma firstn_min_skipn : forall (l : list Z) off a, 0 <= off <= rlen l -> 0 <= a ->
  firstn (Z.to_nat (Z.min (rlen l - off) a)) (skipn (Z.to_nat off) l) = firstn (Z.to_nat a) (skipn (Z.to_nat off) l).
Proof.
  intros l off a Ho Ha. destruct (Z.le_ge_cases a (rlen l - off)) as [H|H].
  - rewrite Z.min_r by lia. reflexivity.
  - rewrite Z.min_l by lia.
    assert (E1 : forall n, (length (skipn (Z.to_nat off) l) <= n)%nat ->
                 firstn n (skipn (Z.to_nat off) l) = skipn (Z.to_nat off) l)
      by (intros n Hn; apply firstn_all2; exact Hn).
    rewrite (E1 (Z.to_nat (rlen l - off))) by (rewrite length_skipn; unfold rlen in *; lia).
    rewrite (E1 (Z.to_nat a)) by (rewrite length_skipn; unfold rlen in *; lia).
    reflexivity.
Qed.

Lemma dfls_in6 : forall fl, In fl dfls -> In fl [0; 1; 2; 3; 4; 5].
Proof.
  intros fl H. unfold dfls, RZ_NO_FLUSH, RZ_PARTIAL_FLUSH, RZ_SYNC_FLUSH, RZ_FULL_FLUSH, RZ_BLOCK in H.
  cbn [In] in H |- *. lia.
Qed.

Lemma fin_in6 : In RZ_FINISH [0; 1; 2; 3; 4; 5].
Proof. unfold RZ_FINISH. cbn [In]. lia. Qed.

Lemma droom_range : forall fl room, 1 <= room <= RT_PIECE_MAX -> 1 <= droom fl room <= RT_PIECE_MAX.
Proof. intros fl room H. unfold droom. dif; unfold RT_PIECE_MAX in *; lia. Qed.

(** ** 2. One step of the loops, unfolded *)

Lemma file_loop_fail : forall zo pl fs F r off total dk,
  fs_read fs (r_k zo r) off (st_in (dstep pl dk)) = None ->
  file_loop zo pl fs (S F) r off total dk = ROk (false, add_ev zo r (EvRead 1 (st_in (dstep pl dk)) (-1)), total).
Proof. intros zo pl fs F r off total dk Hr. cbn [file_loop]. rewrite Hr. reflexivity. Qed.

Lemma file_loop_step : forall zo pl fs F r off total dk st bs r1,
  dstep pl dk = st -> fs_read fs (r_k zo r) off (st_in st) = Some bs -> (rlen bs =? 0) = false ->
  r1 = add_ev zo r (EvRead 1 (st_in st) (rlen bs)) ->
  file_loop zo pl fs (S F) r off total dk =
  rbind (deflate_step zo pl fs F r1 bs (st_flush st) (st_out st))
    (fun '(go, r2) => if go then file_loop zo pl fs F r2 (off + rlen bs) (total + rlen bs) (S dk)
                      else ROk (false, r2, total + rlen bs)).
Proof.
  intros zo pl fs F r off total dk st bs r1 Est Hr Hn Er1. subst st r1. cbn [file_loop]. rewrite Hr.
  cbv beta iota zeta. rewrite Hn. reflexivity.
Qed.

Lemma file_loop_eof : forall zo pl fs F r off total dk st r1,
  dstep pl dk = st -> fs_read fs (r_k zo r) off (st_in st) = Some [] ->
  r1 = add_ev zo r (EvRead 1 (st_in st) (rlen [])) ->
  file_loop zo pl fs (S F) r off total dk =
  rbind (deflate_step zo pl fs F r1 [] RZ_FINISH (st_out st)) (fun '(go, r2) => ROk (go, r2, total)).
Proof. intros zo pl fs F r off total dk st r1 Est Hr Er1. subst st r1. cbn [file_loop]. rewrite Hr. reflexivity. Qed.

Lemma deflate_step_dl : forall zo pl fs F r p fl room x r',
  dloop zo pl fs F (set_din zo r p) fl (droom fl room) 0 = ROk (x, r') ->
  deflate_step zo pl fs F r p fl room =
  match x with
  | DXStop => ROk (false, r')
  | DXEnd => ROk (true, r')
  | DXBreak =>
      if (fl =? RZ_PARTIAL_FLUSH) || (fl =? RZ_SYNC_FLUSH) || (fl =? RZ_FULL_FLUSH) then inflate_drain zo pl fs F r' 0
      else ROk (true, r')
  end.
Proof. intros zo pl fs F r p fl room x r' H. unfold deflate_step. rewrite H. reflexivity. Qed.

Lemma run_init_ok : forall zo pl s_init s0 es k tr, dinit_of zo (stg pl) = (RZ_OK, s_init) ->
  i_init zo (s_iwbits (p_set pl)) = (RZ_OK, s0) ->
  run_init zo pl es k tr = ROk (mkRun zo s_init s0 [] [] 0%nat false es k tr).
Proof.
  intros zo pl s_init s0 es k tr Hdi Hi0. unfold run_init. cbv zeta. unfold dinit_of, stg in Hdi. rewrite Hdi.
  unfold chk. rewrite Z.eqb_refl. cbn [orb rbind]. rewrite Hi0. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma run_end_false_ok : forall zo (r : rrun zo),
  (d_end zo (r_ds zo r) = RZ_OK \/ d_end zo (r_ds zo r) = RZ_DATA_ERROR) -> i_end zo (r_is zo r) = RZ_OK ->
  run_end zo r false = ROk tt.
Proof. intros zo r Hd Hi. unfold run_end. rewrite Hi. destruct Hd as [E|E]; rewrite E; reflexivity. Qed.

Lemma run_end_true_ok : forall zo (r : rrun zo),
  d_end zo (r_ds zo r) = RZ_OK -> i_end zo (r_is zo r) = RZ_OK -> run_end zo r true = ROk tt.
Proof. intros zo r Hd Hi. unfold run_end. rewrite Hi, Hd. reflexivity. Qed.

(** dcont's first step, at a plan with no finish on the last piece, and its last *)
Lemma dcont_step : forall zo pl D F s off dk out enc,
  p_finlast pl = false -> off < rlen D ->
  dcont zo pl D (S F) s off dk false out = ROk enc ->
  exists x s' o,
    dstep_only zo F s (firstn (Z.to_nat (Z.min (rlen D - off) (st_in (dstep pl dk)))) (skipn (Z.to_nat off) D))
      (st_flush (dstep pl dk)) (droom (st_flush (dstep pl dk)) (st_out (dstep pl dk))) 0 = ROk (x, s', o)
    /\ dcont zo pl D (S F) s' (off + Z.min (rlen D - off) (st_in (dstep pl dk))) (S dk)
         (st_flush (dstep pl dk) =? RZ_FINISH) (out ++ o) = ROk enc.
Proof.
  intros zo pl D F s off dk out enc Hf Hlt Hc.
  unfold dcont in Hc. cbn [dmem] in Hc. destruct (Z.ltb_spec off (rlen D)) as [_|C]; [|lia].
  rewrite Hf in Hc. cbn [andb orb] in Hc.
  destruct (dstep_only zo F s _ _ _ 0) as [[[x s'] o]| |] eqn:Hd; cbn [rbind] in Hc; try discriminate.
  exists x, s', o. split; [reflexivity|].
  destruct (dmem zo pl D F s' _ (S dk) _ (out ++ o)) as [res| |] eqn:Em; cbn [rbind] in Hc; try discriminate.
  unfold dcont. rewrite (dmem_more zo pl D F (S F) _ _ _ _ _ _ ltac:(lia) Em). cbn [rbind]. exact Hc.
Qed.

Lemma dcont_end : forall zo pl D F s dk out enc,
  dcont zo pl D F s (rlen D) dk false out = ROk enc ->
  exists x s' o, dstep_only zo F s [] RZ_FINISH (droom RZ_FINISH (st_out (dstep pl dk))) 0 = ROk (x, s', o)
    /\ out ++ o = enc.
Proof.
  intros zo pl D F s dk out enc Hc.
  destruct F as [|F']; [unfold dcont in Hc; cbn in Hc; discriminate|].
  unfold dcont in Hc. rewrite dmem_at_end in Hc. cbn [rbind dfinal] in Hc.
  destruct (dstep_only zo (S F') s [] RZ_FINISH (droom RZ_FINISH (st_out (dstep pl dk))) 0) as [[[x s'] o]| |] eqn:Hd;
    cbn [rbind] in Hc; try discriminate.
  inversion Hc as [Henc]. exists x, s', o. split; [reflexivity | first [exact Henc | reflexivity]].
Qed.

(** ** 3. The run over a regular file *)

Section FRun.
Variables (zo : zops) (pl : rt_plan) (fs : rt_fs) (d : list Z).
Hypothesis Hfile : fs_file fs = RFReg d.
Variable dh_reach : DH_REACH zo.
Hypotheses (HDS : DH_STEP zo dh_reach) (HDC : DH_CNT zo dh_reach).
(** r9: the stream's size class *)
Variable PE : list Z -> Prop.
Hypotheses (HI2 : IH2P PE zo) (HI4 : IH4P PE zo) (HIC : IHC zo).
Variable K : nat.
Hypotheses (HK : (K <= 1022)%nat) (HI3 : IH3P PE zo K).
Hypotheses (Hplan : plan_ok pl) (Hset : harness_set (p_set pl)) (HD : bytes d) (HDl : rlen d < 2 ^ 63).
Variable enc : list Z.
Hypothesis HJ : J1Frame (ff pl) (ww pl) enc d.
Hypothesis HPE : PE enc.
Variable s0 : IS zo.
Hypothesis Hi0 : i_init zo (s_iwbits (p_set pl)) = (RZ_OK, s0).
Variable s_init : DS zo.

Lemma Hiwbf : rt_iwb_ok (ff pl) (ww pl) (s_iwbits (p_set pl)).
Proof. destruct Hset as (_ & _ & _ & _ & _ & _ & H). exact H. Qed.

Lemma HXBf : rlen d + RT_PIECE_MAX < 2 ^ 64.
Proof. unfold RT_PIECE_MAX. lia. Qed.

Lemma HplanIf : forall k, 1 <= st_in (istep pl k) <= RT_PIECE_MAX /\ 1 <= st_out (istep pl k) <= RT_PIECE_MAX
  /\ In (st_flush (istep pl k)) [RZ_NO_FLUSH; RZ_SYNC_FLUSH; RZ_BLOCK; RZ_TREES; RZ_FINISH].
Proof. intros k. destruct Hplan as [_ H]. exact (H k). Qed.

Definition IIf (r : rrun zo) (out : list Z) : Prop := IINV zo s0 EXPf r out.

Lemma FEEDf : forall r out made last, IIf r out -> (exists rest, out ++ made ++ rest = enc) ->
  (last = true -> out ++ made = enc) ->
  exists n go r', inflate_feed zo pl fs n r made 0 last = ROk (go, r') /\ (go = true -> IIf r' (out ++ made))
    /\ (go = false -> True /\ ireach zo s0 (r_is zo r')) /\ (go = true -> last = true -> r_end zo r' = true).
Proof.
  exact (FEED_ok zo pl fs PE HI2 K HK HI3 (ff pl) (ww pl) enc d (s_iwbits (p_set pl)) s0 HJ HPE HXBf Hiwbf Hi0 HplanIf EXPf
           True (HEXPf zo fs d Hfile) HIC).
Qed.

Lemma IIf_ds : forall r out x y, IIf r out -> IIf (set_ds_din zo r x y) out.
Proof. intros r out x y H. exact (IINV_ds zo s0 EXPf r out x y H). Qed.

Lemma IIf_ev : forall r out e, IIf r out -> IIf (add_ev zo r e) out.
Proof. intros r out e H. destruct r; exact H. Qed.

Lemma IIf_reach : forall r out, IIf r out -> ireach zo s0 (r_is zo r).
Proof.
  intros r out (_ & ops & obs & outs & _ & Hops & _ & Hrun & _).
  exact (proj1 (reach_of_run zo (ff pl) (ww pl) enc d (s_iwbits (p_set pl)) s0 HJ Hiwbf Hi0 HIC ops _ _ _ _ Hops Hrun)).
Qed.

(** what a STOP leaves: both states reachable *)
Definition STOPR (r : rrun zo) : Prop := dreach zo s_init (r_ds zo r) /\ ireach zo s0 (r_is zo r).

Lemma STOPR_ev : forall r e, STOPR r -> STOPR (add_ev zo r e).
Proof. intros r e H. destruct r; exact H. Qed.

Lemma fdloop_more : forall n m r fl room st res, (n <= m)%nat ->
  dloop zo pl fs n r fl room st = ROk res -> dloop zo pl fs m r fl room st = ROk res.
Proof.
  intros n m r fl room st res Hle H. destruct (dloop_mono zo pl fs n m r fl room st Hle) as [E|E];
    rewrite H in E; [discriminate | symmetry; exact E].
Qed.

Lemma fdrain_more : forall n m r st res, (n <= m)%nat ->
  inflate_drain zo pl fs n r st = ROk res -> inflate_drain zo pl fs m r st = ROk res.
Proof.
  intros n m r st res Hle H. destruct (inflate_drain_mono zo pl fs n m r st Hle) as [E|E];
    rewrite H in E; [discriminate | symmetry; exact E].
Qed.

Lemma file_loop_more : forall n m r off total dk res, (n <= m)%nat ->
  file_loop zo pl fs n r off total dk = ROk res -> file_loop zo pl fs m r off total dk = ROk res.
Proof.
  intros n m r off total dk res Hle H. destruct (file_loop_mono zo pl fs n m r off total dk Hle) as [E|E];
    rewrite H in E; [discriminate | symmetry; exact E].
Qed.

(** One step through dloop, in streaming-file mode: the same calls as the deflate-only step, or a STOP. *)
Lemma fstep_dloop : forall F1 s p fl room x s' o r out,
  dstep_only zo F1 s p fl room 0 = ROk (x, s', o) ->
  r_ds zo r = s -> IIf r out -> dreach zo s_init s -> bytes p -> 1 <= room <= RT_PIECE_MAX -> In fl [0; 1; 2; 3; 4; 5] ->
  (exists rest, out ++ o ++ rest = enc) -> (x = DXEnd -> out ++ o = enc) ->
  exists Fl x' r2, dloop zo pl fs Fl (set_din zo r p) fl room 0 = ROk (x', r2)
    /\ ((x' = x /\ r_ds zo r2 = s' /\ IIf r2 (out ++ o) /\ (x = DXBreak -> r_din zo r2 = [])
         /\ (x = DXEnd -> r_end zo r2 = true))
        \/ (x' = DXStop /\ STOPR r2)).
Proof.
  intros F1 s p fl room x s' o r out Hd Es Hi Hr Hb Hroom Hfl Hpre Hend.
  destruct (dloop_sim zo pl fs IIf IIf_ds enc (fun r => True /\ ireach zo s0 (r_is zo r)) (fun r => r_end zo r = true)
              FEEDf F1 s p fl room 0 x s' o Hd
              (set_din zo r p) out Es eq_refl (IIf_ds r out (r_ds zo r) p Hi) Hpre Hend)
    as [Fl [x' [r2 [Hl Hor]]]].
  exists Fl, x', r2. split; [exact Hl|].
  destruct Hor as [H1 | [Hx [_ Hir]]]; [left; exact H1|].
  right. split; [exact Hx|]. unfold STOPR. split; [|exact Hir].
  pose proof (dloop_dreach zo pl fs s_init Fl (set_din zo r p) fl room 0
                ltac:(change (dreach zo s_init (r_ds zo r)); rewrite Es; exact Hr) Hb Hroom Hfl) as Hdr.
  rewrite Hl in Hdr. destruct Hdr as [Hdr _]. exact Hdr.
Qed.

(** The drain after a marker step, in streaming-file mode: it ends, or STOPs. *)
Lemma fstep_drain : forall r2 s' fed out,
  r_ds zo r2 = s' -> r_din zo r2 = [] -> IIf r2 out ->
  dh_reach (stg pl) s' fed out -> fed = firstn (length fed) d ->
  J1FlushPoint2 (ff pl) out (length out) fed -> (exists rest, enc = out ++ rest) ->
  exists Fd go r3, inflate_drain zo pl fs Fd r2 0 = ROk (go, r3) /\ r_ds zo r3 = s' /\ r_din zo r3 = []
    /\ (go = true -> IIf r3 out) /\ (go = false -> ireach zo s0 (r_is zo r3)).
Proof.
  intros r2 s' fed out Es Edin Hi Hr Hfed Hfp [rest Hrest].
  assert (Hfed_len : (length fed <= length d)%nat).
  { rewrite Hfed, length_firstn. lia. }
  destruct (HDC _ _ _ _ Hr) as [Htin _].
  assert (Htin' : d_tin zo (r_ds zo r2) = Z.of_nat (length fed)).
  { rewrite Es, Htin. unfold rlen. apply Z.mod_small. unfold rlen in HDl. lia. }
  assert (Hfp2 : J1FlushPoint2 (ff pl) enc (length out) (firstn (length fed) d)).
  { rewrite <- Hfed, Hrest. apply j1_flushpoint2_app; [lia | exact Hfp]. }
  destruct Hi as (Hu & ops & obs & outs & Hfd & Hops & Hfo & Hrun & Hend & Hexp).
  assert (HDI2 : DI zo K enc s0 EXPf (length out) (length fed) r2 0 ops obs outs).
  { split; [exact Hfd|]. split; [exact Hops|]. split; [rewrite Hfo, Hrest, firstn_app, Nat.sub_diag, firstn_all; cbn; rewrite app_nil_r; reflexivity|].
    split; [exact Hu|]. split; [exact Hrun|]. split; [exact Hend|]. split; [exact Hexp|].
    split; [lia|]. split; [intros _; lia|]. intros _ C. lia. }
  destruct (drain_loop zo pl fs PE HI2 K HK HI3 (ff pl) (ww pl) enc d (s_iwbits (p_set pl)) s0 HJ HPE HXBf Hiwbf Hi0 HplanIf
              EXPf True (HEXPf zo fs d Hfile) HIC HI4 (length out) (length fed) Hfp2 Hfed_len HDl _ r2 0 ops obs outs
              Htin' (le_n _) HDI2) as [Fd [go [r3 [Hd [Hgo Hstop]]]]].
  pose proof (drain_keep zo pl fs Fd (r_ds zo r2) [] r2 0 ltac:(split; [reflexivity | exact Edin])) as Kd.
  rewrite Hd in Kd. destruct Kd as [Kd1 Kd2].
  exists Fd, go, r3. split; [exact Hd|]. split; [rewrite Kd1; exact Es|]. split; [exact Kd2|]. split.
  - intros Hg. destruct (Hgo Hg) as [ops' [obs' [outs' [HDI3 _]]]].
    destruct HDI3 as (Hfd3 & Hops3 & Hfo3 & Hu3 & Hrun3 & Hend3 & Hexp3 & _).
    split; [exact Hu3|]. exists ops', obs', outs'. split; [exact Hfd3|]. split; [exact Hops3|].
    split; [rewrite Hfo3, Hrest, firstn_app, Nat.sub_diag, firstn_all; cbn; rewrite app_nil_r; reflexivity|].
    split; [exact Hrun3|]. split; [exact Hend3 | exact Hexp3].
  - intros Hg. exact (proj2 (Hstop Hg)).
Qed.

(** file_loop's outcome: GO at end of file with Z_STREAM_END and the counters, or a STOP with both states
    reachable *)
Definition FPOST (go : bool) (r' : rrun zo) (total : Z) : Prop :=
  (go = true -> total = rlen d /\ IIf r' enc /\ r_end zo r' = true /\ d_end zo (r_ds zo r') = RZ_OK
     /\ d_tin zo (r_ds zo r') = rlen d mod 2 ^ 64 /\ d_tout zo (r_ds zo r') = rlen enc mod 2 ^ 64)
  /\ (go = false -> STOPR r').

Lemma file_run : forall gap r off dk out F,
  (Z.to_nat (rlen d - off) <= gap)%nat -> 0 <= off <= rlen d ->
  dh_reach (stg pl) (r_ds zo r) (firstn (Z.to_nat off) d) out -> IIf r out -> dreach zo s_init (r_ds zo r) ->
  dcont zo (plf pl) d F (r_ds zo r) off dk false out = ROk enc ->
  exists Fm go r' total, file_loop zo pl fs Fm r off off dk = ROk (go, r', total) /\ FPOST go r' total.
Proof.
  induction gap as [gap IH] using lt_wf_ind.
  intros r off dk out F Hg Hoff Hr Hi Hdr Hc.
  destruct Hplan as [Hpd _].
  destruct (Hpd dk) as (Hin & Hout & Hfl).
  destruct (fs_fail fs (r_k zo r)) eqn:Efail.
  { (* the read of the first descriptor fails: a STOP before this step's calls *)
    exists 1%nat, false, (add_ev zo r (EvRead 1 (st_in (dstep pl dk)) (-1))), off. split.
    - apply file_loop_fail. unfold fs_read. rewrite Efail. reflexivity.
    - unfold FPOST. split; [intros C; discriminate C|]. intros _. apply STOPR_ev. unfold STOPR.
      split; [exact Hdr | exact (IIf_reach r out Hi)]. }
  destruct (2 ^ 63 - 1 <? off + st_in (dstep pl dk)) eqn:Ebig.
  { (* lps's -EINVAL (the offset plus the count past 2^63 - 1): the read fails, a STOP as above *)
    exists 1%nat, false, (add_ev zo r (EvRead 1 (st_in (dstep pl dk)) (-1))), off. split.
    - apply file_loop_fail. unfold fs_read. rewrite Efail, Ebig. reflexivity.
    - unfold FPOST. split; [intros C; discriminate C|]. intros _. apply STOPR_ev. unfold STOPR.
      split; [exact Hdr | exact (IIf_reach r out Hi)]. }
  assert (Hread : fs_read fs (r_k zo r) off (st_in (dstep pl dk))
                  = Some (firstn (Z.to_nat (st_in (dstep pl dk))) (skipn (Z.to_nat off) d))).
  { unfold fs_read. rewrite Efail, Ebig, Hfile. reflexivity. }
  destruct (Z.ltb_spec off (rlen d)) as [Hlt|Hge].
  - (* a piece of the file *)
    destruct F as [|F1]; [unfold dcont in Hc; cbn [dmem rbind] in Hc; discriminate|].
    destruct (dcont_step zo (plf pl) d F1 (r_ds zo r) off dk out enc eq_refl Hlt Hc) as (x & s' & o & Hd & Hc').
    rewrite dstep_plf in Hd, Hc'.
    set (stp := dstep pl dk) in *.
    set (piece := Z.min (rlen d - off) (st_in stp)) in *.
    set (p := firstn (Z.to_nat piece) (skipn (Z.to_nat off) d)) in *.
    assert (Hpiece : 1 <= piece <= RT_PIECE_MAX) by (unfold piece; lia).
    assert (Hpiece2 : piece <= rlen d - off) by (unfold piece; lia).
    assert (Hlp : rlen p = piece)
      by (unfold p; unfold rlen at 1; rewrite length_firstn, length_skipn; unfold rlen in Hlt, Hpiece2; lia).
    assert (Hbs : firstn (Z.to_nat (st_in stp)) (skipn (Z.to_nat off) d) = p).
    { unfold p, piece. symmetry. apply firstn_min_skipn; lia. }
    rewrite Hbs in Hread.
    assert (Hbp : bytes p) by (apply bytes_firstn, bytes_skipn, HD).
    assert (Hfed : firstn (Z.to_nat off) d ++ p = firstn (Z.to_nat (off + piece)) d)
      by (unfold p; rewrite firstn_add_skipn; f_equal; lia).
    assert (NF : st_flush stp <> RZ_FINISH) by exact (dfls_not_finish _ Hfl).
    assert (Ef : (st_flush stp =? RZ_FINISH) = false) by (apply Z.eqb_neq; exact NF).
    rewrite Ef in Hc'.
    assert (Hhs : harness_dstep p (st_out stp) (st_flush stp)).
    { split; [exact Hbp|]. split; [exact Hout|]. left. split; [exact Hfl | lia]. }
    destruct (dcont_prefix zo (plf pl) d _ _ _ _ _ _ _ Hc') as [rest Hrest].
    destruct (HDS (stg pl) (r_ds zo r) _ out p (st_out stp) (st_flush stp) Hset Hr Hhs)
      as [n2 [x2 [s2 [o2 (Hd2 & Hbr & _)]]]].
    pose proof (dstep_only_det zo _ _ _ _ _ _ _ _ _ Hd Hd2) as E. inversion E; subst x2 s2 o2. clear E.
    destruct (dstep_only_exit zo _ _ _ _ _ _ _ _ _ Hd) as [_ HxB].
    specialize (HxB NF). subst x.
    destruct (Hbr eq_refl) as [Hr' Hfp].
    assert (Hdr' : dreach zo s_init s')
      by exact (dstep_only_dreach zo s_init _ _ _ _ _ _ _ _ _ Hdr Hbp (droom_range _ _ Hout) (dfls_in6 _ Hfl) Hd).
    assert (Hpre1 : out ++ o ++ rest = enc) by (rewrite Hrest, app_assoc; reflexivity).
    assert (Hnoend : DXBreak = DXEnd -> out ++ o = enc) by (intros C; discriminate C).
    set (r1 := add_ev zo r (EvRead 1 (st_in stp) (rlen p))).
    destruct (fstep_dloop F1 (r_ds zo r) p (st_flush stp) (droom (st_flush stp) (st_out stp)) DXBreak s' o r1 out Hd
                eq_refl (IIf_ev r out _ Hi) Hdr Hbp (droom_range _ _ Hout) (dfls_in6 _ Hfl) (ex_intro _ rest Hpre1)
                Hnoend)
      as [Fl [x' [r2 [Hl Hor]]]].
    assert (Hne : (rlen p =? 0) = false) by (apply Z.eqb_neq; lia).
    destruct Hor as [(Hx & Hs2 & Hi2 & Hb2 & _) | (Hx & Hst)]; subst x'.
    2:{ (* a STOP inside the step *)
        exists (S Fl), false, r2, (off + rlen p). split.
        - rewrite (file_loop_step zo pl fs Fl r off off dk stp p r1 eq_refl Hread Hne eq_refl).
          rewrite (deflate_step_dl zo pl fs Fl r1 p (st_flush stp) (st_out stp) DXStop r2 Hl). reflexivity.
        - unfold FPOST. split; [intros C; discriminate C | intros _; exact Hst]. }
    specialize (Hb2 eq_refl).
    rewrite Hfed in Hr'.
    destruct ((st_flush stp =? RZ_PARTIAL_FLUSH) || (st_flush stp =? RZ_SYNC_FLUSH) || (st_flush stp =? RZ_FULL_FLUSH))
      eqn:Emk.
    + (* a marker: the drain *)
      assert (Hmk : is_marker (st_flush stp)).
      { unfold is_marker. apply orb_true_iff in Emk as [Emk|Emk]; [apply orb_true_iff in Emk as [Emk|Emk]|];
          apply Z.eqb_eq in Emk; tauto. }
      assert (Hfed2 : firstn (Z.to_nat off) d ++ p = firstn (length (firstn (Z.to_nat off) d ++ p)) d).
      { rewrite Hfed, length_firstn. f_equal. unfold rlen in Hlt, Hpiece2. lia. }
      rewrite <- Hfed in Hr'.
      destruct (fstep_drain r2 s' (firstn (Z.to_nat off) d ++ p) (out ++ o) Hs2 Hb2 Hi2 Hr' Hfed2 (Hfp Hmk)
                  (ex_intro _ rest Hrest)) as [Fd [go [r3 (Hdrn & Hs3 & Hb3 & Hgo & Hstop)]]].
      rewrite Hfed in Hr'.
      destruct go.
      * (* the drain ended: on to the next piece *)
        destruct (IH (Z.to_nat (rlen d - (off + piece))) ltac:(lia) r3 (off + piece) (S dk) (out ++ o) (S F1)
                    (le_n _) ltac:(lia) ltac:(rewrite Hs3; exact Hr') (Hgo eq_refl) ltac:(rewrite Hs3; exact Hdr')
                    ltac:(rewrite Hs3; exact Hc'))
          as [Fm [go' [r' [total [Hm Hpost]]]]].
        set (M := Nat.max Fl (Nat.max Fd Fm)).
        exists (S M), go', r', total. split; [|exact Hpost].
        rewrite (file_loop_step zo pl fs M r off off dk stp p r1 eq_refl Hread Hne eq_refl).
        assert (Hds : deflate_step zo pl fs M r1 p (st_flush stp) (st_out stp) = ROk (true, r3)).
        { rewrite (deflate_step_dl zo pl fs M r1 p (st_flush stp) (st_out stp) DXBreak r2
                     (fdloop_more Fl M _ _ _ _ _ ltac:(unfold M; lia) Hl)).
          rewrite Emk. exact (fdrain_more Fd M _ _ _ ltac:(unfold M; lia) Hdrn). }
        rewrite Hds. cbn [rbind]. rewrite Hlp.
        exact (file_loop_more Fm M _ _ _ _ _ ltac:(unfold M; lia) Hm).
      * (* a STOP in the drain *)
        exists (S (Nat.max Fl Fd)), false, r3, (off + rlen p). split.
        -- rewrite (file_loop_step zo pl fs (Nat.max Fl Fd) r off off dk stp p r1 eq_refl Hread Hne eq_refl).
           assert (Hds : deflate_step zo pl fs (Nat.max Fl Fd) r1 p (st_flush stp) (st_out stp) = ROk (false, r3)).
           { rewrite (deflate_step_dl zo pl fs (Nat.max Fl Fd) r1 p (st_flush stp) (st_out stp) DXBreak r2
                        (fdloop_more Fl (Nat.max Fl Fd) _ _ _ _ _ ltac:(lia) Hl)).
             rewrite Emk. exact (fdrain_more Fd (Nat.max Fl Fd) _ _ _ ltac:(lia) Hdrn). }
           rewrite Hds. reflexivity.
        -- unfold FPOST. split; [intros C; discriminate C|]. intros _. unfold STOPR.
           split; [rewrite Hs3; exact Hdr' | exact (Hstop eq_refl)].
    + (* no marker *)
      destruct (IH (Z.to_nat (rlen d - (off + piece))) ltac:(lia) r2 (off + piece) (S dk) (out ++ o) (S F1)
                  (le_n _) ltac:(lia) ltac:(rewrite Hs2; exact Hr') Hi2 ltac:(rewrite Hs2; exact Hdr')
                  ltac:(rewrite Hs2; exact Hc'))
        as [Fm [go' [r' [total [Hm Hpost]]]]].
      set (M := Nat.max Fl Fm).
      exists (S M), go', r', total. split; [|exact Hpost].
      rewrite (file_loop_step zo pl fs M r off off dk stp p r1 eq_refl Hread Hne eq_refl).
      assert (Hds : deflate_step zo pl fs M r1 p (st_flush stp) (st_out stp) = ROk (true, r2)).
      { rewrite (deflate_step_dl zo pl fs M r1 p (st_flush stp) (st_out stp) DXBreak r2
                   (fdloop_more Fl M _ _ _ _ _ ltac:(unfold M; lia) Hl)).
        rewrite Emk. reflexivity. }
      rewrite Hds. cbn [rbind]. rewrite Hlp.
      exact (file_loop_more Fm M _ _ _ _ _ ltac:(unfold M; lia) Hm).
  - (* end of file: the finish step with no input *)
    assert (Eoff : off = rlen d) by lia. subst off.
    destruct (dcont_end zo (plf pl) d F (r_ds zo r) dk out enc Hc) as (x & s' & o & Hd & Henc).
    rewrite dstep_plf in Hd.
    assert (Hread' : fs_read fs (r_k zo r) (rlen d) (st_in (dstep pl dk)) = Some []).
    { rewrite Hread. f_equal. unfold rlen. rewrite Nat2Z.id, skipn_all. apply firstn_nil. }
    rewrite firstn_all2 in Hr by (unfold rlen; lia).
    assert (Hhs : harness_dstep [] (st_out (dstep pl dk)) RZ_FINISH)
      by (split; [constructor|]; split; [exact Hout | right; split; [reflexivity | unfold rlen; cbn; lia]]).
    destruct (HDS (stg pl) (r_ds zo r) d out [] (st_out (dstep pl dk)) RZ_FINISH Hset Hr Hhs)
      as [n3 [x3 [s3 [o3 (Hd3 & _ & Hend)]]]].
    pose proof (dstep_only_det zo _ _ _ _ _ _ _ _ _ Hd Hd3) as E. inversion E; subst x3 s3 o3. clear E.
    destruct (dstep_only_exit zo _ _ _ _ _ _ _ _ _ Hd) as [HxF _]. specialize (HxF eq_refl). subst x.
    destruct (Hend eq_refl) as (_ & Hde & Hti & Hto). rewrite app_nil_r in Hti. rewrite Henc in Hto.
    assert (Hpre0 : out ++ o ++ [] = enc) by (rewrite app_nil_r; exact Henc).
    assert (Hb0 : bytes (@nil Z)) by constructor.
    set (r1 := add_ev zo r (EvRead 1 (st_in (dstep pl dk)) (rlen (@nil Z)))).
    destruct (fstep_dloop F (r_ds zo r) [] RZ_FINISH (droom RZ_FINISH (st_out (dstep pl dk))) DXEnd s' o r1 out Hd
                eq_refl (IIf_ev r out _ Hi) Hdr Hb0 (droom_range _ _ Hout) fin_in6 (ex_intro _ [] Hpre0)
                (fun _ => Henc))
      as [Fl [x' [r2 [Hl Hor]]]].
    destruct Hor as [(Hx & Hs2 & Hi2 & _ & He2) | (Hx & Hst)]; subst x'.
    + exists (S Fl), true, r2, (rlen d). split.
      * rewrite (file_loop_eof zo pl fs Fl r (rlen d) (rlen d) dk (dstep pl dk) r1 eq_refl Hread' eq_refl).
        rewrite (deflate_step_dl zo pl fs Fl r1 [] RZ_FINISH (st_out (dstep pl dk)) DXEnd r2 Hl). reflexivity.
      * unfold FPOST. split; [|intros C; discriminate C]. intros _.
        split; [reflexivity|]. split; [rewrite <- Henc; exact Hi2|]. split; [exact (He2 eq_refl)|].
        rewrite Hs2. split; [exact Hde|]. split; [exact Hti | exact Hto].
    + exists (S Fl), false, r2, (rlen d). split.
      * rewrite (file_loop_eof zo pl fs Fl r (rlen d) (rlen d) dk (dstep pl dk) r1 eq_refl Hread' eq_refl).
        rewrite (deflate_step_dl zo pl fs Fl r1 [] RZ_FINISH (st_out (dstep pl dk)) DXStop r2 Hl). reflexivity.
      * unfold FPOST. split; [intros C; discriminate C | intros _; exact Hst].
Qed.

Hypotheses (HDE : DH_END zo) (HI7 : IH7 zo).
Hypothesis Hdi : dinit_of zo (stg pl) = (RZ_OK, s_init).

(** After Z_STREAM_END: file_tail and run_end(true) pass. *)
Lemma ftail_ok : forall r, IIf r enc -> r_end zo r = true -> d_end zo (r_ds zo r) = RZ_OK ->
  d_tin zo (r_ds zo r) = rlen d mod 2 ^ 64 -> d_tout zo (r_ds zo r) = rlen enc mod 2 ^ 64 ->
  exists r', file_tail zo fs r (rlen d) = ROk (true, r') /\ run_end zo r' true = ROk tt.
Proof.
  intros r (Hu & ops & obs & outs & Hfd & Hops & Hfo & Hrun & Hend & Hexp) He Hde Hti Hto.
  assert (Hpre : exists rest, ifed ops ++ rest = enc) by (exists []; rewrite app_nil_r; exact Hfo).
  destruct (HI2 (ff pl) (ww pl) enc d (s_iwbits (p_set pl)) s0 ops (r_is zo r) [] obs outs HJ Hiwbf Hi0 Hops Hpre Hrun Hfd
              HPE HXBf)
    as (Hcodes & _ & Hc).
  assert (HE : In RZ_STREAM_END (map obs_code obs)) by (apply has_end_in; rewrite <- Hend; exact He).
  destruct (Hc HE) as (Eo & _ & _). subst outs.
  destruct HIC as [Hinit _].
  destruct (Hinit (ff pl) (ww pl) _ s0 (j1_window_of_frame _ _ _ _ HJ) Hiwbf Hi0) as [Hti0 Hto0].
  destruct (irun_counters zo (ff pl) (ww pl) _ s0 HIC (j1_window_of_frame _ _ _ _ HJ) Hiwbf Hi0 ops s0 [] 0 0 _ _ obs d
              (IR0 zo s0) (Forall_nil _) ltac:(rewrite Hto0; reflexivity) ltac:(rewrite Hti0; reflexivity) Hops Hrun
              Hcodes)
    as (Hreach & _ & _ & _ & Hto2 & Hti2).
  rewrite Z.add_0_l in Hto2, Hti2. rewrite Hfo in Hti2. unfold rlen at 3 in Hti2. cbn [length Z.of_nat] in Hti2.
  rewrite Z.add_0_l, Z.sub_0_r in Hti2.
  assert (Hsd : stream_done zo r (rlen d) = ROk tt).
  { unfold stream_done. rewrite He. cbn [negb].
    assert (Hsm : rlen d mod 2 ^ 64 = rlen d) by (apply Z.mod_small; pose proof (rlen_nonneg d); lia).
    rewrite Hti, Hto2, Hti2, Hto, Hsm, !Z.eqb_refl. cbn [andb negb]. rewrite Hu. reflexivity. }
  assert (Hes : r_es zo r = ESFile (rlen d) []) by exact Hexp.
  assert (Hsk : skipn (Z.to_nat (rlen d)) d = []) by (unfold rlen; rewrite Nat2Z.id; apply skipn_all).
  assert (Hrd : fs_read fs (r_k zo r) (rlen d) RT_PIECE_MAX = None
                \/ fs_read fs (r_k zo r) (rlen d) RT_PIECE_MAX = Some []).
  { unfold fs_read. rewrite Hfile. destruct (fs_fail fs (r_k zo r)); [left; reflexivity|].
    (* lps's -EINVAL when the offset plus the count passes 2^63 - 1: the read fails *)
    destruct (2 ^ 63 - 1 <? rlen d + RT_PIECE_MAX); [left; reflexivity|].
    right. cbv beta iota zeta. rewrite Hsk, firstn_nil. reflexivity. }
  assert (Hre : forall e, run_end zo (add_ev zo r e) true = ROk tt).
  { intros e. apply run_end_true_ok; [exact Hde|].
    exact (HI7 (ff pl) (ww pl) _ s0 (r_is zo r) (j1_window_of_frame _ _ _ _ HJ) Hiwbf Hi0 Hreach). }
  unfold file_tail. rewrite Hsd. cbn [rbind]. rewrite Hes. cbn [is_nil negb].
  destruct Hrd as [Hrd|Hrd]; rewrite Hrd; (eexists; split; [reflexivity | apply Hre]).
Qed.

(** At a STOP: run_end(false) passes. *)
Lemma stop_end : forall r, STOPR r -> run_end zo r false = ROk tt.
Proof.
  intros r [Hdr Hir]. apply run_end_false_ok.
  - exact (HDE (stg pl) s_init (r_ds zo r) Hset Hdi Hdr).
  - exact (HI7 (ff pl) (ww pl) _ s0 (r_is zo r) (j1_window_of_frame _ _ _ _ HJ) Hiwbf Hi0 Hir).
Qed.

(** stream_file over a regular file, from the deflate-only run *)
Lemma stream_file_reg : forall name tr F0,
  dh_reach (stg pl) s_init [] [] -> dcont zo (plf pl) d F0 s_init 0 0 false [] = ROk enc ->
  exists F tr', stream_file zo pl fs F name tr = ROk tr'.
Proof.
  intros name tr F0 Hr0 Hc0.
  set (r0 := mkRun zo s_init s0 [] [] 0%nat false (ESFile 0 []) 2%nat (EvOpen 2 true :: EvOpen 1 true :: tr)).
  assert (Hri : run_init zo pl (ESFile 0 []) 2%nat (EvOpen 2 true :: EvOpen 1 true :: tr) = ROk r0)
    by exact (run_init_ok zo pl s_init s0 _ _ _ Hdi Hi0).
  assert (Hi0' : IIf r0 []).
  { split; [reflexivity|]. exists [], [], []. split; [apply ifeed_ok_nil|]. split; [constructor|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. reflexivity. }
  destruct (file_run (Z.to_nat (rlen d)) r0 0 0%nat [] F0 ltac:(lia) ltac:(pose proof (rlen_nonneg d); lia)
              Hr0 Hi0' (DR0 zo s_init) Hc0) as [Fm [go [r1 [total [Hm [Hpt Hpf]]]]]].
  exists Fm. unfold stream_file.
  destruct ((rlen name =? 0) || existsb (Z.eqb 47) name || existsb (Z.eqb 0) name); [eexists; reflexivity|].
  destruct (negb (fs_open fs 0%nat)); [eexists; reflexivity|].
  destruct (negb (fs_open fs 1%nat)); [eexists; reflexivity|].
  rewrite Hri. cbn [rbind]. rewrite Hm. cbn [rbind].
  destruct go; cbn [rbind].
  - destruct (Hpt eq_refl) as (Et & Hi1 & He1 & Hde1 & Hti1 & Hto1). subst total.
    destruct (ftail_ok r1 Hi1 He1 Hde1 Hti1 Hto1) as [r2 [Hft Hre]].
    rewrite Hft. cbn [rbind]. rewrite Hre. eexists; reflexivity.
  - rewrite (stop_end r1 (Hpf eq_refl)). eexists; reflexivity.
Qed.

End FRun.

(** ** 4. G6 and G7 *)

(** G6: from DH and IH, stream_file returns, whatever the name and whatever fs calls fail. *)
Theorem stream_file_glue : forall zo pl fs name tr, DH zo -> IH zo -> FS_LEN fs -> harness_set (p_set pl) ->
  plan_ok pl -> exists F tr', stream_file zo pl fs F name tr = ROk tr'.
Proof.
  intros zo pl fs name tr [[dh [HDI [HDS HDC]]] [HDE _]] (HI1 & HI2o & [K [HK HI3o]] & HI4o & HIC & _ & HI7) Hfs Hset Hplan.
  pose proof (IH2P_of_IH2 encall zo HI2o) as HI2. pose proof (IH3P_of_IH3 encall zo K HI3o) as HI3.
  pose proof (IH4P_of_IH4 encall zo HI4o) as HI4.
  destruct (HDI (stg pl) Hset) as [s_init [Hdi Hr0]].
  assert (Hw : j1_window_ok (ff pl) (ww pl)) by (destruct Hset as (_ & _ & _ & H & _); exact H).
  assert (Hiw : rt_iwb_ok (ff pl) (ww pl) (s_iwbits (p_set pl))) by (destruct Hset as (_ & _ & _ & _ & _ & _ & H); exact H).
  pose proof (HI1 (ff pl) (ww pl) _ Hw Hiw) as Hc.
  destruct (i_init zo (s_iwbits (p_set pl))) as [c s0] eqn:Ei. cbn [fst] in Hc. subst c.
  unfold FS_LEN in Hfs.
  destruct (fs_file fs) as [| |d] eqn:Ef.
  - (* no such file: the first open fails *)
    exists 0%nat. unfold stream_file.
    destruct ((rlen name =? 0) || existsb (Z.eqb 47) name || existsb (Z.eqb 0) name); [eexists; reflexivity|].
    unfold fs_open. rewrite Ef. destruct (fs_fail fs 0%nat); eexists; reflexivity.
  - (* a directory: it opens, and its first read fails, before any zlib call but the inits *)
    assert (Hnone : forall k off want, fs_read fs k off want = None).
    { intros k off want. unfold fs_read. rewrite Ef.
      destruct (fs_fail fs k); [reflexivity | destruct (2 ^ 63 - 1 <? off + want); reflexivity]. }
    exists 1%nat. unfold stream_file.
    destruct ((rlen name =? 0) || existsb (Z.eqb 47) name || existsb (Z.eqb 0) name); [eexists; reflexivity|].
    destruct (negb (fs_open fs 0%nat)); [eexists; reflexivity|].
    destruct (negb (fs_open fs 1%nat)); [eexists; reflexivity|].
    rewrite (run_init_ok zo pl s_init s0 _ _ _ Hdi Ei). cbn [rbind].
    rewrite (file_loop_fail zo pl fs 0 _ 0 0 0 (Hnone _ _ _)). cbn [rbind].
    rewrite run_end_false_ok; [eexists; reflexivity | |].
    + exact (HDE (stg pl) s_init s_init Hset Hdi (DR0 zo s_init)).
    + exact (HI7 (ff pl) (ww pl) _ s0 s0 Hw Hiw Ei (IR0 zo s0)).
  - (* a regular file *)
    destruct Hfs as [HD HDl].
    destruct (dcont_total zo (plf pl) d dh HDS Hplan Hset HD (Z.to_nat (rlen d)) s_init 0 0%nat [] ltac:(lia)
                ltac:(pose proof (rlen_nonneg d); lia) Hr0) as [F0 [enc [Hc0 [HJ _]]]].
    assert (HJ' : J1Frame (ff pl) (ww pl) enc d) by exact HJ.
    assert (HPE : encall enc) by exact I.
    eapply stream_file_reg; eassumption.
Qed.

(** r9: G6 at the 64 inflate tops: from DH, IH64 and the named long-stream premise IHL, stream_file returns.  The
    file's stream is split at 2^64 - 6 bytes: enc64 by IH64, enclong by IHL. *)
Theorem stream_file_glue64 : forall zo pl fs name tr, DH zo -> IH64 zo -> IHL zo -> FS_LEN fs ->
  harness_set (p_set pl) -> plan_ok pl -> exists F tr', stream_file zo pl fs F name tr = ROk tr'.
Proof.
  intros zo pl fs name tr [[dh [HDI [HDS HDC]]] [HDE _]] (HI1 & HI2a & [Ka [HKa HI3a]] & HI4a & HIC & _ & HI7)
    (HI2b & [Kb [HKb HI3b]] & HI4b) Hfs Hset Hplan.
  destruct (HDI (stg pl) Hset) as [s_init [Hdi Hr0]].
  assert (Hw : j1_window_ok (ff pl) (ww pl)) by (destruct Hset as (_ & _ & _ & H & _); exact H).
  assert (Hiw : rt_iwb_ok (ff pl) (ww pl) (s_iwbits (p_set pl))) by (destruct Hset as (_ & _ & _ & _ & _ & _ & H); exact H).
  pose proof (HI1 (ff pl) (ww pl) _ Hw Hiw) as Hc.
  destruct (i_init zo (s_iwbits (p_set pl))) as [c s0] eqn:Ei. cbn [fst] in Hc. subst c.
  unfold FS_LEN in Hfs.
  destruct (fs_file fs) as [| |d] eqn:Ef.
  - (* no such file: the first open fails *)
    exists 0%nat. unfold stream_file.
    destruct ((rlen name =? 0) || existsb (Z.eqb 47) name || existsb (Z.eqb 0) name); [eexists; reflexivity|].
    unfold fs_open. rewrite Ef. destruct (fs_fail fs 0%nat); eexists; reflexivity.
  - (* a directory: it opens, and its first read fails, before any zlib call but the inits *)
    assert (Hnone : forall k off want, fs_read fs k off want = None).
    { intros k off want. unfold fs_read. rewrite Ef.
      destruct (fs_fail fs k); [reflexivity | destruct (2 ^ 63 - 1 <? off + want); reflexivity]. }
    exists 1%nat. unfold stream_file.
    destruct ((rlen name =? 0) || existsb (Z.eqb 47) name || existsb (Z.eqb 0) name); [eexists; reflexivity|].
    destruct (negb (fs_open fs 0%nat)); [eexists; reflexivity|].
    destruct (negb (fs_open fs 1%nat)); [eexists; reflexivity|].
    rewrite (run_init_ok zo pl s_init s0 _ _ _ Hdi Ei). cbn [rbind].
    rewrite (file_loop_fail zo pl fs 0 _ 0 0 0 (Hnone _ _ _)). cbn [rbind].
    rewrite run_end_false_ok; [eexists; reflexivity | |].
    + exact (HDE (stg pl) s_init s_init Hset Hdi (DR0 zo s_init)).
    + exact (HI7 (ff pl) (ww pl) _ s0 s0 Hw Hiw Ei (IR0 zo s0)).
  - (* a regular file: its stream is in enc64 (IH64) or enclong (IHL) *)
    destruct Hfs as [HD HDl].
    destruct (dcont_total zo (plf pl) d dh HDS Hplan Hset HD (Z.to_nat (rlen d)) s_init 0 0%nat [] ltac:(lia)
                ltac:(pose proof (rlen_nonneg d); lia) Hr0) as [F0 [enc [Hc0 [HJ _]]]].
    assert (HJ' : J1Frame (ff pl) (ww pl) enc d) by exact HJ.
    destruct (enc_cases enc) as [HPE|HPE].
    + clear HI2b HI3b HI4b HKb.
      eapply stream_file_reg; eassumption.
    + clear HI2a HI3a HI4a HKa.
      eapply stream_file_reg; eassumption.
Qed.

Lemma plan_decode_set : forall inp pl rest, plan_decode inp = (pl, rest) -> harness_set (p_set pl).
Proof.
  intros inp pl rest Ep. pose proof (settings_ok inp) as H. unfold plan_decode in Ep.
  destruct (settings_decode inp) as [s c1] eqn:Es. cbn [fst] in H.
  destruct (rd8 c1) as [m c2]. destruct (rd8 c2) as [bd c3].
  destruct (steps_of RT_STEPS dflush_of c3) as [ds c4]. destruct (rd8 c4) as [bi c5].
  destruct (steps_of RT_STEPS iflush_of c5) as [is c6]. inversion Ep; subst. exact H.
Qed.

(** G7: the glue's statement.  With DH, IH and FS_LEN, LLVMFuzzerTestOneInput returns 0 on every input shorter
    than 2^63 bytes. *)
Theorem rt_glue : RT_GLUE.
Proof.
  intros zo HDH HIH fs Hfs inp Hb Hl.
  destruct (p_file (fst (plan_decode inp))) eqn:Ef.
  - unfold rtl_entry. destruct (plan_decode inp) as [pl rest] eqn:Ep. cbn [fst] in Ef. rewrite Ef.
    assert (Hset : harness_set (p_set pl)) by exact (plan_decode_set inp pl rest Ep).
    assert (Hplan : plan_ok pl) by (pose proof (plan_decode_ok inp) as H; rewrite Ep in H; exact H).
    exact (stream_file_glue zo pl fs rest [] HDH HIH Hfs Hset Hplan).
  - exact (entry_whole_glue zo fs inp HDH HIH Hb Hl Ef).
Qed.

(** r9: G7 at the 64 inflate tops.  With DH64, IH64, the named long-stream premise IHL and FS_LEN,
    LLVMFuzzerTestOneInput returns 0 on every input shorter than 2^32 bytes (the graded driver refuses 2^29 bytes
    or more:     cli.c l.175 under the target pin                   =29). *)
Theorem rt_glue64 : RT_GLUE64.
Proof.
  intros zo HDH HIH HIL fs Hfs inp Hb Hl.
  destruct (p_file (fst (plan_decode inp))) eqn:Ef.
  - unfold rtl_entry. destruct (plan_decode inp) as [pl rest] eqn:Ep. cbn [fst] in Ef. rewrite Ef.
    assert (Hset : harness_set (p_set pl)) by exact (plan_decode_set inp pl rest Ep).
    assert (Hplan : plan_ok pl) by (pose proof (plan_decode_ok inp) as H; rewrite Ep in H; exact H).
    exact (stream_file_glue64 zo pl fs rest [] (DH_of_DH64 zo HDH) HIH HIL Hfs Hset Hplan).
  - exact (entry_whole_glue64 zo fs inp HDH HIH Hb Hl Ef).
Qed.
