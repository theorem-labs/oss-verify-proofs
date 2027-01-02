(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtGlueMemRun — G5, part 2: whole-file mode's interleaved run (          ,           ).
    r9 (          ,           , RtGlueIface r9): the run is taken at a size class [PE] of the stream (IH2P / IH3P /
    IH4P, [PE enc]); r8's stream_mem_glue / entry_whole_glue use every stream, the new stream_mem_glue64 /
    entry_whole_glue64 use enc64, which DH_LEN gives for fewer than 2^32 data bytes (RtGlueMem.dcont_total64). *)

From Stdlib Require Import ZArith List Lia Bool Arith Wf_nat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.J1FrameE1
  Core.ZL2.J1FrameE2 Core.ZL2.RtLoop Core.ZL2.RtGlueIface Core.ZL2.RtGlueFuel Core.ZL2.RtGlueDefl Core.ZL2.RtGlueIrun
  Core.ZL2.RtGlueJ1 Core.ZL2.RtGlueFeed Core.ZL2.RtGluePlan Core.ZL2.RtGlueSettings Core.ZL2.RtGlueMem
  Core.ZL2.RtGlueIfaceP.
Import ListNotations.
Local Open Scope Z_scope.

(** whole-file mode's check against the data *)
Definition EXPw (D : list Z) (es : esrc) (k : nat) (outs : list Z) : Prop := es = ESWhole D (rlen outs).

Lemma HEXPw : forall zo fs D (r : rrun zo) outs q, EXPw D (r_es zo r) (r_k zo r) outs -> (exists y, outs ++ q ++ y = D) ->
  exists n go r', expect zo fs n r q = ROk (go, r') /\ (go = true -> EXPw D (r_es zo r') (r_k zo r') (outs ++ q))
    /\ (go = false -> False).
Proof.
  intros zo fs D r outs q He [y Hy]. exists 0%nat, true, (set_es zo r (ESWhole D (rlen outs + rlen q))).
  split; [|split; [intros _; unfold EXPw; cbn [r_es set_es]; rewrite rlen_app; reflexivity | intros C; discriminate C]].
  unfold expect. unfold EXPw in He. rewrite He.
  assert (Hlen : (rlen D - rlen outs <? rlen q) = false).
  { apply Z.ltb_ge. rewrite <- Hy, !rlen_app. pose proof (rlen_nonneg y). lia. }
  rewrite Hlen.
  assert (Hs : skipn (Z.to_nat (rlen outs)) D = q ++ y).
  { rewrite <- Hy. unfold rlen. rewrite Nat2Z.id, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  rewrite Hs, firstn_app, Nat.sub_diag, firstn_all. cbn [firstn]. rewrite app_nil_r.
  unfold leqb. destruct (list_eq_dec Z.eq_dec q q) as [_|C]; [reflexivity | contradiction C; reflexivity].
Qed.

(** dmem and dcont only append *)
Lemma dmem_prefix : forall zo pl D F s off dk fin out s' out' dk' fin',
  dmem zo pl D F s off dk fin out = ROk (s', out', dk', fin') -> exists rest, out' = out ++ rest.
Proof.
  intros zo pl D. induction F as [|F IH]; intros s off dk fin out s' out' dk' fin' H; cbn [dmem] in H; [discriminate|].
  destruct (off <? rlen D).
  - destruct (dstep_only zo F s _ _ _ 0) as [[[x s1] o]| |]; cbn [rbind] in H; try discriminate.
    destruct (IH _ _ _ _ _ _ _ _ _ H) as [rest E]. exists (o ++ rest). rewrite E, app_assoc. reflexivity.
  - inversion H; subst. exists []. rewrite app_nil_r. reflexivity.
Qed.

Lemma dcont_prefix : forall zo pl D F s off dk fin out enc,
  dcont zo pl D F s off dk fin out = ROk enc -> exists rest, enc = out ++ rest.
Proof.
  intros zo pl D F s off dk fin out enc H. unfold dcont in H.
  destruct (dmem zo pl D F s off dk fin out) as [[[[s' out'] dk'] fin']| |] eqn:Em; cbn [rbind] in H; try discriminate.
  destruct (dmem_prefix zo pl D F s off dk fin out s' out' dk' fin' Em) as [rest E]. subst out'.
  unfold dfinal in H. destruct fin'.
  - inversion H; subst. exists rest. reflexivity.
  - destruct (dstep_only zo F s' [] _ _ 0) as [[[x s2] o]| |]; cbn [rbind] in H; try discriminate.
    inversion H; subst. exists (rest ++ o). rewrite app_assoc. reflexivity.
Qed.

Lemma dmem_at_end : forall zo pl D F s dk fin out,
  dmem zo pl D (S F) s (rlen D) dk fin out = ROk (s, out, dk, fin).
Proof. intros. cbn [dmem]. rewrite Z.ltb_irrefl. reflexivity. Qed.

Lemma dstep_only_det : forall zo n m s din fl room st r1 r2,
  dstep_only zo n s din fl room st = ROk r1 -> dstep_only zo m s din fl room st = ROk r2 -> r1 = r2.
Proof.
  intros zo n m s din fl room st r1 r2 H1 H2.
  pose proof (dstep_only_more zo n (Nat.max n m) _ _ _ _ _ _ ltac:(lia) H1) as E1.
  pose proof (dstep_only_more zo m (Nat.max n m) _ _ _ _ _ _ ltac:(lia) H2) as E2.
  rewrite E1 in E2. inversion E2. reflexivity.
Qed.

Section Run.
Variables (zo : zops) (pl : rt_plan) (fs : rt_fs) (D : list Z).
Variable dh_reach : DH_REACH zo.
Hypotheses (HDS : DH_STEP zo dh_reach) (HDC : DH_CNT zo dh_reach).
(** r9: the stream's size class *)
Variable PE : list Z -> Prop.
Hypotheses (HI2 : IH2P PE zo) (HI4 : IH4P PE zo) (HIC : IHC zo).
Variable K : nat.
Hypotheses (HK : (K <= 1022)%nat) (HI3 : IH3P PE zo K).
Hypotheses (Hplan : plan_ok pl) (Hset : harness_set (p_set pl)) (HD : bytes D) (HDl : rlen D < 2 ^ 63).
Variable enc : list Z.
Hypothesis HJ : J1Frame (ff pl) (ww pl) enc D.
Hypothesis HPE : PE enc.
Variable s0 : IS zo.
Hypothesis Hi0 : i_init zo (s_iwbits (p_set pl)) = (RZ_OK, s0).

Lemma Hiwb : rt_iwb_ok (ff pl) (ww pl) (s_iwbits (p_set pl)).
Proof. destruct Hset as (_ & _ & _ & _ & _ & _ & H). exact H. Qed.

Lemma HXBm : rlen D + RT_PIECE_MAX < 2 ^ 64.
Proof. unfold RT_PIECE_MAX. lia. Qed.

Lemma HplanI : forall k, 1 <= st_in (istep pl k) <= RT_PIECE_MAX /\ 1 <= st_out (istep pl k) <= RT_PIECE_MAX
  /\ In (st_flush (istep pl k)) [RZ_NO_FLUSH; RZ_SYNC_FLUSH; RZ_BLOCK; RZ_TREES; RZ_FINISH].
Proof. intros k. destruct Hplan as [_ H]. exact (H k). Qed.

Definition II (r : rrun zo) (out : list Z) : Prop := IINV zo s0 (EXPw D) r out.

Lemma FEEDw : forall r out made last, II r out -> (exists rest, out ++ made ++ rest = enc) ->
  (last = true -> out ++ made = enc) ->
  exists n go r', inflate_feed zo pl fs n r made 0 last = ROk (go, r') /\ (go = true -> II r' (out ++ made))
    /\ (go = false -> False /\ ireach zo s0 (r_is zo r')) /\ (go = true -> last = true -> r_end zo r' = true).
Proof.
  exact (FEED_ok zo pl fs PE HI2 K HK HI3 (ff pl) (ww pl) enc D (s_iwbits (p_set pl)) s0 HJ HPE HXBm Hiwb Hi0 HplanI (EXPw D)
           False (HEXPw zo fs D) HIC).
Qed.

Lemma II_ds : forall r out d x, II r out -> II (set_ds_din zo r d x) out.
Proof. intros r out d x H. exact (IINV_ds zo s0 (EXPw D) r out d x H). Qed.

(** One whole-file step through dloop: the C's deflate loop with inflate fed in between. *)
Lemma step_dloop : forall F1 s p fl room x s' o r out,
  dstep_only zo F1 s p fl room 0 = ROk (x, s', o) ->
  r_ds zo r = s -> II r out ->
  (exists rest, out ++ o ++ rest = enc) -> (x = DXEnd -> out ++ o = enc) ->
  exists Fl r2, dloop zo pl fs Fl (set_din zo r p) fl room 0 = ROk (x, r2)
    /\ r_ds zo r2 = s' /\ II r2 (out ++ o) /\ (x = DXBreak -> r_din zo r2 = []) /\ (x = DXEnd -> r_end zo r2 = true).
Proof.
  intros F1 s p fl room x s' o r out Hd Es Hi Hpre Hend.
  destruct (dloop_sim zo pl fs II II_ds enc (fun r => False /\ ireach zo s0 (r_is zo r)) (fun r => r_end zo r = true)
              FEEDw F1 s p fl room 0 x s' o Hd
              (set_din zo r p) out Es eq_refl (II_ds r out (r_ds zo r) p Hi) Hpre Hend)
    as [Fl [x' [r2 [Hl [(Hx & Hs & Hi2 & Hb & He) | [_ [C _]]]]]]]; [|contradiction C].
  subst x'. cbv beta in He. exists Fl, r2.
  split; [exact Hl|]. split; [exact Hs|]. split; [exact Hi2|]. split; [exact Hb | exact He].
Qed.

(** The drain after a marker step, in whole-file mode. *)
Lemma step_drain : forall r2 s' fed out,
  r_ds zo r2 = s' -> r_din zo r2 = [] -> II r2 out ->
  dh_reach (stg pl) s' fed out -> fed = firstn (length fed) D ->
  J1FlushPoint2 (ff pl) out (length out) fed -> (exists rest, enc = out ++ rest) ->
  exists Fd r3, inflate_drain zo pl fs Fd r2 0 = ROk (true, r3) /\ r_ds zo r3 = s' /\ r_din zo r3 = [] /\ II r3 out.
Proof.
  intros r2 s' fed out Es Edin Hi Hr Hfed Hfp [rest Hrest].
  assert (Hfed_len : (length fed <= length D)%nat).
  { rewrite Hfed, length_firstn. lia. }
  destruct (HDC _ _ _ _ Hr) as [Htin _].
  assert (Htin' : d_tin zo (r_ds zo r2) = Z.of_nat (length fed)).
  { rewrite Es, Htin. unfold rlen. apply Z.mod_small. unfold rlen in HDl. lia. }
  assert (Hfp2 : J1FlushPoint2 (ff pl) enc (length out) (firstn (length fed) D)).
  { rewrite <- Hfed, Hrest. apply j1_flushpoint2_app; [lia | exact Hfp]. }
  destruct Hi as (Hu & ops & obs & outs & Hfd & Hops & Hfo & Hrun & Hend & Hexp).
  assert (HDI2 : DI zo K enc s0 (EXPw D) (length out) (length fed) r2 0 ops obs outs).
  { split; [exact Hfd|]. split; [exact Hops|]. split; [rewrite Hfo, Hrest, firstn_app, Nat.sub_diag, firstn_all; cbn; rewrite app_nil_r; reflexivity|].
    split; [exact Hu|]. split; [exact Hrun|]. split; [exact Hend|]. split; [exact Hexp|].
    split; [lia|]. split; [intros _; lia|]. intros _ C. lia. }
  destruct (drain_loop zo pl fs PE HI2 K HK HI3 (ff pl) (ww pl) enc D (s_iwbits (p_set pl)) s0 HJ HPE HXBm Hiwb Hi0 HplanI
              (EXPw D) False (HEXPw zo fs D) HIC HI4 (length out) (length fed) Hfp2 Hfed_len HDl _ r2 0 ops obs outs
              Htin' (le_n _) HDI2) as [Fd [go [r3 [Hd [Hgo Hstop]]]]].
  destruct go; [|destruct (Hstop eq_refl) as [C _]; contradiction C].
  destruct (Hgo eq_refl) as [ops' [obs' [outs' [HDI3 _]]]].
  pose proof (drain_keep zo pl fs Fd (r_ds zo r2) [] r2 0 ltac:(split; [reflexivity | exact Edin])) as Kd.
  rewrite Hd in Kd. destruct Kd as [Kd1 Kd2].
  exists Fd, r3. split; [exact Hd|]. split; [rewrite Kd1; exact Es|]. split; [exact Kd2|].
  destruct HDI3 as (Hfd3 & Hops3 & Hfo3 & Hu3 & Hrun3 & Hend3 & Hexp3 & _).
  split; [exact Hu3|]. exists ops', obs', outs'. split; [exact Hfd3|]. split; [exact Hops3|].
  split; [rewrite Hfo3, Hrest, firstn_app, Nat.sub_diag, firstn_all; cbn; rewrite app_nil_r; reflexivity|].
  split; [exact Hrun3|]. split; [exact Hend3 | exact Hexp3].
Qed.

Lemma dloop_more' : forall n m r fl room st res, (n <= m)%nat ->
  dloop zo pl fs n r fl room st = ROk res -> dloop zo pl fs m r fl room st = ROk res.
Proof.
  intros n m r fl room st res Hle H. destruct (dloop_mono zo pl fs n m r fl room st Hle) as [E|E];
    rewrite H in E; [discriminate | symmetry; exact E].
Qed.

Lemma drain_more : forall n m r st res, (n <= m)%nat ->
  inflate_drain zo pl fs n r st = ROk res -> inflate_drain zo pl fs m r st = ROk res.
Proof.
  intros n m r st res Hle H. destruct (inflate_drain_mono zo pl fs n m r st Hle) as [E|E];
    rewrite H in E; [discriminate | symmetry; exact E].
Qed.

Lemma mem_loop_more : forall n m r data off dk fin res, (n <= m)%nat ->
  mem_loop zo pl fs n r data off dk fin = ROk res -> mem_loop zo pl fs m r data off dk fin = ROk res.
Proof.
  intros n m r data off dk fin res Hle H. destruct (mem_loop_mono zo pl fs n m r data off dk fin Hle) as [E|E];
    rewrite H in E; [discriminate | symmetry; exact E].
Qed.

Definition MPOST (r' : rrun zo) (dk' : nat) (fin' : bool) : Prop :=
  (fin' = true /\ II r' enc /\ r_end zo r' = true /\ d_end zo (r_ds zo r') = RZ_OK
   /\ d_tin zo (r_ds zo r') = rlen D mod 2 ^ 64 /\ d_tout zo (r_ds zo r') = rlen enc mod 2 ^ 64)
  \/ (fin' = false /\ exists out' F', dh_reach (stg pl) (r_ds zo r') D out' /\ II r' out'
        /\ dcont zo pl D F' (r_ds zo r') (rlen D) dk' false out' = ROk enc).

Lemma mem_run : forall gap r off dk out F,
  (Z.to_nat (rlen D - off) <= gap)%nat -> 0 <= off <= rlen D ->
  dh_reach (stg pl) (r_ds zo r) (firstn (Z.to_nat off) D) out -> II r out ->
  dcont zo pl D F (r_ds zo r) off dk false out = ROk enc ->
  exists Fm r' dk' fin', mem_loop zo pl fs Fm r D off dk false = ROk (r', dk', fin') /\ MPOST r' dk' fin'.
Proof.
  induction gap as [gap IH] using lt_wf_ind.
  intros r off dk out F Hg Hoff Hr Hi Hc.
  destruct Hplan as [Hpd _].
  destruct (Z.ltb_spec off (rlen D)) as [Hlt|Hge].
  2:{ assert (Eoff : off = rlen D) by lia. subst off.
      exists 1%nat, r, dk, false. split; [cbn [mem_loop]; rewrite Z.ltb_irrefl; reflexivity|].
      right. split; [reflexivity|]. exists out, F.
      rewrite firstn_all2 in Hr by (unfold rlen; lia).
      split; [exact Hr|]. split; [exact Hi | exact Hc]. }
  set (stp := dstep pl dk) in *. set (piece := Z.min (rlen D - off) (st_in stp)) in *.
  set (fl := if p_finlast pl && (off + piece =? rlen D) then RZ_FINISH else st_flush stp) in *.
  set (p := firstn (Z.to_nat piece) (skipn (Z.to_nat off) D)) in *.
  destruct (Hpd dk) as (Hin & Hout & Hfl). fold stp in Hin, Hout, Hfl.
  assert (Hpiece : 1 <= piece <= RT_PIECE_MAX) by (unfold piece; lia).
  assert (Hpiece2 : piece <= rlen D - off) by (unfold piece; lia).
  assert (Hbp : bytes p) by (apply bytes_firstn, bytes_skipn, HD).
  assert (Hfed : firstn (Z.to_nat off) D ++ p = firstn (Z.to_nat (off + piece)) D)
    by (unfold p; rewrite firstn_add_skipn; f_equal; lia).
  assert (Hhs : harness_dstep p (st_out stp) fl).
  { split; [exact Hbp|]. split; [exact Hout|]. unfold fl.
    assert (Hlp : rlen p = piece)
      by (unfold p; unfold rlen at 1; rewrite length_firstn, length_skipn; unfold rlen in Hlt, Hpiece2; lia).
    destruct (p_finlast pl && (off + piece =? rlen D)); [right; split; [reflexivity | lia]|].
    left. split; [exact Hfl | lia]. }
  (* the deflate-only run's next step *)
  destruct F as [|F1]; [unfold dcont in Hc; cbn [dmem rbind] in Hc; discriminate|].
  unfold dcont in Hc. cbn [dmem] in Hc. destruct (Z.ltb_spec off (rlen D)) as [_|C]; [|lia].
  fold stp piece fl p in Hc.
  destruct (dstep_only zo F1 (r_ds zo r) p fl (droom fl (st_out stp)) 0) as [[[x s'] o]| |] eqn:Hd;
    cbn [rbind] in Hc; try discriminate.
  destruct (dmem zo pl D F1 s' (off + piece) (S dk) (false || (fl =? RZ_FINISH)) (out ++ o)) as [res| |] eqn:Em;
    cbn [rbind] in Hc; try discriminate.
  assert (Hc' : dcont zo pl D (S F1) s' (off + piece) (S dk) (false || (fl =? RZ_FINISH)) (out ++ o) = ROk enc).
  { unfold dcont. rewrite (dmem_more zo pl D F1 (S F1) _ _ _ _ _ _ ltac:(lia) Em). cbn [rbind]. exact Hc. }
  destruct (dcont_prefix zo pl D _ _ _ _ _ _ _ Hc') as [rest Hrest].
  destruct (HDS (stg pl) (r_ds zo r) _ out p (st_out stp) fl Hset Hr Hhs) as [n2 [x2 [s2 [o2 (Hd2 & Hbr & Hend)]]]].
  pose proof (dstep_only_det zo _ _ _ _ _ _ _ _ _ Hd Hd2) as E. inversion E; subst x2 s2 o2. clear E.
  destruct (dstep_only_exit zo _ _ _ _ _ _ _ _ _ Hd) as [HxF HxB].
  destruct (Z.eq_dec fl RZ_FINISH) as [EF|NF].
  - (* the finish step carries the last piece *)
    assert (Hlast : off + piece = rlen D).
    { unfold fl in EF. destruct (p_finlast pl && (off + piece =? rlen D)) eqn:Eb.
      - apply andb_true_iff in Eb as [_ Eb]. apply Z.eqb_eq in Eb. exact Eb.
      - exfalso. exact (dfls_not_finish _ Hfl EF). }
    specialize (HxF EF). subst x.
    assert (Henc : out ++ o = enc).
    { rewrite EF, Z.eqb_refl, Hlast in Hc'. cbn [orb] in Hc'. unfold dcont in Hc'. rewrite dmem_at_end in Hc'.
      cbn [rbind dfinal] in Hc'. inversion Hc'. reflexivity. }
    destruct (Hend eq_refl) as (_ & Hdend & Htin & Htout).
    assert (Hpre0 : out ++ o ++ [] = enc) by (rewrite app_nil_r; exact Henc).
    destruct (step_dloop F1 (r_ds zo r) p fl (droom fl (st_out stp)) DXEnd s' o r out Hd eq_refl Hi
                (ex_intro _ [] Hpre0) (fun _ => Henc))
      as [Fl [r2 (Hl & Hs2 & Hi2 & _ & He2)]].
    exists (S (S Fl)), r2, (S dk), true. split.
    + cbn [mem_loop]. destruct (Z.ltb_spec off (rlen D)) as [_|C]; [|lia]. fold stp piece fl p.
      unfold deflate_step. rewrite (dloop_more' Fl (S Fl) _ _ _ _ _ ltac:(lia) Hl). cbn [rbind].
      rewrite EF, Z.eqb_refl, Hlast. cbn [orb mem_loop]. rewrite Z.ltb_irrefl. reflexivity.
    + left. split; [reflexivity|]. split; [rewrite <- Henc; exact Hi2|]. split; [exact (He2 eq_refl)|].
      rewrite Hs2. split; [exact Hdend|].
      rewrite Hfed, Hlast, firstn_all2 in Htin by (unfold rlen; lia). rewrite Henc in Htout.
      split; [exact Htin | exact Htout].
  - (* a break *)
    specialize (HxB NF). subst x.
    destruct (Hbr eq_refl) as [Hr' Hfp]. rewrite Hfed in Hr'.
    assert (Ef : (false || (fl =? RZ_FINISH)) = false) by (apply Z.eqb_neq in NF; rewrite NF; reflexivity).
    rewrite Ef in Hc'.
    assert (Hpre1 : out ++ o ++ rest = enc) by (rewrite Hrest, app_assoc; reflexivity).
    assert (Hnoend : DXBreak = DXEnd -> out ++ o = enc) by (intros C; discriminate C).
    destruct (step_dloop F1 (r_ds zo r) p fl (droom fl (st_out stp)) DXBreak s' o r out Hd eq_refl Hi
                (ex_intro _ rest Hpre1) Hnoend)
      as [Fl [r2 (Hl & Hs2 & Hi2 & Hb2 & _)]].
    specialize (Hb2 eq_refl).
    destruct ((fl =? RZ_PARTIAL_FLUSH) || (fl =? RZ_SYNC_FLUSH) || (fl =? RZ_FULL_FLUSH)) eqn:Emk.
    + (* a marker: the drain *)
      assert (Hmk : is_marker fl).
      { unfold is_marker. apply orb_true_iff in Emk as [Emk|Emk]; [apply orb_true_iff in Emk as [Emk|Emk]|];
          apply Z.eqb_eq in Emk; tauto. }
      assert (Hfed2 : firstn (Z.to_nat off) D ++ p = firstn (length (firstn (Z.to_nat off) D ++ p)) D).
      { rewrite Hfed, length_firstn. f_equal. unfold rlen in Hlt, Hpiece2. lia. }
      rewrite <- Hfed in Hr'.
      destruct (step_drain r2 s' (firstn (Z.to_nat off) D ++ p) (out ++ o) Hs2 Hb2 Hi2 Hr' Hfed2 (Hfp Hmk)
                  (ex_intro _ rest Hrest)) as [Fd [r3 (Hdr & Hs3 & Hb3 & Hi3)]].
      rewrite Hfed in Hr'.
      destruct (IH (Z.to_nat (rlen D - (off + piece))) ltac:(lia) r3 (off + piece) (S dk) (out ++ o) (S F1)
                  (le_n _) ltac:(lia) ltac:(rewrite Hs3; exact Hr') Hi3 ltac:(rewrite Hs3; exact Hc'))
        as [Fm [r' [dk' [fin' [Hm Hpost]]]]].
      exists (S (Nat.max Fl (Nat.max Fd Fm))), r', dk', fin'. split; [|exact Hpost].
      cbn [mem_loop]. destruct (Z.ltb_spec off (rlen D)) as [_|C]; [|lia]. fold stp piece fl p.
      set (M := Nat.max Fl (Nat.max Fd Fm)).
      unfold deflate_step. rewrite (dloop_more' Fl M _ _ _ _ _ ltac:(unfold M; lia) Hl). cbn [rbind].
      rewrite Emk. rewrite (drain_more Fd M _ _ _ ltac:(unfold M; lia) Hdr). cbn [rbind]. rewrite Ef.
      exact (mem_loop_more Fm M _ _ _ _ _ _ ltac:(unfold M; lia) Hm).
    + (* no marker *)
      destruct (IH (Z.to_nat (rlen D - (off + piece))) ltac:(lia) r2 (off + piece) (S dk) (out ++ o) (S F1)
                  (le_n _) ltac:(lia) ltac:(rewrite Hs2; exact Hr') Hi2 ltac:(rewrite Hs2; exact Hc'))
        as [Fm [r' [dk' [fin' [Hm Hpost]]]]].
      exists (S (Nat.max Fl Fm)), r', dk', fin'. split; [|exact Hpost].
      cbn [mem_loop]. destruct (Z.ltb_spec off (rlen D)) as [_|C]; [|lia]. fold stp piece fl p.
      set (M := Nat.max Fl Fm).
      unfold deflate_step. rewrite (dloop_more' Fl M _ _ _ _ _ ltac:(unfold M; lia) Hl). cbn [rbind].
      rewrite Emk. cbn [rbind]. rewrite Ef.
      exact (mem_loop_more Fm M _ _ _ _ _ _ ltac:(unfold M; lia) Hm).
Qed.

Hypothesis HI7 : IH7 zo.

(** After Z_STREAM_END: stream_done, the data-offset check and run_end all pass. *)
Lemma tail_ok : forall r,
  II r enc -> r_end zo r = true -> d_end zo (r_ds zo r) = RZ_OK ->
  d_tin zo (r_ds zo r) = rlen D mod 2 ^ 64 -> d_tout zo (r_ds zo r) = rlen enc mod 2 ^ 64 ->
  stream_done zo r (rlen D) = ROk tt
  /\ (match r_es zo r with ESWhole _ off => if off =? rlen D then ROk tt else RAb A24_mem_off | ESFile _ _ => ROk tt end)
     = ROk tt
  /\ run_end zo r true = ROk tt.
Proof.
  intros r (Hu & ops & obs & outs & Hfd & Hops & Hfo & Hrun & Hend & Hexp) He Hde Hti Hto.
  assert (Hpre : exists rest, ifed ops ++ rest = enc) by (exists []; rewrite app_nil_r; exact Hfo).
  destruct (HI2 (ff pl) (ww pl) enc D (s_iwbits (p_set pl)) s0 ops (r_is zo r) [] obs outs HJ Hiwb Hi0 Hops Hpre Hrun Hfd
              HPE HXBm)
    as (Hcodes & _ & Hc).
  assert (HE : In RZ_STREAM_END (map obs_code obs)) by (apply has_end_in; rewrite <- Hend; exact He).
  destruct (Hc HE) as (Eo & _ & _). subst outs.
  destruct HIC as [Hinit _].
  destruct (Hinit (ff pl) (ww pl) _ s0 (j1_window_of_frame _ _ _ _ HJ) Hiwb Hi0) as [Hti0 Hto0].
  destruct (irun_counters zo (ff pl) (ww pl) _ s0 HIC (j1_window_of_frame _ _ _ _ HJ) Hiwb Hi0 ops s0 [] 0 0 _ _ obs D
              (IR0 zo s0) (Forall_nil _) ltac:(rewrite Hto0; reflexivity) ltac:(rewrite Hti0; reflexivity) Hops Hrun
              Hcodes)
    as (Hreach & _ & _ & _ & Hto2 & Hti2).
  rewrite Z.add_0_l in Hto2, Hti2. rewrite Hfo in Hti2. unfold rlen at 3 in Hti2. cbn [length Z.of_nat] in Hti2.
  rewrite Z.add_0_l, Z.sub_0_r in Hti2.
  split; [|split].
  - unfold stream_done. rewrite He. cbn [negb].
    assert (Hsm : rlen D mod 2 ^ 64 = rlen D) by (apply Z.mod_small; pose proof (rlen_nonneg D); lia).
    rewrite Hti, Hto2, Hti2, Hto, Hsm, !Z.eqb_refl. cbn [andb negb]. rewrite Hu. reflexivity.
  - unfold EXPw in Hexp. rewrite Hexp, Z.eqb_refl. reflexivity.
  - unfold run_end. rewrite Hde. cbn [chk orb Z.eqb]. unfold chk. rewrite Z.eqb_refl. cbn [orb rbind].
    rewrite (HI7 (ff pl) (ww pl) _ s0 (r_is zo r) (j1_window_of_frame _ _ _ _ HJ) Hiwb Hi0 Hreach).
    reflexivity.
Qed.

Lemma deflate_step_more : forall n m r p fl room res, (n <= m)%nat ->
  deflate_step zo pl fs n r p fl room = ROk res -> deflate_step zo pl fs m r p fl room = ROk res.
Proof.
  intros n m r p fl room res Hle H. destruct (deflate_step_mono zo pl fs n m r p fl room Hle) as [E|E];
    rewrite H in E; [discriminate | symmetry; exact E].
Qed.

Lemma stream_mem_ok : forall s_init F0,
  dinit_of zo (stg pl) = (RZ_OK, s_init) -> dh_reach (stg pl) s_init [] [] ->
  dcont zo pl D F0 s_init 0 0 false [] = ROk enc ->
  exists F tr, stream_mem zo pl fs F D [] = ROk tr.
Proof.
  intros s_init F0 Hdi Hr0 Hc0.
  set (r0 := mkRun zo s_init s0 [] [] 0%nat false (ESWhole D 0) 0%nat []).
  assert (Hi0' : II r0 []).
  { split; [reflexivity|]. exists [], [], []. split; [apply ifeed_ok_nil|]. split; [constructor|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. reflexivity. }
  assert (Hrun0 : run_init zo pl (ESWhole D 0) 0%nat [] = ROk r0).
  { unfold run_init. cbv zeta. unfold dinit_of, stg in Hdi. rewrite Hdi. unfold chk. rewrite Z.eqb_refl. cbn [orb rbind].
    rewrite Hi0. rewrite Z.eqb_refl. reflexivity. }
  destruct (mem_run (Z.to_nat (rlen D)) r0 0 0%nat [] F0 ltac:(lia) ltac:(pose proof (rlen_nonneg D); lia)
              ltac:(exact Hr0) Hi0' Hc0) as [Fm [r1 [dk1 [fin1 [Hm Hpost]]]]].
  destruct Hpost as [(Ef & Hi1 & He1 & Hde1 & Hti1 & Hto1) | (Ef & out' & F' & Hr1 & Hi1 & Hc1)].
  - subst fin1. destruct (tail_ok r1 Hi1 He1 Hde1 Hti1 Hto1) as (Hsd & Hoff & Hre).
    exists Fm, (r_tr zo r1). unfold stream_mem. rewrite Hrun0. cbn [rbind]. rewrite Hm. cbn [rbind].
    rewrite Hsd. cbn [rbind]. rewrite Hoff. cbn [rbind]. rewrite Hre. reflexivity.
  - subst fin1.
    destruct F' as [|F'']; [unfold dcont in Hc1; cbn in Hc1; discriminate|].
    unfold dcont in Hc1. rewrite dmem_at_end in Hc1. cbn [rbind dfinal] in Hc1.
    destruct (dstep_only zo (S F'') (r_ds zo r1) [] RZ_FINISH (droom RZ_FINISH (st_out (dstep pl dk1))) 0)
      as [[[x s'] o]| |] eqn:Hd; cbn [rbind] in Hc1; try discriminate.
    inversion Hc1 as [Henc].
    destruct Hplan as [Hpd _]. destruct (Hpd dk1) as (_ & Hout & _).
    assert (Hhs : harness_dstep [] (st_out (dstep pl dk1)) RZ_FINISH)
      by (split; [constructor|]; split; [exact Hout | right; split; [reflexivity | unfold rlen; cbn; lia]]).
    destruct (HDS (stg pl) (r_ds zo r1) D out' [] (st_out (dstep pl dk1)) RZ_FINISH Hset Hr1 Hhs)
      as [n3 [x3 [s3 [o3 (Hd3 & _ & Hend)]]]].
    pose proof (dstep_only_det zo _ _ _ _ _ _ _ _ _ Hd Hd3) as E. inversion E; subst x3 s3 o3. clear E.
    destruct (dstep_only_exit zo _ _ _ _ _ _ _ _ _ Hd) as [HxF _]. specialize (HxF eq_refl). subst x.
    destruct (Hend eq_refl) as (_ & Hde & Hti & Hto). rewrite app_nil_r in Hti.
    assert (Hpre0 : out' ++ o ++ [] = enc) by (rewrite app_nil_r; exact Henc).
    destruct (step_dloop (S F'') (r_ds zo r1) [] RZ_FINISH _ DXEnd s' o r1 out' Hd eq_refl Hi1
                (ex_intro _ [] Hpre0) (fun _ => Henc)) as [Fl [r2 (Hl & Hs2 & Hi2 & _ & He2)]].
    rewrite Henc in Hi2, Hto. rewrite <- Hs2 in Hde, Hti, Hto.
    destruct (tail_ok r2 Hi2 (He2 eq_refl) Hde Hti Hto) as (Hsd & Hoff & Hre).
    assert (Hds : deflate_step zo pl fs Fl r1 [] RZ_FINISH (st_out (dstep pl dk1)) = ROk (true, r2)).
    { unfold deflate_step. rewrite Hl. reflexivity. }
    set (M := Nat.max Fm Fl).
    exists M, (r_tr zo r2). unfold stream_mem. rewrite Hrun0. cbn [rbind].
    rewrite (mem_loop_more Fm M _ _ _ _ _ _ ltac:(unfold M; lia) Hm). cbn [rbind].
    rewrite (deflate_step_more Fl M _ _ _ _ _ ltac:(unfold M; lia) Hds). cbn [rbind].
    rewrite Hsd. cbn [rbind]. rewrite Hoff. cbn [rbind]. rewrite Hre. reflexivity.
Qed.

End Run.

(** G5's statement for whole-file mode's streaming pass: from DH and IH, stream_mem returns. *)
Theorem stream_mem_glue : forall zo pl fs D, DH zo -> IH zo -> harness_set (p_set pl) -> plan_ok pl -> bytes D ->
  rlen D < 2 ^ 63 -> exists F tr, stream_mem zo pl fs F D [] = ROk tr.
Proof.
  intros zo pl fs D [[dh [HDI [HDS HDC]]] [_ _]] (HI1 & HI2o & [K [HK HI3o]] & HI4o & HIC & _ & HI7) Hset Hplan HD HDl.
  pose proof (IH2P_of_IH2 encall zo HI2o) as HI2. pose proof (IH3P_of_IH3 encall zo K HI3o) as HI3.
  pose proof (IH4P_of_IH4 encall zo HI4o) as HI4.
  destruct (HDI (stg pl) Hset) as [s_init [Hdi Hr0]].
  destruct (dcont_total zo pl D dh HDS Hplan Hset HD (Z.to_nat (rlen D)) s_init 0 0%nat [] ltac:(lia)
              ltac:(pose proof (rlen_nonneg D); lia) ltac:(exact Hr0)) as [F0 [enc [Hc0 [HJ _]]]].
  assert (HPE : encall enc) by exact I.
  assert (Hw : j1_window_ok (ff pl) (ww pl)) by (destruct Hset as (_ & _ & _ & H & _); exact H).
  assert (Hiw : rt_iwb_ok (ff pl) (ww pl) (s_iwbits (p_set pl))) by (destruct Hset as (_ & _ & _ & _ & _ & _ & H); exact H).
  pose proof (HI1 (ff pl) (ww pl) _ Hw Hiw) as Hc.
  destruct (i_init zo (s_iwbits (p_set pl))) as [c s0] eqn:Ei. cbn [fst] in Hc. subst c.
  eapply stream_mem_ok; eassumption.
Qed.

(** oneshot: compress2 then uncompress2, from DH5 and IH6. *)
Theorem oneshot_glue : forall zo pl D, DH5 zo -> IH6 zo -> harness_set (p_set pl) -> bytes D -> oneshot zo pl D = ROk tt.
Proof.
  intros zo pl D HD5 HI6 Hset HD. unfold oneshot.
  destruct (Z.ltb_spec RT_INPUT_CAP (rlen D)) as [Hbig|Hsmall]; [reflexivity|].
  assert (Hlv : -1 <= s_level (p_set pl) <= 9) by (destruct Hset as (H & _); exact H).
  destruct (HD5 D (s_level (p_set pl)) HD Hlv Hsmall) as [c [Hc [HJ HB]]].
  rewrite Hc. unfold chk. rewrite Z.eqb_refl. cbn [orb rbind].
  rewrite (HI6 c D HJ Hsmall HB). rewrite Z.eqb_refl. cbn [orb rbind].
  rewrite !Z.eqb_refl. cbn [andb negb].
  unfold leqb. destruct (list_eq_dec Z.eq_dec D D) as [_|C]; [|contradiction C; reflexivity].
  rewrite Bool.orb_true_r. reflexivity.
Qed.

(** LLVMFuzzerTestOneInput in whole-file mode. *)
Theorem entry_whole_glue : forall zo fs inp, DH zo -> IH zo -> bytes inp -> rlen inp < 2 ^ 63 ->
  p_file (fst (plan_decode inp)) = false -> exists F tr, rtl_entry zo fs F inp = ROk tr.
Proof.
  intros zo fs inp HDH HIH Hb Hl Hf.
  unfold rtl_entry. destruct (plan_decode inp) as [pl rest] eqn:Ep. cbn [fst] in Hf. rewrite Hf.
  assert (Hset : harness_set (p_set pl)).
  { pose proof (settings_ok inp) as H. unfold plan_decode in Ep.
    destruct (settings_decode inp) as [s c1] eqn:Es. cbn [fst] in H.
    destruct (rd8 c1) as [m c2]. destruct (rd8 c2) as [bd c3].
    destruct (steps_of RT_STEPS dflush_of c3) as [ds c4]. destruct (rd8 c4) as [bi c5].
    destruct (steps_of RT_STEPS iflush_of c5) as [is c6]. inversion Ep; subst. exact H. }
  assert (Hplan : plan_ok pl) by (pose proof (plan_decode_ok inp) as H; rewrite Ep in H; exact H).
  destruct (plan_decode_suffix inp) as [pre Hpre]. rewrite Ep in Hpre. cbn [snd] in Hpre.
  assert (Hbr : bytes rest) by (rewrite Hpre in Hb; apply bytes_app_inv in Hb as [_ Hb]; exact Hb).
  assert (Hlr : rlen rest < 2 ^ 63) by (rewrite Hpre, rlen_app in Hl; pose proof (rlen_nonneg pre); lia).
  assert (HD5 : DH5 zo) by (destruct HDH as (_ & _ & H); exact H).
  assert (HI6 : IH6 zo) by (destruct HIH as (_ & _ & _ & _ & _ & H & _); exact H).
  rewrite (oneshot_glue zo pl rest HD5 HI6 Hset Hbr). cbn [rbind].
  exact (stream_mem_glue zo pl fs rest HDH HIH Hset Hplan Hbr Hlr).
Qed.

(** r9: G5 for whole-file mode's streaming pass at the 64 inflate tops: from DH64 and IH64, with fewer than 2^32
    data bytes, stream_mem returns.  DH_LEN puts the frame in enc64 (dcont_total64). *)
Theorem stream_mem_glue64 : forall zo pl fs D, DH64 zo -> IH64 zo -> harness_set (p_set pl) -> plan_ok pl ->
  bytes D -> rlen D < 2 ^ 32 -> exists F tr, stream_mem zo pl fs F D [] = ROk tr.
Proof.
  intros zo pl fs D [[dh [HDI [HDS [HDC HDLEN]]]] [_ _]] (HI1 & HI2 & [K [HK HI3]] & HI4 & HIC & _ & HI7) Hset Hplan
    HD HD32.
  assert (HDl : rlen D < 2 ^ 63) by lia.
  destruct (HDI (stg pl) Hset) as [s_init [Hdi Hr0]].
  assert (DT : exists F enc, dcont zo pl D F s_init 0 0%nat false [] = ROk enc /\ J1Frame (ff pl) (ww pl) enc D
                             /\ (exists rest, enc = [] ++ rest) /\ enc64 enc).
  { eapply dcont_total64 with (dh_reach := dh) (gap := Z.to_nat (rlen D));
      first [eassumption | lia | (pose proof (rlen_nonneg D); lia) | exact Hr0 | idtac]. }
  destruct DT as [F0 [enc [Hc0 [HJ [_ HPE]]]]].
  assert (Hw : j1_window_ok (ff pl) (ww pl)) by (destruct Hset as (_ & _ & _ & H & _); exact H).
  assert (Hiw : rt_iwb_ok (ff pl) (ww pl) (s_iwbits (p_set pl))) by (destruct Hset as (_ & _ & _ & _ & _ & _ & H); exact H).
  pose proof (HI1 (ff pl) (ww pl) _ Hw Hiw) as Hc.
  destruct (i_init zo (s_iwbits (p_set pl))) as [c s0] eqn:Ei. cbn [fst] in Hc. subst c.
  eapply stream_mem_ok; eassumption.
Qed.

(** r9: LLVMFuzzerTestOneInput in whole-file mode at the 64 inflate tops, on inputs below 2^32 (the graded driver
    refuses 2^29 bytes or more). *)
Theorem entry_whole_glue64 : forall zo fs inp, DH64 zo -> IH64 zo -> bytes inp -> rlen inp < 2 ^ 32 ->
  p_file (fst (plan_decode inp)) = false -> exists F tr, rtl_entry zo fs F inp = ROk tr.
Proof.
  intros zo fs inp HDH HIH Hb Hl Hf.
  unfold rtl_entry. destruct (plan_decode inp) as [pl rest] eqn:Ep. cbn [fst] in Hf. rewrite Hf.
  assert (Hset : harness_set (p_set pl)).
  { pose proof (settings_ok inp) as H. unfold plan_decode in Ep.
    destruct (settings_decode inp) as [s c1] eqn:Es. cbn [fst] in H.
    destruct (rd8 c1) as [m c2]. destruct (rd8 c2) as [bd c3].
    destruct (steps_of RT_STEPS dflush_of c3) as [ds c4]. destruct (rd8 c4) as [bi c5].
    destruct (steps_of RT_STEPS iflush_of c5) as [is c6]. inversion Ep; subst. exact H. }
  assert (Hplan : plan_ok pl) by (pose proof (plan_decode_ok inp) as H; rewrite Ep in H; exact H).
  destruct (plan_decode_suffix inp) as [pre Hpre]. rewrite Ep in Hpre. cbn [snd] in Hpre.
  assert (Hbr : bytes rest) by (rewrite Hpre in Hb; apply bytes_app_inv in Hb as [_ Hb]; exact Hb).
  assert (Hlr : rlen rest < 2 ^ 32) by (rewrite Hpre, rlen_app in Hl; pose proof (rlen_nonneg pre); lia).
  assert (HD5 : DH5 zo) by (destruct HDH as (_ & _ & H); exact H).
  assert (HI6 : IH6 zo) by (destruct HIH as (_ & _ & _ & _ & _ & H & _); exact H).
  rewrite (oneshot_glue zo pl rest HD5 HI6 Hset Hbr). cbn [rbind].
  exact (stream_mem_glue64 zo pl fs rest HDH HIH Hset Hplan Hbr Hlr).
Qed.
