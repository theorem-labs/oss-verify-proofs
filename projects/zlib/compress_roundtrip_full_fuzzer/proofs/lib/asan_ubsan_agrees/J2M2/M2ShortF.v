(** * J2M2.M2ShortF — the fast walk when the first fill leaves inserts parked (J2-M2, RT side;             ,
                )

    M2Short / M2ShortW for deflate_fast: with lookahead below MIN_MATCH a fast trip emits one literal and inserts
    nothing ([df_body_view_short], [df_body_short_frame]); with one byte of lookahead the walk is one trip at the view
    (DfStep's [df_step_finish]) and the break ([short_step_fast], [fast_short_walk]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require Import SwLit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwArmPre OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLoop OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1After.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2Reset M2Pend M2Bits M2Inv M2Frame M2Side M2Fill M2Open M2Small M2Reach M2Short M2ShortW.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Local Ltac lsimp :=
  cbn [ls_window ls_prev ls_head ls_insh ls_blockstart ls_matchlen
       ls_prevmatch ls_matchavail ls_strstart ls_matchstart ls_lookahead
       ls_prevlen ls_insert ls_highwater ls_windowsize
       setL_window setL_prev setL_head setL_insh setL_blockstart
       setL_matchlen setL_prevmatch setL_matchavail setL_strstart
       setL_matchstart setL_lookahead setL_prevlen setL_insert
       setL_highwater setL_windowsize
       d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
       setD_cfg setD_status setD_lastflush setD_wrap setD_ts setD_ls
       setD_strm setZ_datatype zs_in zs_availout
       fst snd].

Local Ltac vsimp :=
  cbn [ins_view d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm setD_ls
       ls_prev ls_head ls_strstart ls_insert ls_lookahead ls_blockstart ls_matchlen setL_insert] in *.

(** ** 1. A fast trip with a short lookahead *)

Lemma fb_view : forall last s,
  flush_block last (ins_view s) = (fst (flush_block last s), ins_view (snd (flush_block last s))).
Proof.
  intros last s. unfold flush_block. cbv zeta. rewrite fbo_view.
  cbn [ins_view d_strm setD_ls].
  destruct (Z.eqb (zs_availout (d_strm (flush_block_only last s))) 0); reflexivity.
Qed.

Lemma fb_snd : forall last s, snd (flush_block last s) = flush_block_only last s.
Proof. intros last s. unfold flush_block. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma df_body_view_short : forall f p0, ls_lookahead (d_ls p0) < MIN_MATCH -> ls_matchlen (d_ls p0) < MIN_MATCH ->
  step_erase (df_body f (ins_view p0)) (df_body f p0).
Proof.
  intros f p0 Hla Hml.
  rewrite !df_body_shape. unfold dsb_ph. cbv zeta.
  unfold ins_view. lsimp.
  replace (Z.leb MIN_MATCH (ls_lookahead (d_ls p0))) with false by (symmetry; apply Z.leb_gt; exact Hla).
  cbn [fst snd]. rewrite Z.eqb_refl. cbn [negb andb]. lsimp.
  replace (Z.leb MIN_MATCH (ls_matchlen (d_ls p0))) with false by (symmetry; apply Z.leb_gt; exact Hml).
  match goal with |- context [fst (tr_tally_lit ?a ?b ?c)] => destruct (fst (tr_tally_lit a b c)) eqn:Ef end.
  - lazymatch goal with |- step_erase ?L ?R =>
      lazymatch L with context [flush_block 0 ?X0] =>
        lazymatch R with context [flush_block 0 ?Xk] =>
          replace (flush_block 0 X0) with (fst (flush_block 0 Xk), ins_view (snd (flush_block 0 Xk)))
            by (rewrite <- fb_view; reflexivity);
          destruct (flush_block 0 Xk) as [[bs|] s4]
        end end end;
      cbn [fst snd step_erase]; [split; reflexivity | reflexivity].
  - cbn [step_erase]. reflexivity.
Qed.

Lemma df_body_short_frame : forall f p0, ls_lookahead (d_ls p0) < MIN_MATCH -> ls_matchlen (d_ls p0) < MIN_MATCH ->
  (forall x, df_body f p0 <> DsBreak x)
  /\ ls_head (d_ls (stp (df_body f p0))) = ls_head (d_ls p0)
  /\ ls_prev (d_ls (stp (df_body f p0))) = ls_prev (d_ls p0)
  /\ ls_insert (d_ls (stp (df_body f p0))) = ls_insert (d_ls p0)
  /\ ls_strstart (d_ls (stp (df_body f p0))) = ls_strstart (d_ls p0) + 1
  /\ ls_lookahead (d_ls (stp (df_body f p0))) = ls_lookahead (d_ls p0) - 1
  /\ zs_in (d_strm (stp (df_body f p0))) = zs_in (d_strm p0)
  /\ d_status (stp (df_body f p0)) = d_status p0.
Proof.
  intros f p0 Hla Hml.
  rewrite df_body_shape. unfold dsb_ph. cbv zeta. lsimp.
  replace (Z.leb MIN_MATCH (ls_lookahead (d_ls p0))) with false by (symmetry; apply Z.leb_gt; exact Hla).
  cbn [fst snd]. rewrite Z.eqb_refl. cbn [negb andb]. lsimp.
  replace (Z.leb MIN_MATCH (ls_matchlen (d_ls p0))) with false by (symmetry; apply Z.leb_gt; exact Hml).
  match goal with |- context [fst (tr_tally_lit ?a ?b ?c)] => destruct (fst (tr_tally_lit a b c)) eqn:Ef end.
  - match goal with |- context [flush_block 0 ?X] =>
      pose proof (fb_snd 0 X) as Esn; pose proof (fbo_frame 0 X) as (Els & Ein & Est);
      destruct (flush_block 0 X) as [[bs|] s4] end;
      cbn [snd] in Esn; rewrite <- Esn in Els, Ein, Est; cbn [stp];
      (split; [intros x E; discriminate E|]); rewrite Els, Ein, Est; lsimp; repeat split; reflexivity.
  - cbn [stp]. lsimp. split; [intros x E; discriminate E|]. repeat split; reflexivity.
Qed.

(** ** 2. One byte of lookahead: one fast trip *)

Lemma df_loop_S : forall n f s, df_loop (S n) f s
  = match df_step f s with DsCont s' => df_loop n f s' | DsRet bs s' => (Some bs, s') | DsBreak s' => (None, s') end.
Proof. reflexivity. Qed.

Lemma df_loop_break : forall n f s, f <> Z_NO_FLUSH -> ds_need s = true ->
  ls_lookahead (d_ls (ds_fill s)) = 0 -> df_loop (S n) f s = (None, ds_fill s).
Proof.
  intros n f s Hf Hneed Hla. rewrite df_loop_S. unfold df_step. rewrite Hneed.
  replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Hf).
  rewrite andb_false_r. rewrite Hla. reflexivity.
Qed.

Lemma short_step_fast : forall wbits s fed hdr its slid Ins toks f,
  m2_open_w wbits s fed hdr its slid Ins toks -> cfg_func (dg_level (d_cfg s)) = DfFast -> f <> Z_NO_FLUSH ->
  ls_lookahead (d_ls (ds_fill s)) = 1 ->
  exists x evs slid' toks',
    (df_step f s = DsCont x \/ (df_step f s = DsRet NeedMore x /\ zs_availout (d_strm x) = 0))
    /\ m2_open_w wbits x fed hdr (its ++ map SEv evs) slid' (reach_of (d_cfg s) (d_ls x)) toks'
    /\ d_cfg x = d_cfg s /\ ls_lookahead (d_ls x) = 0 /\ zs_in (d_strm x) = []
    /\ ls_insert (d_ls x) = ls_insert (d_ls (ds_fill s)).
Proof.
  intros wbits s fed hdr its slid Ins toks f Hopen Hfast Hf Hla1.
  pose proof Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & [HIv HPv] & Hfed & Hcfg & Hside & Havo & Hsm).
  set (g := d_cfg s) in *.
  destruct Hcfg as (Hg & Hlv & Hstrat & Hse).
  pose proof (di_win _ _ _ _ _ _ HIv) as HWv.
  assert (HW : WinInv g slid (d_ls s) (d_strm s)) by exact (wininv_unins _ _ _ _ 0 HWv).
  assert (HK : CkInv (d_wrap s) (d_strm s)) by (rewrite Hw; exact (di_ck _ _ _ _ _ _ HIv)).
  assert (Hshort : ls_lookahead (d_ls (ds_fill s)) < MIN_LOOKAHEAD) by (rewrite Hla1; unfold MIN_LOOKAHEAD; lia).
  destruct (fill_drained g slid s (g2_geom _ _ _ Hg) eq_refl HW HK Hshort) as (Hneed & Hin).
  destruct (fill_pend (ds_need s) g _ _ (m1_wrap wbits) slid Ins toks s Hg HIv HPv)
    as (slid1 & Ins1 & HI1v & HP1 & HSP & Ets & Estat & Ecfg1 & Ewr1).
  fold (ds_fill s) in HI1v, HP1, HSP, Ets, Estat, Ecfg1, Ewr1.
  assert (Hsmf : ins_small (ds_fill s)).
  { destruct (fill_ok (ds_need s) s ltac:(destruct HPv as ((Hi & _) & _); exact Hi)
                ltac:(pose proof (go_maxd _ (g2_geom _ _ _ Hg)); pose proof (go_ws_lo _ (g2_geom _ _ _ Hg)); unfold g in *; lia) Hsm)
      as ([Hs1 | Hs1] & _); [exact Hs1|].
    exfalso. unfold ds_fill in Hla1. lia. }
  assert (Havof : 0 <= zs_availout (d_strm (ins_view (ds_fill s))))
    by (vsimp; rewrite (sp_avout _ _ _ _ _ _ _ HSP); exact Havo).
  (* the fast side at the fill, at the view *)
  assert (Hsf : m1_side g toks (ds_fill s)) by exact (m1_side_fill g toks s (ds_fill s) slid slid1 HSP Ets Hside).
  destruct (proj1 (proj2 Hsf) Hfast) as (HBf & HDf & HSf).
  assert (Hml : ls_matchlen (d_ls (ds_fill s)) < MIN_MATCH)
    by (destruct HDf as (_ & _ & Hm); exact Hm).
  assert (Hla3 : ls_lookahead (d_ls (ds_fill s)) < MIN_MATCH) by (rewrite Hla1; unfold MIN_MATCH; lia).
  assert (Estep : df_step f s = df_body Z_FINISH (ds_fill s)).
  { unfold df_step. rewrite Hneed.
    replace (Z.eqb f Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact Hf).
    rewrite andb_false_r. rewrite Hla1. reflexivity. }
  assert (Hfv : ds_fill (ins_view (ds_fill s)) = ins_view (ds_fill s)).
  { unfold ds_fill at 1. exact (fill_view_noop g slid s (g2_geom _ _ _ Hg) eq_refl HW HK Hneed Hshort _). }
  assert (Eview : df_step Z_FINISH (ins_view (ds_fill s)) = df_body Z_FINISH (ins_view (ds_fill s))).
  { unfold df_step. rewrite Hfv.
    change (Z.eqb Z_FINISH Z_NO_FLUSH) with false. rewrite andb_false_r.
    replace (Z.eqb (ls_lookahead (d_ls (ins_view (ds_fill s)))) 0) with false
      by (symmetry; apply Z.eqb_neq; vsimp; rewrite Hla1; discriminate).
    rewrite andb_false_r. reflexivity. }
  pose proof (df_body_view_short Z_FINISH (ds_fill s) Hla3 Hml) as Herase.
  pose proof (df_body_short_frame Z_FINISH (ds_fill s) Hla3 Hml) as (Hnb & Ehd & Epv & Eins & Ess & Ela & Ein' & Est').
  pose proof (df_step_finish g _ _ (m1_wrap wbits) slid1 Ins1 toks (ins_view (ds_fill s)) Hg HI1v HBf HDf Havof)
    as Hfin.
  revert Herase Hnb Ehd Epv Eins Ess Ela Ein' Est' Estep.
  destruct (df_body Z_FINISH (ds_fill s)) as [x|bs x|x]; intros Herase Hnb Ehd Epv Eins Ess Ela Ein' Est' Estep;
    cbn [stp] in Ehd, Epv, Eins, Ess, Ela, Ein', Est'.
  - revert Herase Eview.
    destruct (df_body Z_FINISH (ins_view (ds_fill s))) as [a|b a|a]; intros Herase Eview;
      cbn [step_erase] in Herase; try contradiction.
    subst a.
    destruct Hfin as [(s' & _ & _ & Ebrk & _) | [Hcont | (s' & _ & _ & _ & _ & Eret & _)]];
      [rewrite Eview in Ebrk; discriminate Ebrk | | rewrite Eview in Eret; discriminate Eret].
    destruct Hcont as (s' & evs & slid' & Ins' & toks' & Econt & HI' & HD' & HO' & H0' & HCh' & Hdnx' & Hcons'
                       & HT' & Havo' & _ & Hsn & HEvX & HB' & HWl).
    rewrite Eview in Econt. injection Econt as <-.
    destruct (Hsn ltac:(lia) HSf) as (HS' & Hsnap).
    exists x, evs, slid', toks'.
    split; [left; exact Estep|].
    split.
    + apply (view_step_open wbits s fed hdr its slid Ins toks slid1 Ins1 x evs slid' Ins' toks' Hopen
               HI1v HP1 HSP Ets Estat Ehd Epv Eins Ess Est' HI' HO' H0' HCh' Hdnx' Hcons' HT' Hsnap
               (proj2 (HWl (proj2 (proj2 Hsf))))
               ltac:(apply (spanok_all _ _ _ _ Hg); eapply Forall_impl; [|exact (HEvX ltac:(lia))];
                     intros e He; exact (proj2 (proj2 He)))).
      * split; [intros E; unfold g in Hfast; rewrite Hfast in E; discriminate E|].
        split; [intros _; exact (conj HB' (conj HD' HS')) | exact (proj1 (HWl (proj2 (proj2 Hsf))))].
      * exact Havo'.
      * left. exact (small_step _ _ Hsmf Eins Ela).
    + split; [exact (di_cfg _ _ _ _ _ _ HI')|]. split; [rewrite Ela, Hla1; reflexivity|].
      split; [rewrite Ein'; exact Hin | exact Eins].
  - revert Herase Eview.
    destruct (df_body Z_FINISH (ins_view (ds_fill s))) as [a|b a|a]; intros Herase Eview;
      cbn [step_erase] in Herase; try contradiction.
    destruct Herase as (<- & ->).
    destruct Hfin as [(s' & _ & _ & Ebrk & _) | [(s' & _ & _ & _ & _ & Econt & _) | Hret]];
      [rewrite Eview in Ebrk; discriminate Ebrk | rewrite Eview in Econt; discriminate Econt |].
    destruct Hret as (s' & evs & slid' & Ins' & toks' & Eret & HI' & HD' & HO' & H0' & HCh' & Hdnx' & Hcons' & HT'
                      & Hav0 & Hsn & HEvX & HB' & HWl).
    rewrite Eview in Eret. injection Eret as -> <-.
    destruct (Hsn ltac:(lia) HSf) as (HS' & Hsnap).
    exists x, evs, slid', toks'.
    split; [right; split; [exact Estep | exact Hav0]|].
    split.
    + apply (view_step_open wbits s fed hdr its slid Ins toks slid1 Ins1 x evs slid' Ins' toks' Hopen
               HI1v HP1 HSP Ets Estat Ehd Epv Eins Ess Est' HI' HO' H0' HCh' Hdnx' Hcons' HT' Hsnap
               (proj2 (HWl (proj2 (proj2 Hsf))))
               ltac:(apply (spanok_all _ _ _ _ Hg); eapply Forall_impl; [|exact (HEvX ltac:(lia))];
                     intros e He; exact (proj2 (proj2 He)))).
      * split; [intros E; unfold g in Hfast; rewrite Hfast in E; discriminate E|].
        split; [intros _; exact (conj HB' (conj HD' HS')) | exact (proj1 (HWl (proj2 (proj2 Hsf))))].
      * rewrite Hav0. lia.
      * left. exact (small_step _ _ Hsmf Eins Ela).
    + split; [exact (di_cfg _ _ _ _ _ _ HI')|]. split; [rewrite Ela, Hla1; reflexivity|].
      split; [rewrite Ein'; exact Hin | exact Eins].
  - exfalso. exact (Hnb x eq_refl).
Qed.

(** ** 3. The short fast walk *)

Theorem fast_short_walk : forall wbits s fed hdr its slid Ins toks f,
  m2_open_w wbits s fed hdr its slid Ins toks -> ins_ok s ->
  cfg_func (dg_level (d_cfg s)) = DfFast -> f <> Z_NO_FLUSH ->
  ls_insert (d_ls (ds_fill s)) <> 0 ->
  exists s' evs slid' Ins' toks' ob,
    df_loop (ds_fuel s) f s = (ob, s')
    /\ m2_open_w wbits s' fed hdr (its ++ map SEv evs) slid' Ins' toks' /\ d_cfg s' = d_cfg s
    /\ ( (ob = None /\ ls_lookahead (d_ls s') = 0 /\ zs_in (d_strm s') = []
          (* D3 (a) (mmap-port): the break is right after a fill *)
          /\ ls_strstart (d_ls s') < 2 * dg_w_size (d_cfg s'))
       \/ (ob = Some NeedMore /\ zs_availout (d_strm s') = 0) ).
Proof.
  intros wbits s fed hdr its slid Ins toks f Hopen Hsm Hfast Hf Hins.
  pose proof Hopen as (Hh & Hst & Hw & Hev & H0 & HC & HT & [HIv HPv] & Hfed & Hcfg & Hside & Havo & _).
  set (g := d_cfg s) in *.
  pose proof Hcfg as (Hg & Hlv & Hstrat & Hse).
  pose proof (di_win _ _ _ _ _ _ HIv) as HWv.
  assert (HW : WinInv g slid (d_ls s) (d_strm s)) by exact (wininv_unins _ _ _ _ 0 HWv).
  assert (HK : CkInv (d_wrap s) (d_strm s)) by (rewrite Hw; exact (di_ck _ _ _ _ _ _ HIv)).
  pose proof (g2_geom _ _ _ Hg) as HG.
  assert (Hmd : 0 <= dg_max_dist g) by (pose proof (go_maxd _ HG); pose proof (go_ws_lo _ HG); lia).
  assert (Hi0 : 0 <= ls_insert (d_ls s)) by (destruct HPv as ((Hi & _) & _); exact Hi).
  destruct (fill_short_ok g slid s HG eq_refl HW HK Hi0 Hmd Hsm Hins) as (Hin & Hsmall).
  destruct (fill_ok (ds_need s) s Hi0 Hmd Hsm) as (_ & Hi1). fold (ds_fill s) in Hi1.
  destruct (fill_pend (ds_need s) g _ _ (m1_wrap wbits) slid Ins toks s Hg HIv HPv)
    as (slid1 & Ins1 & _ & _ & HSP & _ & _ & _ & _).
  fold (ds_fill s) in HSP.
  pose proof (sp_lagrow _ _ _ _ _ _ _ HSP) as Hlag. pose proof (wi_la _ _ _ _ HW) as Hla0.
  assert (Hfuel : ds_fuel s = S (S (Z.to_nat (zlen (zs_in (d_strm s)) + ls_lookahead (d_ls s)))))
    by (unfold ds_fuel; lia).
  unfold MIN_MATCH in Hsmall.
  destruct (Z.eq_dec (ls_lookahead (d_ls (ds_fill s))) 0) as [L0|L0].
  - destruct (short_break wbits s fed hdr its slid Ins toks Hopen L0)
      as (slid2 & Ins2 & Hneed & Hw2 & Ecfg2 & Hin2 & Hss2).
    exists (ds_fill s), [], slid2, Ins2, toks, None.
    split; [rewrite Hfuel; exact (df_loop_break _ f s Hf Hneed L0)|].
    split; [exact Hw2|]. split; [exact Ecfg2|]. left. split; [reflexivity|]. split; [exact L0|]. split; [exact Hin2 | rewrite Ecfg2; exact Hss2].
  - assert (L1 : ls_lookahead (d_ls (ds_fill s)) = 1) by lia.
    destruct (short_step_fast wbits s fed hdr its slid Ins toks f Hopen Hfast Hf L1)
      as (x & evs & slid' & toks' & Hstep & Hwx & Ecfgx & Hlax & Hinx & Einsx).
    destruct Hstep as [Ecnt | (Eret & Hav0)].
    + assert (Hlafx : ls_lookahead (d_ls (ds_fill x)) = 0).
      { unfold ds_fill. rewrite (proj1 (fill_nil (ds_need x) x Hinx ltac:(rewrite Einsx; lia)
                                         ltac:(rewrite Ecfgx; exact Hmd))).
        exact Hlax. }
      destruct (short_break wbits x fed hdr (its ++ map SEv evs) slid' (reach_of g (d_ls x)) toks' Hwx Hlafx)
        as (slid2 & Ins2 & Hneedx & Hw2 & Ecfg2 & Hin2 & Hss2).
      exists (ds_fill x), evs, slid2, Ins2, toks', None.
      split; [rewrite Hfuel, df_loop_S, Ecnt; exact (df_loop_break _ f x Hf Hneedx Hlafx)|].
      split; [cbn [map] in Hw2; rewrite app_nil_r in Hw2; exact Hw2|].
      split; [rewrite Ecfg2; exact Ecfgx|]. left. split; [reflexivity|]. split; [exact Hlafx|]. split; [exact Hin2 | rewrite Ecfg2; exact Hss2].
    + exists x, evs, slid', (reach_of g (d_ls x)), toks', (Some NeedMore).
      split; [rewrite Hfuel, df_loop_S, Eret; reflexivity|].
      split; [exact Hwx|]. split; [exact Ecfgx|]. right. split; [reflexivity | exact Hav0].
Qed.
