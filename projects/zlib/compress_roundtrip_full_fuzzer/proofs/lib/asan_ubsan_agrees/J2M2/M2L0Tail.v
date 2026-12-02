(** * J2M2.M2L0Tail — deflate_stored's tail at level 0, at ANY flush, on M2's open state (pc-inflate,           ,
      J2-M2 level 0)

    M1 level 0's [dst_tail_l0] (J2M1.M1L0Tail) on the item chain: (0) at a marker flush with no input and nothing
    pending, BlockDone; otherwise (1) the slide (parked: [matches] bumped), (2) the read into the window (the parked
    inserts grow), (3) ONE stored block from the window, from a writer at any alignment ([SStoredD], or the final
    block: the closing state once FINISH_STATE is set).
    [dst_tail_l2]: from the open state with a drained queue, NeedMore in an open state, BlockDone at a boundary, or
    FinishStarted with the closing state. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees CresChain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require G3Stored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1Trail M1Init
  M1L0Session M1L0Dec M1L0Frame M1L0Step M1L0Trip M1L0Loop M1L0Win.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M3 Require Import M3Gen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Inv M2Frame M2L0Session M2L0View M2L0Hash
  M2L0Step M2L0Trip M2L0Loop M2L0Win M2L0Frame.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma bw_wf_tr_stored : forall x n last ts, bw_wf (ts_bw (tr_stored_block x n last ts)).
Proof.
  intros x n last ts. destruct (st_hdr_vb x n last ts) as (V & B). unfold bw_wf. rewrite V, B.
  change Buf_size with 16. change (2 ^ 0) with 1. lia.
Qed.

(** ** 1. The slide: everything moves down by w_size, block_start too; the hash slide is parked *)

Lemma tail_slide_open2 : forall wbits t fed,
  m2_open0 wbits t fed -> dg_w_size (d_cfg t) <= ls_blockstart (d_ls t) ->
  m2_open0 wbits
    (setD_ts (if ts_matches (d_ts t) <? 2 then set_matches (ts_matches (d_ts t) + 1) (d_ts t) else d_ts t)
       (setD_ls
       (if ls_strstart (d_ls t) - dg_w_size (d_cfg t) <?
             ls_insert (setL_strstart (ls_strstart (d_ls t) - dg_w_size (d_cfg t))
                          (setL_blockstart (ls_blockstart (d_ls t) - dg_w_size (d_cfg t))
                             (setL_window (win_move 0 (dg_w_size (d_cfg t)) (ls_strstart (d_ls t) - dg_w_size (d_cfg t)) (ls_window (d_ls t)))
                                (d_ls t))))
        then setL_insert (ls_strstart (d_ls t) - dg_w_size (d_cfg t))
               (setL_strstart (ls_strstart (d_ls t) - dg_w_size (d_cfg t))
                  (setL_blockstart (ls_blockstart (d_ls t) - dg_w_size (d_cfg t))
                     (setL_window (win_move 0 (dg_w_size (d_cfg t)) (ls_strstart (d_ls t) - dg_w_size (d_cfg t)) (ls_window (d_ls t))) (d_ls t))))
        else setL_strstart (ls_strstart (d_ls t) - dg_w_size (d_cfg t))
               (setL_blockstart (ls_blockstart (d_ls t) - dg_w_size (d_cfg t))
                  (setL_window (win_move 0 (dg_w_size (d_cfg t)) (ls_strstart (d_ls t) - dg_w_size (d_cfg t)) (ls_window (d_ls t))) (d_ls t))))
       t)) fed.
Proof.
  intros wbits t fed Ho Hge.
  destruct Ho as (hdr & its & slid & Ins & Hh & Hst & Hw & Hev & H0 & HC & HT & HD & HP & Hbs & Hla & Hfed & Hcfg & Hv
                  & Hsnap & Hao & Hm & Hbv).
  pose proof (cfg0_level _ Hcfg) as L0.
  destruct (dsv_parts _ _ _ _ _ L0 HD) as (_ & _ & Hwin & Hck & Hch & _).
  pose proof (HVl_of_HV t Ins L0 Hch HP) as HV.
  (* D3 (b) (g-residue): w_size at any level-0 geometry (was 32768) *)
  pose proof (cfg0_ws_rng _ Hcfg) as Hwr. destruct (proj1 Hcfg) as (hb & G).
  pose proof (wi_room _ _ _ _ Hwin) as Hroom. pose proof (wi_done _ _ _ _ Hwin) as Hdn0.
  pose proof (wi_wsize _ _ _ _ Hwin) as Hwsz. pose proof (wi_slid _ _ _ _ Hwin) as Hsl.
  pose proof (wi_win _ _ _ _ Hwin) as Hww.
  rewrite Hla in Hroom, Hdn0, Hww. rewrite Z.add_0_r in Hroom, Hdn0, Hww.
  assert (Hpd : 0 <= ls_insert (d_ls t) <= ls_strstart (d_ls t)) by exact (proj1 HP).
  match goal with |- context [setD_ls ?X t] => set (L := X) end.
  set (ts6 := if ts_matches (d_ts t) <? 2 then set_matches (ts_matches (d_ts t) + 1) (d_ts t) else d_ts t).
  assert (EL : ls_window L = win_move 0 (dg_w_size (d_cfg t)) (ls_strstart (d_ls t) - dg_w_size (d_cfg t)) (ls_window (d_ls t))
               /\ ls_strstart L = ls_strstart (d_ls t) - dg_w_size (d_cfg t)
               /\ ls_blockstart L = ls_blockstart (d_ls t) - dg_w_size (d_cfg t)
               /\ ls_lookahead L = ls_lookahead (d_ls t) /\ ls_windowsize L = ls_windowsize (d_ls t)
               /\ ls_prev L = ls_prev (d_ls t) /\ ls_head L = ls_head (d_ls t) /\ ls_insh L = ls_insh (d_ls t)
               /\ ls_matchavail L = ls_matchavail (d_ls t) /\ ls_matchlen L = ls_matchlen (d_ls t)
               /\ ls_prevlen L = ls_prevlen (d_ls t)
               /\ ls_insert L = (if ls_strstart (d_ls t) - dg_w_size (d_cfg t) <? ls_insert (d_ls t)
                                 then ls_strstart (d_ls t) - dg_w_size (d_cfg t) else ls_insert (d_ls t)))
    by (unfold L; cbn [ls_insert setL_strstart setL_blockstart setL_window];
        destruct (_ <? ls_insert (d_ls t)); repeat split; reflexivity).
  destruct EL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12).
  assert (Hic : 0 <= ls_insert L <= ls_strstart L /\ ls_insert L <= ls_insert (d_ls t))
    by (rewrite E12, E2; destruct (Z.ltb_spec (ls_strstart (d_ls t) - dg_w_size (d_cfg t)) (ls_insert (d_ls t))); lia).
  assert (Ets6 : ts_same (d_ts t) ts6 /\ ts_bw ts6 = ts_bw (d_ts t))
    by (unfold ts6; destruct (_ <? 2); split; first [apply ts_same_refl | apply ts_same_matches | reflexivity]).
  assert (Hm6 : 0 <= ts_matches ts6 <= 2) by (unfold ts6; destruct (Z.ltb_spec (ts_matches (d_ts t)) 2);
                                               cbn [ts_matches set_matches]; lia).
  set (t6 := setD_ts ts6 (setD_ls L t)).
  assert (HV6 : HVl (d_cfg t) (ts_matches ts6) L).
  { unfold ts6. destruct (Z.ltb_spec (ts_matches (d_ts t)) 2) as [Hm2|Hm2]; cbn [ts_matches set_matches].
    - destruct (Z.eq_dec (ts_matches (d_ts t)) 0) as [Em0|Em0].
      + rewrite Em0. rewrite Em0 in HV. cbn [Z.add].
        apply (HVl_slide0 (d_cfg t) _ _ (d_ls t) L G Hla); first [lia | exact E1 | exact E6
          | exact E7 | exact E2 | rewrite E4; exact Hla | exact HV].
      + apply HVl_clear; [lia | lia | rewrite E4; exact Hla | exact (proj1 Hic)].
    - apply HVl_clear; [lia | lia | rewrite E4; exact Hla | exact (proj1 Hic)]. }
  assert (L6 : dg_level (d_cfg t6) = 0) by exact L0.
  destruct (HV_of_HVl t6 L6 HV6) as (Ins' & Hch6 & HP6).
  exists hdr, its, (slid + dg_w_size (d_cfg t)), Ins'.
  cbn [t6 d_status d_wrap d_strm d_ts d_cfg d_ls setD_ts setD_ls]. rewrite (proj2 Ets6).
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hev|]. split; [exact H0|].
  split; [exact HC|]. split; [rewrite E3; replace (slid + dg_w_size (d_cfg t) + (ls_blockstart (d_ls t) - dg_w_size (d_cfg t)))
                                   with (slid + ls_blockstart (d_ls t)) by lia; exact HT|].
  split.
  { apply (dsv_rebuild (d_cfg t) (m1_wrap wbits) slid Ins (slid + dg_w_size (d_cfg t)) Ins' t t6 L0 HD eq_refl).
    - exact Hw.
    - cbn [t6 d_ls d_strm d_cfg setD_ts setD_ls]. constructor.
      + rewrite E2. lia.
      + rewrite E4, Hla. lia.
      + rewrite E2, E4, E5, Hla. lia.
      + rewrite E5. exact (wi_wsize _ _ _ _ Hwin).
      + lia.
      + rewrite E2, E4, Hla. lia.
      + exact (wi_totin _ _ _ _ Hwin).
      + exact (wi_bytes _ _ _ _ Hwin).
      + exact (wi_inbytes _ _ _ _ Hwin).
      + intros i Hi. rewrite E2, E4, Hla in Hi. rewrite E1. unfold win_move.
        destruct (Z.leb_spec 0 i); [|lia]. destruct (Z.ltb_spec i (0 + (ls_strstart (d_ls t) - dg_w_size (d_cfg t)))); [|lia].
        cbn [andb]. rewrite Hww by lia. f_equal; lia.
    - exact Hck.
    - exact Hch6.
    - exact (proj1 Ets6).
    - exact E9.
    - exact E10.
    - exact E11. }
  split; [exact HP6|]. split; [rewrite E2, E3; lia|]. split; [rewrite E4; exact Hla|].
  split; [exact Hfed|]. split; [exact Hcfg|]. split; [exact Hv|].
  split; [exact (dfsnap_same _ _ Hsnap (proj1 Ets6))|]. split; [exact Hao|]. split; [exact Hm6 | exact Hbv].
Qed.

(** ** 2. The read into the window: the parked inserts grow *)

Lemma tail_read_open2 : forall wbits u fed have,
  m2_open0 wbits u fed -> 0 < have -> have <= zlen (zs_in (d_strm u)) ->
  ls_strstart (d_ls u) + have <= ls_windowsize (d_ls u) ->
  m2_open0 wbits
    (setD_ls (setL_insert (ls_insert (setL_window (win_blit (fst (read_buf (d_wrap u) have (d_strm u)))
                                                   (ls_strstart (d_ls u)) (ls_window (d_ls u))) (d_ls u))
                            + zmin have (dg_w_size (d_cfg u) - ls_insert (setL_window (win_blit (fst (read_buf (d_wrap u) have
                                (d_strm u))) (ls_strstart (d_ls u)) (ls_window (d_ls u))) (d_ls u))))
               (setL_strstart (ls_strstart (setL_window (win_blit (fst (read_buf (d_wrap u) have (d_strm u)))
                                (ls_strstart (d_ls u)) (ls_window (d_ls u))) (d_ls u)) + have)
                  (setL_window (win_blit (fst (read_buf (d_wrap u) have (d_strm u)))
                                (ls_strstart (d_ls u)) (ls_window (d_ls u))) (d_ls u))))
       (setD_strm (snd (read_buf (d_wrap u) have (d_strm u))) u)) fed.
Proof.
  intros wbits u fed have Ho Hp Hle Hroom2.
  destruct Ho as (hdr & its & slid & Ins & Hh & Hst & Hw & Hev & H0 & HC & HT & HD & HP & Hbs & Hla & Hfed & Hcfg & Hv
                  & Hsnap & Hao & Hm & Hbv).
  pose proof (cfg0_level _ Hcfg) as L0.
  destruct (dsv_parts _ _ _ _ _ L0 HD) as (_ & _ & Hwin & Hck & Hch & _).
  pose proof (HVl_of_HV u Ins L0 Hch HP) as HV.
  (* D3 (b) (g-residue): w_size at any level-0 geometry (was 32768) *)
  pose proof (cfg0_ws_rng _ Hcfg) as Hwr. destruct (proj1 Hcfg) as (hb & G).
  pose proof (wi_room _ _ _ _ Hwin) as Hroom. pose proof (wi_done _ _ _ _ Hwin) as Hdn0.
  pose proof (wi_wsize _ _ _ _ Hwin) as Hwsz. pose proof (wi_slid _ _ _ _ Hwin) as Hsl.
  pose proof (wi_win _ _ _ _ Hwin) as Hww.
  rewrite Hla in Hroom, Hdn0, Hww. rewrite Z.add_0_r in Hroom, Hdn0, Hww.
  pose proof (wi_inbytes _ _ _ _ Hwin) as Hib. pose proof (wi_bytes _ _ _ _ Hwin) as Hdb.
  assert (Hpd : 0 <= ls_insert (d_ls u) <= ls_strstart (d_ls u)) by exact (proj1 HP).
  destruct (in_part u have Hp Hle Hib) as (Rd & Rl & Ri & Rdn & Rt & Ro & Ra).
  set (r := read_buf (d_wrap u) have (d_strm u)) in *.
  assert (Hdb' : Forall (fun b => 0 <= b < 256) (fst r)) by (rewrite Rd; apply forall_firstn; exact Hib).
  match goal with |- m2_open0 _ (setD_ls ?X _) _ => set (L := X) end.
  set (u' := setD_ls L (setD_strm (snd r) u)).
  assert (EL : ls_window L = win_blit (fst r) (ls_strstart (d_ls u)) (ls_window (d_ls u))
               /\ ls_strstart L = ls_strstart (d_ls u) + have /\ ls_blockstart L = ls_blockstart (d_ls u)
               /\ ls_lookahead L = ls_lookahead (d_ls u) /\ ls_windowsize L = ls_windowsize (d_ls u)
               /\ ls_prev L = ls_prev (d_ls u) /\ ls_head L = ls_head (d_ls u)
               /\ ls_matchavail L = ls_matchavail (d_ls u) /\ ls_matchlen L = ls_matchlen (d_ls u)
               /\ ls_prevlen L = ls_prevlen (d_ls u)
               /\ ls_insert L = ls_insert (d_ls u) + zmin have (dg_w_size (d_cfg u) - ls_insert (d_ls u)))
    by (unfold L; repeat split; reflexivity).
  destruct EL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E9 & E10 & E11 & E12).
  assert (HV' : HVl (d_cfg u) (ts_matches (d_ts u)) L).
  { apply (HVl_append (d_cfg u) _ _ _ (d_ls u) L G); rewrite ?E1, ?E2, ?E4, ?E6, ?E7, ?E12, ?zmin_min;
      first [reflexivity | exact Hla | lia | apply blit_below | exact HV]. }
  assert (L' : dg_level (d_cfg u') = 0) by exact L0.
  destruct (HV_of_HVl u' L' HV') as (Ins' & Hch' & HP').
  exists hdr, its, slid, Ins'.
  cbn [u' d_status d_wrap d_strm d_ts d_cfg d_ls setD_ls setD_strm].
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|].
  split; [rewrite Rdn; apply m1_evs_ok_append; exact Hev|]. split; [exact H0|].
  split; [rewrite Ro; exact HC|].
  split; [rewrite E3, Rdn; apply ittile_ext; exact HT|].
  split.
  { apply (dsv_rebuild (d_cfg u) (m1_wrap wbits) slid Ins slid Ins' u u' L0 HD eq_refl).
    - exact Hw.
    - cbn [u' d_ls d_strm d_cfg setD_ls setD_strm]. constructor.
      + rewrite E2. lia.
      + rewrite E4, Hla. lia.
      + rewrite E2, E4, E5, Hla. lia.
      + rewrite E5. exact (wi_wsize _ _ _ _ Hwin).
      + exact Hsl.
      + rewrite Rdn, zlen_app0, Rl, E2, E4, Hla. lia.
      + rewrite Rt, Rdn, zlen_app0, Rl, (wi_totin _ _ _ _ Hwin). reflexivity.
      + rewrite Rdn. apply Forall_app. split; assumption.
      + rewrite Ri. apply forall_skipn. exact Hib.
      + intros i Hi. rewrite E2, E4, Hla in Hi. rewrite E1. unfold win_blit. rewrite Rl, Rdn.
        destruct (Z.leb_spec (ls_strstart (d_ls u)) i) as [Hi1|Hi1].
        * destruct (Z.ltb_spec i (ls_strstart (d_ls u) + have)); [|lia]. cbn [andb]. unfold zlist.
          rewrite nth_app_r by (unfold zlen in Hdn0; lia).
          f_equal. unfold zlen in Hdn0. lia.
        * cbn [andb]. rewrite Hww by lia. rewrite nth_app_l by (unfold zlen in Hdn0; lia). reflexivity.
    - cbn [u' d_strm setD_ls setD_strm]. apply (ckinv_strm _ (snd r)); [| reflexivity | reflexivity].
      rewrite <- Hw. apply read_buf_ckinv; [lia | exact Hdb | rewrite Hw; exact Hck].
    - exact Hch'.
    - apply ts_same_refl.
    - exact E9.
    - exact E10.
    - exact E11. }
  split; [exact HP'|]. split; [rewrite E2, E3; lia|]. split; [rewrite E4; exact Hla|].
  split; [rewrite Ri, Rdn, Rd, <- app_assoc, firstn_skipn; exact Hfed|]. split; [exact Hcfg|].
  split; [exact Hv|]. split; [exact Hsnap|]. split; [rewrite Ra; exact Hao|]. split; [exact Hm | exact Hbv].
Qed.

(** ** 3. The block from the window *)

Lemma tail_emit2 : forall wbits fed u len last,
  m2_open0 wbits u fed -> 0 <= len <= ls_strstart (d_ls u) - ls_blockstart (d_ls u) -> len <= MAX_STORED ->
  (last = 0 \/ last = 1) ->
  (last = 1 -> zs_in (d_strm u) = [] /\ len = ls_strstart (d_ls u) - ls_blockstart (d_ls u)) ->
  (last = 0 -> m2_open0 wbits
     (flush_pending (setD_ts (tr_stored_block (win_take (ls_window (d_ls u)) (ls_blockstart (d_ls u)) len) len last
                                (d_ts u))
                      (setD_ls (setL_blockstart (ls_blockstart (d_ls u) + len) (d_ls u)) u))) fed)
  /\ (last = 1 -> m2_closing0 wbits (setD_status FINISH_STATE
     (flush_pending (setD_ts (tr_stored_block (win_take (ls_window (d_ls u)) (ls_blockstart (d_ls u)) len) len last
                                (d_ts u))
                      (setD_ls (setL_blockstart (ls_blockstart (d_ls u) + len) (d_ls u)) u)))) fed).
Proof.
  intros wbits fed u len last Ho Hlen Hlen2 Hl Hl1. unfold MAX_STORED in Hlen2.
  pose proof Ho as Ho'. apply m2_open0_w_iff in Ho'. destruct Ho' as (hdr & its & slid & Ins & Hw0).
  pose proof (open0_w_wf _ _ _ _ _ _ _ Hw0) as Hwf.
  destruct Hw0 as (Hh & Hst & Hw & Hev & H0 & HC & HT & HD & HP & Hbs & Hla & Hfed & Hcfg & Hv & Hsnap & Hao & Hm & Hbv).
  pose proof (cfg0_level _ Hcfg) as L0.
  destruct (dsv_parts _ _ _ _ _ L0 HD) as (_ & _ & Hwin & Hck & Hch & _).
  pose proof (wi_room _ _ _ _ Hwin) as Hroom. pose proof (wi_done _ _ _ _ Hwin) as Hdn0.
  pose proof (wi_slid _ _ _ _ Hwin) as Hsl.
  rewrite Hla in Hroom, Hdn0. rewrite Z.add_0_r in Hroom, Hdn0.
  set (dat := win_take (ls_window (d_ls u)) (ls_blockstart (d_ls u)) len).
  assert (Ed : dat = firstn (Z.to_nat len) (skipn (Z.to_nat (slid + ls_blockstart (d_ls u))) (zs_done (d_strm u)))).
  { unfold dat. apply (wininv_take (d_cfg u) slid (d_ls u) (d_strm u)); [exact Hwin | lia | lia |]. rewrite Hla. lia. }
  assert (Hzd : zlen dat = len).
  { rewrite Ed. unfold zlen. rewrite length_firstn, length_skipn. unfold zlen in Hdn0. lia. }
  assert (Hok1 : st_blk_ok dat).
  { split; [lia|]. rewrite Ed. apply forall_firstn, forall_skipn. exact (wi_bytes _ _ _ _ Hwin). }
  assert (Hcat1 : firstn (Z.to_nat (slid + ls_blockstart (d_ls u))) (zs_done (d_strm u)) ++ dat
                  = firstn (Z.to_nat (slid + ls_blockstart (d_ls u) + zlen dat)) (zs_done (d_strm u))).
  { rewrite Ed, <- firstn_add_l. f_equal. unfold zlen in Hdn0. rewrite <- Ed, Hzd. lia. }
  set (u7 := setD_ts (tr_stored_block dat len last (d_ts u))
               (setD_ls (setL_blockstart (ls_blockstart (d_ls u) + len) (d_ls u)) u)).
  assert (Etr : tr_stored_block dat len last (d_ts u) = tr_stored_block dat (zlen dat) last (d_ts u))
    by (rewrite Hzd; reflexivity).
  assert (Hwf7 : bw_wf (ts_bw (d_ts u7))) by (unfold u7; cbn [d_ts setD_ts]; apply bw_wf_tr_stored).
  destruct (st_hdr_vb dat len last (d_ts u)) as (Hv7 & Hb7).
  change (bw_valid (ts_bw (tr_stored_block dat len last (d_ts u)))) with (bw_valid (ts_bw (d_ts u7))) in Hv7.
  destruct (flush_pending_frame u7) as (Ls8 & Cf8 & Wr8 & St8 & In8 & Dn8 & Ad8 & Ti8 & _).
  destruct (flush_pending_cat u7 Hv7) as (_ & Hv8).
  pose proof (flush_pending_bwo u7 Hwf7) as Bwo8.
  destruct (ts_same_fp u7) as (Tf8 & Mf8).
  set (u8 := flush_pending u7) in *.
  change (d_ls u7) with (setL_blockstart (ls_blockstart (d_ls u) + len) (d_ls u)) in Ls8.
  change (d_cfg u7) with (d_cfg u) in Cf8. change (d_wrap u7) with (d_wrap u) in Wr8.
  change (d_status u7) with (d_status u) in St8.
  change (d_strm u7) with (d_strm u) in In8, Dn8, Ad8, Ti8.
  assert (Ts8 : ts_same (d_ts u) (d_ts u8) /\ ts_matches (d_ts u8) = ts_matches (d_ts u)).
  { split; [exact (ts_same_trans _ _ _ (ts_same_bw _ _) Tf8) | rewrite Mf8; reflexivity]. }
  split.
  - intros El0. subst last.
    assert (HC8 : EvChainI (its ++ [SStoredD dat]) (mkBW hdr 0 0) [] (ts_bw (d_ts u8)) (zs_out (d_strm u8))).
    { apply (EvChainI_post _ _ _ (ts_bw (d_ts u7)) (zs_out (d_strm u7))); [|exact Bwo8].
      unfold u7. cbn [d_ts d_strm setD_ts setD_ls]. rewrite Etr.
      exact (chain_storedD its (mkBW hdr 0 0) [] u dat (proj1 Hok1) (proj2 Hok1) HC). }
    assert (L8 : dg_level (d_cfg u8) = 0) by (rewrite Cf8; exact L0).
    exists hdr, (its ++ [SStoredD dat]), slid, Ins.
    split; [exact Hh|]. split; [rewrite St8; exact Hst|]. split; [rewrite Wr8; exact Hw|].
    split; [rewrite item_evs_app, Cf8, Dn8; cbn [item_evs]; rewrite app_nil_r; exact Hev|].
    split; [rewrite item_evs_app; cbn [item_evs]; rewrite app_nil_r; exact H0|].
    split; [exact HC8|].
    split; [rewrite Ls8, Dn8; cbn [ls_blockstart setL_blockstart];
            replace (slid + (ls_blockstart (d_ls u) + len)) with (slid + ls_blockstart (d_ls u) + zlen dat) by lia;
            apply ittile_storedD; [exact HT | lia | exact Hcat1]|].
    split.
    { rewrite Cf8. apply (dsv_rebuild (d_cfg u) (m1_wrap wbits) slid Ins slid Ins u u8 L0 HD Cf8).
      - rewrite Wr8. exact Hw.
      - rewrite Ls8. apply wininv_bs. exact (wininv_strm _ _ _ _ _ Hwin Dn8 Ti8 In8).
      - exact (ckinv_strm _ _ _ Hck Ad8 Dn8).
      - rewrite (l0v_ls u8 L8), Ls8, Cf8, (proj2 Ts8). rewrite (l0v_ls u L0) in Hch.
        replace (ls_strstart (setL_blockstart (ls_blockstart (d_ls u) + len) (d_ls u))) with (ls_strstart (d_ls u))
          by reflexivity.
        rewrite setL_blockstart_blockstart. exact Hch.
      - exact (proj1 Ts8).
      - rewrite Ls8. reflexivity.
      - rewrite Ls8. reflexivity.
      - rewrite Ls8. reflexivity. }
    split; [unfold pend_ok in *; rewrite Ls8; exact HP|].
    split; [rewrite Ls8; cbn [ls_blockstart ls_strstart setL_blockstart]; lia|].
    split; [rewrite Ls8; exact Hla|].
    split; [rewrite Dn8, In8; exact Hfed|]. split; [rewrite Cf8; exact Hcfg|].
    split; [exact (bwo_eq_wf _ _ _ _ Bwo8 Hwf7)|].
    split; [exact (dfsnap_same _ _ Hsnap (proj1 Ts8))|].
    split; [exact (flush_pending_avo_nonneg u7 Hao)|]. split; [rewrite (proj2 Ts8); exact Hm | left; rewrite Hv8; lia].
  - intros El1. destruct (Hl1 El1) as [Hin0 Hlf]. subst last.
    assert (Hdone : zs_done (d_strm u) = fed) by (rewrite <- Hfed, Hin0, app_nil_r; reflexivity).
    exists hdr, its, dat, (ts_bw (d_ts u)), (zs_out (d_strm u)).
    cbn [d_status d_wrap d_ls d_strm d_ts d_cfg setD_status].
    split; [exact Hh|]. split; [reflexivity|]. split; [rewrite Wr8; exact Hw|].
    split; [rewrite Ls8; exact Hla|]. split; [rewrite In8; exact Hin0|]. split; [rewrite Dn8; exact Hdone|].
    split; [rewrite Ti8, (wi_totin _ _ _ _ Hwin), Hdone; reflexivity|].
    split; [exact (ckinv_strm _ _ _ Hck Ad8 Dn8)|].
    split; [rewrite Cf8, <- Hdone; exact Hev|]. split; [exact H0|]. split; [exact HC|]. split; [exact Hok1|].
    split.
    { apply (bwo_eq_trans _ _ (ts_bw (d_ts u7)) (zs_out (d_strm u7))); [|exact Bwo8].
      unfold u7. cbn [d_ts d_strm setD_ts setD_ls]. rewrite Etr, <- bw_storedF_tr. apply bwo_eq_refl. }
    split.
    { rewrite <- Hdone. replace (zlen (zs_done (d_strm u))) with (slid + ls_blockstart (d_ls u) + zlen dat)
        by (rewrite Hzd; lia).
      apply ittile_storedD; [exact HT | lia | exact Hcat1]. }
    split; [exact Hv8|]. rewrite <- Hdone; exact (wi_bytes _ _ _ _ Hwin).
Qed.

(** ** 4. The tail after the slide decision: the read, the high-water mark, the block *)

(* D3 (b) (g-residue): at the state's own geometry [g] (was 32768 / 65536) *)
Lemma tail_rest2 : forall wbits fed flush s4 g haveb bst t',
  m2_open0 wbits s4 fed -> d_cfg s4 = g -> haveb = ls_windowsize (d_ls s4) - ls_strstart (d_ls s4) ->
  (let have := zmin haveb (zlen (zs_in (d_strm s4))) in
   let s5 := if Z.eqb have 0 then s4
             else let r2 := read_buf (d_wrap s4) have (d_strm s4) in
                  let dat := fst r2 in
                  let l7 := setL_window (win_blit dat (ls_strstart (d_ls s4)) (ls_window (d_ls s4))) (d_ls s4) in
                  let l8 := setL_insert (ls_insert l7 + zmin have (dg_w_size g - ls_insert l7))
                              (setL_strstart (ls_strstart l7 + have) l7) in
                  setD_ls l8 (setD_strm (snd r2) s4) in
   let s6 := if Z.ltb (ls_highwater (d_ls s5)) (ls_strstart (d_ls s5))
             then setD_ls (setL_highwater (ls_strstart (d_ls s5)) (d_ls s5)) s5 else s5 in
   let have2a := Z.shiftr (bw_valid (ts_bw (d_ts s6)) + 42) 3 in
   let have2 := zmin (dg_pending_buf_size g - have2a) MAX_STORED in
   let mb2 := zmin have2 (dg_w_size g) in
   let left := ls_strstart (d_ls s6) - ls_blockstart (d_ls s6) in
   if (Z.leb mb2 left)
      || ((negb (Z.eqb left 0) || Z.eqb flush Z_FINISH)
          && negb (Z.eqb flush Z_NO_FLUSH)
          && (Z.eqb (zlen (zs_in (d_strm s6))) 0)
          && (Z.leb left have2))
   then
     let len := zmin left have2 in
     let last := if (Z.eqb flush Z_FINISH) && (Z.eqb (zlen (zs_in (d_strm s6))) 0) && (Z.eqb len left) then 1 else 0 in
     let dat := win_take (ls_window (d_ls s6)) (ls_blockstart (d_ls s6)) len in
     let s7 := setD_ts (tr_stored_block dat len last (d_ts s6))
                 (setD_ls (setL_blockstart (ls_blockstart (d_ls s6) + len) (d_ls s6)) s6) in
     let s8 := flush_pending s7 in
     (if Z.eqb last 0 then NeedMore else FinishStarted, s8)
   else (NeedMore, s6)) = (bst, t') ->
  (bst = NeedMore /\ m2_open0 wbits t' fed)
  \/ (bst = FinishStarted /\ flush = Z_FINISH /\ m2_closing0 wbits (setD_status FINISH_STATE t') fed).
Proof.
  intros wbits fed flush s4 g haveb bst t' Ho4 Hg4 Hhb E. subst g. cbv zeta in E.
  pose proof Ho4 as Ho4'.
  destruct Ho4' as (hdr & its & slid & Ins & _ & _ & _ & _ & _ & _ & _ & HD & _ & Hbs & Hla & _ & Hcfg & _).
  destruct (dsv_parts _ _ _ _ _ (cfg0_level _ Hcfg) HD) as (_ & _ & Hwin & _).
  pose proof (wi_room _ _ _ _ Hwin) as Hroom. rewrite Hla, Z.add_0_r in Hroom.
  set (have := zmin haveb (zlen (zs_in (d_strm s4)))) in E.
  assert (Hhv : 0 <= have <= ls_windowsize (d_ls s4) - ls_strstart (d_ls s4) /\ have <= zlen (zs_in (d_strm s4))).
  { unfold have. rewrite zmin_min. pose proof (zlen_nonneg0 (zs_in (d_strm s4))). lia. }
  match type of E with context [ls_strstart (d_ls ?X) - ls_blockstart (d_ls ?X)] => set (s6 := X) in E end.
  assert (H6 : m2_open0 wbits s6 fed).
  { unfold s6. apply open0_highwater.
    destruct (Z.eqb_spec have 0) as [E0|E0].
    - exact Ho4.
    - apply tail_read_open2; [exact Ho4 | lia | lia | lia]. }
  clearbody s6.
  pose proof H6 as H6'.
  destruct H6' as (hdr6 & its6 & slid6 & Ins6 & _ & _ & _ & _ & _ & _ & _ & HD6 & _ & Hbs6 & _ & _ & Hcfg6 & Hv6 & _).
  pose proof (wf_range _ Hv6) as Hvr6.
  set (have2a := Z.shiftr (bw_valid (ts_bw (d_ts s6)) + 42) 3) in E.
  assert (Hh2a : 5 <= have2a <= 7).
  { unfold have2a. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  set (have2 := zmin (dg_pending_buf_size (d_cfg s4) - have2a) MAX_STORED) in E.
  assert (Hh2 : 0 <= have2 <= 65535)
    by (pose proof (cfg0_pbs _ Hcfg) as Hp; unfold have2, MAX_STORED; rewrite zmin_min; lia).
  set (left := ls_strstart (d_ls s6) - ls_blockstart (d_ls s6)) in E.
  match type of E with context [if ?c then _ else (NeedMore, s6)] => destruct c eqn:Ec end.
  2:{ injection E as <- <-. left. split; [reflexivity | exact H6]. }
  set (len := zmin left have2) in E.
  set (last := if (flush =? Z_FINISH) && (zlen (zs_in (d_strm s6)) =? 0) && (len =? left) then 1 else 0) in E.
  assert (Hlast : last = 0 \/ last = 1)
    by (unfold last; destruct ((flush =? Z_FINISH) && (zlen (zs_in (d_strm s6)) =? 0) && (len =? left));
        [right | left]; reflexivity).
  assert (Hlen : 0 <= len <= left /\ len <= MAX_STORED)
    by (unfold len, MAX_STORED; rewrite zmin_min; unfold left; lia).
  destruct (tail_emit2 wbits fed s6 len last H6 ltac:(unfold left in Hlen; lia) ltac:(lia) Hlast) as [T0 T1].
  { intros El1. unfold last in El1.
    destruct ((flush =? Z_FINISH) && (zlen (zs_in (d_strm s6)) =? 0) && (len =? left)) eqn:Ec2; [|discriminate El1].
    apply andb_prop in Ec2. destruct Ec2 as [Ec2 Ec3]. apply andb_prop in Ec2. destruct Ec2 as [_ Ec2].
    apply Z.eqb_eq in Ec2, Ec3. split; [apply zlen_nil0; exact Ec2 | unfold left in Ec3; exact Ec3]. }
  destruct Hlast as [El | El]; rewrite El in E; cbn [Z.eqb] in E; injection E as <- <-.
  - left. split; [reflexivity|]. rewrite <- El. exact (T0 El).
  - right. split; [reflexivity|]. split.
    + unfold last in El. destruct (Z.eqb_spec flush Z_FINISH) as [Ef|Ef]; [exact Ef|].
      cbn [andb] in El. discriminate El.
    + rewrite <- El. exact (T1 El).
Qed.

(** ** 5. The whole tail *)

Theorem dst_tail_l2 : forall wbits fed flush g t bst t',
  m2_flush flush -> d_cfg t = g ->
  m2_open0 wbits t fed -> bw_out (ts_bw (d_ts t)) = [] ->
  dst_tail flush g t = (bst, t') ->
  (bst = NeedMore /\ m2_open0 wbits t' fed)
  \/ (bst = BlockDone /\ m2_open0 wbits t' fed /\ m2_marker_flush flush
      /\ zs_in (d_strm t') = [] /\ ls_strstart (d_ls t') = ls_blockstart (d_ls t'))
  \/ (bst = FinishStarted /\ flush = Z_FINISH /\ m2_closing0 wbits (setD_status FINISH_STATE t') fed).
Proof.
  (* D3 (b) (g-residue): at any level-0 geometry (was w_size 32768, pending_buf_size 65536) *)
  intros wbits fed flush g t bst t' Hfl Hg Ho Hq E. subst g.
  unfold dst_tail in E. cbv zeta in E.
  destruct (negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) && (zlen (zs_in (d_strm t)) =? 0)
            && (ls_strstart (d_ls t) =? ls_blockstart (d_ls t))) eqn:Ebd.
  { injection E as <- <-. right; left. split; [reflexivity|]. split; [exact Ho|].
    apply andb_prop in Ebd. destruct Ebd as [Ebd Ess]. apply andb_prop in Ebd. destruct Ebd as [Ebd Ein].
    apply andb_prop in Ebd. destruct Ebd as [Enf Enn].
    apply negb_true_iff, Z.eqb_neq in Enf, Enn. apply Z.eqb_eq in Ein, Ess.
    split; [|split; [apply zlen_nil0; exact Ein | exact Ess]].
    unfold m2_marker_flush. unfold m2_flush in Hfl. lia. }
  cbv iota in E.
  match type of E with context [if (?a <? ?b) && (dg_w_size (d_cfg t) <=? ?c) then _ else _] =>
    destruct ((a <? b) && (dg_w_size (d_cfg t) <=? c)) eqn:Esl end.
  - (* the slide *)
    apply andb_prop in Esl. destruct Esl as [_ Esl]. apply Z.leb_le in Esl.
    cbv zeta in E. cbn [fst snd andb] in E.
    match type of E with context [read_buf (d_wrap ?S4) _ (d_strm ?S4)] =>
      refine ((fun R => match R with or_introl A => or_introl A | or_intror B => or_intror (or_intror B) end)
                (tail_rest2 wbits fed flush S4 (d_cfg t) _ bst t' _ _ _ E)) end.
    + exact (tail_slide_open2 wbits t fed Ho Esl).
    + reflexivity.
    + cbn [d_ls setD_ts setD_ls].
      destruct (ls_strstart (d_ls t) - dg_w_size (d_cfg t) <? _); cbn [ls_windowsize ls_strstart setL_insert
        setL_strstart setL_blockstart setL_window]; lia.
  - (* no slide *)
    cbv zeta in E. cbn [fst snd andb] in E. cbv iota in E.
    match type of E with context [read_buf (d_wrap ?S4) _ (d_strm ?S4)] =>
      refine ((fun R => match R with or_introl A => or_introl A | or_intror B => or_intror (or_intror B) end)
                (tail_rest2 wbits fed flush S4 (d_cfg t) _ bst t' _ _ _ E)) end.
    + destruct Ho as (h & i & s & I & H). exists h, i, s, I. exact H.
    + reflexivity.
    + reflexivity.
Qed.
