(** * J2M2.M2L0Trip — [dst_step_l2]: one trip of deflate_stored's copy loop at level 0 keeps [dl2_inv], or writes the
      final block; at ANY flush, from a writer holding up to 7 bits (pc-inflate,           , J2-M2 level 0)

    The proof is M1 level 0's [dst_step_l0] (J2M1.M1L0Trip) with the output read on M2's item chain: the trip's
    header is [st_hdr_len]'s [(v + 42) >> 3] bytes, and the patched header plus the block's bytes is
    [tr_stored_block] of the block ([st_patch_bridge]), so a non-final trip appends [SStoredD dat]. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require ZReproL0 G3Stored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Frame M1Trail M1Init M1L0Session
  M1L0Dec M1L0Frame M1L0Step M1L0Trip.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2L0Session M2L0View M2L0Step.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma patch_len4_len : forall len (pd : list Z), (4 <= length pd)%nat -> length (patch_len4 len pd) = length pd.
Proof.
  intros len pd H. unfold patch_len4. rewrite length_app, length_firstn. cbn [length]. lia.
Qed.

Lemma bw_eta0 : forall b, bw_out b = [] -> bw_buf b = 0 -> bw_valid b = 0 -> b = mkBW [] 0 0.
Proof. intros [o bf v] Ho Hb Hv. cbn in *. subst. reflexivity. Qed.

Lemma ts_same_fp : forall s, ts_same (d_ts s) (d_ts (flush_pending s)) /\ ts_matches (d_ts (flush_pending s)) = ts_matches (d_ts s).
Proof.
  intros s. unfold flush_pending, tr_flush_bits. cbv zeta.
  destruct (Z.eqb _ 0); cbn [d_ts setD_ts setD_strm]; split; try reflexivity; repeat split.
Qed.

Lemma ch_next : forall X hdr t t' P dat, st_blk_ok dat ->
  EvChainI X (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t)) ->
  P ++ dat = bw_out (ts_bw (tr_stored_block dat (zlen dat) 0 (d_ts t))) ->
  ts_bw (d_ts t') = mkBW [] 0 0 -> zs_out (d_strm t') = zs_out (d_strm t) ++ P ++ dat ->
  EvChainI (X ++ [SStoredD dat]) (mkBW hdr 0 0) [] (ts_bw (d_ts t')) (zs_out (d_strm t')).
Proof.
  intros X hdr t t' P dat Hok Hc EP Eb Eo. rewrite Eb, Eo, EP. exact (chain_snoc_blk X hdr (d_ts t) _ dat Hok Hc).
Qed.

Lemma ch_fin : forall X hdr t t' P dat,
  EvChainI X (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t)) ->
  P ++ dat = bw_out (ts_bw (tr_stored_block dat (zlen dat) 1 (d_ts t))) ->
  ts_bw (d_ts t') = mkBW [] 0 0 -> zs_out (d_strm t') = zs_out (d_strm t) ++ P ++ dat ->
  exists b0 o0, EvChainI X (mkBW hdr 0 0) [] b0 o0
    /\ bwo_eq (bw_storedF dat b0) o0 (ts_bw (d_ts t')) (zs_out (d_strm t')).
Proof.
  intros X hdr t t' P dat Hc EP Eb Eo. exists (ts_bw (d_ts t)), (zs_out (d_strm t)).
  split; [exact Hc|]. rewrite Eb, Eo, EP. apply chain_fin_blk.
Qed.

(* D3 (b) (g-residue): at any min_block [mb] > 0 (was 32768) *)
Theorem dst_step_l2 : forall wbits fed st0 t0 hdr its0 p0 slid blks flush mb t brk last t',
  0 < mb -> dl2_inv wbits fed st0 t0 hdr its0 p0 slid blks t ->
  dst_step flush mb t = (brk, last, t') ->
  (brk = true /\ last = 0 /\ t' = t)
  \/ (brk = false /\ last = 0 /\ exists dat, dl2_inv wbits fed st0 t0 hdr its0 p0 slid (blks ++ [dat]) t')
  \/ (brk = false /\ last = 1 /\ flush = Z_FINISH /\ bw_out (ts_bw (d_ts t')) = []
      /\ exists dat, dl2_fin wbits fed st0 t0 hdr its0 p0 blks dat t').
Proof.
  intros wbits fed st0 t0 hdr its0 p0 slid blks flush mb t brk last t' Hmb Hi E.
  pose proof Hi as [Hh Hst Hwr Hcfg Hch Hq Hv Hok Hwin Hcp Hp0 Hbs Hla Htin Hdb Hib Hck Hfed Hao Hls Hts Hmt Hcf].
  destruct Hcp as (copied & Hdn & Hcat & Hcpd).
  pose proof (wi_room _ _ _ _ Hwin) as Hroom. pose proof (wi_done _ _ _ _ Hwin) as Hdn0.
  pose proof (wi_slid _ _ _ _ Hwin) as Hslid. pose proof (wi_ss _ _ _ _ Hwin) as Hss.
  rewrite Hla in Hroom, Hdn0. rewrite Z.add_0_r in Hroom, Hdn0.
  unfold dst_step in E. cbv zeta in E.
  set (have0 := Z.shiftr (bw_valid (ts_bw (d_ts t)) + 42) 3) in E.
  pose proof (wf_range _ Hv) as Hvr.
  assert (Hh56 : 5 <= have0 <= 7)
    by (unfold have0; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  destruct (Z.ltb_spec (zs_availout (d_strm t)) have0) as [Hlt|Hge].
  { injection E as <- <- <-. left. split; [reflexivity|]. split; reflexivity. }
  cbv iota in E. rewrite !zmin_min in E.
  set (left0 := ls_strstart (d_ls t) - ls_blockstart (d_ls t)) in E.
  set (avail := zlen (zs_in (d_strm t))) in E.
  set (len0 := Z.min MAX_STORED (Z.min (left0 + avail) (zs_availout (d_strm t) - have0))) in E.
  assert (Hav0 : 0 <= avail) by (unfold avail, zlen; lia).
  assert (Hl0 : 0 <= left0) by (unfold left0; lia).
  assert (Hlen0 : 0 <= len0 <= 65535) by (unfold len0, MAX_STORED; lia).
  assert (Hlen0' : len0 <= left0 + avail /\ len0 <= zs_availout (d_strm t) - have0) by (unfold len0; lia).
  match type of E with context [if ?c then (true, 0, t) else _] => destruct c eqn:Ebr end.
  { injection E as <- <- <-. left. split; [reflexivity|]. split; reflexivity. }
  (* not a break: an empty block only at Z_FINISH with nothing left *)
  assert (Hnb : len0 = 0 -> flush = Z_FINISH /\ left0 + avail = 0).
  { intros E0. rewrite E0 in Ebr. rewrite (proj2 (Z.ltb_lt 0 mb) Hmb) in Ebr. cbn [andb] in Ebr.
    apply orb_false_iff in Ebr. destruct Ebr as [Ebr1 Ebr3]. apply orb_false_iff in Ebr1. destruct Ebr1 as [Ebr1 _].
    change (0 =? 0) with true in Ebr1. cbn [andb] in Ebr1.
    destruct (Z.eqb_spec flush Z_FINISH) as [Ef|Ef]; [|discriminate Ebr1].
    destruct (Z.eqb_spec 0 (left0 + avail)) as [Ea|Ea]; [|discriminate Ebr3].
    split; [exact Ef | lia]. }
  clear Ebr.
  set (last0 := if (flush =? Z_FINISH) && (len0 =? left0 + avail) then 1 else 0) in E.
  assert (Hlast : last0 = 0 \/ last0 = 1)
    by (unfold last0; destruct ((flush =? Z_FINISH) && (len0 =? left0 + avail)); [right | left]; reflexivity).
  (* the header: have0 bytes through the writer, all drained (avail_out >= have0) *)
  pose proof (st_hdr_len last0 (d_ts t) Hq Hvr) as Hhl. fold have0 in Hhl.
  destruct (st_hdr_vb [] 0 last0 (d_ts t)) as (Vh & Bh).
  set (P := patch_len4 len0 (bw_out (ts_bw (tr_stored_block [] 0 last0 (d_ts t))))) in E.
  assert (HPl : zlen P = have0).
  { unfold P, zlen. rewrite patch_len4_len; [unfold zlen in Hhl; exact Hhl|]. unfold zlen in Hhl. lia. }
  set (ts2 := set_bw {| bw_out := P;
                        bw_buf := bw_buf (ts_bw (tr_stored_block [] 0 last0 (d_ts t)));
                        bw_valid := bw_valid (ts_bw (tr_stored_block [] 0 last0 (d_ts t))) |}
                      (tr_stored_block [] 0 last0 (d_ts t))) in E.
  assert (Ets2 : ts_bw ts2 = mkBW P 0 0).
  { unfold ts2. cbn [ts_bw set_bw]. rewrite Vh, Bh. reflexivity. }
  assert (Hts2 : ts_same (d_ts t) ts2 /\ ts_matches ts2 = ts_matches (d_ts t)).
  { unfold ts2. split; [|reflexivity].
    apply (ts_same_trans _ (tr_stored_block [] 0 last0 (d_ts t))); [apply ts_same_bw | apply ts_same_bw]. }
  set (u1 := setD_ts ts2 t) in E.
  assert (Hv1 : bw_valid (ts_bw (d_ts u1)) = 0) by (unfold u1; cbn [d_ts setD_ts]; rewrite Ets2; reflexivity).
  assert (Hz5 : zlen (bw_out (ts_bw (d_ts u1))) <= zs_availout (d_strm u1)).
  { unfold u1. cbn [d_ts d_strm setD_ts]. rewrite Ets2. cbn [bw_out]. lia. }
  destruct (fp_all u1 Hv1 Hz5) as (O1 & Q1 & A1).
  destruct (flush_pending_frame u1) as (Ls1 & Cf1 & Wr1 & St1 & In1 & Dn1 & Ad1 & Ti1 & _).
  destruct (flush_pending_cat u1 Hv1) as (_ & V1).
  pose proof (fp_bw0 u1 Hv1) as B1.
  destruct (ts_same_fp u1) as (Tf1 & Mf1).
  set (s1 := flush_pending u1) in E, O1, Q1, A1, Ls1, Cf1, Wr1, St1, In1, Dn1, Ad1, Ti1, V1, B1, Tf1, Mf1.
  change (d_ls u1) with (d_ls t) in Ls1. change (d_cfg u1) with (d_cfg t) in Cf1.
  change (d_wrap u1) with (d_wrap t) in Wr1. change (d_status u1) with (d_status t) in St1.
  change (d_strm u1) with (d_strm t) in O1, A1, In1, Dn1, Ad1, Ti1.
  change (d_ts u1) with ts2 in O1, A1, V1, B1, Tf1, Mf1. rewrite Ets2 in O1, A1, B1. cbn [bw_out bw_buf] in O1, A1, B1.
  rewrite HPl in A1.
  assert (Ebw1 : ts_bw (d_ts s1) = mkBW [] 0 0) by (apply bw_eta0; assumption).
  assert (Ts1 : ts_same (d_ts t0) (d_ts s1)) by exact (ts_same_trans _ _ _ Hts (ts_same_trans _ _ _ (proj1 Hts2) Tf1)).
  assert (Mt1 : ts_matches (d_ts s1) = ts_matches (d_ts t0)) by (rewrite Mf1, (proj2 Hts2); exact Hmt).
  assert (EPg : forall dat, st_blk_ok dat -> zlen dat = len0 ->
            P ++ dat = bw_out (ts_bw (tr_stored_block dat (zlen dat) last0 (d_ts t)))).
  { intros dat Hd Hz. unfold P. rewrite <- Hz. apply st_patch_bridge. exact Hd. }
  (* what the block holds: the window's pending part, then input *)
  set (left := Z.min left0 len0) in E.
  destruct (Z.eqb_spec left0 0) as [EL0|EL0].
  - (* no pending window bytes: the whole block is input *)
    cbv iota in E. rewrite Wr1 in E.
    destruct (Z.eqb_spec len0 0) as [EN0|EN0].
    + (* the empty final block: Z_FINISH with nothing left *)
      cbv iota in E. injection E as <- <- <-.
      destruct (Hnb EN0) as (Ef & Hla0).
      assert (Ea0 : avail = 0) by lia.
      assert (El1 : last0 = 1) by (unfold last0; rewrite Ef, EN0, EL0, Ea0; reflexivity).
      assert (Hok0 : st_blk_ok []) by (split; [change (zlen (@nil Z)) with 0; lia | constructor]).
      right; right. split; [reflexivity|]. split; [exact El1|]. split; [exact Ef|].
        split; [first [exact Q1 | (rewrite Ts2; exact Q1) | (cbn [d_ts setD_strm]; exact Q1)
                      | (cbn [d_ts setD_strm]; rewrite Ts2; exact Q1) | (cbn [d_ts setD_strm setD_ls setD_ts]; exact Q1)]|].
      exists []. constructor.
      * exact Hh.
      * rewrite St1. exact Hst.
      * rewrite Wr1. exact Hwr.
      * rewrite Cf1. exact Hcfg.
      * apply (ch_fin _ hdr t s1 P []); [exact Hch | | exact Ebw1 | rewrite O1, app_nil_r; reflexivity].
        rewrite <- El1. apply EPg; [exact Hok0 | change (zlen (@nil Z)) with 0; lia].
      * exact V1.
      * apply Forall_app. split; [exact Hok|]. constructor; [exact Hok0 | constructor].
      * (* everything fed is in the blocks *)
        assert (Hin0 : zs_in (d_strm t) = []) by (apply zlen_nil0; exact Ea0).
        rewrite app_nil_r, Hcat, <- Hfed, Hin0, app_nil_r, Hdn.
        destruct Hcpd as [-> | Hbs'].
        -- rewrite !app_nil_r. unfold left0 in EL0. rewrite firstn_all2; [reflexivity|].
           unfold zlen in Hdn0. lia.
        -- rewrite Hbs'. f_equal. rewrite firstn_all2; [reflexivity|]. unfold zlen in Hdn0. lia.
      * rewrite Ls1. exact Hla.
      * rewrite In1. apply zlen_nil0. exact Ea0.
      * rewrite Dn1. rewrite <- Hfed. assert (Hin0 : zs_in (d_strm t) = []) by (apply zlen_nil0; exact Ea0).
        rewrite Hin0, app_nil_r. reflexivity.
      * rewrite Ti1, Htin, <- Hfed. assert (Hin0 : zs_in (d_strm t) = []) by (apply zlen_nil0; exact Ea0).
        rewrite Hin0, app_nil_r. reflexivity.
      * exact (ckinv_strm _ _ _ Hck Ad1 Dn1).
      * rewrite Cf1. exact Hcf.
    + (* input bytes: copied grows *)
      assert (Hin_le : len0 <= zlen (zs_in (d_strm s1))) by (rewrite In1; unfold avail in Hlen0'; lia).
      assert (Hib1 : Forall (fun b => 0 <= b < 256) (zs_in (d_strm s1))) by (rewrite In1; exact Hib).
      destruct (in_part s1 len0 ltac:(lia) Hin_le Hib1) as (Rd & Rl & Ri & Rdn & Rt & Ro & Ra).
      rewrite ?Wr1 in Rd, Rl, Ri, Rdn, Rt, Ro, Ra.
      set (r := read_buf (d_wrap t) len0 (d_strm s1)) in E, Rd, Rl, Ri, Rdn, Rt, Ro, Ra.
      assert (Ebs : ls_blockstart (d_ls t) = ls_strstart (d_ls t)) by (unfold left0 in EL0; lia).
      cbv iota in E. injection E as <- <- <-.
      assert (Hdat : st_blk_ok (fst r)).
      { split; [rewrite Rl; lia|]. rewrite Rd. apply forall_firstn. rewrite In1. exact Hib. }
      assert (Eo' : zs_out (d_strm (setD_strm (setZ_out (zs_out (snd r) ++ fst r)
                      (setZ_availout (zs_availout (snd r) - len0) (setZ_totalout (zs_totalout (snd r) + len0) (snd r))))
                      s1)) = zs_out (d_strm t) ++ P ++ fst r).
      { cbn [d_strm setD_strm zs_out setZ_out]. rewrite Ro, O1, <- app_assoc. reflexivity. }
      destruct ((flush =? Z_FINISH) && (len0 =? left0 + avail)) eqn:Ec.
      2:{ (* a non-final block *)
        assert (El0 : last0 = 0) by (unfold last0; rewrite ?Ec; reflexivity).
        right; left. split; [reflexivity|]. split; [exact El0|]. exists (fst r). constructor.
        -- exact Hh.
        -- cbn [d_status setD_strm]. rewrite St1. exact Hst.
        -- cbn [d_wrap setD_strm]. rewrite Wr1. exact Hwr.
        -- cbn [d_cfg setD_strm]. rewrite Cf1. exact Hcfg.
        -- rewrite map_app, app_assoc. apply (ch_next _ hdr t _ P); [exact Hdat | exact Hch | | exact Ebw1 | exact Eo'].
           rewrite <- El0. apply EPg; [exact Hdat | exact Rl].
        -- cbn [d_ts setD_strm]. exact Q1.
        -- cbn [d_ts setD_strm]. rewrite Ebw1. apply bw_wf_hdr.
        -- apply Forall_app. split; [exact Hok | constructor; [exact Hdat | constructor]].
        -- cbn [d_cfg d_ls setD_strm]. rewrite Cf1, Ls1. exact Hwin.
        -- exists (copied ++ fst r).
           cbn [d_strm d_ls setD_strm zs_done setZ_out setZ_availout setZ_totalout].
           split; [rewrite Rdn, Dn1, Hdn, app_assoc; reflexivity|].
           split; [rewrite Ls1, concat_app, app_assoc, Hcat; cbn [concat]; rewrite app_nil_r, <- app_assoc;
                   reflexivity|].
           right. rewrite Ls1. exact Ebs.
        -- cbn [d_ls setD_strm]. rewrite Ls1. exact Hp0.
        -- cbn [d_ls setD_strm]. rewrite Ls1. exact Hbs.
        -- cbn [d_ls setD_strm]. rewrite Ls1. exact Hla.
        -- cbn [d_strm setD_strm zs_totalin zs_done setZ_out setZ_availout setZ_totalout].
           rewrite Rt, Rdn, Ti1, Dn1, Htin, zlen_app0, Rl. reflexivity.
        -- cbn [d_strm setD_strm zs_done setZ_out setZ_availout setZ_totalout].
           rewrite Rdn, Dn1. apply Forall_app. split; [exact Hdb | exact (proj2 Hdat)].
        -- cbn [d_strm setD_strm zs_in setZ_out setZ_availout setZ_totalout].
           rewrite Ri, In1. apply forall_skipn. exact Hib.
        -- apply (ckinv_strm _ (snd r)); [| reflexivity | reflexivity].
           rewrite <- Hwr.
           apply read_buf_ckinv; [lia | rewrite Dn1; exact Hdb | rewrite Hwr; exact (ckinv_strm _ _ _ Hck Ad1 Dn1)].
        -- cbn [d_strm setD_strm zs_in zs_done setZ_out setZ_availout setZ_totalout].
           rewrite Ri, Rdn, Rd, In1, Dn1, <- app_assoc, firstn_skipn. exact Hfed.
        -- cbn [d_strm setD_strm zs_availout setZ_out setZ_availout setZ_totalout]. rewrite Ra, A1. lia.
        -- cbn [d_ls setD_strm]. rewrite Ls1. exact Hls.
        -- cbn [d_ts setD_strm]. exact Ts1.
        -- cbn [d_ts setD_strm]. exact Mt1.
        -- cbn [d_cfg setD_strm]. rewrite Cf1. exact Hcf. }
      { (* the final block: everything *)
        assert (El1 : last0 = 1) by (unfold last0; rewrite ?Ec; reflexivity).
        apply andb_prop in Ec. destruct Ec as [Ef Hnb']. apply Z.eqb_eq in Ef, Hnb'.
        right; right. split; [reflexivity|]. split; [exact El1|]. split; [exact Ef|].
        split; [first [exact Q1 | (rewrite Ts2; exact Q1) | (cbn [d_ts setD_strm]; exact Q1)
                      | (cbn [d_ts setD_strm]; rewrite Ts2; exact Q1) | (cbn [d_ts setD_strm setD_ls setD_ts]; exact Q1)]|].
        exists (fst r).
        assert (Hall : Z.to_nat len0 = length (zs_in (d_strm t))) by (unfold avail, zlen in Hnb'; lia).
        assert (Ein' : zs_in (snd r) = []) by (rewrite Ri, In1, Hall; apply skipn_all).
        assert (Ed' : fst r = zs_in (d_strm t)) by (rewrite Rd, In1, Hall; apply firstn_all).
        constructor.
        -- exact Hh.
        -- cbn [d_status setD_strm]. rewrite St1. exact Hst.
        -- cbn [d_wrap setD_strm]. rewrite Wr1. exact Hwr.
        -- cbn [d_cfg setD_strm]. rewrite Cf1. exact Hcfg.
        -- apply (ch_fin _ hdr t _ P); [exact Hch | | exact Ebw1 | exact Eo'].
           rewrite <- El1. apply EPg; [exact Hdat | exact Rl].
        -- cbn [d_ts setD_strm]. exact V1.
        -- apply Forall_app. split; [exact Hok | constructor; [exact Hdat | constructor]].
        -- rewrite app_assoc, Hcat, Ed'. destruct Hcpd as [-> | _].
           ++ rewrite app_nil_r. rewrite firstn_all2 by (unfold zlen in Hdn0; lia).
              rewrite app_nil_r in Hdn. rewrite <- Hdn. exact Hfed.
           ++ rewrite Ebs, firstn_all2 by (unfold zlen in Hdn0; lia). rewrite <- Hdn. exact Hfed.
        -- cbn [d_ls setD_strm]. rewrite Ls1. exact Hla.
        -- cbn [d_strm setD_strm zs_in setZ_out setZ_availout setZ_totalout]. exact Ein'.
        -- cbn [d_strm setD_strm zs_done setZ_out setZ_availout setZ_totalout].
           rewrite Rdn, Dn1, Ed'. exact Hfed.
        -- cbn [d_strm setD_strm zs_totalin setZ_out setZ_availout setZ_totalout].
           rewrite Rt, Ti1, Htin, <- Hfed, zlen_app0. unfold avail in Hnb'. lia.
        -- apply (ckinv_strm _ (snd r)); [| reflexivity | reflexivity].
           rewrite <- Hwr.
           apply read_buf_ckinv; [lia | rewrite Dn1; exact Hdb | rewrite Hwr; exact (ckinv_strm _ _ _ Hck Ad1 Dn1)].
        -- cbn [d_cfg setD_strm]. rewrite Cf1. exact Hcf. }
  - (* pending window bytes first: the loop has copied nothing yet *)
    assert (Hcp0 : copied = []) by (destruct Hcpd as [E0|E0]; [exact E0 | unfold left0 in EL0; lia]).
    subst copied. rewrite app_nil_r in Hdn, Hcat.
    cbv iota in E. rewrite Ls1 in E.
    assert (Hleft : 0 <= left <= left0 /\ left <= len0) by (unfold left; lia).
    set (datw := win_take (ls_window (d_ls t)) (ls_blockstart (d_ls t)) left) in E.
    assert (Edw : datw = firstn (Z.to_nat left) (skipn (Z.to_nat (slid + ls_blockstart (d_ls t))) (zs_done st0))).
    { unfold datw. apply (wininv_take (d_cfg t) slid (d_ls t) st0); [exact Hwin | lia | lia |].
      rewrite Hla. unfold left0 in Hleft. lia. }
    assert (Hzw : zlen datw = left).
    { rewrite Edw. unfold zlen. rewrite length_firstn, length_skipn. unfold zlen in Hdn0. lia. }
    assert (Hbw : Forall (fun b => 0 <= b < 256) datw).
    { rewrite Edw. apply forall_firstn, forall_skipn. exact (wi_bytes _ _ _ _ Hwin). }
    assert (Hcatw : firstn (Z.to_nat (slid + ls_blockstart (d_ls t))) (zs_done st0) ++ datw
                    = firstn (Z.to_nat (slid + (ls_blockstart (d_ls t) + left))) (zs_done st0)).
    { rewrite Edw, <- firstn_add_l. f_equal. lia. }
    set (s2 := setD_ls (setL_blockstart (ls_blockstart (d_ls t) + left) (d_ls t))
                 (setD_strm (setZ_out (zs_out (d_strm s1) ++ datw)
                    (setZ_availout (zs_availout (d_strm s1) - left)
                       (setZ_totalout (zs_totalout (d_strm s1) + left) (d_strm s1)))) s1)) in E.
    assert (Ls2 : d_ls s2 = setL_blockstart (ls_blockstart (d_ls t) + left) (d_ls t)) by reflexivity.
    assert (O2 : zs_out (d_strm s2) = zs_out (d_strm t) ++ P ++ datw)
      by (unfold s2; cbn [d_strm setD_ls setD_strm zs_out setZ_out]; rewrite O1, <- app_assoc; reflexivity).
    assert (In2 : zs_in (d_strm s2) = zs_in (d_strm t)) by exact In1.
    assert (Dn2 : zs_done (d_strm s2) = zs_done (d_strm t)) by exact Dn1.
    assert (Ad2 : zs_adler (d_strm s2) = zs_adler (d_strm t)) by exact Ad1.
    assert (Ti2 : zs_totalin (d_strm s2) = zs_totalin (d_strm t)) by exact Ti1.
    assert (A2 : zs_availout (d_strm s2) = zs_availout (d_strm t) - have0 - left)
      by (unfold s2; cbn [d_strm setD_ls setD_strm zs_availout setZ_out setZ_availout setZ_totalout]; rewrite A1;
          reflexivity).
    assert (Wr2 : d_wrap s2 = d_wrap t) by exact Wr1.
    assert (St2 : d_status s2 = d_status t) by exact St1.
    assert (Cf2 : d_cfg s2 = d_cfg t) by exact Cf1.
    assert (Ts2 : d_ts s2 = d_ts s1) by reflexivity.
    assert (Hls2 : d_ls s2 = setL_blockstart (ls_blockstart (d_ls s2)) (d_ls t0)).
    { rewrite Ls2. cbn [ls_blockstart setL_blockstart]. clear -Hls.
      set (b := ls_blockstart (d_ls t)) in *. rewrite Hls. apply setL_blockstart_blockstart. }
    rewrite Wr2 in E.
    destruct (Z.eqb_spec (len0 - left) 0) as [EN0|EN0].
    + (* the window's bytes only *)
      cbv iota in E. injection E as <- <- <-.
      assert (Hdat : st_blk_ok datw) by (split; [rewrite Hzw; lia | exact Hbw]).
      assert (Hzl : zlen datw = len0) by (rewrite Hzw; lia).
      destruct ((flush =? Z_FINISH) && (len0 =? left0 + avail)) eqn:Ec.
      2:{ assert (El0 : last0 = 0) by (unfold last0; rewrite ?Ec; reflexivity).
        right; left. split; [reflexivity|]. split; [exact El0|]. exists datw. constructor.
        -- exact Hh.
        -- rewrite St2. exact Hst.
        -- rewrite Wr2. exact Hwr.
        -- rewrite Cf2. exact Hcfg.
        -- rewrite map_app, app_assoc. apply (ch_next _ hdr t _ P); [exact Hdat | exact Hch | | rewrite Ts2; exact Ebw1
                                                                  | exact O2].
           rewrite <- El0. apply EPg; [exact Hdat | exact Hzl].
        -- rewrite Ts2. exact Q1.
        -- rewrite Ts2, Ebw1. apply bw_wf_hdr.
        -- apply Forall_app. split; [exact Hok | constructor; [exact Hdat | constructor]].
        -- rewrite Cf2, Ls2. apply wininv_bs. exact Hwin.
        -- exists []. rewrite Ls2. cbn [ls_blockstart setL_blockstart].
           split; [rewrite Dn2, Hdn, app_nil_r; reflexivity|].
           split; [rewrite concat_app, app_assoc, Hcat; cbn [concat]; rewrite !app_nil_r; exact Hcatw | left; reflexivity].
        -- rewrite Ls2. cbn [ls_blockstart setL_blockstart]. lia.
        -- rewrite Ls2. cbn [ls_blockstart ls_strstart setL_blockstart]. unfold left0 in Hleft. lia.
        -- rewrite Ls2. exact Hla.
        -- rewrite Ti2, Dn2. exact Htin.
        -- rewrite Dn2. exact Hdb.
        -- rewrite In2. exact Hib.
        -- exact (ckinv_strm _ _ _ Hck Ad2 Dn2).
        -- rewrite Dn2, In2. exact Hfed.
        -- rewrite A2. lia.
        -- exact Hls2.
        -- rewrite Ts2. exact Ts1.
        -- rewrite Ts2. exact Mt1.
        -- rewrite Cf2. exact Hcf. }
      { assert (El1 : last0 = 1) by (unfold last0; rewrite ?Ec; reflexivity).
        apply andb_prop in Ec. destruct Ec as [Ef Hnb']. apply Z.eqb_eq in Ef, Hnb'.
        assert (Ea0 : avail = 0) by lia.
        assert (Hin0 : zs_in (d_strm t) = []) by (apply zlen_nil0; exact Ea0).
        assert (Hlf : left = left0) by lia.
        right; right. split; [reflexivity|]. split; [exact El1|]. split; [exact Ef|].
        split; [first [exact Q1 | (rewrite Ts2; exact Q1) | (cbn [d_ts setD_strm]; exact Q1)
                      | (cbn [d_ts setD_strm]; rewrite Ts2; exact Q1) | (cbn [d_ts setD_strm setD_ls setD_ts]; exact Q1)]|].
        exists datw. constructor.
        -- exact Hh.
        -- rewrite St2. exact Hst.
        -- rewrite Wr2. exact Hwr.
        -- rewrite Cf2. exact Hcfg.
        -- apply (ch_fin _ hdr t _ P); [exact Hch | | rewrite Ts2; exact Ebw1 | exact O2].
           rewrite <- El1. apply EPg; [exact Hdat | exact Hzl].
        -- rewrite Ts2. exact V1.
        -- apply Forall_app. split; [exact Hok | constructor; [exact Hdat | constructor]].
        -- rewrite app_assoc, Hcat, Hcatw, firstn_all2 by (unfold left0 in Hlf; unfold zlen in Hdn0; lia).
           rewrite <- Hfed, Hin0, app_nil_r, Hdn. reflexivity.
        -- rewrite Ls2. exact Hla.
        -- rewrite In2. exact Hin0.
        -- rewrite Dn2, <- Hfed, Hin0, app_nil_r. reflexivity.
        -- rewrite Ti2, Htin, <- Hfed, Hin0, app_nil_r. reflexivity.
        -- exact (ckinv_strm _ _ _ Hck Ad2 Dn2).
        -- rewrite Cf2. exact Hcf. }
    + (* the window's bytes, then input *)
      assert (Hlf : left = left0) by (unfold left in EN0 |- *; lia).
      assert (Ebs' : ls_blockstart (d_ls t) + left = ls_strstart (d_ls t)) by (unfold left0 in Hlf; lia).
      set (len := len0 - left) in E, EN0.
      assert (Hin_le : len <= zlen (zs_in (d_strm s2))) by (rewrite In2; unfold len, avail in *; lia).
      assert (Hib2 : Forall (fun b => 0 <= b < 256) (zs_in (d_strm s2))) by (rewrite In2; exact Hib).
      destruct (in_part s2 len ltac:(unfold len in *; lia) Hin_le Hib2) as (Rd & Rl & Ri & Rdn & Rt & Ro & Ra).
      rewrite ?Wr2 in Rd, Rl, Ri, Rdn, Rt, Ro, Ra.
      set (r := read_buf (d_wrap t) len (d_strm s2)) in E, Rd, Rl, Ri, Rdn, Rt, Ro, Ra.
      cbv iota in E. injection E as <- <- <-.
      assert (Hdi : Forall (fun b => 0 <= b < 256) (fst r)) by (rewrite Rd; apply forall_firstn; rewrite In2; exact Hib).
      assert (Hdat : st_blk_ok (datw ++ fst r)).
      { split; [rewrite zlen_app0, Hzw, Rl; unfold len; lia | apply Forall_app; split; assumption]. }
      assert (Hzl : zlen (datw ++ fst r) = len0) by (rewrite zlen_app0, Hzw, Rl; unfold len; lia).
      assert (Eo3 : zs_out (d_strm (setD_strm (setZ_out (zs_out (snd r) ++ fst r)
                      (setZ_availout (zs_availout (snd r) - len) (setZ_totalout (zs_totalout (snd r) + len) (snd r))))
                      s2)) = zs_out (d_strm t) ++ P ++ (datw ++ fst r)).
      { cbn [d_strm setD_strm zs_out setZ_out]. rewrite Ro, O2, <- !app_assoc. reflexivity. }
      destruct ((flush =? Z_FINISH) && (len0 =? left0 + avail)) eqn:Ec.
      2:{ assert (El0 : last0 = 0) by (unfold last0; rewrite ?Ec; reflexivity).
        right; left. split; [reflexivity|]. split; [exact El0|]. exists (datw ++ fst r). constructor.
        -- exact Hh.
        -- cbn [d_status setD_strm]. rewrite St2. exact Hst.
        -- cbn [d_wrap setD_strm]. rewrite Wr2. exact Hwr.
        -- cbn [d_cfg setD_strm]. rewrite Cf2. exact Hcfg.
        -- rewrite map_app, app_assoc. apply (ch_next _ hdr t _ P); [exact Hdat | exact Hch | | | exact Eo3].
           ++ rewrite <- El0. apply EPg; [exact Hdat | exact Hzl].
           ++ cbn [d_ts setD_strm]. rewrite Ts2. exact Ebw1.
        -- cbn [d_ts setD_strm]. rewrite Ts2. exact Q1.
        -- cbn [d_ts setD_strm]. rewrite Ts2, Ebw1. apply bw_wf_hdr.
        -- apply Forall_app. split; [exact Hok | constructor; [exact Hdat | constructor]].
        -- cbn [d_cfg d_ls setD_strm]. rewrite Cf2, Ls2. apply wininv_bs. exact Hwin.
        -- exists (fst r).
           cbn [d_strm d_ls setD_strm zs_done setZ_out setZ_availout setZ_totalout].
           split; [rewrite Rdn, Dn2, Hdn; reflexivity|].
           rewrite Ls2. cbn [ls_blockstart ls_strstart setL_blockstart].
           split; [rewrite concat_app, app_assoc, Hcat; cbn [concat]; rewrite app_nil_r, app_assoc, Hcatw; reflexivity|].
           right. exact Ebs'.
        -- cbn [d_ls setD_strm]. rewrite Ls2. cbn [ls_blockstart setL_blockstart]. lia.
        -- cbn [d_ls setD_strm]. rewrite Ls2. cbn [ls_blockstart ls_strstart setL_blockstart]. lia.
        -- cbn [d_ls setD_strm]. rewrite Ls2. exact Hla.
        -- cbn [d_strm setD_strm zs_totalin zs_done setZ_out setZ_availout setZ_totalout].
           rewrite Rt, Rdn, Ti2, Dn2, Htin, zlen_app0, Rl. reflexivity.
        -- cbn [d_strm setD_strm zs_done setZ_out setZ_availout setZ_totalout].
           rewrite Rdn, Dn2. apply Forall_app. split; [exact Hdb | exact Hdi].
        -- cbn [d_strm setD_strm zs_in setZ_out setZ_availout setZ_totalout].
           rewrite Ri, In2. apply forall_skipn. exact Hib.
        -- apply (ckinv_strm _ (snd r)); [| reflexivity | reflexivity].
           rewrite <- Hwr.
           apply read_buf_ckinv; [unfold len; lia | rewrite Dn2; exact Hdb
                                  | rewrite Hwr; exact (ckinv_strm _ _ _ Hck Ad2 Dn2)].
        -- cbn [d_strm setD_strm zs_in zs_done setZ_out setZ_availout setZ_totalout].
           rewrite Ri, Rdn, Rd, In2, Dn2, <- app_assoc, firstn_skipn. exact Hfed.
        -- cbn [d_strm setD_strm zs_availout setZ_out setZ_availout setZ_totalout]. rewrite Ra, A2.
           unfold len; lia.
        -- cbn [d_ls setD_strm]. exact Hls2.
        -- cbn [d_ts setD_strm]. rewrite Ts2. exact Ts1.
        -- cbn [d_ts setD_strm]. rewrite Ts2. exact Mt1.
        -- cbn [d_cfg setD_strm]. rewrite Cf2. exact Hcf. }
      { assert (El1 : last0 = 1) by (unfold last0; rewrite ?Ec; reflexivity).
        apply andb_prop in Ec. destruct Ec as [Ef Hnb']. apply Z.eqb_eq in Ef, Hnb'.
        right; right. split; [reflexivity|]. split; [exact El1|]. split; [exact Ef|].
        split; [first [exact Q1 | (rewrite Ts2; exact Q1) | (cbn [d_ts setD_strm]; exact Q1)
                      | (cbn [d_ts setD_strm]; rewrite Ts2; exact Q1) | (cbn [d_ts setD_strm setD_ls setD_ts]; exact Q1)]|].
        exists (datw ++ fst r).
        assert (Hall : Z.to_nat len = length (zs_in (d_strm t))) by (unfold len, avail, zlen in *; lia).
        assert (Ein' : zs_in (snd r) = []) by (rewrite Ri, In2, Hall; apply skipn_all).
        assert (Ed' : fst r = zs_in (d_strm t)) by (rewrite Rd, In2, Hall; apply firstn_all).
        constructor.
        -- exact Hh.
        -- cbn [d_status setD_strm]. rewrite St2. exact Hst.
        -- cbn [d_wrap setD_strm]. rewrite Wr2. exact Hwr.
        -- cbn [d_cfg setD_strm]. rewrite Cf2. exact Hcfg.
        -- apply (ch_fin _ hdr t _ P); [exact Hch | | | exact Eo3].
           ++ rewrite <- El1. apply EPg; [exact Hdat | exact Hzl].
           ++ cbn [d_ts setD_strm]. rewrite Ts2. exact Ebw1.
        -- cbn [d_ts setD_strm]. rewrite Ts2. exact V1.
        -- apply Forall_app. split; [exact Hok | constructor; [exact Hdat | constructor]].
        -- rewrite app_assoc, Hcat, app_assoc, Hcatw, Ed', firstn_all2 by (unfold zlen in Hdn0; lia).
           rewrite <- Hdn. exact Hfed.
        -- cbn [d_ls setD_strm]. rewrite Ls2. exact Hla.
        -- cbn [d_strm setD_strm zs_in setZ_out setZ_availout setZ_totalout]. exact Ein'.
        -- cbn [d_strm setD_strm zs_done setZ_out setZ_availout setZ_totalout].
           rewrite Rdn, Dn2, Ed'. exact Hfed.
        -- cbn [d_strm setD_strm zs_totalin setZ_out setZ_availout setZ_totalout].
           rewrite Rt, Ti2, Htin, <- Hfed, zlen_app0. unfold len, avail in *. lia.
        -- apply (ckinv_strm _ (snd r)); [| reflexivity | reflexivity].
           rewrite <- Hwr.
           apply read_buf_ckinv; [unfold len; lia | rewrite Dn2; exact Hdb
                                  | rewrite Hwr; exact (ckinv_strm _ _ _ Hck Ad2 Dn2)].
        -- cbn [d_cfg setD_strm]. rewrite Cf2. exact Hcf. }
Qed.
