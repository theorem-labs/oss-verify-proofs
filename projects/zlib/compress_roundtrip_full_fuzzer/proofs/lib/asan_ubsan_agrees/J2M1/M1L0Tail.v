(** * J2M1.M1L0Tail — deflate_stored's tail at level 0, Z_NO_FLUSH / Z_FINISH (pc-inflate,           )

    After the copy loop and the window update, [dst_tail] (1) slides the window down by w_size when the input
    does not fit and the pending bytes start past w_size, (2) reads as much input as fits into the window,
    (3) writes ONE stored block from the window when enough is pending (or at Z_FINISH with no input left).
    [dst_tail_l0]: from level 0's open state with a drained queue, the tail ends need_more in an open state, or
    finish_started with the final block out ([dl_fin]). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require G3Stored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Trail M1Init M1L0Session M1L0Dec
  M1L0Frame M1L0Step M1L0Trip M1L0Loop M1L0Win.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The open state, unpacked with its window facts *)

Lemma open0_facts : forall wbits t fed, m1_open0 wbits t fed ->
  exists hdr blks slid,
    m1_hdr_ok wbits hdr /\ d_status t = BUSY_STATE /\ d_wrap t = m1_wrap wbits
    /\ zs_out (d_strm t) ++ bw_out (ts_bw (d_ts t)) = hdr ++ st_body blks
    /\ bw_valid (ts_bw (d_ts t)) = 0 /\ bw_buf (ts_bw (d_ts t)) = 0 /\ Forall st_blk_ok blks
    /\ concat blks = firstn (Z.to_nat (slid + ls_blockstart (d_ls t))) (zs_done (d_strm t))
    /\ WinInv (d_cfg t) slid (d_ls t) (d_strm t)
    /\ 0 <= ls_blockstart (d_ls t) <= ls_strstart (d_ls t) /\ ls_lookahead (d_ls t) = 0
    /\ CkInv (m1_wrap wbits) (d_strm t) /\ zs_done (d_strm t) ++ zs_in (d_strm t) = fed /\ m1_cfg0 (d_cfg t)
    /\ zlen (zs_done (d_strm t)) = slid + ls_strstart (d_ls t)
    /\ ls_strstart (d_ls t) <= ls_windowsize (d_ls t) /\ ls_windowsize (d_ls t) = 2 * dg_w_size (d_cfg t)
    /\ 0 <= slid.
Proof.
  (* D3 (b) (g-residue): the window is 2 * w_size at any level-0 geometry (was 65536) *)
  intros wbits t fed (hdr & blks & slid & Hh & Hst & Hw & Hout & Hv & Hb & Hok & Hcat & Hwin & Hbs & Hla & Hck & Hfed
                      & Hcfg).
  pose proof (wi_room _ _ _ _ Hwin) as Hroom. pose proof (wi_done _ _ _ _ Hwin) as Hdn0.
  pose proof (wi_wsize _ _ _ _ Hwin) as Hwsz. pose proof (wi_slid _ _ _ _ Hwin) as Hsl.
  rewrite Hla in Hroom, Hdn0. rewrite Z.add_0_r in Hroom, Hdn0.
  exists hdr, blks, slid. repeat (split; [eassumption|]). exact Hsl.
Qed.

(** ** 2. The slide: everything moves down by w_size, block_start too *)

Lemma tail_slide_open : forall wbits t fed ts6,
  m1_open0 wbits t fed -> dg_w_size (d_cfg t) <= ls_blockstart (d_ls t) -> ts_bw ts6 = ts_bw (d_ts t) ->
  m1_open0 wbits
    (setD_ts ts6 (setD_ls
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
  intros wbits t fed ts6 Ho Hge Hts.
  destruct (open0_facts _ _ _ Ho) as (hdr & blks & slid & Hh & Hst & Hw & Hout & Hv & Hb & Hok & Hcat & Hwin & Hbs
                                      & Hla & Hck & Hfed & Hcfg & Hdn0 & Hroom & Hwsz & Hsl).
  pose proof (cfg0_ws_rng _ Hcfg) as Hwr.
  pose proof (wi_win _ _ _ _ Hwin) as Hww. rewrite Hla, Z.add_0_r in Hww.
  match goal with |- context [setD_ls ?X t] => set (L := X) end.
  assert (EL : ls_window L = win_move 0 (dg_w_size (d_cfg t)) (ls_strstart (d_ls t) - dg_w_size (d_cfg t)) (ls_window (d_ls t))
               /\ ls_strstart L = ls_strstart (d_ls t) - dg_w_size (d_cfg t)
               /\ ls_blockstart L = ls_blockstart (d_ls t) - dg_w_size (d_cfg t)
               /\ ls_lookahead L = ls_lookahead (d_ls t) /\ ls_windowsize L = ls_windowsize (d_ls t))
    by (unfold L; destruct (_ <? _); repeat split; reflexivity).
  destruct EL as (E1 & E2 & E3 & E4 & E5).
  exists hdr, blks, (slid + dg_w_size (d_cfg t)).
  cbn [d_status d_wrap d_strm d_ts d_cfg d_ls setD_ts setD_ls]. rewrite Hts.
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hout|]. split; [exact Hv|].
  split; [exact Hb|]. split; [exact Hok|]. split; [rewrite E3, Hcat; f_equal; lia|].
  split.
  { constructor.
    - rewrite E2. lia.
    - rewrite E4, Hla. lia.
    - rewrite E2, E4, E5, Hla. lia.
    - rewrite E5. exact (wi_wsize _ _ _ _ Hwin).
    - lia.
    - rewrite E2, E4, Hla. lia.
    - exact (wi_totin _ _ _ _ Hwin).
    - exact (wi_bytes _ _ _ _ Hwin).
    - exact (wi_inbytes _ _ _ _ Hwin).
    - intros i Hi. rewrite E2, E4, Hla in Hi. rewrite E1. unfold win_move.
      destruct (Z.leb_spec 0 i); [|lia]. destruct (Z.ltb_spec i (0 + (ls_strstart (d_ls t) - dg_w_size (d_cfg t)))); [|lia].
      cbn [andb]. rewrite Hww by lia. f_equal; lia. }
  split; [rewrite E2, E3; lia|]. split; [rewrite E4; exact Hla|].
  split; [exact Hck|]. split; [exact Hfed | exact Hcfg].
Qed.

(** ** 3. The read into the window *)

Lemma tail_read_open : forall wbits u fed have,
  m1_open0 wbits u fed -> 0 < have -> have <= zlen (zs_in (d_strm u)) ->
  ls_strstart (d_ls u) + have <= ls_windowsize (d_ls u) ->
  m1_open0 wbits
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
  destruct (open0_facts _ _ _ Ho) as (hdr & blks & slid & Hh & Hst & Hw & Hout & Hv & Hb & Hok & Hcat & Hwin & Hbs
                                      & Hla & Hck & Hfed & Hcfg & Hdn0 & Hroom & Hwsz & Hsl).
  pose proof (wi_win _ _ _ _ Hwin) as Hww. rewrite Hla, Z.add_0_r in Hww.
  pose proof (wi_inbytes _ _ _ _ Hwin) as Hib. pose proof (wi_bytes _ _ _ _ Hwin) as Hdb.
  destruct (in_part u have Hp Hle Hib) as (Rd & Rl & Ri & Rdn & Rt & Ro & Ra).
  set (r := read_buf (d_wrap u) have (d_strm u)) in *.
  assert (Hdb' : Forall (fun b => 0 <= b < 256) (fst r)) by (rewrite Rd; apply forall_firstn; exact Hib).
  exists hdr, blks, slid.
  cbn [d_status d_wrap d_strm d_ts d_cfg d_ls setD_ls setD_strm ls_window ls_strstart ls_blockstart ls_lookahead
       ls_windowsize setL_insert setL_strstart setL_window].
  split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [rewrite Ro; exact Hout|].
  split; [exact Hv|]. split; [exact Hb|]. split; [exact Hok|].
  split.
  { rewrite Rdn, Hcat. rewrite firstn_app.
    replace (Z.to_nat (slid + ls_blockstart (d_ls u)) - length (zs_done (d_strm u)))%nat with 0%nat
      by (unfold zlen in Hdn0; lia).
    rewrite firstn_O, app_nil_r. reflexivity. }
  split.
  { constructor; cbn [ls_strstart ls_lookahead ls_windowsize ls_window setL_insert setL_strstart setL_window].
    - lia.
    - rewrite Hla. lia.
    - rewrite Hla. lia.
    - exact (wi_wsize _ _ _ _ Hwin).
    - exact Hsl.
    - rewrite Rdn, zlen_app0, Rl, Hla. lia.
    - rewrite Rt, Rdn, zlen_app0, Rl, (wi_totin _ _ _ _ Hwin). reflexivity.
    - rewrite Rdn. apply Forall_app. split; assumption.
    - rewrite Ri. apply forall_skipn. exact Hib.
    - intros i Hi. rewrite Hla in Hi. unfold win_blit. rewrite Rl, Rdn.
      destruct (Z.leb_spec (ls_strstart (d_ls u)) i) as [Hi1|Hi1].
      + destruct (Z.ltb_spec i (ls_strstart (d_ls u) + have)); [|lia]. cbn [andb]. unfold zlist.
        rewrite nth_app_r by (unfold zlen in Hdn0; lia).
        f_equal. unfold zlen in Hdn0. lia.
      + cbn [andb]. rewrite Hww by lia. rewrite nth_app_l by (unfold zlen in Hdn0; lia). reflexivity. }
  split; [cbn [ls_blockstart setL_insert setL_strstart setL_window]; lia|].
  split; [exact Hla|].
  split.
  { apply (ckinv_strm _ (snd r)); [| reflexivity | reflexivity].
    rewrite <- Hw. apply read_buf_ckinv; [lia | exact Hdb | rewrite Hw; exact Hck]. }
  split; [rewrite Ri, Rdn, Rd, <- app_assoc, firstn_skipn; exact Hfed | exact Hcfg].
Qed.

Lemma open0_highwater : forall wbits t fed, m1_open0 wbits t fed -> m1_open0 wbits (dst_highwater t) fed.
Proof.
  intros wbits t fed (hdr & blks & slid & H). exists hdr, blks, slid.
  unfold dst_highwater. destruct (ls_highwater (d_ls t) <? ls_strstart (d_ls t)); [|exact H].
  destruct H as (Hh & Hst & Hw & Hout & Hv & Hb & Hok & Hcat & Hwin & Hbs & Hla & Hck & Hfed & Hcfg).
  destruct Hwin as [A B C D E F G I J K].
  repeat (split; [eassumption|]). split; [constructor; assumption|].
  repeat (split; [eassumption|]). exact Hcfg.
Qed.

(** ** 4. The block from the window *)

Lemma tail_emit : forall wbits fed u len last,
  m1_open0 wbits u fed -> 0 <= len <= ls_strstart (d_ls u) - ls_blockstart (d_ls u) -> len <= MAX_STORED ->
  (last = 0 \/ last = 1) ->
  (last = 1 -> zs_in (d_strm u) = [] /\ len = ls_strstart (d_ls u) - ls_blockstart (d_ls u)) ->
  (last = 0 -> m1_open0 wbits
     (flush_pending (setD_ts (tr_stored_block (win_take (ls_window (d_ls u)) (ls_blockstart (d_ls u)) len) len last
                                (d_ts u))
                      (setD_ls (setL_blockstart (ls_blockstart (d_ls u) + len) (d_ls u)) u))) fed)
  /\ (last = 1 -> exists hdr blks fin, dl_fin wbits fed hdr blks fin
     (flush_pending (setD_ts (tr_stored_block (win_take (ls_window (d_ls u)) (ls_blockstart (d_ls u)) len) len last
                                (d_ts u))
                      (setD_ls (setL_blockstart (ls_blockstart (d_ls u) + len) (d_ls u)) u)))).
Proof.
  intros wbits fed u len last Ho Hlen Hlen2 Hl Hl1. unfold MAX_STORED in Hlen2.
  destruct (open0_facts _ _ _ Ho) as (hdr & blks & slid & Hh & Hst & Hw & Hout & Hv & Hb & Hok & Hcat & Hwin & Hbs
                                      & Hla & Hck & Hfed & Hcfg & Hdn0 & Hroom & Hwsz & Hsl).
  set (dat := win_take (ls_window (d_ls u)) (ls_blockstart (d_ls u)) len).
  assert (Ed : dat = firstn (Z.to_nat len) (skipn (Z.to_nat (slid + ls_blockstart (d_ls u))) (zs_done (d_strm u)))).
  { unfold dat. apply (wininv_take (d_cfg u) slid (d_ls u) (d_strm u)); [exact Hwin | lia | lia |]. rewrite Hla. lia. }
  assert (Hzd : zlen dat = len).
  { rewrite Ed. unfold zlen. rewrite length_firstn, length_skipn. unfold zlen in Hdn0. lia. }
  assert (Hok1 : st_blk_ok dat).
  { split; [lia|]. rewrite Ed. apply forall_firstn, forall_skipn. exact (wi_bytes _ _ _ _ Hwin). }
  assert (Hcat1 : concat blks ++ dat = firstn (Z.to_nat (slid + (ls_blockstart (d_ls u) + len))) (zs_done (d_strm u))).
  { rewrite Hcat, Ed, <- firstn_add_l. f_equal. lia. }
  set (u7 := setD_ts (tr_stored_block dat len last (d_ts u))
               (setD_ls (setL_blockstart (ls_blockstart (d_ls u) + len) (d_ls u)) u)).
  assert (Etr : tr_stored_block dat len last (d_ts u) = tr_stored_block dat (zlen dat) last (d_ts u))
    by (rewrite Hzd; reflexivity).
  destruct (tr_stored_emit dat last (d_ts u) Hv Hb Hl Hok1) as (Eo & Ev & Eb).
  rewrite <- Etr in Eo, Ev, Eb.
  assert (Hv7 : bw_valid (ts_bw (d_ts u7)) = 0) by exact Ev.
  destruct (flush_pending_frame u7) as (Ls8 & Cf8 & Wr8 & St8 & In8 & Dn8 & Ad8 & Ti8 & _).
  destruct (flush_pending_cat u7 Hv7) as (Ecat8 & Hv8).
  pose proof (fp_bw0 u7 Hv7) as Hb8.
  assert (Eo7 : zs_out (d_strm u7) ++ bw_out (ts_bw (d_ts u7)) = hdr ++ st_body blks ++ st_enc last dat).
  { change (zs_out (d_strm u) ++ bw_out (ts_bw (tr_stored_block dat len last (d_ts u)))
            = hdr ++ st_body blks ++ st_enc last dat).
    rewrite Eo, app_assoc, Hout, <- app_assoc. reflexivity. }
  set (u8 := flush_pending u7) in *.
  change (d_ls u7) with (setL_blockstart (ls_blockstart (d_ls u) + len) (d_ls u)) in Ls8.
  change (d_cfg u7) with (d_cfg u) in Cf8. change (d_wrap u7) with (d_wrap u) in Wr8.
  change (d_status u7) with (d_status u) in St8.
  change (d_strm u7) with (d_strm u) in In8, Dn8, Ad8, Ti8.
  change (bw_buf (ts_bw (d_ts u7))) with (bw_buf (ts_bw (tr_stored_block dat len last (d_ts u)))) in Hb8.
  rewrite Eb in Hb8.
  split.
  - intros El0. subst last. exists hdr, (blks ++ [dat]), slid.
    split; [exact Hh|]. split; [rewrite St8; exact Hst|]. split; [rewrite Wr8; exact Hw|].
    split; [rewrite Ecat8, Eo7, st_body_app1, app_assoc; reflexivity|].
    split; [exact Hv8|]. split; [exact Hb8|].
    split; [apply Forall_app; split; [exact Hok | constructor; [exact Hok1 | constructor]]|].
    split; [rewrite Ls8, Dn8, concat_app; cbn [concat]; rewrite app_nil_r, Hcat1; reflexivity|].
    split; [rewrite Ls8, Cf8; apply wininv_bs;
            exact (wininv_strm _ _ _ _ _ Hwin Dn8 Ti8 In8)|].
    split; [rewrite Ls8; cbn [ls_blockstart ls_strstart setL_blockstart]; lia|].
    split; [rewrite Ls8; exact Hla|].
    split; [exact (ckinv_strm _ _ _ Hck Ad8 Dn8)|].
    split; [rewrite Dn8, In8; exact Hfed | rewrite Cf8; exact Hcfg].
  - intros El1. destruct (Hl1 El1) as [Hin0 Hlf]. subst last. exists hdr, blks, dat.
    assert (Hdone : zs_done (d_strm u) = fed) by (rewrite <- Hfed, Hin0, app_nil_r; reflexivity).
    constructor.
    + exact Hh.
    + rewrite St8. exact Hst.
    + rewrite Wr8. exact Hw.
    + rewrite Cf8. exact Hcfg.
    + rewrite Ecat8, Eo7. reflexivity.
    + exact Hv8.
    + exact Hb8.
    + apply Forall_app. split; [exact Hok | constructor; [exact Hok1 | constructor]].
    + rewrite Hcat1, firstn_all2 by (unfold zlen in Hdn0; lia). exact Hdone.
    + rewrite Ls8. exact Hla.
    + rewrite In8. exact Hin0.
    + rewrite Dn8. exact Hdone.
    + rewrite Ti8, (wi_totin _ _ _ _ Hwin), Hdone. reflexivity.
    + exact (ckinv_strm _ _ _ Hck Ad8 Dn8).
Qed.

(** ** 5. The tail after the slide decision: the read, the high-water mark, the block *)

(* D3 (b) (g-residue): at the state's own geometry [g] (was 32768 / 65536) *)
Lemma tail_rest : forall wbits fed flush s4 g haveb bst t',
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  m1_open0 wbits s4 fed -> d_cfg s4 = g -> haveb = ls_windowsize (d_ls s4) - ls_strstart (d_ls s4) ->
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
  (bst = NeedMore /\ m1_open0 wbits t' fed)
  \/ (bst = FinishStarted /\ flush = Z_FINISH /\ exists hdr blks fin, dl_fin wbits fed hdr blks fin t').
Proof.
  intros wbits fed flush s4 g haveb bst t' Hfl Ho4 Hg4 Hhb E. subst g. cbv zeta in E.
  destruct (open0_facts _ _ _ Ho4) as (hdr & blks & slid & _ & _ & _ & _ & _ & _ & _ & _ & Hwin & Hbs
                                      & _ & _ & _ & Hcfg4 & _ & Hroom & _ & _).
  set (have := zmin haveb (zlen (zs_in (d_strm s4)))) in E.
  assert (Hhv : 0 <= have <= ls_windowsize (d_ls s4) - ls_strstart (d_ls s4) /\ have <= zlen (zs_in (d_strm s4))).
  { unfold have. rewrite zmin_min. pose proof (zlen_nonneg0 (zs_in (d_strm s4))). lia. }
  (* s5, s6 are open states *)
  match type of E with context [ls_strstart (d_ls ?X) - ls_blockstart (d_ls ?X)] => set (s6 := X) in E end.
  assert (H6 : m1_open0 wbits s6 fed).
  { unfold s6. apply open0_highwater.
    destruct (Z.eqb_spec have 0) as [E0|E0].
    - exact Ho4.
    - apply tail_read_open; [exact Ho4 | lia | lia | lia]. }
  clearbody s6.
  destruct (open0_facts _ _ _ H6) as (hdr6 & blks6 & slid6 & _ & _ & _ & _ & Hv6 & _ & _ & _ & _ & Hbs6
                                      & _ & _ & _ & _ & _ & _ & _ & _).
  rewrite Hv6 in E. change (Z.shiftr (0 + 42) 3) with 5 in E.
  set (have2 := zmin (dg_pending_buf_size (d_cfg s4) - 5) MAX_STORED) in E.
  assert (Hh2 : 0 <= have2 <= MAX_STORED).
  { pose proof (cfg0_pbs _ Hcfg4) as Hp. unfold have2, zmin.
    destruct (Z.ltb_spec MAX_STORED (dg_pending_buf_size (d_cfg s4) - 5)); unfold MAX_STORED in *; lia. }
  set (left := ls_strstart (d_ls s6) - ls_blockstart (d_ls s6)) in E.
  match type of E with context [if ?c then _ else (NeedMore, s6)] => destruct c eqn:Ec end.
  2:{ injection E as <- <-. left. split; [reflexivity | exact H6]. }
  set (len := zmin left have2) in E.
  set (last := if (flush =? Z_FINISH) && (zlen (zs_in (d_strm s6)) =? 0) && (len =? left) then 1 else 0) in E.
  assert (Hlast : last = 0 \/ last = 1)
    by (unfold last; destruct ((flush =? Z_FINISH) && (zlen (zs_in (d_strm s6)) =? 0) && (len =? left));
        [right | left]; reflexivity).
  assert (Hlen : 0 <= len <= left /\ len <= MAX_STORED) by (unfold len; rewrite zmin_min; unfold left; lia).
  destruct (tail_emit wbits fed s6 len last H6 ltac:(unfold left in Hlen; lia) ltac:(lia) Hlast) as [T0 T1].
  { intros El1. unfold last in El1.
    destruct ((flush =? Z_FINISH) && (zlen (zs_in (d_strm s6)) =? 0) && (len =? left)) eqn:Ec2; [|discriminate El1].
    apply andb_prop in Ec2. destruct Ec2 as [Ec2 Ec3]. apply andb_prop in Ec2. destruct Ec2 as [_ Ec2].
    apply Z.eqb_eq in Ec2, Ec3. split; [apply zlen_nil0; exact Ec2 | unfold left in Ec3; exact Ec3]. }
  destruct Hlast as [El | El]; rewrite El in E; cbn [Z.eqb] in E; injection E as <- <-.
  - left. split; [reflexivity|]. rewrite <- El. exact (T0 El).
  - right. split; [reflexivity|]. split.
    + unfold last in El. destruct Hfl as [-> | ->]; [|reflexivity].
      change (Z.eqb Z_NO_FLUSH Z_FINISH) with false in El. cbn [andb] in El. discriminate El.
    + rewrite <- El. exact (T1 El).
Qed.

(** ** 6. The whole tail *)

(* D3 (b) (g-residue): [g] is the state's own configuration (deflate_stored passes its entry [d_cfg s], which the
   copy loop and the window update keep), at any level-0 geometry; was [m1_cfg0 g] at gzio's alone. *)
Theorem dst_tail_l0 : forall wbits fed flush g t bst t',
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) -> d_cfg t = g ->
  m1_open0 wbits t fed -> bw_out (ts_bw (d_ts t)) = [] ->
  dst_tail flush g t = (bst, t') ->
  (bst = NeedMore /\ m1_open0 wbits t' fed)
  \/ (bst = FinishStarted /\ flush = Z_FINISH /\ exists hdr blks fin, dl_fin wbits fed hdr blks fin t').
Proof.
  intros wbits fed flush g t bst t' Hfl Hg Ho Hq E. subst g.
  unfold dst_tail in E.
  replace (negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH)) with false in E
    by (destruct Hfl as [-> | ->]; reflexivity).
  cbn [andb] in E. cbv iota in E.
  match type of E with context [if (?a <? ?b) && (dg_w_size (d_cfg t) <=? ?c) then _ else _] =>
    destruct ((a <? b) && (dg_w_size (d_cfg t) <=? c)) eqn:Esl end.
  - (* the slide *)
    apply andb_prop in Esl. destruct Esl as [_ Esl]. apply Z.leb_le in Esl.
    cbv zeta in E. cbn [fst snd andb] in E.
    match type of E with context [read_buf (d_wrap ?S4) _ (d_strm ?S4)] =>
      refine (tail_rest wbits fed flush S4 (d_cfg t) _ bst t' Hfl _ _ _ E) end.
    + apply tail_slide_open; [exact Ho | exact Esl |].
      destruct (ts_matches (d_ts t) <? 2); reflexivity.
    + reflexivity.
    + cbn [d_ls setD_ts setD_ls].
      destruct (ls_strstart (d_ls t) - dg_w_size (d_cfg t) <? _); cbn [ls_windowsize ls_strstart setL_insert
        setL_strstart setL_blockstart setL_window]; lia.
  - (* no slide *)
    cbv zeta in E. cbn [fst snd andb] in E. cbv iota in E.
    match type of E with context [read_buf (d_wrap ?S4) _ (d_strm ?S4)] =>
      refine (tail_rest wbits fed flush S4 (d_cfg t) _ bst t' Hfl _ _ _ E) end.
    + destruct Ho as (h & b & s & H). exists h, b, s. exact H.
    + reflexivity.
    + reflexivity.
Qed.
