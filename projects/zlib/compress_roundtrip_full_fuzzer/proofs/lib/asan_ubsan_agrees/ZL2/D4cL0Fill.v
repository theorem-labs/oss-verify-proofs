(** * ZL2.D4cL0Fill —        D4c at level 0: deflate_stored at a marker flush from M2's level-0 open state ends in
      BlockDone, or leaves no room.

    OWNER: g-residue (          ;           s3, the level-0 call layer). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

           's J2M3/M3L0Fill proves this at Z_FINISH ([stored_fill2]); here the same route at any flush other than
    Z_NO_FLUSH and Z_FINISH (so at partial, sync, full and Z_BLOCK):
    - [BreakM]: the copy loop stops for want of room, or with nothing pending (M3L0Fill's [BreakF2] plus that case);
    - [dst_step_mk2] / [dst_loop_mk2]: a trip that does not stop the loop pays its header (at least 5 bytes) from the
      room, so the fuel [avail_out / 5 + 3] never runs out; a trip never ends the loop with [last = 1] off Z_FINISH;
    - [breakm_after2]: the window bookkeeping after the loop keeps [BreakM];
    - [tail_rest_mk2] / [dst_tail_mk2]: the tail answers BlockDone when nothing is pending; otherwise it writes one
      block whose header and data are more than the room, so its drain fills it;
    - [stored_mk2]: deflate_stored from [m2_open0] with an empty queue ends in BlockDone, or with no room.
    D3 (b) (g-residue,           ): at every level-0 geometry (was w_size 32768, pending_buf_size 65536), on
    m2_open0's writer bound, as M3L0Fill; the block now covers the room (at least the room, M3L0Fill.fp_fill_le). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees CresChain.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require G3Stored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1Trail M1Init
  M1L0Session M1L0Dec M1L0Frame M1L0Step M1L0Trip M1L0Loop M1L0Win.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require M1L0Quiet M1L0QuietW M1L0Fin2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M3 Require Import M3Gen.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Inv M2Frame M2L0Session M2L0View M2L0Hash
  M2L0Step M2L0Trip M2L0Loop M2L0Win M2L0Frame M2L0Tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M3 Require Import M3L0Fill.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The break condition at a marker flush *)

(* D3 (b) (g-residue): at deflate_stored's min_block [mb] (was 32768) *)
Definition BreakM (mb : Z) (s : DSt) : Prop :=
  zs_availout (d_strm s) < hv0 s
  \/ (ls_strstart (d_ls s) - ls_blockstart (d_ls s)) + zlen (zs_in (d_strm s)) = 0
  \/ (zs_availout (d_strm s) - hv0 s < mb
      /\ zs_availout (d_strm s) - hv0 s < (ls_strstart (d_ls s) - ls_blockstart (d_ls s)) + zlen (zs_in (d_strm s))).

(** ** 2. The copy loop at a marker flush stops only for want of room or of data *)

Lemma dst_step_mk2 : forall wbits fed st0 t0 hdr its0 p0 slid blks f mb t brk last t',
  f <> Z_NO_FLUSH -> f <> Z_FINISH -> mb <= 65535 ->
  dl2_inv wbits fed st0 t0 hdr its0 p0 slid blks t ->
  dst_step f mb t = (brk, last, t') ->
  (brk = true /\ t' = t /\ BreakM mb t)
  \/ (brk = false /\ last = 0 /\ zs_availout (d_strm t') + 5 <= zs_availout (d_strm t)).
Proof.
  intros wbits fed st0 t0 hdr its0 p0 slid blks f mb t brk last t' Hf0 Hf4 Hmb6 Hi E.
  pose proof Hi as [Hh Hst Hwr Hcfg Hch Hq Hv Hok Hwin Hcp Hp0 Hbs Hla Htin Hdb Hib Hck Hfed Hao Hls Hts Hmt Hcf].
  pose proof (wf_range _ Hv) as Hvr.
  pose proof (hv0_range t Hv) as Hh56.
  unfold dst_step in E. cbv zeta in E.
  set (have0 := Z.shiftr (bw_valid (ts_bw (d_ts t)) + 42) 3) in E.
  assert (Eh0 : hv0 t = have0) by reflexivity.
  rewrite Eh0 in Hh56.
  destruct (Z.ltb_spec (zs_availout (d_strm t)) have0) as [Hlt|Hge].
  { injection E as <- _ <-. left. split; [reflexivity|]. split; [reflexivity|]. left. rewrite Eh0. exact Hlt. }
  cbv iota in E. rewrite !zmin_min in E.
  set (left0 := ls_strstart (d_ls t) - ls_blockstart (d_ls t)) in E.
  set (avail := zlen (zs_in (d_strm t))) in E.
  set (len0 := Z.min MAX_STORED (Z.min (left0 + avail) (zs_availout (d_strm t) - have0))) in E.
  assert (Hav0 : 0 <= avail) by (unfold avail, zlen; lia).
  assert (Hl0 : 0 <= left0) by (unfold left0; lia).
  assert (Hlen1 : len0 = Z.min 65535 (Z.min (left0 + avail) (zs_availout (d_strm t) - have0))) by reflexivity.
  assert (Hlen0 : 0 <= len0 <= zs_availout (d_strm t) - have0) by lia.
  replace (Z.eqb f Z_FINISH) with false in E by (symmetry; apply Z.eqb_neq; exact Hf4).
  replace (Z.eqb f Z_NO_FLUSH) with false in E by (symmetry; apply Z.eqb_neq; exact Hf0).
  match type of E with context [if ?c then (true, 0, t) else _] => destruct c eqn:Ebr end.
  { injection E as <- _ <-. left. split; [reflexivity|]. split; [reflexivity|].
    cbn [negb] in Ebr. rewrite andb_true_r, orb_false_r in Ebr.
    apply andb_prop in Ebr. destruct Ebr as [E1 E2]. apply Z.ltb_lt in E1.
    unfold BreakM. rewrite Eh0. fold left0 avail.
    apply orb_prop in E2. destruct E2 as [E2 | E2].
    - apply Z.eqb_eq in E2. lia.
    - apply negb_true_iff, Z.eqb_neq in E2. lia. }
  cbn [andb] in E.
  pose proof (st_hdr_len 0 (d_ts t) Hq Hvr) as Hhl. fold have0 in Hhl.
  destruct (st_hdr_vb [] 0 0 (d_ts t)) as (Vh & Bh).
  set (P := patch_len4 len0 (bw_out (ts_bw (tr_stored_block [] 0 0 (d_ts t))))) in E.
  assert (HPl : zlen P = have0).
  { unfold P, zlen. rewrite patch_len4_len; [unfold zlen in Hhl; exact Hhl|]. unfold zlen in Hhl. lia. }
  set (ts2 := set_bw {| bw_out := P;
                        bw_buf := bw_buf (ts_bw (tr_stored_block [] 0 0 (d_ts t)));
                        bw_valid := bw_valid (ts_bw (tr_stored_block [] 0 0 (d_ts t))) |}
                      (tr_stored_block [] 0 0 (d_ts t))) in E.
  assert (Ets2 : ts_bw ts2 = mkBW P 0 0).
  { unfold ts2. cbn [ts_bw set_bw]. rewrite Vh, Bh. reflexivity. }
  set (u1 := setD_ts ts2 t) in E.
  assert (Hv1 : bw_valid (ts_bw (d_ts u1)) = 0) by (unfold u1; cbn [d_ts setD_ts]; rewrite Ets2; reflexivity).
  assert (Hz5 : zlen (bw_out (ts_bw (d_ts u1))) <= zs_availout (d_strm u1)).
  { unfold u1. cbn [d_ts d_strm setD_ts]. rewrite Ets2. cbn [bw_out]. lia. }
  destruct (fp_all u1 Hv1 Hz5) as (_ & _ & A1).
  set (s1 := flush_pending u1) in E, A1.
  change (d_strm u1) with (d_strm t) in A1. change (d_ts u1) with ts2 in A1. rewrite Ets2 in A1.
  cbn [bw_out] in A1. rewrite HPl in A1.
  set (left := Z.min left0 len0) in E.
  assert (Hlf : 0 <= left <= len0) by (unfold left; lia).
  assert (Hlfe : left = Z.min left0 len0) by reflexivity.
  injection E as <- <- <-.
  right. split; [reflexivity|]. split; [reflexivity|].
  destruct (Z.eqb_spec left0 0) as [EL0|EL0]; cbv iota.
  - destruct (Z.eqb_spec len0 0); cbv iota;
      cbn [d_strm setD_strm setD_ls setZ_out setZ_availout setZ_totalout zs_availout]; rewrite ?M1L0Quiet.rb_av; lia.
  - destruct (Z.eqb_spec (len0 - left) 0); cbv iota;
      cbn [d_strm setD_strm setD_ls setZ_out setZ_availout setZ_totalout zs_availout]; rewrite ?M1L0Quiet.rb_av;
      cbn [d_strm setD_strm setD_ls setZ_out setZ_availout setZ_totalout zs_availout]; lia.
Qed.

(* D3 (b) (g-residue): at any min_block [mb] in 1..65535 (was 32768) *)
Lemma dst_loop_mk2 : forall fuel wbits fed st0 t0 hdr its0 p0 slid blks f mb t last t',
  f <> Z_NO_FLUSH -> f <> Z_FINISH -> 0 < mb <= 65535 ->
  dl2_inv wbits fed st0 t0 hdr its0 p0 slid blks t ->
  zs_availout (d_strm t) < 5 * Z.of_nat fuel ->
  dst_loop fuel f mb t = (last, t') ->
  last = 0 /\ BreakM mb t' /\ exists blks', dl2_inv wbits fed st0 t0 hdr its0 p0 slid blks' t'.
Proof.
  induction fuel as [|n IH]; intros wbits fed st0 t0 hdr its0 p0 slid blks f mb t last t' Hf0 Hf4 Hmb Hi Hf E.
  - exfalso. pose proof (d2_ao _ _ _ _ _ _ _ _ _ _ Hi). cbn [Z.of_nat] in Hf. lia.
  - cbn [dst_loop] in E.
    destruct (dst_step f mb t) as [[brk l1] t1] eqn:Es.
    destruct (dst_step_mk2 wbits fed st0 t0 hdr its0 p0 slid blks f mb t brk l1 t1 Hf0 Hf4 (proj2 Hmb) Hi Es)
      as [(-> & -> & HB) | (-> & -> & Hdec)].
    + injection E as <- <-. split; [reflexivity|]. split; [exact HB | exists blks; exact Hi].
    + change (Z.eqb 0 0) with true in E. cbv iota in E.
      destruct (dst_step_l2 wbits fed st0 t0 hdr its0 p0 slid blks f mb t false 0 t1 (proj1 Hmb) Hi Es)
        as [(N & _) | [(_ & _ & dat & Hi1) | (_ & N & _)]]; [discriminate N | | discriminate N].
      apply (IH wbits fed st0 t0 hdr its0 p0 slid (blks ++ [dat]) f mb t1 last t' Hf0 Hf4 Hmb Hi1); [|exact E].
      rewrite Nat2Z.inj_succ in Hf. lia.
Qed.

(** ** 3. The bookkeeping after the loop keeps [BreakM] *)

Lemma breakm_after2 : forall wbits fed t hdr its0 slid blks1 s1 mb,
  zs_done (d_strm t) ++ zs_in (d_strm t) = fed ->
  dl2_inv wbits fed (d_strm t) t hdr its0 (slid + ls_blockstart (d_ls t)) slid blks1 s1 -> BreakM mb s1 ->
  BreakM mb (dst_highwater (dst_win_update (d_cfg t) (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) s1)).
Proof.
  intros wbits fed t hdr its0 slid blks1 s1 mb Hfed0 Hi1 HB.
  set (U := zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))).
  destruct (win_update_frame (d_cfg t) U s1) as (W1 & Wb & _).
  destruct (highwater_frame (dst_win_update (d_cfg t) U s1)) as (H1 & Ht & _ & _ & _ & _ & _ & Hss & Hbs & _).
  unfold BreakM, hv0 in *. rewrite H1, W1, Hss, Hbs, Ht, Wb.
  pose proof Hi1 as [_ _ _ _ _ _ _ _ _ Hcp1 _ _ _ _ _ _ _ Hfed1 _ _ _ _ _].
  destruct Hcp1 as (copied & Hdn1 & _ & Hcpd).
  assert (HU : U = zlen copied).
  { assert (Ein : zs_in (d_strm t) = copied ++ zs_in (d_strm s1)).
    { apply (app_inv_head (zs_done (d_strm t))). rewrite Hfed0, app_assoc, <- Hdn1. symmetry. exact Hfed1. }
    unfold U. rewrite Ein. unfold zlen. rewrite length_app. lia. }
  destruct (Z.eqb_spec U 0) as [U0|U0].
  - unfold dst_win_update. rewrite U0. cbn [Z.eqb]. exact HB.
  - rewrite (win_update_left0' (d_cfg t) U s1 U0).
    destruct Hcpd as [Hc0 | Heq].
    + exfalso. apply U0. rewrite HU, Hc0. reflexivity.
    + rewrite Heq in HB. lia.
Qed.

(** ** 4. The tail at a marker flush: one block, longer than the room, unless nothing is pending *)

(* D3 (b) (g-residue): at the state's own geometry [g] and a min_block [mb] at most w_size and pending_buf_size - 5
   (was 32768 / 65536 / mb = 32768) *)
Lemma tail_rest_mk2 : forall wbits fed flush s4 g mb haveb bst t',
  flush <> Z_NO_FLUSH -> flush <> Z_FINISH ->
  m2_open0 wbits s4 fed -> d_cfg s4 = g -> mb <= dg_w_size g -> mb <= dg_pending_buf_size g - 5 ->
  bw_out (ts_bw (d_ts s4)) = [] ->
  haveb = ls_windowsize (d_ls s4) - ls_strstart (d_ls s4) ->
  (haveb < zlen (zs_in (d_strm s4)) -> ls_blockstart (d_ls s4) <= dg_w_size g) ->
  0 <= zs_availout (d_strm s4) -> BreakM mb s4 ->
  0 < (ls_strstart (d_ls s4) - ls_blockstart (d_ls s4)) + zlen (zs_in (d_strm s4)) ->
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
  zs_availout (d_strm t') = 0.
Proof.
  intros wbits fed flush s4 g mb haveb bst t' Hf0 Hf4 Ho4 Hg4 Hmbw Hmbp Hq4 Hhb Hbs4 Ha4 HB HL4 E. subst g.
  cbv zeta in E.
  pose proof Ho4 as Ho4'.
  destruct Ho4' as (hdr & its & slid & Ins & _ & _ & _ & _ & _ & _ & _ & HD & _ & Hbs & Hla & _ & Hcfg & Hv4 & _ & _ & _
                    & Hbv4).
  destruct (dsv_parts _ _ _ _ _ (cfg0_level _ Hcfg) HD) as (_ & _ & Hwin & _).
  pose proof (wi_room _ _ _ _ Hwin) as Hroom. rewrite Hla, Z.add_0_r in Hroom.
  pose proof (wi_wsize _ _ _ _ Hwin) as Hwsz.
  pose proof (cfg0_ws_rng _ Hcfg) as Hwr. pose proof (cfg0_pbs _ Hcfg) as Hpr.
  set (have := zmin haveb (zlen (zs_in (d_strm s4)))) in E.
  assert (Hhv : 0 <= have <= ls_windowsize (d_ls s4) - ls_strstart (d_ls s4) /\ have <= zlen (zs_in (d_strm s4))).
  { unfold have. rewrite zmin_min. pose proof (zlen_nonneg0 (zs_in (d_strm s4))). lia. }
  assert (Hhave : have = Z.min haveb (zlen (zs_in (d_strm s4)))) by (unfold have; apply zmin_min).
  match type of E with context [ls_strstart (d_ls ?X) - ls_blockstart (d_ls ?X)] => set (s6 := X) in E end.
  assert (H6 : m2_open0 wbits s6 fed).
  { unfold s6. apply open0_highwater.
    destruct (Z.eqb_spec have 0) as [E0|E0].
    - exact Ho4.
    - apply tail_read_open2; [exact Ho4 | lia | lia | lia]. }
  assert (F6 : zs_availout (d_strm s6) = zs_availout (d_strm s4)
               /\ ls_blockstart (d_ls s6) = ls_blockstart (d_ls s4)
               /\ ls_strstart (d_ls s6) = ls_strstart (d_ls s4) + have
               /\ zlen (zs_in (d_strm s6)) = zlen (zs_in (d_strm s4)) - have
               /\ d_ts s6 = d_ts s4).
  { unfold s6. destruct (Z.eqb_spec have 0) as [E0|E0]; cbv iota.
    - match goal with |- context [if ?c then _ else _] => destruct c end;
        cbn [d_strm d_ls d_ts setD_ls ls_blockstart ls_strstart setL_highwater]; repeat split; try reflexivity; lia.
    - destruct (in_part s4 have ltac:(lia) ltac:(lia) (wi_inbytes _ _ _ _ Hwin)) as (_ & _ & Ri & _ & _ & _ & Ra).
      assert (Hsk : zlen (skipn (Z.to_nat have) (zs_in (d_strm s4))) = zlen (zs_in (d_strm s4)) - have)
        by (unfold zlen in *; rewrite length_skipn; lia).
      match goal with |- context [if ?c then _ else _] => destruct c end;
        cbn [d_strm d_ls d_ts setD_ls setD_strm ls_blockstart ls_strstart setL_highwater setL_insert setL_strstart
             setL_window];
        rewrite Ra, Ri, Hsk; repeat split; try reflexivity; lia. }
  clearbody s6. destruct F6 as (A6 & B6 & S6 & I6 & T6).
  assert (Hq6 : bw_out (ts_bw (d_ts s6)) = []) by (rewrite T6; exact Hq4).
  pose proof H6 as H6'.
  destruct H6' as (hdr6 & its6 & slid6 & Ins6 & _ & _ & _ & _ & _ & _ & _ & HD6 & _ & Hbs6 & Hla6 & _ & Hcfg6 & Hv6 & _).
  pose proof (wf_range _ Hv6) as Hvr6.
  set (have2a := Z.shiftr (bw_valid (ts_bw (d_ts s6)) + 42) 3) in E.
  assert (Eh2 : have2a = hv0 s4) by (unfold have2a, hv0; rewrite T6; reflexivity).
  assert (Hh2a : 5 <= have2a <= 7).
  { unfold have2a. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  set (have2 := zmin (dg_pending_buf_size (d_cfg s4) - have2a) MAX_STORED) in E.
  assert (Hh2 : have2 = Z.min (dg_pending_buf_size (d_cfg s4) - have2a) 65535) by (unfold have2; apply zmin_min).
  assert (Hmb2 : zmin have2 (dg_w_size (d_cfg s4)) = Z.min have2 (dg_w_size (d_cfg s4))) by apply zmin_min.
  (* the writer bound: a header of at most 6 bytes, or 2 * w_size <= pending_buf_size *)
  assert (Hh6 : bw_valid (ts_bw (d_ts s4)) <= 13 -> have2a <= 6).
  { intros Hb. unfold have2a. rewrite T6, Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite T6 in Hvr6.
    Z.div_mod_to_equations. lia. }
  assert (Hmbh : mb - 1 <= have2).
  { rewrite Hh2. destruct Hbv4 as [Hb | Hb]; [pose proof (Hh6 Hb) |]; lia. }
  set (left := ls_strstart (d_ls s6) - ls_blockstart (d_ls s6)) in E.
  match type of E with context [if ?c then _ else (NeedMore, s6)] => destruct c eqn:Ec end.
  2:{ (* no block: impossible at a marker flush with something pending *)
      exfalso. apply orb_false_iff in Ec. destruct Ec as [Ec1 Ec2]. apply Z.leb_gt in Ec1.
      replace (Z.eqb flush Z_FINISH) with false in Ec2 by (symmetry; apply Z.eqb_neq; exact Hf4).
      replace (Z.eqb flush Z_NO_FLUSH) with false in Ec2 by (symmetry; apply Z.eqb_neq; exact Hf0).
      cbn [negb] in Ec2. rewrite orb_false_r, andb_true_r in Ec2.
      apply andb_false_iff in Ec2. destruct Ec2 as [Ec2|Ec2].
      - apply andb_false_iff in Ec2. destruct Ec2 as [Ec2|Ec2].
        + apply negb_false_iff, Z.eqb_eq in Ec2.
          destruct (Z.lt_ge_cases haveb (zlen (zs_in (d_strm s4)))) as [Hc|Hc].
          * pose proof (Hbs4 Hc). unfold left in Ec2. lia.
          * unfold left in Ec2. lia.
        + apply Z.eqb_neq in Ec2.
          assert (Hhb' : haveb < zlen (zs_in (d_strm s4))) by lia.
          pose proof (Hbs4 Hhb'). unfold left in Ec1. lia.
      - apply Z.leb_gt in Ec2. lia. }
  set (len := zmin left have2) in E.
  set (dat := win_take (ls_window (d_ls s6)) (ls_blockstart (d_ls s6)) len) in E.
  set (last := if (flush =? Z_FINISH) && (zlen (zs_in (d_strm s6)) =? 0) && (len =? left) then 1 else 0) in E.
  assert (Hlen : 0 <= len <= left /\ len <= have2) by (unfold len; rewrite zmin_min; unfold left; lia).
  assert (Hlen2 : len = Z.min left have2) by (unfold len; apply zmin_min).
  assert (Hzd : zlen dat = len) by (unfold dat; apply M1L0QuietW.wt_len; lia).
  injection E as _ <-.
  match goal with |- context [flush_pending ?X] => set (s7 := X) end.
  assert (Hv7 : bw_valid (ts_bw (d_ts s7)) = 0) by (unfold s7; cbn [d_ts setD_ts]; exact (proj1 (st_hdr_vb dat len last (d_ts s6)))).
  assert (Ha7 : zs_availout (d_strm s7) = zs_availout (d_strm s4)) by exact A6.
  assert (Hz7 : have2a + len <= zlen (bw_out (ts_bw (d_ts s7)))).
  { unfold s7. cbn [d_ts setD_ts]. rewrite st_len, Hzd, (st_hdr_len last (d_ts s6) Hq6 Hvr6). fold have2a. lia. }
  (* the block covers the room (D3 (b): at least the room, so the drain may end exactly at 0) *)
  assert (Hroom7 : zs_availout (d_strm s4) <= have2a + len).
  { unfold BreakM in HB. rewrite <- Eh2 in HB.
    destruct (Z.lt_ge_cases haveb (zlen (zs_in (d_strm s4)))) as [Hc|Hc].
    - pose proof (Hbs4 Hc). unfold left in Hlen2. lia.
    - unfold left in Hlen2. lia. }
  apply (fp_fill_le s7 Hv7); lia.
Qed.

(* D3 (b) (g-residue): [mb] deflate_stored's min_block, at most w_size and pending_buf_size - 5 (was 32768) *)
Theorem dst_tail_mk2 : forall wbits fed f g mb t bst t', f <> Z_NO_FLUSH -> f <> Z_FINISH ->
  d_cfg t = g -> mb <= dg_w_size g -> mb <= dg_pending_buf_size g - 5 -> m2_open0 wbits t fed ->
  bw_out (ts_bw (d_ts t)) = [] -> 0 <= zs_availout (d_strm t) -> BreakM mb t ->
  dst_tail f g t = (bst, t') -> bst = BlockDone \/ zs_availout (d_strm t') = 0.
Proof.
  intros wbits fed f g mb t bst t' Hf0 Hf4 Hg Hmbw Hmbp Ho Hq Ha HB E. subst g.
  pose proof Ho as Ho'.
  destruct Ho' as (hdr0 & its0 & slid0 & Ins0 & _ & _ & _ & _ & _ & _ & _ & HD & _ & Hbs & Hla & _ & Hcfg & _).
  destruct (dsv_parts _ _ _ _ _ (cfg0_level _ Hcfg) HD) as (_ & _ & Hwin & _).
  pose proof (wi_room _ _ _ _ Hwin) as Hroom. rewrite Hla, Z.add_0_r in Hroom.
  pose proof (wi_wsize _ _ _ _ Hwin) as Hwsz.
  pose proof (cfg0_ws_rng _ Hcfg) as Hwr.
  unfold dst_tail in E.
  match type of E with context [if ?c then (BlockDone, t) else _] => destruct c eqn:Ebd end.
  { cbv iota in E. injection E as <- _. left. reflexivity. }
  cbv iota in E. right.
  (* something is pending *)
  assert (HL : 0 < (ls_strstart (d_ls t) - ls_blockstart (d_ls t)) + zlen (zs_in (d_strm t))).
  { replace (Z.eqb f Z_FINISH) with false in Ebd by (symmetry; apply Z.eqb_neq; exact Hf4).
    replace (Z.eqb f Z_NO_FLUSH) with false in Ebd by (symmetry; apply Z.eqb_neq; exact Hf0).
    cbn [negb andb] in Ebd. pose proof (zlen_nonneg0 (zs_in (d_strm t))) as Hz0.
    apply andb_false_iff in Ebd. destruct Ebd as [Ebd|Ebd]; apply Z.eqb_neq in Ebd; lia. }
  match type of E with context [if (?a <? ?b) && (dg_w_size (d_cfg t) <=? ?c) then _ else _] =>
    destruct ((a <? b) && (dg_w_size (d_cfg t) <=? c)) eqn:Esl end.
  - (* the slide *)
    apply andb_prop in Esl. destruct Esl as [_ Esl]. apply Z.leb_le in Esl.
    cbv zeta in E. cbn [fst snd andb] in E.
    match type of E with context [read_buf (d_wrap ?S4) _ (d_strm ?S4)] =>
      refine (tail_rest_mk2 wbits fed f S4 (d_cfg t) mb _ bst t' Hf0 Hf4 _ _ Hmbw Hmbp _ _ _ _ _ _ E) end.
    + exact (tail_slide_open2 wbits t fed Ho Esl).
    + reflexivity.
    + cbn [d_ts setD_ts setD_ls].
      destruct (ts_matches (d_ts t) <? 2); cbn [ts_bw set_matches]; exact Hq.
    + cbn [d_ls setD_ts setD_ls].
      destruct (ls_strstart (d_ls t) - dg_w_size (d_cfg t) <? _); cbn [ls_windowsize ls_strstart setL_insert
        setL_strstart setL_blockstart setL_window]; lia.
    + intros _. cbn [d_ls setD_ts setD_ls].
      destruct (ls_strstart (d_ls t) - dg_w_size (d_cfg t) <? _); cbn [ls_blockstart setL_insert setL_strstart
        setL_blockstart setL_window]; lia.
    + exact Ha.
    + unfold BreakM, hv0 in *. cbn [d_ls d_strm d_ts setD_ts setD_ls].
      destruct (ts_matches (d_ts t) <? 2); cbn [ts_bw set_matches];
      destruct (ls_strstart (d_ls t) - dg_w_size (d_cfg t) <? _); cbn [ls_blockstart ls_strstart setL_insert
        setL_strstart setL_blockstart setL_window]; lia.
    + cbn [d_ls d_strm setD_ts setD_ls].
      destruct (ls_strstart (d_ls t) - dg_w_size (d_cfg t) <? _); cbn [ls_blockstart ls_strstart setL_insert
        setL_strstart setL_blockstart setL_window]; lia.
  - (* no slide *)
    cbv zeta in E. cbn [fst snd andb] in E. cbv iota in E.
    match type of E with context [read_buf (d_wrap ?S4) _ (d_strm ?S4)] =>
      refine (tail_rest_mk2 wbits fed f S4 (d_cfg t) mb _ bst t' Hf0 Hf4 _ _ Hmbw Hmbp _ _ _ _ _ _ E) end.
    + destruct Ho as (h & i & s & I & H). exists h, i, s, I. exact H.
    + reflexivity.
    + exact Hq.
    + reflexivity.
    + cbn [d_ls d_strm setD_ts setD_ls]. intros Hlt.
      apply andb_false_iff in Esl. destruct Esl as [E1|E1]; [apply Z.ltb_ge in E1; lia | apply Z.leb_gt in E1; lia].
    + exact Ha.
    + exact HB.
    + exact HL.
Qed.

(** ** 5. deflate_stored at a marker flush: BlockDone, or no room left *)

Theorem stored_mk2 : forall wbits fed f t bst t', f <> Z_NO_FLUSH -> f <> Z_FINISH ->
  m2_open0 wbits t fed -> bw_out (ts_bw (d_ts t)) = [] -> 0 <= zs_availout (d_strm t) ->
  deflate_stored f t = (bst, t') -> bst = BlockDone \/ zs_availout (d_strm t') = 0.
Proof.
  intros wbits fed f t bst t' Hf0 Hf4 Ho Hq Hao E.
  pose proof Ho as Ho'. apply m2_open0_w_iff in Ho'. destruct Ho' as (hdr & its & slid & Ins & Hw0).
  pose proof Hw0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfed0 & Hcfg & Hwf & _).
  (* D3 (b) (g-residue): min_block = min(pending_buf_size - 5, w_size) (was 32768) *)
  unfold deflate_stored in E. cbv zeta in E.
  destruct (cfg0_mb _ Hcfg) as (Hmb & Hmbw & Hmbp). pose proof (cfg0_ws_rng _ Hcfg) as Hwr.
  set (mb := zmin (dg_pending_buf_size (d_cfg t) - 5) (dg_w_size (d_cfg t))) in E, Hmb, Hmbw, Hmbp.
  pose proof (dl2_of_open0 _ _ _ _ _ _ _ Hw0 Hq) as Hi.
  destruct (dst_loop (Z.to_nat (zs_availout (d_strm t) / 5) + 3) f mb t) as [last0 s1] eqn:El.
  pose proof (dst_loop_valid (Z.to_nat (zs_availout (d_strm t) / 5) + 3) f mb t
                ltac:(pose proof (wf_range _ Hwf); lia)) as Hbv1.
  rewrite El in Hbv1. cbn [fst snd] in E, Hbv1.
  assert (Hfuel : zs_availout (d_strm t) < 5 * Z.of_nat (Z.to_nat (zs_availout (d_strm t) / 5) + 3)).
  { rewrite Nat2Z.inj_add, Z2Nat.id by (apply Z.div_pos; lia). change (Z.of_nat 3) with 3.
    pose proof (Z.div_mod (zs_availout (d_strm t)) 5 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (zs_availout (d_strm t)) 5 ltac:(lia)) as Hmd. lia. }
  assert (Hmb6 : 0 < mb <= 65535) by lia.
  destruct (dst_loop_mk2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf0 Hf4 Hmb6 Hi Hfuel El) as (-> & HB & blks1 & Hi1).
  change (negb (0 =? 0)) with false in E. cbv iota in E.
  destruct (win_update_l2 wbits fed t hdr its slid Ins blks1 s1 _ Hw0 Hi1 eq_refl Hbv1) as (Ho3 & Hq3).
  assert (Cf3 : d_cfg (dst_highwater (dst_win_update (d_cfg t) (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1)))
                  s1)) = d_cfg t).
  { destruct (win_update_frame (d_cfg t) (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) s1)
      as (_ & _ & A3 & _).
    destruct (highwater_frame (dst_win_update (d_cfg t) (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) s1))
      as (_ & _ & B3 & _).
    rewrite B3, A3. exact (d2_cf _ _ _ _ _ _ _ _ _ _ Hi1). }
  assert (Ha3 : 0 <= zs_availout (d_strm (dst_highwater (dst_win_update (d_cfg t)
                  (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) s1)))).
  { destruct (win_update_frame (d_cfg t) (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) s1)
      as (A3 & _).
    destruct (highwater_frame (dst_win_update (d_cfg t) (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) s1))
      as (B3 & _).
    rewrite B3, A3. exact (d2_ao _ _ _ _ _ _ _ _ _ _ Hi1). }
  pose proof (breakm_after2 wbits fed t hdr its slid blks1 s1 mb Hfed0 Hi1 HB) as HB3.
  exact (dst_tail_mk2 wbits fed f (d_cfg t) mb _ bst t' Hf0 Hf4 Cf3 Hmbw Hmbp Ho3 Hq3 Ha3 HB3 E).
Qed.
