(** * J2M1.M1L0Fin2 — FIN2 at level 0: a Z_FINISH call with room returns Z_STREAM_END, or Z_OK with no room left
      (       ,           ;          , pc-inflate        item 2; on pc-inflate's level-0 files, unchanged)

    deflate_stored answers need_more / finish_started at Z_FINISH only with the room used up:
    - the copy loop stops at Z_FINISH only for want of room: [BreakF] (fewer than 5 bytes of room, or room - 5 under
      min_block and under the data left), and fuel never runs out, because each trip that does not end the loop
      takes at least 5 + min_block bytes of room ([dst_step_fin], [dst_loop_fin]);
    - the bookkeeping after the loop keeps [BreakF]: copied input leaves no window data behind ([dl_cp]);
    - the tail then writes one block whose 5-byte header and data are more than the room, so its drain fills it
      ([tail_rest_fill], [dst_tail_fill], [stored_fill]).
    From there [run_fill] and the per-state calls give M1Quiet's [quiet_at m1_inv0] ([m1_quiet0_s]), the strong form
    pc-inflate's [m1_quiet0] weakened; then FIN2 ([m1_fin2_l0]), M1_fin2 at every configuration ([m1_fin2_whole]),
    and M1Junk's calls at level 0 given the level-0 junk start ([m1_calls_junk_l0_of]). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Checksum plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Bits plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.DeflateSpec plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.DeclIface plain_halts.ZRepro plain_halts.SwWin plain_halts.SwTally plain_halts.SwInv plain_halts.SwEv plain_halts.SwStep plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZReproL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session plain_halts.J2M1.M1Trail plain_halts.J2M1.M1Init plain_halts.J2M1.M1Hdr plain_halts.J2M1.M1Entry plain_halts.J2M1.M1Run plain_halts.J2M1.M1Status plain_halts.J2M1.M1Keep
  plain_halts.J2M1.M1Close ubsan_halts.J2M1.M1End plain_halts.J2M1.M1Tail plain_halts.J2M1.M1ClsHR plain_halts.J2M1.M1L0Session plain_halts.J2M1.M1L0Dec plain_halts.J2M1.M1L0Frame plain_halts.J2M1.M1L0Step plain_halts.J2M1.M1L0Trip plain_halts.J2M1.M1L0Loop plain_halts.J2M1.M1L0Win plain_halts.J2M1.M1L0Tail plain_halts.J2M1.M1L0Close
  plain_halts.J2M1.M1L0Start ubsan_halts.J2M1.M1L0Run ubsan_halts.J2M1.M1L0Quiet.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.J2M1.M1Quiet ubsan_halts.J2M1.M1QuietCode ubsan_halts.J2M1.M1QuietW ubsan_halts.J2M1.M1L0QuietW ubsan_halts.J2M1.M1Junk.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The drain that fills the room *)

Lemma fp_fill : forall s, bw_valid (ts_bw (d_ts s)) = 0 -> 0 <= zs_availout (d_strm s) ->
  zs_availout (d_strm s) < zlen (bw_out (ts_bw (d_ts s))) -> zs_availout (d_strm (flush_pending s)) = 0.
Proof.
  intros s Hv Ha Hlt. unfold flush_pending, tr_flush_bits. cbv zeta.
  rewrite (bwf0 _ Hv). cbn [ts_bw set_bw].
  destruct (Z.ltb_spec (zs_availout (d_strm s)) (zlen (bw_out (ts_bw (d_ts s))))) as [_|Hge]; [|lia].
  destruct (Z.eqb_spec (zs_availout (d_strm s)) 0) as [E0|E0];
    cbn [d_strm d_ts setD_ts setD_strm set_bw ts_bw zs_availout setZ_out setZ_availout setZ_totalout]; lia.
Qed.

(** ** 2. The copy loop at Z_FINISH stops only for want of room *)

(* D3 (b) (g-residue): at deflate_stored's min_block [mb] (was 32768) *)
Definition BreakF (mb : Z) (s : DSt) : Prop :=
  zs_availout (d_strm s) < 5
  \/ (zs_availout (d_strm s) - 5 < mb
      /\ zs_availout (d_strm s) - 5 < (ls_strstart (d_ls s) - ls_blockstart (d_ls s)) + zlen (zs_in (d_strm s))).

(* D3 (b) (g-residue): a trip that does not end the loop takes at least 5 + mb bytes of room (was 32773) *)
Lemma dst_step_fin : forall wbits fed st0 hdr slid blks mb t brk last t',
  mb <= 65535 -> dl_inv wbits fed st0 hdr slid blks t ->
  dst_step Z_FINISH mb t = (brk, last, t') ->
  (brk = true /\ t' = t /\ BreakF mb t)
  \/ (brk = false /\ last = 0 /\ zs_availout (d_strm t') + 5 + mb <= zs_availout (d_strm t))
  \/ (brk = false /\ last = 1).
Proof.
  intros wbits fed st0 hdr slid blks mb t brk last t' Hmb6 Hi E.
  pose proof Hi as [Hh Hst Hwr Hcfg Hout Hq Hv Hb Hok Hwin Hcp Hbs Hla Htin Hdb Hib Hck Hfed Hao].
  unfold dst_step in E. cbv zeta in E. rewrite Hv in E.
  change (Z.shiftr (0 + 42) 3) with 5 in E.
  destruct (Z.ltb_spec (zs_availout (d_strm t)) 5) as [Hlt|Hge].
  { injection E as <- _ <-. left. split; [reflexivity|]. split; [reflexivity|]. left. exact Hlt. }
  cbv iota in E. rewrite !zmin_min in E.
  set (left0 := ls_strstart (d_ls t) - ls_blockstart (d_ls t)) in E.
  set (avail := zlen (zs_in (d_strm t))) in E.
  set (len0 := Z.min MAX_STORED (Z.min (left0 + avail) (zs_availout (d_strm t) - 5))) in E.
  assert (Hav0 : 0 <= avail) by (unfold avail, zlen; lia).
  assert (Hl0 : 0 <= left0) by (unfold left0; lia).
  assert (Hlen0 : 0 <= len0 <= zs_availout (d_strm t) - 5) by (unfold len0, MAX_STORED; lia).
  assert (Hlen1 : len0 = Z.min 65535 (Z.min (left0 + avail) (zs_availout (d_strm t) - 5))) by reflexivity.
  match type of E with context [if ?c then (true, 0, t) else _] => destruct c eqn:Ebr end.
  { injection E as <- _ <-. left. split; [reflexivity|]. split; [reflexivity|]. right.
    change (Z_FINISH =? Z_FINISH) with true in Ebr. change (Z_FINISH =? Z_NO_FLUSH) with false in Ebr.
    cbn [negb] in Ebr. rewrite andb_false_r in Ebr. cbn [orb] in Ebr.
    apply andb_prop in Ebr. destruct Ebr as [E1 E2]. apply Z.ltb_lt in E1.
    apply negb_true_iff, Z.eqb_neq in E2.
    fold left0 avail. lia. }
  set (last0 := if (Z_FINISH =? Z_FINISH) && (len0 =? left0 + avail) then 1 else 0) in E.
  assert (Hl01 : (last0 = 1) \/ (last0 = 0 /\ len0 <> left0 + avail)).
  { unfold last0. change (Z_FINISH =? Z_FINISH) with true. cbn [andb].
    destruct (Z.eqb_spec len0 (left0 + avail)); [left; reflexivity | right; split; [reflexivity | assumption]]. }
  assert (Hlast : last0 = 0 \/ last0 = 1) by (destruct Hl01 as [-> | [-> _]]; [right | left]; reflexivity).
  destruct (st_hdr5 last0 (d_ts t) len0 Hq Hv Hb Hlast) as (Eh & Vh & Bh).
  set (ts2 := set_bw {| bw_out := patch_len4 len0 (bw_out (ts_bw (tr_stored_block [] 0 last0 (d_ts t))));
                        bw_buf := bw_buf (ts_bw (tr_stored_block [] 0 last0 (d_ts t)));
                        bw_valid := bw_valid (ts_bw (tr_stored_block [] 0 last0 (d_ts t))) |}
                      (tr_stored_block [] 0 last0 (d_ts t))) in E.
  assert (Ets2 : ts_bw ts2 = mkBW (ZReproL0.zr_stored_hdr last0 len0) 0 0).
  { unfold ts2. cbn [ts_bw set_bw]. rewrite Eh, Vh, Bh. reflexivity. }
  set (u1 := setD_ts ts2 t) in E.
  assert (Hv1 : bw_valid (ts_bw (d_ts u1)) = 0) by (unfold u1; cbn [d_ts setD_ts]; rewrite Ets2; reflexivity).
  assert (Hz5 : zlen (bw_out (ts_bw (d_ts u1))) <= zs_availout (d_strm u1)).
  { unfold u1. cbn [d_ts d_strm setD_ts]. rewrite Ets2. cbn [bw_out].
    change (zlen (ZReproL0.zr_stored_hdr last0 len0)) with 5. lia. }
  destruct (fp_all u1 Hv1 Hz5) as (_ & _ & A1).
  set (s1 := flush_pending u1) in E, A1.
  change (d_strm u1) with (d_strm t) in A1. change (d_ts u1) with ts2 in A1. rewrite Ets2 in A1.
  cbn [bw_out] in A1. change (zlen (ZReproL0.zr_stored_hdr last0 len0)) with 5 in A1.
  set (left := Z.min left0 len0) in E.
  assert (Hlf : 0 <= left <= len0) by (unfold left; lia).
  assert (Hlfe : left = Z.min left0 len0) by reflexivity.
  injection E as <- <- <-.
  destruct Hl01 as [L1 | (L0 & Hne)].
  { right. right. split; [reflexivity | exact L1]. }
  right. left. split; [reflexivity|]. split; [exact L0|].
  (* a trip that does not end the loop moves at least min_block bytes *)
  assert (Hbig : mb <= len0).
  { change (Z_FINISH =? Z_FINISH) with true in Ebr. change (Z_FINISH =? Z_NO_FLUSH) with false in Ebr.
    cbn [negb] in Ebr. rewrite andb_false_r in Ebr. cbn [orb] in Ebr.
    apply andb_false_iff in Ebr. destruct Ebr as [E1 | E1].
    - apply Z.ltb_ge in E1. exact E1.
    - apply negb_false_iff, Z.eqb_eq in E1. exfalso. exact (Hne E1). }
  destruct (Z.eqb_spec left0 0) as [EL0|EL0]; cbv iota.
  - destruct (Z.eqb_spec len0 0); cbv iota;
      cbn [d_strm setD_strm setD_ls setZ_out setZ_availout setZ_totalout zs_availout]; rewrite ?rb_av; lia.
  - destruct (Z.eqb_spec (len0 - left) 0); cbv iota;
      cbn [d_strm setD_strm setD_ls setZ_out setZ_availout setZ_totalout zs_availout]; rewrite ?rb_av;
      cbn [d_strm setD_strm setD_ls setZ_out setZ_availout setZ_totalout zs_availout]; lia.
Qed.

(* D3 (b) (g-residue): at any min_block [mb] > 0; each trip that does not end the loop takes at least 5 bytes, so
   fuel avail_out / 5 + 3 never runs out (was 32773 * fuel at mb = 32768) *)
Lemma dst_loop_fin : forall fuel wbits fed st0 hdr slid blks mb t last t',
  0 < mb <= 65535 -> dl_inv wbits fed st0 hdr slid blks t ->
  zs_availout (d_strm t) < 5 * Z.of_nat fuel ->
  dst_loop fuel Z_FINISH mb t = (last, t') ->
  last = 1 \/ (last = 0 /\ BreakF mb t' /\ exists blks', dl_inv wbits fed st0 hdr slid blks' t').
Proof.
  induction fuel as [|f IH]; intros wbits fed st0 hdr slid blks mb t last t' Hmb Hi Hf E.
  - exfalso. pose proof (dl_ao _ _ _ _ _ _ _ Hi). cbn [Z.of_nat] in Hf. lia.
  - cbn [dst_loop] in E.
    destruct (dst_step Z_FINISH mb t) as [[brk l1] t1] eqn:Es.
    destruct (dst_step_fin wbits fed st0 hdr slid blks mb t brk l1 t1 (proj2 Hmb) Hi Es)
      as [(-> & -> & HB) | [(-> & -> & Hdec) | (-> & ->)]].
    + injection E as <- <-. right. split; [reflexivity|]. split; [exact HB | exists blks; exact Hi].
    + change (Z.eqb 0 0) with true in E. cbv iota in E.
      destruct (dst_step_l0 wbits fed st0 hdr slid blks Z_FINISH mb t false 0 t1 (or_intror eq_refl) (proj1 Hmb) Hi Es)
        as [(N & _) | [(_ & _ & dat & Hi1) | (_ & N & _)]]; [discriminate N | | discriminate N].
      apply (IH wbits fed st0 hdr slid (blks ++ [dat]) mb t1 last t' Hmb Hi1); [|exact E].
      rewrite Nat2Z.inj_succ in Hf. lia.
    + change (Z.eqb 1 0) with false in E. cbv iota in E. injection E as <- _. left. reflexivity.
Qed.

(** ** 3. The bookkeeping after the loop keeps [BreakF] *)

Lemma win_update_left0 : forall g used s, used <> 0 ->
  ls_blockstart (d_ls (dst_win_update g used s)) = ls_strstart (d_ls (dst_win_update g used s)).
Proof.
  intros g used s H. unfold dst_win_update. rewrite (proj2 (Z.eqb_neq _ _) H). cbv zeta.
  cbn [d_ls setD_ts setD_ls ls_blockstart ls_strstart setL_blockstart]. reflexivity.
Qed.

Lemma breakf_after : forall wbits fed t hdr slid blks1 s1 mb,
  zs_done (d_strm t) ++ zs_in (d_strm t) = fed ->
  dl_inv wbits fed (d_strm t) hdr slid blks1 s1 -> BreakF mb s1 ->
  BreakF mb (dst_highwater (dst_win_update (d_cfg t) (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) s1)).
Proof.
  intros wbits fed t hdr slid blks1 s1 mb Hfed0 Hi1 HB.
  set (U := zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))).
  destruct (win_update_frame (d_cfg t) U s1) as (W1 & _).
  destruct (highwater_frame (dst_win_update (d_cfg t) U s1)) as (H1 & _ & _ & _ & _ & _ & _ & Hss & Hbs & _).
  unfold BreakF in *. rewrite H1, W1, Hss, Hbs.
  pose proof Hi1 as [_ _ _ _ _ _ _ _ _ _ Hcp1 _ _ _ _ _ _ Hfed1 _].
  destruct Hcp1 as (copied & Hdn1 & _ & Hcpd).
  assert (HU : U = zlen copied).
  { assert (Ein : zs_in (d_strm t) = copied ++ zs_in (d_strm s1)).
    { apply (app_inv_head (zs_done (d_strm t))). rewrite Hfed0, app_assoc, <- Hdn1. symmetry. exact Hfed1. }
    unfold U. rewrite Ein. unfold zlen. rewrite length_app. lia. }
  destruct (Z.eqb_spec U 0) as [U0|U0].
  - unfold dst_win_update. rewrite U0. cbn [Z.eqb]. exact HB.
  - rewrite (win_update_left0 (d_cfg t) U s1 U0).
    destruct Hcpd as [Hc0 | Heq].
    + exfalso. apply U0. rewrite HU, Hc0. reflexivity.
    + rewrite Heq in HB. lia.
Qed.

(** ** 4. The tail at Z_FINISH writes one block, longer than the room *)

(* D3 (b) (g-residue): at the state's own geometry [g] and a min_block [mb] at most w_size and pending_buf_size - 5
   (was 32768 / 65536 / mb = 32768) *)
Lemma tail_rest_fill : forall wbits fed flush s4 g mb haveb bst t',
  flush = Z_FINISH ->
  m1_open0 wbits s4 fed -> d_cfg s4 = g -> mb <= dg_w_size g -> mb <= dg_pending_buf_size g - 5 ->
  haveb = ls_windowsize (d_ls s4) - ls_strstart (d_ls s4) ->
  (haveb < zlen (zs_in (d_strm s4)) -> ls_blockstart (d_ls s4) <= dg_w_size g) ->
  0 <= zs_availout (d_strm s4) -> BreakF mb s4 ->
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
  intros wbits fed flush s4 g mb haveb bst t' Hfl Ho4 Hg4 Hmbw Hmbp Hhb Hbs4 Ha4 HB E. subst flush g.
  cbv zeta in E.
  destruct (open0_facts _ _ _ Ho4) as (hdr & blks & slid & _ & _ & _ & _ & _ & _ & _ & _ & Hwin & Hbs
                                      & _ & _ & _ & Hcfg4 & _ & Hroom & Hwsz & _).
  pose proof (cfg0_ws_rng _ Hcfg4) as Hwr. pose proof (cfg0_pbs _ Hcfg4) as Hpr.
  set (have := zmin haveb (zlen (zs_in (d_strm s4)))) in E.
  assert (Hhv : 0 <= have <= ls_windowsize (d_ls s4) - ls_strstart (d_ls s4) /\ have <= zlen (zs_in (d_strm s4))).
  { unfold have. rewrite zmin_min. pose proof (zlen_nonneg0 (zs_in (d_strm s4))). lia. }
  assert (Hhave : have = Z.min haveb (zlen (zs_in (d_strm s4)))) by (unfold have; apply zmin_min).
  match type of E with context [ls_strstart (d_ls ?X) - ls_blockstart (d_ls ?X)] => set (s6 := X) in E end.
  assert (H6 : m1_open0 wbits s6 fed).
  { unfold s6. apply open0_highwater.
    destruct (Z.eqb_spec have 0) as [E0|E0].
    - exact Ho4.
    - apply tail_read_open; [exact Ho4 | lia | lia | lia]. }
  assert (F6 : zs_availout (d_strm s6) = zs_availout (d_strm s4)
               /\ ls_blockstart (d_ls s6) = ls_blockstart (d_ls s4)
               /\ ls_strstart (d_ls s6) = ls_strstart (d_ls s4) + have
               /\ zlen (zs_in (d_strm s6)) = zlen (zs_in (d_strm s4)) - have).
  { unfold s6. destruct (Z.eqb_spec have 0) as [E0|E0]; cbv iota.
    - match goal with |- context [if ?c then _ else _] => destruct c end;
        cbn [d_strm d_ls setD_ls ls_blockstart ls_strstart setL_highwater]; repeat split; lia.
    - destruct (in_part s4 have ltac:(lia) ltac:(lia) (wi_inbytes _ _ _ _ Hwin)) as (_ & _ & Ri & _ & _ & _ & Ra).
      assert (Hsk : zlen (skipn (Z.to_nat have) (zs_in (d_strm s4))) = zlen (zs_in (d_strm s4)) - have)
        by (unfold zlen in *; rewrite length_skipn; lia).
      match goal with |- context [if ?c then _ else _] => destruct c end;
        cbn [d_strm d_ls setD_ls setD_strm ls_blockstart ls_strstart setL_highwater setL_insert setL_strstart
             setL_window];
        rewrite Ra, Ri, Hsk; repeat split; lia. }
  clearbody s6. destruct F6 as (A6 & B6 & S6 & I6).
  destruct (open0_facts _ _ _ H6) as (hdr6 & blks6 & slid6 & _ & _ & _ & _ & Hv6 & Hb6 & _ & _ & Hwin6 & Hbs6
                                      & Hla6 & _ & _ & _ & Hdn6 & _ & _ & Hsl6).
  rewrite Hv6 in E. change (Z.shiftr (0 + 42) 3) with 5 in E.
  set (have2 := zmin (dg_pending_buf_size (d_cfg s4) - 5) MAX_STORED) in E.
  assert (Hh2e : have2 = Z.min (dg_pending_buf_size (d_cfg s4) - 5) 65535) by (unfold have2; apply zmin_min).
  assert (Hmb2 : zmin have2 (dg_w_size (d_cfg s4)) = Z.min have2 (dg_w_size (d_cfg s4))) by apply zmin_min.
  set (left := ls_strstart (d_ls s6) - ls_blockstart (d_ls s6)) in E.
  assert (Hleft : left = ls_strstart (d_ls s6) - ls_blockstart (d_ls s6)) by reflexivity.
  match type of E with context [if ?c then _ else (NeedMore, s6)] => destruct c eqn:Ec end.
  2:{ (* no block: impossible at Z_FINISH *)
      exfalso. apply orb_false_iff in Ec. destruct Ec as [Ec1 Ec2]. apply Z.leb_gt in Ec1.
      change (Z.eqb Z_FINISH Z_FINISH) with true in Ec2. change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in Ec2.
      rewrite orb_true_r in Ec2. cbn [negb andb] in Ec2.
      apply andb_false_iff in Ec2. destruct Ec2 as [Ec2|Ec2].
      - apply Z.eqb_neq in Ec2.
        assert (Hhb' : haveb < zlen (zs_in (d_strm s4))) by lia.
        pose proof (Hbs4 Hhb'). lia.
      - apply Z.leb_gt in Ec2. lia. }
  set (len := zmin left have2) in E.
  set (dat := win_take (ls_window (d_ls s6)) (ls_blockstart (d_ls s6)) len) in E.
  set (last := if (Z_FINISH =? Z_FINISH) && (zlen (zs_in (d_strm s6)) =? 0) && (len =? left) then 1 else 0) in E.
  assert (Hlast : last = 0 \/ last = 1)
    by (unfold last; destruct ((Z_FINISH =? Z_FINISH) && (zlen (zs_in (d_strm s6)) =? 0) && (len =? left));
        [right | left]; reflexivity).
  assert (Hlen : 0 <= len <= left /\ len <= 65535) by (unfold len; rewrite zmin_min; lia).
  assert (Hlen2 : len = Z.min left have2) by (unfold len; apply zmin_min).
  assert (Ed : dat = firstn (Z.to_nat len) (skipn (Z.to_nat (slid6 + ls_blockstart (d_ls s6))) (zs_done (d_strm s6)))).
  { unfold dat. apply (wininv_take (d_cfg s6) slid6 (d_ls s6) (d_strm s6)); [exact Hwin6 | lia | lia |].
    rewrite Hla6. lia. }
  assert (Hzd : zlen dat = len).
  { rewrite Ed. unfold zlen. rewrite length_firstn, length_skipn. unfold zlen in Hdn6. lia. }
  assert (Hok1 : st_blk_ok dat).
  { split; [lia|]. rewrite Ed. apply forall_firstn, forall_skipn. exact (wi_bytes _ _ _ _ Hwin6). }
  assert (Etr : tr_stored_block dat len last (d_ts s6) = tr_stored_block dat (zlen dat) last (d_ts s6))
    by (rewrite Hzd; reflexivity).
  destruct (tr_stored_emit dat last (d_ts s6) Hv6 Hb6 Hlast Hok1) as (Eo & Ev & _).
  rewrite <- Etr in Eo, Ev.
  injection E as _ <-.
  match goal with |- context [flush_pending ?X] => set (s7 := X) end.
  assert (Hv7 : bw_valid (ts_bw (d_ts s7)) = 0) by exact Ev.
  assert (Ha7 : zs_availout (d_strm s7) = zs_availout (d_strm s4)) by exact A6.
  assert (Hz7 : 5 + len <= zlen (bw_out (ts_bw (d_ts s7)))).
  { change (5 + len <= zlen (bw_out (ts_bw (tr_stored_block dat len last (d_ts s6))))). rewrite Eo.
    unfold zlen. rewrite length_app, st_enc_length. unfold zlen in Hzd. lia. }
  (* the block is longer than the room *)
  assert (Hroom7 : zs_availout (d_strm s4) < 5 + len).
  { unfold BreakF in HB.
    destruct (Z.lt_ge_cases haveb (zlen (zs_in (d_strm s4)))) as [Hc|Hc].
    - pose proof (Hbs4 Hc). lia.
    - lia. }
  apply (fp_fill s7 Hv7); lia.
Qed.

(* D3 (b) (g-residue): [g] is the state's own configuration, [mb] deflate_stored's min_block (was [m1_cfg0 g] at
   gzio's geometry, mb = 32768) *)
Theorem dst_tail_fill : forall wbits fed g mb t bst t', d_cfg t = g -> mb <= dg_w_size g ->
  mb <= dg_pending_buf_size g - 5 -> m1_open0 wbits t fed ->
  0 <= zs_availout (d_strm t) -> BreakF mb t ->
  dst_tail Z_FINISH g t = (bst, t') -> zs_availout (d_strm t') = 0.
Proof.
  intros wbits fed g mb t bst t' Hg Hmbw Hmbp Ho Ha HB E. subst g.
  destruct (open0_facts _ _ _ Ho) as (hdr & blks & slid & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hbs
                                      & _ & _ & _ & _ & _ & Hroom & Hwsz & _).
  unfold dst_tail in E.
  change (negb (Z_FINISH =? Z_NO_FLUSH) && negb (Z_FINISH =? Z_FINISH)) with false in E.
  cbn [andb] in E. cbv iota in E.
  match type of E with context [if (?a <? ?b) && (dg_w_size (d_cfg t) <=? ?c) then _ else _] =>
    destruct ((a <? b) && (dg_w_size (d_cfg t) <=? c)) eqn:Esl end.
  - (* the slide *)
    apply andb_prop in Esl. destruct Esl as [_ Esl]. apply Z.leb_le in Esl.
    cbv zeta in E. cbn [fst snd andb] in E.
    match type of E with context [read_buf (d_wrap ?S4) _ (d_strm ?S4)] =>
      refine (tail_rest_fill wbits fed Z_FINISH S4 (d_cfg t) mb _ bst t' eq_refl _ _ Hmbw Hmbp _ _ _ _ E) end.
    + apply tail_slide_open; [exact Ho | exact Esl |].
      destruct (ts_matches (d_ts t) <? 2); reflexivity.
    + reflexivity.
    + cbn [d_ls setD_ts setD_ls].
      destruct (ls_strstart (d_ls t) - dg_w_size (d_cfg t) <? _); cbn [ls_windowsize ls_strstart setL_insert
        setL_strstart setL_blockstart setL_window]; lia.
    + intros _. cbn [d_ls setD_ts setD_ls].
      destruct (ls_strstart (d_ls t) - dg_w_size (d_cfg t) <? _); cbn [ls_blockstart setL_insert setL_strstart
        setL_blockstart setL_window]; lia.
    + exact Ha.
    + unfold BreakF in *. cbn [d_ls d_strm setD_ts setD_ls].
      destruct (ls_strstart (d_ls t) - dg_w_size (d_cfg t) <? _); cbn [ls_blockstart ls_strstart setL_insert
        setL_strstart setL_blockstart setL_window]; lia.
  - (* no slide *)
    cbv zeta in E. cbn [fst snd andb] in E. cbv iota in E.
    match type of E with context [read_buf (d_wrap ?S4) _ (d_strm ?S4)] =>
      refine (tail_rest_fill wbits fed Z_FINISH S4 (d_cfg t) mb _ bst t' eq_refl _ _ Hmbw Hmbp _ _ _ _ E) end.
    + destruct Ho as (h & b & s & H). exists h, b, s. exact H.
    + reflexivity.
    + reflexivity.
    + cbn [d_ls d_strm setD_ts setD_ls]. intros Hlt.
      apply andb_false_iff in Esl. destruct Esl as [E1|E1]; [apply Z.ltb_ge in E1; lia | apply Z.leb_gt in E1; lia].
    + exact Ha.
    + exact HB.
Qed.

(** ** 5. deflate_stored and deflate_run at Z_FINISH: need_more / finish_started leave no room *)

Theorem stored_fill : forall wbits fed t bst t',
  m1_open0 wbits t fed -> bw_out (ts_bw (d_ts t)) = [] -> 0 <= zs_availout (d_strm t) ->
  deflate_stored Z_FINISH t = (bst, t') -> bst <> FinishDone -> zs_availout (d_strm t') = 0.
Proof.
  intros wbits fed t bst t' Ho Hq Hao E Hbst.
  pose proof Ho as (hdr0 & blks0 & slid0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfed0 & Hcfg).
  (* D3 (b) (g-residue): min_block = min(pending_buf_size - 5, w_size) (was 32768) *)
  unfold deflate_stored in E. cbv zeta in E.
  destruct (cfg0_mb _ Hcfg) as (Hmb & Hmbw & Hmbp). pose proof (cfg0_ws_rng _ Hcfg) as Hwr.
  destruct (dl_of_open0 _ _ _ Ho Hq Hao) as (hdr & slid & blks & Hi).
  set (mb := zmin (dg_pending_buf_size (d_cfg t) - 5) (dg_w_size (d_cfg t))) in E, Hmb, Hmbw, Hmbp.
  destruct (dst_loop (Z.to_nat (zs_availout (d_strm t) / 5) + 3) Z_FINISH mb t) as [last0 s1] eqn:El.
  pose proof (dst_loop_cfg (Z.to_nat (zs_availout (d_strm t) / 5) + 3) Z_FINISH mb t) as Ecf.
  rewrite El in Ecf. cbn [fst snd] in E, Ecf.
  assert (Hfuel : zs_availout (d_strm t) < 5 * Z.of_nat (Z.to_nat (zs_availout (d_strm t) / 5) + 3)).
  { rewrite Nat2Z.inj_add, Z2Nat.id by (apply Z.div_pos; lia). change (Z.of_nat 3) with 3.
    pose proof (Z.div_mod (zs_availout (d_strm t)) 5 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (zs_availout (d_strm t)) 5 ltac:(lia)) as Hmd. lia. }
  assert (Hmb6 : 0 < mb <= 65535) by lia.
  destruct (dst_loop_fin _ _ _ _ _ _ _ _ _ _ _ Hmb6 Hi Hfuel El) as [-> | (-> & HB & blks1 & Hi1)].
  - change (negb (1 =? 0)) with true in E. cbv iota in E. injection E as <- _. exfalso. exact (Hbst eq_refl).
  - change (negb (0 =? 0)) with false in E. cbv iota in E.
    destruct (win_update_l0 wbits fed (d_strm t) hdr slid blks1 s1 (d_cfg t)
                (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) Hi1 Ecf Hfed0 eq_refl) as (Ho3 & _ & Ha3).
    pose proof (breakf_after wbits fed t hdr slid blks1 s1 mb Hfed0 Hi1 HB) as HB3.
    assert (Ecf3 : d_cfg (dst_highwater (dst_win_update (d_cfg t)
                     (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) s1)) = d_cfg t).
    { destruct (win_update_frame (d_cfg t) (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) s1)
        as (_ & _ & A3 & _).
      destruct (highwater_frame (dst_win_update (d_cfg t) (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) s1))
        as (_ & _ & B3 & _).
      rewrite B3, A3. exact Ecf. }
    exact (dst_tail_fill wbits fed (d_cfg t) mb _ bst t' Ecf3 Hmbw Hmbp Ho3 Ha3 HB3 E).
Qed.

Theorem run_fill : forall wbits s fed c t1, m1_wb_ok wbits -> m1_open0 wbits s fed ->
  bw_out (ts_bw (d_ts s)) = [] -> 0 <= zs_availout (d_strm s) ->
  deflate_run Z_FINISH s = DfRet c t1 -> c = Z_STREAM_END \/ zs_availout (d_strm t1) = 0.
Proof.
  intros wbits s fed c t1 Hw Ho Hq Hao Hrun.
  pose proof Ho as (hdr0 & blks0 & slid0 & _ & Hst & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcfg).
  pose proof Hcfg as (_ & Hlv & _ & _ & _).
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  rewrite (dispatch_l0 Z_FINISH s Hlv) in Hrun.
  rewrite Hst in Hrun. change (Z.eqb BUSY_STATE FINISH_STATE) with false in Hrun.
  change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in Hrun. cbn [negb andb] in Hrun.
  rewrite orb_true_r in Hrun. cbv iota in Hrun.
  destruct (deflate_stored Z_FINISH s) as [bs sa] eqn:Eds.
  destruct (stored_q wbits fed s bs sa Ho Hq Hao Eds) as (S0 & _ & _).
  destruct bs; cbv iota zeta in Hrun.
  - (* NeedMore *)
    injection Hrun as <- <-. right.
    pose proof (stored_fill wbits fed s NeedMore sa Ho Hq Hao Eds ltac:(discriminate)) as Z0.
    match goal with |- context [if ?b then _ else _] => destruct b end; cbn [d_strm setD_lastflush]; exact Z0.
  - (* BlockDone: deflate_stored never answers it at Z_FINISH *)
    exfalso.
    destruct (deflate_stored_l0 wbits fed Z_FINISH s BlockDone sa (or_intror eq_refl) Ho Hq Hao Eds)
      as [(N & _) | ([N|N] & _)]; discriminate N.
  - (* FinishStarted *)
    injection Hrun as <- <-. right.
    pose proof (stored_fill wbits fed s FinishStarted sa Ho Hq Hao Eds ltac:(discriminate)) as Z0.
    match goal with |- context [if ?b then _ else _] => destruct b end; cbn [d_strm setD_lastflush setD_status];
      exact Z0.
  - (* FinishDone: the trailer *)
    change (negb (Z.eqb Z_FINISH Z_FINISH)) with false in Hrun. cbv iota in Hrun.
    destruct (Z.leb (d_wrap (setD_status FINISH_STATE sa)) 0).
    + injection Hrun as <- _. left. reflexivity.
    + exact (M1Quiet.trailer_quiet (setD_status FINISH_STATE sa) c t1 S0 Hrun).
Qed.

(** ** 6. One Z_FINISH call from each level-0 state, the strong form *)

Lemma quiet_open0_s : forall wbits t fed extra ao c t1, m1_wb_ok wbits -> m1_open0 wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
  deflate Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  c = Z_STREAM_END \/ zs_availout (d_strm t1) = 0.
Proof.
  intros wbits t fed extra ao c t1 Hw Ho Hex Hao H.
  pose proof (open0_ncr wbits t fed extra ao Ho Hex) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in Ho0, H.
  pose proof Ho0 as (hdr & blks & slid & _ & Hst0 & _ & _ & Hv0 & _).
  assert (Hst0' : d_status t0 <> FINISH_STATE) by (rewrite Hst0; intros E; discriminate E).
  assert (Hav0 : zs_availout (d_strm t0) = ao) by reflexivity.
  destruct (deflate_entry_nf Z_FINISH t0 c t1 (or_intror eq_refl) Hst0' ltac:(lia) H)
    as [(Hne & [(Ea & -> & ->) | (Ea & Hb)]) | (Hbw & _)].
  - (* the queue filled the room *)
    right. change (zs_availout (d_strm (flush_pending (setD_lastflush Z_FINISH t0))) = 0). exact Ea.
  - (* the queue drained, with room left: then deflate_run *)
    pose proof (open0_fp _ _ _ (open0_lastflush _ _ _ Z_FINISH Ho0)) as Ho1.
    set (s1 := flush_pending (setD_lastflush Z_FINISH t0)) in Ho1, Ea, Hb.
    assert (Hst1 : d_status s1 = BUSY_STATE) by (unfold s1; rewrite fp_status; exact Hst0).
    rewrite (body_busy Z_FINISH s1 Hst1) in Hb.
    assert (Ha1 : 0 <= zs_availout (d_strm s1)) by (apply flush_pending_avo_nonneg; change (0 <= ao); lia).
    assert (Hq1 : bw_out (ts_bw (d_ts s1)) = []) by (apply fp_drained; [exact Hv0 | change (0 <= ao); lia | exact Ea]).
    exact (run_fill wbits s1 (fed ++ extra) c t1 Hw Ho1 Hq1 Ha1 Hb).
  - (* an empty queue *)
    pose proof (deflate_fin_body t0 c t1 Hst0' ltac:(lia) Hbw H) as Hb.
    rewrite (body_busy Z_FINISH (setD_lastflush Z_FINISH t0) Hst0) in Hb.
    exact (run_fill wbits _ (fed ++ extra) c t1 Hw (open0_lastflush _ _ _ Z_FINISH Ho0) Hbw
             ltac:(change (0 <= ao); lia) Hb).
Qed.

Lemma quiet_init0_s : forall wbits t fed extra ao c t1, m1_wb_ok wbits -> m1_init0 wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
  deflate Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  c = Z_STREAM_END \/ zs_availout (d_strm t1) = 0.
Proof.
  intros wbits t fed extra ao c t1 Hw Hi Hex Hao H.
  destruct Hi as (Hst & Hwr & -> & Hin & Hdn & Hout & Hbw & Hwin & Hbs & Hla & Hck & Hcfg & Hwm).
  pose proof Hcfg as (Hgeo & Hlv & Hpbs & Hse & Hwb).
  pose proof (wi_done _ _ _ _ Hwin) as Hd. rewrite Hdn, Hla in Hd. change (zlen (@nil Z)) with 0 in Hd.
  assert (Hss : ls_strstart (d_ls t) = 0) by lia.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in H.
  assert (Hav0 : 0 < zs_availout (d_strm t0)) by exact Hao.
  assert (Hst0' : d_status t0 <> FINISH_STATE).
  { change (d_status t <> FINISH_STATE). rewrite Hst. destruct (15 <? wbits); intros E; discriminate E. }
  assert (Hbw0 : bw_out (ts_bw (d_ts t0)) = []) by (change (bw_out (ts_bw (d_ts t)) = []); rewrite Hbw; reflexivity).
  assert (Ein0 : zs_in (d_strm t0) = [] ++ extra)
    by (change (zs_in (d_strm t) ++ extra = [] ++ extra); rewrite Hin; reflexivity).
  assert (Hwin0 : WinInv (d_cfg t0) 0 (d_ls t0) (d_strm t0)).
  { destruct Hwin as [A B C D E F G I J K]. constructor; try assumption.
    change (Forall (fun b => 0 <= b < 256) (zs_in (d_strm t) ++ extra)). rewrite Hin. exact Hex. }
  pose proof (deflate_fin_body t0 c t1 Hst0' Hav0 Hbw0 H) as Hb.
  set (s0 := setD_lastflush Z_FINISH t0) in Hb.
  assert (Hwin1 : WinInv (d_cfg s0) 0 (d_ls s0) (d_strm s0)) by exact Hwin0.
  (* the header goes into the queue; a queue left after its drain filled the room *)
  assert (Hafter : forall s1, m1_open0 wbits (flush_pending s1) ([] ++ extra) ->
      bw_valid (ts_bw (d_ts s1)) = 0 -> bw_out (ts_bw (d_ts s1)) <> [] -> zs_availout (d_strm s1) = ao ->
      (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)
       then DfRet Z_OK (setD_lastflush (-1) (flush_pending s1))
       else deflate_run Z_FINISH (flush_pending s1)) = DfRet c t1 ->
      c = Z_STREAM_END \/ zs_availout (d_strm t1) = 0).
  { intros s1 Ho1 Hv1 Hne1 Ha1 Hb1.
    revert Hb1.
    destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0) eqn:Ez; cbn [negb]; intros Hb1.
    - pose proof (zlen_nil0 _ (proj1 (Z.eqb_eq _ _) Ez)) as Hq1.
      exact (run_fill wbits _ _ c t1 Hw Ho1 Hq1 (flush_pending_avo_nonneg s1 ltac:(lia)) Hb1).
    - injection Hb1 as <- <-. right. change (zs_availout (d_strm (flush_pending s1)) = 0).
      apply (M1Quiet.flush_pending_full s1 ltac:(lia)).
      intros N. rewrite N in Ez. discriminate Ez. }
  pose proof Hw as Hw3. destruct Hw3 as [Hz3 | [Hr3 | Hg3]].
  - (* zlib, every window (D1 r7) *)
    assert (Ew1 : m1_wrap wbits = 1) by (apply m1_wrap_z; lia). rewrite Ew1 in Hwr, Hck.
    replace (15 <? wbits) with false in Hst by (symmetry; apply Z.ltb_ge; lia). cbv iota in Hst.
    rewrite (body_init_z Z_FINISH s0 Hst Hwr) in Hb.
    assert (Eh : zlib_header s0
                 = setD_status BUSY_STATE (setD_strm (setZ_adler (adler32_z 0 true []) (d_strm s0))
                     (setD_ts (putShortMSB (zhw (dg_w_bits (d_cfg s0)) (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0)))
                                (d_ts s0)) s0)))
      by exact (zlib_header_eqw s0 Hss).
    apply (Hafter (zlib_header s0)); [ | | | | exact Hb].
    + rewrite <- Ein0. change (zs_in (d_strm t0)) with (zs_in (d_strm (zlib_header s0))).
      apply (hdr_open0 wbits (zlib_header s0) (hdrzw (dg_w_bits (d_cfg t)) 0 (dg_strategy (d_cfg t)))).
      * rewrite hdrzw_l0, Hwm. apply hdrzw_ok; [lia | exact Hw | lia].
      * rewrite Eh. reflexivity.
      * rewrite Eh, Ew1. exact Hwr.
      * rewrite Eh. exact Hout.
      * rewrite Eh. change (dg_level (d_cfg s0)) with (dg_level (d_cfg t)). rewrite Hlv. apply hdrzw_bw. exact Hbw.
      * rewrite Eh. exact Hdn.
      * rewrite Eh. cbn [d_cfg d_ls d_strm setD_status setD_strm setD_ts].
        apply (wininv_strm _ _ _ (d_strm s0)); [exact Hwin1 | reflexivity | reflexivity | reflexivity].
      * rewrite Eh. exact Hbs.
      * rewrite Eh. exact Hla.
      * rewrite Eh. cbn [d_strm setD_status setD_strm setD_ts]. rewrite Ew1.
        split; intros E; [|discriminate E]. cbn [zs_adler zs_done setZ_adler].
        change (zs_done (d_strm s0)) with (zs_done (d_strm t)). rewrite Hdn. symmetry. exact adler_nil_fix.
      * rewrite Eh. exact Hcfg.
    + rewrite Eh.
      change (bw_valid (ts_bw (putShortMSB (zhw (dg_w_bits (d_cfg s0)) (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0)))
                                 (d_ts t))) = 0).
      rewrite (hdrzw_bw _ _ _ (d_ts t) Hbw). reflexivity.
    + rewrite Eh.
      change (bw_out (ts_bw (putShortMSB (zhw (dg_w_bits (d_cfg s0)) (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0)))
                               (d_ts t))) <> []).
      rewrite (hdrzw_bw _ _ _ (d_ts t) Hbw). cbn [bw_out]. unfold hdrzw. discriminate.
    + rewrite Eh. reflexivity.
  - (* raw (D1 r7): no header; the run starts from BUSY_STATE with the queue empty *)
    assert (Ew1 : m1_wrap wbits = 0) by (apply m1_wrap_r; lia). rewrite Ew1 in Hwr, Hck.
    replace (15 <? wbits) with false in Hst by (symmetry; apply Z.ltb_ge; lia). cbv iota in Hst.
    rewrite (body_init_r Z_FINISH s0 Hst Hwr) in Hb.
    assert (Enop : flush_pending (setD_status BUSY_STATE s0) = setD_status BUSY_STATE s0)
      by (apply flush_pending_nop; [exact Hbw | exact (Z.lt_le_incl _ _ Hav0)]).
    assert (Ho1 : m1_open0 wbits (setD_status BUSY_STATE s0) ([] ++ extra)).
    { rewrite <- Enop, <- Ein0. change (zs_in (d_strm t0)) with (zs_in (d_strm (setD_status BUSY_STATE s0))).
      apply (hdr_open0 wbits (setD_status BUSY_STATE s0) []).
      - apply hdr_ok_raw. lia.
      - reflexivity.
      - rewrite Ew1. exact Hwr.
      - exact Hout.
      - exact Hbw.
      - exact Hdn.
      - exact Hwin1.
      - exact Hbs.
      - exact Hla.
      - rewrite Ew1. split; intros E; discriminate E.
      - exact Hcfg. }
    exact (run_fill wbits _ _ c t1 Hw Ho1 Hbw0 (Z.lt_le_incl _ _ Hav0) Hb).
  - (* gzip, every window (D1 r7) *)
    assert (Ew1 : m1_wrap wbits = 2) by (apply m1_wrap_g; lia). rewrite Ew1 in Hwr, Hck.
    replace (15 <? wbits) with true in Hst by (symmetry; apply Z.ltb_lt; lia). cbv iota in Hst.
    rewrite (body_init_g Z_FINISH s0 Hst Hwr) in Hb.
    assert (Eh : gzip_header s0
                 = setD_status BUSY_STATE (setD_ts (gzts (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0)) (d_ts s0))
                     (setD_strm (setZ_adler (crc32_z 0 true 0 []) (d_strm s0)) s0)))
      by exact (gzip_header_eq s0).
    apply (Hafter (gzip_header s0)); [ | | | | exact Hb].
    + rewrite <- Ein0. change (zs_in (d_strm t0)) with (zs_in (d_strm (gzip_header s0))).
      apply (hdr_open0 wbits (gzip_header s0) (hdrg (dg_level (d_cfg t)) (dg_strategy (d_cfg t)))).
      * apply hdrg_okw. lia.
      * rewrite Eh. reflexivity.
      * rewrite Eh, Ew1. exact Hwr.
      * rewrite Eh. exact Hout.
      * rewrite Eh. apply hdrg_bw. exact Hbw.
      * rewrite Eh. exact Hdn.
      * rewrite Eh. cbn [d_cfg d_ls d_strm setD_status setD_strm setD_ts].
        apply (wininv_strm _ _ _ (d_strm s0)); [exact Hwin1 | reflexivity | reflexivity | reflexivity].
      * rewrite Eh. exact Hbs.
      * rewrite Eh. exact Hla.
      * rewrite Eh. cbn [d_strm setD_status setD_strm setD_ts]. rewrite Ew1.
        split; intros E; [discriminate E|]. cbn [zs_adler zs_done setZ_adler].
        change (zs_done (d_strm s0)) with (zs_done (d_strm t)). rewrite Hdn. symmetry. exact crc_nil_fix.
      * rewrite Eh. exact Hcfg.
    + rewrite Eh. change (bw_valid (ts_bw (gzts (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0)) (d_ts t))) = 0).
      rewrite (hdrg_bw _ _ (d_ts t) Hbw). reflexivity.
    + rewrite Eh. change (bw_out (ts_bw (gzts (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0)) (d_ts t))) <> []).
      rewrite (hdrg_bw _ _ (d_ts t) Hbw). cbn [bw_out]. unfold hdrg. discriminate.
    + rewrite Eh. reflexivity.
Qed.

Lemma quiet_fs_s : forall t extra ao c t1, d_status t = FINISH_STATE -> zs_in (d_strm t) ++ extra = [] ->
  ls_lookahead (d_ls t) = 0 -> 0 < ao ->
  deflate Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  c = Z_STREAM_END \/ zs_availout (d_strm t1) = 0.
Proof.
  intros t extra ao c t1 Hs Hin Hla Hao E.
  destruct (M1Quiet.fs_dispok t extra ao Hs Hin Hla) as (D0 & D1).
  exact (M1Quiet.deflate_quiet (next_call_rt t (zs_in (d_strm t) ++ extra) ao) c t1 Hao
           (fun _ => Hin) (fun _ => D0) (fun _ => D1) E).
Qed.

(** M1Quiet's [quiet_at] at level 0: Z_STREAM_END, or no room left. *)
Theorem m1_quiet0_s : M1Quiet.quiet_at m1_inv0.
Proof.
  intros wbits t fed extra ao c t1 (Hw & Hst) Hx Hnd Hao E.
  destruct Hst as [Hi | [[Ho | Hc0] | [Hc | [Hf | Hd]]]].
  - exact (quiet_init0_s wbits t fed extra ao c t1 Hw Hi Hx Hao E).
  - exact (quiet_open0_s wbits t fed extra ao c t1 Hw Ho Hx Hao E).
  - pose proof Hc0 as (hdr & blks & fin & _ & Hs & _ & _ & _ & _ & _ & _ & Hla & _).
    exact (quiet_fs_s t extra ao c t1 Hs (Hnd Hs) Hla Hao E).
  - pose proof Hc as (hdr & evs0 & evf & _ & Hs & _ & Hla & _).
    exact (quiet_fs_s t extra ao c t1 Hs (Hnd Hs) Hla Hao E).
  - pose proof Hf as (_ & _ & _ & Hs & _ & Hla & _).
    exact (quiet_fs_s t extra ao c t1 Hs (Hnd Hs) Hla Hao E).
  - exfalso. exact (M1Quiet.dead_absurd wbits t fed extra Hd Hnd).
Qed.

(** ** 7. FIN2 at level 0, and the forms that close with it *)

Theorem m1_fin2_l0_at : M1QuietCode.fin2_at m1_inv0.
Proof. exact (M1QuietCode.fin2_of_quiet m1_inv0 m1_quiet0_s). Qed.

Theorem m1_fin2_l0 : M1QuietCode.rt_sess_fin2_cls m1_l0_b true.
Proof. exact (M1QuietCode.sess_fin2_cls m1_inv0 m1_ended m1_l0_b true m1_start0 m1_keep0 m1_quiet0_s). Qed.

(** FIN2 for every configuration deflateInit2 accepts, no premise. *)
Theorem m1_fin2_whole : M1QuietCode.M1_fin2.
Proof. exact (M1QuietCode.m1_fin2_all m1_fin2_l0). Qed.

(** The quiet call in M1Quiet's strong form at level 0 (session form). *)
Theorem m1_quiet_l0_s : M1Quiet.rt_sess_quiet_cls m1_l0_b true.
Proof. exact (M1Quiet.sess_quiet_cls m1_inv0 m1_ended m1_l0_b true m1_start0 m1_keep0 m1_quiet0_s). Qed.

(** M1Junk's calls at level 0, given level 0's start at the junk state (            's G2 level-0 piece). *)
Theorem m1_calls_junk_l0_of : M1Junk.sess_start_junk m1_inv0 m1_l0_b true -> M1Junk.rt_sess_calls_junk_cls m1_l0_b true.
Proof.
  intros Hs. exact (M1Junk.sess_calls_junk m1_inv0 m1_ended m1_l0_b true Hs m1_keep0 m1_quiet0_s
                      M1L0QuietW.m1_fin1_l0).
Qed.

Theorem m1_calls_junk_whole_of : M1Junk.sess_start_junk m1_inv0 m1_l0_b true -> M1Junk.M1_calls_junk.
Proof. intros Hs. exact (M1Junk.m1_calls_junk_all (m1_calls_junk_l0_of Hs)). Qed.
