(** * J2M1.M1L0QuietW — FIN1 at level 0: from a live state (not FINISH_STATE), a Z_FINISH call with room writes at
      least one byte (pc-inflate,           ;        's M1QuietW at levels 1-9 takes level 0 as a premise)

           's [M1QuietW.fin1_inv] reads M1Quiet's quiet call and [DispMono] at every state the call can reach; at
    level 0 the quiet call is M1L0Quiet's weaker one, so the level-0 form is proved here from the call's pieces:
    - [rb_out] / [wt_len]: the input read leaves the output alone; a window copy of [n] bytes has [n] bytes.
    - [dst_step_cons] / [dst_loop_cons]: the copy loop pays every byte from the room ([zlen out + avail_out] is kept),
      and keeps the wrap.
    - [tail_rest_cons] / [dst_tail_cons]: so does the tail (only its drain writes); [stored_cons].
    - [run_w0]: deflate_run at Z_FINISH from level 0's open state with an empty queue: less room if there was some
      (the trailer writes when there is room:        's [trailer_w]), and every byte paid ([trailer_cons]).
    - [fin1_open0] / [fin1_init0]; [m1_fin1_l0 : M1QuietW.fin1_at m1_inv0];
      [m1_fin1_l0s : M1QuietW.rt_sess_fin1_cls m1_l0_b true], so [M1QuietW.m1_fin1_all m1_fin1_l0s : M1_fin1]. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Checksum plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Bits plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.DeflateSpec plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.DeclIface plain_halts.ZRepro plain_halts.SwWin plain_halts.SwTally plain_halts.SwInv plain_halts.SwEv plain_halts.SwStep plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZReproL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session ubsan_agrees.J2M1.M1Trail ubsan_agrees.J2M1.M1Init ubsan_agrees.J2M1.M1Hdr plain_halts.J2M1.M1Entry ubsan_agrees.J2M1.M1Run plain_halts.J2M1.M1Status ubsan_agrees.J2M1.M1Keep
  ubsan_agrees.J2M1.M1Close ubsan_agrees.J2M1.M1End ubsan_agrees.J2M1.M1Tail plain_halts.J2M1.M1ClsHR ubsan_agrees.J2M1.M1L0Session ubsan_agrees.J2M1.M1L0Dec ubsan_agrees.J2M1.M1L0Frame ubsan_agrees.J2M1.M1L0Step ubsan_agrees.J2M1.M1L0Trip ubsan_agrees.J2M1.M1L0Loop ubsan_agrees.J2M1.M1L0Win ubsan_agrees.J2M1.M1L0Tail ubsan_agrees.J2M1.M1L0Close
  ubsan_agrees.J2M1.M1L0Start ubsan_agrees.J2M1.M1L0Run ubsan_agrees.J2M1.M1L0Quiet.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.J2M1 Require M1Quiet M1QuietW.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. Small facts *)

Lemma rb_out : forall w n st, zs_out (snd (read_buf w n st)) = zs_out st.
Proof. intros w n st. unfold read_buf. cbv zeta. destruct (Z.eqb _ 0); reflexivity. Qed.

Lemma wt_len : forall w b n, 0 <= n -> zlen (win_take w b n) = n.
Proof. intros w b n H. unfold win_take, zlen. rewrite length_map, length_seq. lia. Qed.

(** The output and the room of a state, together. *)
Definition oa (s : DSt) : Z := zlen (zs_out (d_strm s)) + zs_availout (d_strm s).

(** ** 2. The copy loop pays every byte from the room *)

Lemma dst_step_cons : forall wbits fed st0 hdr slid blks flush mb t brk last t',
  dl_inv wbits fed st0 hdr slid blks t ->
  dst_step flush mb t = (brk, last, t') ->
  oa t' = oa t /\ d_wrap t' = d_wrap t.
Proof.
  intros wbits fed st0 hdr slid blks flush mb t brk last t' Hi E.
  pose proof Hi as [Hh Hst Hwr Hcfg Hout Hq Hv Hb Hok Hwin Hcp Hbs Hla Htin Hdb Hib Hck Hfed Hao].
  unfold oa.
  unfold dst_step in E. cbv zeta in E. rewrite Hv in E.
  change (Z.shiftr (0 + 42) 3) with 5 in E.
  destruct (Z.ltb_spec (zs_availout (d_strm t)) 5) as [Hlt|Hge].
  { injection E as _ _ <-. split; reflexivity. }
  cbv iota in E. rewrite !zmin_min in E.
  set (left0 := ls_strstart (d_ls t) - ls_blockstart (d_ls t)) in E.
  set (avail := zlen (zs_in (d_strm t))) in E.
  set (len0 := Z.min MAX_STORED (Z.min (left0 + avail) (zs_availout (d_strm t) - 5))) in E.
  assert (Hav0 : 0 <= avail) by (unfold avail, zlen; lia).
  assert (Hl0 : 0 <= left0) by (unfold left0; lia).
  assert (Hlen0 : 0 <= len0 <= zs_availout (d_strm t) - 5 /\ len0 <= left0 + avail) by (unfold len0, MAX_STORED; lia).
  match type of E with context [if ?c then (true, 0, t) else _] => destruct c end.
  { injection E as _ _ <-. split; reflexivity. }
  set (last0 := if (flush =? Z_FINISH) && (len0 =? left0 + avail) then 1 else 0) in E.
  assert (Hlast : last0 = 0 \/ last0 = 1)
    by (unfold last0; destruct ((flush =? Z_FINISH) && (len0 =? left0 + avail)); [right | left]; reflexivity).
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
  destruct (fp_all u1 Hv1 Hz5) as (O1 & _ & A1).
  destruct (flush_pending_frame u1) as (_ & _ & Wr1 & _ & In1 & _).
  set (s1 := flush_pending u1) in E, O1, A1, Wr1, In1.
  change (d_strm u1) with (d_strm t) in O1, A1, In1. change (d_ts u1) with ts2 in O1, A1.
  change (d_wrap u1) with (d_wrap t) in Wr1. rewrite Ets2 in O1, A1.
  cbn [bw_out] in O1, A1. change (zlen (ZReproL0.zr_stored_hdr last0 len0)) with 5 in A1.
  assert (Ho1 : zlen (zs_out (d_strm s1)) = zlen (zs_out (d_strm t)) + 5)
    by (rewrite O1, zlen_app0; reflexivity).
  set (left := Z.min left0 len0) in E.
  assert (Hlf : 0 <= left <= len0) by (unfold left; lia).
  injection E as _ _ <-.
  destruct (Z.eqb_spec left0 0) as [EL0|EL0]; cbv iota.
  - destruct (Z.eqb_spec len0 0) as [EN|EN]; cbv iota.
    + split; [lia | exact Wr1].
    + cbn [d_strm d_wrap setD_strm setD_ls setZ_out setZ_availout setZ_totalout zs_availout zs_out].
      rewrite rb_out, rb_av, zlen_app0, read_buf_len by lia. rewrite In1.
      split; [unfold avail in Hlen0; lia | exact Wr1].
  - destruct (Z.eqb_spec (len0 - left) 0) as [EN|EN]; cbv iota.
    + cbn [d_strm d_wrap setD_strm setD_ls setZ_out setZ_availout setZ_totalout zs_availout zs_out].
      rewrite zlen_app0, wt_len by lia. split; [lia | exact Wr1].
    + cbn [d_strm d_wrap setD_strm setD_ls setZ_out setZ_availout setZ_totalout zs_availout zs_out].
      rewrite rb_out, rb_av, zlen_app0, read_buf_len by lia.
      cbn [d_strm d_wrap setD_strm setD_ls setZ_out setZ_availout setZ_totalout zs_availout zs_out zs_in setZ_in].
      rewrite zlen_app0, wt_len by lia. rewrite In1.
      split; [unfold avail in Hlen0; unfold left in *; lia | exact Wr1].
Qed.

Lemma dst_loop_cons : forall fuel wbits fed st0 hdr slid blks flush mb t last t',
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) -> 0 < mb ->
  dl_inv wbits fed st0 hdr slid blks t ->
  dst_loop fuel flush mb t = (last, t') ->
  oa t' = oa t /\ d_wrap t' = d_wrap t.
Proof.
  induction fuel as [|f IH]; intros wbits fed st0 hdr slid blks flush mb t last t' Hfl Hmb Hi E.
  - cbn [dst_loop] in E. injection E as _ <-. split; reflexivity.
  - cbn [dst_loop] in E.
    destruct (dst_step flush mb t) as [[brk l1] t1] eqn:Es.
    destruct (dst_step_cons wbits fed st0 hdr slid blks flush mb t brk l1 t1 Hi Es) as (C1 & W1).
    destruct (dst_step_l0 wbits fed st0 hdr slid blks flush mb t brk l1 t1 Hfl Hmb Hi Es)
      as [(-> & -> & ->) | [(-> & -> & dat & Hi1) | (-> & -> & Ef & Hq1 & dat & Hf1)]].
    + injection E as _ <-. split; reflexivity.
    + change (Z.eqb 0 0) with true in E. cbv iota in E.
      destruct (IH wbits fed st0 hdr slid (blks ++ [dat]) flush mb t1 last t' Hfl Hmb Hi1 E) as (C2 & W2).
      split; [rewrite C2; exact C1 | rewrite W2; exact W1].
    + change (Z.eqb 1 0) with false in E. cbv iota in E. injection E as _ <-. split; [exact C1 | exact W1].
Qed.

(** ** 3. The tail pays every byte from the room *)

(* D3 (b) (g-residue): at any w_size [ws] and pending_buf_size [pbs] (was 32768 / 65536); the proof reads neither *)
Lemma tail_rest_cons : forall flush s4 ws pbs haveb bst t',
  0 <= zs_availout (d_strm s4) ->
  (let have := zmin haveb (zlen (zs_in (d_strm s4))) in
   let s5 := if Z.eqb have 0 then s4
             else let r2 := read_buf (d_wrap s4) have (d_strm s4) in
                  let dat := fst r2 in
                  let l7 := setL_window (win_blit dat (ls_strstart (d_ls s4)) (ls_window (d_ls s4))) (d_ls s4) in
                  let l8 := setL_insert (ls_insert l7 + zmin have (ws - ls_insert l7))
                              (setL_strstart (ls_strstart l7 + have) l7) in
                  setD_ls l8 (setD_strm (snd r2) s4) in
   let s6 := if Z.ltb (ls_highwater (d_ls s5)) (ls_strstart (d_ls s5))
             then setD_ls (setL_highwater (ls_strstart (d_ls s5)) (d_ls s5)) s5 else s5 in
   let have2a := Z.shiftr (bw_valid (ts_bw (d_ts s6)) + 42) 3 in
   let have2 := zmin (pbs - have2a) MAX_STORED in
   let mb2 := zmin have2 ws in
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
  oa t' = oa s4 /\ d_wrap t' = d_wrap s4.
Proof.
  intros flush s4 ws pbs haveb bst t' Ha4 E. cbv zeta in E.
  set (have := zmin haveb (zlen (zs_in (d_strm s4)))) in E.
  match type of E with context [ls_strstart (d_ls ?X) - ls_blockstart (d_ls ?X)] => set (s6 := X) in E end.
  assert (F6 : zs_out (d_strm s6) = zs_out (d_strm s4) /\ zs_availout (d_strm s6) = zs_availout (d_strm s4)
               /\ d_wrap s6 = d_wrap s4).
  { unfold s6. destruct (Z.eqb have 0); cbv iota;
      match goal with |- context [if ?c then _ else _] => destruct c end;
      cbn [d_strm d_wrap setD_ls setD_strm]; rewrite ?rb_out, ?rb_av; repeat split. }
  clearbody s6. destruct F6 as (O6 & A6 & W6).
  match type of E with context [if ?c then _ else (NeedMore, s6)] => destruct c end.
  2:{ injection E as _ <-. unfold oa. rewrite O6, A6. split; [reflexivity | exact W6]. }
  injection E as _ <-.
  match goal with |- context [flush_pending ?X] => set (s7 := X) end.
  assert (Ha7 : 0 <= zs_availout (d_strm s7)) by (change (0 <= zs_availout (d_strm s6)); lia).
  pose proof (M1QuietW.fp_cons s7 Ha7) as C.
  destruct (flush_pending_frame s7) as (_ & _ & W8 & _).
  unfold oa. rewrite C. change (d_strm s7) with (d_strm s6). change (d_wrap s7) with (d_wrap s6) in W8.
  rewrite O6, A6. split; [reflexivity | rewrite W8; exact W6].
Qed.

Lemma dst_tail_cons : forall wbits fed g t bst t', m1_cfg0 g -> m1_open0 wbits t fed -> 0 <= zs_availout (d_strm t) ->
  forall flush, dst_tail flush g t = (bst, t') ->
  oa t' = oa t /\ d_wrap t' = d_wrap t.
Proof.
  (* D3 (b) (g-residue): any geometry; [m1_cfg0 g] is no longer read *)
  intros wbits fed g t bst t' Hg Ho Ha flush E.
  unfold dst_tail in E. cbv zeta in E.
  match type of E with context [if negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) && ?a && ?b then _ else _] =>
    destruct (negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) && a && b) end.
  { injection E as _ <-. split; reflexivity. }
  match type of E with context [if (?a <? ?b) && (dg_w_size g <=? ?c) then _ else _] =>
    destruct ((a <? b) && (dg_w_size g <=? c)) end.
  - cbv zeta in E. cbn [fst snd andb] in E.
    match type of E with context [read_buf (d_wrap ?S4) _ (d_strm ?S4)] =>
      destruct (tail_rest_cons flush S4 (dg_w_size g) (dg_pending_buf_size g) _ bst t' Ha E) as (C & W) end.
    split; [exact C | exact W].
  - cbv zeta in E. cbn [fst snd andb] in E. cbv iota in E.
    match type of E with context [read_buf (d_wrap ?S4) _ (d_strm ?S4)] =>
      destruct (tail_rest_cons flush S4 (dg_w_size g) (dg_pending_buf_size g) _ bst t' Ha E) as (C & W) end.
    split; [exact C | exact W].
Qed.

Theorem stored_cons : forall wbits fed t bst t',
  m1_open0 wbits t fed -> bw_out (ts_bw (d_ts t)) = [] -> 0 <= zs_availout (d_strm t) ->
  deflate_stored Z_FINISH t = (bst, t') ->
  oa t' = oa t /\ d_wrap t' = d_wrap t.
Proof.
  intros wbits fed t bst t' Ho Hq Hao E.
  pose proof Ho as (hdr0 & blks0 & slid0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfed0 & Hcfg).
  (* D3 (b) (g-residue): min_block = min(pending_buf_size - 5, w_size) (was 32768) *)
  unfold deflate_stored in E. cbv zeta in E.
  destruct (cfg0_mb _ Hcfg) as (Hmb & _ & _).
  destruct (dl_of_open0 _ _ _ Ho Hq Hao) as (hdr & slid & blks & Hi).
  set (mb := zmin (dg_pending_buf_size (d_cfg t) - 5) (dg_w_size (d_cfg t))) in E, Hmb.
  destruct (dst_loop (Z.to_nat (zs_availout (d_strm t) / 5) + 3) Z_FINISH mb t) as [last0 s1] eqn:El.
  pose proof (dst_loop_cfg (Z.to_nat (zs_availout (d_strm t) / 5) + 3) Z_FINISH mb t) as Ecf.
  rewrite El in Ecf. cbn [fst snd] in E, Ecf.
  destruct (dst_loop_cons _ _ _ _ _ _ _ _ _ _ _ _ (or_intror eq_refl) Hmb Hi El) as (C1 & W1).
  destruct (win_update_frame (d_cfg t) (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) s1)
    as (A1 & _ & _ & _ & A5 & _).
  destruct (highwater_frame (dst_win_update (d_cfg t) (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) s1))
    as (B1 & _ & _ & _ & B5 & _).
  set (s3 := dst_highwater (dst_win_update (d_cfg t) (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) s1)) in E, B1, B5.
  assert (O3 : oa s3 = oa s1) by (unfold oa; rewrite B1, A1; reflexivity).
  assert (Wr3 : d_wrap s3 = d_wrap s1) by (rewrite B5, A5; reflexivity).
  destruct (dst_loop_l0 _ _ _ _ _ _ _ _ _ _ _ _ (or_intror eq_refl) Hmb Hi El)
    as [(-> & blks1 & Hi1) | (-> & Ef & Hq1 & blks1 & fin & Hf1)].
  - change (negb (0 =? 0)) with false in E. cbv iota in E.
    destruct (win_update_l0 wbits fed (d_strm t) hdr slid blks1 s1 (d_cfg t)
                (zlen (zs_in (d_strm t)) - zlen (zs_in (d_strm s1))) Hi1 Ecf Hfed0 eq_refl) as (Ho3 & _).
    assert (Ha3 : 0 <= zs_availout (d_strm s3)).
    { rewrite B1, A1. exact (dl_ao _ _ _ _ _ _ _ Hi1). }
    destruct (dst_tail_cons wbits fed (d_cfg t) s3 bst t' Hcfg Ho3 Ha3 Z_FINISH E) as (C & W).
    split; [rewrite C, O3; exact C1 | rewrite W, Wr3; exact W1].
  - change (negb (1 =? 0)) with true in E. cbv iota in E. injection E as _ <-.
    split; [rewrite O3; exact C1 | rewrite Wr3; exact W1].
Qed.

(** ** 4. deflate_run at Z_FINISH from level 0's open state *)

Theorem run_w0 : forall wbits s fed c t1, m1_wb_ok wbits -> 0 <= wbits -> m1_open0 wbits s fed ->
  bw_out (ts_bw (d_ts s)) = [] -> 0 <= zs_availout (d_strm s) ->
  deflate_run Z_FINISH s = DfRet c t1 ->
  zs_availout (d_strm t1) <= zs_availout (d_strm s)
  /\ (0 < zs_availout (d_strm s) -> zs_availout (d_strm t1) < zs_availout (d_strm s))
  /\ oa t1 = oa s.
Proof.
  intros wbits s fed c t1 Hw Hnn Ho Hq Hao Hrun.
  pose proof Ho as (hdr0 & blks0 & slid0 & _ & Hst & Hwr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcfg).
  pose proof Hcfg as (_ & Hlv & _ & _ & _).
  assert (Hwp : 0 < d_wrap s) by (rewrite Hwr; exact (m1_wrap_pos0 wbits Hnn)).
  unfold deflate_run in Hrun. cbv zeta in Hrun.
  rewrite (dispatch_l0 Z_FINISH s Hlv) in Hrun.
  rewrite Hst in Hrun. change (Z.eqb BUSY_STATE FINISH_STATE) with false in Hrun.
  change (Z.eqb Z_FINISH Z_NO_FLUSH) with false in Hrun. cbn [negb andb] in Hrun.
  rewrite orb_true_r in Hrun. cbv iota in Hrun.
  destruct (deflate_stored Z_FINISH s) as [bs sa] eqn:Eds.
  destruct (stored_q wbits fed s bs sa Ho Hq Hao Eds) as (S0 & S1 & S2).
  destruct (stored_cons wbits fed s bs sa Ho Hq Hao Eds) as (SC & SW).
  destruct bs; cbv iota zeta in Hrun.
  - (* NeedMore *)
    injection Hrun as _ <-.
    match goal with |- context [if ?b then _ else _] => destruct b end; unfold oa in *;
      cbn [d_strm setD_lastflush];
      (split; [exact S1 | split; [intros Hp; exact (S2 Hp ltac:(discriminate)) | exact SC]]).
  - (* BlockDone: deflate_stored never answers it at Z_FINISH *)
    exfalso.
    destruct (deflate_stored_l0 wbits fed Z_FINISH s BlockDone sa (or_intror eq_refl) Ho Hq Hao Eds)
      as [(N & _) | ([N|N] & _)]; discriminate N.
  - (* FinishStarted *)
    injection Hrun as _ <-.
    match goal with |- context [if ?b then _ else _] => destruct b end; unfold oa in *;
      cbn [d_strm setD_lastflush setD_status];
      (split; [exact S1 | split; [intros Hp; exact (S2 Hp ltac:(discriminate)) | exact SC]]).
  - (* FinishDone: the trailer, since the wrap is positive *)
    change (negb (Z.eqb Z_FINISH Z_FINISH)) with false in Hrun. cbv iota in Hrun.
    replace (Z.leb (d_wrap (setD_status FINISH_STATE sa)) 0) with false in Hrun
      by (symmetry; apply Z.leb_gt; change (0 < d_wrap sa); lia).
    cbv iota in Hrun.
    destruct (M1QuietW.trailer_w (setD_status FINISH_STATE sa) c t1 S0 Hrun) as (T1 & _ & T3).
    pose proof (M1QuietW.trailer_cons (setD_status FINISH_STATE sa) c t1 S0 Hrun) as TC.
    change (zs_availout (d_strm (setD_status FINISH_STATE sa))) with (zs_availout (d_strm sa)) in T1, T3, TC.
    change (zs_out (d_strm (setD_status FINISH_STATE sa))) with (zs_out (d_strm sa)) in TC.
    unfold oa in *.
    split; [lia|]. split; [|lia].
    intros Hp. destruct (Z.lt_ge_cases 0 (zs_availout (d_strm sa))) as [Hp1|Hp1]; [specialize (T3 Hp1); lia | lia].
Qed.

(** ** 5. One Z_FINISH call from a live level-0 state *)

Lemma fin1_open0 : forall wbits t fed extra ao c t1, m1_wb_ok wbits -> 0 <= wbits -> m1_open0 wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
  deflate Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  zs_availout (d_strm t1) < ao /\ zlen (zs_out (d_strm t1)) + zs_availout (d_strm t1) = zlen (zs_out (d_strm t)) + ao.
Proof.
  intros wbits t fed extra ao c t1 Hw Hnn Ho Hex Hao H.
  pose proof (open0_ncr wbits t fed extra ao Ho Hex) as Ho0.
  set (t0 := next_call_rt t (zs_in (d_strm t) ++ extra) ao) in Ho0, H.
  assert (Ot0 : oa t0 = zlen (zs_out (d_strm t)) + ao) by reflexivity.
  pose proof Ho0 as (hdr & blks & slid & _ & Hst0 & _ & _ & Hv0 & _).
  assert (Hst0' : d_status t0 <> FINISH_STATE) by (rewrite Hst0; intros E; discriminate E).
  assert (Hav0 : zs_availout (d_strm t0) = ao) by reflexivity.
  assert (Ha0 : 0 <= zs_availout (d_strm (setD_lastflush Z_FINISH t0))) by (change (0 <= ao); lia).
  pose proof (M1QuietW.fp_cons (setD_lastflush Z_FINISH t0) Ha0) as FC.
  change (zs_out (d_strm (setD_lastflush Z_FINISH t0))) with (zs_out (d_strm t)) in FC.
  change (zs_availout (d_strm (setD_lastflush Z_FINISH t0))) with ao in FC.
  destruct (deflate_entry_nf Z_FINISH t0 c t1 (or_intror eq_refl) Hst0' ltac:(lia) H)
    as [(Hne & [(Ea & -> & ->) | (Ea & Hb)]) | (Hbw & _)].
  - change (zs_availout (d_strm (flush_pending (setD_lastflush Z_FINISH t0))) < ao
            /\ zlen (zs_out (d_strm (flush_pending (setD_lastflush Z_FINISH t0))))
               + zs_availout (d_strm (flush_pending (setD_lastflush Z_FINISH t0))) = zlen (zs_out (d_strm t)) + ao).
    rewrite Ea. split; [exact Hao | lia].
  - destruct (fp_av (setD_lastflush Z_FINISH t0) Hv0 Ha0) as (_ & P2).
    specialize (P2 ltac:(change (0 < ao); exact Hao) Hne).
    change (zs_availout (d_strm (setD_lastflush Z_FINISH t0))) with ao in P2.
    pose proof (open0_fp _ _ _ (open0_lastflush _ _ _ Z_FINISH Ho0)) as Ho1.
    set (s1 := flush_pending (setD_lastflush Z_FINISH t0)) in Ho1, Ea, Hb, P2, FC.
    assert (Hst1 : d_status s1 = BUSY_STATE) by (unfold s1; rewrite fp_status; exact Hst0).
    rewrite (body_busy Z_FINISH s1 Hst1) in Hb.
    assert (Ha1 : 0 <= zs_availout (d_strm s1)) by (unfold s1; apply flush_pending_avo_nonneg; exact Ha0).
    assert (Hq1 : bw_out (ts_bw (d_ts s1)) = []) by (unfold s1; apply fp_drained; [exact Hv0 | exact Ha0 | exact Ea]).
    destruct (run_w0 wbits s1 (fed ++ extra) c t1 Hw Hnn Ho1 Hq1 Ha1 Hb) as (R1 & _ & RC).
    unfold oa in RC. split; lia.
  - pose proof (deflate_fin_body t0 c t1 Hst0' ltac:(lia) Hbw H) as Hb.
    rewrite (body_busy Z_FINISH (setD_lastflush Z_FINISH t0) Hst0) in Hb.
    destruct (run_w0 wbits _ (fed ++ extra) c t1 Hw Hnn (open0_lastflush _ _ _ Z_FINISH Ho0) Hbw Ha0 Hb)
      as (_ & R2 & RC).
    specialize (R2 ltac:(change (0 < ao); exact Hao)).
    unfold oa in RC. change (zs_out (d_strm (setD_lastflush Z_FINISH t0))) with (zs_out (d_strm t)) in RC.
    change (zs_availout (d_strm (setD_lastflush Z_FINISH t0))) with ao in R2, RC.
    split; lia.
Qed.

Lemma fin1_init0 : forall wbits t fed extra ao c t1, m1_wb_ok wbits -> 0 <= wbits -> m1_init0 wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
  deflate Z_FINISH (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  zs_availout (d_strm t1) < ao /\ zlen (zs_out (d_strm t1)) + zs_availout (d_strm t1) = zlen (zs_out (d_strm t)) + ao.
Proof.
  intros wbits t fed extra ao c t1 Hw Hnn Hi Hex Hao H.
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
  (* the header goes into the queue; its drain takes room (the room is ao > 0) *)
  assert (Hafter : forall s1, m1_open0 wbits (flush_pending s1) ([] ++ extra) ->
      bw_valid (ts_bw (d_ts s1)) = 0 -> bw_out (ts_bw (d_ts s1)) <> [] -> zs_availout (d_strm s1) = ao ->
      zs_out (d_strm s1) = zs_out (d_strm t) ->
      (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0)
       then DfRet Z_OK (setD_lastflush (-1) (flush_pending s1))
       else deflate_run Z_FINISH (flush_pending s1)) = DfRet c t1 ->
      zs_availout (d_strm t1) < ao /\ zlen (zs_out (d_strm t1)) + zs_availout (d_strm t1) = zlen (zs_out (d_strm t)) + ao).
  { intros s1 Ho1 Hv1 Hne1 Ha1 Hout1 Hb1.
    destruct (fp_av s1 Hv1 ltac:(lia)) as (_ & P2). specialize (P2 ltac:(lia) Hne1). rewrite Ha1 in P2.
    pose proof (M1QuietW.fp_cons s1 ltac:(lia)) as FC. rewrite Ha1, Hout1 in FC.
    revert Hb1.
    destruct (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending s1))))) 0) eqn:Ez; cbn [negb]; intros Hb1.
    - pose proof (zlen_nil0 _ (proj1 (Z.eqb_eq _ _) Ez)) as Hq1.
      destruct (run_w0 wbits _ _ c t1 Hw Hnn Ho1 Hq1 (flush_pending_avo_nonneg s1 ltac:(lia)) Hb1) as (R1 & _ & RC).
      unfold oa in RC. split; lia.
    - injection Hb1 as <- <-.
      change (zs_availout (d_strm (flush_pending s1)) < ao
              /\ zlen (zs_out (d_strm (flush_pending s1))) + zs_availout (d_strm (flush_pending s1))
                 = zlen (zs_out (d_strm t)) + ao).
      split; [exact P2 | exact FC]. }
  pose proof Hw as Hw3. destruct Hw3 as [Hz3 | [Hr3 | Hg3]]; [| lia |].
  - (* zlib, every window (D1 r7) *)
    assert (Ew1 : m1_wrap wbits = 1) by (apply m1_wrap_z; lia). rewrite Ew1 in Hwr, Hck.
    replace (15 <? wbits) with false in Hst by (symmetry; apply Z.ltb_ge; lia). cbv iota in Hst.
    rewrite (body_init_z Z_FINISH s0 Hst Hwr) in Hb.
    assert (Eh : zlib_header s0
                 = setD_status BUSY_STATE (setD_strm (setZ_adler (adler32_z 0 true []) (d_strm s0))
                     (setD_ts (putShortMSB (zhw (dg_w_bits (d_cfg s0)) (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0)))
                                (d_ts s0)) s0)))
      by exact (zlib_header_eqw s0 Hss).
    apply (Hafter (zlib_header s0)); [ | | | | | exact Hb].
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
    + rewrite Eh. reflexivity.
  - (* gzip, every window (D1 r7) *)
    assert (Ew1 : m1_wrap wbits = 2) by (apply m1_wrap_g; lia). rewrite Ew1 in Hwr, Hck.
    replace (15 <? wbits) with true in Hst by (symmetry; apply Z.ltb_lt; lia). cbv iota in Hst.
    rewrite (body_init_g Z_FINISH s0 Hst Hwr) in Hb.
    assert (Eh : gzip_header s0
                 = setD_status BUSY_STATE (setD_ts (gzts (dg_level (d_cfg s0)) (dg_strategy (d_cfg s0)) (d_ts s0))
                     (setD_strm (setZ_adler (crc32_z 0 true 0 []) (d_strm s0)) s0)))
      by exact (gzip_header_eq s0).
    apply (Hafter (gzip_header s0)); [ | | | | | exact Hb].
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
    + rewrite Eh. reflexivity.
Qed.

(** ** 6. FIN1 at level 0, per call and as a session *)

Theorem m1_fin1_l0 : M1QuietW.fin1_at m1_inv0.
Proof.
  intros wbits t fed extra ao c t1 Hnn (Hw & Hst) Hx Hs Hao E.
  destruct Hst as [Hi | [[Ho | Hc0] | [Hc | [Hf | Hd]]]].
  - destruct (fin1_init0 wbits t fed extra ao c t1 Hw Hnn Hi Hx Hao E) as (A & C). split; lia.
  - destruct (fin1_open0 wbits t fed extra ao c t1 Hw Hnn Ho Hx Hao E) as (A & C). split; lia.
  - exfalso. pose proof Hc0 as (_ & _ & _ & _ & Hs' & _). exact (Hs Hs').
  - exfalso. pose proof Hc as (_ & _ & _ & _ & Hs' & _). exact (Hs Hs').
  - exfalso. pose proof Hf as (_ & _ & _ & Hs' & _). exact (Hs Hs').
  - exfalso. destruct Hd as (Hs' & _). exact (Hs Hs').
Qed.

Theorem m1_fin1_l0s : M1QuietW.rt_sess_fin1_cls m1_l0_b true.
Proof. exact (M1QuietW.sess_fin1_cls m1_inv0 m1_ended m1_l0_b true m1_start0 m1_keep0 m1_fin1_l0). Qed.
