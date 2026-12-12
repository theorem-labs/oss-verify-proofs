(** * Bridge.DMatch.MRle — group M: pair D16-rle, the whole [deflate_rle] ([m_deflate_rle]).

    OWNER:              (J2,           item 1; the held D16-rle pair).

    S5's [deflate_rle] (Z/DeflateBlk) against RT's [deflate_rle] (Spec/PngModel/Deflate), in the shape of
    MHuff (D16-huff) and the deflate_fast pair:
    - [m_rle_early]: the top-of-trip fill (both fill at lookahead <= MAX_MATCH) and its two early exits;
    - [m_rle_run]: the run scan.  S5 compares 3 bytes, then 8 at a time up to [strstart + MAX_MATCH]
      ([rle_cmpk] / [rle_cmp_loop]); RT counts byte by byte ([rle_run]).  Both find the first byte after
      [strstart] that differs from the byte before [strstart], capped at MAX_MATCH ([FM], [FM_unique]);
    - [m_rle_emit]: a (length, distance 1) symbol or a literal;
    - [m_rle_step] / [m_rle_loop] / [m_deflate_rle]: MHuff's trip, loop and tail (the tail is deflate_huff's).
    The fuel is relational, as in MFast7 and MHuff. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require RtDeflate14Facts.   (* [fb14] the 29 RT facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG MChainW MFill2 MFill3 MFill4 MLm2 MLm3 MFast3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge Require Import IRelCallC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.RtParamsFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState DeflateLz DeflateBlk Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl plain_halts.Bridge.S5Fields.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.Risk Require MsDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs MBasic MLz MFill1 MFast1 MFast2
  MFast4 MFast5 MFast6 MFast7 MHuff.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require MFill2 MFill3 MFill4.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module SLz := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz expanded *)
Module SBlk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateBlk.
(* kitfix4 alias stage: Module STr := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Trees expanded *)

(* ------------------------------------------------------------------------- *)
(* 1.  The run scan: first mismatch                                          *)
(* ------------------------------------------------------------------------- *)

(** [r] is the first index in [[a, b)] whose byte differs from [p], or [b]. *)
Definition FM (w : Z -> Z) (p a b r : Z) : Prop :=
  a <= r <= b /\ (forall i, a <= i < r -> w i = p) /\ (r < b -> w r <> p).

Lemma FM_unique : forall w1 w2 p a b r1 r2,
  (forall i, a <= i < b -> w1 i = w2 i) -> FM w1 p a b r1 -> FM w2 p a b r2 -> r1 = r2.
Proof.
  intros w1 w2 p a b r1 r2 Hw (A1 & B1 & C1) (A2 & B2 & C2).
  destruct (Z.lt_trichotomy r1 r2) as [L|[E|L]]; [|exact E|].
  - exfalso. apply C1; [lia|]. rewrite Hw by lia. apply B2. lia.
  - exfalso. apply C2; [lia|]. rewrite <- Hw by lia. apply B1. lia.
Qed.

Lemma FM_shift : forall w p b a c r,
  FM w p (b + a) (b + c) r -> FM (fun i => w (b + i)) p a c (r - b).
Proof.
  intros w p b a c r (A & B & C). split; [lia|]. split.
  - intros i Hi. apply B. lia.
  - intros Hr. replace (b + (r - b)) with r by lia. apply C. lia.
Qed.

(** RT: [rle_run] from [j] with enough fuel. *)
Lemma rle_run_fm : forall f rw b p j, 0 <= j <= 258 -> 258 - j < Z.of_nat f ->
  FM (fun i => rw (b + i)) p j 258 (RD.rle_run f rw b p j).
Proof.
  induction f as [|f IH]; intros rw b p j Hj Hf; [cbn [Z.of_nat] in Hf; lia|].
  cbn [RD.rle_run]. change RC.MAX_MATCH with 258.
  destruct (Z.leb_spec 258 j) as [Hge|Hlt].
  - split; [lia|]. split; [intros i Hi; lia | intros H; lia].
  - destruct (Z.eqb_spec (rw (b + j)) p) as [Ep|Ep].
    + destruct (IH rw b p (j + 1) ltac:(lia) ltac:(lia)) as (A & B & C).
      split; [lia|]. split; [|exact C].
      intros i Hi. destruct (Z.eq_dec i j) as [->|Hne]; [exact Ep | apply B; lia].
    + split; [lia|]. split; [intros i Hi; lia | intros _; exact Ep].
Qed.

(** S5: [rle_cmpk k] from [scan] checks [scan + 1 .. scan + k]. *)
Lemma cmpk_fm : forall k w prev scan,
  let r := SBlk.rle_cmpk k w prev scan in
  (snd r = true -> fst r = scan + Z.of_nat k /\ forall i, scan < i <= scan + Z.of_nat k -> arr_get w i = prev)
  /\ (snd r = false -> scan < fst r <= scan + Z.of_nat k
                       /\ (forall i, scan < i < fst r -> arr_get w i = prev) /\ arr_get w (fst r) <> prev).
Proof.
  induction k as [|k IH]; intros w prev scan r; subst r; cbn [SBlk.rle_cmpk].
  - cbn [fst snd]. split; [intros _; split; [lia | intros i Hi; lia] | intros H; discriminate H].
  - cbv zeta. destruct (Z.eqb_spec prev (arr_get w (scan + 1))) as [E|E].
    + destruct (IH w prev (scan + 1)) as [IT IF].
      destruct (SBlk.rle_cmpk k w prev (scan + 1)) as [sc ok]. cbn [fst snd] in IT, IF |- *.
      split.
      * intros Hok. destruct (IT Hok) as [E1 E2]. split; [lia|].
        intros i Hi. destruct (Z.eq_dec i (scan + 1)) as [->|Hne]; [symmetry; exact E | apply E2; lia].
      * intros Hok. destruct (IF Hok) as (A & B & C). split; [lia|]. split; [|exact C].
        intros i Hi. destruct (Z.eq_dec i (scan + 1)) as [->|Hne]; [symmetry; exact E | apply B; lia].
    + cbn [fst snd]. split; [intros H; discriminate H|]. intros _. split; [lia|]. split; [intros i Hi; lia|].
      intros H. apply E. symmetry. exact H.
Qed.

(** S5: [rle_cmp_loop] from [scan], 8 bytes a step, [strend - scan] a multiple of 8. *)
Lemma cmp_loop_fm : forall f w prev scan strend m,
  strend - scan = 8 * Z.of_nat m -> (0 < m)%nat -> (m <= f)%nat ->
  FM (arr_get w) prev (scan + 1) strend (SBlk.rle_cmp_loop f w prev scan strend).
Proof.
  induction f as [|f IH]; intros w prev scan strend m Hd Hm Hf; [lia|].
  cbn [SBlk.rle_cmp_loop].
  destruct (cmpk_fm 8 w prev scan) as [IT IF].
  destruct (SBlk.rle_cmpk 8 w prev scan) as [sc ok]. cbn [fst snd] in IT, IF.
  destruct ok.
  - destruct (IT eq_refl) as [E1 E2]. change (Z.of_nat 8) with 8 in *. subst sc.
    destruct (Z.ltb_spec (scan + 8) strend) as [Lt|Ge]; cbn [andb].
    + destruct m as [|m']; [lia|].
      destruct (IH w prev (scan + 8) strend m' ltac:(lia) ltac:(lia) ltac:(lia)) as (A & B & C).
      split; [lia|]. split; [|exact C].
      intros i Hi. destruct (Z_lt_le_dec i (scan + 9)) as [L|L]; [apply E2; lia | apply B; lia].
    + split; [lia|]. split; [intros i Hi; apply E2; lia | intros H; lia].
  - destruct (IF eq_refl) as (A & B & C). change (Z.of_nat 8) with 8 in *. cbn [andb].
    split; [lia|]. split; [intros i Hi; apply B; lia | intros _; exact C].
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  Both trips, cut after the fill and after the scan                     *)
(* ------------------------------------------------------------------------- *)

Definition s5_rle_early (s : DS.deflate_state) (flush : Z) : DS.deflate_state * option SBlk.loop_out :=
  if Z.leb (DS.ds_lookahead s) DS.MAX_MATCH then
    let s := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.fill_window s in
    if Z.leb (DS.ds_lookahead s) DS.MAX_MATCH && Z.eqb flush Z_NO_FLUSH then (s, Some (SBlk.LRet OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.need_more))
    else if Z.eqb (DS.ds_lookahead s) 0 then (s, Some SBlk.LBreak)
    else (s, None)
  else (s, None).

Definition s5_rle_run (s : DS.deflate_state) : DS.deflate_state :=
  let s := DS.set_match_length s 0 in
  if Z.leb DS.MIN_MATCH (DS.ds_lookahead s) && Z.ltb 0 (DS.ds_strstart s) then
    let w := DS.ds_window s in
    let scan := DS.ds_strstart s - 1 in
    let prev := arr_get w scan in
    let '(scan, ok) := SBlk.rle_cmpk 3%nat w prev scan in
    if ok then
      let strend := DS.ds_strstart s + DS.MAX_MATCH in
      let scan := SBlk.rle_cmp_loop 33%nat w prev scan strend in
      let s := DS.set_match_length s (DS.MAX_MATCH - (strend - scan)) in
      if Z.ltb (DS.ds_lookahead s) (DS.ds_match_length s) then DS.set_match_length s (DS.ds_lookahead s) else s
    else s
  else s.

Definition s5_rle_emit (s : DS.deflate_state) : DS.deflate_state * bool :=
  if Z.leb DS.MIN_MATCH (DS.ds_match_length s) then
    let '(s, bflush) := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Trees.tr_tally_dist s 1 (DS.ds_match_length s - DS.MIN_MATCH) in
    let s := DS.set_lookahead s (DS.ds_lookahead s - DS.ds_match_length s) in
    let s := DS.set_strstart s (DS.ds_strstart s + DS.ds_match_length s) in
    let s := DS.set_match_length s 0 in
    (s, bflush)
  else
    let '(s, bflush) := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Trees.tr_tally_lit s (arr_get (DS.ds_window s) (DS.ds_strstart s)) in
    let s := DS.set_lookahead s (DS.ds_lookahead s - 1) in
    let s := DS.set_strstart s (DS.ds_strstart s + 1) in
    (s, bflush).

Lemma m_s5_rle_body_shape : forall s flush,
  SBlk.deflate_rle_body s flush
  = match s5_rle_early s flush with
    | (s', Some o) => (s', o)
    | (s', None) => let (s3, bf) := s5_rle_emit (s5_rle_run s') in s5_flush_step s3 bf
    end.
Proof.
  intros s flush. unfold SBlk.deflate_rle_body. fold (s5_rle_early s flush).
  destruct (s5_rle_early s flush) as [s' [o|]]; reflexivity.
Qed.

Definition rt_rle_l1 (p0 : RD.DSt) : RD.LSt :=
  let l0 := RD.setL_matchlen 0 (RD.d_ls p0) in
  let w  := RD.ls_window l0 in
  let ss := RD.ls_strstart l0 in
  if (Z.leb RC.MIN_MATCH (RD.ls_lookahead l0)) && (Z.ltb 0 ss) then
    let pv := w (ss - 1) in
    if (Z.eqb (w ss) pv) && (Z.eqb (w (ss + 1)) pv) && (Z.eqb (w (ss + 2)) pv)
    then let ml := RD.rle_run (Z.to_nat RC.MAX_MATCH) w ss pv 3 in
         RD.setL_matchlen (if Z.ltb (RD.ls_lookahead l0) ml then RD.ls_lookahead l0 else ml) l0
    else l0
  else l0.

Definition rt_rle_emit_g (p0 : RD.DSt) (l1 : RD.LSt) : bool * RD.DSt :=
  let g := RD.d_cfg p0 in
  let l0 := RD.setL_matchlen 0 (RD.d_ls p0) in
  let w  := RD.ls_window l0 in
  let ss := RD.ls_strstart l0 in
  let s2 := RD.setD_ls l1 p0 in
  if Z.leb RC.MIN_MATCH (RD.ls_matchlen l1) then
    let tt := RT.tr_tally_dist 1 (RD.ls_matchlen l1 - RC.MIN_MATCH) (RC.dg_sym_end g) (RD.d_ts s2) in
    let l2 := RD.setL_matchlen 0
                (RD.setL_strstart (RD.ls_strstart l1 + RD.ls_matchlen l1)
                  (RD.setL_lookahead (RD.ls_lookahead l1 - RD.ls_matchlen l1) l1)) in
    (fst tt, RD.setD_ls l2 (RD.setD_ts (snd tt) s2))
  else
    let tt := RT.tr_tally_lit (w ss) (RC.dg_sym_end g) (RD.d_ts s2) in
    (fst tt, RD.setD_ls (RD.setL_strstart (ss + 1) (RD.setL_lookahead (RD.ls_lookahead l1 - 1) l1))
                        (RD.setD_ts (snd tt) s2)).

Lemma m_rt_dr_body_shape : forall flush p0,
  RD.dr_body flush p0
  = rt_flush_step (fst (rt_rle_emit_g p0 (rt_rle_l1 p0))) (snd (rt_rle_emit_g p0 (rt_rle_l1 p0))).
Proof.
  intros flush p0. unfold RD.dr_body, rt_rle_emit_g, rt_rle_l1, rt_flush_step. cbv zeta.
  (* [fb14] RT's loop body calls RT's FLUSH_BLOCK at 0; the twin's at 0 is the same term once reduced *)
  change (RD.flush_block 0) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.flush_block 0).
  match goal with |- context [if Z.leb RC.MIN_MATCH (RD.ls_matchlen ?l1) then _ else _] =>
    destruct (Z.leb RC.MIN_MATCH (RD.ls_matchlen l1)) end; reflexivity.
Qed.

Lemma dr_fill_cfg : forall t, RD.d_cfg (RD.dr_fill t) = RD.d_cfg t.
Proof. intros t. unfold RD.dr_fill, RD.fill_if. destruct (RD.dr_need t); reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The top-of-trip fill                                                  *)
(* ------------------------------------------------------------------------- *)

Theorem m_rle_early_g : forall gw gm s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s ->
  let e := s5_rle_early s flush in
  let p0 := RD.dr_fill t in
  dst_rel (fst e) p0 po pi /\ mt_inv_g gw gm p0 /\ em_inv_w (fst e)
  /\ RD.ls_strstart (RD.d_ls p0) + 259 <= (2 * 2 ^ gw)
  /\ Chunk.zlen (RD.zs_in (RD.d_strm p0)) + RD.ls_lookahead (RD.d_ls p0)
     = Chunk.zlen (RD.zs_in (RD.d_strm t)) + RD.ls_lookahead (RD.d_ls t)
  /\ match snd e with
     | Some (SBlk.LRet b) =>
         b = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.need_more /\ (RD.dr_need t && RD.dr_need p0 && Z.eqb flush 0) = true
     | Some SBlk.LBreak =>
         (RD.dr_need t && RD.dr_need p0 && Z.eqb flush 0) = false
         /\ (RD.dr_need t && Z.eqb (RD.ls_lookahead (RD.d_ls p0)) 0) = true
     | Some SBlk.LCont => False
     | None =>
         (RD.dr_need t && RD.dr_need p0 && Z.eqb flush 0) = false
         /\ (RD.dr_need t && Z.eqb (RD.ls_lookahead (RD.d_ls p0)) 0) = false
         /\ 1 <= RD.ls_lookahead (RD.d_ls p0)
     end.
Proof.
  intros gw gm s t po pi flush Hd Hm He e p0.
  pose proof (lzr_la _ _ (proj1 (proj1 (m_dst_split _ _ _ _) Hd))) as Ela.
  pose proof ((m_cfg_facts_g gw gm) t Hm) as Hc.
  pose proof (RK.mi_look _ ((mtg_ms _ _) t Hm)) as Hlk.
  subst e p0. unfold s5_rle_early, RD.dr_fill, RD.dr_need.
  change DS.MAX_MATCH with 258. change RC.MAX_MATCH with 258. change Z_NO_FLUSH with 0.
  rewrite Ela.
  destruct (Z.leb_spec (RD.ls_lookahead (RD.d_ls t)) 258) as [Le|Gt]; cbn [andb fst snd].
  - destruct ((m_fill_window_g gw gm) s t po pi Hd Hm ltac:(lia)) as (F1 & F2 & F3 & F4).
    pose proof ((m_fill_measure_g gw) t ((cfg_w_size _ _) _ Hc)) as Fm.
    pose proof (lzr_la _ _ (proj1 (proj1 (m_dst_split _ _ _ _) F1))) as Ela'.
    pose proof (RK.mi_look _ ((mtg_ms _ _) _ F2)) as Hlk'.
    rewrite Ela'.
    assert (He' : em_inv_w (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.fill_window s)) by (exact (em_inv_w_frame s _ F4 He)).
    destruct (Z.leb_spec (RD.ls_lookahead (RD.d_ls (RD.fill_if true t))) 258) as [Le'|Gt'];
      destruct (Z.eqb_spec flush 0) as [Fz|Fz]; cbn [andb];
      [ | destruct (Z.eqb_spec (RD.ls_lookahead (RD.d_ls (RD.fill_if true t))) 0) as [L0|L0]
        | destruct (Z.eqb_spec (RD.ls_lookahead (RD.d_ls (RD.fill_if true t))) 0) as [L0|L0]
        | destruct (Z.eqb_spec (RD.ls_lookahead (RD.d_ls (RD.fill_if true t))) 0) as [L0|L0] ];
      cbn [fst snd andb];
      (split; [exact F1|]); (split; [exact F2|]); (split; [exact He'|]); (split; [lia|]);
      (split; [exact Fm|]);
      first [ split; reflexivity | split; [reflexivity|]; split; [reflexivity|]; lia | lia ].
  - change (RD.fill_if false t) with t.
    pose proof (RK.mi_room _ ((mtg_ms _ _) t Hm)) as Hrm. rewrite ((mt_ws_g gw gm) t Hm) in Hrm.
    split; [exact Hd|]. split; [exact Hm|]. split; [exact He|].
    split; [lia|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. lia.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_rle_early : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  let e := s5_rle_early s flush in
  let p0 := RD.dr_fill t in
  dst_rel (fst e) p0 po pi /\ mt_inv p0 /\ em_inv (fst e)
  /\ RD.ls_strstart (RD.d_ls p0) + 259 <= 65536
  /\ Chunk.zlen (RD.zs_in (RD.d_strm p0)) + RD.ls_lookahead (RD.d_ls p0)
     = Chunk.zlen (RD.zs_in (RD.d_strm t)) + RD.ls_lookahead (RD.d_ls t)
  /\ match snd e with
     | Some (SBlk.LRet b) =>
         b = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateLz.need_more /\ (RD.dr_need t && RD.dr_need p0 && Z.eqb flush 0) = true
     | Some SBlk.LBreak =>
         (RD.dr_need t && RD.dr_need p0 && Z.eqb flush 0) = false
         /\ (RD.dr_need t && Z.eqb (RD.ls_lookahead (RD.d_ls p0)) 0) = true
     | Some SBlk.LCont => False
     | None =>
         (RD.dr_need t && RD.dr_need p0 && Z.eqb flush 0) = false
         /\ (RD.dr_need t && Z.eqb (RD.ls_lookahead (RD.d_ls p0)) 0) = false
         /\ 1 <= RD.ls_lookahead (RD.d_ls p0)
     end.
Proof.
  intros s t po pi flush Hd Hm He.
  pose proof (m_rle_early_g 15 8 s t po pi flush Hd (mt_inv_to_g t Hm) (em_inv_w_of s He)) as G.
  cbv zeta in G |- *. destruct G as (A & B & C & D & E & F).
  (* mt_inv back: dr_fill touches only d_ls and d_strm, so the wrap is t's *)
  assert (Mt : mt_inv (RD.dr_fill t)).
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact B|].
    unfold RD.dr_fill, RD.fill_if. destruct (RD.dr_need t); exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact Mt|].
  split; [apply em_inv_of_w; [|exact C];
          rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 A) B))); lia|].
  split; [change 65536 with (2 * 2 ^ 15); exact D|]. split; [exact E | exact F].
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  The scan                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem m_rle_run_g : forall gw gm s1 p0 po pi,
  dst_rel s1 p0 po pi -> em_inv_w s1 -> mt_inv_g gw gm p0 ->
  RD.ls_strstart (RD.d_ls p0) + 259 <= (2 * 2 ^ gw) ->
  dst_rel (s5_rle_run s1) (RD.setD_ls (rt_rle_l1 p0) p0) po pi
  /\ em_inv_w (s5_rle_run s1)
  /\ rt_rle_l1 p0 = RD.setL_matchlen (RD.ls_matchlen (rt_rle_l1 p0)) (RD.d_ls p0)
  /\ (RD.ls_matchlen (rt_rle_l1 p0) = 0
      \/ (3 <= RD.ls_matchlen (rt_rle_l1 p0) <= RD.ls_lookahead (RD.d_ls p0)
          /\ RD.ls_matchlen (rt_rle_l1 p0) <= 258)).
Proof.
  intros gw gm s1 p0 po pi Hd He Hm Hroom.
  pose proof ((mt_ws_g gw gm) p0 Hm) as Hws.
  pose proof (RK.mi_str _ ((mtg_ms _ _) p0 Hm)) as Hss0.
  assert (Hd0 : dst_rel (DS.set_match_length s1 0) (RD.setD_ls (RD.setL_matchlen 0 (RD.d_ls p0)) p0) po pi).
  { pose proof Hd as Hd'. apply m_dst_split in Hd' as [Hl Hn].
    assert (Hl' : lz_rel s1 (RD.setD_ls (RD.d_ls p0) p0)) by (rewrite rt_setD_ls_eta; exact Hl).
    assert (Hd'' : dst_rel s1 (RD.setD_ls (RD.d_ls p0) p0) po pi) by (rewrite rt_setD_ls_eta; exact Hd).
    exact (m_lz_step s1 (DS.set_match_length s1 0) (RD.setD_ls (RD.d_ls p0) p0) (RD.setL_matchlen 0 (RD.d_ls p0))
             po pi Hd'' eq_refl (lz_set_match_length s1 p0 (RD.d_ls p0) 0 0 Hl' eq_refl)). }
  assert (He0 : em_inv_w (DS.set_match_length s1 0))
    by (exact (em_inv_w_frame s1 (DS.set_match_length s1 0)
                 (MFill2.m_em_of_nonlz s1 (DS.set_match_length s1 0) eq_refl) He)).
  pose proof Hd0 as Hd0'. apply m_dst_split in Hd0' as [Hl1 Hn1].
  pose proof (lzr_ss _ _ Hl1) as Ess. pose proof (lzr_la _ _ Hl1) as Ela. pose proof (lzr_win _ _ Hl1) as Hrw.
  cbn [RD.d_ls RD.setD_ls RD.setL_matchlen RD.ls_strstart RD.ls_lookahead RD.ls_window RD.ls_windowsize]
    in Ess, Ela, Hrw.
  rewrite Hws in Hrw. unfold arr_rel in Hrw.
  unfold s5_rle_run, rt_rle_l1. cbv zeta.
  set (s1' := DS.set_match_length s1 0) in *.
  set (l0 := RD.setL_matchlen 0 (RD.d_ls p0)) in *.
  assert (Ess0 : RD.ls_strstart l0 = RD.ls_strstart (RD.d_ls p0)) by reflexivity.
  assert (Ela0 : RD.ls_lookahead l0 = RD.ls_lookahead (RD.d_ls p0)) by reflexivity.
  assert (Ew0 : RD.ls_window l0 = RD.ls_window (RD.d_ls p0)) by reflexivity.
  rewrite Ess, Ela, Ess0, Ela0, Ew0.
  change DS.MIN_MATCH with 3. change RC.MIN_MATCH with 3. change DS.MAX_MATCH with 258.
  set (ss := RD.ls_strstart (RD.d_ls p0)) in *.
  set (la := RD.ls_lookahead (RD.d_ls p0)) in *.
  set (rw := RD.ls_window (RD.d_ls p0)) in *.
  set (w5 := DS.ds_window s1') in *.
  assert (Hcase0 : dst_rel s1' (RD.setD_ls l0 p0) po pi /\ em_inv_w s1'
                   /\ l0 = RD.setL_matchlen (RD.ls_matchlen l0) (RD.d_ls p0)
                   /\ (RD.ls_matchlen l0 = 0
                       \/ (3 <= RD.ls_matchlen l0 <= la /\ RD.ls_matchlen l0 <= 258))).
  { split; [exact Hd0|]. split; [exact He0|]. split; [reflexivity | left; reflexivity]. }
  destruct ((3 <=? la) && (0 <? ss)) eqn:Ec1; [|exact Hcase0].
  apply andb_true_iff in Ec1. destruct Ec1 as [Hla3 Hss1]. apply Z.leb_le in Hla3. apply Z.ltb_lt in Hss1.
  set (prev := arr_get w5 (ss - 1)) in *.
  set (pv := rw (ss - 1)) in *.
  assert (Epv : prev = pv) by (subst prev pv; apply Hrw; lia).
  pose proof (cmpk_fm 3 w5 prev (ss - 1)) as [CT CF].
  destruct (SBlk.rle_cmpk 3 w5 prev (ss - 1)) as [sc ok] eqn:Ecmp. cbn [fst snd] in CT, CF.
  destruct ok.
  - (* the first three bytes repeat the previous one: a run *)
    destruct (CT eq_refl) as [Esc Hall]. change (Z.of_nat 3) with 3 in Esc, Hall.
    assert (T0 : rw ss = pv) by (rewrite <- Epv, <- (Hall ss) by lia; symmetry; apply Hrw; lia).
    assert (T1 : rw (ss + 1) = pv) by (rewrite <- Epv, <- (Hall (ss + 1)) by lia; symmetry; apply Hrw; lia).
    assert (T2 : rw (ss + 2) = pv) by (rewrite <- Epv, <- (Hall (ss + 2)) by lia; symmetry; apply Hrw; lia).
    rewrite T0, T1, T2, Z.eqb_refl. cbn [andb]. cbv iota.
    replace sc with (ss + 2) by lia.
    set (R := SBlk.rle_cmp_loop 33 w5 prev (ss + 2) (ss + 258)).
    set (ml := RD.rle_run (Z.to_nat RC.MAX_MATCH) rw ss pv 3).
    assert (FM5 : FM (arr_get w5) prev (ss + 2 + 1) (ss + 258) R)
      by (apply (cmp_loop_fm 33 w5 prev (ss + 2) (ss + 258) 32); lia).
    replace (ss + 2 + 1) with (ss + 3) in FM5 by lia.
    apply FM_shift in FM5. rewrite Epv in FM5.
    assert (FMr : FM (fun i => rw (ss + i)) pv 3 258 ml).
    { apply rle_run_fm; [lia|]. unfold RC.MAX_MATCH. rewrite Z2Nat.id by lia. lia. }
    assert (Eml : 258 - (ss + 258 - R) = ml).
    { assert (E : R - ss = ml).
      { apply (FM_unique (fun i => arr_get w5 (ss + i)) (fun i => rw (ss + i)) pv 3 258); [|exact FM5 | exact FMr].
        intros i Hi. apply Hrw. lia. }
      lia. }
    rewrite Eml.
    destruct FMr as (Hml3 & _ & _).
    rewrite ds_lookahead__set_match_length, ds_match_length__set_match_length, Ela.
    destruct (Z.ltb_spec la ml) as [Llt|Lge].
    + pose proof (lz_set_match_length s1' p0 l0 ml ml Hl1 eq_refl) as L1.
      pose proof (lz_set_match_length (DS.set_match_length s1' ml) p0 (RD.setL_matchlen ml l0) la la L1 eq_refl)
        as L2.
      set (sF := DS.set_match_length (DS.set_match_length s1' ml) la).
      split; [exact (m_lz_step s1' sF (RD.setD_ls l0 p0) (RD.setL_matchlen la l0) po pi Hd0 eq_refl L2)|].
      split; [exact (em_inv_w_frame s1' sF (MFill2.m_em_of_nonlz s1' sF eq_refl) He0)|].
      split; [reflexivity|]. right. cbn [RD.ls_matchlen RD.setL_matchlen]. lia.
    + pose proof (lz_set_match_length s1' p0 l0 ml ml Hl1 eq_refl) as L1.
      set (sF := DS.set_match_length s1' ml).
      split; [exact (m_lz_step s1' sF (RD.setD_ls l0 p0) (RD.setL_matchlen ml l0) po pi Hd0 eq_refl L1)|].
      split; [exact (em_inv_w_frame s1' sF (MFill2.m_em_of_nonlz s1' sF eq_refl) He0)|].
      split; [reflexivity|]. right. cbn [RD.ls_matchlen RD.setL_matchlen]. lia.
  - (* a mismatch among the first three: no run *)
    destruct (CF eq_refl) as (B1 & B2 & B3). change (Z.of_nat 3) with 3 in B1.
    assert (Ef : ((rw ss =? pv) && (rw (ss + 1) =? pv) && (rw (ss + 2) =? pv)) = false).
    { destruct (Z.eqb_spec (rw ss) pv) as [A0|A0]; [|reflexivity].
      destruct (Z.eqb_spec (rw (ss + 1)) pv) as [A1|A1]; [|reflexivity].
      destruct (Z.eqb_spec (rw (ss + 2)) pv) as [A2|A2]; [|reflexivity].
      exfalso. apply B3. rewrite Epv.
      assert (Esc : sc = ss \/ sc = ss + 1 \/ sc = ss + 2) by lia.
      destruct Esc as [-> | [-> | ->]]; rewrite Hrw by lia; assumption. }
    rewrite Ef. cbv iota. exact Hcase0.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_rle_run : forall s1 p0 po pi,
  dst_rel s1 p0 po pi -> em_inv s1 -> mt_inv p0 ->
  RD.ls_strstart (RD.d_ls p0) + 259 <= 65536 ->
  dst_rel (s5_rle_run s1) (RD.setD_ls (rt_rle_l1 p0) p0) po pi
  /\ em_inv (s5_rle_run s1)
  /\ rt_rle_l1 p0 = RD.setL_matchlen (RD.ls_matchlen (rt_rle_l1 p0)) (RD.d_ls p0)
  /\ (RD.ls_matchlen (rt_rle_l1 p0) = 0
      \/ (3 <= RD.ls_matchlen (rt_rle_l1 p0) <= RD.ls_lookahead (RD.d_ls p0)
          /\ RD.ls_matchlen (rt_rle_l1 p0) <= 258)).
Proof.
  intros s1 p0 po pi Hd He Hm Hss.
  destruct (m_rle_run_g 15 8 s1 p0 po pi Hd (em_inv_w_of s1 He) (mt_inv_to_g p0 Hm) Hss) as (A & B & C & D).
  split; [exact A|]. split; [|split; [exact C | exact D]].
  (* lit_bufsize: the output's geometry is p0's (setD_ls only), 16384 at 15 / 8 *)
  apply em_inv_of_w; [|exact B].
  pose proof (proj1 A) as Gr. unfold geom_rel in Gr. cbv zeta in Gr.
  destruct Gr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Lb & _). rewrite Lb.
  change (RD.d_cfg (RD.setD_ls (rt_rle_l1 p0) p0)) with (RD.d_cfg p0).
  rewrite (cf_lit_bufsize _ (m_cfg_facts p0 Hm)). lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  The symbol                                                            *)
(* ------------------------------------------------------------------------- *)

Theorem m_rle_emit_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s2 p0 l1 po pi,
  dst_rel s2 (RD.setD_ls l1 p0) po pi -> em_inv_w s2 -> mt_inv_g gw gm p0 ->
  1 <= RD.ls_lookahead (RD.d_ls p0) -> RD.ls_strstart (RD.d_ls p0) + 259 <= (2 * 2 ^ gw) ->
  l1 = RD.setL_matchlen (RD.ls_matchlen l1) (RD.d_ls p0) ->
  (RD.ls_matchlen l1 = 0
   \/ (3 <= RD.ls_matchlen l1 <= RD.ls_lookahead (RD.d_ls p0) /\ RD.ls_matchlen l1 <= 258)) ->
  snd (s5_rle_emit s2) = fst (rt_rle_emit_g p0 l1)
  /\ dst_rel (fst (s5_rle_emit s2)) (snd (rt_rle_emit_g p0 l1)) po pi
  /\ em_core_w (fst (s5_rle_emit s2))
  /\ (snd (s5_rle_emit s2) = false -> em_inv_w (fst (s5_rle_emit s2))).
Proof.
  intros gw gm EP s2 p0 l1 po pi Hd He Hm Hla1 Hroom El1 Hml.
  pose proof ((mt_ws_g gw gm) p0 Hm) as Hws.
  pose proof (RK.mi_str _ ((mtg_ms _ _) p0 Hm)) as Hss0.
  pose proof Hd as Hd'. apply m_dst_split in Hd' as [Hl Hn].
  pose proof (lzr_ml _ _ Hl) as Eml. pose proof (lzr_ss _ _ Hl) as Ess. pose proof (lzr_win _ _ Hl) as Hrw.
  cbn [RD.d_ls RD.setD_ls] in Eml, Ess, Hrw.
  assert (Ess1 : RD.ls_strstart l1 = RD.ls_strstart (RD.d_ls p0)) by (rewrite El1; reflexivity).
  assert (Ews1 : RD.ls_windowsize l1 = (2 * 2 ^ gw)) by (rewrite El1; exact Hws).
  assert (Ew1 : RD.ls_window l1 = RD.ls_window (RD.d_ls p0)) by (rewrite El1; reflexivity).
  rewrite Ews1 in Hrw. unfold arr_rel in Hrw.
  unfold s5_rle_emit, rt_rle_emit_g. cbv zeta.
  rewrite Eml. change DS.MIN_MATCH with 3. change RC.MIN_MATCH with 3.
  destruct (Z.leb_spec 3 (RD.ls_matchlen l1)) as [Mt|Lt].
  - (* a run: (length, distance 1) *)
    destruct ((ep_dist _ EP) s2 (RD.setD_ls l1 p0) po pi 1 (RD.ls_matchlen l1 - 3) Hd He
      ltac:(rewrite (lbs_of_dst_g gw gm _ _ _ _ Hd ((m_cfg_facts_g gw gm) p0 Hm)); lia) ltac:(lia))
      as (T1 & T2 & T3 & T4).
    cbn [RD.d_cfg RD.d_ts RD.setD_ls] in T1, T2, T3, T4 |- *.
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Trees.tr_tally_dist s2 1 (RD.ls_matchlen l1 - 3)) as [st bf] eqn:ET.
    destruct (RT.tr_tally_dist 1 (RD.ls_matchlen l1 - 3) (RC.dg_sym_end (RD.d_cfg p0)) (RD.d_ts p0))
      as [bf' ts'] eqn:ER.
    cbn [fst snd] in T1, T2, T3, T4 |- *. subst bf'.
    rewrite rt_ts_ls in T1. set (P1 := RD.setD_ts ts' p0) in *.
    pose proof T1 as T1'. apply m_dst_split in T1' as [Hlz Hnl].
    pose proof (lzr_ml _ _ Hlz) as Eml'. pose proof (lzr_la _ _ Hlz) as Ela'. pose proof (lzr_ss _ _ Hlz) as Ess'.
    cbn [RD.d_ls RD.setD_ls] in Eml', Ela', Ess'.
    assert (A1 : lz_rel (DS.set_lookahead st (DS.ds_lookahead st - DS.ds_match_length st))
                        (RD.setD_ls (RD.setL_lookahead (RD.ls_lookahead l1 - RD.ls_matchlen l1) l1) P1))
      by (apply lz_set_lookahead; [exact Hlz | rewrite Ela', Eml'; reflexivity]).
    assert (A2 : lz_rel (DS.set_strstart (DS.set_lookahead st (DS.ds_lookahead st - DS.ds_match_length st))
                           (DS.ds_strstart (DS.set_lookahead st (DS.ds_lookahead st - DS.ds_match_length st))
                            + DS.ds_match_length (DS.set_lookahead st (DS.ds_lookahead st - DS.ds_match_length st))))
                        (RD.setD_ls (RD.setL_strstart (RD.ls_strstart l1 + RD.ls_matchlen l1)
                                       (RD.setL_lookahead (RD.ls_lookahead l1 - RD.ls_matchlen l1) l1)) P1)).
    { apply lz_set_strstart; [exact A1|].
      rewrite ds_strstart__set_lookahead, ds_match_length__set_lookahead, Ess', Eml'. reflexivity. }
    set (st2 := DS.set_strstart (DS.set_lookahead st (DS.ds_lookahead st - DS.ds_match_length st))
                  (DS.ds_strstart (DS.set_lookahead st (DS.ds_lookahead st - DS.ds_match_length st))
                   + DS.ds_match_length (DS.set_lookahead st (DS.ds_lookahead st - DS.ds_match_length st)))) in *.
    set (l3 := RD.setL_strstart (RD.ls_strstart l1 + RD.ls_matchlen l1)
                 (RD.setL_lookahead (RD.ls_lookahead l1 - RD.ls_matchlen l1) l1)) in *.
    assert (A3 : lz_rel (DS.set_match_length st2 0) (RD.setD_ls (RD.setL_matchlen 0 l3) P1))
      by (apply lz_set_match_length; [exact A2 | reflexivity]).
    split; [reflexivity|].
    assert (Hvf : nonlz_view (DS.set_match_length st2 0) = nonlz_view st) by reflexivity.
    split.
    + replace (RD.setD_ls (RD.setL_matchlen 0 l3) (RD.setD_ts ts' (RD.setD_ls l1 p0)))
        with (RD.setD_ls (RD.setL_matchlen 0 l3) (RD.setD_ls l1 P1)) by (subst P1; destruct p0; reflexivity).
      eapply m_lz_step; [exact T1 | exact Hvf | exact A3].
    + split; [exact (em_core_w_frame st _ (MFill2.m_em_of_nonlz _ _ Hvf) T3)|].
      intros E. exact (em_inv_w_frame st _ (MFill2.m_em_of_nonlz _ _ Hvf) (T4 E)).
  - (* a literal *)
    set (c := RD.ls_window (RD.setL_matchlen 0 (RD.d_ls p0)) (RD.ls_strstart (RD.setL_matchlen 0 (RD.d_ls p0)))).
    assert (Ew : arr_get (DS.ds_window s2) (DS.ds_strstart s2) = c).
    { pose proof (RK.mi_room _ ((mtg_ms _ _) p0 Hm)) as Hrm. rewrite Hws in Hrm.
      rewrite Ess, Ess1. subst c. cbn [RD.ls_window RD.ls_strstart RD.setL_matchlen].
      rewrite <- Ew1. apply Hrw. lia. }
    rewrite Ew.
    destruct ((ep_lit _ EP) s2 (RD.setD_ls l1 p0) po pi c Hd He
      ltac:(rewrite (lbs_of_dst_g gw gm _ _ _ _ Hd ((m_cfg_facts_g gw gm) p0 Hm)); lia)) as (T1 & T2 & T3 & T4).
    cbn [RD.d_cfg RD.d_ts RD.setD_ls] in T1, T2, T3, T4 |- *.
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Trees.tr_tally_lit s2 c) as [st bf] eqn:ET.
    destruct (RT.tr_tally_lit c (RC.dg_sym_end (RD.d_cfg p0)) (RD.d_ts p0)) as [bf' ts'] eqn:ER.
    cbn [fst snd] in T1, T2, T3, T4 |- *. subst bf'.
    rewrite rt_ts_ls in T1. set (P1 := RD.setD_ts ts' p0) in *.
    pose proof T1 as T1'. apply m_dst_split in T1' as [Hlz Hnl].
    pose proof (lzr_la _ _ Hlz) as Ela'. pose proof (lzr_ss _ _ Hlz) as Ess'.
    cbn [RD.d_ls RD.setD_ls] in Ela', Ess'.
    assert (C1 : lz_rel (DS.set_lookahead st (DS.ds_lookahead st - 1))
                        (RD.setD_ls (RD.setL_lookahead (RD.ls_lookahead l1 - 1) l1) P1))
      by (apply lz_set_lookahead; [exact Hlz | rewrite Ela'; reflexivity]).
    assert (C2 : lz_rel (DS.set_strstart (DS.set_lookahead st (DS.ds_lookahead st - 1))
                           (DS.ds_strstart (DS.set_lookahead st (DS.ds_lookahead st - 1)) + 1))
                        (RD.setD_ls (RD.setL_strstart (RD.ls_strstart (RD.setL_matchlen 0 (RD.d_ls p0)) + 1)
                                       (RD.setL_lookahead (RD.ls_lookahead l1 - 1) l1)) P1)).
    { apply lz_set_strstart; [exact C1|].
      rewrite ds_strstart__set_lookahead, Ess', Ess1. reflexivity. }
    split; [reflexivity|].
    set (sfin := DS.set_strstart (DS.set_lookahead st (DS.ds_lookahead st - 1))
                   (DS.ds_strstart (DS.set_lookahead st (DS.ds_lookahead st - 1)) + 1)) in *.
    assert (Hvf : nonlz_view sfin = nonlz_view st) by reflexivity.
    split.
    + replace (RD.setD_ls (RD.setL_strstart (RD.ls_strstart (RD.setL_matchlen 0 (RD.d_ls p0)) + 1)
                             (RD.setL_lookahead (RD.ls_lookahead l1 - 1) l1))
                 (RD.setD_ts ts' (RD.setD_ls l1 p0)))
        with (RD.setD_ls (RD.setL_strstart (RD.ls_strstart (RD.setL_matchlen 0 (RD.d_ls p0)) + 1)
                             (RD.setL_lookahead (RD.ls_lookahead l1 - 1) l1))
                 (RD.setD_ls l1 P1)) by (subst P1; destruct p0; reflexivity).
      eapply m_lz_step; [exact T1 | exact Hvf | exact C2].
    + split; [exact (em_core_w_frame st _ (MFill2.m_em_of_nonlz _ _ Hvf) T3)|].
      intros E. exact (em_inv_w_frame st _ (MFill2.m_em_of_nonlz _ _ Hvf) (T4 E)).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_rle_emit : forall s2 p0 l1 po pi,
  dst_rel s2 (RD.setD_ls l1 p0) po pi -> em_inv s2 -> mt_inv p0 ->
  1 <= RD.ls_lookahead (RD.d_ls p0) -> RD.ls_strstart (RD.d_ls p0) + 259 <= 65536 ->
  l1 = RD.setL_matchlen (RD.ls_matchlen l1) (RD.d_ls p0) ->
  (RD.ls_matchlen l1 = 0
   \/ (3 <= RD.ls_matchlen l1 <= RD.ls_lookahead (RD.d_ls p0) /\ RD.ls_matchlen l1 <= 258)) ->
  snd (s5_rle_emit s2) = fst (rt_rle_emit_g p0 l1)
  /\ dst_rel (fst (s5_rle_emit s2)) (snd (rt_rle_emit_g p0 l1)) po pi
  /\ em_core (fst (s5_rle_emit s2))
  /\ (snd (s5_rle_emit s2) = false -> em_inv (fst (s5_rle_emit s2))).
Proof.
  intros s2 p0 l1 po pi Hd He Hm Hla Hss El Hml.
  destruct (m_rle_emit_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s2 p0 l1 po pi Hd (em_inv_w_of s2 He) (mt_inv_to_g p0 Hm)
              Hla Hss El Hml) as (A & B & C & D).
  (* lit_bufsize: the output's geometry is p0's (rt_rle_emit_g sets only d_ls and d_ts), 16384 at 15 / 8 *)
  assert (LB : 2048 <= DS.ds_lit_bufsize (fst (s5_rle_emit s2))).
  { pose proof (proj1 B) as Gr. unfold geom_rel in Gr. cbv zeta in Gr.
    destruct Gr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Lb & _). rewrite Lb.
    assert (Cf : RD.d_cfg (snd (rt_rle_emit_g p0 l1)) = RD.d_cfg p0)
      by (unfold rt_rle_emit_g; cbv zeta; repeat match goal with |- context [if ?b then _ else _] => destruct b end;
          reflexivity).
    rewrite Cf, (cf_lit_bufsize _ (m_cfg_facts p0 Hm)). lia. }
  split; [exact A|]. split; [exact B|]. split; [exact (em_core_of_w _ LB C)|].
  intros N. exact (em_inv_of_w _ LB (D N)).
Qed.

(** RT's symbol, field by field. *)
(** RT's symbol, field by field. *)
Lemma rt_rle_emit_facts_g : forall gw gm p0 l1,
  mt_inv_g gw gm p0 -> 1 <= RD.ls_lookahead (RD.d_ls p0) ->
  l1 = RD.setL_matchlen (RD.ls_matchlen l1) (RD.d_ls p0) ->
  (RD.ls_matchlen l1 = 0
   \/ (3 <= RD.ls_matchlen l1 <= RD.ls_lookahead (RD.d_ls p0) /\ RD.ls_matchlen l1 <= 258)) ->
  emit_facts p0 (snd (rt_rle_emit_g p0 l1))
  /\ RD.ls_head (RD.d_ls (snd (rt_rle_emit_g p0 l1))) = RD.ls_head (RD.d_ls p0)
  /\ RD.ls_prev (RD.d_ls (snd (rt_rle_emit_g p0 l1))) = RD.ls_prev (RD.d_ls p0)
  /\ RD.ls_matchlen (RD.d_ls (snd (rt_rle_emit_g p0 l1))) = 0.
Proof.
  intros gw gm p0 l1 Hm Hla1 El1 Hml.
  set (ml := RD.ls_matchlen l1) in *. clearbody ml. subst l1.
  unfold rt_rle_emit_g. cbv zeta.
  replace (RD.ls_matchlen (RD.setL_matchlen ml (RD.d_ls p0))) with ml by reflexivity.
  change RC.MIN_MATCH with 3.
  destruct (Z.leb_spec 3 ml) as [Mt|Lt]; cbn [snd].
  - destruct Hml as [H0|Hml]; [lia|].
    split; [|split; [reflexivity | split; reflexivity]].
    constructor; cbn [RD.d_cfg RD.d_wrap RD.d_ls RD.d_strm RD.setD_ls RD.setD_ts]; rt_ls;
      try reflexivity; try lia.
    all: constructor; reflexivity.
  - destruct Hml as [H0|Hml]; [|lia].
    split; [|split; [reflexivity | split; [reflexivity | rt_ls; exact H0]]].
    constructor; cbn [RD.d_cfg RD.d_wrap RD.d_ls RD.d_strm RD.setD_ls RD.setD_ts]; rt_ls;
      try reflexivity; try lia.
    all: constructor; reflexivity.
Qed.
(** The original statements, as the [15] / [8] instances (corollary checks). *)
Local Ltac via_g_close := first [ eassumption | lia | reflexivity
  | (apply s5_geom_to_g; eassumption)
  | (apply cfg_facts_to_g; eassumption)
  | (apply mt_inv_to_g; eassumption)
  | (apply (proj1 (pv_cl_is_g _ _ _)); eassumption)
  | (apply em_inv_w_of; eassumption)
  | (apply em_core_b_to_w; eassumption)
  | (apply em_inv_to_g8; [assumption | apply sg_lit_bufsize; assumption]) ].

Lemma rt_rle_emit_facts : forall p0 l1,
  mt_inv p0 -> 1 <= RD.ls_lookahead (RD.d_ls p0) ->
  l1 = RD.setL_matchlen (RD.ls_matchlen l1) (RD.d_ls p0) ->
  (RD.ls_matchlen l1 = 0
   \/ (3 <= RD.ls_matchlen l1 <= RD.ls_lookahead (RD.d_ls p0) /\ RD.ls_matchlen l1 <= 258)) ->
  emit_facts p0 (snd (rt_rle_emit_g p0 l1))
  /\ RD.ls_head (RD.d_ls (snd (rt_rle_emit_g p0 l1))) = RD.ls_head (RD.d_ls p0)
  /\ RD.ls_prev (RD.d_ls (snd (rt_rle_emit_g p0 l1))) = RD.ls_prev (RD.d_ls p0)
  /\ RD.ls_matchlen (RD.d_ls (snd (rt_rle_emit_g p0 l1))) = 0.
Proof.
  intros. first [ eapply (rt_rle_emit_facts_g 15 8); via_g_close
    | apply s5_geom_of_g; eapply (rt_rle_emit_facts_g 15 8); via_g_close ].
Qed.

(* ------------------------------------------------------------------------- *)
(* 6.  One trip                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem m_rle_step_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s ->
  (fstep_rel_g gw gm) t po pi (msr t) (SBlk.deflate_rle_body s flush) (RD.dr_step flush t).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He.
  destruct ((m_rle_early_g gw gm) s t po pi flush Hd Hm He) as (E1 & E2 & E3 & E4 & E5 & E6).
  cbv zeta in E1, E2, E3, E4, E5, E6.
  rewrite m_s5_rle_body_shape. unfold RD.dr_step. change Base.Z_NO_FLUSH with 0.
  set (p0 := RD.dr_fill t) in *.
  destruct (s5_rle_early s flush) as [s' [o|]] eqn:EE; cbn [fst snd] in E1, E3, E6.
  - destruct o as [| |b]; [destruct E6 | |].
    + (* LBreak *)
      destruct E6 as [C1 C2]. rewrite C1, C2. cbn [fstep_rel_g].
      split; [exact E1|]. split; [exact E2 | exact E3].
    + (* LRet need_more *)
      destruct E6 as [Eb C1]. subst b. rewrite C1. cbn [fstep_rel_g].
      split; [reflexivity|]. split; [exact E1|]. split; [exact E2|]. intros _. exact E3.
  - destruct E6 as (C1 & C2 & Hla1). rewrite C1, C2. cbv iota. rewrite m_rt_dr_body_shape.
    destruct ((m_rle_run_g gw gm) s' p0 po pi E1 E3 E2 E4) as (R1 & R2 & R3 & R4).
    set (l1 := rt_rle_l1 p0) in *.
    destruct ((m_rle_emit_g gw gm EP) (s5_rle_run s') p0 l1 po pi R1 R2 E2 Hla1 E4 R3 R4) as (X1 & X2 & X3 & X4).
    destruct ((rt_rle_emit_facts_g gw gm) p0 l1 E2 Hla1 R3 R4) as (Ef & Ehd & Epv & Eml0).
    pose proof ((fb_lz_of_emit_g gw gm) p0 _ E2 Ef) as Hfb.
    destruct (s5_rle_emit (s5_rle_run s')) as [s3 bf] eqn:ES.
    destruct (rt_rle_emit_g p0 l1) as [bf' t3] eqn:ER.
    cbn [fst snd] in X1, X2, X3, X4, Ef, Hfb, Ehd, Epv, Eml0 |- *. subst bf'.
    pose proof ((mt_inv_huff_end_g gw gm) p0 t3 E2 Ef Ehd Epv Eml0
                  ((symnext_of_rel_fr gw gm p0 _ _ po pi) E2 (ef_frame _ _ Ef) X2)) as Hmt3.
    pose proof Ef as [EF Ew Ehw Ema Eml Epl Esum Eadv Ela Ebs Ems Eins Ews].
    unfold rt_flush_step, s5_flush_step.
    destruct bf.
    + (* a flush *)
      destruct ((ep_fb _ EP) s3 t3 po pi 0 X2 X3
                ltac:(rewrite (lbs_of_dst_g gw gm _ _ _ _ X2 ((m_cfg_facts_g gw gm) t3 Hmt3)); lia) Hfb ltac:(lia))
        as (Y1 & Y2 & Y3).
      destruct (rt_fb_frame 0 t3) as [FF FL].
      pose proof (s5_flush_none_avail s3) as Hnav.
      pose proof ((mt_inv_flush_block_g gw gm) 0 t3 Hmt3) as Hmt4.
      destruct (SBlk.flush_block s3 0) as [s4 r5] eqn:EF5.
      destruct (RD.flush_block 0 t3) as [r4 t4] eqn:EF4.
      cbn [fst snd] in Y1, Y2, Y3, FF, FL, Hnav, Hmt4.
      destruct r5 as [bs|]; cbn [option_map] in Y2; subst r4; cbn [fstep_rel_g].
      * split; [reflexivity|]. split; [exact Y1|]. split; [exact Hmt4 | exact Y3].
      * split; [exact Y1|]. split; [exact Hmt4|]. split; [exact (Y3 (Hnav eq_refl))|].
        split; [|rewrite (rf_cfg _ _ FF), (rf_cfg _ _ EF); subst p0; apply dr_fill_cfg].
        unfold msr. rewrite (rf_in _ _ FF), FL. rt_ls. rewrite (rf_in _ _ EF). lia.
    + (* no flush *)
      cbn [fstep_rel_g].
      split; [exact X2|]. split; [exact Hmt3|]. split; [exact (X4 eq_refl)|].
      split; [|rewrite (rf_cfg _ _ EF); subst p0; apply dr_fill_cfg].
      unfold msr. rewrite (rf_in _ _ EF). lia.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_rle_step : forall s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  fstep_rel t po pi (msr t) (SBlk.deflate_rle_body s flush) (RD.dr_step flush t).
Proof.
  intros s t po pi flush Hd Hm He.
  pose proof (m_rle_step_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He)) as G.
  (* the old records back: mt_inv from the 15 / 8 instance at the input's geometry (the wrap is the geometry's),
     em_inv from em_inv_w at the S5 state's lit_bufsize 2 ^ 14 *)
  assert (MT : forall u, RD.d_cfg u = RD.d_cfg t -> mt_inv_g 15 8 u -> mt_inv u).
  { intros u Cu Gu. apply (proj2 (mt_inv_g_15_8 u)). split; [exact Gu|].
    assert (Wu : RC.dg_wrap (RD.d_cfg u) = RD.d_wrap u)
      by (rewrite (mtg_cfg _ _ _ Gu) at 1; unfold cf_geom_g, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    assert (Wt : RC.dg_wrap (RD.d_cfg t) = RD.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    rewrite <- Wu, Cu, Wt. exact (mt_wrap t Hm). }
  assert (EM : forall s' t' po' pi', dst_rel s' t' po' pi' -> mt_inv_g 15 8 t' -> em_inv_w s' -> em_inv s').
  { intros s' t' po' pi' Hd' Gt Ew. apply em_inv_of_w; [|exact Ew].
    rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 s' t' (proj1 Hd') Gt))). lia. }
  pose proof (RtParamsFacts.cf_dr_step flush t) as Cf.
  revert G Cf. destruct (SBlk.deflate_rle_body s flush) as [s' [| |bs]];
    destruct (RD.dr_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel_g fstep_rel RtParamsFacts.rp_st];
    intros G Cf; try exact G.
  - destruct G as (A & B & C & D & E). split; [exact A|]. split; [exact (MT t' Cf B)|].
    split; [exact (EM s' t' po pi A B C)|]. split; [exact D | exact E].
  - destruct G as (A & B & C). split; [exact A|]. split; [exact (MT t' Cf B) | exact (EM s' t' po pi A B C)].
  - destruct G as (A & B & C & D). split; [exact A|]. split; [exact B|].
    split; [exact (MT t' Cf C) | intros N; exact (EM s' t' po pi B C (D N))].
Qed.

(* ------------------------------------------------------------------------- *)
(* 7.  The loop and the whole call                                           *)
(* ------------------------------------------------------------------------- *)

Theorem m_rle_loop_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv_g gw gm t -> em_inv_w s ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  (floop_rel_g gw gm) po pi (SBlk.deflate_rle_loop n s flush) (RD.dr_loop m flush t).
Proof.
  intros gw gm EP. induction n as [|n IH]; intros m s t po pi flush Hd Hm He Hn Hmm;
    pose proof ((msr_nonneg_g gw gm) t Hm) as H0; [lia|].
  destruct m as [|m]; [lia|].
  pose proof ((m_rle_step_g gw gm EP) s t po pi flush Hd Hm He) as Hs.
  cbn [SBlk.deflate_rle_loop RD.dr_loop].
  destruct (SBlk.deflate_rle_body s flush) as [s' [| |bs]];
    destruct (RD.dr_step flush t) as [t'|bs' t'|t']; cbn [fstep_rel_g] in Hs; try contradiction.
  - destruct Hs as (H1 & H2 & H3 & H4 & H5).
    apply IH; try assumption; lia.
  - exact Hs.
  - exact Hs.
Qed.
(* Corollary of the general lemma above. *)
Theorem m_rle_loop : forall n m s t po pi flush,
  dst_rel s t po pi -> mt_inv t -> em_inv s ->
  msr t < Z.of_nat n -> msr t < Z.of_nat m ->
  floop_rel po pi (SBlk.deflate_rle_loop n s flush) (RD.dr_loop m flush t).
Proof.
  intros n m s t po pi flush Hd Hm He Hn Hmm.
  pose proof (m_rle_loop_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) n m s t po pi flush Hd (mt_inv_to_g t Hm)
                (em_inv_w_of s He) Hn Hmm) as G.
  (* the old records back: mt_inv from the 15 / 8 instance at the input's geometry (the wrap is the geometry's),
     em_inv from em_inv_w at the S5 state's lit_bufsize 2 ^ 14 *)
  assert (MT : forall u, RD.d_cfg u = RD.d_cfg t -> mt_inv_g 15 8 u -> mt_inv u).
  { intros u Cu Gu. apply (proj2 (mt_inv_g_15_8 u)). split; [exact Gu|].
    assert (Wu : RC.dg_wrap (RD.d_cfg u) = RD.d_wrap u)
      by (rewrite (mtg_cfg _ _ _ Gu) at 1; unfold cf_geom_g, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    assert (Wt : RC.dg_wrap (RD.d_cfg t) = RD.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    rewrite <- Wu, Cu, Wt. exact (mt_wrap t Hm). }
  assert (EM : forall s' t' po' pi', dst_rel s' t' po' pi' -> mt_inv_g 15 8 t' -> em_inv_w s' -> em_inv s').
  { intros s' t' po' pi' Hd' Gt Ew. apply em_inv_of_w; [|exact Ew].
    rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 s' t' (proj1 Hd') Gt))). lia. }
  pose proof (RtParamsFacts.cf_dr_loop m flush t) as Cf.
  revert G Cf. destruct (SBlk.deflate_rle_loop n s flush) as [s' [bs|]];
    destruct (RD.dr_loop m flush t) as [[bs'|] t']; cbn [floop_rel_g floop_rel snd]; intros G Cf; try exact G.
  - destruct G as (A & B & C & D). split; [exact A|]. split; [exact B|].
    split; [exact (MT t' Cf C) | intros N; exact (EM s' t' po pi B C (D N))].
  - destruct G as (A & B & C). split; [exact A|]. split; [exact (MT t' Cf B) | exact (EM s' t' po pi A B C)].
Qed.

Theorem m_deflate_rle_g : forall gw gm, em_pairs_w (2 ^ (gm + 6)) -> forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv_g gw gm t -> em_inv_w s ->
  bs_of (snd (SBlk.deflate_rle s flush)) = fst (RD.deflate_rle flush t)
  /\ dst_rel (fst (SBlk.deflate_rle s flush)) (snd (RD.deflate_rle flush t)) pre_out pre_in
  /\ mt_inv_g gw gm (snd (RD.deflate_rle flush t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (SBlk.deflate_rle s flush))) <> 0 ->
      em_inv_w (fst (SBlk.deflate_rle s flush))).
Proof.
  intros gw gm EP s t po pi flush Hd Hm He.
  pose proof ((msr_nonneg_g gw gm) t Hm) as H0. unfold msr in H0.
  assert (Hn : msr t < Z.of_nat (SBlk.lz_fuel s)).
  { pose proof Hd as (_ & Hl & _). unfold SBlk.lz_fuel, msr.
    rewrite (MFill4.m_avail_zlen s t po pi Hd), (lzr_la _ _ Hl). lia. }
  assert (Hf : msr t < Z.of_nat (RD.ds_fuel t)) by (unfold RD.ds_fuel, msr; lia).
  pose proof ((m_rle_loop_g gw gm EP) _ _ s t po pi flush Hd Hm He Hn Hf) as HL.
  unfold SBlk.deflate_rle, RD.deflate_rle.
  destruct (SBlk.deflate_rle_loop (SBlk.lz_fuel s) s flush) as [s1 [b|]];
    destruct (RD.dr_loop (RD.ds_fuel t) flush t) as [[b'|] t1]; cbn [floop_rel_g] in HL; try contradiction.
  - exact HL.
  - destruct HL as (H1 & H2 & H3). exact ((m_huff_tail_g gw gm EP) s1 t1 po pi flush H1 H2 H3).
Qed.
(* Corollary of the general lemma above. *)
Theorem m_deflate_rle : forall s t pre_out pre_in flush,
  dst_rel s t pre_out pre_in -> mt_inv t -> em_inv s ->
  bs_of (snd (SBlk.deflate_rle s flush)) = fst (RD.deflate_rle flush t)
  /\ dst_rel (fst (SBlk.deflate_rle s flush)) (snd (RD.deflate_rle flush t)) pre_out pre_in
  /\ mt_inv (snd (RD.deflate_rle flush t))
  /\ (DS.cs_avail_out (DS.ds_strm (fst (SBlk.deflate_rle s flush))) <> 0 ->
      em_inv (fst (SBlk.deflate_rle s flush))).
Proof.
  intros s t pre_out pre_in flush Hd Hm He.
  destruct (m_deflate_rle_g 15 8 (em_pairs_w_hi 8 ltac:(lia)) s t pre_out pre_in flush Hd (mt_inv_to_g t Hm)
              (em_inv_w_of s He)) as (A & B & C & D).
  set (t' := snd (RD.deflate_rle flush t)) in *.
  (* mt_inv back: deflate_rle keeps d_cfg (RtParamsFacts), and the wrap is the geometry's *)
  assert (Mt : mt_inv t').
  { apply (proj2 (mt_inv_g_15_8 _)). split; [exact C|].
    assert (Wu : RC.dg_wrap (RD.d_cfg t') = RD.d_wrap t')
      by (rewrite (mtg_cfg _ _ _ C) at 1; unfold cf_geom_g, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    assert (Wt : RC.dg_wrap (RD.d_cfg t) = RD.d_wrap t)
      by (rewrite (mt_cfg t Hm) at 1; unfold cf_geom_s, RC.defl_geom_wrap; cbn [RC.dg_wrap]; reflexivity).
    rewrite <- Wu. unfold t'. rewrite RtDeflate14Facts.cf_rle, Wt. exact (mt_wrap t Hm). }
  split; [exact A|]. split; [exact B|]. split; [exact Mt|].
  intros N. apply em_inv_of_w; [|exact (D N)].
  rewrite (sg_lit_bufsize _ (s5_geom_of_g _ (m_s5_geom_g 15 8 _ _ (proj1 B) C))). lia.
Qed.

