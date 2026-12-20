(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Deflate StoredRt.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require Import
  GtAdlerChunk GtCrcChunk SwWin.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_SwFill () := "I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk8DeflGeom00I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate3LSt00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate5ZStrm00C56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3addC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk9dg_w_sizeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk;dg_max_distC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate;ls_strstartI47Corelib4Init9Datatypes4bool00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00C56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel5Chunk4zlenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate5zs_inK47Corelib7Numbers7BinNums1Z01K47Corelib4Init9Datatypes4prod01K47Corelib4Init9Datatypes4bool01C47Corelib4Init9Datatypes3fstC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate:slide_hashC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate?setL_blockstartC56Stdlib6ZArith6BinInt1Z3subC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate=ls_blockstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate=setL_strstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate?setL_matchstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate=ls_matchstartC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate;setL_windowC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate8win_moveC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel4Base3u32C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate=ls_windowsizeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate<ls_lookaheadC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate9ls_windowC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate9ls_insertC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate;setL_insertK47Corelib4Init9Datatypes4bool02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate7fw_seedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate>setL_lookaheadC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate8win_blitI47Corelib4Init9Datatypes4list00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate8read_bufC47Corelib4Init9Datatypes3sndK47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit4Spec8PngModel7Deflate7fw_stepC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6SwFill7fwp_preC89OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6SwFill8fwp_blit".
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
       zs_in zs_done zs_out zs_availout zs_totalin zs_totalout zs_adler
       zs_datatype
       setZ_in setZ_done setZ_out setZ_availout setZ_totalin setZ_totalout
       setZ_adler setZ_datatype
       fst snd].

(** ** 1. Small byte plumbing *)

Lemma forall_map_u8 : forall l,
  Forall (fun b => 0 <= b < 256) (map u8 l).
Proof.
  induction l as [|x l IH]; cbn [map]; constructor; [|exact IH].
  unfold u8. apply Z.mod_pos_bound. lia.
Qed.

(** ** 2. The named pieces of [fw_step] *)

Definition fwp_slide (g : DeflGeom) (l : LSt) : LSt :=
  let wsize := dg_w_size g in
  let more0 := u32 (ls_windowsize l - ls_lookahead l - ls_strstart l) in
  let l1 := setL_window (win_move 0 wsize (wsize - more0) (ls_window l)) l in
  let l2 := setL_matchstart (ls_matchstart l1 - wsize) l1 in
  let l3 := setL_strstart (ls_strstart l2 - wsize) l2 in
  let l4 := setL_blockstart (ls_blockstart l3 - wsize) l3 in
  let l5 := if Z.ltb (ls_strstart l4) (ls_insert l4)
            then setL_insert (ls_strstart l4) l4 else l4 in
  slide_hash g l5.

Definition fwp_pre (g : DeflGeom) (l : LSt) : LSt * Z :=
  let wsize := dg_w_size g in
  let more0 := u32 (ls_windowsize l - ls_lookahead l - ls_strstart l) in
  if Z.leb (wsize + dg_max_dist g) (ls_strstart l)
  then (fwp_slide g l, more0 + wsize)
  else (l, more0).

Definition fwp_blit (dat : list Z) (l : LSt) : LSt :=
  let l6 := setL_window (win_blit dat (ls_strstart l + ls_lookahead l)
                                  (ls_window l)) l in
  setL_lookahead (ls_lookahead l6 + zlen dat) l6.

Lemma fw_step_shape : forall g wrap l st,
  fw_step g wrap l st
  = if Z.eqb (zlen (zs_in st)) 0
    then (true, fst (fwp_pre g l), st)
    else (false,
          fw_seed g (fwp_blit (fst (read_buf wrap (snd (fwp_pre g l)) st))
                              (fst (fwp_pre g l))),
          snd (read_buf wrap (snd (fwp_pre g l)) st)).
Proof.
  ltac2:(KReplay.run1 (kr_t_SwFill ()) [] "p%1p%2p'2g0000g001US10g0023S11g003US12g0059g005VS13g0063S14f3O1g007Wf3O1O2g009=S15f1O1O2S16g00:eS17Q17g00;ES18g00;_S19Q19Q17Q11O2S1:Q12O2S1;Q17Q1;g00<?S1<g00<\S1=g00>;S1>f2O1O1g00?]S1?O2g00@;S1@Q1:Q12Q1@Q17Q11g00@[S1Ag00A;S1BQ11Q10Q17Q19Q11Q10O2S1Cf0Q1@Q11Q10g00AXS1Df5Q17Q11g00C?S1EQ15g00C\S1Fg00EHS1Gg00EeS1Hg00GOS1IQ1GQ15g00I9S1JQ1Gg00JeS1Kg00LOS1Lg00N7S1MQ1?Q14f5O1Q1GQ14f5O1g00O\S1NQ1GQ1Gg00Q9S1Of3O1g00RcS1Pf3O1O2Q15f3O1O2O1S1QO2g00TLS1Rf3O1O4f3O2S1SO1Q14f5O1O2Q1SO2S1TO1Q14f5O1O2Q1TO2S1UO1Q14f5O1O2Q1UO2S1VO1S1Wg00V2S1XQ1VO1O2g00WXS1YQ1WQ1VO2Q1Vn0100000020101O2Q13Q1QQ14f5O1O2O4S1ZQ1@Q11Q10f3Q1QO4S1[n0100000020100S1\O3S1]O4f2O4Q1@Q1:Q12Q1@Q17Q11g00Y@S1^g00Y`S1_f5g00[DS1`Q13Q1PQ1Lg00\oS1aQ1Bg00^TS1bQ10O1Q12g00_4S1cf4g00`YS1dQ11Q10Q1\O3f2O3S1eO3S1fQ13Q15Q1]O1Q1PQ1]O1O2Q1RQ1]O1O3Q1]O2S1gO1Q1=Q1fO1O2Q1gO2O2O4Q1dQ1bQ10O1Q12Q1eO3O4n0100000020101S1hQ1hO3f0Q1<Q1=Q1>f1O1O1Q1?O2S1iQ17Q17Q18Q1;Q17Q1;f0Q1@Q1:Q12Q1@Q17Q11Q1AQ1BQ11Q10Q1@Q11Q10Q1Df6Q17Q11Q1EQ15Q1FQ1GQ1HQ1IQ1GQ15Q1JQ1GQ1KQ1LQ1MQ1?Q14f6O1Q1GQ14f6O1Q1NQ1GQ1GQ1Of4O1Q1Pf4O1O2Q15f4O1O2O1S1jO2Q1Rf4O1O4f4O2S1kO1Q14f6O1O2Q1kO2S1lO1Q14f6O1O2Q1lO2S1mO1Q14f6O1O2Q1mO2S1nO1S1oQ1XQ1nO1O2Q1YQ1oQ1nO2Q1nn0100000020101O2Q13Q1jQ14f6O1O2O4S1pO3S1qO4f3O4Q1@Q1:Q12Q1@Q17Q11Q1^Q1_f6Q1`Q13Q1PQ1LQ1aQ1BQ1bQ10O1Q12Q1cf5Q1dQ11Q10Q1pO3f3O3S1rO3S1sQ13Q15Q1qO1Q1PQ1qO1O2Q1RQ1qO1O3Q1qO2S1tO1Q1=Q1sO1O2Q1tO2O2O4Q1dQ1bQ10O1Q12Q1rO3O4n0100000020101S1uQ1uO3f0g00a6S1vQ1;Q1@Q1:Q12Q1@Q17Q11Q1AQ1BQ11Q10Q1ZO3S1wO4f2O4O2Q1vQ1;Q1@Q1:Q12Q1@Q17Q11Q1^Q1_f5Q1`Q13Q1PQ1LQ1aQ1BQ1bQ10O1Q12Q1cf4Q1dQ11Q10Q1ZO3f2O3S1xO3S1yQ13Q15Q1wO1Q1PQ1wO1O2Q1RQ1wO1O3Q1wO2S1zO1Q1=Q1yO1O2Q1zO2O2O4Q1dQ1bQ10O1Q12Q1xO3O4O2i201bn0112001020101pB2120Q1iQ17Q17Q18Q1;Q17Q1;f0Q1@Q1:Q12Q1@Q17Q11Q1AQ1BQ11Q10Q1@Q11Q10f4Q1jO4S1{O3S1|O4f3O4Q1@Q1:Q12Q1@Q17Q11Q1^Q1_f6Q1`Q13Q1PQ1LQ1aQ1BQ1bQ10O1Q12Q1cf5Q1dQ11Q10Q1{O3f3O3S1}O3S1~Q13Q15Q1|O1Q1PQ1|O1O2Q1RQ1|O1O3Q1|O2S20O1Q1=Q1~O1O2Q20O2O2O4Q1dQ1bQ10O1Q12Q1}O3O4n0100000020001S21Q21O3f0Q1vQ1;Q1@Q1:Q12Q1@Q17Q11Q1AQ1BQ11Q10Q1[O3S22O4f2O4O2Q1vQ1;Q1@Q1:Q12Q1@Q17Q11Q1^Q1_f5Q1`Q13Q1PQ1LQ1aQ1BQ1bQ10O1Q12Q1cf4Q1dQ11Q10Q1[O3f2O3S23O3S24Q13Q15Q22O1Q1PQ22O1O2Q1RQ22O1O3Q22O2S25O1Q1=Q24O1O2Q25O2O2O4Q1dQ1bQ10O1Q12Q23O3O4O2n0112001020001pB2120n0112001020101pB2120Q18Q1;Q17Q1;Q1<Q1=Q1>f0O1O1Q1?O2S26Q1@Q1:Q12Q1@Q17Q11Q1AQ1BQ11Q10Q17Q1CQ16Q1@Q11Q10Q1Df3Q17Q11Q1EQ15Q1FQ1GQ1HQ1IQ1GQ15Q1JQ1GQ1KQ1LQ1MQ1?Q14f3O1Q1GQ14f3O1Q1NQ1GQ1GQ1Of1O1Q1Pf1O1O2Q15f1O1O2O1S27O2Q1Rf1O1O4f1O2S28O1Q14f3O1O2Q28O2S29O1Q14f3O1O2Q29O2S2:O1Q14f3O1O2Q2:O2S2;O1S2<Q1XQ2;O1O2Q1YQ2<Q2;O2Q2;n0100000020101O2Q13Q27Q14f3O1O2O4Q1@Q11Q10f1Q27O4n0100000020100S2=O3S2>O4f0O4Q1@Q1:Q12Q1@Q17Q11Q1^Q1_f3Q1`Q13Q1PQ1LQ1aQ1BQ1bQ10O1Q12Q1cf2Q1dQ11Q10Q2=O3f0O3S2?O3S2@Q13Q15Q2>O1Q1PQ2>O1O2Q1RQ2>O1O3Q2>O2S2AO1Q1=Q2@O1O2Q2AO2O2O4Q1dQ1bQ10O1Q12Q2?O3O4n0100000020101S2BQ2BO3eQ18Q1;g00aPf3f2f1f0O4Q17Q1;Q26Q1@Q1:Q12Q1@Q17Q11Q1AQ1BQ11Q10g00c4f3f1O2S2CO3S2DO4f0O4Q1@Q1:Q12Q1@Q17Q11Q1^Q1_f3g00dIQ1BQ1bQ10O1Q12Q1cf2Q1dQ11Q10Q2CO3f0O3S2EO3Q2DO2O2O4Q1dQ1bQ10O1Q12Q2EO3O4n0100000020000O3ei212stpB0121i221lpB0122i234wrappB0123i241gpB0124o").
Qed.

(** ** 3. Frame lemmas: the hash bookkeeping never touches the region *)

Definition lst_frame (l l' : LSt) : Prop :=
  ls_window l' = ls_window l
  /\ ls_strstart l' = ls_strstart l
  /\ ls_lookahead l' = ls_lookahead l
  /\ ls_blockstart l' = ls_blockstart l
  /\ ls_matchstart l' = ls_matchstart l
  /\ ls_matchlen l' = ls_matchlen l
  /\ ls_prevlen l' = ls_prevlen l
  /\ ls_prevmatch l' = ls_prevmatch l
  /\ ls_matchavail l' = ls_matchavail l
  /\ ls_windowsize l' = ls_windowsize l.

Lemma lst_frame_refl : forall l, lst_frame l l.
Proof. intros l. repeat split. Qed.

Lemma lst_frame_trans : forall l1 l2 l3,
  lst_frame l1 l2 -> lst_frame l2 l3 -> lst_frame l1 l3.
Proof.
  unfold lst_frame. intros l1 l2 l3 A B.
  destruct A as (?&?&?&?&?&?&?&?&?&?), B as (?&?&?&?&?&?&?&?&?&?).
  repeat split; congruence.
Qed.

Lemma fw_insert_frame : forall f g str l,
  lst_frame l (fw_insert f g str l).
Proof.
  induction f as [|f IH]; intros g str l; cbn [fw_insert].
  - apply lst_frame_refl.
  - destruct (Z.eqb (ls_insert l) 0); [apply lst_frame_refl|].
    cbv zeta.
    match goal with
    | |- context [if ?b then ?l4 else fw_insert _ _ _ ?l4] =>
        assert (Hf : lst_frame l l4)
          by (unfold lst_frame; lsimp; repeat split; reflexivity);
        destruct b; [exact Hf|]
    end.
    eapply lst_frame_trans; [| apply IH].
    assumption.
Qed.

Lemma fw_seed_frame : forall g l, lst_frame l (fw_seed g l).
Proof.
  intros g l. unfold fw_seed. cbv zeta.
  destruct (Z.leb MIN_MATCH (ls_lookahead l + ls_insert l));
    [|apply lst_frame_refl].
  eapply lst_frame_trans; [|apply fw_insert_frame].
  unfold lst_frame; lsimp; repeat split; reflexivity.
Qed.

(** A framed move is a [StepPres] no-op. *)
Lemma steppres_of_frame : forall g slid l l' st,
  lst_frame l l' -> WinInv g slid l st -> StepPres g slid slid l l' st st.
Proof.
  intros g slid l l' st Hf Hinv.
  destruct Hf as (Ew&Ess&Ela&Ebs&Ems&Eml&Epl&Epm&Ema&Ews).
  destruct Hinv as [Hss Hla Hroom Hwsz Hslid Hdone Hti Hby Hib Hwin].
  constructor; try lia; try congruence.
  - constructor; try lia; try congruence.
    intros i Hi. rewrite Ew. apply Hwin. lia.
  - exists []. now rewrite app_nil_r.
Qed.

(** ** 4. The slide *)

Lemma fwp_slide_pres : forall g l st slid,
  GeomOk g -> WinInv g slid l st ->
  dg_w_size g + dg_max_dist g <= ls_strstart l ->
  StepPres g slid (slid + dg_w_size g) l (fwp_slide g l) st st.
Proof.
  intros g l st slid Hg Hinv Hsl.
  pose proof (go_ws_lo _ Hg) as Hws262.
  pose proof (go_ws_hi _ Hg) as Hws32.
  pose proof (go_maxd _ Hg) as Hmd.
  pose proof (wi_ss _ _ _ _ Hinv) as Hss.
  pose proof (wi_la _ _ _ _ Hinv) as Hla.
  pose proof (wi_room _ _ _ _ Hinv) as Hroom.
  pose proof (wi_wsize _ _ _ _ Hinv) as Hwsz.
  pose proof (wi_slid _ _ _ _ Hinv) as Hslid.
  pose proof (wi_done _ _ _ _ Hinv) as Hdone.
  pose proof (wi_totin _ _ _ _ Hinv) as Hti.
  pose proof (wi_bytes _ _ _ _ Hinv) as Hby.
  pose proof (wi_inbytes _ _ _ _ Hinv) as Hib.
  assert (Hm0 : u32 (ls_windowsize l - ls_lookahead l - ls_strstart l)
                = ls_windowsize l - ls_lookahead l - ls_strstart l).
  { unfold u32. apply Z.mod_small. lia. }
  unfold fwp_slide. cbv zeta. rewrite Hm0.
  unfold slide_hash. cbv zeta.
  set (wsz := dg_w_size g) in *.
  assert (Hcnt : wsz - (ls_windowsize l - ls_lookahead l - ls_strstart l)
                 = ls_strstart l + ls_lookahead l - wsz) by lia.
  (* the insert clamp changes only [ls_insert]; both branches run the same
     script *)
  destruct (Z.ltb _ _); lsimp;
    (constructor; lsimp; try lia; try reflexivity;
     try (right; lia);
     try (exists []; now rewrite app_nil_r);
     constructor; lsimp; try lia; try assumption;
     intros i Hi;
     unfold win_move;
     rewrite Hcnt;
     destruct (Z.leb_spec 0 i) as [Hi0|Hi0]; [|lia];
     destruct (Z.ltb_spec i (0 + (ls_strstart l + ls_lookahead l - wsz)))
       as [Hi1|Hi1]; [|lia];
     cbn [andb];
     rewrite (wi_win _ _ _ _ Hinv (i - 0 + wsz)) by lia;
     f_equal; lia).
Qed.

(** ** 5. The read + blit *)

Lemma fwp_read_pres : forall g wrap l st slid more,
  WinInv g slid l st -> CkInv wrap st ->
  0 <= more ->
  ls_strstart l + ls_lookahead l + more <= ls_windowsize l ->
  StepPres g slid slid l
    (fwp_blit (fst (read_buf wrap more st)) l)
    st (snd (read_buf wrap more st))
  /\ CkInv wrap (snd (read_buf wrap more st)).
Proof.
  intros g wrap l st slid more Hinv Hck Hm Hfit.
  destruct (read_buf_spec wrap more st Hm)
    as (Hdat & Hin & Hdone & Htot & Hout & Havo & Htoto & Hdt).
  pose proof (read_buf_len wrap more st Hm) as Hlen.
  pose proof (wi_ss _ _ _ _ Hinv) as Hss.
  pose proof (wi_la _ _ _ _ Hinv) as Hla.
  pose proof (wi_room _ _ _ _ Hinv) as Hroom.
  pose proof (wi_wsize _ _ _ _ Hinv) as Hwsz.
  pose proof (wi_slid _ _ _ _ Hinv) as Hslid.
  pose proof (wi_done _ _ _ _ Hinv) as Hdn.
  pose proof (wi_totin _ _ _ _ Hinv) as Hti.
  pose proof (wi_bytes _ _ _ _ Hinv) as Hby.
  pose proof (wi_inbytes _ _ _ _ Hinv) as Hib.
  assert (Hdb : Forall (fun b => 0 <= b < 256) (fst (read_buf wrap more st)))
    by (rewrite Hdat; apply forall_map_u8).
  assert (Hdl : 0 <= zlen (fst (read_buf wrap more st)) <= more).
  { rewrite Hlen. unfold zlen in *. lia. }
  split; [|apply read_buf_ckinv; assumption].
  unfold fwp_blit. cbv zeta.
  constructor; lsimp; try lia; try assumption;
    try (left; reflexivity).
  - (* the invariant at the new state *)
    constructor; lsimp; try lia.
    + (* done length *) rewrite Hdone. unfold zlen in *.
      rewrite length_app. lia.
    + (* totalin *) rewrite Htot, Hdone. unfold zlen in *.
      rewrite length_app. lia.
    + (* done bytes *) rewrite Hdone. apply Forall_app. now split.
    + (* input bytes *) rewrite Hin. now apply forall_skipn.
    + (* the window read *)
      intros i Hi.
      unfold win_blit. cbv zeta.
      rewrite Hdone.
      destruct (Z.leb_spec (ls_strstart l + ls_lookahead l) i) as [Hge|Hlt].
      * (* the fresh bytes *)
        destruct (Z.ltb_spec i (ls_strstart l + ls_lookahead l
                                + zlen (fst (read_buf wrap more st))))
          as [Hi2|Hi2]; [|unfold zlen in *; lia].
        cbn [andb].
        unfold zlist.
        rewrite app_nth2 by (unfold zlen in *; lia).
        f_equal. unfold zlen in *. lia.
      * (* the old region *)
        cbn [andb].
        rewrite app_nth1 by (unfold zlen in *; lia).
        apply (wi_win _ _ _ _ Hinv). lia.
  - (* done extension *) exists (fst (read_buf wrap more st)). exact Hdone.
  - (* conservation *)
    rewrite Hdone, Hin, Hdat, <- app_assoc.
    f_equal.
    rewrite stored_map_u8_id by (apply forall_firstn; exact Hib).
    apply firstn_skipn.
Qed.

(** ** 6. One [fw_step] *)

Lemma fwp_pre_pres : forall g l st slid,
  GeomOk g -> WinInv g slid l st ->
  exists slid',
    StepPres g slid slid' l (fst (fwp_pre g l)) st st
    /\ ls_strstart (fst (fwp_pre g l)) + ls_lookahead (fst (fwp_pre g l))
         + snd (fwp_pre g l)
       = ls_windowsize (fst (fwp_pre g l))
    /\ 0 <= snd (fwp_pre g l).
Proof.
  intros g l st slid Hg Hinv.
  pose proof (wi_room _ _ _ _ Hinv) as Hroom.
  pose proof (wi_ss _ _ _ _ Hinv) as Hss.
  pose proof (wi_la _ _ _ _ Hinv) as Hla.
  pose proof (wi_wsize _ _ _ _ Hinv) as Hwsz.
  pose proof (go_ws_lo _ Hg) as Hws262.
  pose proof (go_ws_hi _ Hg) as Hws32.
  pose proof (go_maxd _ Hg) as Hmd.
  assert (Hm0 : u32 (ls_windowsize l - ls_lookahead l - ls_strstart l)
                = ls_windowsize l - ls_lookahead l - ls_strstart l).
  { unfold u32. apply Z.mod_small. lia. }
  unfold fwp_pre. cbv zeta. rewrite Hm0.
  destruct (Z.leb_spec (dg_w_size g + dg_max_dist g) (ls_strstart l))
    as [Hsl|Hsl]; cbn [fst snd].
  - exists (slid + dg_w_size g).
    pose proof (fwp_slide_pres g l st slid Hg Hinv Hsl) as HP.
    split; [exact HP|].
    pose proof (sp_ss _ _ _ _ _ _ _ HP) as Ess.
    pose proof (sp_lagrow _ _ _ _ _ _ _ HP) as Ela.
    pose proof (wi_wsize _ _ _ _ (sp_inv _ _ _ _ _ _ _ HP)) as Ewsz.
    pose proof (wi_la _ _ _ _ (sp_inv _ _ _ _ _ _ _ HP)) as Hla'.
    (* lookahead is UNCHANGED by the slide, but [sp_lagrow] only gives <=;
       read it off the invariant's done-length equation instead, which pins
       ss' + la' exactly. *)
    pose proof (wi_done _ _ _ _ (sp_inv _ _ _ _ _ _ _ HP)) as Edone'.
    pose proof (wi_done _ _ _ _ Hinv) as Edone.
    split; lia.
  - exists slid.
    split; [apply steppres_refl; exact Hinv|].
    split; lia.
Qed.

Lemma fw_step_pres : forall g wrap l st slid,
  GeomOk g -> WinInv g slid l st -> CkInv wrap st ->
  exists slid',
    StepPres g slid slid' l (snd (fst (fw_step g wrap l st)))
             st (snd (fw_step g wrap l st))
    /\ CkInv wrap (snd (fw_step g wrap l st)).
Proof.
  intros g wrap l st slid Hg Hinv Hck.
  rewrite fw_step_shape.
  destruct (fwp_pre_pres g l st slid Hg Hinv)
    as (slid1 & HP1 & Hfit & Hm0).
  destruct (Z.eqb (zlen (zs_in st)) 0); cbn [fst snd].
  - exists slid1. split; [exact HP1 | exact Hck].
  - pose proof (sp_inv _ _ _ _ _ _ _ HP1) as Hinv1.
    destruct (fwp_read_pres g wrap (fst (fwp_pre g l)) st slid1
                (snd (fwp_pre g l)) Hinv1 Hck Hm0 ltac:(lia))
      as [HP2 Hck2].
    exists slid1. split; [|exact Hck2].
    eapply steppres_trans; [exact HP1|].
    eapply steppres_trans; [exact HP2|].
    apply steppres_of_frame.
    + apply fw_seed_frame.
    + exact (sp_inv _ _ _ _ _ _ _ HP2).
Qed.

(** ** 7. The loop, the high-water bump, and [fill_window] itself *)

Lemma fw_loop_pres : forall f g wrap l st slid,
  GeomOk g -> WinInv g slid l st -> CkInv wrap st ->
  exists slid',
    StepPres g slid slid' l (fst (fw_loop f g wrap l st))
             st (snd (fw_loop f g wrap l st))
    /\ CkInv wrap (snd (fw_loop f g wrap l st)).
Proof.
  induction f as [|f IH]; intros g wrap l st slid Hg Hinv Hck.
  - cbn [fw_loop fst snd]. exists slid.
    split; [apply steppres_refl; exact Hinv | exact Hck].
  - cbn [fw_loop].
    destruct (fw_step_pres g wrap l st slid Hg Hinv Hck) as (slid1 & HP1 & Hck1).
    destruct (fw_step g wrap l st) as [[brk l1] st1] eqn:Estep.
    cbn [fst snd] in HP1, Hck1.
    destruct brk.
    + exists slid1. split; [exact HP1 | exact Hck1].
    + destruct ((Z.ltb (ls_lookahead l1) MIN_LOOKAHEAD)
                  && negb (Z.eqb (zlen (zs_in st1)) 0)).
      * destruct (IH g wrap l1 st1 slid1 Hg
                    (sp_inv _ _ _ _ _ _ _ HP1) Hck1)
          as (slid2 & HP2 & Hck2).
        exists slid2. split; [|exact Hck2].
        eapply steppres_trans; [exact HP1 | exact HP2].
      * exists slid1. split; [exact HP1 | exact Hck1].
Qed.

Lemma fw_highwater_pres : forall g l st slid,
  WinInv g slid l st ->
  StepPres g slid slid l (fw_highwater l) st st.
Proof.
  intros g l st slid Hinv.
  pose proof (wi_ss _ _ _ _ Hinv) as Hss.
  pose proof (wi_la _ _ _ _ Hinv) as Hla.
  unfold fw_highwater. cbv zeta.
  (* every arm writes the window only at or above [strstart + lookahead] *)
  destruct (Z.ltb (ls_highwater l) (ls_windowsize l)) eqn:H1;
    [|apply steppres_refl; exact Hinv].
  destruct (Z.ltb (ls_highwater l) (ls_strstart l + ls_lookahead l)) eqn:H2.
  - destruct Hinv as [Hss2 Hla2 Hroom Hwsz Hslid Hdone Hti Hby Hib Hwin].
    constructor; lsimp; try lia;
      try (exists []; now rewrite app_nil_r);
      try (now rewrite app_nil_r); try reflexivity;
      try (left; reflexivity).
    constructor; lsimp; try lia; try assumption.
    intros i Hi.
    unfold win_zero.
    replace ((ls_strstart l + ls_lookahead l <=? i) && _) with false
      by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
    now apply Hwin.
  - destruct (Z.ltb (ls_highwater l)
                (ls_strstart l + ls_lookahead l + WIN_INIT)) eqn:H3;
      [|apply steppres_refl; exact Hinv].
    apply Z.ltb_ge in H2.
    destruct Hinv as [Hss2 Hla2 Hroom Hwsz Hslid Hdone Hti Hby Hib Hwin].
    constructor; lsimp; try lia;
      try (exists []; now rewrite app_nil_r);
      try (now rewrite app_nil_r); try reflexivity;
      try (left; reflexivity).
    constructor; lsimp; try lia; try assumption.
    intros i Hi.
    unfold win_zero.
    replace ((ls_highwater l <=? i) && _) with false
      by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
    now apply Hwin.
Qed.

Theorem fill_window_pres : forall g wrap l st slid,
  GeomOk g -> WinInv g slid l st -> CkInv wrap st ->
  exists slid',
    StepPres g slid slid' l (fst (fill_window g wrap l st))
             st (snd (fill_window g wrap l st))
    /\ CkInv wrap (snd (fill_window g wrap l st)).
Proof.
  intros g wrap l st slid Hg Hinv Hck.
  unfold fill_window. cbv zeta. cbn [fst snd].
  destruct (fw_loop_pres (Z.to_nat (zlen (zs_in st)) + 2) g wrap l st slid
              Hg Hinv Hck) as (slid1 & HP1 & Hck1).
  exists slid1. split; [|exact Hck1].
  eapply steppres_trans; [exact HP1|].
  apply fw_highwater_pres.
  exact (sp_inv _ _ _ _ _ _ _ HP1).
Qed.

Print Assumptions fill_window_pres.
