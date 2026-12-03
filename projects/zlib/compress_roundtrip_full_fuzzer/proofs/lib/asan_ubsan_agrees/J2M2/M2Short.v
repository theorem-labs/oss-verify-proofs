(** * J2M2.M2Short — the slow walk when the first fill leaves inserts parked (J2-M2, RT side;             ,
                )

    When the call's first fill does not drain the parked inserts, the input is spent and lookahead <= 1
    (M2Small).  Then the loop breaks at once (lookahead 0, [short_break_slow]), or runs ONE trip and breaks
    (lookahead 1, [short_step_slow]).  That trip never reads [insert] and inserts nothing:
    - the trip at the view is the view of the trip ([ds_body_view_short]), so SwStep's [ds_step_finish] runs at
      the view;
    - head, prev and insert are kept and strstart moves by one ([ds_body_short_frame]), so after it the inserted
      set is re-chosen as what the chains reach (M2Reach), which stays below the parked inserts ([pend_ok]).
    [slow_short_walk] puts the two together: SlowShortSpec's conclusion from [ins_small].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwArmPre OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLoop OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwPend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREvSnap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame M1After.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import
  M2Ledger M2Reset M2Pend M2Bits M2Inv M2Frame M2Side M2Fill M2Open M2Small M2Reach.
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

Local Ltac lsimpH :=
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
       fst snd] in *.

(** ** 1. A trip's result, and the trip at the view *)

Definition stp (r : DsStep) : DSt := match r with DsCont s => s | DsRet _ s => s | DsBreak s => s end.

Definition step_erase (r1 r2 : DsStep) : Prop :=
  match r1, r2 with
  | DsCont a, DsCont b => a = ins_view b
  | DsRet x a, DsRet y b => x = y /\ a = ins_view b
  | _, _ => False
  end.

Lemma fbo_view : forall last s, flush_block_only last (ins_view s) = ins_view (flush_block_only last s).
Proof.
  intros last [c st lf w ts l strm]. unfold flush_block_only. cbv zeta.
  rewrite ins_view_flush_pending. reflexivity.
Qed.

Lemma fbo_frame : forall last s,
  d_ls (flush_block_only last s) = setL_blockstart (ls_strstart (d_ls s)) (d_ls s)
  /\ zs_in (d_strm (flush_block_only last s)) = zs_in (d_strm s)
  /\ d_status (flush_block_only last s) = d_status s.
Proof.
  intros last s. unfold flush_block_only. cbv zeta.
  match goal with |- context [flush_pending ?x] =>
    destruct (flush_pending_frame x) as (Els & _ & _ & Est & Ein & _) end.
  rewrite Els, Ein, Est. lsimp. split; [reflexivity|]. split; reflexivity.
Qed.

Lemma ds_body_flush_irr : forall f p0, ds_body f p0 = ds_body Z_FINISH p0.
Proof. reflexivity. Qed.

Lemma ds_body_view_short : forall f p0, ls_lookahead (d_ls p0) < MIN_MATCH -> ls_matchlen (d_ls p0) < MIN_MATCH ->
  step_erase (ds_body f (ins_view p0)) (ds_body f p0).
Proof.
  intros f p0 Hla Hml.
  rewrite !ds_body_shape. unfold dsb_ph, dsb_l2, dsb_l1. cbv zeta.
  unfold ins_view. lsimp.
  replace (Z.leb MIN_MATCH (ls_lookahead (d_ls p0))) with false by (symmetry; apply Z.leb_gt; exact Hla).
  cbn [fst snd]. rewrite Z.eqb_refl. cbn [negb andb]. lsimp.
  replace (Z.leb MIN_MATCH (ls_matchlen (d_ls p0))) with false by (symmetry; apply Z.leb_gt; exact Hml).
  cbn [andb].
  destruct (Z.eqb (ls_matchavail (d_ls p0)) 0) eqn:Ema; cbn [negb].
  - cbn [step_erase]. reflexivity.
  - match goal with |- context [fst (tr_tally_lit ?a ?b ?c)] => destruct (fst (tr_tally_lit a b c)) eqn:Ef end.
    + lsimp.
      lazymatch goal with |- step_erase ?L ?R =>
        lazymatch L with context [flush_block_only 0 ?X0] =>
          lazymatch R with context [flush_block_only 0 ?Xk] =>
            replace (flush_block_only 0 X0) with (ins_view (flush_block_only 0 Xk))
              by (rewrite <- fbo_view; reflexivity)
          end end end.
      cbn [ins_view d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm setD_ls setD_ts setD_strm
           ls_lookahead ls_strstart setL_insert zs_availout].
      match goal with |- context [Z.eqb (zs_availout (d_strm ?y)) 0] =>
        destruct (Z.eqb (zs_availout (d_strm y)) 0) end;
        cbn [step_erase]; [split; reflexivity | reflexivity].
    + lsimp. destruct (Z.eqb (zs_availout (d_strm p0)) 0); cbn [step_erase]; [split; reflexivity | reflexivity].
Qed.

Lemma ds_body_short_frame : forall f p0, ls_lookahead (d_ls p0) < MIN_MATCH -> ls_matchlen (d_ls p0) < MIN_MATCH ->
  (forall x, ds_body f p0 <> DsBreak x)
  /\ ls_head (d_ls (stp (ds_body f p0))) = ls_head (d_ls p0)
  /\ ls_prev (d_ls (stp (ds_body f p0))) = ls_prev (d_ls p0)
  /\ ls_insert (d_ls (stp (ds_body f p0))) = ls_insert (d_ls p0)
  /\ ls_strstart (d_ls (stp (ds_body f p0))) = ls_strstart (d_ls p0) + 1
  /\ ls_lookahead (d_ls (stp (ds_body f p0))) = ls_lookahead (d_ls p0) - 1
  /\ zs_in (d_strm (stp (ds_body f p0))) = zs_in (d_strm p0)
  /\ d_status (stp (ds_body f p0)) = d_status p0.
Proof.
  intros f p0 Hla Hml.
  rewrite ds_body_shape. unfold dsb_ph, dsb_l2, dsb_l1. cbv zeta. lsimp.
  replace (Z.leb MIN_MATCH (ls_lookahead (d_ls p0))) with false by (symmetry; apply Z.leb_gt; exact Hla).
  cbn [fst snd]. rewrite Z.eqb_refl. cbn [negb andb]. lsimp.
  replace (Z.leb MIN_MATCH (ls_matchlen (d_ls p0))) with false by (symmetry; apply Z.leb_gt; exact Hml).
  cbn [andb].
  destruct (Z.eqb (ls_matchavail (d_ls p0)) 0) eqn:Ema; cbn [negb].
  - cbn [stp]. lsimp. split; [intros x E; discriminate E|]. repeat split; reflexivity.
  - match goal with |- context [fst (tr_tally_lit ?a ?b ?c)] => destruct (fst (tr_tally_lit a b c)) eqn:Ef end.
    + lsimp.
      match goal with |- context [flush_block_only 0 ?X] =>
        destruct (fbo_frame 0 X) as (Els & Ein & Est); set (Y := flush_block_only 0 X) in * end.
      clearbody Y.
      destruct (Z.eqb (zs_availout (d_strm Y)) 0); cbn [stp]; lsimp; rewrite Els; lsimp;
        (split; [intros x E; discriminate E|]); rewrite ?Ein, ?Est; lsimp; repeat split; reflexivity.
    + lsimp. destruct (Z.eqb (zs_availout (d_strm p0)) 0); cbn [stp]; lsimp;
        (split; [intros x E; discriminate E|]); repeat split; reflexivity.
Qed.

(** ** 2. Fill facts *)

(** After a fill that stops short, a second fill (at the view too) changes nothing. *)
Lemma fill_post : forall g slid s, GeomOk g -> d_cfg s = g ->
  WinInv g slid (d_ls s) (d_strm s) -> CkInv (d_wrap s) (d_strm s) ->
  ds_need s = true -> ls_lookahead (d_ls (ds_fill s)) < MIN_LOOKAHEAD ->
  zs_in (d_strm (ds_fill s)) = []
  /\ ls_strstart (d_ls (ds_fill s)) < dg_w_size g + dg_max_dist g
  /\ (ls_windowsize (d_ls (ds_fill s)) <= ls_highwater (d_ls (ds_fill s))
      \/ ls_strstart (d_ls (ds_fill s)) + ls_lookahead (d_ls (ds_fill s)) + WIN_INIT
         <= ls_highwater (d_ls (ds_fill s))).
Proof.
  intros g slid s Hg Ecfg HW HK Eneed Hshort'.
  set (fuel := (Z.to_nat (zlen (zs_in (d_strm s))) + 2)%nat).
  assert (Esf : ds_fill s = setD_strm (snd (fw_loop fuel g (d_wrap s) (d_ls s) (d_strm s)))
                       (setD_ls (fw_highwater (fst (fw_loop fuel g (d_wrap s) (d_ls s) (d_strm s)))) s))
    by (unfold ds_fill; rewrite Eneed; unfold fill_if, fill_window, fuel; cbv zeta; rewrite Ecfg; reflexivity).
  destruct (fw_loop_pres fuel g (d_wrap s) (d_ls s) (d_strm s) slid Hg HW HK) as (slid1 & HP & HK1).
  pose proof (fw_loop_ss fuel g (d_wrap s) (d_ls s) (d_strm s) Hg
                ltac:(pose proof (wi_ss _ _ _ _ HW); pose proof (wi_la _ _ _ _ HW);
                      pose proof (wi_room _ _ _ _ HW); pose proof (wi_wsize _ _ _ _ HW); lia)
                ltac:(unfold fuel; lia)) as Hss1.
  assert (Hshort0 : ls_lookahead (d_ls s) < MIN_LOOKAHEAD)
    by (unfold ds_need in Eneed; apply Z.ltb_lt in Eneed; exact Eneed).
  assert (Hfuel0 : zlen (zs_in (d_strm s)) < Z.of_nat fuel)
    by (unfold fuel; pose proof (zlen_nonneg (zs_in (d_strm s))); lia).
  rewrite Esf in Hshort' |- *.
  destruct (fw_loop fuel g (d_wrap s) (d_ls s) (d_strm s)) as [l1 st1] eqn:E1.
  pose proof (fw_loop_drain fuel g (d_wrap s) (d_ls s) (d_strm s) slid l1 st1 Hg HW HK Hshort0 Hfuel0 E1)
    as Hdrain.
  cbn [fst snd] in HP, Hss1, Hshort' |- *. lsimpH.
  pose proof (sp_inv _ _ _ _ _ _ _ HP) as HW1.
  destruct (fw_highwater_ls l1) as (Ehs & Ehl & Ehw).
  rewrite Ehl in Hshort'.
  split; [exact (Hdrain Hshort')|]. split; [rewrite Ehs; exact Hss1|].
  apply fw_highwater_post. exact (wi_room _ _ _ _ HW1).
Qed.

Lemma fill_view_noop : forall g slid s, GeomOk g -> d_cfg s = g ->
  WinInv g slid (d_ls s) (d_strm s) -> CkInv (d_wrap s) (d_strm s) ->
  ds_need s = true -> ls_lookahead (d_ls (ds_fill s)) < MIN_LOOKAHEAD ->
  forall b, fill_if b (ins_view (ds_fill s)) = ins_view (ds_fill s).
Proof.
  intros g slid s Hg Ecfg HW HK Eneed Hshort b.
  destruct (fill_post g slid s Hg Ecfg HW HK Eneed Hshort) as (Hin & Hss & Hhw).
  assert (Ecf : d_cfg (ds_fill s) = g).
  { unfold ds_fill. rewrite Eneed. unfold fill_if. cbv zeta. lsimp. exact Ecfg. }
  apply fill_if_noop.
  - change (GeomOk (d_cfg (ds_fill s))). rewrite Ecf. exact Hg.
  - exact Hin.
  - change (ls_strstart (d_ls (ds_fill s)) < dg_w_size (d_cfg (ds_fill s)) + dg_max_dist (d_cfg (ds_fill s))).
    rewrite Ecf. exact Hss.
  - exact Hhw.
Qed.

(** A fill on spent input moves no lookahead and reads nothing. *)
Lemma fw_loop_nil : forall f g w l st, zs_in st = [] -> (0 < f)%nat -> fw_loop f g w l st = (fst (fwp_pre g l), st).
Proof.
  intros [|f] g w l st Hin Hf; [lia|].
  cbn [fw_loop]. rewrite fw_step_shape.
  replace (zlen (zs_in st)) with 0 by (rewrite Hin; reflexivity).
  reflexivity.
Qed.

Lemma fill_nil : forall b t, zs_in (d_strm t) = [] -> 0 <= ls_insert (d_ls t) -> 0 <= dg_max_dist (d_cfg t) ->
  ls_lookahead (d_ls (fill_if b t)) = ls_lookahead (d_ls t) /\ zs_in (d_strm (fill_if b t)) = [].
Proof.
  intros [] t Hin H0 Hmd; [|split; [reflexivity | exact Hin]].
  unfold fill_if, fill_window. cbv zeta.
  rewrite (fw_loop_nil _ (d_cfg t) (d_wrap t) (d_ls t) (d_strm t) Hin) by lia.
  lsimp.
  destruct (fwp_pre_ins (d_cfg t) (d_ls t) H0 Hmd) as (_ & Ela).
  destruct (fw_highwater_ls (fst (fwp_pre (d_cfg t) (d_ls t)))) as (_ & Ehl & _).
  rewrite Ehl, Ela. split; [reflexivity | exact Hin].
Qed.

Lemma fill_drained : forall g slid s, GeomOk g -> d_cfg s = g ->
  WinInv g slid (d_ls s) (d_strm s) -> CkInv (d_wrap s) (d_strm s) ->
  ls_lookahead (d_ls (ds_fill s)) < MIN_LOOKAHEAD -> ds_need s = true /\ zs_in (d_strm (ds_fill s)) = [].
Proof.
  intros g slid s Hg Ecfg HW HK Hshort.
  assert (En : ds_need s = true).
  { unfold ds_fill in Hshort. destruct (ds_need s) eqn:E; [reflexivity|].
    cbn [fill_if] in Hshort. unfold ds_need in E. apply Z.ltb_ge in E. lia. }
  split; [exact En|]. exact (proj1 (fill_post g slid s Hg Ecfg HW HK En Hshort)).
Qed.
