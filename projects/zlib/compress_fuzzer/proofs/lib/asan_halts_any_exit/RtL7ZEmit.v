(* SPDX-License-Identifier: MIT *)
(** * RtL7ZEmit — the (7, 15) zlib-format emitter face, CLOSED.

    One of the per-level files for the deflate_slow levels 4-9 (level 7 here),
    made from a single template; keep the levels alike.

    Module [RtL7ZS] is the proved level-6 emitter chain,
    EXTRACTED VERBATIM from the model tree (ZREmitShell from its
    tactics on; ZREmitFace from ZR_ShellPack on; the ZReproG6Q zlib seam
    theorems; the ZREmitClose zlib theorems; the ZREmitDecode strict zlib
    rows), its own definitions shadowing the level-6 originals inside the
    Module, with exactly these substitutions (each checked to occur the
    stated number of times):
      defl_init2 (-1) 8 15 8 0
        -> defl_init2 7 8 15 8 0   (x4)
      dg_level g = 6
        -> dg_level g = 7   (x3)
      dg_level (d_cfg s) = 6
        -> dg_level (d_cfg s) = 7   (x1)
      0x789C
        -> 0x78DA   (x1)
      30876
        -> 30938   (x4)
      [120; 156]
        -> [120; 218]   (x16)
      120 156
        -> 120 218   (x1)
      120, 156,
        -> 120, 218,   (x3)
      156&32
        -> 218&32   (x1)
      unfold zr_deflate, ZR_DEFAULT_LEVEL, ZR_STRATEGY, defl_new.
        -> unfold zr_deflate, ZR_STRATEGY, defl_new.   (x1)
      ZR_DEFAULT_LEVEL
        -> 7   (x7)
      ZRepro_Emitter_default_zlib(?![_\w])
        -> (ZR_EmitterPublishes 7 15 ZR_FramedZlib)   (x3)
          pose proof swtally_geom2_zr as G.
    vm_compute in G.
    exact (proj1 G).
        ->     vm_compute.
    repeat split; vm_compute;
      first [reflexivity | intros H; discriminate H].   (x1)
    The deflate_slow walk, the size accounting (ZReproG6P/ZReproG6Q) and the
    body decode are generic in the geometry; only the configuration value,
    the header word (30938 = [120; 218]) and the call level are pinned.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import
  DeclIface ZRepro ZReproL0 SwWin SwFill SwTally SwChain SwLm SwInv SwEv
  SwStep SwDrain SwInit SwSlow G3Event G5Chain ZReproG6A ZReproG6I
  ZReproG6J ZReproG6K ZReproG6L ZReproG6N ZReproG6O ZReproG6P ZREmitBody
  ZREmitBytes ZRTreeState ZREvSnap ZRSnapGlue ZRThread ZRGzFace Gap7Strict
  ZREmitShell ZREmitFace ZReproG6Q ZREmitClose ZRRawShell Gap7Bridge
  EnoughFitsB14.
Import SymbolIdDeclIface.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RtL7ZEmit () := "I47Corelib7Numbers7BinNums1Z00C47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith6BinInt1Z6shiftrC56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4list00K47Corelib4Init9Datatypes4list02C56Stdlib6ZArith6BinInt1Z6moduloC56Stdlib6ZArith6BinInt1Z4landC56Stdlib6ZArith6BinInt1Z4onesK47Corelib4Init9Datatypes4list01C56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3powK47Corelib7Numbers7BinNums8positive01C46Stdlib6ZArith4ZdivAZ_div_mod_eq_fullC56Stdlib6ZArith6BinInt1Z3mulC46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extI46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K46Stdlib9micromega7EnvRing5PExpr06C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00C56Stdlib6ZArith6BinInt1Z3oppC56Stdlib6ZArith6BinInt1Z7mod_modK46Stdlib9micromega6VarMap1t01C46Stdlib6ZArith4Zdiv?Z_mod_plus_fullC56Stdlib6ZArith6BinInt1Z7div_addC56Stdlib6ZArith6BinInt1Z?shiftr_div_pow2K46Stdlib9micromega=RingMicromega3Op203C56Stdlib6ZArith6BinInt1Z9land_onesC56Stdlib6ZArith6BinInt1Z=shiftr_shiftrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base2u8C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel5Chunk4be32".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Module RtL7ZS.

(* ---- extracted from ZREmitShell.v ---- *)
Local Ltac dsimp :=
  cbn [d_cfg d_status d_lastflush d_wrap d_ts d_ls d_strm
       setD_cfg setD_status setD_lastflush setD_wrap setD_ts setD_ls
       setD_strm
       zs_in zs_done zs_out zs_availout zs_totalin zs_totalout zs_adler
       zs_datatype
       setZ_in setZ_done setZ_out setZ_availout setZ_totalin setZ_totalout
       setZ_adler setZ_datatype
       fst snd].

Local Ltac tsimp :=
  cbn [ts_bw ts_symbuf ts_symnext ts_trees ts_maxcode set_bw
       bw_out bw_buf bw_valid].

(* ==========================================================================
   1.  List arithmetic helpers.
   ========================================================================== *)

Lemma zlen_app : forall (a b : list Z), zlen (a ++ b) = zlen a + zlen b.
Proof.
  intros a b. unfold zlen. rewrite length_app, Nat2Z.inj_add. reflexivity.
Qed.

Lemma zlen_firstn_exact : forall n (l : list Z),
  0 <= n <= zlen l -> zlen (firstn (Z.to_nat n) l) = n.
Proof.
  intros n l [H0 H1]. unfold zlen in *.
  rewrite length_firstn, Nat.min_l.
  - apply Z2Nat.id; exact H0.
  - lia.
Qed.

Lemma skipn_zlen_all : forall (l : list Z), skipn (Z.to_nat (zlen l)) l = [].
Proof.
  intro l. unfold zlen. rewrite Nat2Z.id. apply skipn_all.
Qed.

(* ==========================================================================
   2.  [flush_pending] / [flush_block_only] shapes: the output ledger step,
       the drain fact, and the byte-writer register.
   ========================================================================== *)

Lemma bw_flush_valid0 : forall b, bw_valid b = 0 -> bw_flush b = b.
Proof. intros b Hv. unfold bw_flush. rewrite Hv. reflexivity. Qed.

(** One flush: output grows by exactly the availout drop; availout stays
    nonnegative; a positive leftover availout means the pending queue is
    DRAINED; the register's bit count is [bw_flush]'s. *)
Lemma flush_pending_shape : forall s,
  0 <= zs_availout (d_strm s) ->
  exists mv,
    zs_out (d_strm (flush_pending s)) = zs_out (d_strm s) ++ mv
    /\ zlen mv = zs_availout (d_strm s)
                 - zs_availout (d_strm (flush_pending s))
    /\ 0 <= zs_availout (d_strm (flush_pending s))
    /\ (0 < zs_availout (d_strm (flush_pending s)) ->
        bw_out (ts_bw (d_ts (flush_pending s))) = [])
    /\ bw_valid (ts_bw (d_ts (flush_pending s)))
       = bw_valid (bw_flush (ts_bw (d_ts s))).
Proof.
  intros s Havo.
  unfold flush_pending. cbv zeta.
  set (ts := tr_flush_bits (d_ts s)).
  set (pd := bw_out (ts_bw ts)).
  set (len0 := zlen pd).
  set (len := if Z.ltb (zs_availout (d_strm s)) len0
              then zs_availout (d_strm s) else len0).
  assert (Hpdz : len0 = zlen pd) by reflexivity.
  pose proof (zlen_nonneg pd) as Hpd0.
  assert (Hcase : len = zs_availout (d_strm s)
                  \/ (len = len0 /\ len0 <= zs_availout (d_strm s))).
  { unfold len.
    destruct (Z.ltb (zs_availout (d_strm s)) len0) eqn:El.
    - left; reflexivity.
    - right. split; [reflexivity | apply Z.ltb_ge; exact El]. }
  assert (Hlen_lo : 0 <= len).
  { destruct Hcase as [-> | [-> _]]; lia. }
  assert (Hlen_hi : len <= len0).
  { unfold len.
    destruct (Z.ltb (zs_availout (d_strm s)) len0) eqn:El.
    - apply Z.ltb_lt in El. lia.
    - lia. }
  assert (Hlen_avo : len <= zs_availout (d_strm s)).
  { destruct Hcase as [-> | [-> Hle]]; lia. }
  destruct (Z.eqb len 0) eqn:Elen0.
  - (* nothing moved *)
    apply Z.eqb_eq in Elen0.
    exists []. dsimp.
    rewrite app_nil_r.
    split; [reflexivity|].
    split; [change (zlen (@nil Z)) with 0; lia|].
    split; [exact Havo|].
    split.
    + intro Hpos.
      assert (Hl00 : len0 = 0).
      { destruct Hcase as [Ea | [El _]]; lia. }
      apply zlen_nil. fold pd. lia.
    + reflexivity.
  - (* [len] bytes moved *)
    apply Z.eqb_neq in Elen0.
    dsimp.
    exists (firstn (Z.to_nat len) pd).
    assert (Hfl : zlen (firstn (Z.to_nat len) pd) = len)
      by (apply zlen_firstn_exact; lia).
    split; [reflexivity|].
    split; [rewrite Hfl; lia|].
    split; [lia|].
    split.
    + intro Hpos.
      assert (Hll : len = len0).
      { destruct Hcase as [Ea | [El _]]; lia. }
      rewrite Hll, Hpdz. apply skipn_zlen_all.
    + tsimp. reflexivity.
Qed.

(** The same ledger step for [flush_block_only]: the tree-flush prefix
    does not touch the stream's output/availout fields. *)
Lemma flush_block_only_shape : forall l s,
  0 <= zs_availout (d_strm s) ->
  exists mv,
    zs_out (d_strm (flush_block_only l s)) = zs_out (d_strm s) ++ mv
    /\ zlen mv = zs_availout (d_strm s)
                 - zs_availout (d_strm (flush_block_only l s))
    /\ 0 <= zs_availout (d_strm (flush_block_only l s))
    /\ (0 < zs_availout (d_strm (flush_block_only l s)) ->
        bw_out (ts_bw (d_ts (flush_block_only l s))) = []).
Proof.
  intros l s Havo.
  unfold flush_block_only. cbv zeta.
  match goal with
  | |- context [flush_pending ?X] => set (s2 := X)
  end.
  assert (E2o : zs_out (d_strm s2) = zs_out (d_strm s))
    by (unfold s2; dsimp; reflexivity).
  assert (E2a : zs_availout (d_strm s2) = zs_availout (d_strm s))
    by (unfold s2; dsimp; reflexivity).
  destruct (flush_pending_shape s2 ltac:(rewrite E2a; exact Havo))
    as (mv & Ho & Hl & Hn & Hd & _).
  exists mv.
  rewrite Ho, Hl, E2o, E2a.
  repeat (split; [reflexivity || assumption |]).
  exact Hd.
Qed.

(** The final block's flush windups the bit register: [tr_flush_block]
    at [last = 1] (positive level) ends bit-aligned, and the flush keeps
    it that way. *)
Lemma tr_flush_block_last_valid : forall buf sl lvl strat dt ts0,
  0 < lvl ->
  bw_valid (ts_bw (snd (tr_flush_block buf sl 1 lvl strat dt ts0))) = 0.
Proof.
  intros buf sl lvl strat dt ts0 Hl.
  unfold tr_flush_block.
  rewrite (proj2 (Z.ltb_lt 0 lvl) Hl).
  cbv zeta iota.
  change (Z.eqb 1 0) with false. cbv iota.
  cbn [snd]. tsimp.
  apply (proj2 (bw_windup_empty _)).
Qed.

Lemma flush_block_only_last_valid : forall s,
  0 < dg_level (d_cfg s) ->
  bw_valid (ts_bw (d_ts (flush_block_only 1 s))) = 0.
Proof.
  intros s Hl.
  unfold flush_block_only. cbv zeta.
  match goal with
  | |- context [flush_pending ?X] => set (s2 := X)
  end.
  assert (Hv2 : bw_valid (ts_bw (d_ts s2)) = 0).
  { unfold s2. dsimp. apply tr_flush_block_last_valid. exact Hl. }
  unfold flush_pending. cbv zeta.
  set (ts := tr_flush_bits (d_ts s2)).
  assert (Hvts : bw_valid (ts_bw ts) = 0).
  { unfold ts, tr_flush_bits. tsimp.
    rewrite (bw_flush_valid0 _ Hv2). exact Hv2. }
  destruct (Z.eqb _ 0).
  - dsimp. exact Hvts.
  - dsimp. tsimp. exact Hvts.
Qed.

(* ==========================================================================
   3.  [EvChain] projections: the final state IS the last event's flush,
       the output ledger telescopes, snapshots keep availout nonneg.
   ========================================================================== *)

Lemma evchain_snoc_last : forall evs0 evf bw out avo bw' out' avo',
  EvChain (evs0 ++ [evf]) bw out avo bw' out' avo' ->
  bw' = ts_bw (d_ts (flush_block_only (fe_last evf) (fe_s evf)))
  /\ out' = zs_out (d_strm (flush_block_only (fe_last evf) (fe_s evf)))
  /\ avo' = zs_availout (d_strm (flush_block_only (fe_last evf) (fe_s evf))).
Proof.
  induction evs0 as [|e evs0 IH]; intros evf bw out avo bw' out' avo' HC.
  - cbn [app EvChain] in HC.
    destruct HC as (_ & _ & _ & HC).
    cbn [EvChain] in HC.
    destruct HC as (Hb & Ho & Ha).
    auto.
  - cbn [app EvChain] in HC.
    destruct HC as (_ & _ & _ & HC).
    exact (IH _ _ _ _ _ _ _ HC).
Qed.

Lemma evchain_out_extends : forall evs bw out avo bw' out' avo',
  0 <= avo ->
  EvChain evs bw out avo bw' out' avo' ->
  exists d, out' = out ++ d
    /\ zlen d = avo - avo'
    /\ 0 <= avo'.
Proof.
  induction evs as [|e evs IH]; intros bw out avo bw' out' avo' Havo HC.
  - cbn [EvChain] in HC. destruct HC as (_ & -> & ->).
    exists []. rewrite app_nil_r.
    split; [reflexivity|].
    split; [change (zlen (@nil Z)) with 0; lia|].
    exact Havo.
  - cbn [EvChain] in HC.
    destruct HC as (Hb & Ho & Ha & HC).
    destruct (flush_block_only_shape (fe_last e) (fe_s e)
                ltac:(rewrite Ha; exact Havo))
      as (mv & Fo & Fl & Fn & _).
    destruct (IH _ _ _ _ _ _ Fn HC) as (d & Ho' & Hl' & Ha').
    exists (mv ++ d).
    split.
    + rewrite Ho', Fo, Ho, <- app_assoc. reflexivity.
    + split; [|exact Ha'].
      rewrite zlen_app. lia.
Qed.

Lemma evchain_snapshots_avo : forall evs bw out avo bw' out' avo',
  0 <= avo ->
  EvChain evs bw out avo bw' out' avo' ->
  Forall (fun e => 0 <= zs_availout (d_strm (fe_s e))) evs.
Proof.
  induction evs as [|e evs IH]; intros bw out avo bw' out' avo' Havo HC.
  - constructor.
  - cbn [EvChain] in HC.
    destruct HC as (Hb & Ho & Ha & HC).
    constructor.
    + rewrite Ha. exact Havo.
    + destruct (flush_block_only_shape (fe_last e) (fe_s e)
                  ltac:(rewrite Ha; exact Havo))
        as (mv & _ & _ & Fn & _).
      exact (IH _ _ _ _ _ _ Fn HC).
Qed.

(* ==========================================================================
   4.  The zlib header at the default config, pinned byte-for-byte.
   ========================================================================== *)

(** At level 6 / windowBits 15 / strategy 0 / [strstart = 0] the header
    word is 0x78DA = 30938 and the state change is exactly this tower. *)
Lemma zlib_header_pinned : forall s,
  dg_level (d_cfg s) = 7 ->
  dg_w_bits (d_cfg s) = 15 ->
  dg_strategy (d_cfg s) = 0 ->
  ls_strstart (d_ls s) = 0 ->
  zlib_header s
  = setD_status BUSY_STATE
      (setD_strm (setZ_adler (adler32_z 0 true []) (d_strm s))
         (setD_ts (putShortMSB 30938 (d_ts s)) s)).
Proof.
  intros s Hlvl Hwb Hstrat Hss.
  unfold zlib_header. cbv zeta.
  rewrite Hlvl, Hwb, Hstrat, Hss.
  reflexivity.
Qed.

(** A two-byte pending queue on an aligned register drains completely
    when [avail_out >= 2], and nothing else moves. *)
Lemma flush_pending_two : forall s b0 b1,
  bw_out (ts_bw (d_ts s)) = [b0; b1] ->
  bw_valid (ts_bw (d_ts s)) = 0 ->
  2 <= zs_availout (d_strm s) ->
  zs_out (d_strm (flush_pending s)) = zs_out (d_strm s) ++ [b0; b1]
  /\ zs_availout (d_strm (flush_pending s)) = zs_availout (d_strm s) - 2
  /\ bw_out (ts_bw (d_ts (flush_pending s))) = []
  /\ bw_valid (ts_bw (d_ts (flush_pending s))) = 0
  /\ bw_buf (ts_bw (d_ts (flush_pending s))) = bw_buf (ts_bw (d_ts s))
  /\ d_status (flush_pending s) = d_status s
  /\ d_wrap (flush_pending s) = d_wrap s
  /\ d_cfg (flush_pending s) = d_cfg s
  /\ d_ls (flush_pending s) = d_ls s
  /\ zs_in (d_strm (flush_pending s)) = zs_in (d_strm s)
  /\ zs_done (d_strm (flush_pending s)) = zs_done (d_strm s)
  /\ zs_totalin (d_strm (flush_pending s)) = zs_totalin (d_strm s)
  /\ zs_adler (d_strm (flush_pending s)) = zs_adler (d_strm s)
  /\ ts_symbuf (d_ts (flush_pending s)) = ts_symbuf (d_ts s)
  /\ ts_symnext (d_ts (flush_pending s)) = ts_symnext (d_ts s)
  /\ ts_trees (d_ts (flush_pending s)) TK_L = ts_trees (d_ts s) TK_L
  /\ ts_trees (d_ts (flush_pending s)) TK_D = ts_trees (d_ts s) TK_D.
Proof.
  intros s b0 b1 Hbw Hbv Havo.
  assert (Hfbw : ts_bw (tr_flush_bits (d_ts s)) = ts_bw (d_ts s))
    by (unfold tr_flush_bits; tsimp; apply bw_flush_valid0; exact Hbv).
  unfold flush_pending. cbv zeta.
  rewrite Hfbw, Hbw.
  change (zlen [b0; b1]) with 2.
  rewrite (proj2 (Z.ltb_ge (zs_availout (d_strm s)) 2) Havo).
  change (Z.eqb 2 0) with false. cbv iota.
  change (Z.to_nat 2) with 2%nat.
  cbn [firstn skipn].
  dsimp. tsimp.
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [exact Hbv|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [unfold tr_flush_bits; tsimp; reflexivity|].
  split; [unfold tr_flush_bits; tsimp; reflexivity|].
  split; [unfold tr_flush_bits; tsimp; reflexivity|].
  unfold tr_flush_bits; tsimp; reflexivity.
Qed.

(* ==========================================================================
   5.  The default config, by value.
   ========================================================================== *)

Lemma zr_g15_facts : exists g,
  defl_init2 7 8 15 8 0 = Some g
  /\ dg_level g = 7
  /\ dg_strategy g = 0
  /\ dg_wrap g = 1
  /\ dg_w_bits g = 15
  /\ GeomOk2 g 15 15.
Proof.
  destruct (defl_init2 7 8 15 8 0) as [g|] eqn:Eg.
  - exists g.
    assert (Eg' := Eg). vm_compute in Eg'.
    injection Eg' as Eg''. subst g.
    split; [exact Eg|].
    split; [vm_compute; reflexivity|].
    split; [vm_compute; reflexivity|].
    split; [vm_compute; reflexivity|].
    split; [vm_compute; reflexivity|].
    vm_compute.
    repeat split; vm_compute;
      first [reflexivity | intros H; discriminate H].
  - vm_compute in Eg. discriminate Eg.
Qed.

(* ==========================================================================
   6.  The shell: one [zr_deflate 7 15] call, unrolled to
       the walk pack, with the trailer under the bound seam.
   ========================================================================== *)

Theorem emitter_shell : forall x,
  Forall (fun b => 0 <= b < 256) x ->
  exists g sd bs s' evs,
    defl_init2 7 8 15 8 0 = Some g
    /\ dg_level g = 7
    /\ dg_strategy g = 0
    /\ dg_w_bits g = 15
    /\ GeomOk2 g 15 15
    /\ deflate_slow Z_FINISH sd = (bs, s')
    /\ d_cfg sd = g
    /\ d_wrap sd = 1
    /\ zs_out (d_strm sd) = [120; 218]
    /\ zs_availout (d_strm sd) = zr_deflate_bound 15 (zlen x) - 2
    /\ zs_in (d_strm sd) = x
    /\ zs_done (d_strm sd) = []
    /\ bw_out (ts_bw (d_ts sd)) = []
    /\ bw_valid (ts_bw (d_ts sd)) = 0
    /\ bw_buf (ts_bw (d_ts sd)) = 0
    /\ DsInv g 1 0 (fun _ => False) [] sd
    /\ Forall (EvOk g 1 (zs_done (d_strm s'))) evs
    /\ EvChain evs (ts_bw (d_ts sd)) (zs_out (d_strm sd))
                   (zs_availout (d_strm sd))
                   (ts_bw (d_ts s')) (zs_out (d_strm s'))
                   (zs_availout (d_strm s'))
    /\ zs_done (d_strm s') ++ zs_in (d_strm s') = x
    /\ d_wrap s' = 1
    /\ d_cfg s' = g
    /\ ( (exists evs0 evf,
            evs = evs0 ++ [evf]
            /\ Forall (fun e => fe_last e = 0) evs0
            /\ fe_last evf = 1
            /\ EvTile evs 0 (zlen (zs_done (d_strm s')))
            /\ zs_in (d_strm s') = []
            /\ zs_done (d_strm s') = x
            /\ CkInv 1 (d_strm s')
            /\ zs_totalin (d_strm s') = zlen x
            /\ ( (bs = FinishStarted /\ zs_availout (d_strm s') = 0)
               \/ (bs = FinishDone /\ 0 <= zs_availout (d_strm s')) ))
       \/ (bs = NeedMore /\ zs_availout (d_strm s') = 0
           /\ Forall (fun e => fe_last e = 0) evs) )
    /\ (bs = FinishDone -> 4 <= zs_availout (d_strm s') ->
        exists body,
          zs_out (d_strm s') = [120; 218] ++ body
          /\ zlen body = (zr_deflate_bound 15 (zlen x) - 2)
                         - zs_availout (d_strm s')
          /\ zr_deflate 7 15 x
             = Some ([120; 218] ++ body
                 ++ [u8 (Z.shiftr (Z.shiftr (zs_adler (d_strm s')) 16) 8);
                     u8 (Z.land (Z.shiftr (zs_adler (d_strm s')) 16) 255);
                     u8 (Z.shiftr (Z.land (zs_adler (d_strm s')) 65535) 8);
                     u8 (Z.land (Z.land (zs_adler (d_strm s')) 65535) 255)]))
    /\ (exists te, EvTile evs 0 te /\ te <= zlen (zs_done (d_strm s')))
    /\ ZRTreeInv (d_ts sd)
    /\ ZRTreeInv (d_ts s')
    /\ Forall (EvSnapOk g) evs
    /\ dg_max_dist g = 32506.
Proof.
  intros x Hx.
  destruct zr_g15_facts as (g & Eg & Hlvl & Hstrat & Hwrapg & Hwb & Hgeom).
  set (s1 := setD_strm
               (setZ_availout (zr_deflate_bound 15 (zlen x))
                  (setZ_in x (d_strm (deflate_reset g 1))))
               (deflate_reset g 1)).
  assert (HB : 13 <= zr_deflate_bound 15 (zlen x)).
  { unfold zr_deflate_bound.
    change (zr_wraplen 15) with 6.
    pose proof (zlen_nonneg x) as Hz0.
    pose proof (proj2 (Z.shiftr_nonneg (zlen x) 12) Hz0).
    pose proof (proj2 (Z.shiftr_nonneg (zlen x) 14) Hz0).
    pose proof (proj2 (Z.shiftr_nonneg (zlen x) 25) Hz0).
    lia. }
  assert (Hst1 : d_status s1 = INIT_STATE) by reflexivity.
  assert (Hwr1 : d_wrap s1 = 1) by reflexivity.
  assert (Hcfg1 : d_cfg s1 = g) by reflexivity.
  assert (Havo1 : zs_availout (d_strm s1) = zr_deflate_bound 15 (zlen x))
    by reflexivity.
  assert (Hin1 : zs_in (d_strm s1) = x) by reflexivity.
  assert (Hbw1 : bw_out (ts_bw (d_ts s1)) = []) by (vm_compute; reflexivity).
  assert (Hbv1 : bw_valid (ts_bw (d_ts s1)) = 0) by (vm_compute; reflexivity).
  assert (Hss1 : ls_strstart (d_ls s1) = 0) by (vm_compute; reflexivity).
  assert (Hbs1 : ls_blockstart (d_ls s1) = 0) by (vm_compute; reflexivity).
  (* A1: entry *)
  set (hs := setD_lastflush Z_FINISH s1).
  assert (E1 : deflate Z_FINISH s1 = deflate_body Z_FINISH hs).
  { apply deflate_entry.
    - rewrite Hst1. unfold INIT_STATE, FINISH_STATE. lia.
    - rewrite Havo1. lia.
    - exact Hbw1. }
  (* A2: the header *)
  assert (E2 : deflate_body Z_FINISH hs
               = deflate_run Z_FINISH (flush_pending (zlib_header hs))).
  { apply deflate_body_header.
    - exact Hst1.
    - exact Hwr1.
    - exact Hbw1.
    - exact Hbv1.
    - exact Hss1.
    - change (zs_availout (d_strm hs)) with (zs_availout (d_strm s1)).
      rewrite Havo1. lia. }
  assert (Hpin : zlib_header hs
    = setD_status BUSY_STATE
        (setD_strm (setZ_adler (adler32_z 0 true []) (d_strm hs))
           (setD_ts (putShortMSB 30938 (d_ts hs)) hs))).
  { apply zlib_header_pinned.
    - change (d_cfg hs) with (d_cfg s1). rewrite Hcfg1. exact Hlvl.
    - change (d_cfg hs) with (d_cfg s1). rewrite Hcfg1. exact Hwb.
    - change (d_cfg hs) with (d_cfg s1). rewrite Hcfg1. exact Hstrat.
    - exact Hss1. }
  set (zh := setD_status BUSY_STATE
               (setD_strm (setZ_adler (adler32_z 0 true []) (d_strm hs))
                  (setD_ts (putShortMSB 30938 (d_ts hs)) hs))).
  assert (Hbwzh : bw_out (ts_bw (d_ts zh)) = [120; 218])
    by (vm_compute; reflexivity).
  assert (Hbvzh : bw_valid (ts_bw (d_ts zh)) = 0)
    by (vm_compute; reflexivity).
  assert (Havozh : 2 <= zs_availout (d_strm zh)).
  { unfold zh. dsimp.
    change (zs_availout (d_strm hs)) with (zs_availout (d_strm s1)).
    rewrite Havo1. lia. }
  destruct (flush_pending_two zh 120 218 Hbwzh Hbvzh Havozh)
    as (Fout & Favo & Fbw & Fbv & Fbuf & Fstat & Fwrap & Fcfg & Fls & Fin
        & Fdn & Fti & Fad & Fsb & Fsn & FtL & FtD).
  set (sd := flush_pending zh) in *.
  assert (Houtsd : zs_out (d_strm sd) = [120; 218])
    by (rewrite Fout; vm_compute; reflexivity).
  assert (Havosd : zs_availout (d_strm sd) = zr_deflate_bound 15 (zlen x) - 2)
    by (rewrite Favo; vm_compute; reflexivity).
  assert (Hinsd : zs_in (d_strm sd) = x)
    by (rewrite Fin; vm_compute; reflexivity).
  assert (Hdnsd : zs_done (d_strm sd) = [])
    by (rewrite Fdn; vm_compute; reflexivity).
  assert (Hcfgsd : d_cfg sd = g)
    by (rewrite Fcfg; vm_compute; reflexivity).
  assert (Hwrapsd : d_wrap sd = 1)
    by (rewrite Fwrap; vm_compute; reflexivity).
  assert (Hstatsd : d_status sd = BUSY_STATE)
    by (rewrite Fstat; vm_compute; reflexivity).
  assert (Hlssd : d_ls sd = d_ls (deflate_reset g 1))
    by (rewrite Fls; vm_compute; reflexivity).
  assert (Hbs0 : ls_blockstart (d_ls sd) = 0)
    by (rewrite Hlssd; vm_compute; reflexivity).
  assert (Hbufsd : bw_buf (ts_bw (d_ts sd)) = 0)
    by (rewrite Fbuf; vm_compute; reflexivity).
  (* DsInv at the dispatch state *)
  assert (HI : DsInv g 1 0 (fun _ => False) [] sd).
  { apply (dsinv_init g 15 15 1 x sd Hgeom).
    - exact Hcfgsd.
    - exact Hwrapsd.
    - exact Hlssd.
    - rewrite Fsb. vm_compute. reflexivity.
    - rewrite Fsn. vm_compute. reflexivity.
    - rewrite FtL. vm_compute. reflexivity.
    - rewrite FtD. vm_compute. reflexivity.
    - exact Hinsd.
    - exact Hdnsd.
    - rewrite Fti. vm_compute. reflexivity.
    - split.
      + intros _. rewrite Fad, Hdnsd. vm_compute. reflexivity.
      + intros K. discriminate K.
    - exact Hx. }
  assert (Hmd : dg_max_dist g = 32506).
  { pose proof Eg as Eg2. vm_compute in Eg2.
    injection Eg2 as EgE. rewrite <- EgE. vm_compute. reflexivity. }
  (* the walk *)
  assert (Havosd0 : 0 <= zs_availout (d_strm sd)) by (rewrite Havosd; lia).
  destruct (deflate_slow_finish g 15 15 1 0 (fun _ => False) [] sd
              Hgeom Hstrat HI Havosd0)
    as (bs & s' & evs & Eslow & HFor & HCh & Hcons & Hdnx & Hout & FwS & FcS
        & Htile2 & HTIsw).
  (* dispatch plumbing *)
  assert (Edisp : dispatch Z_FINISH sd = (bs, s')).
  { rewrite (dispatch_slow sd).
    - exact Eslow.
    - rewrite Hcfgsd, Hlvl. lia.
    - rewrite Hcfgsd, Hlvl. lia.
    - rewrite Hcfgsd. exact Hstrat. }
  pose proof (deflate_run_arm sd bs s' Hstatsd Edisp) as Earm.
  (* the tree-state invariant, from the reset state through the header *)
  assert (HTIhs : ZRTreeInv (d_ts hs)) by (exact treeinv_init).
  assert (HTIzh : ZRTreeInv (d_ts zh)).
  { unfold zh. dsimp. unfold putShortMSB.
    apply treeinv_setbw. exact HTIhs. }
  assert (HTIsd : ZRTreeInv (d_ts sd))
    by (apply treeinv_flush_pending; exact HTIzh).
  assert (Hstatsd2 : ts_optlen (d_ts sd) = 0 /\ ts_statlen (d_ts sd) = 0).
  { apply statzero_flush_pending; unfold zh; dsimp;
    unfold putShortMSB, put_byte; apply statzero_setbw; exact statzero_init. }
  assert (Emlsd : ls_matchlen (d_ls sd) = MIN_MATCH - 1)
    by (rewrite Hlssd; vm_compute; reflexivity).
  assert (HSideSd : ZRSideInv g [] sd).
  { refine (conj HTIsd (conj (proj1 Hstatsd2) (conj (proj2 Hstatsd2)
              (conj (Forall_nil _) (conj _ _))))).
    - unfold FarPend. rewrite Emlsd.
      intros Habs. exfalso. unfold MIN_MATCH in Habs. lia.
    - unfold SldInv. rewrite Hbs0.
      intros Habs. exfalso. lia. }
  destruct (HTIsw ltac:(rewrite Hlvl; lia) HSideSd) as (HTIs' & HTIevs).
  (* assemble *)
  exists g, sd, bs, s', evs.
  split; [exact Eg|].
  split; [exact Hlvl|].
  split; [exact Hstrat|].
  split; [exact Hwb|].
  split; [exact Hgeom|].
  split; [exact Eslow|].
  split; [exact Hcfgsd|].
  split; [exact Hwrapsd|].
  split; [exact Houtsd|].
  split; [exact Havosd|].
  split; [exact Hinsd|].
  split; [exact Hdnsd|].
  split; [exact Fbw|].
  split; [exact Fbv|].
  split; [exact Hbufsd|].
  split; [exact HI|].
  split; [exact HFor|].
  split; [exact HCh|].
  split; [rewrite Hcons, Hdnsd, Hinsd; reflexivity|].
  split; [rewrite FwS; exact Hwrapsd|].
  split; [rewrite FcS; exact Hcfgsd|].
  split.
  { destruct Hout as [HL | HR].
    - left.
      destruct HL as (evs0 & evf & Ee & Hz0 & Hl1 & Htile & Ein' & Edone'
                      & HK & Hti' & Hbs2).
      exists evs0, evf.
      split; [exact Ee|].
      split; [exact Hz0|].
      split; [exact Hl1|].
      split.
      { replace (0 + ls_blockstart (d_ls sd)) with 0 in Htile
          by (rewrite Hbs0; lia).
        exact Htile. }
      split; [exact Ein'|].
      assert (Edx : zs_done (d_strm s') = x)
        by (rewrite Edone', Hdnsd, Hinsd; reflexivity).
      split; [exact Edx|].
      split; [exact HK|].
      split; [rewrite Hti', Edx; reflexivity|].
      exact Hbs2.
    - right. exact HR. }
  split.
  2:{ split.
      { destruct Htile2 as (te & Ht2 & Hle2).
        replace (0 + ls_blockstart (d_ls sd)) with 0 in Ht2
          by (rewrite Hbs0; lia).
        exists te. split; [exact Ht2 | exact Hle2]. }
      split; [exact HTIsd|]. split; [exact HTIs'|].
      split; [exact HTIevs | exact Hmd]. }
  (* the FinishDone conditional: trailer + the Some equation *)
  intros Hfd Havo4.
  destruct Hout as [HL | HR].
  2: { destruct HR as (Ebs & _ & _). rewrite Hfd in Ebs. discriminate Ebs. }
  destruct HL as (evs0 & evf & Ee & Hz0 & Hl1 & Htile & Ein' & Edone'
                  & HK & Hti' & Hbs2).
  rewrite Ee in HCh, HFor.
  destruct (evchain_snoc_last _ _ _ _ _ _ _ _ HCh) as (Ebw' & Eout2 & Eavo2).
  rewrite Hl1 in Ebw', Eout2, Eavo2.
  assert (Hsnap0 : 0 <= zs_availout (d_strm (fe_s evf))).
  { pose proof (evchain_snapshots_avo _ _ _ _ _ _ _ Havosd0 HCh) as HFa.
    apply Forall_app in HFa. destruct HFa as [_ HFa].
    apply Forall_inv in HFa. exact HFa. }
  assert (Hbw' : bw_out (ts_bw (d_ts s')) = []).
  { rewrite Ebw'.
    destruct (flush_block_only_shape 1 (fe_s evf) Hsnap0)
      as (mv & _ & _ & _ & Hd).
    apply Hd.
    rewrite <- Eavo2. lia. }
  assert (Hlvlf : 0 < dg_level (d_cfg (fe_s evf))).
  { apply Forall_app in HFor. destruct HFor as [_ HF1].
    apply Forall_inv in HF1.
    destruct HF1 as (Hcf & _).
    rewrite Hcf, Hlvl. lia. }
  assert (Hbv' : bw_valid (ts_bw (d_ts s')) = 0).
  { rewrite Ebw'. apply flush_block_only_last_valid. exact Hlvlf. }
  (* the trailer *)
  set (st := setD_status FINISH_STATE s').
  assert (Hwst : d_wrap st = 1).
  { change (d_wrap st) with (d_wrap s'). rewrite FwS. exact Hwrapsd. }
  assert (Hbwst : bw_out (ts_bw (d_ts st)) = [])
    by (change (d_ts st) with (d_ts s'); exact Hbw').
  assert (Hbvst : bw_valid (ts_bw (d_ts st)) = 0)
    by (change (d_ts st) with (d_ts s'); exact Hbv').
  assert (Havost : 4 <= zs_availout (d_strm st))
    by (change (d_strm st) with (d_strm s'); exact Havo4).
  pose proof (deflate_trailer_zlib st Hwst Hbwst Hbvst Havost) as HT.
  cbv zeta in HT.
  destruct HT as (Etr & Hto & Hwm1 & Hinp & Hdnp & Hadp & Htip).
  (* run -> trailer *)
  rewrite Hfd in Earm. cbv iota in Earm.
  assert (Ewleb : Z.leb (d_wrap (setD_status FINISH_STATE s')) 0 = false).
  { change (d_wrap (setD_status FINISH_STATE s')) with (d_wrap s').
    rewrite FwS, Hwrapsd. reflexivity. }
  rewrite Ewleb in Earm. cbv iota in Earm.
  fold st in Earm.
  (* the body via the output ledger *)
  destruct (evchain_out_extends _ _ _ _ _ _ _ Havosd0 HCh)
    as (body & Ebody & Elenb & _).
  exists body.
  assert (Eout' : zs_out (d_strm s') = [120; 218] ++ body)
    by (rewrite Ebody, Houtsd; reflexivity).
  split; [exact Eout'|].
  split; [rewrite Elenb, Havosd; reflexivity|].
  (* the Some equation *)
  unfold zr_deflate, ZR_STRATEGY, defl_new.
  rewrite Eg. cbv iota.
  rewrite Hwrapg. cbv zeta.
  fold s1.
  rewrite E1, E2, Hpin.
  fold zh. fold sd.
  rewrite Earm, Etr.
  cbv iota.
  change (Z.eqb Z_STREAM_END Z_STREAM_END) with true.
  cbv iota.
  f_equal.
  rewrite Hto.
  change (zs_out (d_strm st)) with (zs_out (d_strm s')).
  rewrite Eout'.
  rewrite <- app_assoc.
  change (zs_adler (d_strm st)) with (zs_adler (d_strm s')).
  reflexivity.
Qed.

(* ---- extracted from ZREmitFace.v ---- *)
Definition ZR_ShellPack (x : list Z) (g : DeflGeom) (sd : DSt)
           (bs : BlockState) (s' : DSt) (evs : list FlushEv) : Prop :=
  defl_init2 7 8 15 8 0 = Some g
  /\ dg_level g = 7
  /\ dg_strategy g = 0
  /\ dg_w_bits g = 15
  /\ GeomOk2 g 15 15
  /\ deflate_slow Z_FINISH sd = (bs, s')
  /\ d_cfg sd = g
  /\ d_wrap sd = 1
  /\ zs_out (d_strm sd) = [120; 218]
  /\ zs_availout (d_strm sd) = zr_deflate_bound 15 (zlen x) - 2
  /\ zs_in (d_strm sd) = x
  /\ zs_done (d_strm sd) = []
  /\ bw_out (ts_bw (d_ts sd)) = []
  /\ bw_valid (ts_bw (d_ts sd)) = 0
  /\ bw_buf (ts_bw (d_ts sd)) = 0
  /\ DsInv g 1 0 (fun _ => False) [] sd
  /\ Forall (EvOk g 1 (zs_done (d_strm s'))) evs
  /\ EvChain evs (ts_bw (d_ts sd)) (zs_out (d_strm sd))
                 (zs_availout (d_strm sd))
                 (ts_bw (d_ts s')) (zs_out (d_strm s'))
                 (zs_availout (d_strm s'))
  /\ zs_done (d_strm s') ++ zs_in (d_strm s') = x
  /\ d_wrap s' = 1
  /\ d_cfg s' = g
  /\ ( (exists evs0 evf,
          evs = evs0 ++ [evf]
          /\ Forall (fun e => fe_last e = 0) evs0
          /\ fe_last evf = 1
          /\ EvTile evs 0 (zlen (zs_done (d_strm s')))
          /\ zs_in (d_strm s') = []
          /\ zs_done (d_strm s') = x
          /\ CkInv 1 (d_strm s')
          /\ zs_totalin (d_strm s') = zlen x
          /\ ( (bs = FinishStarted /\ zs_availout (d_strm s') = 0)
             \/ (bs = FinishDone /\ 0 <= zs_availout (d_strm s')) ))
     \/ (bs = NeedMore /\ zs_availout (d_strm s') = 0
         /\ Forall (fun e => fe_last e = 0) evs) )
  /\ (bs = FinishDone -> 4 <= zs_availout (d_strm s') ->
      exists body,
        zs_out (d_strm s') = [120; 218] ++ body
        /\ zlen body = (zr_deflate_bound 15 (zlen x) - 2)
                       - zs_availout (d_strm s')
        /\ zr_deflate 7 15 x
           = Some ([120; 218] ++ body
               ++ [u8 (Z.shiftr (Z.shiftr (zs_adler (d_strm s')) 16) 8);
                   u8 (Z.land (Z.shiftr (zs_adler (d_strm s')) 16) 255);
                   u8 (Z.shiftr (Z.land (zs_adler (d_strm s')) 65535) 8);
                   u8 (Z.land (Z.land (zs_adler (d_strm s')) 65535) 255)]))
  /\ (exists te, EvTile evs 0 te /\ te <= zlen (zs_done (d_strm s')))
  /\ ZRTreeInv (d_ts sd)
  /\ ZRTreeInv (d_ts s')
  /\ Forall (EvSnapOk g) evs
  /\ dg_max_dist g = 32506.

Lemma emitter_shell_pack : forall x,
  Forall (fun b => 0 <= b < 256) x ->
  exists g sd bs s' evs, ZR_ShellPack x g sd bs s' evs.
Proof.
  intros x Hx.
  destruct (emitter_shell x Hx) as (g & sd & bs & s' & evs & P).
  exists g, sd, bs, s', evs. exact P.
Qed.

(* ==========================================================================
   2.  The two seams.
   ========================================================================== *)

(** The bound seam: the emitted stream fits the bound — the walk exits [FinishDone]
    with the 4 trailer bytes of room.  The bound proof's obligation. *)
Definition ZR_BoundSeam : Prop :=
  forall x g sd bs s' evs,
    Forall (fun b => 0 <= b < 256) x ->
    zlen x < ZR_MAX_INPUT ->
    ZR_ShellPack x g sd bs s' evs ->
    bs = FinishDone /\ 4 <= zs_availout (d_strm s').

(** Walk-threading: the tree-state bundles at every flush event. *)
Definition ZR_ThreadSeam : Prop :=
  forall x g sd bs s' evs,
    Forall (fun b => 0 <= b < 256) x ->
    ZR_ShellPack x g sd bs s' evs ->
    Forall ZR_SpanGuard evs
    /\ Forall (fun e => ZR_DynEntry (d_ts (fe_s e))) evs.

(* ==========================================================================
   3.  Closed arithmetic: the trailer bytes ARE [be32], and the bound is
       at least the fixed overhead.
   ========================================================================== *)

Lemma trailer_bytes_be32 : forall ad,
  [u8 (Z.shiftr (Z.shiftr ad 16) 8);
   u8 (Z.land (Z.shiftr ad 16) 255);
   u8 (Z.shiftr (Z.land ad 65535) 8);
   u8 (Z.land (Z.land ad 65535) 255)] = be32 ad.
Proof.
  ltac2:(KReplay.run1 (kr_t_RtL7ZEmit ()) [] "p%1p%2p%3p'2g0000S10g000NS11Q10g000lS12f0g001LS13g001iS14g002GS15Q15Q15Q15g002lS16O1O1O1S17O1S18O1S19Q14Q17O1S1:O2O2Q10g003QS1;g003kS1<Q10O1g004KS1=Q10g004kS1>f0Q14Q15Q15Q15Q15Q18O1O1O1O1S1?O1S1@O2S1AQ1=Q10Q1>g005KS1BQ12f1Q19O2S1Cg005iS1DQ1:O1S1EO2Q1@O2Q1=Q10Q1>Q12Q1Bf1Q1DQ19O1S1FO2S1GQ1:O2Q1@O2Q1=Q10Q1>Q1BQ1GQ1EO2Q1@O2g006GS1HQ10O1O3O3S1IO3O3Q1=Q10Q1>g006gS1Jf1Q14Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q15Q1?O1O1O1O1O1O1O1O1S1KO1O1O1O1O1O1O1O1O1S1LO2Q1@O2Q1=Q10Q1>Q1Jf1Q14Q1KO1S1MO2S1NQ1@O2S1OQ1=Q10Q1>Q1Jf1Q1@O2S1PQ1@O2Q1=Q10Q1>f1Q1@O2S1QQ1HQ10O1O3O3O3O3S1RO3i201zpB0120Q11Q10Q1>Q12f0Q19O2S1Sg007DS1TQ14Q15Q16O1O1S1UQ1:O2S1VO2Q10Q1;Q1<Q10O1Q1=Q10Q1>Q12f1Q14Q15Q15Q15g007aS1WQ16O1O1O1O1O1S1XO2Q1@O2S1YQ1=Q10Q1AQ1IO3O3Q1RO3pB0120Q11Q10Q1>f0Q1TQ1UQ19O2S1ZO2S1[Q10Q1;Q1<Q10O1Q1=Q10Q1YQ1=Q10Q1>Q1>Q1CQ1VO2Q1@O2S1\Q1=Q10Q1>Q12f0Q1:O2Q1@O2Q1=Q10Q1>Q1Bf0Q1EO2Q1@O2Q1HQ10O1O3O3O3O3Q1RO3pB0120Q11Q10Q1>Q1[Q1VO2Q10Q1;Q1<Q10O1Q1=Q10Q1YQ1=Q10Q1\Q1=Q10Q1>Q12Q1>f1Q1ZO2S1]Q1:O2Q1@O2S1^Q1=Q10Q1AQ1HQ10O1O3O3O3O3Q1RO3pB0120Q11Q10Q1Jf0Q1TQ1UQ1XO2S1_O2Q10Q1;Q1<Q10O1Q1=Q10Q1AQ1=Q10Q1\Q1=Q10Q1^Q1=Q10Q1>Q1>Q1]Q1VO2Q1@O2Q1HQ10O1O3S1`O3S1aO3O3Q1RO3pB0120Q11Q10Q1Jf0Q1ZO2Q10Q1;Q1<Q10O1Q1=Q10Q1>Q1Jf1Q1_O2Q1@O2S1bQ1=Q10Q1>Q1>f0Q1VO2Q1@O2Q1aO3O3Q1RO3pB0120Q11Q10Q1JQ1[Q1VO2Q10Q1;Q1<Q10O1Q1=Q10Q1bQ1=Q10Q1>Q1>Q1Jf1Q1ZO2Q1VO2Q1@O2Q1=Q10Q1AQ1`O3O3O3Q1RO3pB0120g008Ff0Q1MO2Q1;Q10f0Q13g008mS1cQ1MQ1Jf0Q1MO2S1dO2Q1>f0Q1MO2S1eO2O3g009JS1ff1Q1MO2S1gg00:;S1hg00:WS1if1O2Q1hQ1iQ1MO2S1jQ1hQ1iQ1>f3Q1MO2S1kO2pB1000pB1000S1lg00;5S1mf2Q1MO2S1nQ1hQ1if2O2Q1jQ1hQ1iQ1Jf4Q1MO2S1oO2pB1000pB1000S1pg00;fS1qf3Q1MO2S1rg00<GS1sQ1;Q10Q1MQ1iO3S1tO1S1uQ1;Q10f4Q13Q1cQ1MQ1oO2Q1>f4Q1MO2S1vO2O3pB1000S1wg00<`S1xf4Q1MO2S1yg00=GS1zQ1iQ1MO2S1{g00=cS1|Q1hQ1iQ1>f5Q1MO2S1}O2S1~Q1zQ1}Q1MO2O2pB1000S20g00>>S21f5Q1MO2S22Q1zQ1MQ1iO2S23Q1|Q1zQ1MQ1>f6Q1MO2S24O2Q1hQ24Q1iO2O2pB1000S25g00>eS26f6Q1MO2S27Q1tQ1;Q10Q1Jf7Q1MO2S28Q1iO3pB1000S29g00?KS2:f7Q1MO2S2;Q1tQ1;Q10Q1>f8Q1MO2S2<f8O3pB1000S2=Q1Jf8Q1MO2S2>Q10Q1>f9Q1MO2S2?Q10Q10Q10Q10Q1=g00@1S2@g00@]g00AIQ10g00B2Q10g00B[Q10g00C<Q16O1O2g00CZS2AQ10g00DCg00DbS2BO1O2O3Q2AQ10Q2BO2O3g00EAO2Q1HQ2@O1O3Q1<Q2@O1g00EmQ10g00FKS2CQ10f2O2f1Q2CQ10f3O2O4g00FiS2DQ10O1g00GGS2Eg00GkS2FQ10O1g00HVS2Gg00I5S2HQ2Hg00IUS2IQ2EQ2FQ10O1Q2GQ2HQ2HQ2Ig00J5S2JQ2FQ10O1Q2GQ2HQ2HQ2Ig00JYS2KQ2FQ10O1Q2GQ2HQ2HQ2Ig00K=S2LQ10g00KhS2MQ10Q1MO2S2Ng00LKS2OQ2MQ10Q1iO2S2PO4g00M2S2QO7O6g00MRS2RQ2HO1Q2KQ2FQ10O1Q2GQ2HQ2HQ2IQ2LQ10g00N4S2SQ10Q15Q16O1O2S2TQ2Og00NWS2UQ10g00O:S2VQ10Q2NQ2SQ10Q1WQ16O1O2S2WO3Q2SQ10Q16O2S2XO3O4Q2QO7S2YO8Q2RQ2HO1Q2EQ2FQ10O1Q2GQ2HQ2HQ2IQ2YQ2RQ2HO1Q2KQ2FQ10O1Q2GQ2HQ2HQ2IQ2LQ10Q2XQ2OQ2UQ10Q2TQ2VQ10Q2VQ10g00O]Q10Q2WO2Q2MQ10Q1@O2S2ZO3Q2ZO3O3O4Q2QO7O8O8g00P@Q2FQ10O1Q2IO2S2[g00Pbf0f2g00QTS2\g00QnS2]g00RNS2^O2Q1;Q2]g00Rnf0f2O2Q2^O3dg00SZQ10Q1if1O3O4S2_i214__ffpB2121i228__varmappB2122i235__witpB2123i244__x1pB0124i254__x2pB0125i264__x3pB0126Q10Q10Q10Q1tg00T9S2`pB1000Q1;Q10f2Q13Q1cQ1Mf3O2f1O2O3S2apB1000Q2aQ1;Q10f2Q13f3Q1cQ1cg00TVS2bf4O1Q1@O2Q1@O2O2O3pB1000pB1000pB1124pB1125pB1126f0f2f;f1f7f:O5i277__arithpB2127i281rpB2128i291qpB2129i2:2H4pB212:i2;2H3pB212;i2<2H2pB212<i2=2H1pB212=i2>2H0pB212>i2?6__sat0pB212?i2@6__sat1pB212@i2A1HpB212AQ1;Q10Q1eQ13f0Q1cQ1cQ2bQ1dO1Q1@O2Q1@O2O2O3g00U3S2cQ1NQ1@Q1gQ1lQ1nQ1pQ1rQ1wQ1yQ20Q22Q25Q27Q29Q2;Q2=Q2>Q10Q2?Q10Q1HQ2@O1Q1<Q2@O1g00UTS2dQ10O1Q2DQ10O1Q2JQ2FQ10O1Q2GQ2HQ2HQ2IQ2KQ2FQ10O1Q2GQ2HQ2HQ2IQ2LQ10Q2ZQ2OQ2PO4Q2QO7O6Q2[Q2_pB2121pB2122pB2123Q1;Q10Q1@Q1iO3S2eQ2`pB1000f0pB2127S2fpB2128pB2129pB212;pB212<pB212=pB212>pB212ApB212?pB212@O3Q1;Q10Q1>Q1OQ1@O2Q1OO3Q11Q10Q13f2Q1cQ1cQ2bQ1Jf2Q1MO2S2gO1S2hQ1@O2S2iQ1@O2O2S2jQ10Q1;Q10Q1>Q1Jf0Q1@O2Q1@O2Q1>Q1Jf3Q1@O2Q1@O2S2kO3pB0120Q11Q10Q13Q1Jf2Q1@O2S2lQ2iO2S2mQ10Q1;Q10Q1AQ2kO3pB0120Q11Q10Q1>Q2lQ1@O2S2nQ10Q1;Q10f0Q2kO3pB0120Q2\Q10Q2nO2Q1>Q2mQ1@O2g00V2S2oQ2lQ2hQ1@O3O6Q1JQ2jQ1@O2g00VWf2Q2iQ1@Q1fQ1>Q2gQ1@O2S2pQ1@O2Q1hQ1iQ2pO2Q1hQ1iQ1@O2S2qQ1hQ1iQ1>Q1>Q1oQ1@O2S2rQ1@O2S2sO2pB1000pB1000Q1ff3Q1MO2Q1hQ1if3O2Q1jQ1~pB1000pB1000Q1mf4Q1MO2Q1hQ1if4O2Q1jQ1hQ1iQ1Jf6Q1MO2S2tO2pB1000pB1000Q1fQ1Jf5Q1MO2S2uQ1@O2Q1hQ1iQ2uO2Q2qQ1hQ1iQ1>Q28Q1@O2O2pB1000pB1000Q1qf6Q1MO2Q1uQ1;Q10f7Q13Q1cQ1MQ28O2Q1>f7Q1MO2S2vO2O3pB1000Q1xf7Q1MO2Q1{Q1|Q1hQ1iQ2<O2S2wQ1zQ2<Q1MO2O2pB1000Q21f8Q1MO2Q23Q1|Q1zQ1MQ2?O2Q1hQ2?Q1iO2O2pB1000Q26f9Q1MO2Q1tQ1;Q10Q1Jf:Q1MO2S2xQ1iO3pB1000Q2:f:Q1MO2Q1tQ1;Q10Q1>f;Q1MO2f;O3pB1000Q1Jf;Q1MO2Q10Q1>f<Q1MO2S2yQ10Q1qf1Q1@O2Q1sQ2eO1S2zQ1;Q10f2Q13Q1cQ1@Q2lO2Q1>f2Q1@O2S2{O2O3pB1000Q1xf2Q1@O2Q1zQ1iQ1@O2S2|Q1|Q1hQ1iQ1>f3Q1@O2S2}O2Q1zQ2}Q1@O2O2pB1000Q21f3Q1@O2Q1zQ1@Q1iO2S2~Q1|Q1zQ1@Q1>f4Q1@O2S30O2Q1hQ30Q1iO2O2pB1000Q26f4Q1@O2Q2eQ1;Q10Q1Jf5Q1@O2S31Q1iO3pB1000Q2:f5Q1@O2Q2eQ1;Q10Q1>f6Q1@O2S32f6O3pB1000Q1Jf6Q1@O2Q10Q1>f7Q1@O2Q10Q1qf0Q1@O2Q2zQ1;Q10f1Q13Q1cQ1@Q1PO2Q1QO2O3pB1000Q1xf1Q1@O2Q2|Q1|Q1hQ1iQ2{O2Q1zQ2{Q1@O2O2pB1000Q21f2Q1@O2Q2~Q1|Q1zQ1@Q2}O2Q1hQ2}Q1iO2O2pB1000Q26f3Q1@O2Q2eQ1;Q10Q1Jf4Q1@O2S33Q1iO3pB1000Q2:f4Q1@O2Q2eQ1;Q10Q1>f5Q1@O2S34f5O3pB1000Q31Q10Q32Q10Q2fi2B2r1pB212Bi2C2q1pB212Ci2D3H13pB212Di2E3H12pB212Ei2F3H11pB212Fi2G3H10pB212Gi2H2H9pB212Hi2I2r0pB212Ii2J2q0pB212Ji2K2H8pB212Ki2L2H7pB212Li2M2H6pB212Mi2N2H5pB212NpB212:pB2128pB2129pB212;pB212<pB212=pB212>pB212Ai2O6__sat3pB212Oi2P6__sat4pB212Pi2Q6__sat5pB212Qi2R6__sat6pB212RO4O6Q1>f2Q1MO2S35f1O6Q1;Q10Q1>Q1JQ35Q1@O2Q1@O2Q2nO3Q11Q10Q1>Q1kQ1@O2S36Q10Q1;Q10f0Q30O3pB0120S37Q11Q10Q13f3Q1cQ1cQ2bQ1Jf3Q1MO2O1Q1@O2S38Q1@O2O2S39Q10Q1;Q10Q1AQ30O3pB0120Q11Q10Q2}Q37Q2\Q10Q2}O2Q1>Q39Q1@O2Q2of3Q38Q1@O3O6Q1kf2O6Q1>Q36Q1@O2S3:Q2cQ1kQ1@Q1fQ1JQ1kQ1@O2S3;Q1@O2Q1hQ1iQ3;O2Q2qQ1hQ1iQ1>Q1JQ1}Q1@O2Q1@O2S3<O2pB1000pB1000Q1fQ2rQ1@O2Q1hQ1iQ2rO2Q2qQ1hQ1iQ1>Q1>Q2tQ1@O2Q1@O2O2pB1000pB1000Q1ff5Q1MO2Q1hQ1if5O2Q1jQ1hQ1iQ2vO2pB1000pB1000Q1mf6Q1@O2Q1hQ1if6O2Q2qQ1hQ1iQ1Jf8Q1@O2S3=O2pB1000pB1000Q1mf7Q1MO2Q1hQ1if7O2Q1jQ1hQ1iQ1Jf9Q1MO2O2pB1000pB1000Q1mQ2<Q1@O2Q2wQ2qQ1hQ1iQ1JQ1>f:Q1MO2Q1@O2O2pB1000pB1000Q1fQ1Jf9Q1@O2S3>Q1@O2Q1hQ1iQ3>O2Q2qQ1hQ1iQ1>Q1Jf;Q1@O2S3?Q1@O2O2pB1000pB1000Q1fQ2xQ1@O2Q1hQ1iQ2xO2Q2qQ1hQ1iQ1>Q1Jf<Q1MO2S3@Q1@O2O2pB1000pB1000Q1qf;Q1MO2Q1uQ1;Q10f<Q13Q1cQ1MQ3@O2Q2yO2O3pB1000Q1xf<Q1MO2Q1{Q1|Q1hQ1iQ1>f=Q1MO2S3AO2Q1zQ3AQ1MO2O2pB1000Q21f=Q1MO2Q23Q1|Q1zQ1MQ1>f>Q1MO2S3BO2Q1hQ3BQ1iO2O2pB1000Q26f>Q1MO2Q1tQ1;Q10Q1Jf?Q1MO2Q1iO3pB1000Q2:f?Q1MO2Q1tQ1;Q10Q1>f@Q1MO2f@O3pB1000Q1Jf@Q1MO2Q10Q1>fAQ1MO2Q10Q1qfBQ1@O2Q2zQ1;Q10fCQ13Q1cQ1@Q1JfCQ1@O2S3CO2Q1>fCQ1@O2O2O3pB1000Q1xfCQ1@O2Q2|Q1|Q1hQ1iQ1>fDQ1@O2S3DO2Q1zQ3DQ1@O2O2pB1000Q21fDQ1@O2Q2~Q1|Q1zQ1@Q1>fEQ1@O2S3EO2Q1hQ3EQ1iO2O2pB1000Q26fEQ1@O2Q2eQ1;Q10Q1JfFQ1@O2Q1iO3pB1000Q2:fFQ1@O2Q2eQ1;Q10Q1>fGQ1@O2S3FfGO3pB1000Q1JfGQ1@O2S3GQ10Q1>fHQ1@O2S3HQ10Q1qf7Q1@O2S3IQ2zQ1;Q10f8Q13Q1cQ1@Q3=O2Q1>f8Q1@O2O2O3pB1000S3JQ1xf8Q1@O2S3KQ2|Q1|Q1hQ1iQ1>f9Q1@O2S3LO2Q1zQ3LQ1@O2O2pB1000S3MQ21f9Q1@O2S3NQ2~Q1|Q1zQ1@Q1>f:Q1@O2S3OO2Q1hQ3OQ1iO2O2pB1000S3PQ26f:Q1@O2S3QQ2eQ1;Q10Q3?Q1iO3pB1000S3RQ2:f;Q1@O2S3SQ2eQ1;Q10Q1>f<Q1@O2f<O3pB1000S3TQ1Jf<Q1@O2S3UQ10Q1>f=Q1@O2S3VQ10Q1qf?Q1@O2S3WQ2zQ1;Q10f@Q13Q1cQ1@Q1Jf@Q1@O2O2Q1>f@Q1@O2O2O3pB1000S3XQ1xf@Q1@O2S3YQ2|Q1|Q1hQ1iQ1>fAQ1@O2S3ZO2Q1zQ3ZQ1@O2O2pB1000S3[Q21fAQ1@O2S3\Q2~Q1|Q1zQ1@Q1>fBQ1@O2S3]O2Q1hQ3]Q1iO2O2pB1000S3^Q26fBQ1@O2S3_Q2eQ1;Q10Q3CQ1iO3pB1000S3`Q2:fCQ1@O2S3aQ2eQ1;Q10Q3DfDO3pB1000S3bQ1JfDQ1@O2S3cQ10Q3EQ10Q3WQ3XQ3YQ3[Q3\Q3^Q3_Q3`Q3aQ3bQ3cQ10Q3EQ10Q3IQ3JQ3KQ3MQ3NQ3PQ3QQ3RQ3SQ3TQ3UQ10Q3VQ10Q1qfFQ1@O2Q2zQ1;Q10fGQ13Q1cQ1@Q3GO2Q3FO2O3pB1000Q1xfGQ1@O2Q2|Q1|Q1hQ1iQ3HO2Q1zQ3HQ1@O2O2pB1000Q21fHQ1@O2Q2~Q1|Q1zQ1@Q1>fIQ1@O2S3dO2Q1hQ3dQ1iO2O2pB1000Q26fIQ1@O2Q2eQ1;Q10Q1JfJQ1@O2Q1iO3pB1000Q2:fJQ1@O2Q2eQ1;Q10Q1>fKQ1@O2fKO3pB1000Q1JfKQ1@O2Q10Q1>fLQ1@O2Q10Q2fi2S2r5pB212Si2T2q5pB212Ti2U3H33pB212Ui2V3H32pB212Vi2W3H31pB212Wi2X3H30pB212Xi2Y3H29pB212Yi2Z2r4pB212Zi2[2q4pB212[i2\3H28pB212\i2]3H27pB212]i2^3H26pB212^i2_3H25pB212_i2`3H24pB212`i2a2r3pB212ai2b2q3pB212bi2c3H23pB212ci2d3H22pB212di2e3H21pB212ei2f3H20pB212fi2g3H19pB212gi2h2r2pB212hi2i2q2pB212ii2j3H18pB212ji2k3H17pB212ki2l3H16pB212li2m3H15pB212mi2n3H14pB212npB212BpB212CpB212DpB212EpB212FpB212GpB212HpB212IpB212JpB212KpB212LpB212MpB212NpB212:pB2128pB2129pB212;pB212<pB212=pB212>pB212ApB212PpB212QpB212Ri2o6__sat7pB212oi2p6__sat8pB212pi2q6__sat9pB212qi2r7__sat10pB212ri2s7__sat11pB212sO3O6Q1;Q10Q3:Q2}O3Q11Q10Q2rQ10Q1;Q1<Q10O1Q1=Q10Q1>Q1Jf5Q1LO2Q1@O2S3eQ1=Q10f0Q1=Q10Q3<Q1=Q10Q1>Q1>Q1}Q1@O2Q1@O2Q1HQ10O1O3S3fO3O3O3Q1=Q10Q3eQ1=Q10Q1>Q2uQ1@O2S3gQ1=Q10Q1>Q31Q1@O2S3hQ1=Q10Q34Q1HQ10O1O3O3O3O3S3iO3pB0120Q11Q10Q1>Q33Q1@O2S3jQ10Q1;Q1<Q10O1Q1=Q10Q3eQ1=Q10Q3gQ1=Q10f0Q3fO3O3O3Q3iO3pB0120Q11Q10Q30Q10Q1;Q1<Q10O1Q1=Q10Q3eQ1=Q10Q3gQ1=Q10Q3hQ1=Q10f0Q1HQ10O1O3O3O3O3Q3iO3pB0120Q2\Q1<Q10O1Q1=Q10Q1>Q1Jf4Q1LO2Q1@O2Q1=Q10Q2rQ1=Q10Q3jQ1=Q10Q30Q1HQ10O1O3O3O3O3O2Q1>Q1>Q1vQ1@O2Q1@O2f0O6Q1>Q1JQ1vQ1@O2Q1@O2f1O6Q2sf2O6i2t2E4pB212ti2u2E3pB212ui2v2E2pB212vi2w1EpB212wQ12Q1[Q1:O2g00W8S3kQ1[Q1:Q1HQ2@O1Q1<Q2@O1Q2dQ10O1Q2DQ10O1Q2KQ2FQ10O1Q2GQ2HQ2HQ2IQ2LQ10Q2Pg00WaS3lQ2MQ10Q1:O2O4Q2QO7Q2[Q2_pB2121pB2122pB2123Q1hQ1iQ1:O2f0pB2127S3mO3O6Q1SQ3kf0Q19Q1HQ2@O1Q1<Q2@O1Q2dQ10O1Q2DQ10O1Q2KQ2FQ10O1Q2GQ2HQ2HQ2IQ2LQ10Q2PQ3lQ2MQ10Q19O2O4Q2QO7Q2[Q2_pB2121pB2122pB2123Q1hQ1iQ19O2f0pB2127S3nO3O6Q12f0Q1XO2Q3kf0Q1XQ1HQ2@O1Q1<Q2@O1Q2dQ10O1Q2DQ10O1Q2KQ2FQ10O1Q2GQ2HQ2HQ2IQ2LQ10Q2PQ3lQ2MQ10Q1XO2O4Q2QO7Q2[Q2_pB2121pB2122pB2123Q1hQ1iQ1XO2f0pB2127O3O6Q1BQ1[Q1EO2g00XHS3oQ1[Q1:Q3mO3O6Q1Bf0Q1FO2Q3of0Q19Q3nO3O6Q1BQ1SQ1EO2Q3oQ1SQ1:Q3mO3O6Q12Q1SQ1:O2S3pg00Xkf0Q19Q1:Q3mO4O6Q1;Q1<Q10O1Q1=Q10g00YRS3qQ3pO1Q1=Q10Q3qQ1BQ1SQ14Q1WQ1WQ1WQ1WQ1WQ1WQ1WQ16O1O1O1O1O1O1O1S3rO1S3sO2O1Q1=Q10Q3qQ12Q1Bf0Q14Q1WQ1WQ1WQ1WQ1WQ1WQ1WQ1WQ3rO1O1O1O1O1O1O1O1O1O2S3tQ1:O2O1Q1=Q10Q3qQ1BQ3tQ3sO2O1Q1HQ10O1O3O3O3O3g00Zhf0O1O3ei2x2adpB012xo").
Qed.

Lemma zr_bound_lo : forall n, 0 <= n -> 13 <= zr_deflate_bound 15 n.
Proof.
  intros n Hn.
  unfold zr_deflate_bound.
  change (zr_wraplen 15) with 6.
  pose proof (proj2 (Z.shiftr_nonneg n 12) Hn).
  pose proof (proj2 (Z.shiftr_nonneg n 14) Hn).
  pose proof (proj2 (Z.shiftr_nonneg n 25) Hn).
  lia.
Qed.

(* ==========================================================================
   4.  The face, modulo the seams.
   ========================================================================== *)

Theorem emitter_face_modulo :
  ZR_BoundSeam -> ZR_ThreadSeam ->
  (ZR_EmitterPublishes 7 15 ZR_FramedZlib).
Proof.
  intros HBS HTS x HIx.
  destruct HIx as (Hx & Hcap).
  destruct (emitter_shell_pack x Hx) as (g & sd & bs & s' & evs & P).
  destruct (HBS x g sd bs s' evs Hx Hcap P) as (Hfd & Havo4).
  destruct (HTS x g sd bs s' evs Hx P) as (HSpan & HDyn).
  destruct P as (Eg & Hlvl & Hstrat & Hwb & Hgeom & Eslow & Hcfgsd & Hwrapsd
                 & Houtsd & Havosd & Hinsd & Hdnsd & Hbwsd & Hbvsd & Hbufsd
                 & HI & HO & HC & Hcons & Hw' & Hc' & Hout & Hcond
                 & Htile2 & HTIsd & HTIs' & HTIevs & Hmd).
  destruct (Hcond Hfd Havo4) as (body & Eout' & Elenb & Ezr).
  (* the walk ended in the final-block branch *)
  destruct Hout as [HL | HR].
  2: { destruct HR as (Ebs & _ & _). rewrite Hfd in Ebs. discriminate Ebs. }
  destruct HL as (evs0 & evf & Ee & H0s & Hl1 & HT & Ein' & Edone & HK
                  & Hti & _).
  set (ad := zs_adler (d_strm s')).
  exists ([120; 218] ++ body
          ++ [u8 (Z.shiftr (Z.shiftr ad 16) 8);
              u8 (Z.land (Z.shiftr ad 16) 255);
              u8 (Z.shiftr (Z.land ad 65535) 8);
              u8 (Z.land (Z.land ad 65535) 255)]).
  split; [exact Ezr|].
  split.
  { (* the size bound *)
    rewrite !zlen_app.
    change (zlen [120; 218]) with 2.
    match goal with
    | |- context [zlen [?a; ?b; ?c; ?d]] =>
        change (zlen [a; b; c; d]) with 4
    end.
    pose proof (zr_bound_lo (zlen x) (zlen_nonneg x)).
    lia. }
  split.
  { (* every emitted byte is in range *)
    assert (Hout' : Forall (fun b => 0 <= b < 256) (zs_out (d_strm s'))).
    { destruct (evchain_out_bytes _ _ _ _ _ _ _ HC
                  ltac:(unfold BwBytes; rewrite Hbwsd; constructor)
                  ltac:(rewrite Houtsd; apply Forall_forall;
                        intros v Hv; cbn in Hv;
                        destruct Hv as [<-|[<-|[]]]; lia))
        as (HoutS & _).
      exact HoutS. }
    rewrite Eout' in Hout'.
    apply Forall_app in Hout'. destruct Hout' as (Hhd & Hbody).
    apply Forall_app. split; [exact Hhd|].
    apply Forall_app. split; [exact Hbody|].
    apply Forall_forall. intros v Hv. cbn in Hv.
    destruct Hv as [<-|[<-|[<-|[<-|[]]]]]; apply u8_range. }
  (* the frame *)
  unfold ZR_FramedZlib.
  exists 120, 218, body, ad.
  split.
  { (* ZlibFramed *)
    unfold ZlibFramed.
    rewrite <- (trailer_bytes_be32 ad).
    reflexivity. }
  split.
  { (* ZlibHeaderOk; clause 4 (FDICT clear) is 218&32 = 0 *)
    unfold ZlibHeaderOk.
    split; [reflexivity|].
    split; [change (Z.shiftr (u8 120) 4) with 7; lia|].
    split; reflexivity. }
  split.
  { (* BodyDecodesTo *)
    rewrite Ee in HO, HC, HSpan, HDyn.
    exact (proj1 (body_decodes g 1 x sd s' evs0 evf body [120; 218]
             ltac:(rewrite Hlvl; lia) Hx HO HC
             Houtsd Hbwsd Hbvsd Hbufsd
             ltac:(rewrite Havosd;
                   pose proof (zr_bound_lo (zlen x) (zlen_nonneg x)); lia)
             H0s Hl1 ltac:(rewrite <- Ee; exact HT) Edone Eout'
             ltac:(lia)
             HSpan HDyn)). }
  (* TrailerMatchesPayload *)
  unfold TrailerMatchesPayload, adler_init, ad.
  destruct HK as (HK1 & _).
  rewrite (HK1 eq_refl), Edone.
  reflexivity.
Qed.



Definition ZR_SpanSeam : Prop :=
  forall x g sd bs s' evs,
    Forall (fun b => 0 <= b < 256) x ->
    ZR_ShellPack x g sd bs s' evs ->
    Forall ZR_SpanGuard evs.

Definition ZR_StaleSeam : Prop :=
  forall x g sd bs s' evs,
    Forall (fun b => 0 <= b < 256) x ->
    ZR_ShellPack x g sd bs s' evs ->
    Forall (fun ev => ZR_BlfAll (d_ts (fe_s ev))) evs.

Theorem threadseam_from_residuals :
  ZR_SpanSeam -> ZR_StaleSeam -> ZR_ThreadSeam.
Proof.
  intros HS HR x g sd bs s' evs Hx P.
  split; [exact (HS x g sd bs s' evs Hx P)|].
  pose proof (HR x g sd bs s' evs Hx P) as HRes.
  assert (HTIevs : Forall (fun ev => ZRTreeInv (d_ts (fe_s ev))) evs).
  { destruct P as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HT & _).
    eapply Forall_impl; [|exact HT].
    intros ev0 HE. exact (proj1 HE). }
  clear P.
  induction evs as [|ev evs IH]; [constructor|].
  inversion HRes as [|? ? HRh HRt]; subst.
  inversion HTIevs as [|? ? HTh HTt]; subst.
  constructor.
  - apply treeinv_dynentry; [exact HTh | exact HRh | apply maxcd_all].
  - apply IH; [exact HRt | exact HTt].
Qed.

Theorem emitter_face_modulo3 :
  ZR_BoundSeam -> ZR_SpanSeam -> ZR_StaleSeam ->
  (ZR_EmitterPublishes 7 15 ZR_FramedZlib).
Proof.
  intros HB HS HR.
  apply emitter_face_modulo; [exact HB|].
  apply threadseam_from_residuals; [exact HS | exact HR].
Qed.


(* ==========================================================================
   6.  The body slice is consumed to within ONE byte.

   [ZR_FramedZlib] (stated in ZRepro.v) carries the remainder-DISCARDING
   [BodyDecodesTo]; the pump's tail reads need the leftover bounded.  The
   Z_FINISH windup pads by [bw_pad] (< 8 bits) and nothing follows it, so
   the decode leftover of the body slice is exactly that pad —
   [IsValidStreamFor] (DeflateSpec §11).  Same run, same seams; a SIBLING
   theorem because the [ZR_FramedZlib] frame cannot carry the extra conjunct.
   ========================================================================== *)

Definition ZR_BodyValidZlib : Prop :=
  forall x, ZR_Input x ->
    exists enc b0 b1 body ad,
      zr_deflate 7 15 x = Some enc
      /\ ZlibFramed enc b0 b1 body ad
      /\ Forall (fun b => 0 <= b < 256) body
      /\ IsValidStreamFor body x.

Theorem bodyvalid_modulo :
  ZR_BoundSeam -> ZR_ThreadSeam ->
  ZR_BodyValidZlib.
Proof.
  intros HBS HTS x HIx.
  destruct HIx as (Hx & Hcap).
  destruct (emitter_shell_pack x Hx) as (g & sd & bs & s' & evs & P).
  destruct (HBS x g sd bs s' evs Hx Hcap P) as (Hfd & Havo4).
  destruct (HTS x g sd bs s' evs Hx P) as (HSpan & HDyn).
  destruct P as (Eg & Hlvl & Hstrat & Hwb & Hgeom & Eslow & Hcfgsd & Hwrapsd
                 & Houtsd & Havosd & Hinsd & Hdnsd & Hbwsd & Hbvsd & Hbufsd
                 & HI & HO & HC & Hcons & Hw' & Hc' & Hout & Hcond
                 & Htile2 & HTIsd & HTIs' & HTIevs & Hmd).
  destruct (Hcond Hfd Havo4) as (body & Eout' & Elenb & Ezr).
  destruct Hout as [HL | HR].
  2:{ destruct HR as (Ebs & _ & _). rewrite Hfd in Ebs. discriminate Ebs. }
  destruct HL as (evs0 & evf & Ee & H0s & Hl1 & HT & Ein' & Edone & HK
                  & Hti & _).
  set (ad := zs_adler (d_strm s')).
  exists ([120; 218] ++ body
          ++ [u8 (Z.shiftr (Z.shiftr ad 16) 8);
              u8 (Z.land (Z.shiftr ad 16) 255);
              u8 (Z.shiftr (Z.land ad 65535) 8);
              u8 (Z.land (Z.land ad 65535) 255)]),
         120, 218, body, ad.
  split; [exact Ezr|].
  split.
  { unfold ZlibFramed.
    rewrite <- (trailer_bytes_be32 ad).
    reflexivity. }
  split.
  { (* the body bytes are in range, from the chain *)
    assert (Hout' : Forall (fun b => 0 <= b < 256) (zs_out (d_strm s'))).
    { destruct (evchain_out_bytes _ _ _ _ _ _ _ HC
                  ltac:(unfold BwBytes; rewrite Hbwsd; constructor)
                  ltac:(rewrite Houtsd; apply Forall_forall;
                        intros v Hv; cbn in Hv;
                        destruct Hv as [<-|[<-|[]]]; lia))
        as (HoutS & _).
      exact HoutS. }
    rewrite Eout' in Hout'.
    apply Forall_app in Hout'. destruct Hout' as (_ & Hbody).
    exact Hbody. }
  rewrite Ee in HO, HC, HSpan, HDyn.
  exact (proj1 (proj2 (body_decodes g 1 x sd s' evs0 evf body [120; 218]
           ltac:(rewrite Hlvl; lia) Hx HO HC
           Houtsd Hbwsd Hbvsd Hbufsd
           ltac:(rewrite Havosd;
                 pose proof (zr_bound_lo (zlen x) (zlen_nonneg x)); lia)
           H0s Hl1 ltac:(rewrite <- Ee; exact HT) Edone Eout'
           ltac:(lia)
           HSpan HDyn))).
Qed.

Theorem bodyvalid_modulo3 :
  ZR_BoundSeam -> ZR_SpanSeam -> ZR_StaleSeam ->
  ZR_BodyValidZlib.
Proof.
  intros HB HS HR.
  apply bodyvalid_modulo; [exact HB|].
  apply threadseam_from_residuals; [exact HS | exact HR].
Qed.


(* ==========================================================================
   7.  GAP7 strict decode: the body slice passes the MACHINE-accept
   guards at every dynamic header, modulo the two named statements
   (the characterization bridge + the ENOUGH residue).
   ========================================================================== *)

Definition ZR_BodyStrictZlib : Prop :=
  forall x, ZR_Input x ->
    exists enc b0 b1 body ad,
      zr_deflate 7 15 x = Some enc
      /\ ZlibFramed enc b0 b1 body ad
      /\ Forall (fun b => 0 <= b < 256) body
      /\ (exists rem, dec_stream_from_strict (bytes_bits body) []
                      = Some (x, rem)
                   /\ (length rem < 8)%nat).

Theorem bodystrict_modulo :
  build_accepts_of_kraft_STMT -> EnoughFits_STMT ->
  ZR_BoundSeam -> ZR_ThreadSeam ->
  ZR_BodyStrictZlib.
Proof.
  intros HBK EFR HBS HTS x HIx.
  destruct HIx as (Hx & Hcap).
  destruct (emitter_shell_pack x Hx) as (g & sd & bs & s' & evs & P).
  destruct (HBS x g sd bs s' evs Hx Hcap P) as (Hfd & Havo4).
  destruct (HTS x g sd bs s' evs Hx P) as (HSpan & HDyn).
  destruct P as (Eg & Hlvl & Hstrat & Hwb & Hgeom & Eslow & Hcfgsd & Hwrapsd
                 & Houtsd & Havosd & Hinsd & Hdnsd & Hbwsd & Hbvsd & Hbufsd
                 & HI & HO & HC & Hcons & Hw' & Hc' & Hout & Hcond
                 & Htile2 & HTIsd & HTIs' & HTIevs & Hmd).
  destruct (Hcond Hfd Havo4) as (body & Eout' & Elenb & Ezr).
  destruct Hout as [HL | HR].
  2:{ destruct HR as (Ebs & _ & _). rewrite Hfd in Ebs. discriminate Ebs. }
  destruct HL as (evs0 & evf & Ee & H0s & Hl1 & HT & Ein' & Edone & HK
                  & Hti & _).
  set (ad := zs_adler (d_strm s')).
  exists ([120; 218] ++ body
          ++ [u8 (Z.shiftr (Z.shiftr ad 16) 8);
              u8 (Z.land (Z.shiftr ad 16) 255);
              u8 (Z.shiftr (Z.land ad 65535) 8);
              u8 (Z.land (Z.land ad 65535) 255)]),
         120, 218, body, ad.
  split; [exact Ezr|].
  split.
  { unfold ZlibFramed.
    rewrite <- (trailer_bytes_be32 ad).
    reflexivity. }
  split.
  { (* the body bytes are in range, from the chain *)
    assert (Hout' : Forall (fun b => 0 <= b < 256) (zs_out (d_strm s'))).
    { destruct (evchain_out_bytes _ _ _ _ _ _ _ HC
                  ltac:(unfold BwBytes; rewrite Hbwsd; constructor)
                  ltac:(rewrite Houtsd; apply Forall_forall;
                        intros v Hv; cbn in Hv;
                        destruct Hv as [<-|[<-|[]]]; lia))
        as (HoutS & _).
      exact HoutS. }
    rewrite Eout' in Hout'.
    apply Forall_app in Hout'. destruct Hout' as (_ & Hbody).
    exact Hbody. }
  rewrite Ee in HO, HC, HSpan, HDyn.
  exact (proj2 (proj2 (body_decodes g 1 x sd s' evs0 evf body [120; 218]
           ltac:(rewrite Hlvl; lia) Hx HO HC
           Houtsd Hbwsd Hbvsd Hbufsd
           ltac:(rewrite Havosd;
                 pose proof (zr_bound_lo (zlen x) (zlen_nonneg x)); lia)
           H0s Hl1 ltac:(rewrite <- Ee; exact HT) Edone Eout'
           ltac:(lia)
           HSpan HDyn)) HBK EFR).
Qed.

Theorem bodystrict_modulo3 :
  build_accepts_of_kraft_STMT -> EnoughFits_STMT ->
  ZR_BoundSeam -> ZR_SpanSeam -> ZR_StaleSeam ->
  ZR_BodyStrictZlib.
Proof.
  intros HBK EFR HB HS HR.
  apply (bodystrict_modulo HBK EFR); [exact HB|].
  apply threadseam_from_residuals; [exact HS | exact HR].
Qed.

(* ---- extracted from ZReproG6Q.v ---- *)
Theorem zr_boundseam_holds : ZR_BoundSeam.
Proof.
  intros x g sd bs s' evs Hx Hcap P.
  destruct P as (Eg & Hlvl & Hstrat & Hwb & Hgeom & Eslow & Hcfgsd & Hwrapsd
                 & Houtsd & Havosd & Hinsd & Hdnsd & Hbwsd & Hbvsd & Hbufsd
                 & HI & HFOk & HC & Hcons & Hw' & Hc' & Hout & Hcond
                 & Htile' & HTIsd & HTIs' & HFSn & Hmaxd).
  assert (Elev : 0 < dg_level g) by (rewrite Hlvl; lia).
  assert (Esym : dg_sym_end g = 49149).
  { vm_compute in Eg. injection Eg as Eg. rewrite <- Eg. reflexivity. }
  assert (Hbwv0 : bwv (ts_bw (d_ts sd)))
    by (unfold bwv; rewrite Hbvsd; unfold Buf_size; lia).
  assert (Havo0 : 0 <= zs_availout (d_strm sd)).
  { rewrite Havosd.
    pose proof (zr_bound_lo (zlen x) (zlen_nonneg x)). lia. }
  pose proof (evchain_budget g 1 (zs_done (d_strm s')) evs _ _ _ _ _ _
                HC HFOk HFSn Elev Hstrat ltac:(lia) Hmaxd Hbwv0 Havo0)
    as HBud.
  destruct Htile' as (te & Htile & Hte).
  assert (Hsp0 : Forall (fun ev => 0 <= fe_end ev - fe_start ev) evs).
  { eapply Forall_impl; [|exact HFOk].
    intros ev HE.
    destruct HE as (_ & _ & _ & _ & _ & _ & Hspan & _). lia. }
  assert (Hte0 : 0 <= te)
    by (pose proof (evtile_nonneg evs 0 te Htile Hsp0); lia).
  assert (Hdone_le : zlen (zs_done (d_strm s')) <= zlen x).
  { rewrite <- Hcons, g6_zlen_app.
    pose proof (zlen_nonneg (zs_in (d_strm s'))). lia. }
  assert (HT : 0 <= te <= zlen x) by lia.
  assert (Hblocks : Z.of_nat (length evs) <= zr_hnblocks (zlen x)).
  { unfold zr_hnblocks.
    destruct Hout as [HL | HR].
    - destruct HL as (evs0 & evf & Ee & H0s & Hl1 & _ & _ & _ & _ & _ & _).
      subst evs.
      destruct (evtile_split evs0 [evf] 0 te Htile) as (m & Ht0 & Ht1).
      assert (HFull : Forall (fun ev => 16383 <= fe_end ev - fe_start ev)
                        evs0).
      { rewrite Forall_forall. intros ev Hin.
        rewrite Forall_forall in HFOk, HFSn, H0s.
        assert (Hin' : In ev (evs0 ++ [evf]))
          by (apply in_or_app; left; exact Hin).
        destruct (HFSn ev Hin') as (_ & _ & _ & Hsn & _ & _).
        exact (evsnap_min_span g 1 (zs_done (d_strm s')) ev (HFOk ev Hin')
                 Esym Hsn (H0s ev Hin)). }
      pose proof (evtile_full_count evs0 0 m Ht0 HFull) as Hcnt.
      cbn [EvTile] in Ht1. destruct Ht1 as [Hm Hte'].
      assert (Hmf : 0 <= fe_end evf - fe_start evf).
      { rewrite Forall_forall in Hsp0.
        apply Hsp0. apply in_or_app. right. left. reflexivity. }
      rewrite length_app. cbn [length].
      rewrite Nat2Z.inj_add.
      assert (Hq : Z.of_nat (length evs0) <= zlen x / 16383).
      { apply Z.div_le_lower_bound; lia. }
      cbn [Z.of_nat]. lia.
    - destruct HR as (_ & _ & H0all).
      assert (HFull : Forall (fun ev => 16383 <= fe_end ev - fe_start ev)
                        evs).
      { rewrite Forall_forall. intros ev Hin.
        rewrite Forall_forall in HFOk, HFSn, H0all.
        destruct (HFSn ev Hin) as (_ & _ & _ & Hsn & _ & _).
        exact (evsnap_min_span g 1 (zs_done (d_strm s')) ev (HFOk ev Hin)
                 Esym Hsn (H0all ev Hin)). }
      pose proof (evtile_full_count evs 0 te Htile HFull) as Hcnt.
      assert (Hq : Z.of_nat (length evs) <= zlen x / 16383).
      { apply Z.div_le_lower_bound; lia. }
      lia. }
  assert (H4 : 4 <= zs_availout (d_strm s')).
  { refine (zr_bound_fits_p x evs (ts_bw (d_ts sd)) (ts_bw (d_ts s'))
             (zs_out (d_strm sd)) (zs_out (d_strm s'))
             (zs_availout (d_strm sd)) (zs_availout (d_strm s'))
             (zr_deflate_bound 15 (zlen x)) 2 4
             (conj (zlen_nonneg x) Hcap) HC te HT Htile HBud Hblocks
             _ _ _ _).
    - rewrite Houtsd. reflexivity.
    - rewrite (zbits_eqn _ ltac:(rewrite Hbvsd; lia)).
      rewrite Hbwsd, Hbvsd. reflexivity.
    - exact Havosd.
    - pose proof (zr_room_bound (zlen x) (conj (zlen_nonneg x) Hcap)).
      lia. }
  destruct Hout as [HL | HR].
  - destruct HL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfin).
    destruct Hfin as [(E1 & E2) | (E1 & _)].
    + exfalso. lia.
    + exact (conj E1 H4).
  - destruct HR as (_ & E2 & _). exfalso. lia.
Qed.

(* ---- extracted from ZReproG6Q.v ---- *)
Theorem zr_spanseam_holds : ZR_SpanSeam.
Proof.
  intros x g sd bs s' evs Hx P.
  destruct P as (Eg & Hlvl & Hstrat & Hwb & Hgeom & Eslow & Hcfgsd & Hwrapsd
                 & Houtsd & Havosd & Hinsd & Hdnsd & Hbwsd & Hbvsd & Hbufsd
                 & HI & HFOk & HC & Hcons & Hw' & Hc' & Hout & Hcond
                 & Htile' & HTIsd & HTIs' & HFSn & Hmaxd).
  assert (Elev : 0 < dg_level g) by (rewrite Hlvl; lia).
  assert (Esym : dg_sym_end g = 49149).
  { vm_compute in Eg. injection Eg as Eg. rewrite <- Eg. reflexivity. }
  rewrite Forall_forall. intros ev Hin.
  rewrite Forall_forall in HFOk, HFSn.
  destruct (HFSn ev Hin) as (HTI & Hol & Hsl & _ & _ & _).
  destruct HTI as (Hbl & HblZ & HnnL & HnnD & _).
  apply (span_guard_holds g 1 (zs_done (d_strm s')) ev (HFOk ev Hin) Elev
           ltac:(lia) Hol Hsl Hbl).
  - intros v Hv. apply HblZ. change BL_CODES with 19. lia.
  - exact HnnL.
  - exact HnnD.
Qed.

(* ---- extracted from ZREmitClose.v ---- *)
Theorem zr_staleseam_holds : ZR_StaleSeam.
Proof.
  intros x g sd bs s' evs Hx P.
  destruct P as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HEvs & _).
  eapply Forall_impl; [|exact HEvs].
  intros ev HE.
  destruct HE as ((_ & Hblf & _) & _).
  unfold ZR_BlfAll.
  intros i Hi.
  apply Hblf. unfold BL_CODES. exact Hi.
Qed.

(* ---- extracted from ZREmitClose.v ---- *)
Theorem ZRepro_Emitter_default_zlib_holds : (ZR_EmitterPublishes 7 15 ZR_FramedZlib).
Proof.
  exact (emitter_face_modulo3 zr_boundseam_holds zr_spanseam_holds
           zr_staleseam_holds).
Qed.

(* ---- extracted from ZREmitClose.v ---- *)
Theorem ZR_BodyStrictZlib_of :
  build_accepts_of_kraft_STMT -> EnoughFits_STMT -> ZR_BodyStrictZlib.
Proof.
  intros HBK EFR.
  exact (bodystrict_modulo3 HBK EFR zr_boundseam_holds zr_spanseam_holds
           zr_staleseam_holds).
Qed.

(* ---- extracted from ZREmitDecode.v ---- *)
Theorem zlib_body_strict :
  build_accepts_of_kraft_STMT -> EnoughFits_STMT ->
  forall x, ZR_Input x ->
  exists enc b0 b1 body ad,
    zr_deflate 7 15 x = Some enc
    /\ ZlibFramed enc b0 b1 body ad
    /\ Forall (fun b => 0 <= b < 256) body
    /\ (exists rem, dec_stream_from_strict (bytes_bits body) []
                    = Some (x, rem)
                 /\ (length rem < 8)%nat).
Proof.
  intros HBK EFR.
  exact (ZR_BodyStrictZlib_of HBK EFR).
Qed.

(* ---- extracted from ZREmitDecode.v ---- *)
Theorem zlib_body_strict_holds : forall x,
  ZR_Input x ->
  exists enc b0 b1 body ad,
    zr_deflate 7 15 x = Some enc
    /\ ZlibFramed enc b0 b1 body ad
    /\ Forall (fun b => 0 <= b < 256) body
    /\ (exists rem, dec_stream_from_strict (bytes_bits body) []
                    = Some (x, rem)
                 /\ (length rem < 8)%nat).
Proof.
  exact (zlib_body_strict build_accepts_of_kraft_holds
           enough_fits_capped_final).
Qed.

End RtL7ZS.

(** The two names the generated pump and round-trip files consume. *)
Theorem ZRepro_Emitter_l7z_holds : ZR_EmitterPublishes 7 15 ZR_FramedZlib.
Proof. exact RtL7ZS.ZRepro_Emitter_default_zlib_holds. Qed.

Theorem zr_l7z_body_strict_holds : forall x,
  ZR_Input x ->
  exists enc b0 b1 body ad,
    zr_deflate 7 15 x = Some enc
    /\ ZlibFramed enc b0 b1 body ad
    /\ Forall (fun b => 0 <= b < 256) body
    /\ (exists rem, dec_stream_from_strict (bytes_bits body) []
                    = Some (x, rem)
                 /\ (length rem < 8)%nat).
Proof. exact RtL7ZS.zlib_body_strict_holds. Qed.
