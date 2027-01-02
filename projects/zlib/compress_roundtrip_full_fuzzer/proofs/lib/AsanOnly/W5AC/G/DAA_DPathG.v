(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5AC.G.DAA_DPathG: deflate()'s ASan path [W5AC.G.DAA_Stmt4.defl_pathgA4] at EVERY geometry, from the session
    invariant (            ,           ;                        the every-geometry path intro of BPRE;           s1).  NEW.

    The plain path at every geometry is proved:             's live [ZL2D6.Dp6_pathiG2] ([defl_pathGp_ok],
    [defl_pathG_intro]: [ZL2D6.Dp6_pathG.defl_pathG] from [P2gGp] = the kit's ST /\ [PATG6], windowBits 9..15 and the
    hash sizes [dwf] admits, no size hypothesis).  This file is the bridge to the ASan twin, as GzDAA.DAA_PathBr was for
    the 15 / 8 path, but by conversion instead of a renamed re-proof:
    - [dpg_fin] / [dpg_blocks] / [dpg_body] / [dpg_defl]: each plain G path is the ASan G4 path at the same sizes;
    - [defl_pathgA4_introS] / [defl_pathgA4_at] / [defl_pathgA4_intro]: the intro at the call's state, at given
      sizes, and in Dp6_pathiG2's API form.
    Import block: live ZL2D6/Dp6_pathiG2.v's (md5 below), then Dp6_pathiG2 itself and W5AC.G.DAA_Run4 / DAA_Stmt4. *)
(* import block cut by                     from ZL2D6/Dp6_pathiG2.v 60502b804f15b633fe431754b1916110 *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.RefDeflSlow6
  ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflateRel
  ubsan_halts.Z.RefDeflSafeG ubsan_halts.Z.RefDeflSafeT ubsan_halts.Z.RefDeflSafeFB ubsan_halts.Z.RefDeflSafeLF
  ubsan_halts.Z.RefDeflSafeF ubsan_halts.Z.RefDeflSafeL0 ubsan_halts.Z.RefDeflSafeL2 ubsan_halts.Z.RefDeflSafeL3
  ubsan_halts.Z.RefDeflSafeL4 ubsan_halts.Z.RefDeflSafeL5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSafeI1
  ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI3 ubsan_halts.Z.RefDeflSafeI4 ubsan_halts.Z.RefDeflSafeI6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4 ubsan_halts.Z.RefDeflStored5
  ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFastM
  ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFast2 ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.BoundFw
  ubsan_halts.Z.BoundSlow ubsan_halts.Z.BoundPat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflPat2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.RefDeflProgress.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_path2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl_pathi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl_pathi2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model Core.GzDA.Br_cf_s5
  Core.GzDA.Br_cf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Hf_safe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Rl_safe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Hf_safeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Rl_safeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Dp4_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Dp4_pat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.DeflGzTrl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2D6.DeflGzHdr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.SendModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pathi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pathG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pathiG2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Run4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Stmt4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The bridge: the plain G path is the ASan G4 path

    The two texts are twins: [fin_path3G] / [blocks_pathG] / [body_pathG] / [defl_pathG] (ZL2D6.Dp6_pathG) and
    [fin_pathA3] / [blocks_pathgA4] / [body_pathgA4] / [defl_pathgA4] (W5AC.G.DAA_Stmt4, W5AC.G.DAA_Run4).  They
    differ by definitions that are equal by conversion:
    - the gzip trailer / header: ZL2D6's DeflGzTrl.put_gztrl / DeflGzHdr.gzhdr_st vs W5AR.G's WA_GzTrl / WA_GzHdr
      (the same text);
    - the block_done state: GzDA.DA_Model.bd_st (through bd_reset) vs Z.DeflateSafe.bdone_st (inlined);
    - the block_done facts: Dp6_pathG.bd_okG LB HS vs W5AR.A.ZAr_daaModelG.bd_okG HS LB (the same body);
    - the safety premises: GzDA.DA_Model's huff_safe / rle_safe vs GzDAA.DAA_Model's (the same text);
    - ole / blk_cond / din_tieg: W5R.P's copies vs P's (the same text).
    One arm differs in shape: the zlib-header arm (status 42) states [9 <= w_bits <= 15 /\ w_size = 2 ^ w_bits /\
    w_size = WS] in the plain text and only [9 <= w_bits <= 15] in the ASan text, so the ASan arm is weaker. *)

(** The twins' differing constants, each equal to its plain twin as a CLOSED term (no arguments, so the unifier
    cannot wander into deflate's model functions: the first build, which left the whole job to [exact], ran past
    900 s, and the second, with in-place [change]s, past 1500 s).  Each equation is its own timed lemma; the bridge
    then rewrites the ASan constants into the plain ones and [dpg_same] checks the two sides syntactically. *)
Lemma dq_gztrl : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.G.WA_GzTrl.put_gztrl =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2D6.DeflGzTrl.put_gztrl.
Proof. idtac "DPG eq gztrl". Time reflexivity. Qed.
Lemma dq_gzhdr : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.G.WA_GzHdr.gzhdr_st =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2D6.DeflGzHdr.gzhdr_st.
Proof. idtac "DPG eq gzhdr". Time reflexivity. Qed.
Lemma dq_ole : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_defl_path.ole =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_defl_path.ole.
Proof. idtac "DPG eq ole". Time reflexivity. Qed.
Lemma dq_blk : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_defl_path.blk_cond =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_defl_path.blk_cond.
Proof. idtac "DPG eq blk_cond". Time reflexivity. Qed.
Lemma dq_tieg : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Zg_defl_path.din_tieg =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Zg_defl_path.din_tieg.
Proof. idtac "DPG eq din_tieg". Time reflexivity. Qed.
Lemma dq_huff : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.GzDAA.DAA_Model.huff_safe =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzDA.DA_Model.huff_safe.
Proof. idtac "DPG eq huff". Time reflexivity. Qed.
Lemma dq_rle : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.GzDAA.DAA_Model.rle_safe =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzDA.DA_Model.rle_safe.
Proof. idtac "DPG eq rle". Time reflexivity. Qed.
(** pointwise, after unfolding both sides to the same term: as a closed [reflexivity] the unifier reduced the
    match on [ds_lookahead (clear_hash (tr_stored_block X ..))] and ran past 4 min (build d3) *)
Lemma dq_bd : forall X flush,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateSafe.bdone_st X flush
  = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzDA.DA_Model.bd_st X flush.
Proof.
  idtac "DPG eq bd_st". intros X flush.
  cbv beta zeta delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateSafe.bdone_st
                       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzDA.DA_Model.bd_st
                       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzDA.DA_Model.bd_reset].
  Time first [ lazymatch goal with |- ?a = ?a => exact eq_refl end
             | idtac "DPG-BD-MISMATCH"; match goal with |- ?g => idtac g end; fail 1 ].
Qed.
Lemma dq_bdok : forall HS LB, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZAr_daaModelG.bd_okG
  HS LB = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2D6.Dp6_pathG.bd_okG LB HS.
Proof. idtac "DPG eq bd_okG". intros HS LB. Time reflexivity. Qed.

Local Ltac dpg_norm :=
  rewrite ?dq_gztrl, ?dq_gzhdr, ?dq_ole, ?dq_blk, ?dq_tieg, ?dq_huff, ?dq_rle, ?dq_bd, ?dq_bdok.

Local Ltac dpg_same H :=
  first [ lazymatch goal with |- ?G => lazymatch type of H with G => exact H end end
        | idtac "DPG-MISMATCH"; (match goal with |- ?G => idtac "DPG-GOAL:" G end);
          (let T := type of H in idtac "DPG-HYP:" T); fail 1 ].

Lemma dpg_fin : forall LB flush R X, fin_path3G LB flush R X -> fin_pathA3 flush LB R X.
Proof.
  idtac "DPG fin start".
  intros LB flush R X H. unfold fin_path3G in H. unfold fin_pathA3. cbv zeta in H |- *. dpg_norm. dpg_same H.
Qed.

Lemma dpg_blocks : forall WS HS LB inp flush R X,
  blocks_pathG WS HS LB inp flush R X -> blocks_pathgA4 inp flush WS HS LB R (fin_pathA3 flush LB R) X.
Proof.
  idtac "DPG blocks start".
  intros WS HS LB inp flush R X H. unfold blocks_pathG, fin_path3G in H. unfold blocks_pathgA4, fin_pathA3.
  cbv zeta in H |- *. dpg_norm. dpg_same H.
Qed.

Lemma dpg_body : forall WS HS LB inp flush R X, body_pathG WS HS LB inp flush R X -> body_pathgA4 inp flush WS HS LB R X.
Proof.
  idtac "DPG body start".
  intros WS HS LB inp flush R X H. unfold body_pathG in H. unfold body_pathgA4. dpg_norm.
  destruct H as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
  split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|].
  split; [intros S1 S2; exact (dpg_blocks _ _ _ _ _ _ _ (B5 S1 S2))|].
  split; [intros S1; exact (dpg_blocks _ _ _ _ _ _ _ (B6 S1))|].
  split; [intros S1 S2; exact (dpg_blocks _ _ _ _ _ _ _ (B7 S1 S2))|].
  split.
  - (* status 42, zlib header: the ASan arm keeps only 9 <= w_bits <= 15 of the plain arm's three geometry facts *)
    intros S42 W0. cbv zeta. specialize (B8 S42 W0). cbv zeta in B8.
    destruct B8 as (C1 & (Wr & _ & _) & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14).
    exact (conj C1 (conj Wr (conj D1 (conj D2 (conj D3 (conj D4 (conj D5 (conj D6 (conj D7 (conj D8 (conj D9
             (conj D10 (conj D11 (conj D12 (conj D13 (fun Z0 => dpg_blocks _ _ _ _ _ _ _ (D14 Z0))))))))))))))))).
  - (* status 57, gzip header *)
    intros S57. cbv zeta. specialize (B9 S57). cbv zeta in B9.
    destruct B9 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13).
    exact (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 (conj E6 (conj E7 (conj E8 (conj E9 (conj E10 (conj E11
             (conj E12 (fun Z0 => dpg_blocks _ _ _ _ _ _ _ (E13 Z0)))))))))))))).
Qed.

Lemma dpg_defl : forall WS HS LB inp flush R d, defl_pathG WS HS LB inp flush R d -> defl_pathgA4 inp flush WS HS LB R d.
Proof.
  idtac "DPG defl start".
  intros WS HS LB inp flush R d H. unfold defl_pathG in H. unfold defl_pathgA4. cbv zeta in H |- *. dpg_norm.
  destruct H as (A1 & A2 & A3 & A4 & A5 & A6).
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
  intros N. destruct (A6 N) as (C1 & C2 & C3 & C4 & C5 & C6).
  split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|]. split; [exact C5|].
  intros AO. destruct (C6 AO) as [P1 P0]. split.
  - intros Hp. destruct (P1 Hp) as (Q1 & Q2 & Q3 & Q4 & Q5).
    split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
    intros Z0. exact (dpg_body _ _ _ _ _ _ _ (Q5 Z0)).
  - intros Hp. destruct (P0 Hp) as [Q1 Q2]. split; [exact Q1|].
    intros NR. exact (dpg_body _ _ _ _ _ _ _ (Q2 NR)).
Qed.

(** ** The path intro at every geometry

    [defl_pathgA4_introS]: at the call's own deflate state [d] (its stream is the call's), from the session
    invariant of ZL2D6.Dp6_pathiG2 ([P2gGp] = the kit's ST /\ [PATG6]) and the call's stream facts; the sizes are d's
    own.  [defl_pathgA4_at]: the same at given sizes WS / HS / LB (the rep's wsG / hsG / lbG).
    [defl_pathgA4_intro]: the API form of Dp6_pathiG2.defl_pathG_intro (a between-call state [ds] with the kit's
    [DD] and [PATG6], and a call [zc]). *)

Theorem defl_pathgA4_introS : forall (inp : list Z) (flush : Z) (d : deflate_state),
  C0OK' (ds_strm d) -> dwf d -> 0 <= flush <= Z_BLOCK -> cs_avail_out (ds_strm d) < 2^31 ->
  cs_input (ds_strm d) = arr_of_list inp -> zlength inp < 2^31 -> Forall (fun b => 0 <= b < 256) inp ->
  P2gGp (ds_strm d) d d ->
  defl_pathgA4 inp flush (ds_w_size d) (ds_hash_size d) (ds_lit_bufsize d) (deflate_core d flush) d.
Proof.
  intros inp flush d HC0 D0 HFL HAO HIN HIL HIB P.
  exact (dpg_defl _ _ _ _ _ _ _ (defl_pathGp_ok inp flush (ds_strm d) d HC0 eq_refl D0 HFL HAO HIN HIL HIB P)).
Qed.

Theorem defl_pathgA4_at : forall (WS HS LB : Z) (inp : list Z) (flush : Z) (d : deflate_state),
  ds_w_size d = WS -> ds_hash_size d = HS -> ds_lit_bufsize d = LB ->
  C0OK' (ds_strm d) -> dwf d -> 0 <= flush <= Z_BLOCK -> cs_avail_out (ds_strm d) < 2^31 ->
  cs_input (ds_strm d) = arr_of_list inp -> zlength inp < 2^31 -> Forall (fun b => 0 <= b < 256) inp ->
  P2gGp (ds_strm d) d d ->
  defl_pathgA4 inp flush WS HS LB (deflate_core d flush) d.
Proof.
  intros WS HS LB inp flush d EW EH EL. subst WS HS LB. exact (defl_pathgA4_introS inp flush d).
Qed.

Theorem defl_pathgA4_intro : forall (ds : deflate_state) (zc : ZCall) (flush : Z),
  DD ds -> dcall_wf zc -> PATG6 ds -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2^31 -> zc_avail_out zc < 2^31 ->
  defl_pathgA4 (zc_input zc) flush (ds_w_size ds) (ds_hash_size ds) (ds_lit_bufsize ds)
    (deflate_core (set_strm ds (cstrm_of_call zc)) flush) (set_strm ds (cstrm_of_call zc)).
Proof.
  intros ds zc flush HDD Hzc P HFL HIL HAO.
  exact (dpg_defl _ _ _ _ _ _ _ (defl_pathG_intro ds zc flush HDD Hzc P HFL HIL HAO)).
Qed.

(** ** The form the AX deflate bridge consumes (                     , ZL2W/RtDeflJKA.v's Section hypothesis DPATHG)

    The between-call state [x] carries M0J.Dinv6G's [dinvq6G] = (the kit's [DD] /\ [PATG6] /\ the stream in range)
    /\ gzio's [QZ]; the call's stream overrides x's.  [DD] and [PATG6] are its first two conjuncts. *)
Theorem defl_pathgA4_dinvq6G : forall (x : deflate_state) (zc : ZCall) (flush : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.Dinv6G.dinvq6G x -> dcall_wf zc -> 0 <= flush <=
    Z_BLOCK ->
  zlength (zc_input zc) < 2^31 -> zc_avail_out zc < 2^31 ->
  defl_pathgA4 (zc_input zc) flush (ds_w_size x) (ds_hash_size x) (ds_lit_bufsize x)
    (deflate_core (set_strm x (cstrm_of_call zc)) flush) (set_strm x (cstrm_of_call zc)).
Proof.
  intros x zc flush ((HDD & P & _) & _) Hzc HFL HIL HAO.
  exact (defl_pathgA4_intro x zc flush HDD Hzc P HFL HIL HAO).
Qed.
