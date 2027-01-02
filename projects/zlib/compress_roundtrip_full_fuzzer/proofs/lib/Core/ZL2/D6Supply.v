(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.D6Supply —        D6, part 2: the three code sets deflate builds at a flush are complete, and the two
      counts fit J1.

    OWNER: g-residue (          ;          , D6 off mmap-port's list). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [dyn_kraft_counts] is q5-emitter's ZRStrictSupply.dyn_strict_guards with its two frozen premises
    ([build_accepts_of_kraft_STMT], [EnoughFits_STMT]) dropped: it stops at the Kraft EQUALITIES that proof
    derives on the way (kraft_L / kraft_D / kraft_BL, through ZRKraftEq.build_tree_kraft_eq) and the two count caps,
    at the exact lists [send_all_trees] transmits. The proof is dyn_strict_guards's own text up to the point where
    it converts those facts to builder accepts. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Bits Core.Spec.PngModel.Huff Core.Spec.PngModel.Trees Core.Spec.PngModel.DeflateSpec
  Core.Spec.PngModel.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.HuffGenCodes
  Core.Spec.PngModel.SendGo Core.Spec.PngModel.Kraft15 Core.Spec.PngModel.KraftTree Core.Spec.PngModel.KraftAdjust.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.BtWin
  Core.Spec.PngModel.BtCensus2 Core.Spec.PngModel.BtCensus4 Core.Spec.PngModel.BtCensus5 Core.Spec.PngModel.BtPass1
  Core.Spec.PngModel.BtPass2 Core.Spec.PngModel.BtItem6 Core.Spec.PngModel.BtItem6b Core.Spec.PngModel.BtBlSide
  Core.Spec.PngModel.BtClPack Core.Spec.PngModel.BtSized Core.Spec.PngModel.BtTerm Core.Spec.PngModel.BuildTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZRKraftEq Core.G3DynA
  Core.ZRStrictSupply.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Theorem dyn_kraft_counts : forall ts0,
  t_freq (ts_trees ts0 TK_L) END_BLOCK <> 0 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts0 b = 0) ->
  (forall i, 0 <= i < 19 -> t_freq (ts_trees ts0 TK_BL) i = 0) ->
  (forall i, 0 <= t_len (ts_trees ts0 TK_BL) i) ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount (build_tree TK_L ts0) b = 0) ->
  (forall i, 0 <= t_len (ts_trees (build_tree TK_L ts0) TK_L) i) ->
  (forall b, b < 0 \/ 15 < b ->
   ts_blcount (build_tree TK_D (build_tree TK_L ts0)) b = 0) ->
  (forall i, 0 <= t_len
     (ts_trees (build_tree TK_D (build_tree TK_L ts0)) TK_D) i) ->
  1 <= ts_maxcode (build_tree TK_D (build_tree TK_L ts0)) TK_D ->
  (forall b, b < 0 \/ 15 < b ->
   ts_blcount
     (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts0)))) b = 0) ->
  (forall i, 0 <= t_len
     (ts_trees (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts0))))
        TK_BL) i) ->
  (kraft_sum
     (SendGo.tree_lens
        (ts_trees (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts0))))
           TK_BL) 18) 7
   = 2 ^ 7)%nat
  /\ (kraft_sum
        (SendGo.tree_lens
           (ts_trees
              (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts0))))
              TK_L)
           (ts_maxcode (build_tree TK_L ts0) TK_L)) 15
      = 2 ^ 15)%nat
  /\ (kraft_sum
        (SendGo.tree_lens
           (ts_trees
              (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts0))))
              TK_D)
           (ts_maxcode (build_tree TK_D (build_tree TK_L ts0)) TK_D)) 15
      = 2 ^ 15)%nat
  /\ ts_maxcode (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts0))))
       TK_L + 1 <= 286
  /\ ts_maxcode (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts0))))
       TK_D + 1 <= 30.
Proof.
  intros ts0 Heob Hblc0 Hblf0 Hbln0 HR1L HR2L HR1D HR2D HR3D HR1B HR2B.
  set (s1L := build_tree TK_L ts0) in *.
  set (s1D := build_tree TK_D s1L) in *.
  set (s2 := snd (build_bl_tree s1D)) in *.
  (* ---- the L and D builds ---- *)
  destruct (inst_L ts0 Hblc0 Heob HR1L HR2L)
    as (LmcR & LVL & Lrng & Leob & Llive & Lcodes).
  cbv zeta in LmcR, LVL, Lrng, Leob, Llive, Lcodes.
  fold s1L in LmcR, LVL, Lrng, Leob, Llive, Lcodes.
  destruct (inst_D s1L HR1L HR1D HR2D HR3D)
    as (DmcR & DVL & Drng & Dlive & Dcodes).
  cbv zeta in DmcR, DVL, Drng, Dlive, Dcodes.
  fold s1D in DmcR, DVL, Drng, Dlive, Dcodes.
  (* frames *)
  assert (FL_D : ts_trees s1D TK_L = ts_trees s1L TK_L)
    by (apply build_tree_tree_other; unfold TK_L, TK_D; lia).
  assert (FLmc_D : ts_maxcode s1D TK_L = ts_maxcode s1L TK_L)
    by (apply build_tree_maxcode_other; unfold TK_L, TK_D; lia).
  assert (FBL_L : ts_trees s1L TK_BL = ts_trees ts0 TK_BL)
    by (apply build_tree_tree_other; unfold TK_L, TK_BL; lia).
  assert (FBL_D : ts_trees s1D TK_BL = ts_trees s1L TK_BL)
    by (apply build_tree_tree_other; unfold TK_D, TK_BL; lia).
  (* ---- the BL pipeline ---- *)
  destruct (inst_BL s1D HR1D
              ltac:(intros i Hi; rewrite FBL_D, FBL_L;
                    exact (Hblf0 i Hi))
              ltac:(intro i; rewrite FBL_D, FBL_L; apply Hbln0)
              ltac:(rewrite FLmc_D; exact LmcR)
              DmcR
              ltac:(intro i; rewrite FL_D; apply HR2L)
              HR2D
              ltac:(intros i Hi; rewrite FL_D; apply Lrng;
                    rewrite FLmc_D in Hi; exact Hi)
              ltac:(intros i Hi; apply Drng; exact Hi)
              ltac:(rewrite FL_D; exact Leob)
              HR1B HR2B)
    as (Bmbi & Bcllen & BV7 & Bfits & Btail & Bpack & BbitsL & BbitsD
        & BgL & BgD & BmL & BmD & BLnn & BLrng & BDnn & BDrng
        & BLcode & BLlen & BDcode & BDlen & Bsb & Bsn & Bbw).
  cbv zeta in Bmbi, Bcllen, BV7, Bfits, Btail, Bpack, BbitsL, BbitsD,
    BgL, BgD, BmL, BmD, BLnn, BLrng, BDnn, BDrng,
    BLcode, BLlen, BDcode, BDlen, Bsb, Bsn, Bbw.
  fold s2 in Bmbi, Bcllen, BV7, Bfits, Btail, Bpack, BbitsL, BbitsD,
    BgL, BgD, BmL, BmD, BLnn, BLrng, BDnn, BDrng,
    BLcode, BLlen, BDcode, BDlen, Bsb, Bsn, Bbw.
  (* the two maxcode caps *)
  assert (A4 : ts_maxcode s2 TK_L + 1 <= 286)
    by (rewrite BmL, FLmc_D; lia).
  assert (A5 : ts_maxcode s2 TK_D + 1 <= 30)
    by (rewrite BmD; lia).
  (* ---- the L list ---- *)
  destruct (kraft_L ts0 Hblc0) as (KL & KLub).
  fold s1L in KL, KLub.
  assert (EllL : SendGo.tree_lens (ts_trees s2 TK_L) (ts_maxcode s1L TK_L)
                 = SendGo.tree_lens (ts_trees s1L TK_L)
                     (ts_maxcode s1L TK_L)).
  { apply tree_lens_ext_s.
    intros i Hi.
    rewrite BLlen by (rewrite FLmc_D; lia).
    rewrite FL_D. reflexivity. }
  (* ---- the D list ---- *)
  destruct (kraft_D s1L HR1L) as (KD & KDub).
  fold s1D in KD, KDub.
  assert (EllD : SendGo.tree_lens (ts_trees s2 TK_D) (ts_maxcode s1D TK_D)
                 = SendGo.tree_lens (ts_trees s1D TK_D)
                     (ts_maxcode s1D TK_D)).
  { apply tree_lens_ext_s.
    intros i Hi.
    rewrite BDlen by lia. reflexivity. }
  (* ---- the 19-slot CL list ---- *)
  set (p1 := scan_tree (ts_trees s1D TK_L) (ts_maxcode s1D TK_L)
               (ts_trees s1D TK_BL)) in *.
  set (s1sc := set_tree TK_BL (snd p1) (set_tree TK_L (fst p1) s1D)) in *.
  set (p2 := scan_tree (ts_trees s1sc TK_D) (ts_maxcode s1sc TK_D)
               (ts_trees s1sc TK_BL)) in *.
  set (s2sc := set_tree TK_BL (snd p2) (set_tree TK_D (fst p2) s1sc)) in *.
  assert (Es3 : ts_trees s2 TK_BL
                = ts_trees (build_tree TK_BL s2sc) TK_BL).
  { unfold s2, s2sc, p2, s1sc, p1, build_bl_tree.
    cbv zeta.
    cbn [snd].
    unfold set_optlen.
    cbn [ts_trees].
    reflexivity. }
  assert (Hblsc : forall b, b < 0 \/ 15 < b -> ts_blcount s2sc b = 0).
  { intros b Hb. unfold s2sc, s1sc.
    rewrite !bc_settree. exact (HR1D b Hb). }
  destruct (kraft_BL s2sc Hblsc) as (Kbl & Kblub & Kmaxr & Kdead).
  set (bt := ts_trees (build_tree TK_BL s2sc) TK_BL) in *.
  set (mb := ts_maxcode (build_tree TK_BL s2sc) TK_BL) in *.
  assert (E19 : SendGo.tree_lens bt 18
                = SendGo.tree_lens bt mb
                  ++ map (fun i => Z.to_nat (t_len bt (Z.of_nat i)))
                       (seq (Z.to_nat (mb + 1))
                          (Z.to_nat (18 + 1) - Z.to_nat (mb + 1)))).
  { apply tree_lens_app. lia. }
  assert (Htail0 : forall x,
            In x (map (fun i => Z.to_nat (t_len bt (Z.of_nat i)))
                    (seq (Z.to_nat (mb + 1))
                       (Z.to_nat (18 + 1) - Z.to_nat (mb + 1)))) ->
            x = 0%nat).
  { intros x Hx.
    apply in_map_iff in Hx.
    destruct Hx as (i & <- & Hi).
    apply in_seq in Hi.
    rewrite Kdead; [reflexivity|].
    split; [lia|].
    destruct Hi as [Hlo Hhi]. lia. }
  assert (K19 : (kraft_sum (SendGo.tree_lens bt 18) 7 = 128)%nat).
  { rewrite E19, kraft_sum_app_zeros by exact Htail0. exact Kbl. }
  (* package *)
  split.
  { rewrite Es3. fold bt. change (2 ^ 7)%nat with 128%nat. exact K19. }
  split.
  { rewrite EllL. change (2 ^ 15)%nat with 32768%nat. exact KL. }
  split.
  { rewrite EllD. change (2 ^ 15)%nat with 32768%nat. exact KD. }
  split; [exact A4 | exact A5].
Qed.
