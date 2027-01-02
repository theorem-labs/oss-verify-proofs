(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                              B twin (NEW): from                      md5           *)
(** * W5B.A.R_depot_tab0 (              ,           ; ASan 1.4 depot, the init table; DEV).
    With DEP_BK = every bucket, the initial depot needs all 2^20 table cells: zero except the first trace's bucket.
    A byte-by-byte check through the hole state's knowledge costs about 1.7 ms a byte (hs_rw_cells over 2^16 bytes:
    114.5 s), and the table is 2^22 bytes.  So the proof splits in two, neither enumerating through the knowledge:
    - [kimg_clear k lo hi]: ONE scan of the knowledge list: no literal write (KWord / KZero / KFill at base ELit 0)
      meets [lo, hi) before a KImg that covers it.  [kimg_clear_sound]: then every byte of [lo, hi) reads, through
      know_byte_lit, as the image byte (seg_rom).  The two runs around the first trace's bucket cell are each covered
      by one KImg on every ASan hole state (      ZzDepTab3: entries KWord at the cell, KImg below it, KImg above it).
    - [zrun p a]: the image bytes [a, a + p) are 0, by binary splitting on p (no nat of 2^22 is ever built).
      [tab_img0] evaluates it ONCE for the whole table, and [tab_seg0] reads it per address. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.PropExec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_depot_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Import ListNotations.
Import AX2.
Open Scope Z_scope.

Fixpoint kimg_clear (k : list kentry) (lo hi : Z) : bool :=
  match k with
  | [] => false
  | K :: rest =>
      match K with
      | KWord (SA kb kk) w _ =>
          if expr_eqb (ELit 0) kb then ((Z.leb hi kk || Z.leb (kk + Z.of_nat w) lo) && kimg_clear rest lo hi)%bool
          else kimg_clear rest lo hi
      | KZero (SA kb kk) (ELit l0) =>
          if expr_eqb (ELit 0) kb then ((Z.leb hi kk || Z.leb (kk + l0 mod 2 ^ 64) lo) && kimg_clear rest lo hi)%bool
          else kimg_clear rest lo hi
      | KFill (SA kb kk) (ELit l0) _ =>
          if expr_eqb (ELit 0) kb then ((Z.leb hi kk || Z.leb (kk + l0 mod 2 ^ 64) lo) && kimg_clear rest lo hi)%bool
          else kimg_clear rest lo hi
      | KImg il ih =>
          if (Z.leb il lo && Z.leb hi ih)%bool then true
          else ((Z.leb hi il || Z.leb ih lo) && kimg_clear rest lo hi)%bool
      | _ => kimg_clear rest lo hi
      end
  end.

Lemma rel_lit_not_inside : forall lo hi a kb kk n d, (hi <= kk \/ kk + n <= lo) -> lo <= a < hi ->
  rel_lit (ELit 0) a 1 kb kk n <> RInside d.
Proof.
  intros lo hi a kb kk n d D Ha. unfold rel_lit.
  destruct (expr_eqb (ELit 0) kb); [|discriminate].
  destruct (Z.leb kk a && Z.leb (a + 1) (kk + n))%bool eqn:C.
  - apply andb_prop in C as [C1 C2]. apply Z.leb_le in C1. apply Z.leb_le in C2. lia.
  - destruct (Z.leb (a + 1) kk || Z.leb (kk + n) a)%bool; discriminate.
Qed.

Lemma kimg_clear_sound : forall segs k lo hi a, kimg_clear k lo hi = true -> lo <= a < hi ->
  know_byte_lit segs k (ELit 0) a = match seg_rom segs (Z_to_bv 64 a) with Some b => Some (bv_unsigned b) | None => None end.
Proof.
  intros segs k lo hi a. induction k as [|K rest IH]; intros H Ha; [discriminate|].
  cbn [kimg_clear] in H. cbn [know_byte_lit].
  destruct K as [[kb kk] w v|[kb kk] len|[kb kk] len kz|il ih|ae am|re rlo rhi|wa0 wn0|da1 dn1 da2 dn2|[kb kk] len fc|[kb kk] ulen];
    try exact (IH H Ha).
  - (* KWord *)
    destruct (expr_eqb (ELit 0) kb) eqn:E.
    + apply andb_prop in H as [D H]. apply orb_prop in D as [D|D]; apply Z.leb_le in D;
        (destruct v; try exact (IH H Ha);
         destruct (rel_lit (ELit 0) a 1 kb kk (Z.of_nat w)) eqn:R; try exact (IH H Ha);
         exfalso; refine (rel_lit_not_inside lo hi a kb kk _ _ _ Ha R); lia).
    + destruct v; try exact (IH H Ha). unfold rel_lit. rewrite E. exact (IH H Ha).
  - (* KZero *)
    destruct len; try exact (IH H Ha).
    destruct (expr_eqb (ELit 0) kb) eqn:E.
    + apply andb_prop in H as [D H]. apply orb_prop in D as [D|D]; apply Z.leb_le in D;
        (destruct (rel_lit (ELit 0) a 1 kb kk (z mod 2 ^ 64)) eqn:R; try exact (IH H Ha);
         exfalso; refine (rel_lit_not_inside lo hi a kb kk _ _ _ Ha R); lia).
    + unfold rel_lit. rewrite E. exact (IH H Ha).
  - (* KImg *)
    destruct (Z.leb il lo && Z.leb hi ih)%bool eqn:C.
    + apply andb_prop in C as [C1 C2]. apply Z.leb_le in C1. apply Z.leb_le in C2.
      replace (Z.leb il a && Z.ltb a ih)%bool with true; [reflexivity|].
      symmetry. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
    + apply andb_prop in H as [D H]. apply orb_prop in D as [D|D]; apply Z.leb_le in D;
        (replace (Z.leb il a && Z.ltb a ih)%bool with false; [exact (IH H Ha)|];
         symmetry; apply andb_false_iff; first [left; apply Z.leb_gt; lia | right; apply Z.ltb_ge; lia]).
  - (* KFill *)
    destruct len; try exact (IH H Ha).
    destruct (expr_eqb (ELit 0) kb) eqn:E.
    + apply andb_prop in H as [D H]. apply orb_prop in D as [D|D]; apply Z.leb_le in D;
        (destruct (rel_lit (ELit 0) a 1 kb kk (z mod 2 ^ 64)) eqn:R; try exact (IH H Ha);
         exfalso; refine (rel_lit_not_inside lo hi a kb kk _ _ _ Ha R); lia).
    + unfold rel_lit. rewrite E. exact (IH H Ha).
Qed.

Definition seg0 (a : Z) : bool :=
  match seg_rom RtImageB.rtb_psegs (Z_to_bv 64 a) with Some b => Z.eqb (bv_unsigned b) 0 | None => false end.

Fixpoint zrun (p : positive) (a : Z) : bool :=
  match p with
  | xH => seg0 a
  | xO q => if zrun q a then zrun q (a + Zpos q) else false
  | xI q => if seg0 a then (if zrun q (a + 1) then zrun q (a + 1 + Zpos q) else false) else false
  end.

Lemma zrun_sound : forall p a, zrun p a = true -> forall i, 0 <= i < Zpos p -> seg0 (a + i) = true.
Proof.
  induction p as [q IH|q IH|]; intros a H i Hi; cbn [zrun] in H.
  - rewrite Pos2Z.inj_xI in Hi.
    destruct (seg0 a) eqn:S0; [|discriminate]. destruct (zrun q (a + 1)) eqn:Z1; [|discriminate].
    destruct (Z.eq_dec i 0) as [->|N0]; [rewrite Z.add_0_r; exact S0|].
    destruct (Z_lt_ge_dec i (1 + Zpos q)) as [L|G].
    + replace (a + i) with (a + 1 + (i - 1)) by lia. apply (IH (a + 1) Z1). lia.
    + replace (a + i) with (a + 1 + Zpos q + (i - 1 - Zpos q)) by lia. apply (IH _ H). lia.
  - rewrite Pos2Z.inj_xO in Hi.
    destruct (zrun q a) eqn:Z1; [|discriminate].
    destruct (Z_lt_ge_dec i (Zpos q)) as [L|G].
    + apply (IH a Z1). lia.
    + replace (a + i) with (a + Zpos q + (i - Zpos q)) by lia. apply (IH _ H). lia.
  - assert (i = 0) by lia. subst i. rewrite Z.add_0_r. exact H.
Qed.

(* The whole depot table, once, by evaluation. *)
Lemma tab_img0 : zrun 4194304%positive d_tab = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Lemma tab_seg0 : forall a, d_tab <= a < d_tab + 2 ^ 22 -> seg_rom RtImageB.rtb_psegs (Z_to_bv 64 a) = Some (Z_to_bv 8 0).
Proof.
  intros a Ha. pose proof (zrun_sound _ _ tab_img0 (a - d_tab) ltac:(lia)) as S0.
  replace (d_tab + (a - d_tab)) with a in S0 by lia. unfold seg0 in S0.
  destruct (seg_rom RtImageB.rtb_psegs (Z_to_bv 64 a)) as [b|]; [|discriminate].
  apply Z.eqb_eq in S0. f_equal. apply bv_eq. rewrite S0. reflexivity.
Qed.

Lemma tab_know0 : forall k lo hi a, kimg_clear k lo hi = true -> d_tab <= lo -> hi <= d_tab + 2 ^ 22 -> lo <= a < hi ->
  know_byte_lit RtImageB.rtb_psegs k (ELit 0) a = Some 0.
Proof.
  intros k lo hi a H L1 L2 Ha. rewrite (kimg_clear_sound _ k lo hi a H Ha). rewrite (tab_seg0 a ltac:(lia)). reflexivity.
Qed.
