(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dkit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 88 of its 264 lines of code are new or changed and 184 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/ZG_dkit.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac unfold_ds_sizes_in X := unfold apart, sh_apart in X.

Ltac lay_openA LAY :=
  let R := fresh "LAYR" in
  pose proof (dlayA_ranges _ _ LAY) as R;
  let a := fresh "Rs" in let b := fresh "Rw" in let c := fresh "Rp" in let d := fresh "Rh" in let e := fresh "Rb" in let f := fresh "RS" in
  destruct R as (a & b & c & d & e & f).

Ltac below_openA BEL :=
  unfold dlay_below in BEL;
  let a := fresh "Bimg" in let b := fresh "Bs" in let c := fresh "Bw" in let d := fresh "Bp" in let e := fresh "Bh" in let f := fresh "Bb" in
  let g := fresh "BS" in let h := fresh "Blh" in
  destruct BEL as (a & b & c & d & e & f & g & h).

(* gzio (io_in): an input-side fact takes 0 < nin, from the context *)
Ltac zsep_with LAY f :=
  let X := fresh "SEP" in
  first [ pose proof (f _ _ _ _ _ _ LAY ltac:(lia)) as X
        | pose proof (f _ _ LAY) as X | pose proof (f _ _ _ _ _ LAY) as X | pose proof (f _ _ _ _ _ _ LAY) as X ];
  unfold_ds_sizes_in X; lia.

Ltac zsep_sh :=
  lazymatch goal with
  | LAY : dlay_okA ?I ?L |- context [shad (dl_S ?L)] =>
      lazymatch goal with
      | |- context [dl_As L] => zsep_with LAY la_zs
      | |- context [dl_Aw L] => zsep_with LAY la_zw
      | |- context [dl_Ap L] => zsep_with LAY la_zp
      | |- context [dl_Ah L] => zsep_with LAY la_zh
      | |- context [dl_Ab L] => zsep_with LAY la_zb
      | IO : dio_sep _ L _ _ _ _ |- context [dl_NO L] => zsep_with IO io_zo
      | |- _ => zsep_with LAY la_zS
      end
  end.
Ltac zsep_io :=
  lazymatch goal with
  | IO : dio_sep ?I ?L _ _ _ _ |- _ =>
      lazymatch goal with
      | |- context [dl_NO L] =>
          lazymatch goal with
          | |- context [dl_NI L] => zsep_with IO io_io
          | |- context [dl_As L] => zsep_with IO io_os
          | |- context [dl_Aw L] => zsep_with IO io_ow
          | |- context [dl_Ap L] => zsep_with IO io_op
          | |- context [dl_Ah L] => zsep_with IO io_oh
          | |- context [dl_Ab L] => zsep_with IO io_ob
          | |- context [dl_S L] => zsep_with IO io_oS
          end
      | |- context [dl_NI L] =>
          lazymatch goal with
          | |- context [dl_As L] => zsep_with IO io_is
          | |- context [dl_Aw L] => zsep_with IO io_iw
          | |- context [dl_Ap L] => zsep_with IO io_ip
          | |- context [dl_Ah L] => zsep_with IO io_ih
          | |- context [dl_Ab L] => zsep_with IO io_ib
          | |- context [dl_S L] => zsep_with IO io_iS
          end
      end
  end.
Ltac zsep_blk :=
  lazymatch goal with
  | LAY : dlay_okA ?I ?L |- _ =>
      lazymatch goal with
      | |- context [dl_S L] =>
          lazymatch goal with
          | |- context [dl_As L] => zsep_with LAY la_Ss
          | |- context [dl_Aw L] => zsep_with LAY la_Sw
          | |- context [dl_Ap L] => zsep_with LAY la_Sp
          | |- context [dl_Ah L] => zsep_with LAY la_Sh
          | |- context [dl_Ab L] => zsep_with LAY la_Sb
          end
      | |- context [dl_As L] =>
          lazymatch goal with
          | |- context [dl_Aw L] => zsep_with LAY la_sw
          | |- context [dl_Ap L] => zsep_with LAY la_sp
          | |- context [dl_Ah L] => zsep_with LAY la_sh
          | |- context [dl_Ab L] => zsep_with LAY la_sb
          end
      | |- context [dl_Aw L] =>
          lazymatch goal with
          | |- context [dl_Ap L] => zsep_with LAY la_wp
          | |- context [dl_Ah L] => zsep_with LAY la_wh
          | |- context [dl_Ab L] => zsep_with LAY la_wb
          end
      | |- context [dl_Ap L] =>
          lazymatch goal with
          | |- context [dl_Ah L] => zsep_with LAY la_ph
          | |- context [dl_Ab L] => zsep_with LAY la_pb
          end
      | |- context [dl_Ah L] =>
          lazymatch goal with
          | |- context [dl_Ab L] => zsep_with LAY la_hb
          end
      end
  end.

Ltac zsepA := first [ zsep_sh | zsep_io | zsep_blk ].

Ltac io_openA IO :=
  let a := fresh "IOi" in let b := fresh "IOo" in
  first [ pose proof (io_ni _ _ _ _ _ _ IO ltac:(lia)) as a | pose proof (io_nin _ _ _ _ _ _ IO) as a ];
  pose proof (io_no _ _ _ _ _ _ IO) as b.

Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.slia ::=
  first [ exact I | lia
        | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia | zsepA ] ] ].

Ltac open_zs H :=
  let p1 := fresh "zp1" in let p2 := fresh "zp2" in let p3 := fresh "zp3" in let r := fresh "zresv" in
  destruct H as (p1 & p2 & p3 & r & H); unfold zs_call_cells, zs_priv_cells in H; cbn [app] in H.
Ltac open_zq H :=
  let dt := fresh "zdt" in let p3 := fresh "zp3" in let r := fresh "zresv" in
  destruct H as (dt & p3 & r & H); unfold zs_priv_cells in H.
Ltac open_A H :=
  let h1 := fresh "hA1" in let h2 := fresh "hA2" in let h3 := fresh "hA3" in let h4 := fresh "hA4" in let h5 := fresh "hA5" in
  destruct H as (h1 & h2 & h3 & h4 & h5 & H); unfold dsA_cells in H.
Ltac open_B H :=
  let h1 := fresh "hB1" in let h2 := fresh "hB2" in let h3 := fresh "hB3" in
  destruct H as (h1 & h2 & h3 & H); unfold dsB_cells in H.
Ltac open_C H := unfold dsC, dsC_cells in H.
Ltac open_D H :=
  (* 1.4's D group (A/ZG_drep's dsD): five junk lists, as plain P/Z_dkit's open_D *)
  let h0 := fresh "hD0" in let h1 := fresh "hD1" in let h2 := fresh "hD2" in let h3 := fresh "hD3" in let h4 := fresh "hD4" in
  destruct H as (h0 & h1 & h2 & h3 & h4 & H); unfold dsD_cells in H.

Ltac open_win H := unfold dwin in H;
  lazymatch type of H with u8arr _ _ _ (av8 ?a ?n) => let LW := fresh "LW" in pose proof (av8_zlength a n ltac:(lia)) as LW end.
Ltac open_pend H := unfold dpend in H;
  lazymatch type of H with u8arr _ _ _ (av8 ?a ?n) => let LW := fresh "LPB" in pose proof (av8_zlength a n ltac:(lia)) as LW end.
Ltac open_dep H := unfold ddep in H;
  lazymatch type of H with u8arr _ _ _ (av8 ?a ?n) => let LW := fresh "LDEP" in pose proof (av8_zlength a n ltac:(lia)) as LW end.
Ltac open_u16 H := unfold dprev, dhead, dblc, u16arr in H;
  lazymatch type of H with u8arr _ _ _ (u16s (av16 ?a ?n)) => let LW := fresh "L16" in pose proof (av16_zlength a n ltac:(lia)) as LW end.
Ltac open_ct H := unfold dlt, ddt, dbt, u16arr in H;
  lazymatch type of H with u8arr _ _ _ (u16s (avct ?fc ?dl ?n)) => let LW := fresh "LCT" in pose proof (avct_zlength fc dl n ltac:(lia)) as LW end.

Ltac open_DST ST :=
  let HA := fresh "GA" in let HB := fresh "GB" in let HC := fresh "GC" in let HD := fresh "GD" in
  let Hlt := fresh "Glt" in let Hdt := fresh "Gdt" in let Hbt := fresh "Gbt" in let Hblc := fresh "Gblc" in
  let Hheap := fresh "Gheap" in let Hdep := fresh "Gdep" in
  let Hwin := fresh "Gwin" in let Hprev := fresh "Gprev" in let Hhead := fresh "Ghead" in let Hpend := fresh "Gpend" in
  let Hlens := fresh "LENS" in let Hlay := fresh "LAY" in
  destruct ST as [HA HB HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay].

Ltac close_lens LENS :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].

Ltac tr_groupsA MUf :=
  lazymatch type of MUf with
  | munch ?W ?ma ?mb =>
      repeat match goal with
      | H : dsA ?sg ma ?L ?s |- _ => apply (dsA_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dsB ?I ?sg ma ?L ?s |- _ => apply (dsB_munch I sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dsBi ?I ?sg ma ?L ?s |- _ => apply (dsBi_munch I sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dsC ?sg ma ?L ?s |- _ => apply (dsC_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dsD ?sg ma ?L ?s |- _ => apply (dsD_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dlt ?sg ma ?L ?s |- _ => apply (dlt_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : ddt ?sg ma ?L ?s |- _ => apply (ddt_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dbt ?sg ma ?L ?s |- _ => apply (dbt_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dblc ?sg ma ?L ?s |- _ => apply (dblc_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dheap ?sg ma ?L ?s |- _ => apply (dheap_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : ddep ?sg ma ?L ?s |- _ => apply (ddep_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dwin ?sg ma ?L ?s |- _ => apply (dwin_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dprev ?sg ma ?L ?s |- _ => apply (dprev_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dhead ?sg ma ?L ?s |- _ => apply (dhead_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dpend ?sg ma ?L ?s |- _ => apply (dpend_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dzs ?I ?sg ma ?L ?c |- _ => apply (dzs_munch I sg ma mb L W c) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      | H : dzq ?I ?sg ma ?L ?z |- _ => apply (dzq_munch I sg ma mb L W z) in H; [ | exact MUf | cbn [disjoint_from]; slia ]
      end
  end.

Ltac cell_eq :=
  first [ reflexivity
        | f_equal; lia
        | apply Z_to_bv_eqm; rewrite ?wrap64_mod, ?wrap32_mod, ?Z.mod_mod by lia; first [ reflexivity | Z.div_mod_to_equations; lia ]
        | apply le4_wz_mod; rewrite ?Z_to_bv_unsigned, ?wrap32_mod; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
          Z.div_mod_to_equations; lia
        | apply le2_wz_mod; rewrite ?Z_to_bv_unsigned, ?wrap16_mod; unfold bv_wrap, bv_modulus; cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul];
          Z.div_mod_to_equations; lia ].

Ltac cells_sim_tac :=
  cbn [cells_sim cell_sim];
  repeat match goal with
  | |- _ /\ _ => split
  | |- True => exact I
  | |- _ => solve [cell_eq]
  end.

Ltac close_cells H := eapply rw_cells_sim; [exact H| cells_sim_tac].

Section Lo4.
Variable segs : list Segment.
Lemma rw_cells_read_lo4 : forall (m : mem) A cs k v a,
  rw_cells segs m A cs -> cell_at cs k = Some (C8 v) -> a = wa (A + Z.of_nat k) ->
  ov_read_bytes segs m a 4 = Some (le4 v).
Proof.
  intros m A cs k v a [[Hwf Hb] _] Hc ->.
  destruct (cell_at_split _ _ _ (C8 v) Hc) as (pre & post & E & Hsz & _). subst cs.
  apply cells_wf_app in Hwf. destruct Hwf as [Wpre _].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes cbytes] in Hb.
  rewrite (bytes_at_ov_read segs m A _ k 4 Hb).
  2:{ rewrite !length_app, length_le8, (cells_bytes_length pre Wpre). lia. }
  rewrite skipn_app, skipn_all2 by (rewrite (cells_bytes_length pre Wpre); lia).
  rewrite (cells_bytes_length pre Wpre), Hsz, Nat.sub_diag. cbn [app]. rewrite skipn_O.
  rewrite firstn_app, length_le8. change (4 - 8)%nat with 0%nat. rewrite firstn_O, app_nil_r. reflexivity.
Qed.
End Lo4.

Ltac rd_lo4 H kn :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A ?cs =>
      let c := eval cbv beta iota zeta delta [cell_at csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in (cell_at cs kn) in
      lazymatch c with
      | Some (C8 ?v) =>
          let k := eval vm_compute in (Z.of_nat kn) in
          let RD := fresh "RD" in
          pose proof (rw_cells_read_lo4 segs m A cs kn v (wa (A + k)) H ltac:(cells_cbv; reflexivity) ltac:(reflexivity)) as RD
      end
  end.

Lemma sx32_wz : forall v, - 2^31 <= v < 2^31 -> sx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold sx32. apply bv_eq. rewrite !Z_to_bv_unsigned. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in Hv. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma zx32_wz : forall v, 0 <= v < 2^32 -> zx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold zx32. f_equal. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  change (2 ^ 32) with 4294967296 in *. rewrite (Z.mod_small v) by lia. apply Z.mod_small. lia.
Qed.

Lemma signed_wz : forall z, - 2^63 <= z < 2^63 -> bv_signed (wz z) = z.
Proof.
  intros z Hz. unfold bv_signed. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change (2 ^ 63) with 9223372036854775808 in Hz.
  change (18446744073709551616 / 2) with 9223372036854775808. Z.div_mod_to_equations. lia.
Qed.

Lemma bv_swrap32_id : forall z, - 2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (2 ^ 31) with 2147483648 in Hz. change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

Lemma le8_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 8 z = le8 (wz z).
Proof. intros z Hz. unfold le8, word_to_le_bytes. rewrite unsigned_lit by lia. reflexivity. Qed.
Lemma le4_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 4 z = le4 (wz z).
Proof. intros z Hz. unfold le4. rewrite unsigned_lit by lia. reflexivity. Qed.
Lemma le2_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 2 z = le2 (wz z).
Proof. intros z Hz. unfold le2. rewrite unsigned_lit by lia. reflexivity. Qed.
Ltac fix_litstore :=
  match goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) => rewrite (le8_lit z) by lia
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) => rewrite (le4_lit z) by lia
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 2 ?z)) _) => rewrite (le2_lit z) by lia
  end.

Ltac zs := zstep; try (fix_litstore; mem_after_store_opt); rewrite ?sx32_wz, ?zx32_wz, ?bv_swrap32_id by lia.

Lemma bv8_small : forall v, 0 <= v < 256 -> bv_unsigned (Z_to_bv 8 v) = v.
Proof. intros v Hv. apply Z_to_bv_small. unfold bv_modulus. cbn. lia. Qed.

Ltac ld8 ARR a n A idx RNG :=
  let RD := fresh "RD" in
  lazymatch type of ARR with u8arr ?segs _ _ _ =>
    pose proof (u8arr_read segs _ A (av8 a n) idx (Z_to_bv 8 (arr_get a idx)) (wa (A + idx)) ARR (av8_nth a n idx ltac:(lia)) ltac:(lia) eq_refl) as RD end;
  zs; cbv beta; rewrite (bv8_small (arr_get a idx)) by RNG; clear RD.

Ltac ld16 ARR a n A idx RNG :=
  let RD := fresh "RD" in
  lazymatch type of ARR with u8arr ?segs _ _ _ =>
    pose proof (u16arr_read segs _ A (av16 a n) idx (wz (arr_get a idx)) (wa (A + 2 * idx)) ARR (av16_nth a n idx ltac:(lia)) ltac:(lia) eq_refl) as RD end;
  zs; rewrite (zx16_small (arr_get a idx)) by RNG; clear RD.
