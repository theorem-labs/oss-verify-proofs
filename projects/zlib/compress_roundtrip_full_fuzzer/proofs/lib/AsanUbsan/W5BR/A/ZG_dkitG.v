(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5BR/A/ZG_dkitG.v from W5AR/A/ZG_dkitG.v, stage md5                                  *)
(** * W5BR.A.ZG_dkitG — A/ZG_dkit's tactics at every deflateInit2 geometry (mmap-port,           ; the ASan carry's
      deflate gap classes 1 + 2, road (B); beside A/ZG_dkit, whose tactics keep the old rep)

    The same tactics over W5AR/A/ZG_drepG's rep: [lay_openAG] (the layout's ranges at the given sizes),
    [below_openAG], [zsepAG] (block / shadow separation from [dlay_okAG]'s fields; the io facts are A/ZG_dkit's
    [zsep_io], unchanged), [open_DSTAG] / [close_lensAG], [tr_groupsAG] (A/ZG_dkit's [tr_groupsA] plus the four
    buffers at the state's sizes), and [open_winG] / [open_pendG] / [open_u16G] for the sized buffers.  The
    [slia] override adds [zsepAG].  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow Asan.A.ZG_dview
  Asan.A.ZG_drep Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma dlayAG_ranges : forall I L WS HS LB, dlay_okAG I L WS HS LB ->
  (0 < dl_As L /\ dl_As L mod 16 = 0 /\ dl_As L + 5968 <= 2^47) /\ (0 < dl_Aw L /\ dl_Aw L mod 16 = 0 /\ dl_Aw L + 2 * WS <= 2^47)
  /\ (0 < dl_Ap L /\ dl_Ap L mod 16 = 0 /\ dl_Ap L + 2 * WS <= 2^47) /\ (0 < dl_Ah L /\ dl_Ah L mod 16 = 0 /\ dl_Ah L + 2 * HS <= 2^47)
  /\ (0 < dl_Ab L /\ dl_Ab L mod 16 = 0 /\ dl_Ab L + 4 * LB <= 2^47)
  /\ (0 < dl_S L /\ dl_S L mod 8 = 0 /\ dl_S L + 112 <= 2^47 /\ di_top I <= dl_S L).
Proof.
  intros I L WS HS LB H.
  destruct (lag_s _ _ _ _ _ H) as (a1 & a2 & a3 & _). destruct (lag_w _ _ _ _ _ H) as (b1 & b2 & b3 & _).
  destruct (lag_p _ _ _ _ _ H) as (c1 & c2 & c3 & _). destruct (lag_h _ _ _ _ _ H) as (d1 & d2 & d3 & _).
  destruct (lag_b _ _ _ _ _ H) as (e1 & e2 & e3 & _). pose proof (lag_S _ _ _ _ _ H) as f.
  repeat split; lia.
Qed.

Ltac lay_openAG LAY :=
  let R := fresh "LAYR" in
  pose proof (dlayAG_ranges _ _ _ _ _ LAY) as R;
  let a := fresh "Rs" in let b := fresh "Rw" in let c := fresh "Rp" in let d := fresh "Rh" in let e := fresh "Rb" in let f := fresh "RS" in
  destruct R as (a & b & c & d & e & f).

Ltac below_openAG BEL :=
  unfold dlay_belowAG in BEL;
  let a := fresh "Bimg" in let b := fresh "Bs" in let c := fresh "Bw" in let d := fresh "Bp" in let e := fresh "Bh" in let f := fresh "Bb" in
  let g := fresh "BS" in let h := fresh "Blh" in
  destruct BEL as (a & b & c & d & e & f & g & h).

Ltac zsep_withG LAY f :=
  let X := fresh "SEP" in
  pose proof (f _ _ _ _ _ LAY) as X; unfold_ds_sizes_in X; lia.

Ltac zsep_shG :=
  lazymatch goal with
  | LAY : dlay_okAG ?I ?L _ _ _ |- context [shad (dl_S ?L)] =>
      lazymatch goal with
      | |- context [dl_As L] => zsep_withG LAY lag_zs
      | |- context [dl_Aw L] => zsep_withG LAY lag_zw
      | |- context [dl_Ap L] => zsep_withG LAY lag_zp
      | |- context [dl_Ah L] => zsep_withG LAY lag_zh
      | |- context [dl_Ab L] => zsep_withG LAY lag_zb
      | |- _ => zsep_withG LAY lag_zS
      end
  end.

Ltac zsep_blkG :=
  lazymatch goal with
  | LAY : dlay_okAG ?I ?L _ _ _ |- _ =>
      lazymatch goal with
      | |- context [dl_S L] =>
          lazymatch goal with
          | |- context [dl_As L] => zsep_withG LAY lag_Ss
          | |- context [dl_Aw L] => zsep_withG LAY lag_Sw
          | |- context [dl_Ap L] => zsep_withG LAY lag_Sp
          | |- context [dl_Ah L] => zsep_withG LAY lag_Sh
          | |- context [dl_Ab L] => zsep_withG LAY lag_Sb
          end
      | |- context [dl_As L] =>
          lazymatch goal with
          | |- context [dl_Aw L] => zsep_withG LAY lag_sw
          | |- context [dl_Ap L] => zsep_withG LAY lag_sp
          | |- context [dl_Ah L] => zsep_withG LAY lag_sh
          | |- context [dl_Ab L] => zsep_withG LAY lag_sb
          end
      | |- context [dl_Aw L] =>
          lazymatch goal with
          | |- context [dl_Ap L] => zsep_withG LAY lag_wp
          | |- context [dl_Ah L] => zsep_withG LAY lag_wh
          | |- context [dl_Ab L] => zsep_withG LAY lag_wb
          end
      | |- context [dl_Ap L] =>
          lazymatch goal with
          | |- context [dl_Ah L] => zsep_withG LAY lag_ph
          | |- context [dl_Ab L] => zsep_withG LAY lag_pb
          end
      | |- context [dl_Ah L] =>
          lazymatch goal with
          | |- context [dl_Ab L] => zsep_withG LAY lag_hb
          end
      end
  end.

Ltac zsepAG := first [ zsep_shG | zsep_io | zsep_blkG | zsepA ].

Ltac slia_W5AR_A_ZG_dkitG :=
  first [ exact I | lia
        | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia | zsepAG ] ] ].
Ltac slia_W5BR_A_ZG_dkitG := slia_W5AR_A_ZG_dkitG.
Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= slia_W5BR_A_ZG_dkitG.

Ltac open_winG H := unfold dwinG in H;
  lazymatch type of H with u8arr _ _ _ (av8 ?a ?n) => let LW := fresh "LW" in pose proof (av8_zlength a n ltac:(lia)) as LW end.
Ltac open_pendG H := unfold dpendG in H;
  lazymatch type of H with u8arr _ _ _ (av8 ?a ?n) => let LW := fresh "LPB" in pose proof (av8_zlength a n ltac:(lia)) as LW end.
Ltac open_u16G H := unfold dprevG, dheadG, u16arr in H;
  lazymatch type of H with u8arr _ _ _ (u16s (av16 ?a ?n)) => let LW := fresh "L16" in pose proof (av16_zlength a n ltac:(lia)) as LW end.

Ltac open_DSTAG ST :=
  let HA := fresh "GA" in let HB := fresh "GB" in let HC := fresh "GC" in let HD := fresh "GD" in
  let Hlt := fresh "Glt" in let Hdt := fresh "Gdt" in let Hbt := fresh "Gbt" in let Hblc := fresh "Gblc" in
  let Hheap := fresh "Gheap" in let Hdep := fresh "Gdep" in
  let Hwin := fresh "Gwin" in let Hprev := fresh "Gprev" in let Hhead := fresh "Ghead" in let Hpend := fresh "Gpend" in
  let Hlens := fresh "LENS" in let Hlay := fresh "LAY" in let Hgeo := fresh "GEO" in
  destruct ST as [HA HB HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay Hgeo].

Ltac close_lensAG LENS :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].

(** A/ZG_dkit's [tr_groupsA], then the four buffers at the state's sizes (their munch needs the size nonnegative). *)
Ltac tr_groupsAG MUf :=
  tr_groupsA MUf;
  lazymatch type of MUf with
  | munch ?W ?ma ?mb =>
      repeat match goal with
      | H : dwinG ?sg ma ?L ?s |- _ => apply (dwinG_munch sg ma mb L s W) in H; [ | exact MUf | slia | cbn [disjoint_from]; slia ]
      | H : dprevG ?sg ma ?L ?s |- _ => apply (dprevG_munch sg ma mb L s W) in H; [ | exact MUf | slia | cbn [disjoint_from]; slia ]
      | H : dheadG ?sg ma ?L ?s |- _ => apply (dheadG_munch sg ma mb L s W) in H; [ | exact MUf | slia | cbn [disjoint_from]; slia ]
      | H : dpendG ?sg ma ?L ?s |- _ => apply (dpendG_munch sg ma mb L s W) in H; [ | exact MUf | slia | cbn [disjoint_from]; slia ]
      end
  end.

(** The geometry's ranges on a state, posed for lia. *)
Ltac geo_openAG GEO :=
  let R := fresh "GR" in pose proof (geoAG_ranges _ GEO) as R;
  let a := fresh "Rgw" in let b := fresh "Rgh" in let c := fresh "Rgl" in destruct R as (a & b & c).
