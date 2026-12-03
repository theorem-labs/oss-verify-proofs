(* W5V (mmap-port           , the UBSan bridge): from W5R/P/Z_dkitG.v md5                                  by                             (module paths W5R.P -> W5V.U, W5P.P -> W5U.U, W5P.MallocP -> W5U.MallocU; the round-trip image -> RtImageU). *)
(** * W5R.P.Z_dkitG — Z_dkit's layout tactics at every deflateInit2 geometry (mmap-port,           ; geometry pin
      sample, layer (i);           s3: NON-breaking, beside Z_dkit, whose tactics keep the old sizes)

    The layout facts of [Z_drepG] ([dlay_okG L WS HS LB], [dlay_belowG], [dio_sepG]) opened and used the way Z_dkit
    opens [dlay_ok]: [dlay_rangesG] / [lay_openG] / [below_openG] / [io_openG]; the separation tactics [k1_zsepG_fast]
    (the lgo / iog fields in place of the lo / io ones), added to [slia] next to Z_dkit's; [open_DSTG] for the 17 fields of
    [DSTxG]; [open_winG] / [open_pendG] / [open_u16G] for the four buffers at the state's sizes; [tr_groupsG], Z_dkit's
    [tr_groups] plus the four G buffers.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation psegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma dlay_rangesG : forall L WS HS LB, dlay_okG L WS HS LB ->
  (0 < dl_As L /\ dl_As L + 5968 < 2^62) /\ (0 < dl_Aw L /\ dl_Aw L + 2 * WS < 2^62)
  /\ (0 < dl_Ap L /\ dl_Ap L + 2 * WS < 2^62) /\ (0 < dl_Ah L /\ dl_Ah L + 2 * HS < 2^62)
  /\ (0 < dl_Ab L /\ dl_Ab L + 4 * LB < 2^62) /\ (0 < dl_S L /\ dl_S L + 112 < 2^63).
Proof.
  intros L WS HS LB H.
  destruct (lgo_s _ _ _ _ H) as (a1 & _ & a2 & _). destruct (lgo_w _ _ _ _ H) as (b1 & _ & b2 & _).
  destruct (lgo_p _ _ _ _ H) as (c1 & _ & c2 & _). destruct (lgo_h _ _ _ _ H) as (d1 & _ & d2 & _).
  destruct (lgo_b _ _ _ _ H) as (e1 & _ & e2 & _). destruct (lgo_S _ _ _ _ H) as (f1 & _ & f2).
  lia.
Qed.

(** The blocks are 16-aligned, so a u16 array base is at least 16. *)
Lemma dlay_alignG : forall L WS HS LB, dlay_okG L WS HS LB ->
  16 <= dl_As L /\ 16 <= dl_Aw L /\ 16 <= dl_Ap L /\ 16 <= dl_Ah L /\ 16 <= dl_Ab L.
Proof.
  intros L WS HS LB H.
  destruct (lgo_s _ _ _ _ H) as (a1 & a2 & _). destruct (lgo_w _ _ _ _ H) as (b1 & b2 & _).
  destruct (lgo_p _ _ _ _ H) as (c1 & c2 & _). destruct (lgo_h _ _ _ _ H) as (d1 & d2 & _).
  destruct (lgo_b _ _ _ _ H) as (e1 & e2 & _).
  Z.div_mod_to_equations. lia.
Qed.

Ltac lay_openG LAY :=
  let R := fresh "LAYR" in
  pose proof (dlay_rangesG _ _ _ _ LAY) as R;
  let a := fresh "Rs" in let b := fresh "Rw" in let c := fresh "Rp" in let d := fresh "Rh" in let e := fresh "Rb" in let f := fresh "RS" in
  destruct R as (a & b & c & d & e & f).

Ltac below_openG BEL :=
  unfold dlay_belowG in BEL;
  let a := fresh "Bimg" in let b := fresh "Bs" in let c := fresh "Bw" in let d := fresh "Bp" in let e := fresh "Bh" in let f := fresh "Bb" in let g := fresh "BS" in
  destruct BEL as (a & b & c & d & e & f & g).

Ltac io_openG IO :=
  let a := fresh "IOi" in let b := fresh "IOo" in
  pose proof (iog_ni _ _ _ _ _ _ _ IO) as a; pose proof (iog_no _ _ _ _ _ _ _ IO) as b.

(** The separation facts, picked by the two blocks a goal mentions (Z_dkit's k1_zsep_fast with the lgo / iog fields). *)
Ltac k1_zsepG_with LAY f :=
  let X := fresh "SEP" in (pose proof (f _ _ _ _ LAY) as X || pose proof (f _ _ _ _ _ _ _ LAY) as X); unfold apart in X;
  clear - X; lia.
Ltac k1_zsepG_io :=
  lazymatch goal with
  | IO : dio_sepG ?L _ _ _ _ _ _ |- _ =>
      lazymatch goal with
      | |- context [dl_NO L] =>
          lazymatch goal with
          | |- context [dl_NI L] => k1_zsepG_with IO iog_io
          | |- context [dl_As L] => k1_zsepG_with IO iog_os
          | |- context [dl_Aw L] => k1_zsepG_with IO iog_ow
          | |- context [dl_Ap L] => k1_zsepG_with IO iog_op
          | |- context [dl_Ah L] => k1_zsepG_with IO iog_oh
          | |- context [dl_Ab L] => k1_zsepG_with IO iog_ob
          end
      | |- context [dl_NI L] =>
          lazymatch goal with
          | |- context [dl_As L] => k1_zsepG_with IO iog_is
          | |- context [dl_Aw L] => k1_zsepG_with IO iog_iw
          | |- context [dl_Ap L] => k1_zsepG_with IO iog_ip
          | |- context [dl_Ah L] => k1_zsepG_with IO iog_ih
          | |- context [dl_Ab L] => k1_zsepG_with IO iog_ib
          end
      end
  end.
Ltac k1_zsepG_blk :=
  lazymatch goal with
  | LAY : dlay_okG ?L _ _ _ |- _ =>
      lazymatch goal with
      | |- context [dl_S L] =>
          lazymatch goal with
          | |- context [dl_As L] => k1_zsepG_with LAY lgo_Ss
          | |- context [dl_Aw L] => k1_zsepG_with LAY lgo_Sw
          | |- context [dl_Ap L] => k1_zsepG_with LAY lgo_Sp
          | |- context [dl_Ah L] => k1_zsepG_with LAY lgo_Sh
          | |- context [dl_Ab L] => k1_zsepG_with LAY lgo_Sb
          end
      | |- context [dl_As L] =>
          lazymatch goal with
          | |- context [dl_Aw L] => k1_zsepG_with LAY lgo_sw
          | |- context [dl_Ap L] => k1_zsepG_with LAY lgo_sp
          | |- context [dl_Ah L] => k1_zsepG_with LAY lgo_sh
          | |- context [dl_Ab L] => k1_zsepG_with LAY lgo_sb
          end
      | |- context [dl_Aw L] =>
          lazymatch goal with
          | |- context [dl_Ap L] => k1_zsepG_with LAY lgo_wp
          | |- context [dl_Ah L] => k1_zsepG_with LAY lgo_wh
          | |- context [dl_Ab L] => k1_zsepG_with LAY lgo_wb
          end
      | |- context [dl_Ap L] =>
          lazymatch goal with
          | |- context [dl_Ah L] => k1_zsepG_with LAY lgo_ph
          | |- context [dl_Ab L] => k1_zsepG_with LAY lgo_pb
          end
      | |- context [dl_Ah L] =>
          lazymatch goal with
          | |- context [dl_Ab L] => k1_zsepG_with LAY lgo_hb
          end
      end
  end.
Ltac k1_zsepG_fast := first [ k1_zsepG_io | k1_zsepG_blk ].

(** Z_dkit's slow [zsep] over the G layout: the separation fact plus the whole context (for a goal whose length is
    not a block size, e.g. a copy of [WS - more] bytes into the window). *)
Ltac zsepG_with LAY f :=
  let X := fresh "SEP" in (pose proof (f _ _ _ _ LAY) as X || pose proof (f _ _ _ _ _ _ _ LAY) as X); unfold apart in X;
  first [ clear - X; lia | lia ].
Ltac zsepG_io :=
  lazymatch goal with
  | IO : dio_sepG ?L _ _ _ _ _ _ |- _ =>
      lazymatch goal with
      | |- context [dl_NO L] =>
          lazymatch goal with
          | |- context [dl_NI L] => zsepG_with IO iog_io
          | |- context [dl_As L] => zsepG_with IO iog_os
          | |- context [dl_Aw L] => zsepG_with IO iog_ow
          | |- context [dl_Ap L] => zsepG_with IO iog_op
          | |- context [dl_Ah L] => zsepG_with IO iog_oh
          | |- context [dl_Ab L] => zsepG_with IO iog_ob
          end
      | |- context [dl_NI L] =>
          lazymatch goal with
          | |- context [dl_As L] => zsepG_with IO iog_is
          | |- context [dl_Aw L] => zsepG_with IO iog_iw
          | |- context [dl_Ap L] => zsepG_with IO iog_ip
          | |- context [dl_Ah L] => zsepG_with IO iog_ih
          | |- context [dl_Ab L] => zsepG_with IO iog_ib
          end
      end
  end.
Ltac zsepG_blk :=
  lazymatch goal with
  | LAY : dlay_okG ?L _ _ _ |- _ =>
      lazymatch goal with
      | |- context [dl_S L] =>
          lazymatch goal with
          | |- context [dl_As L] => zsepG_with LAY lgo_Ss
          | |- context [dl_Aw L] => zsepG_with LAY lgo_Sw
          | |- context [dl_Ap L] => zsepG_with LAY lgo_Sp
          | |- context [dl_Ah L] => zsepG_with LAY lgo_Sh
          | |- context [dl_Ab L] => zsepG_with LAY lgo_Sb
          end
      | |- context [dl_As L] =>
          lazymatch goal with
          | |- context [dl_Aw L] => zsepG_with LAY lgo_sw
          | |- context [dl_Ap L] => zsepG_with LAY lgo_sp
          | |- context [dl_Ah L] => zsepG_with LAY lgo_sh
          | |- context [dl_Ab L] => zsepG_with LAY lgo_sb
          end
      | |- context [dl_Aw L] =>
          lazymatch goal with
          | |- context [dl_Ap L] => zsepG_with LAY lgo_wp
          | |- context [dl_Ah L] => zsepG_with LAY lgo_wh
          | |- context [dl_Ab L] => zsepG_with LAY lgo_wb
          end
      | |- context [dl_Ap L] =>
          lazymatch goal with
          | |- context [dl_Ah L] => zsepG_with LAY lgo_ph
          | |- context [dl_Ab L] => zsepG_with LAY lgo_pb
          end
      | |- context [dl_Ah L] =>
          lazymatch goal with
          | |- context [dl_Ab L] => zsepG_with LAY lgo_hb
          end
      end
  end.
Ltac zsepG := first [ zsepG_io | zsepG_blk ].

(** [slia] = Z_dkit's, plus the G separations.  Only files that Require this one see it. *)
Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | k1_zsep_fast | k1_zsepG_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | k1_zsep_fast | k1_zsepG_fast | lia | zsep | zsepG ] ]
        | lia ].

Ltac open_DSTG ST :=
  let HA := fresh "GA" in let HB := fresh "GB" in let HC := fresh "GC" in let HD := fresh "GD" in
  let Hlt := fresh "Glt" in let Hdt := fresh "Gdt" in let Hbt := fresh "Gbt" in let Hblc := fresh "Gblc" in
  let Hheap := fresh "Gheap" in let Hdep := fresh "Gdep" in
  let Hwin := fresh "Gwin" in let Hprev := fresh "Gprev" in let Hhead := fresh "Ghead" in let Hpend := fresh "Gpend" in
  let Hlens := fresh "LENS" in let Hlay := fresh "LAY" in let Hgeo := fresh "GEO" in
  destruct ST as [HA HB HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay Hgeo].

(** The four buffers at the state's sizes; the length side goal [0 <= n] is left to lia, so the geometry's ranges
    ([geoG_ranges]) or the size equations must be in context. *)
Ltac open_winG H := unfold dwinG in H;
  lazymatch type of H with u8arr _ _ _ (av8 ?a ?n) => let LW := fresh "LW" in pose proof (av8_zlength a n ltac:(lia)) as LW end.
Ltac open_pendG H := unfold dpendG in H;
  lazymatch type of H with u8arr _ _ _ (av8 ?a ?n) => let LW := fresh "LPB" in pose proof (av8_zlength a n ltac:(lia)) as LW end.
Ltac open_u16G H := unfold dprevG, dheadG, u16arr in H;
  lazymatch type of H with u8arr _ _ _ (u16s (av16 ?a ?n)) => let LW := fresh "L16" in pose proof (av16_zlength a n ltac:(lia)) as LW end.

Ltac close_lensG LENS :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].

(** Z_dkit's [tr_groups] plus the four G buffers (their munch lemmas take the size's sign as a side goal). *)
Ltac tr_groupsG MUf WMf :=
  lazymatch type of MUf with
  | munch ?W ?ma ?mb =>
      repeat match goal with
      | H : dsA ma ?L ?s |- _ => apply (dsA_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dsB ma ?L ?s |- _ => apply (dsB_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dsBi ma ?L ?s |- _ => apply (dsBi_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dsC ma ?L ?s |- _ => apply (dsC_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dsD ma ?L ?s |- _ => apply (dsD_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dlt ma ?L ?s |- _ => apply (dlt_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : ddt ma ?L ?s |- _ => apply (ddt_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dbt ma ?L ?s |- _ => apply (dbt_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dblc ma ?L ?s |- _ => apply (dblc_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dheap ma ?L ?s |- _ => apply (dheap_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : ddep ma ?L ?s |- _ => apply (ddep_munch ma mb L s W) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      | H : dwinG ma ?L ?s |- _ => apply (dwinG_munch ma mb L s W) in H; [ | exact MUf | exact WMf | lia | cbn [disjoint_from]; slia ]
      | H : dprevG ma ?L ?s |- _ => apply (dprevG_munch ma mb L s W) in H; [ | exact MUf | exact WMf | lia | cbn [disjoint_from]; slia ]
      | H : dheadG ma ?L ?s |- _ => apply (dheadG_munch ma mb L s W) in H; [ | exact MUf | exact WMf | lia | cbn [disjoint_from]; slia ]
      | H : dpendG ma ?L ?s |- _ => apply (dpendG_munch ma mb L s W) in H; [ | exact MUf | exact WMf | lia | cbn [disjoint_from]; slia ]
      | H : dzs ma ?L ?c |- _ => apply (dzs_munch ma mb L W c) in H; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ]
      end
  end.
