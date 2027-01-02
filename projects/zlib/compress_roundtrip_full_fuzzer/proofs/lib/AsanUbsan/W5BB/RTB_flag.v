(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5BB/RTB_flag.v from live W5AB/RTB_flag.v, md5                                  *)
(* g-residue (                 , DRAFT pending             's word on condition 6): the three r12 flag facts at the
   product runtime RTB (RtM3InstAX's ART_flag_place / ART_flag_set / ART_flag_frames;       's DrvTRunA4 names
   ART_flag_place word for word).  NEW.  The flag byte of a class-5 slot: flag5_B B f = fl_base FSB 5 + the slot's index. *)

From Stdlib Require Import ZArith NArith List Lia Bool FinFun.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.SysStep ubsan_halts.Lib.Frame
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_release.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_freelift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.RTB_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB AsanUbsan.ZL2W.RtEnvB0
  AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
Local Notation asegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the class-5 flag byte of a slot *)
Definition flag5_B (B : rtsB) (f : Z) : Z := fl_base (FSB_B B) 5 + (f - frame_addr (FSB_B B) 5 0) / 2048.

Lemma flag5_B_slot : forall B p, flag5_B B (frame_addr (FSB_B B) 5 p) = fl_base (FSB_B B) 5 + p.
Proof.
  intros B p. unfold flag5_B. rewrite !fa5.
  replace (FSB_B B + 0x509000 + p * 2048 - (FSB_B B + 0x509000 + 0 * 2048)) with (p * 2048) by lia.
  rewrite Z.div_mul by lia. reflexivity.
Qed.

Lemma busy_from_in : forall fl k i, (i < length fl)%nat -> nth i fl 0 <> 0 -> In (k + i)%nat (busy_from fl k).
Proof.
  induction fl as [|z r IH]; intros k i Hi Hn; cbn [length] in Hi; [lia|].
  cbn [busy_from]. destruct i as [|i].
  - cbn [nth] in Hn. destruct (Z.eqb_spec z 0) as [E|E]; [contradiction|]. left. lia.
  - cbn [nth] in Hn. replace (k + S i)%nat with (S k + i)%nat by lia.
    destruct (Z.eqb z 0); [| right]; (apply IH; [lia | exact Hn]).
Qed.

(** a one-byte cell above the image is a raw memory byte *)
Lemma rw1_raw : forall (m : mem) a b, rw_cells asegs m a [C1 b] -> 0x5ff000 <= a -> a < 2 ^ 64 -> m (wa a) = Some b.
Proof.
  intros m0 a b H Ha Hb. apply rw_cells_bytes_at in H. cbn [cells_bytes cbytes] in H. rewrite ?app_nil_r in H.
  destruct H as (_ & _ & H). specialize (H 0%nat ltac:(cbn; lia)). cbn [nth_error] in H. rewrite Z.add_0_r in H.
  unfold mrd in H. destruct (m0 (wa a)) eqn:E; [exact H|].
  rewrite fn_seg_rom_off in H; [discriminate|]. rewrite wa_unsigned by lia. right. unfold img_hull_hi. lia.
Qed.

Lemma busy_flag1 : forall B m p, ART_B B m -> In p (busy_from (fss_flags (snd B)) 0) ->
  rw_cells asegs m (fl_base (FSB_B B) 5 + Z.of_nat p) [C1 (Z_to_bv 8 1)].
Proof.
  intros B m0 p H Hp. pose proof H as (_ & _ & _ & FL & _ & (OKL & OK01) & _). change (NF 5) with 512 in OKL.
  pose proof (busy_lt512 B m0 p H Hp) as P5.
  assert (Hpl : (p < length (fss_flags (snd B)))%nat) by lia.
  assert (Hb : nth p (fss_flags (snd B)) 0 = 1).
  { assert (E01 : nth p (fss_flags (snd B)) 0 = nth p (fss_flags (snd B)) 1) by (apply nth_indep; exact Hpl).
    rewrite E01.
    assert (Hin1 : In (nth p (fss_flags (snd B)) 1) (fss_flags (snd B))) by (apply nth_In; exact Hpl).
    rewrite Forall_forall in OK01. destruct (OK01 _ Hin1) as [X|X]; [| exact X].
    exfalso. exact (busy_from_nth0 _ _ Hp X). }
  unfold fs_flags in FL.
  assert (Hn : nth_error (map b8 (fss_flags (snd B))) p = Some (Z_to_bv 8 1)).
  { rewrite nth_error_map, (nth_error_nth' _ 0 Hpl), Hb. reflexivity. }
  exact (u8arr_byte m0 _ _ _ _ FL Hn).
Qed.

(** ART_flag_place at RTB *)
Theorem rtb_flag_place : forall (B : rts RTB) (m : mem) f, ART RTB B m -> slot5_B B f ->
  RtEnvB0.RTA_SEGTOP <= flag5_B B f /\ flag5_B B f + 1 <= rt_sp0 RTB B - RtEnvBX.STACK_WIN_X
  /\ RtEnvB5.apart_shA (flag5_B B f, flag5_B B f + 1)
  /\ (forall p n, In (p, n) (rt_live RTB B) -> flag5_B B f + 1 <= p \/ p + n <= flag5_B B f)
  /\ (forall g, slot5_B B g -> flag5_B B f + 1 <= g \/ g + RtEnvBX.rta_ff_cls <= flag5_B B f).
Proof.
  intros B m0 f H SL. pose proof (meta_place_B B m0 H) as MP. pose proof (geoB B m0 H) as (_ & G0 & _).
  destruct SL as (p & Hp & ->). rewrite flag5_B_slot.
  unfold meta_B in MP. apply Forall_cons_iff in MP as [(M1 & _ & M3 & M4 & M5) _]. cbn [fst snd] in M1, M3, M4, M5.
  change (rt_sp0 RTB B) with (sp0_B B). change (rt_live RTB B) with (live_B B).
  assert (EFL : fl_base (FSB_B B) 5 = FSB_B B + 35840) by (unfold fl_base, flags_off; cbn; lia).
  unfold RtEnvB0.RTA_SEGTOP, RtEnvBX.STACK_WIN_X, RtEnvB5.apart_shA, RtEnvB5.SHTOP, RtEnvBX.rta_ff_cls. cbn [fst snd].
  split; [lia|]. split; [lia|]. split; [destruct M3 as [M3|M3]; [left| right]; lia|].
  split.
  - intros p0 n0 Hin. destruct (M4 p0 n0 Hin) as [X|X]; [left| right]; lia.
  - intros g0 Hg. destruct (M5 g0 Hg) as [X|X]; [left| right]; lia.
Qed.

(** ART_flag_set at RTB *)
Theorem rtb_flag_set : forall (B : rts RTB) (m : mem) f, ART RTB B m -> rt_frames RTB B = [(f, 5%nat)] ->
  m (wa (flag5_B B f)) = Some (Z_to_bv 8 1).
Proof.
  intros B m0 f H E. change (frames_B B = [(f, 5%nat)]) in E.
  assert (Hin : In (f, 5%nat) (frames_B B)) by (rewrite E; left; reflexivity).
  destruct (frames_B_in B m0 f 5 H Hin) as (_ & p & Hp & P5 & ->). rewrite flag5_B_slot.
  pose proof (geoB B m0 H) as (_ & G0 & G2 & G3 & _).
  unfold STACK_WIN in G2.
  apply (rw1_raw m0 _ _ (busy_flag1 B m0 p H Hp)); unfold fl_base, flags_off;
    change (32768 - 2 ^ (15 - 5)) with 31744; try change (2 ^ 64) with 18446744073709551616; lia.
Qed.

(** ART_flag_frames at RTB *)
Theorem rtb_flag_frames : forall (B : rts RTB) (m : mem) f, ART RTB B m -> slot5_B B f ->
  incl (rt_frames RTB B) [(f, 5%nat)] -> m (wa (flag5_B B f)) = Some (Z_to_bv 8 1) -> rt_frames RTB B = [(f, 5%nat)].
Proof.
  intros B m0 f H SL HI Hm. pose proof SL as (q & Hq & Ef).
  pose proof H as (_ & _ & _ & FL & _ & (OKL & OK01) & _). change (NF 5) with 512 in OKL.
  rewrite Ef, flag5_B_slot in Hm.
  assert (Hql : (Z.to_nat q < length (fss_flags (snd B)))%nat) by lia.
  unfold fs_flags in FL. destruct FL as ((_ & _ & BY) & _).
  rewrite length_map in BY. specialize (BY (Z.to_nat q) Hql).
  rewrite nth_error_map, (nth_error_nth' _ 0 Hql) in BY.
  rewrite Z2Nat.id in BY by lia. unfold mrd in BY. rewrite Hm in BY.
  change (Some (Z_to_bv 8 1) = Some (b8 (nth (Z.to_nat q) (fss_flags (snd B)) 0))) in BY.
  injection BY as BY.
  assert (Hv : nth (Z.to_nat q) (fss_flags (snd B)) 0 <> 0).
  { intro X. rewrite X in BY. vm_compute in BY. discriminate. }
  pose proof (busy_from_in (fss_flags (snd B)) 0 (Z.to_nat q) Hql Hv) as Hin. cbn [Nat.add] in Hin.
  assert (Hf : In (f, 5%nat) (frames_B B)).
  { unfold frames_B. apply in_map_iff. exists (Z.to_nat q). split; [| exact Hin].
    cbv beta. rewrite Ef, Z2Nat.id by lia. reflexivity. }
  change (frames_B B = [(f, 5%nat)]). change (incl (frames_B B) [(f, 5%nat)]) in HI.
  assert (ND : List.NoDup (frames_B B)).
  { unfold frames_B. apply Injective_map_NoDup; [| apply busy_from_nodup].
    intros x y Exy. cbv beta in Exy. injection Exy as Exy. rewrite !fa5 in Exy. lia. }
  destruct (frames_B B) as [|a [|b l]] eqn:EF.
  - destruct Hf.
  - destruct Hf as [<-|[]]. reflexivity.
  - exfalso.
    assert (Ea : a = (f, 5%nat)) by (destruct (HI a (or_introl eq_refl)) as [X|[]]; symmetry; exact X).
    assert (Eb : b = (f, 5%nat)) by (destruct (HI b (or_intror (or_introl eq_refl))) as [X|[]]; symmetry; exact X).
    subst a b. inversion ND as [|x l0 Hx _]. apply Hx. left. reflexivity.
Qed.




