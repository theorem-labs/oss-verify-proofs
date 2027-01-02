(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.RtcGlueA —                   (          s2: inflate's runtime premises at RTC are       's).  NEW.
    The inflate AX text's (g-residue's RtInflAXJK) runtime premises at RT := RTCA, at the A5 tower's instance choices
    rt_slot5 := slot5_B, rt_flag5 := flag5_B, rt_allowB := allowBA (W5D/RtbaSlotsA), rt_cstatic := client_static:
    - [ART_live_place_RTCA], from [live_place_A] (RT_B.live_place_B's script on the A half alone);
    - [AXF_RTCA] (ZA_kit.art_xfacts): positive sizes (reg_wf / sec_wf), distinct addresses (live_wf's NoDup), outside the
      shadow (live_place_A); and [AXF_RTBA], the same at RTBA;
    - [KSH_RTCA] (sha_consts), from [sha_consts_A] (RTB_sha's script on the A half);
    - [K5_RTCA]: both states sit at the run's layout LAY (lay_link), and allowBA reads the later state's ART;
    - [KCS_RTCA]: the identity at rt_cstatic := client_static.
    Every RTCA fact reads ART_C's A half (RTC_rec.ART_C_A) or the layout link; none reads RTB's `frames (fst B) = []`. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
Require stdpp.base.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.SysStep ubsan_halts.Lib.Frame
  ubsan_halts.Lib.Exec Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_release.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_freelift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.R_glue_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_flag.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTC_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA AsanOnly.ZL2W.RtM2ShA
  Asan.ZL2W.UA_run_end AsanOnly.ZL2W.RtEnvA0 AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbaSlotsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtcArA.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.

(** ** 1. A-half facts (ART_A alone) *)

(** RT_B.live_place_B's script, on ART_A *)
Lemma live_place_A : forall S m p n, ART_A S m -> In (p, n) (live S) ->
  0x5fc000 <= p /\ p + n <= l_sp0 (lay S) - 0x800000 /\ (p + n <= shad 0 \/ shad UTOP <= p).
Proof.
  intros S m p n HA H.
  destruct (live_in_grant S m p n HA H) as (b & gn & G & _ & B1 & B2 & Bn).
  pose proof (RT_facts0.rta_live_range S m p n HA H) as (_ & R2 & _).
  unfold grant_ok in G. unfold rtA_sp0, STACK_WIN in R2.
  unfold shad, SHB, UTOP, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SEGTOP_A in *.
  change (0 / 8) with 0. change (0x800000000000 / 8) with 17592186044416.
  destruct G as (G0 & _ & G2 & G3 & G4).
  split; [lia|]. split; [lia|]. lia.
Qed.

Lemma live_pos_A : forall S m p n, ART_A S m -> In (p, n) (live S) -> 0 < n.
Proof.
  intros S m p n HA Hin.
  destruct (ART_wf S m HA) as (_ & (RW & _) & (_ & _ & LV & _) & (_ & _ & _ & SF & _) & _).
  destruct (LV p n Hin) as [(c & i & Hc & Hi & _) | (s & Hs & _ & Hn & _)].
  - destruct (RW c Hc) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FA & _).
    rewrite Forall_forall in FA. pose proof (FA _ (nth_error_In _ _ Hi)) as X. cbn beta iota in X. lia.
  - rewrite Forall_forall in SF. destruct (SF s Hs) as (Hsn & _). lia.
Qed.

Lemma live_nodup_A : forall S m l1 p n l2, ART_A S m -> live S = l1 ++ (p, n) :: l2 -> ~ In p (map fst (l1 ++ l2)).
Proof.
  intros S m l1 p n l2 HA E.
  destruct (ART_wf S m HA) as (_ & _ & (_ & ND & _) & _).
  rewrite E, map_app in ND. cbn [map fst] in ND. rewrite map_app.
  (* live_wf's NoDup is stdpp's; Stdlib's NoDup_remove_2 reads List.NoDup *)
  apply stdpp.base.NoDup_ListNoDup in ND.
  exact (NoDup_remove_2 _ _ _ ND).
Qed.

Lemma live_hi_A : forall S m p n, ART_A S m -> In (p, n) (live S) ->
  p + n <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= p.
Proof.
  (* the block's grant is outside the kernel shadow ranges (grant_ok's 4th conjunct; live_place_A's shad 0 bound
     is 4 KiB too weak: K_LOW_SHADOW_lo = shad 0 - 0x1000) *)
  intros S m p n HA Hin.
  destruct (live_in_grant S m p n HA Hin) as (b & gn & G & _ & B1 & B2 & _).
  unfold grant_ok in G. destruct G as (_ & _ & _ & G3 & _). lia.
Qed.

(** RtbaSlotsA.sha_tables_RTB's script, on ART_A *)
Lemma sha_tables_A : forall S m, ART_A S m -> RtM2ShA.sha_tables m.
Proof.
  intros S m HA.
  unfold RtM2ShA.sha_tables, RtM2ShA.rta_strategy_tbl, RtM2ShA.rta_dflush_tbl, RtM2ShA.rta_iflush_tbl.
  split; [| split];
    match goal with |- acc _ _ ?a ?n => apply (RT_facts.rta_acc_static_cs S m HA (a, a + n));
      [unfold CS_ACC; solve [repeat (first [left; reflexivity | right])] | cbn; lia | cbn; lia] end.
Qed.

(** RTB_sha.ART_sha_RTB's script, on ART_A *)
Lemma sha_consts_A : forall S m, ART_A S m -> RtM2ShA.sha_consts m.
Proof.
  intros S m HA. pose proof HA as (_ & CR & _).
  destruct CR as (_ & _ & _ & _ & _ & _ & CC & _).
  destruct CC as (C1 & C2 & C3 & C4).
  unfold RtM2ShA.sha_consts. split; [| split; [| exact (sha_tables_A S m HA)]].
  - unfold UA_run_end.rta_shadow_cells. split; [exact C1| exact C2].
  - exists g_detect_stack_use_after_return. split; [exact C3|]. split; [exact C4|].
    unfold RtM2ShA.rta_img_lo, RtM2ShA.rta_img_hi, g_detect_stack_use_after_return. lia.
Qed.

(** ** 2. At RTCA *)
Section AtRTCA.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTCA := (@RTCA CE__ AR__ LAY).
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).

Lemma rtca_A : forall (B : rtsB) m, ART RTCA B m -> ART_A (fst B) m.
Proof. intros B m H. exact (ART_C_A B m (proj1 H)). Qed.

Lemma rtca_lay : forall (B : rtsB) m, ART RTCA B m -> lay (fst B) = LAY.
Proof. intros B m (_ & (E & _) & _). exact E. Qed.

Theorem ART_live_place_RTCA : forall (Σ : rts RTCA) (m : mem) p n, ART RTCA Σ m -> In (p, n) (rt_live RTCA Σ) ->
  RtEnvA0.RTA_SEGTOP <= p /\ p + n <= rt_sp0 RTCA Σ - RtEnvAX.STACK_WIN_X /\ RtEnvA5.apart_shA (p, p + n).
Proof.
  intros [S g] m p n H Hin. pose proof (rtca_A (S, g) m H) as HA. cbn [fst] in HA.
  destruct (live_place_A S m p n HA Hin) as (P1 & P2 & P3).
  unfold RtEnvA0.RTA_SEGTOP, RtEnvAX.STACK_WIN_X, RtEnvA5.apart_shA, RtEnvA5.SHTOP. cbn [fst snd].
  split; [exact P1|]. split; [exact P2| exact P3].
Qed.

Theorem AXF_RTCA : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.ZA_kit.art_xfacts RTCA.
Proof.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.ZA_kit.mkAXF.
  - intros [S g] m p n H Hin. exact (live_pos_A S m p n (rtca_A (S, g) m H) Hin).
  - intros [S g] m l1 p n l2 H E. exact (live_nodup_A S m l1 p n l2 (rtca_A (S, g) m H) E).
  - intros [S g] m p n H Hin. exact (live_hi_A S m p n (rtca_A (S, g) m H) Hin).
Qed.

Theorem AXF_RTBA : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.ZA_kit.art_xfacts RTBA.
Proof.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.ZA_kit.mkAXF.
  - intros [S g] m p n H Hin. exact (live_pos_A S m p n (proj1 (art_rtba_rtb (S, g) m H)) Hin).
  - intros [S g] m l1 p n l2 H E. exact (live_nodup_A S m l1 p n l2 (proj1 (art_rtba_rtb (S, g) m H)) E).
  - intros [S g] m p n H Hin. exact (live_hi_A S m p n (proj1 (art_rtba_rtb (S, g) m H)) Hin).
Qed.

Theorem KSH_RTCA : forall (Σ : rts RTCA) (m : mem), ART RTCA Σ m -> RtM2ShA.sha_consts m.
Proof. intros [S g] m H. exact (sha_consts_A S m (rtca_A (S, g) m H)). Qed.

Theorem KCS_RTCA : forall a, client_static a -> client_static a.
Proof. intros a H. exact H. Qed.

Theorem K5_RTCA : forall (Σ Σ' : rts RTCA) (m m' : mem),
  ART RTCA Σ m -> ART RTCA Σ' m' -> rt_frames RTCA Σ' = rt_frames RTCA Σ -> rt_sp0 RTCA Σ' = rt_sp0 RTCA Σ ->
  (forall f, slot5_B Σ f -> slot5_B Σ' f) /\ (forall f, flag5_B Σ' f = flag5_B Σ f) /\ (allowBA Σ -> allowBA Σ').
Proof.
  intros [S g] [S' g'] m m' H H' _ _.
  pose proof (rtca_lay (S, g) m H) as EL. pose proof (rtca_lay (S', g') m' H') as EL'. cbn [fst] in EL, EL'.
  split; [| split].
  - intros f (p & Hp & ->). exists p. split; [exact Hp|]. unfold FSB_B. cbn [fst]. rewrite EL, EL'. reflexivity.
  - intros f. unfold flag5_B, FSB_B. cbn [fst]. rewrite EL, EL'. reflexivity.
  - intros _. unfold allowBA. cbn [fst]. exact (allowB_of_wf S' (ART_wf S' m' (rtca_A (S', g') m' H'))).
Qed.
End AtRTCA.

(** ** 3. One byte at two memories (above the image hull, a byte read is the memory's own) *)
Local Notation psegs := RtImageA.rta_psegs.

Lemma raw_of_mrd : forall (m m' : mem) z b, 0x5fc000 <= z < 2 ^ 64 ->
  mrd psegs m (wa z) = Some b -> mrd psegs m' (wa z) = Some b ->
  m' (wa z) = m (wa z) /\ (wview psegs m (wa z) <> None -> wview psegs m' (wa z) <> None).
Proof.
  intros m m' z b Hz M M'.
  assert (NS : seg_rom psegs (wa z) = None).
  { apply RT_freelift.fn_seg_rom_off. right. rewrite wa_unsigned by lia. unfold R_cache_defs.img_hull_hi. lia. }
  unfold mrd in M, M'. rewrite NS in M, M'.
  assert (E : m' (wa z) = m (wa z)) by (destruct (m (wa z)), (m' (wa z)); congruence).
  split; [exact E|]. intros W. unfold wview in *. rewrite E. exact W.
Qed.

Lemma bytes_same : forall (m m' : mem) A bs a, bytes_at psegs m A bs -> bytes_at psegs m' A bs ->
  A <= a < A + Z.of_nat (length bs) -> 0x5fc000 <= a < 2 ^ 64 ->
  m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
Proof.
  intros m m' A bs a (_ & _ & H) (_ & _ & H') Ha Hr.
  assert (Hi : (Z.to_nat (a - A) < length bs)%nat) by lia.
  pose proof (H _ Hi) as M. pose proof (H' _ Hi) as M'.
  rewrite Z2Nat.id in M, M' by lia. replace (A + (a - A)) with a in M, M' by lia.
  destruct (nth_error bs (Z.to_nat (a - A))) as [b|] eqn:E; [| apply nth_error_None in E; lia].
  exact (raw_of_mrd m m' a b Hr M M').
Qed.

Lemma b8_01_inj : forall a b, (a = 0 \/ a = 1) -> (b = 0 \/ b = 1) -> b8 a = b8 b -> a = b.
Proof.
  intros a b Ha Hb E. destruct Ha as [-> | ->], Hb as [-> | ->]; try reflexivity;
    apply (f_equal bv_unsigned) in E; vm_compute in E; discriminate E.
Qed.

Lemma flags_read : forall (m : mem) A fl i, bytes_at psegs m A (map b8 fl) -> (i < length fl)%nat ->
  mrd psegs m (wa (A + Z.of_nat i)) = Some (b8 (nth i fl 0)).
Proof.
  intros m A fl i (_ & _ & H) Hi. rewrite (H i) by (rewrite length_map; exact Hi).
  rewrite nth_error_map, (nth_error_nth' fl 0 Hi). reflexivity.
Qed.

Lemma flags_det : forall (m : mem) A fl fl', bytes_at psegs m A (map b8 fl) -> bytes_at psegs m A (map b8 fl') ->
  length fl = length fl' -> Forall (fun z => z = 0 \/ z = 1) fl -> Forall (fun z => z = 0 \/ z = 1) fl' -> fl = fl'.
Proof.
  intros m A fl fl' H H' EL F F'. apply (nth_ext fl fl' 0 0 EL). intros i Hi.
  pose proof (flags_read m A fl i H Hi) as M. pose proof (flags_read m A fl' i H' ltac:(lia)) as M'.
  rewrite M in M'. assert (E : b8 (nth i fl 0) = b8 (nth i fl' 0)) by congruence.
  apply b8_01_inj; [| | exact E].
  - rewrite Forall_forall in F. apply F. apply nth_In. exact Hi.
  - rewrite Forall_forall in F'. apply F'. apply nth_In. lia.
Qed.

Lemma nbusy_nth1 : forall fl i, nth i fl 0 = 1 -> (1 <= nbusy fl)%nat.
Proof.
  induction fl as [|z r IH]; intros [|i] H; cbn in H |- *.
  - discriminate H.
  - discriminate H.
  - subst z. cbn. lia.
  - specialize (IH i H). destruct (Z.eqb z 0); lia.
Qed.

(** the A classes' flag arrays and their shape, per class k in {0, 2, 1} (fs_of's numbering) *)
Lemma fs_flags_of : forall S m (k : nat), ART_A S m -> (k = 0 \/ k = 2 \/ k = 1)%nat ->
  fs_flags (l_FSB (lay S)) (Z.of_nat k) m (fss_flags (fs_of S k)).
Proof.
  intros S m k HA Hk. destruct HA as (_ & _ & _ & _ & _ & _ & _ & _ & FS & _).
  destruct FS as (_ & (_ & F0 & _) & (_ & F2 & _) & (_ & F1 & _) & _).
  destruct Hk as [-> | [-> | ->]]; [exact F0 | exact F2 | exact F1].
Qed.

Lemma fs_ok_of : forall S (k : nat), fs_wf S -> (k = 0 \/ k = 2 \/ k = 1)%nat ->
  flags_ok (Z.of_nat k) (fss_flags (fs_of S k)).
Proof.
  intros S k W Hk. destruct W as ((F0 & _) & (F2 & _) & (F1 & _) & _).
  destruct Hk as [-> | [-> | ->]]; [exact F0 | exact F2 | exact F1].
Qed.

(** ** 4. The glue's KS / KC and the held-frame fact at RTCA; their RTBA forms *)
Section AtRTCA2.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.
Local Notation RTCA := (@RTCA CE__ AR__ LAY).
Local Notation RTBA := (@RtbArA.RTBA CE__ AR__ LAY).

Lemma rtca_vsh : forall (B : rtsB) m, ART RTCA B m -> l_vsh (lay (fst B)) = [].
Proof. intros B m (_ & (E & _ & _ & _ & V) & _). rewrite E. exact V. Qed.

(** KS: the shadow of the stack window and of a block live at both states is the same at both memories *)
Theorem KS_RTCA : forall (Σ Σ' : rts RTCA) (m m' : mem) x,
  ART RTCA Σ m -> ART RTCA Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  rt_frames RTCA Σ' = rt_frames RTCA Σ -> rt_sp0 RTCA Σ' = rt_sp0 RTCA Σ -> rt_vsh RTCA Σ' = rt_vsh RTCA Σ ->
  ((rt_sp0 RTCA Σ - STACK_WIN <= x < USTACK_TOP)
   \/ (exists p n, In (p, n) (rt_live RTCA Σ) /\ In (p, n) (rt_live RTCA Σ') /\ p <= x < p + n)) ->
  m' (wa (shad x)) = m (wa (shad x)) /\ (wview psegs m (wa (shad x)) <> None -> wview psegs m' (wa (shad x)) <> None).
Proof.
  intros [S g] [S' g'] m m' x H H' _ _ _ _ _ HX.
  pose proof (rtca_A (S, g) m H) as HA. pose proof (rtca_A (S', g') m' H') as HA'. cbn [fst] in HA, HA'.
  pose proof (rtca_lay (S, g) m H) as EL. pose proof (rtca_lay (S', g') m' H') as EL'. cbn [fst] in EL, EL'.
  pose proof (rtca_vsh (S, g) m H) as EV. cbn [fst] in EV.
  pose proof (RT_facts0.rta_sp0 S m HA) as (_ & SP16). pose proof (RT_facts0.rta_sp0_range S m HA) as SPR.
  unfold rtA_sp0 in SP16, SPR.
  destruct HX as [HX | (p & n & I1 & I2 & HX)].
  - (* the stack window: zeros from ACEIL up (vsh = [] at LAY) *)
    change (rt_sp0 RTCA (S, g)) with (l_sp0 (lay S)) in HX.
    destruct HA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ((_ & BA) & _) & _).
    destruct HA' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ((_ & BA') & _) & _).
    rewrite EL' in BA'. rewrite EL in BA, EV, HX, SP16, SPR.
    rewrite EV, app_nil_r in BA, BA'. unfold l_ceil in BA, BA'. rewrite EV in BA, BA'. cbn [length Z.of_nat] in BA, BA'.
    pose proof BA as (B0 & B1 & _).
    unfold R_glue_defs.zrun in B1, BA, BA'. rewrite repeat_length in B1.
    apply (bytes_same m m' _ _ _ BA BA'); rewrite ?repeat_length;
      unfold shad, SHB, l_ACEIL, STACK_WIN, USTACK_TOP, SEGTOP_A in *; rewrite ?Z2Nat.id in * by lia; lia.
  - (* a block live at both states: its shadow is ushadow n at shad p (RT_facts.rta_live_block) *)
    pose proof (RT_facts.rta_live_block S m HA p n I1) as (P8 & N0 & _ & SB & _).
    pose proof (RT_facts.rta_live_block S' m' HA' p n I2) as (_ & _ & _ & SB' & _).
    pose proof (live_place_A S m p n HA I1) as (L1 & L2 & _).
    pose proof (RT_sep.ushadow_len n N0) as UL.
    pose proof SB as (B0 & B1 & _).
    apply (bytes_same m m' (shad p) (ushadow n) (shad x) SB SB'); rewrite UL in *;
      unfold shad, SHB, R_glue_defs.ru8 in *; lia.
Qed.

(** KC: at two states whose frames are both [(f, 5)], the held frame's last word and its flag byte agree *)
Theorem KC_RTCA : forall (Σ Σ' : rts RTCA) (m m' : mem) f a,
  ART RTCA Σ m -> ART RTCA Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  rt_frames RTCA Σ = [(f, 5%nat)] -> rt_frames RTCA Σ' = rt_frames RTCA Σ ->
  (f + 2040 <= a < f + 2048 \/ a = flag5_B Σ f) ->
  m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
Proof.
  intros [S g] [S' g'] m m' f a H H' _ _ F F' Ha.
  pose proof (rtca_lay (S, g) m H) as EL. pose proof (rtca_lay (S', g') m' H') as EL'. cbn [fst] in EL, EL'.
  pose proof (proj1 H) as HC. pose proof (proj1 H') as HC'.
  change (frames_C (S, g) = [(f, 5%nat)]) in F. change (frames_C (S', g') = frames_C (S, g)) in F'. rewrite F in F'.
  assert (A0 : frames S = []) by (apply (frames_C_held_nil (S, g) m f HC); rewrite F; apply incl_refl).
  assert (A0' : frames S' = []) by (apply (frames_C_held_nil (S', g') m' f HC'); rewrite F'; apply incl_refl).
  unfold frames_C in F, F'. cbn [fst] in F, F'. rewrite A0 in F. rewrite A0' in F'. cbn [app] in F, F'.
  unfold flag5_B in Ha.
  destruct HC as (HA & _ & FL & _ & (_ & FO) & _ & BR). destruct HC' as (HA' & _ & FL' & _ & (_ & FO') & _ & BR').
  pose proof (fsb_grant S m HA) as G.
  unfold frames_B, fs5_busy_rep, FSB_B, fs_flags in *. cbn [fst snd] in *.
  rewrite EL in F, Ha, FL, BR, G. rewrite EL' in F', FL', BR'.
  destruct (busy_from (fss_flags g) 0) as [|q [|q2 r]] eqn:EQ; rewrite ?EQ in F, BR; try discriminate F.
  destruct (busy_from (fss_flags g') 0) as [|q' [|q2' r']] eqn:EQ'; rewrite ?EQ' in F', BR'; try discriminate F'.
  cbn [map] in F, F'. injection F as Ef. injection F' as Ef'.
  assert (Eq : q' = q).
  { rewrite <- Ef in Ef'. unfold frame_addr, fsz in Ef'. change (64 * 2 ^ 5) with 2048 in Ef'. lia. }
  subst q' f.
  unfold grant_ok in G. destruct G as (G0 & _ & _ & _ & G4). unfold SEGTOP_A in G4.
  destruct Ha as [Ha | Ha].
  - (* the frame's last word: the flag pointer, the same value at both *)
    apply Forall_cons_iff in BR as ((_ & _ & RC) & _). apply Forall_cons_iff in BR' as ((_ & _ & RC') & _).
    pose proof (rw_cells_bytes_at _ _ _ _ RC) as BB. pose proof (rw_cells_bytes_at _ _ _ _ RC') as BB'.
    pose proof BB as (B0 & B1 & _).
    pose proof (cells_bytes_length [C8 (Z_to_bv 64 (fl_base (l_FSB LAY) 5 + Z.of_nat q))] (conj I I)) as LC.
    cbn [cells_size csize] in LC. rewrite LC in B1.
    assert (FA : 0x5fc000 <= frame_addr (l_FSB LAY) 5 (Z.of_nat q)).
    { unfold frame_addr, fsz. change (64 * 2 ^ 5) with 2048. lia. }
    apply (bytes_same m m' _ _ a BB BB'); rewrite ?LC; lia.
  - (* the flag byte: 1 at both (busy_from_one) *)
    destruct FL as (FLb & _). destruct FL' as (FLb' & _).
    destruct (busy_from_one _ _ _ EQ FO) as (_ & Lq & N1 & _). destruct (busy_from_one _ _ _ EQ' FO') as (_ & Lq' & N1' & _).
    rewrite Nat.sub_0_r in Lq, N1, Lq', N1'.
    pose proof (flags_read m _ _ q FLb Lq) as M. pose proof (flags_read m' _ _ q FLb' Lq') as M'.
    rewrite N1 in M. rewrite N1' in M'.
    pose proof FLb as (B0 & B1 & _). rewrite length_map in B1.
    assert (Ea : a = fl_base (l_FSB LAY) 5 + Z.of_nat q).
    { rewrite Ha. f_equal. unfold frame_addr, fsz. change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880.
      lia. }
    rewrite Ea. apply (raw_of_mrd m m' _ (b8 1)); [| exact M | exact M'].
    unfold fl_base, flags_off in B1 |- *. change (32768 - 2 ^ (15 - 5)) with 31744 in B1 |- *. lia.
Qed.

(** the held-frame fact (weakening ART_fr_det, which the A frames' order defeats at RTC): a state over m whose
    frames are [(f, 5)] fixes the frames of every state over m *)
Theorem ART_fr_held_RTCA : forall (Σ Σ' : rts RTCA) (m : mem) f, ART RTCA Σ m -> ART RTCA Σ' m ->
  rt_frames RTCA Σ' = [(f, 5%nat)] -> rt_frames RTCA Σ = [(f, 5%nat)].
Proof.
  intros [S g] [S' g'] m f H H' F'.
  pose proof (rtca_lay (S, g) m H) as EL. pose proof (rtca_lay (S', g') m H') as EL'. cbn [fst] in EL, EL'.
  pose proof (proj1 H) as HC. pose proof (proj1 H') as HC'.
  change (frames_C (S', g') = [(f, 5%nat)]) in F'. change (frames_C (S, g) = [(f, 5%nat)]).
  assert (A' : frames S' = []) by (apply (frames_C_held_nil (S', g') m f HC'); rewrite F'; apply incl_refl).
  pose proof (ART_C_A _ _ HC) as HA. pose proof (ART_C_A _ _ HC') as HA'. cbn [fst] in HA, HA'.
  unfold frames_C in F' |- *. cbn [fst] in F' |- *. rewrite A' in F'. cbn [app] in F'.
  (* the class-5 halves: the same flag bytes *)
  assert (EB : frames_B (S, g) = frames_B (S', g')).
  { destruct HC as (_ & _ & FL & _ & (FO1 & FO2) & _). destruct HC' as (_ & _ & FL' & _ & (FO1' & FO2') & _).
    unfold frames_B, FSB_B, fs_flags in *. cbn [fst snd] in *. rewrite EL in FL |- *. rewrite EL' in FL' |- *.
    destruct FL as (FL & _). destruct FL' as (FL' & _).
    rewrite (flags_det m _ _ _ FL FL' ltac:(lia) FO2 FO2'). reflexivity. }
  rewrite EB, F'.
  (* the A half: S' has no A frame, so every A-class flag byte is clear, so S has no A frame either *)
  destruct (frames S) as [|[f0 k] r] eqn:EF; [reflexivity| exfalso].
  pose proof (ART_wf S m HA) as (_ & _ & _ & _ & _ & FW & _).
  pose proof (ART_wf S' m HA') as (_ & _ & _ & _ & _ & FW' & _).
  pose proof FW as (_ & _ & _ & FA & _). pose proof FW' as (_ & _ & _ & _ & _ & _ & NB' & _).
  rewrite EF in FA. apply Forall_cons_iff in FA as ((Hk & p & Hp & _ & Hfl) & _). cbn [snd] in Hk, Hp, Hfl.
  pose proof (fs_flags_of S m k HA Hk) as FS. pose proof (fs_flags_of S' m k HA' Hk) as FS'.
  pose proof (fs_ok_of S k FW Hk) as (LS & _). pose proof (fs_ok_of S' k FW' Hk) as (LS' & OS').
  rewrite EL in FS. rewrite EL' in FS'. destruct FS as (FS & _). destruct FS' as (FS' & _).
  assert (Hi : (Z.to_nat p < length (fss_flags (fs_of S k)))%nat) by lia.
  assert (Hi' : (Z.to_nat p < length (fss_flags (fs_of S' k)))%nat) by lia.
  pose proof (flags_read m _ _ _ FS Hi) as M. pose proof (flags_read m _ _ _ FS' Hi') as M'.
  rewrite Hfl in M. rewrite M in M'.
  assert (E : b8 1 = b8 (nth (Z.to_nat p) (fss_flags (fs_of S' k)) 0)) by congruence.
  assert (N1 : nth (Z.to_nat p) (fss_flags (fs_of S' k)) 0 = 1).
  { apply b8_01_inj; [| right; reflexivity | symmetry; exact E].
    rewrite Forall_forall in OS'. apply OS'. apply nth_In. exact Hi'. }
  pose proof (nbusy_nth1 _ _ N1) as NB1.
  specialize (NB' k Hk). rewrite A' in NB'. cbn in NB'. lia.
Qed.

(** the RTBA forms: an RTBA state is an RTCA state with the same frames (RtcArA.ART_BA_CA / ART_BA_frames) *)
Theorem KSH_RTBA : forall (Σ : rts RTBA) (m : mem), ART RTBA Σ m -> RtM2ShA.sha_consts m.
Proof. intros Σ m H. exact (KSH_RTCA Σ m (ART_BA_CA Σ m H)). Qed.

Theorem KS_RTBA : forall (Σ Σ' : rts RTBA) (m m' : mem) x,
  ART RTBA Σ m -> ART RTBA Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  rt_frames RTBA Σ' = rt_frames RTBA Σ -> rt_sp0 RTBA Σ' = rt_sp0 RTBA Σ -> rt_vsh RTBA Σ' = rt_vsh RTBA Σ ->
  ((rt_sp0 RTBA Σ - STACK_WIN <= x < USTACK_TOP)
   \/ (exists p n, In (p, n) (rt_live RTBA Σ) /\ In (p, n) (rt_live RTBA Σ') /\ p <= x < p + n)) ->
  m' (wa (shad x)) = m (wa (shad x)) /\ (wview psegs m (wa (shad x)) <> None -> wview psegs m' (wa (shad x)) <> None).
Proof.
  intros Σ Σ' m m' x H H' I I' EF ES EV HX.
  apply (KS_RTCA Σ Σ' m m' x (ART_BA_CA Σ m H) (ART_BA_CA Σ' m' H') I I'); [| exact ES | exact EV | exact HX].
  rewrite (ART_BA_frames Σ m H), (ART_BA_frames Σ' m' H'). exact EF.
Qed.

Theorem KC_RTBA : forall (Σ Σ' : rts RTBA) (m m' : mem) f a,
  ART RTBA Σ m -> ART RTBA Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  rt_frames RTBA Σ = [(f, 5%nat)] -> rt_frames RTBA Σ' = rt_frames RTBA Σ ->
  (f + 2040 <= a < f + 2048 \/ a = flag5_B Σ f) ->
  m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
Proof.
  intros Σ Σ' m m' f a H H' I I' F F' Ha.
  apply (KC_RTCA Σ Σ' m m' f a (ART_BA_CA Σ m H) (ART_BA_CA Σ' m' H') I I'); [| | exact Ha].
  - rewrite (ART_BA_frames Σ m H). exact F.
  - rewrite (ART_BA_frames Σ m H), (ART_BA_frames Σ' m' H'). exact F'.
Qed.

Theorem K5_RTBA : forall (Σ Σ' : rts RTBA) (m m' : mem),
  ART RTBA Σ m -> ART RTBA Σ' m' -> rt_frames RTBA Σ' = rt_frames RTBA Σ -> rt_sp0 RTBA Σ' = rt_sp0 RTBA Σ ->
  (forall f, slot5_B Σ f -> slot5_B Σ' f) /\ (forall f, flag5_B Σ' f = flag5_B Σ f) /\ (allowBA Σ -> allowBA Σ').
Proof.
  intros Σ Σ' m m' H H' EF ES.
  apply (K5_RTCA Σ Σ' m m' (ART_BA_CA Σ m H) (ART_BA_CA Σ' m' H')); [| exact ES].
  rewrite (ART_BA_frames Σ m H), (ART_BA_frames Σ' m' H'). exact EF.
Qed.

(** ART_fr_det itself holds at RTBA (no A frames; the class-5 frames are read off the flag bytes) *)
Theorem ART_fr_det_RTBA : forall (Σ Σ' : rts RTBA) (m : mem), ART RTBA Σ m -> ART RTBA Σ' m ->
  rt_frames RTBA Σ = rt_frames RTBA Σ'.
Proof.
  intros [S g] [S' g'] m H H'.
  pose proof (rtba_lay (S, g) m H) as EL. pose proof (rtba_lay (S', g') m H') as EL'. cbn [fst] in EL, EL'.
  destruct H as ((_ & _ & _ & FL & _ & (FO1 & FO2) & _ & _) & _).
  destruct H' as ((_ & _ & _ & FL' & _ & (FO1' & FO2') & _ & _) & _).
  change (frames_B (S, g) = frames_B (S', g')).
  unfold frames_B, FSB_B, fs_flags in *. cbn [fst snd] in *. rewrite EL in FL |- *. rewrite EL' in FL' |- *.
  destruct FL as (FL & _). destruct FL' as (FL' & _).
  rewrite (flags_det m _ _ _ FL FL' ltac:(lia) FO2 FO2'). reflexivity.
Qed.
End AtRTCA2.
