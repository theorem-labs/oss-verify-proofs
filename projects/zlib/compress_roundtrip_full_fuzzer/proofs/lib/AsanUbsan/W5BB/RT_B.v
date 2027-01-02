(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5bb-carry (          , class-5 contract pkg-both-p3-r3): W5BB/RT_B.v, RT-both, from              W5AB/RT_B.v md5                                  by                      (counted rules; comments below may name RT-ASan addresses) *)
(*              (                 , the bridge's class-5 runtime, note-0155): the bridge's PRODUCT runtime.
   The carried A runtime (W5A/A RT_state.rtsA, RT_rep.ART_A) keeps fake-stack state for classes 0, 2 and 1 only; the
   round trip's harness takes one class-5 frame (__asan_stack_malloc_5,        ) at its entry.  Rather than change
   the carried record (hundreds of replayed proofs build it), the bridge's runtime is a pair:
     rtsB = rtsA * fsst      the second part is the class-5 hint and flags, read at FSB + 40 and fl_base FSB 5.
   ART_B (S, g) m holds when the A runtime holds at S, NO A-world fake frame is busy (the bridge's env points sit
   between calls: zlib's own class 0 / 1 / 2 frames are released by then), and the class-5 cells hold g exactly.
   Then rt_frames and rt_ff5 are functions of memory (ART_fs_det), and RtEnvAXFs' runtime abstractions read:
     rt_frames (S, g) = the busy class-5 frames (in slot order),   rt_ff5 (S, g) = the next class-5 slot,
     rt_slot5 (S, g) f = f is a class-5 slot of the fake stack,      rt_meta (S, g) = the flag bytes and the hint.
   Definitions only in this file; the routine walks are R_fs5 / R_fs5f, the runtime-level lemmas come next.
   r2 (            ,                  , g-residue's form (a) for asan r13 rt_allowB): fsm_postB and fsfree_postB end
   with fst B' = fst B (the A part of the state is kept by the class-5 runs). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.SysStep ubsan_halts.Lib.Frame
  ubsan_halts.Lib.Exec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_fs_ok.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_tlsgetaddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_sep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_trans.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_release.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_stackmalloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.R_fs5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BB.R_fs5f.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation asegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition rtsB : Type := (rtsA * fsst)%type.

Definition FSB_B (B : rtsB) : Z := l_FSB (lay (fst B)).

(** the busy class-5 slots, in slot order *)
Fixpoint busy_from (fl : list Z) (p : nat) : list nat :=
  match fl with
  | [] => []
  | z :: r => if Z.eqb z 0 then busy_from r (S p) else p :: busy_from r (S p)
  end.

Definition frames_B (B : rtsB) : list (Z * nat) :=
  map (fun p => (frame_addr (FSB_B B) 5 (Z.of_nat p), 5%nat)) (busy_from (fss_flags (snd B)) 0).

(** the slot __asan_stack_malloc_5 hands out next: the first clear flag from the hint (R_fs5's scan) *)
Definition ff5_B (B : rtsB) : Z :=
  let g := snd B in
  match scan_from (fss_flags g) 512 (fss_hint g) 512 with
  | Some j => frame_addr (FSB_B B) 5 ((fss_hint g + Z.of_nat j) mod 512)
  | None => frame_addr (FSB_B B) 5 0
  end.

Definition slot5_B (B : rtsB) (f : Z) : Prop := exists p, 0 <= p < 512 /\ f = frame_addr (FSB_B B) 5 p.

(** the runtime's own class-5 metadata: the 512 flag bytes and the hint word *)
Definition meta_B (B : rtsB) : list (Z * Z) :=
  [(fl_base (FSB_B B) 5, fl_base (FSB_B B) 5 + 512); (FSB_B B + 40, FSB_B B + 48)].

(** a busy class-5 frame's runtime words: the flag pointer at its last 8 bytes (as fs_busy for classes 0-2) *)
Definition fs5_busy_rep (B : rtsB) (m : mem) : Prop :=
  Forall (fun p => wr_at asegs m (frame_addr (FSB_B B) 5 (Z.of_nat p)) 2048
                   /\ wr_at asegs m (shad (frame_addr (FSB_B B) 5 (Z.of_nat p))) 256
                   /\ rw_cells asegs m (frame_addr (FSB_B B) 5 (Z.of_nat p) + 2040)
                        [C8 (Z_to_bv 64 (fl_base (FSB_B B) 5 + Z.of_nat p))]) (busy_from (fss_flags (snd B)) 0).

Definition ART_B (B : rtsB) (m : mem) : Prop :=
  ART_A (fst B) m /\ frames (fst B) = []
  /\ fs_hintv (FSB_B B) 5 m (fss_hint (snd B)) /\ fs_flags (FSB_B B) 5 m (fss_flags (snd B))
  /\ fs_free_frames (FSB_B B) 5 m (fss_flags (snd B))
  /\ flags_ok 5 (fss_flags (snd B)) /\ 0 <= fss_hint (snd B) < 2 ^ 64
  /\ fs5_busy_rep B m.

Definition live_B (B : rtsB) : list (Z * Z) := live (fst B).
Definition sp0_B (B : rtsB) : Z := l_sp0 (lay (fst B)).
Definition ceil_B (B : rtsB) : Z := l_ceil (lay (fst B)).

(** ** memory determines the class-5 state *)

Lemma bytes_at_eqB : forall (m : mem) a (l1 l2 : list byte),
  bytes_at asegs m a l1 -> bytes_at asegs m a l2 -> length l1 = length l2 -> l1 = l2.
Proof.
  intros m a l1 l2 (_ & _ & H1) (_ & _ & H2) HL. apply nth_error_ext. intros i.
  destruct (Nat.lt_ge_cases i (length l1)) as [Hi|Hi].
  - rewrite <- (H1 i Hi). apply H2. lia.
  - rewrite (proj2 (nth_error_None l1 i)) by lia. rewrite (proj2 (nth_error_None l2 i)) by lia. reflexivity.
Qed.

Lemma c8_det : forall (m : mem) a (v v' : word), rw_cells asegs m a [C8 v] -> rw_cells asegs m a [C8 v'] -> v = v'.
Proof.
  intros m a v v' H1 H2. apply rw_cells_bytes_at in H1, H2. cbn [cells_bytes cbytes] in H1, H2.
  rewrite app_nil_r in H1, H2.
  pose proof (bytes_at_eqB m a _ _ H1 H2 ltac:(rewrite !length_le8; reflexivity)) as E.
  rewrite <- (le_bytes_to_word_le8 v), <- (le_bytes_to_word_le8 v'), E. reflexivity.
Qed.

Lemma z64_det : forall x y, 0 <= x < 2 ^ 64 -> 0 <= y < 2 ^ 64 -> Z_to_bv 64 x = Z_to_bv 64 y -> x = y.
Proof.
  intros x y Hx Hy E. apply (f_equal bv_unsigned) in E.
  rewrite !Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E. cbn [Z.of_N] in E.
  rewrite !Z.mod_small in E by lia. exact E.
Qed.

Lemma b8_01_inj : forall fl fl', Forall (fun z => z = 0 \/ z = 1) fl -> Forall (fun z => z = 0 \/ z = 1) fl' ->
  map b8 fl = map b8 fl' -> fl = fl'.
Proof.
  induction fl as [|x r IH]; intros [|y r'] H H' E; cbn [map] in E; try discriminate; [reflexivity|].
  inversion E as [[E1 E2]]. apply Forall_cons_iff in H as [Hx H]. apply Forall_cons_iff in H' as [Hy H'].
  f_equal; [| exact (IH r' H H' E2)].
  destruct Hx as [->| ->], Hy as [->| ->]; try reflexivity; vm_compute in E1; discriminate.
Qed.

Lemma ART_B_FSB : forall B m, ART_B B m ->
  rw_cells asegs m tpA [C8 (Z_to_bv 64 (FSB_B B))] /\ 0 <= FSB_B B < 2 ^ 64.
Proof.
  intros [S g] m (HA & _). unfold FSB_B; cbn [fst].
  destruct HA as (WF & _ & _ & _ & _ & _ & _ & _ & FS & _).
  destruct FS as (_ & _ & _ & _ & TLS & _).
  split; [exact TLS|].
  destruct WF as (LO & _).
  assert (G : grant_ok (lay S) (l_FSB (lay S)) 0xb09000) by (unfold layout_ok in LO; tauto).
  assert (W : l_sp0 (lay S) <= sp_window_hi) by (unfold layout_ok in LO; tauto).
  clear LO.
  unfold grant_ok, l_ACEIL in G. unfold sp_window_hi, STACK_WIN in *.
  change (2 ^ 64) with 18446744073709551616. lia.
Qed.

(** RtEnvAXFs' ART_fs_det at the product: the class-5 state is read from memory *)
Lemma ART_fs_det_B : forall B B' m, ART_B B m -> ART_B B' m -> frames_B B = frames_B B' /\ ff5_B B = ff5_B B'.
Proof.
  intros B B' m H H'.
  destruct (ART_B_FSB B m H) as [T1 R1]. destruct (ART_B_FSB B' m H') as [T2 R2].
  assert (EF : FSB_B B = FSB_B B') by (apply z64_det; [exact R1 | exact R2 | exact (c8_det m tpA _ _ T1 T2)]).
  destruct H as (_ & _ & HI & FL & _ & OK & HB & _). destruct H' as (_ & _ & HI' & FL' & _ & OK' & HB' & _).
  rewrite <- EF in HI', FL'.
  assert (EH : fss_hint (snd B) = fss_hint (snd B'))
    by (apply z64_det; [exact HB | exact HB' | exact (c8_det m _ _ _ HI HI')]).
  assert (EL : fss_flags (snd B) = fss_flags (snd B')).
  { destruct OK as (L1 & O1). destruct OK' as (L2 & O2). apply b8_01_inj; [exact O1 | exact O2 |].
    destruct FL as (B1 & _). destruct FL' as (B2 & _). apply (bytes_at_eqB m _ _ _ B1 B2).
    rewrite !length_map. lia. }
  unfold frames_B, ff5_B. rewrite EF, EH, EL. split; reflexivity.
Qed.

(** ** bv12: the class-5 flags and hint across __asan_stack_malloc_5 *)

Lemma busy_from_nil : forall fl p, busy_from fl p = [] -> Forall (fun z => z = 0) fl.
Proof.
  induction fl as [|z r IH]; intros p H; [constructor|]. cbn [busy_from] in H.
  destruct (Z.eqb z 0) eqn:E; [| discriminate]. apply Z.eqb_eq in E.
  constructor; [exact E| exact (IH _ H)].
Qed.

Lemma busy_from_zeros : forall fl p, Forall (fun z => z = 0) fl -> busy_from fl p = [].
Proof.
  induction fl as [|z r IH]; intros p H; [reflexivity|]. apply Forall_cons_iff in H as [-> H].
  cbn [busy_from Z.eqb]. apply IH, H.
Qed.

Lemma busy_from_upd0 : forall fl p i, Forall (fun z => z = 0) fl -> (i < length fl)%nat ->
  busy_from (upd fl i 1) p = [(p + i)%nat].
Proof.
  induction fl as [|z r IH]; intros p i HZ Hi; cbn [length] in Hi; [lia|].
  apply Forall_cons_iff in HZ as [-> HZ].
  destruct i as [|i]; cbn [upd busy_from Z.eqb].
  - rewrite (busy_from_zeros r (S p) HZ), Nat.add_0_r. reflexivity.
  - rewrite (IH (S p) i HZ ltac:(lia)). f_equal. lia.
Qed.

Lemma nbusy_zeros : forall fl, Forall (fun z => z = 0) fl -> nbusy fl = 0%nat.
Proof.
  induction fl as [|z r IH]; intros H; [reflexivity|]. apply Forall_cons_iff in H as [-> H].
  cbn [nbusy Z.eqb Nat.add]. apply IH, H.
Qed.

Lemma Forall01_upd1 : forall (fl : list Z) i, Forall (fun z => z = 0 \/ z = 1) fl ->
  Forall (fun z => z = 0 \/ z = 1) (upd fl i 1).
Proof.
  induction fl as [|z r IH]; intros i H; [destruct i; apply Forall_nil|].
  apply Forall_cons_iff in H as [Hz H].
  destruct i as [|i]; cbn [upd].
  - apply Forall_cons; [right; reflexivity| exact H].
  - apply Forall_cons; [exact Hz| apply IH; exact H].
Qed.

Lemma flags_ok_upd1 : forall c fl i, flags_ok c fl -> flags_ok c (upd fl i 1).
Proof.
  intros c fl i [L F]. split; [rewrite upd_length; exact L| exact (Forall01_upd1 fl i F)].
Qed.

Lemma z2bv_mod64 : forall x, Z_to_bv 64 (x mod 2 ^ 64) = Z_to_bv 64 x.
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N]. apply Zmod_mod.
Qed.

(** the routine's true writes, as explicit intervals *)
Lemma W5t_eq : forall FSB pos usp, FSB mod 4096 = 0 -> 0 <= pos ->
  sm_W5t FSB pos usp =
  [(FSB + 40, FSB + 48); (FSB + 35840 + pos, FSB + 35840 + pos + 1);
   (FSB + 0x509000 + pos * 2048 + 24, FSB + 0x509000 + pos * 2048 + 32);
   (FSB + 0x509000 + pos * 2048 + 2040, FSB + 0x509000 + pos * 2048 + 2048);
   (SHB + FSB / 8 + 0xa1200 + pos * 256, SHB + FSB / 8 + 0xa1200 + pos * 256 + 256);
   (usp - 208, usp)].
Proof.
  intros FSB pos usp HF Hp. unfold sm_W5t. rewrite shad_frame by lia.
  unfold frame_addr, fsz, fl_base, flags_off.
  change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880. change (5 * 2 ^ 17) with 655360.
  change (2048 / 8) with 256. change (32768 - 2 ^ (15 - 5)) with 31744.
  repeat (f_equal; try lia).
Qed.

(** classes 0 / 2 / 1 (the A runtime's own): their frames and frame shadows as explicit sums *)
Lemma frame_cls_eq : forall FSB p, frame_addr FSB 0 p = FSB + 36864 + p * 64 /\
  frame_addr FSB 2 p = FSB + 36864 + 2097152 + p * 256 /\ frame_addr FSB 1 p = FSB + 36864 + 1048576 + p * 128.
Proof.
  intros FSB p. unfold frame_addr, fsz.
  change (2 ^ 20) with 1048576. change (2 ^ 0) with 1. change (2 ^ 2) with 4. change (2 ^ 1) with 2.
  repeat split; lia.
Qed.

Lemma shad_cls_eq : forall FSB p, FSB mod 4096 = 0 -> 0 <= p ->
  shad (frame_addr FSB 0 p) = SHB + FSB / 8 + 4608 + p * 8 /\
  shad (frame_addr FSB 2 p) = SHB + FSB / 8 + 4608 + 262144 + p * 32 /\
  shad (frame_addr FSB 1 p) = SHB + FSB / 8 + 4608 + 131072 + p * 16.
Proof.
  intros FSB p HF Hp. rewrite !shad_frame by lia. unfold fsz.
  change (2 ^ 17) with 131072. change (2 ^ 0) with 1. change (2 ^ 2) with 4. change (2 ^ 1) with 2.
  change (64 * 1 / 8) with 8. change (64 * 4 / 8) with 32. change (64 * 2 / 8) with 16.
  repeat split; lia.
Qed.

Local Ltac w5d := cbn [disjoint_from]; repeat split; lia.
Local Ltac csz := repeat match goal with
  | |- context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v
  end.

(** the post the bridge proves for __asan_stack_malloc_5 at the product runtime: RtEnvAXFs' rta_fsm_run in the
    bridge's own terms (TP_AX = tpA, rta_fsm_pc = sm5_entry, rta_ff_cls = 2048, fsstk = 208, z8 = Z_to_bv 8 0) *)
Definition W5t_target (B : rtsB) (usp : Z) : list (Z * Z) :=
  [(ff5_B B + 24, ff5_B B + 32); (ff5_B B + 2040, ff5_B B + 2048);
   (shad (ff5_B B), shad (ff5_B B) + 2048 / 8); (usp - 208, usp)] ++ meta_B B.

Definition fsm_postB (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (B : rtsB) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem) (B' : rtsB),
    ms' = MS (mkR ra sp gp (Z_to_bv 64 tpA) t0' t1' t2' s0 s1 (Z_to_bv 64 (ff5_B B)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4
                  s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch (W5t_target B (bv_unsigned sp)) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ ART_B B' m' /\ frames_B B' = [(ff5_B B, 5%nat)] /\ live_B B' = live_B B /\ sp0_B B' = sp0_B B
    /\ ceil_B B' = ceil_B B /\ (forall f, slot5_B B f -> slot5_B B' f) /\ ff5_B B mod 32 = 0
    /\ (exists jf : list byte, rw_cells asegs m' (ff5_B B) [CB 1408 jf])
    /\ (exists jsh : list byte, rw_cells asegs m' (shad (ff5_B B)) [CB 176 jsh])
    /\ bytes_at asegs m' (shad (ff5_B B)) (repeat z8 256)
    /\ fst B' = fst B.

Lemma B_fsm_run : forall (ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (B : rtsB) (L : Z),
  ART_B B m -> mem_inv asegs m -> frames_B B = [] ->
  sp0_B B - STACK_WIN <= L -> L <= bv_unsigned sp - 208 -> bv_unsigned sp <= 2 ^ 47 ->
  stk asegs m L (bv_unsigned sp) ->
  evt asegs (fsm_postB ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc B m)
    (MS (mkR ra sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 sm5_entry) fc None m (seg_rom asegs)).
Proof.
  intros ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m [S g] L
    HB MI FR0 WIN LOB SPH ST.
  pose proof HB as (HA & FRS & HI & FL & FF & OK & HH & _).
  unfold FSB_B in HI, FL, FF. cbn [fst snd] in HA, FRS, HI, FL, FF, OK, HH.
  unfold sp0_B in WIN. cbn [fst] in WIN.
  assert (Z0 : Forall (fun z => z = 0) (fss_flags g)).
  { unfold frames_B in FR0. cbn [snd] in FR0. apply map_eq_nil in FR0. exact (busy_from_nil _ _ FR0). }
  assert (WIN' : rtA_sp0 S - STACK_WIN <= L) by (unfold rtA_sp0; exact WIN).
  destruct (sm_pre S m 0 L HA ltac:(left; reflexivity) WIN') as
    (FC & _ & _ & _ & _ & _ & _ & TLS & (dtvbeg & DB & TGA) & TC & (tb & te & TT) & M2S & FSOK & HLO & FSL
     & D0 & DL & X0 & XL & T0 & TL).
  destruct (sm_pre S m 2 L HA ltac:(right; left; reflexivity) WIN') as (_ & _ & _ & (OK2 & _) & _).
  destruct (sm_pre S m 1 L HA ltac:(right; right; reflexivity) WIN') as (_ & _ & _ & (OK1 & _) & _).
  destruct (sm_pre S m 0 L HA ltac:(left; reflexivity) WIN') as (_ & _ & _ & (OK0 & _) & _).
  change (Z.of_nat (length (fss_flags (fs0 S))) = 16384) in OK0.
  change (Z.of_nat (length (fss_flags (fs2 S))) = 4096) in OK2.
  change (Z.of_nat (length (fss_flags (fs4 S))) = 8192) in OK1.
  unfold STACK_WIN in WIN.
  assert (NB : (nbusy (fss_flags g) < 512)%nat) by (rewrite (nbusy_zeros _ Z0); lia).
  assert (HLEN : length (fss_flags g) = 512%nat).
  { destruct OK as (L5 & _). change (NF 5) with 512 in L5. lia. }
  eapply evt_mono.
  { apply (stack_malloc_5_spec ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
             (l_FSB (lay S)) (fss_hint g) (fss_flags g) (l_DTV (lay S)) dtvbeg (l_TCX (lay S)) (l_T (lay S)) L tb te
             FC HI FL OK NB HH FF TLS TGA TC TT M2S FSOK HLO FSL D0 DL DB X0 XL T0 TL ST LOB SPH MI). }
  intros ms' (j & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & junk1 & junk2
              & -> & MU & WM & MI' & ST' & Hj & SC & Hfree & HI' & FC' & FL' & FRm & SHm & FF').
  set (pos := (fss_hint g + Z.of_nat j) mod 512) in *.
  assert (Hpos : 0 <= pos < 512) by (apply Z.mod_pos_bound; lia).
  assert (EFF : ff5_B (S, g) = frame_addr (l_FSB (lay S)) 5 pos).
  { unfold ff5_B, FSB_B. cbn [fst snd]. rewrite SC. reflexivity. }
  clearbody pos.
  pose proof FSOK as (FS1 & FS0 & FS2 & FS3). unfold kHighShadowEnd, kFakeStackSize in *.
  assert (EA : frame_addr (l_FSB (lay S)) 5 pos = l_FSB (lay S) + 0x509000 + pos * 2048).
  { unfold frame_addr, fsz. change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880. lia. }
  assert (ESH : shad (frame_addr (l_FSB (lay S)) 5 pos) = SHB + l_FSB (lay S) / 8 + 0xa1200 + pos * 256).
  { rewrite shad_frame by lia. unfold fsz. change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 17) with 655360.
    change (2048 / 8) with 256. lia. }
  assert (EFL : fl_base (l_FSB (lay S)) 5 = l_FSB (lay S) + 35840) by (unfold fl_base, flags_off; cbn; lia).
  rewrite (W5t_eq (l_FSB (lay S)) pos (bv_unsigned sp) FS3 ltac:(lia)) in MU.
  assert (SH0 : shad (l_FSB (lay S)) = SHB + l_FSB (lay S) / 8) by (unfold shad; lia).
  assert (SH1 : shad (l_FSB (lay S) + 0xb09000) = SHB + l_FSB (lay S) / 8 + (symaddr
    (Symbols.AsanUbsan.s__ZN11__sanitizerL9useCountsE + 0x51c0))) by (rewrite shad_fsb_end; lia).
  assert (EF8 : l_FSB (lay S) = 8 * (l_FSB (lay S) / 8)) by (clear - FS3; Z.div_mod_to_equations; lia).
  set (F8 := l_FSB (lay S) / 8) in *.
  assert (EQ8 : l_FSB (lay S) / 8 = F8) by reflexivity.
  clearbody F8.
  pose proof (ART_wf S m HA) as WFS. pose proof WFS as (LO & _).
  assert (GT : grant_ok (lay S) (l_T (lay S)) 4096) by (unfold layout_ok in LO; tauto).
  assert (GD : grant_ok (lay S) (l_DTV (lay S)) 4096) by (unfold layout_ok in LO; tauto).
  assert (ATF : apart (l_T (lay S)) 4096 (l_FSB (lay S)) 0xb09000) by (unfold layout_ok in LO; tauto).
  assert (ADF : apart (l_DTV (lay S)) 4096 (l_FSB (lay S)) 0xb09000).
  { pose proof (geo_apart S m HA 4 5 _ _ ltac:(lia) eq_refl eq_refl) as X. exact X. }
  unfold grant_ok, apart, l_ACEIL, STACK_WIN, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SEGTOP_A in GT, GD, ATF, ADF.
  unfold SHB in *. change (2 ^ 47) with 140737488355328 in FS2, SPH.
  (* ART_A survives the routine's writes *)
  assert (HA' : ART_A S m').
  { assert (BF : ART_but_fs S m').
    { eapply ART_transport_but_fs; [exact HA | | exact WM |].
      2: { exact (art_avoid_but_fs_app _ _ S (fsb_avoid S m HA)
                    (art_avoid_but_fs_app _ _ S (fshad_avoid S m HA) (stack_avoid S m HA))). }
      refine (munch_weaken _ _ m m' _ MU).
      intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (N1 & N2 & N3 & _).
      rewrite SH0, SH1 in N2. unfold l_ACEIL, STACK_WIN, USTACK_TOP in N3. unfold SHB in N2.
      repeat split; lia. }
    assert (FS' : fs_rep S m').
    { apply (fs_rep_transport _ S m m' (ART_fs S m HA) MU WM).
      unfold fs_avoid, fs_cls_avoid. cbv zeta. rewrite FRS. unfold fl_base.
      change (flags_off 0) with 0. change (flags_off 2) with 24576. change (flags_off 1) with 16384.
      rewrite OK0, OK1, OK2.
      split; [w5d|].
      split.
      { split; [w5d|]. split; [w5d|].
        intros p Hp _. change (NF 0) with 16384 in Hp.
        destruct (frame_cls_eq (l_FSB (lay S)) p) as (E0 & _ & _).
        destruct (shad_cls_eq (l_FSB (lay S)) p FS3 ltac:(lia)) as (S0 & _ & _).
        rewrite S0, E0, fsz_0, EQ8. unfold SHB. change (64 / 8) with 8. split; w5d. }
      split.
      { split; [w5d|]. split; [w5d|].
        intros p Hp _. change (NF 2) with 4096 in Hp.
        destruct (frame_cls_eq (l_FSB (lay S)) p) as (_ & E2 & _).
        destruct (shad_cls_eq (l_FSB (lay S)) p FS3 ltac:(lia)) as (_ & S2 & _).
        rewrite S2, E2, fsz_2, EQ8. unfold SHB. change (256 / 8) with 32. split; w5d. }
      split.
      { split; [w5d|]. split; [w5d|].
        intros p Hp _. change (NF 1) with 8192 in Hp.
        destruct (frame_cls_eq (l_FSB (lay S)) p) as (_ & _ & E1).
        destruct (shad_cls_eq (l_FSB (lay S)) p FS3 ltac:(lia)) as (_ & _ & S1).
        rewrite S1, E1, fsz_4, EQ8. unfold SHB. change (128 / 8) with 16. split; w5d. }
      split.
      { unfold dsjl, fs_lits.
        unfold tpA, g_real_tls_get_addr, g_dtv_ptr, g_dtv1, g_got_common_flags, g_intercept_tls_get_addr,
          g_got_verbosity, g_current_verbosity, g_tls_index, g_got_dtls_off, g_tls_dtls.
        repeat (apply Forall_cons; [cbn [fst snd]; w5d|]). apply Forall_nil. }
      split; [w5d|]. split; [w5d|]. apply Forall_nil. }
    exact (ART_of_but_fs S m' WFS BF FS'). }
  unfold fsm_postB. cbv beta. rewrite EFF.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m',
    (S, mkFs ((fss_hint g + Z.of_nat j + 1) mod 2 ^ 64) (upd (fss_flags g) (Z.to_nat pos) 1)).
  split; [reflexivity|].
  split.
  { (* the target footprint *)
    refine (munch_weaken _ _ m m' _ MU).
    intros x Hx. unfold W5t_target, meta_B, FSB_B in Hx. rewrite EFF in Hx. cbn [fst snd app outside] in Hx |- *.
    rewrite ESH, EA, EFL in Hx. change (2048 / 8) with 256 in Hx.
    destruct Hx as (N1 & N2 & N3 & N4 & N5 & N6 & _).
    repeat split; lia. }
  split; [exact WM|]. split; [exact MI'|].
  split.
  { unfold ART_B, FSB_B, fs5_busy_rep. cbn [fst snd fss_hint fss_flags].
    split; [exact HA'|]. split; [exact FRS|].
    split; [unfold fs_hintv in *; rewrite z2bv_mod64; exact HI'|].
    split; [exact FL'|]. split; [exact FF'|]. split; [exact (flags_ok_upd1 _ _ _ OK)|].
    split; [apply Z.mod_pos_bound; reflexivity|].
    rewrite (busy_from_upd0 (fss_flags g) 0 (Z.to_nat pos) Z0 ltac:(lia)). constructor; [|constructor]. cbv beta.
    rewrite Nat.add_0_l, Z2Nat.id by lia.
    split; [apply (rw_cells_wrat m' _ _ 2048 FRm); cbn; lia|].
    split; [apply (rw_cells_wrat m' _ _ 256 SHm); cbn; lia|].
    replace (frame_addr (l_FSB (lay S)) 5 pos + 2040) with (frame_addr (l_FSB (lay S)) 5 pos + 2048 - 8) by lia.
    exact (rw_cells_last m' _ 24 junk1 sp 2008 junk2 _ 2048 eq_refl FRm). }
  split.
  { unfold frames_B, FSB_B. cbn [fst snd fss_flags]. rewrite (busy_from_upd0 (fss_flags g) 0 (Z.to_nat pos) Z0 ltac:(lia)). cbn [map].
    rewrite Nat.add_0_l, Z2Nat.id by lia. reflexivity. }
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [intros f Hf; exact Hf|].
  split; [rewrite EA; clear - FS3; Z.div_mod_to_equations; lia|].
  split.
  { assert (W1 : wr_at asegs m' (frame_addr (l_FSB (lay S)) 5 pos) 1408)
      by (apply (rw_cells_wrat m' _ _ 1408 FRm); cbn; lia).
    pose proof (wr_at_stk m' _ _ W1 ltac:(lia)) as St.
    destruct (stk_bytes asegs m' _ _ St ltac:(lia)) as (bs & Hl & Hbs).
    exists bs. split; [split|].
    - cbn [cells_wf cell_wf]. split; [| exact I]. rewrite Hl.
      replace (frame_addr (l_FSB (lay S)) 5 pos + 1408 - frame_addr (l_FSB (lay S)) 5 pos) with 1408 by lia. reflexivity.
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hbs.
    - cbn [cells_size csize]. exact W1. }
  split.
  { assert (W1 : wr_at asegs m' (shad (frame_addr (l_FSB (lay S)) 5 pos)) 176)
      by (apply (rw_cells_wrat m' _ _ 176 SHm); cbn; lia).
    pose proof (wr_at_stk m' _ _ W1 ltac:(lia)) as St.
    destruct (stk_bytes asegs m' _ _ St ltac:(lia)) as (bs & Hl & Hbs).
    exists bs. split; [split|].
    - cbn [cells_wf cell_wf]. split; [| exact I]. rewrite Hl.
      replace (shad (frame_addr (l_FSB (lay S)) 5 pos) + 176 - shad (frame_addr (l_FSB (lay S)) 5 pos)) with 176 by lia.
      reflexivity.
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hbs.
    - cbn [cells_size csize]. exact W1. }
  split; [exact (rw_cells_bytes_at _ _ _ _ SHm)| reflexivity].
Qed.

(** ** bv12: __asan_stack_free_5 on the busy slot, at the product runtime *)

Lemma busy_from_one : forall fl k q, busy_from fl k = [q] -> Forall (fun z => z = 0 \/ z = 1) fl ->
  (k <= q)%nat /\ (q - k < length fl)%nat /\ nth (q - k) fl 0 = 1 /\ Forall (fun z => z = 0) (upd fl (q - k) 0).
Proof.
  induction fl as [|z r IH]; intros k q H F; [discriminate|].
  apply Forall_cons_iff in F as [Fz F]. cbn [busy_from] in H.
  destruct (Z.eqb z 0) eqn:E.
  - apply Z.eqb_eq in E. subst z. destruct (IH (S k) q H F) as (K1 & K2 & K3 & K4).
    replace (q - k)%nat with (S (q - S k)) by lia. cbn [length nth upd].
    split; [lia|]. split; [lia|]. split; [exact K3|]. constructor; [reflexivity| exact K4].
  - apply Z.eqb_neq in E. destruct Fz as [Fz|Fz]; [contradiction|]. subst z.
    injection H as <- H. pose proof (busy_from_nil _ _ H) as Z0.
    rewrite Nat.sub_diag. cbn [length nth upd]. split; [lia|]. split; [lia|]. split; [reflexivity|].
    constructor; [reflexivity| exact Z0].
Qed.

Lemma Forall01_upd0 : forall (fl : list Z) i, Forall (fun z => z = 0 \/ z = 1) fl ->
  Forall (fun z => z = 0 \/ z = 1) (upd fl i 0).
Proof.
  induction fl as [|z r IH]; intros i H; [destruct i; apply Forall_nil|].
  apply Forall_cons_iff in H as [Hz H].
  destruct i as [|i]; cbn [upd].
  - apply Forall_cons; [left; reflexivity| exact H].
  - apply Forall_cons; [exact Hz| apply IH; exact H].
Qed.

Lemma nth_error_upd_ne : forall {X} (l : list X) j x i, i <> j -> nth_error (upd l j x) i = nth_error l i.
Proof.
  induction l as [|y r IH]; intros [|j] x [|i] H; cbn [upd nth_error]; try reflexivity; try lia.
  apply IH. lia.
Qed.

Lemma nth_error_upd_eq : forall {X} (l : list X) j x, (j < length l)%nat -> nth_error (upd l j x) j = Some x.
Proof.
  induction l as [|y r IH]; intros [|j] x H; cbn [upd nth_error length] in *; try lia; try reflexivity.
  apply IH. lia.
Qed.

(** one byte of a u8 array rewritten, under a footprint that is that byte plus intervals apart from the array *)
Lemma u8arr_set_byte_W : forall W (m m' : mem) A bs j b, u8arr asegs m A bs -> (j < length bs)%nat ->
  munch ((A + Z.of_nat j, A + Z.of_nat j + 1) :: W) m m' -> wmono asegs m m' ->
  disjoint_from W A (Z.of_nat (length bs)) -> rw_cells asegs m' (A + Z.of_nat j) [C1 b] ->
  u8arr asegs m' A (upd bs j b).
Proof.
  intros W m m' A bs j b [(Ha & Hl & Hb) Hw] Hj MU WM D [[_ (_ & _ & Hb1)] _].
  split.
  - split; [exact Ha|]. split; [rewrite upd_length; exact Hl|].
    intros i Hi. rewrite upd_length in Hi.
    destruct (Nat.eq_dec i j) as [->|Hne].
    + rewrite nth_error_upd_eq by exact Hj. specialize (Hb1 0%nat ltac:(cbn; lia)). cbn in Hb1.
      rewrite Z.add_0_r in Hb1. exact Hb1.
    + rewrite nth_error_upd_ne by exact Hne. unfold mrd. rewrite MU.
      * apply Hb. exact Hi.
      * cbn [outside]. rewrite wa_unsigned by lia. split; [lia|].
        apply (disjoint_outside _ _ _ _ D). lia.
  - rewrite upd_length. exact (wr_at_wmono m m' _ _ Hw WM).
Qed.

Definition fsfree_postB (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (B : rtsB) (FF : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem) (B' : rtsB),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch ([(shad FF, shad FF + 2048 / 8); (bv_unsigned sp - 208, bv_unsigned sp)] ++ meta_B B) m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ ART_B B' m' /\ frames_B B' = [] /\ live_B B' = live_B B /\ sp0_B B' = sp0_B B
    /\ ceil_B B' = ceil_B B /\ (forall f, slot5_B B f -> slot5_B B' f)
    /\ bytes_at asegs m' (shad FF) (repeat (Z_to_bv 8 245) 256)
    /\ fst B' = fst B.

Lemma B_fsfree_run : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (B : rtsB) (L FF : Z),
  ART_B B m -> mem_inv asegs m -> frames_B B = [(FF, 5%nat)] ->
  sp0_B B - STACK_WIN <= L -> L <= bv_unsigned sp - 208 -> bv_unsigned sp <= 2 ^ 47 ->
  stk asegs m L (bv_unsigned sp) ->
  evt asegs (fsfree_postB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc B FF m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 FF) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 sf5_entry) fc None m (seg_rom asegs)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m [S g] L FF
    HB MI FR1 WIN LOB SPH ST.
  pose proof HB as (HA & FRS & HI & FL & FF0 & OK & HH & BR).
  unfold FSB_B in HI, FL, FF0. cbn [fst snd] in HA, FRS, HI, FL, FF0, OK, HH.
  unfold sp0_B in WIN. cbn [fst] in WIN.
  unfold frames_B in FR1. cbn [snd] in FR1.
  destruct (busy_from (fss_flags g) 0) as [|p [|p' r]] eqn:EB; cbn [map] in FR1; [discriminate| |discriminate].
  injection FR1 as EFF. unfold FSB_B in EFF. cbn [fst] in EFF.
  pose proof OK as (OKL & OK01).
  destruct (busy_from_one _ 0 p EB OK01) as (_ & Hp & Hb1 & Z0). rewrite Nat.sub_0_r in Hp, Hb1, Z0.
  assert (HLEN : length (fss_flags g) = 512%nat) by (change (NF 5) with 512 in OKL; lia).
  unfold fs5_busy_rep, FSB_B in BR. cbn [fst snd] in BR. rewrite EB in BR.
  apply Forall_cons_iff in BR as [(BWf & BWs & BP) _].
  assert (WIN' : rtA_sp0 S - STACK_WIN <= L) by (unfold rtA_sp0; exact WIN).
  destruct (sm_pre S m 0 L HA ltac:(left; reflexivity) WIN') as
    (FC & _ & _ & _ & _ & _ & _ & TLS & _ & _ & _ & M2S & FSOK & HLO & FSL & _).
  destruct (sm_pre S m 2 L HA ltac:(right; left; reflexivity) WIN') as (_ & _ & _ & (OK2 & _) & _).
  destruct (sm_pre S m 1 L HA ltac:(right; right; reflexivity) WIN') as (_ & _ & _ & (OK1 & _) & _).
  destruct (sm_pre S m 0 L HA ltac:(left; reflexivity) WIN') as (_ & _ & _ & (OK0 & _) & _).
  change (Z.of_nat (length (fss_flags (fs0 S))) = 16384) in OK0.
  change (Z.of_nat (length (fss_flags (fs2 S))) = 4096) in OK2.
  change (Z.of_nat (length (fss_flags (fs4 S))) = 8192) in OK1.
  unfold STACK_WIN in WIN.
  set (P := Z.of_nat p) in *.
  assert (HP : 0 <= P < 512) by (unfold P; lia).
  pose proof FSOK as (FS1 & FS0 & FS2 & FS3). unfold kHighShadowEnd, kFakeStackSize in *.
  assert (EA : frame_addr (l_FSB (lay S)) 5 P = l_FSB (lay S) + 0x509000 + P * 2048).
  { unfold frame_addr, fsz. change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880. lia. }
  assert (ESH : shad (frame_addr (l_FSB (lay S)) 5 P) = SHB + l_FSB (lay S) / 8 + 0xa1200 + P * 256).
  { rewrite shad_frame by lia. unfold fsz. change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 17) with 655360.
    change (2048 / 8) with 256. lia. }
  assert (EFL : fl_base (l_FSB (lay S)) 5 = l_FSB (lay S) + 35840) by (unfold fl_base, flags_off; cbn; lia).
  assert (SH0 : shad (l_FSB (lay S)) = SHB + l_FSB (lay S) / 8) by (unfold shad; lia).
  assert (SH1 : shad (l_FSB (lay S) + 0xb09000) = SHB + l_FSB (lay S) / 8 + (symaddr
    (Symbols.AsanUbsan.s__ZN11__sanitizerL9useCountsE + 0x51c0))) by (rewrite shad_fsb_end; lia).
  assert (EF8 : l_FSB (lay S) = 8 * (l_FSB (lay S) / 8)) by (clear - FS3; Z.div_mod_to_equations; lia).
  (* the walk's premises *)
  assert (FLB : rw_cells asegs m (fl_base (l_FSB (lay S)) 5 + P) [C1 (Z_to_bv 8 1)]).
  { unfold fs_flags in FL. assert (Hn : nth_error (map b8 (fss_flags g)) p = Some (Z_to_bv 8 1)).
    { assert (Hpl : (p < length (fss_flags g))%nat) by lia.
      rewrite nth_error_map, (nth_error_nth' _ 0 Hpl), Hb1. reflexivity. }
    exact (u8arr_byte m _ _ _ _ FL Hn). }
  assert (SHJ : exists junkS, rw_cells asegs m (shad (frame_addr (l_FSB (lay S)) 5 P)) [CB 256 junkS]).
  { pose proof (wr_at_stk m _ _ BWs ltac:(lia)) as St.
    destruct (stk_bytes asegs m _ _ St ltac:(lia)) as (bs & Hl & Hbs).
    exists bs. split; [split|].
    - cbn [cells_wf cell_wf]. split; [| exact I]. rewrite Hl.
      replace (shad (frame_addr (l_FSB (lay S)) 5 P) + 256 - shad (frame_addr (l_FSB (lay S)) 5 P)) with 256 by lia.
      reflexivity.
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hbs.
    - cbn [cells_size csize]. exact BWs. }
  destruct SHJ as (junkS & SHm0).
  rewrite <- EFF.
  eapply evt_mono.
  { apply (stack_free_5_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (frame_addr (l_FSB (lay S)) 5 P)) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (frame_addr (l_FSB (lay S)) 5 P)
             (fl_base (l_FSB (lay S)) 5 + P) L junkS eq_refl).
    all: rewrite ?EA, ?ESH, ?EFL in *; unfold SHB in *; change (2 ^ 47) with 140737488355328 in *.
    - apply (fsb_in_mem (l_FSB (lay S))); [exact FSOK|]. unfold kFakeStackSize. lia.
    - lia.
    - clear - FS3. Z.div_mod_to_equations. lia.
    - exact (ro_of_rw m _ _ BP).
    - exact FLB.
    - lia.
    - exact SHm0.
    - exact M2S.
    - exact HLO.
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - lia.
    - exact ST.
    - lia.
    - lia.
    - exact MI. }
  intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
              & -> & MU & WM & MI' & ST' & FLZ & SHF).
  rewrite ESH, EFL in MU.
  set (F8 := l_FSB (lay S) / 8) in *.
  assert (EQ8 : l_FSB (lay S) / 8 = F8) by reflexivity.
  clearbody F8.
  pose proof (ART_wf S m HA) as WFS. pose proof WFS as (LO & _).
  assert (GT : grant_ok (lay S) (l_T (lay S)) 4096) by (unfold layout_ok in LO; tauto).
  assert (GD : grant_ok (lay S) (l_DTV (lay S)) 4096) by (unfold layout_ok in LO; tauto).
  assert (ATF : apart (l_T (lay S)) 4096 (l_FSB (lay S)) 0xb09000) by (unfold layout_ok in LO; tauto).
  assert (ADF : apart (l_DTV (lay S)) 4096 (l_FSB (lay S)) 0xb09000).
  { pose proof (geo_apart S m HA 4 5 _ _ ltac:(lia) eq_refl eq_refl) as X. exact X. }
  unfold grant_ok, apart, l_ACEIL, STACK_WIN, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SEGTOP_A in GT, GD, ATF, ADF.
  unfold SHB in *. change (2 ^ 47) with 140737488355328 in FS2, SPH.
  assert (HA' : ART_A S m').
  { assert (BF : ART_but_fs S m').
    { eapply ART_transport_but_fs; [exact HA | | exact WM |].
      2: { exact (art_avoid_but_fs_app _ _ S (fsb_avoid S m HA)
                    (art_avoid_but_fs_app _ _ S (fshad_avoid S m HA) (stack_avoid S m HA))). }
      refine (munch_weaken _ _ m m' _ MU).
      intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (N1 & N2 & N3 & _).
      rewrite SH0, SH1 in N2. unfold l_ACEIL, STACK_WIN, USTACK_TOP in N3. unfold SHB in N2.
      repeat split; lia. }
    assert (FS' : fs_rep S m').
    { apply (fs_rep_transport _ S m m' (ART_fs S m HA) MU WM).
      unfold fs_avoid, fs_cls_avoid. cbv zeta. rewrite FRS. unfold fl_base.
      change (flags_off 0) with 0. change (flags_off 2) with 24576. change (flags_off 1) with 16384.
      rewrite OK0, OK1, OK2.
      split; [w5d|].
      split.
      { split; [w5d|]. split; [w5d|].
        intros q Hq _. change (NF 0) with 16384 in Hq.
        destruct (frame_cls_eq (l_FSB (lay S)) q) as (E0 & _ & _).
        destruct (shad_cls_eq (l_FSB (lay S)) q FS3 ltac:(lia)) as (S0 & _ & _).
        rewrite S0, E0, fsz_0, EQ8. unfold SHB. change (64 / 8) with 8. split; w5d. }
      split.
      { split; [w5d|]. split; [w5d|].
        intros q Hq _. change (NF 2) with 4096 in Hq.
        destruct (frame_cls_eq (l_FSB (lay S)) q) as (_ & E2 & _).
        destruct (shad_cls_eq (l_FSB (lay S)) q FS3 ltac:(lia)) as (_ & S2 & _).
        rewrite S2, E2, fsz_2, EQ8. unfold SHB. change (256 / 8) with 32. split; w5d. }
      split.
      { split; [w5d|]. split; [w5d|].
        intros q Hq _. change (NF 1) with 8192 in Hq.
        destruct (frame_cls_eq (l_FSB (lay S)) q) as (_ & _ & E1).
        destruct (shad_cls_eq (l_FSB (lay S)) q FS3 ltac:(lia)) as (_ & _ & S1).
        rewrite S1, E1, fsz_4, EQ8. unfold SHB. change (128 / 8) with 16. split; w5d. }
      split.
      { unfold dsjl, fs_lits.
        unfold tpA, g_real_tls_get_addr, g_dtv_ptr, g_dtv1, g_got_common_flags, g_intercept_tls_get_addr,
          g_got_verbosity, g_current_verbosity, g_tls_index, g_got_dtls_off, g_tls_dtls.
        repeat (apply Forall_cons; [cbn [fst snd]; w5d|]). apply Forall_nil. }
      split; [w5d|]. split; [w5d|]. apply Forall_nil. }
    exact (ART_of_but_fs S m' WFS BF FS'). }
  unfold fsfree_postB. cbv beta.
  exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m',
    (S, mkFs (fss_hint g) (upd (fss_flags g) p 0)).
  split; [reflexivity|].
  split.
  { refine (munch_weaken _ _ m m' _ MU).
    intros x Hx. unfold meta_B, FSB_B in Hx. cbn [fst snd app outside] in Hx |- *.
    rewrite ESH, EFL in Hx. change (2048 / 8) with 256 in Hx.
    destruct Hx as (N1 & N2 & N3 & N4 & _).
    repeat split; lia. }
  split; [exact WM|]. split; [exact MI'|].
  split.
  { unfold ART_B, FSB_B, fs5_busy_rep. cbn [fst snd fss_hint fss_flags].
    split; [exact HA'|]. split; [exact FRS|].
    split.
    { unfold fs_hintv in *. apply (rw_cells_transport asegs _ m m' _ _ HI MU WM). csz. w5d. }
    split.
    { unfold fs_flags in *. rewrite map_b8_upd. change (b8 0) with (Z_to_bv 8 0).
      eapply (u8arr_set_byte_W _ m m' _ _ _ _ FL); [rewrite length_map; lia | | exact WM | |].
      - rewrite EFL. unfold P in MU. exact MU.
      - rewrite length_map, HLEN, EFL. w5d.
      - exact FLZ. }
    split.
    { intros q Hq Hq0. destruct (Z.eq_dec q P) as [->|Hne].
      - split.
        + pose proof (wr_at_stk m' _ _ (wr_at_wmono m m' _ _ BWf WM) ltac:(lia)) as St.
          destruct (stk_bytes asegs m' _ _ St ltac:(lia)) as (bs & Hl & Hbs). exists bs. split; [split|].
          * cbn [cells_wf cell_wf]. split; [| exact I]. rewrite Hl.
            replace (frame_addr (l_FSB (lay S)) 5 P + 2048 - frame_addr (l_FSB (lay S)) 5 P) with 2048 by lia.
            reflexivity.
          * cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hbs.
          * cbn [cells_size csize]. exact (wr_at_wmono m m' _ _ BWf WM).
        + assert (W2 : wr_at asegs m' (shad (frame_addr (l_FSB (lay S)) 5 P)) 256)
            by (apply (rw_cells_wrat m' _ _ 256 SHF); cbn; lia).
          pose proof (wr_at_stk m' _ _ W2 ltac:(lia)) as St.
          destruct (stk_bytes asegs m' _ _ St ltac:(lia)) as (bs & Hl & Hbs). exists bs. split; [split|].
          * cbn [cells_wf cell_wf]. split; [| exact I]. rewrite Hl.
            replace (shad (frame_addr (l_FSB (lay S)) 5 P) + 256 - shad (frame_addr (l_FSB (lay S)) 5 P)) with 256 by lia.
            reflexivity.
          * cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hbs.
          * cbn [cells_size csize]. exact W2.
      - assert (Hne' : Z.to_nat q <> p) by (intro E; apply Hne; unfold P; lia).
        rewrite nth_upd_other in Hq0 by (intro E; apply Hne'; symmetry; exact E).
        destruct (FF0 q Hq Hq0) as [[j1 J1] [j2 J2]].
        change (NF 5) with 512 in Hq.
        assert (EAq : frame_addr (l_FSB (lay S)) 5 q = l_FSB (lay S) + 0x509000 + q * 2048).
        { unfold frame_addr, fsz. change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880. lia. }
        assert (ESq : shad (frame_addr (l_FSB (lay S)) 5 q) = 2147450880 + F8 + 0xa1200 + q * 256).
        { rewrite shad_frame by lia. unfold fsz, SHB. change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 17) with 655360.
          change (2048 / 8) with 256. rewrite EQ8. lia. }
        assert (Pq : P <> q) by (intro E; apply Hne; symmetry; exact E).
        change (fsz 5) with 2048 in J1, J2. change (2048 / 8) with 256 in J2.
        split; [exists j1 | exists j2]; (eapply rw_cells_transport; [eassumption | exact MU | exact WM |]);
          csz; rewrite ?ESq, ?EAq; w5d. }
    split; [split; [rewrite upd_length; exact OKL| exact (Forall01_upd0 _ _ OK01)]|].
    split; [exact HH|].
    rewrite (busy_from_zeros _ 0 Z0). apply Forall_nil. }
  split.
  { unfold frames_B. cbn [snd fss_flags]. rewrite (busy_from_zeros _ 0 Z0). reflexivity. }
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [intros f Hf; exact Hf|].
  assert (EF5 : cells_bytes (repeat (C8 (Z_to_bv 64 0xf5f5f5f5f5f5f5f5)) 32) = repeat (Z_to_bv 8 245) 256)
    by (vm_compute; repeat (apply f_equal2; [apply bv_eq; reflexivity|]); reflexivity).
  split; [rewrite <- EF5; exact (rw_cells_bytes_at _ _ _ _ SHF)| reflexivity].
Qed.

(** ** bv12: the placement facts RtEnvAXFs / RtEnvAXLaws name (ART_live_place, ART_live_ff_apart, ART_meta_place),
    in bridge terms: RTA_SEGTOP =         , STACK_WIN_X =         , rta_ff_cls = 2048, apart_shA iv = snd iv <= shad 0
    \/ shad UTOP <= fst iv, img_apartA iv = snd iv <=         \/          <= fst iv *)

(** every live block lies inside one grant apart from the fake stack's: the primary region or its secondary mapping *)
Lemma live_in_grant : forall S m p n, ART_A S m -> In (p, n) (live S) ->
  exists b gn, grant_ok (lay S) b gn /\ apart b gn (l_FSB (lay S)) 0xb09000 /\ b <= p /\ p + n <= b + gn
               /\ 0x10000 < gn.
Proof.
  intros S m p n HA H.
  pose proof (ART_wf S m HA) as (LO & _ & _ & SW & _).
  destruct (geo_live S m HA p n H) as [(c & i & Hc & Hi & Ep & L1 & L2 & R1 & R2 & Hn) | (s & Hs & Hq & Hn & Ep & Hsz & Hn0)].
  - exists (l_PRB (lay S)), 0x2000011000.
    pose proof (geo_prb S m HA) as (P1 & P2 & _).
    assert (G : grant_ok (lay S) (l_PRB (lay S)) 0x2000011000) by (unfold layout_ok in LO; tauto).
    assert (A : apart (l_PRB (lay S)) 0x2000011000 (l_FSB (lay S)) 0xb09000) by (unfold layout_ok in LO; tauto).
    split; [exact G|]. split; [exact A|].
    unfold rb, kUserCap in *. change (2 ^ 32) with 4294967296 in *. change (2 ^ 37) with 137438953472 in *.
    split; [lia|]. split; lia.
  - exists (s_mb s), (smsz (s_n s)).
    destruct SW as (_ & _ & _ & FS & _). rewrite Forall_forall in FS. destruct (FS s Hs) as (Hsn & G & _ & A & _).
    split; [exact G|]. split; [exact A|]. rewrite Hn in *. subst p. unfold s_ubeg. lia.
Qed.

Lemma live_place_B : forall B m p n, ART_B B m -> In (p, n) (live_B B) ->
  0x5ff000 <= p /\ p + n <= sp0_B B - 0x800000 /\ (p + n <= shad 0 \/ shad UTOP <= p).
Proof.
  intros [S g] m p n HB H. destruct HB as (HA & _). unfold live_B, sp0_B in *. cbn [fst] in *.
  destruct (live_in_grant S m p n HA H) as (b & gn & G & _ & B1 & B2 & Bn).
  pose proof (rta_live_range S m p n HA H) as (_ & R2 & _).
  unfold grant_ok in G. unfold rtA_sp0, STACK_WIN in R2.
  unfold shad, SHB, UTOP, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SEGTOP_A in *.
  change (0 / 8) with 0. change (0x800000000000 / 8) with 17592186044416.
  destruct G as (G0 & _ & G2 & G3 & G4).
  split; [lia|]. split; [lia|]. lia.
Qed.

Lemma live_ff_apart_B : forall B m p n f, ART_B B m -> In (p, n) (live_B B) -> slot5_B B f ->
  p + n <= f \/ f + 2048 <= p.
Proof.
  intros [S g] m p n f HB H (q & Hq & ->). destruct HB as (HA & _). unfold live_B, FSB_B in *. cbn [fst] in *.
  destruct (live_in_grant S m p n HA H) as (b & gn & _ & A & B1 & B2 & _).
  unfold apart, frame_addr, fsz in *. change (64 * 2 ^ 5) with 2048. change (5 * 2 ^ 20) with 5242880. lia.
Qed.

Lemma meta_place_B : forall B m, ART_B B m ->
  Forall (fun iv => snd iv <= sp0_B B - 0x800000 /\ (snd iv <= 0x10000 \/ 0x5ff000 <= fst iv)
                    /\ (snd iv <= shad 0 \/ shad UTOP <= fst iv)
                    /\ (forall p n, In (p, n) (live_B B) -> snd iv <= p \/ p + n <= fst iv)
                    /\ (forall f, slot5_B B f -> snd iv <= f \/ f + 2048 <= fst iv)) (meta_B B).
Proof.
  intros [S g] m HB. pose proof HB as (HA & _).
  pose proof (fsb_grant S m HA) as G.
  unfold grant_ok, l_ACEIL, STACK_WIN, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, SEGTOP_A in G.
  unfold meta_B, slot5_B, FSB_B, sp0_B, live_B. cbn [fst].
  unfold fl_base, flags_off. change (32768 - 2 ^ (15 - 5)) with 31744.
  unfold shad, SHB, UTOP. change (0 / 8) with 0. change (0x800000000000 / 8) with 17592186044416.
  constructor; [|constructor; [|constructor]]; cbn [fst snd].
  all: split; [lia|]; split; [lia|]; split; [lia|]; split.
  all: try (intros p n H; destruct (live_in_grant S m p n HA H) as (b & gn & _ & A & B1 & B2 & _); unfold apart in A; lia).
  all: intros f (q & Hq & ->); unfold frame_addr, fsz; change (64 * 2 ^ 5) with 2048; change (5 * 2 ^ 20) with 5242880; lia.
Qed.
