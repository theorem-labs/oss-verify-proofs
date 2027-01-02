(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.DrvKeepA — the frame kit for AF_DRV route (a) (      ,           ;           s1).  NEW.
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
    RtbArA r2 puts drv_consts into RTBA's ART, so every proof that BUILDS `ART RTBA Σ' m'` at a new memory must show
    drv_consts m'.  This kit gives it from agreement on the driver's constant footprint [in_drv_fp]:
    - the four WRITABLE cells: GOT_STDERR / GOT_LLVMINIT [       ,        ), GOT_SSP [       ,        ), STDERR_VAR
      [       ,        );
    - the shadow bytes of the two RO strings drv_consts asks `acc` of (S_SHORT, S_OVER, 31 bytes each).
    [drv_consts_agree]: drv_consts m and agreement on in_drv_fp give drv_consts m'.
    [drv_fp_not_aclient]: at every RTBA state, no in_drv_fp address is aclient (stack above sp, client statics, live
    blocks, fake frames, fake-frame shadow).  So af_frame's own premise (m' agrees with m off aclient) gives the
    agreement: [drv_frame_RTBA].  Contract owners use [drv_consts_agree] with their own frame facts. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RT_B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_rec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AB.RTB_art.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.RtEnvA0
  AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.RtbArA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Import ListNotations.
Open Scope Z_scope.
Local Notation asegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).

(** the driver's constant footprint *)
Definition in_drv_fp (x : Z) : Prop :=
  ((symaddr (Symbols.Asan.Sec.s_got + 0xcc0)%Z) <= x < (symaddr (Symbols.Asan.Sec.s_got + 0xcd0)%Z)) \/ (0xbf2c0 <= x < (symaddr (Symbols.Asan.Sec.s_got + 0xcf8)%Z)) \/ (0xbe528 <= x < (symaddr Symbols.Asan.s_stdout))
  \/ (exists i, 0 <= i < 31 /\ x = shad (S_SHORT + i)) \/ (exists i, 0 <= i < 31 /\ x = shad (S_OVER + i))
  (* r-cmp (       ,           s1): the bcmp cells, D_defs.cmp_cells *)
  \/ (CMP_FLAGS <= x < CMP_FLAGS + 2) \/ (CMP_REALS <= x < CMP_REALS + 16).

(** agreement on the footprint keeps drv_consts *)
Lemma drv_consts_agree : forall m m', drv_consts m -> agree_on in_drv_fp m m' -> drv_consts m'.
Proof.
  intros m m' ((E1 & E2) & SSP & LLV & AS & AO & (CF & CR)) AG.
  refine (conj (conj _ _) (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - apply (ro_cells_agree asegs m m' _ _ E1). apply (agree_sub _ _ _ _ AG).
    intros x Hx. cbn in Hx. unfold in_drv_fp, GOT_STDERR in *. lia.
  - apply (ro_cells_agree asegs m m' _ _ E2). apply (agree_sub _ _ _ _ AG).
    intros x Hx. cbn in Hx. unfold in_drv_fp, STDERR_VAR in *. lia.
  - apply (ro_cells_agree asegs m m' _ _ SSP). apply (agree_sub _ _ _ _ AG).
    intros x Hx. cbn in Hx. unfold in_drv_fp, GOT_SSP in *. lia.
  - apply (ro_cells_agree asegs m m' _ _ LLV). apply (agree_sub _ _ _ _ AG).
    intros x Hx. cbn in Hx. unfold in_drv_fp, GOT_LLVMINIT in *. lia.
  - intros i Hi. destruct (AS i Hi) as (b & Hb & Hok). exists b. split; [| exact Hok].
    apply (bytes_at_agree asegs m m' _ _ Hb). apply (agree_sub _ _ _ _ AG).
    intros x Hx. cbn [length] in Hx. unfold in_drv_fp. right; right; right; left. exists i. split; [exact Hi| lia].
  - intros i Hi. destruct (AO i Hi) as (b & Hb & Hok). exists b. split; [| exact Hok].
    apply (bytes_at_agree asegs m m' _ _ Hb). apply (agree_sub _ _ _ _ AG).
    intros x Hx. cbn [length] in Hx. unfold in_drv_fp. right; right; right; right; left. exists i. split; [exact Hi| lia].
  - (* r-cmp *)
    apply (ro_cells_agree asegs m m' _ _ CF). apply (agree_sub _ _ _ _ AG).
    intros x Hx. cbn in Hx. unfold in_drv_fp. right; right; right; right; right; left. lia.
  - apply (ro_cells_agree asegs m m' _ _ CR). apply (agree_sub _ _ _ _ AG).
    intros x Hx. cbn in Hx. unfold in_drv_fp. right; right; right; right; right; right. lia.
Qed.

(** a write confined to W (munch) away from the footprint keeps drv_consts *)
Lemma drv_munch : forall W m m', drv_consts m -> munch W m m' -> (forall x, in_drv_fp x -> outside W x) -> drv_consts m'.
Proof. intros W m m' D MU HO. exact (drv_consts_agree m m' D (agree_of_munch W m m' in_drv_fp MU HO)). Qed.

(** the footprint lies below            and above        ; its shadow part lies in [SHB, SHB + 0x4000) *)
Lemma drv_fp_range : forall x, in_drv_fp x ->
  (0x10000 <= x < SEGTOP_A) \/ (SHB + 0x2b00 <= x < SHB + 0x4000).
Proof.
  intros x [H|[H|[H|[(i & Hi & ->)|[(i & Hi & ->)|[H|H]]]]]];
    unfold SEGTOP_A, shad, S_SHORT, S_OVER in *; try (left; lia); right; Z.div_mod_to_equations; lia.
Qed.

Section Keep.
(* r2 (RtbArA r3): RTBA is at a ceiling; r3 (RtbArA r4): and at the run's layout LAY *)
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.AsanRes}
  {LAY : layoutA}.

(** no footprint address is aclient at an RTBA state, for any sp in the stack window *)
Lemma drv_fp_not_aclient : forall (Σ : rts (@RTBA CE__ AR__ LAY)) (m : mem) (sp x : Z), ART (@RTBA CE__ AR__ LAY) Σ m ->
  rt_sp0 (@RTBA CE__ AR__ LAY) Σ - STACK_WIN <= sp -> in_drv_fp x ->
  ~ aclient (rt_live (@RTBA CE__ AR__ LAY) Σ) (rt_frames (@RTBA CE__ AR__ LAY) Σ) sp x.
Proof.
  intros Σ m sp x H HS HX.
  pose proof (art_rtba_rtb Σ m H) as HB.
  pose proof (drv_fp_range x HX) as RX.
  pose proof rtb_art_facts as F.
  assert (SP0 : sp_window_lo <= rt_sp0 (@RTBA CE__ AR__ LAY) Σ).
  { destruct Σ as [S g]. destruct HB as (HA & _). pose proof HA as ((LO & _) & _).
    cbn [rt_sp0 RTBA]. unfold sp0_B. cbn [fst]. destruct LO as ((L1 & _) & _). exact L1. }
  unfold sp_window_lo, STACK_WIN in *.
  intros [Hs|[Hc|[Hl|[Hf|Hfs]]]].
  - unfold SHB, SEGTOP_A in RX. lia.
  - destruct Hc as ((lo & hi & Hin & Hr) & _). unfold CLIENT_STATIC in Hin. cbn in Hin.
    destruct Hin as [E|[E|[E|[E|[]]]]]; injection E as <- <-;
      destruct HX as [H1|[H1|[H1|[(i & Hi & ->)|[(i & Hi & ->)|[H1|H1]]]]]];
      unfold shad, SHB, S_SHORT, S_OVER in *; try lia; Z.div_mod_to_equations; lia.
  - destruct Hl as (p & n & Hin & Hr).
    pose proof (ART_live_place_RTB Σ m p n HB Hin) as (P1 & _ & P3).
    unfold RTA_SEGTOP, apart_shA, SHTOP, shad, SHB, UTOP, SEGTOP_A in *. cbn [fst snd] in P3.
    destruct RX as [RX|RX]; [lia|]. destruct P3 as [P3|P3]; [Z.div_mod_to_equations; lia| lia].
  - destruct Hf as (f & k & Hin & Hr).
    pose proof (af_frames_range RTB F Σ m f k HB Hin) as (F0 & _ & F2 & _).
    pose proof (af_frames_hi RTB F Σ m f k HB Hin) as FH.
    unfold SHB, SEGTOP_A in *. lia.
  - destruct Hfs as (f & k & Hin & Hr).
    pose proof (af_frames_range RTB F Σ m f k HB Hin) as (F0 & _ & F2 & _).
    unfold shad, SHB, SEGTOP_A in *. Z.div_mod_to_equations. lia.
Qed.

(** af_frame's premise keeps drv_consts at RTBA *)
Lemma drv_frame_RTBA : forall (Σ : rts (@RTBA CE__ AR__ LAY)) (m m' : mem) (sp : Z), ART (@RTBA CE__ AR__ LAY) Σ m ->
  rt_sp0 (@RTBA CE__ AR__ LAY) Σ - STACK_WIN <= sp ->
  (forall a : word, ~ aclient (rt_live (@RTBA CE__ AR__ LAY) Σ) (rt_frames (@RTBA CE__ AR__ LAY) Σ) sp (bv_unsigned a) -> m' a = m a) ->
  drv_consts m'.
Proof.
  intros Σ m m' sp H HS HK.
  apply (drv_consts_agree m m' (rtba_drv Σ m H)).
  intros a Ha. apply HK. exact (drv_fp_not_aclient Σ m sp (bv_unsigned a) H HS Ha).
Qed.
End Keep.
