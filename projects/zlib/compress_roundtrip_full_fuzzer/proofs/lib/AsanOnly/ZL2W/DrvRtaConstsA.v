(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.DrvRtaConstsA (unit-d,           ; row 1's driver slots VPRJ..EXITJ at RTBA).  NEW.
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
    The three image-constant facts my driver implJ proofs (ZL2W/DiagIoJ, DiagStdioJ) take as Section premises, at the
    zlib round trip's ASan image (W5A/A's addresses), from the runtime representation ART_A:
    - [rtaD_icpt] : ART_A -> icpt_consts (W5A/A/I_consts; AF_ICPT of DiagIoA / DiagFwrA / I_read / I_fwrite);
    - [rtaD_pf]   : ART_A -> pf_consts   (W5A/A/I_vprintf; AF_PF of DiagVprA / DiagFprA);
    - [rtaD_xit]  : ART_A -> xit_rt      (W5A/A/X_xdefs; AF_XIT of DiagExitA / X_exit).
    Every cell is one ART_A already carries: consts_rep's mm_gcells, m2s_cells, ps_cells (with setshadow_cells) and
    icells_rep (its io_rw / io_ro rows), RT_icfacts' icells*, shadow_rep's static_acc (CS_ACC) and its image-shadow
    stk.  The gzio twins gZA/ArtIsnSn, gZA/ArtXit and gZA/I_rtaGz (              , 10-21) are the templates. *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_prim_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_setshadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_poison.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_state.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_rep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_facts0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_icfacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.TopA_iodefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_memcpyw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_memsetw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_memchrw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_strnlenw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.F_achk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_vprintfw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_vprintf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_xdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA. Local Notation symaddr x :=
  ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** two rows read as one; one row's middle (gZA/ArtXit, gZA/ArtIsnSn) *)
Lemma drc_ro_app : forall (m : mem) A cs1 cs2, ro_cells asegs m A cs1 ->
  ro_cells asegs m (A + Z.of_nat (cells_size cs1)) cs2 -> ro_cells asegs m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 (W1 & B1) (W2 & B2). unfold ro_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, bytes_at_app. split; [split; assumption|]. split; [exact B1|].
  rewrite (cells_bytes_length cs1 W1). exact B2.
Qed.

Lemma drc_ro_sub : forall (m : mem) A cs pre mid post, ro_cells asegs m A cs -> cs = pre ++ mid ++ post ->
  ro_cells asegs m (A + Z.of_nat (cells_size pre)) mid.
Proof.
  intros m A cs pre mid post H ->. unfold ro_cells, cells_at in H |- *.
  rewrite cells_wf_app, cells_bytes_app, bytes_at_app in H. destruct H as ((W1 & W2) & (B1 & B2)).
  rewrite (cells_bytes_length pre W1) in B2.
  rewrite cells_wf_app in W2. rewrite cells_bytes_app, bytes_at_app in B2. destruct W2 as [W2 _]. destruct B2 as [B2 _].
  split; [exact W2| exact B2].
Qed.

Lemma drc_stk_sub : forall (m : mem) lo hi a b, stk asegs m lo hi -> lo <= a -> a <= b -> b <= hi -> stk asegs m a b.
Proof.
  intros m lo hi a b S H1 H2 H3.
  destruct (stk_split asegs m lo a hi S ltac:(lia)) as (_ & S1).
  destruct (stk_split asegs m a b hi S1 ltac:(lia)) as (S2 & _). exact S2.
Qed.

Lemma drc_ro_row : forall m a cs, Forall (fun p => ro_cells asegs m (fst p) (snd p)) io_ro -> In (a, cs) io_ro ->
  ro_cells asegs m a cs.
Proof. intros m a cs F I. rewrite Forall_forall in F. exact (F (a, cs) I). Qed.
Lemma drc_rw_row : forall m a cs, Forall (fun p => rw_cells asegs m (fst p) (snd p)) io_rw -> In (a, cs) io_rw ->
  rw_cells asegs m a cs.
Proof. intros m a cs F I. rewrite Forall_forall in F. exact (F (a, cs) I). Qed.

Local Ltac in_rows := cbv [io_ro io_rw]; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac cs_in := cbv [CS_ACC]; cbn [In]; repeat (first [left; reflexivity | right]).

Section Consts.
Variables (Σ : rtsA) (m : mem).
Hypothesis HA : ART_A Σ m.

Lemma rtaD_io : Forall (fun p => rw_cells asegs m (fst p) (snd p)) io_rw /\ Forall (fun p => ro_cells asegs m (fst p) (snd p)) io_ro.
Proof.
  pose proof (ART_consts Σ m HA) as C. unfold consts_rep, icells_rep in C.
  repeat match goal with X : _ /\ _ |- _ => destruct X end.
  split; assumption.
Qed.

(** a cell of consts_rep's rows (mm_gcells, m2s_cells, ps_cells / setshadow_cells, icells_rep), read or read-write *)
Local Ltac from_consts :=
  let C := fresh "C" in pose proof (ART_consts Σ m HA) as C;
  unfold consts_rep, icells_rep, mm_gcells, m2s_cells, ps_cells, setshadow_cells in C;
  repeat match goal with X : _ /\ _ |- _ => destruct X end;
  first [ assumption | apply ro_of_rw; assumption ].

Lemma rtaD_inited : rw_cells asegs m g_asan_inited [C1 (Z_to_bv 8 1)].
Proof.
  destruct (rta_icells_all Σ m HA) as (_ & _ & (_ & _ & _ & AI) & _ & _). exact AI.
Qed.

Lemma rtaD_acc : forall r a n, In r CS_ACC -> fst r <= a -> a + n <= snd r -> acc asegs m a n.
Proof. exact (rta_acc_static_cs Σ m HA). Qed.

(** AF_ICPT *)
Lemma rtaD_icpt : icpt_consts m.
Proof.
  destruct rtaD_io as (IRW & IRO).
  unfold icpt_consts.
  split; [exact rtaD_inited|].
  split; [apply (drc_rw_row m); [exact IRW| unfold g_REAL_read, e_musl_read; in_rows]|].
  split; [exact (proj2 (proj2 (proj2 (proj2 (rta_icells_all Σ m HA)))))|].
  split; [apply (rtaD_acc ((symaddr (Symbols.Asan.s__ZN7__ubsan11ubsan_flagsE + 0x8)%Z), (symaddr Symbols.Asan.s_read_stage))); [cs_in| unfold RS_PAD; cbn; lia| unfold RS_PAD; cbn; lia]|].
  split; [apply (drc_rw_row m); [exact IRW| unfold g_REAL_fwrite, e_musl_fwrite; in_rows]|].
  split; [apply (rtaD_acc ((symaddr (RtSymsA.sec_rodata + 0xf6a0)), (symaddr (RtSymsA.sec_rodata + 0xf720)))); [cs_in| unfold LIT_BLK1; cbn; lia| unfold LIT_BLK1; cbn; lia]|].
  apply (rtaD_acc ((symaddr (Symbols.Asan.Sec.s_rodata + 0x5560)%Z), (symaddr (Symbols.Asan.Sec.s_rodata + 0x55e0)%Z))); [cs_in| unfold LIT_BLK2; cbn; lia| unfold LIT_BLK2; cbn; lia].
Qed.

(** pfcells and ictx, then AF_PF *)
Lemma rtaD_pfcells : pfcells m.
Proof.
  destruct rtaD_io as (_ & IRO).
  assert (G7F0 : ro_cells asegs m (symaddr Symbols.Asan.s__ZN14__interception12real_vprintfE) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_vprintf)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_vfprintf)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_vsnprintf))])
    by (apply (drc_ro_row m); [exact IRO| in_rows]).
  unfold pfcells. split; [| split; [| split; [| split]]].
  - exact rtaD_inited.
  - assert (G : rw_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0x50)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE))]) by from_consts. exact (ro_of_rw _ _ _ G).
  - apply (drc_ro_row m); [exact IRO| in_rows].
  - exact (drc_ro_sub m _ _ [] [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_vprintf))] [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_vfprintf)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_vsnprintf))] G7F0 eq_refl).
  - exact (drc_ro_sub m _ _ [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_vprintf))] [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_vfprintf))] [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_vsnprintf))] G7F0 eq_refl).
Qed.

Lemma rtaD_ictx : ictx m.
Proof.
  destruct (rta_icells_all Σ m HA) as (I1 & I2 & _ & I4 & I5).
  split; [exact I1| split; [exact I2| split; [exact I4| exact I5]]].
Qed.

Lemma rtaD_pf : pf_consts m.
Proof.
  unfold pf_consts.
  split; [exact rtaD_pfcells|]. split; [exact rtaD_ictx|].
  split; [apply (rtaD_acc ((symaddr (Symbols.Asan.Sec.s_rodata + 0x44e8)%Z), (symaddr (Symbols.Asan.Sec.s_rodata + 0x44ff)%Z))); [cs_in| cbn; lia| cbn; lia]|].
  split; [apply (rtaD_acc ((symaddr (Symbols.Asan.Sec.s_rodata + 0x894)%Z), (symaddr (Symbols.Asan.Sec.s_rodata + 0x89e)%Z))); [cs_in| unfold PFX_A; cbn; lia| unfold PFX_A; cbn; lia]|].
  split; [apply (rtaD_acc ((symaddr Symbols.Asan.s_xdigits), (symaddr Symbols.Asan.s_table))); [cs_in| unfold XDIG_A; cbn; lia| unfold XDIG_A; cbn; lia]|].
  split; [apply (rtaD_acc ((symaddr (RtSymsA.sec_rodata + 0x1053c)), (symaddr (RtSymsA.sec_rodata + 0x10543)))); [cs_in| unfold NULLS_A; cbn; lia| unfold NULLS_A; cbn; lia]|].
  split; [apply (rtaD_acc ((symaddr (Symbols.Asan.Sec.s_rodata + 0x5584)%Z), 0x15875)); [cs_in| cbn; lia| cbn; lia]|].
  split; [apply (rtaD_acc ((symaddr (RtSymsA.sec_rodata + 0xd50d)), (symaddr (RtSymsA.sec_rodata + 0xd522)))); [cs_in| cbn; lia| cbn; lia]|].
  split; [apply (rtaD_acc ((symaddr (RtSymsA.sec_rodata + 0xd522)), (symaddr (RtSymsA.sec_rodata + 0xd539)))); [cs_in| cbn; lia| cbn; lia]|].
  apply (rtaD_acc ((symaddr (RtSymsA.sec_rodata + 0x943f)), (symaddr (RtSymsA.sec_rodata + 0x9460)))); [cs_in| cbn; lia| cbn; lia].
Qed.

(** AF_XIT *)
Lemma rtaD_xit : xit_rt m.
Proof.
  destruct rtaD_io as (IRW & IRO).
  pose proof (ART_shadow Σ m HA) as (_ & _ & STK & _).
  assert (STK' : stk asegs m 0x7fffa000 0x800b7800) by exact STK.
  assert (H60 : rw_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0x50)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE))]) by from_consts.
  assert (H68 : ro_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0x58)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE))]) by from_consts.
  assert (H70 : rw_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0x60)%Z) [C8 (Z_to_bv 64 0xc7578); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan10kMidMemBegE)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan10kMidMemEndE));
                                          C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan11kHighMemEndE))]) by from_consts.
  assert (H90 : rw_cells asegs m g_got_real_memset [C8 (Z_to_bv 64 g_real_memset)]) by from_consts.
  assert (H50 : rw_cells asegs m (symaddr (Symbols.Asan.Sec.s_got + 0x40)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN11__sanitizer14PageSizeCachedE))]) by from_consts.
  assert (H1DC : rw_cells asegs m (symaddr Symbols.Asan.s__ZN6__asanL17can_poison_memoryE) [C1 (Z_to_bv 8 1)]) by from_consts.
  assert (H520 : rw_cells asegs m g_cf_clear_shadow_mmap_threshold [C8 (Z_to_bv 64 0xffffffffffffffff)]) by from_consts.
  destruct (rta_icells_all Σ m HA) as ((_ & _ & _ & IC4 & _) & (_ & _ & IMS3 & _ & _) & _ & _ & _).
  unfold xit_rt.
  split; [apply (drc_ro_row m); [exact IRO| in_rows]|].
  split; [apply (drc_ro_row m); [exact IRO| in_rows]|].
  split; [apply (drc_ro_row m); [exact IRO| in_rows]|].
  split; [exists (Z_to_bv 64 (symaddr Symbols.Asan.s___dso_handle)); apply (drc_ro_row m); [exact IRO| in_rows]|].
  split; [apply (drc_ro_row m); [exact IRO| in_rows]|].
  split; [exact (ro_of_rw _ _ _ H50)|].
  split.
  { change [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE)); C8 (Z_to_bv 64 0xc7578); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan10kMidMemBegE));
            C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan10kMidMemEndE)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan11kHighMemEndE)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN14__interception11real_memsetE))]
      with ([C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE))] ++ [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE))] ++
            [C8 (Z_to_bv 64 0xc7578); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan10kMidMemBegE)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan10kMidMemEndE)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN6__asan11kHighMemEndE))] ++
            [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s__ZN14__interception11real_memsetE))]).
    apply drc_ro_app; [exact (ro_of_rw _ _ _ H60)|].
    apply drc_ro_app; [exact H68|].
    apply drc_ro_app; [exact (ro_of_rw _ _ _ H70)|].
    exact (ro_of_rw _ _ _ H90). }
  split; [apply (drc_ro_row m); [exact IRO| in_rows]|].
  split; [apply (drc_rw_row m); [exact IRW| in_rows]|].
  split; [exact IC4|].
  split; [exact rtaD_inited|].
  split; [exact (ro_of_rw _ _ _ H1DC)|].
  split; [exact (ro_of_rw _ _ _ H520)|].
  split; [exact IMS3|].
  split; [apply (drc_ro_row m); [exact IRO| in_rows]|].
  split; [| split]; (eapply drc_stk_sub; [exact STK'| lia| lia| lia]).
Qed.
End Consts.
