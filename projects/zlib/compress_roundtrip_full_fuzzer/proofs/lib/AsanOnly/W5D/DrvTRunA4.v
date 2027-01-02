(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.DrvTRunA4 — DRAFT r2 (      ,           ; the ASan driver walk (b), form (ii)).  NEW, in             
    r3 (                 , KFIX: F1 + errno (ii'),           s2 /        s1a): at the J call (tr_crossJ) the harness's
    FUZZJ is at the instance statics WITHOUT errno (W5D/CstaticNeA.client_static_ne), the driver's static list is
    shown errno-free ([drv_st_27_ne]: every row is outside drv_cell, or apart from the cell by its constants), and the
    two NEW FUZZ conjuncts are discharged at the jal (ra = RET_FUZZ =        ; fp_stop: s0 = plen <= 2^29 < sp).
    The implM path (FUZZ, fuzz_call_drv, drv_st_27) is unchanged.
    r2 (        , envAX r14 at the harness call; DrvEnvA r4 / DrvFuzzA r4): three NEW Section facts, SP0 with
    [ART_sp0] (rt_sp0 is SP0 at every ART state; RTBA: l_sp0 LAY by the layout pin) and [LIB_A_of] (LIB m -> LIB_A m;
    the identity at A5InstA).  tr_crossA / J and tr_loopA / J take a NEW first premise [usp <= SP0], which
    rtarget_run_A / J get from TPRE's [usp <= rt_sp0]; the harness call then has LIB_A (CLXN's LIB) and
    (usp - 160) + 16 <= rt_sp0.  The harness's config bound is its entry sp, so it owns no stack byte at or above it.
    r1 (asan r12, g-residue        condition 9): the runtime's flag bytes [rt_flag5] (envAX's new parameter; the
    config's rcX_flag := rt_flag5 Σ (rt_ff5 Σ), DrvEnvA r3); the harness post's slot cells FC (m3_postA r12: the fake
    arm's ffcellsAX, the real arm's none) join the call's footprint, so every kept byte the crossing reads (the
    statics, the stack above sp, the copy, the stack's shadow) is shown outside them: the flag word by L2, the flag
    byte by the NAMED runtime fact [ART_flag_place] (RtEnvAXLaws' own, at RT); L2 in G7's apart form (the slot below
    the low shadow or above the shadow); keptAX's new last disjunct (the statics' case is now its third).  The
    theorem's premise list is unchanged.

    target_run's implM walk, part 4: the harness crossing, the loop, and the theorem.
    - [tr_crossA]: from the loop head (DrvTRunA2's at_loopS) through W5A's tr_loop_top (IN_CB := 1, the call) and
      the harness (DrvFuzzA r2's fuzz_call_drv over the LOCKED asan r11: m3_postA at ffrAX / ffrelAX, G5) to the fuzz
      call's return (at_fret).  The driver's config is DrvEnvA's drv_rc with its statics [drv_st] (CLXN's bytes and
      XENV's); the frame relation keeps them, the stack above sp, and the copy, outside the harness frame F0 and its
      shadow (G5: F0 is in the free stack or is the config's slot).  The runtime state after the call: ffrelAX's
      no-frame state is env's (L4, ART_fs_det), and the zero stack shadow resets the virtual shadow (L3,
      ART_vsh_reset).  The model's leaf facts (result 0, stdout kept) are [FZ_R0] / [FZ_SO].
    - [tr_loopA]: the loop, by induction on the calls left (crossing, DrvTRunA2's tr_emitA, then the tail tr_tailA).
    - [rtarget_run_A]: DrvTRunA's rtarget_run_stmtA (r1, lo-form post) for target_run_g over road (A)'s driver ops and
      the harness model rt_fuzz_one e z fuel: DrvTRunA3's prologue, then the loop.
    NAMED runtime laws (the R2 list, for the RT instance's owner): ART_sha, ART_live_place, ART_ff5_slot (L1),
    ART_slot_place (L2), ART_live_ff_apart, ART_vsh_reset (L3), ART_fs_det (L4); the stack budgets of the instance. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Lib.ITreeLeaf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.RtM2DefsA AsanOnly.ZL2W.RtM2MemDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.RtM3DefsA
  AsanOnly.ZL2W.RtEnvA0 AsanOnly.ZL2W.RtEnvA5 AsanOnly.ZL2W.RtEnvAX AsanOnly.ZL2W.DrvCallA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_trpro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_trwalk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_trdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_cost.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_tpre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvContractsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvVprLeafA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunA3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvEnvA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvFuzzA.
(* r2 (R1 option 2): the judgment at J, its kit, the J-form contracts and target_run's J statement *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvContractsJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Target_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.ZHarness.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
Local Notation asegs := RtImageA.rta_psegs.
(* r3 (KFIX: F1 + errno (ii')): the instance statics without errno; the unwinder's stop *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5D.CstaticNeA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.R_unwind_chain.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, ASTK, STACK_WIN_X, USTACK_TOP, UTOP, LOFIT, RT_STACK, g_read_stage, TR_EMPTY,
                  RTA_SEGTOP in *; lia.

(** ** 1. The driver's statics as the config's static ranges (G1's rcX_st) *)
Definition rngs (W : list (Z * Z)) : list (Z * Z) :=
  map (fun iv => if fst iv <? snd iv then (fst iv, snd iv - fst iv) else (0x10000, 0)) W.

Lemma in_liveA_rngs : forall W x, in_ranges W x -> in_liveA (rngs W) x.
Proof.
  intros W x (l & h & Hin & Hx). exists l, (h - l). split; [| lia].
  unfold rngs. apply in_map_iff. exists (l, h). split; [| exact Hin]. cbn [fst snd].
  rewrite (proj2 (Z.ltb_lt l h)) by lia. reflexivity.
Qed.

Lemma rngs_static : forall W, (forall x, in_ranges W x -> client_static x) ->
  Forall (fun pn => 0x10000 <= fst pn /\ fst pn + snd pn <= RTA_SEGTOP
                    /\ forall a, fst pn <= a < fst pn + snd pn -> client_static a) (rngs W).
Proof.
  intros W HW. apply Forall_forall. intros [p n] Hin. unfold rngs in Hin. apply in_map_iff in Hin as ([l h] & E & Hlh).
  cbn [fst snd] in E |- *. destruct (Z.ltb_spec l h) as [LT|GE].
  - injection E as <- <-.
    assert (CL : client_static l) by (apply HW; exists l, h; split; [exact Hlh| lia]).
    assert (CH : client_static (h - 1)) by (apply HW; exists l, h; split; [exact Hlh| lia]).
    pose proof (client_static_range _ CL). pose proof (client_static_range _ CH).
    split; [lia|]. split; [unfold RTA_SEGTOP, SEGTOP_A in *; lia|].
    intros a Ha. apply HW. exists l, h. split; [exact Hlh| lia].
  - injection E as <- <-. split; [lia|]. split; [unfold RTA_SEGTOP; lia|]. intros a Ha. lia.
Qed.

Section DrvSt.
Variable IO_FP : list (Z * Z).
Variable XENV_FP : list (Z * Z).
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.

Definition drv_st : list (Z * Z) :=
  rngs IO_FP ++ rngs XENV_FP ++ rngs LIB_FP ++ [(SSP_GUARD, 8); (g_read_stage, 65536); (TR_INIT, 1)].

Lemma drv_st_cover : forall x, CLXN_FP IO_FP x \/ in_ranges XENV_FP x -> in_liveA drv_st x.
Proof.
  intros x H. unfold drv_st.
  assert (APP : forall l1 l2, in_liveA l1 x \/ in_liveA l2 x -> in_liveA (l1 ++ l2) x).
  { intros l1 l2 [(p & n & Hi & Hx)|(p & n & Hi & Hx)]; exists p, n; (split; [apply in_or_app| exact Hx]); tauto. }
  destruct H as [[Hx|[Hx|[Hx|[Hx|Hx]]]]|Hx].
  - apply APP. left. exact (in_liveA_rngs _ _ Hx).
  - apply APP. right. apply APP. right. apply APP. left. exact (in_liveA_rngs _ _ Hx).
  - apply APP. right. apply APP. right. apply APP. right. exists SSP_GUARD, 8. split; [left; reflexivity| lia].
  - apply APP. right. apply APP. right. apply APP. right. exists g_read_stage, 65536. split; [right; left; reflexivity| lia].
  - apply APP. right. apply APP. right. apply APP. right. exists TR_INIT, 1. split; [right; right; left; reflexivity| lia].
  - apply APP. right. apply APP. left. exact (in_liveA_rngs _ _ Hx).
Qed.

Lemma drv_st_27 : Forall (fun pn => 0x10000 <= fst pn /\ fst pn + snd pn <= RTA_SEGTOP
                                    /\ forall a, fst pn <= a < fst pn + snd pn -> client_static a) drv_st.
Proof using IO_img XENV_img.
  unfold drv_st. apply Forall_app. split; [apply rngs_static; intros x Hx; exact (proj1 (IO_img _ Hx))|].
  apply Forall_app. split; [apply rngs_static; intros x Hx; exact (proj1 (XENV_img _ Hx))|].
  apply Forall_app. split; [apply rngs_static; intros x Hx; exact (proj1 (LIB_img _ Hx))|].
  assert (DC : forall p n, 0x10000 <= p -> p + n <= RTA_SEGTOP -> (forall a, p <= a < p + n -> drv_cell a) ->
            0x10000 <= fst (p, n) /\ fst (p, n) + snd (p, n) <= RTA_SEGTOP
            /\ forall a, fst (p, n) <= a < fst (p, n) + snd (p, n) -> client_static a).
  { intros p n H1 H2 H3. cbn [fst snd]. split; [exact H1|]. split; [exact H2|]. intros a Ha. apply drv_cell_static.
    exact (H3 a Ha). }
  constructor; [apply DC; [unfold SSP_GUARD; lia| unfold SSP_GUARD, RTA_SEGTOP; lia|];
                intros a Ha; unfold drv_cell; right; left; exact Ha|].
  constructor; [apply DC; [unfold g_read_stage; lia| unfold g_read_stage, RTA_SEGTOP; lia|];
                intros a Ha; unfold drv_cell; right; right; left; exact Ha|].
  constructor; [apply DC; [unfold TR_INIT; lia| unfold TR_INIT, RTA_SEGTOP; lia|];
                intros a Ha; unfold drv_cell; right; right; right; exact Ha|].
  constructor.
Qed.

(** r3 (errno (ii')): the same list at the instance statics without errno (W5D/CstaticNeA): every row of IO / XENV /
    LIB is outside drv_cell (IO_img / XENV_img / LIB_img), whose first disjunct is the errno cell; the three driver
    cells listed (SSP_GUARD, g_read_stage, TR_INIT) are other cells, apart from it by their constants *)
Lemma rngs_ne : forall W, (forall x, in_ranges W x -> client_static x /\ ~ drv_cell x) ->
  Forall (fun pn => 0x10000 <= fst pn /\ fst pn + snd pn <= RTA_SEGTOP
                    /\ forall a, fst pn <= a < fst pn + snd pn ->
                      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.CstaticNeA.client_static_ne
                      a) (rngs W).
Proof.
  intros W HW. pose proof (rngs_static W (fun x Hx => proj1 (HW x Hx))) as HS.
  apply Forall_forall. intros [p n] Hin. pose proof (proj1 (Forall_forall _ _) HS (p, n) Hin) as (P1 & P2 & P3).
  split; [exact P1|]. split; [exact P2|]. intros a Ha. cbn [fst snd] in Ha.
  unfold rngs in Hin. apply in_map_iff in Hin as ([l h] & E & Hlh). cbn [fst snd] in E.
  destruct (Z.ltb_spec l h) as [LT|GE].
  - injection E as <- <-. apply
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.CstaticNeA.ne_of_not_drv; [apply (proj1 (HW a
    ltac:(exists l, h; split; [exact Hlh| lia])))|].
    exact (proj2 (HW a ltac:(exists l, h; split; [exact Hlh| lia]))).
  - injection E as <- <-. lia.
Qed.

Lemma drv_st_27_ne : Forall (fun pn => 0x10000 <= fst pn /\ fst pn + snd pn <= RTA_SEGTOP
                                       /\ forall a, fst pn <= a < fst pn + snd pn ->
                       OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.CstaticNeA.client_static_ne
                                         a) drv_st.
Proof using IO_img XENV_img.
  unfold drv_st. apply Forall_app. split; [apply rngs_ne; intros x Hx; exact (conj (proj1 (IO_img _ Hx)) (proj1 (proj2 (IO_img _ Hx))))|].
  apply Forall_app. split; [apply rngs_ne; intros x Hx; exact (conj (proj1 (XENV_img _ Hx)) (proj1 (proj2 (XENV_img _ Hx))))|].
  apply Forall_app. split; [apply rngs_ne; intros x Hx; exact (LIB_img _ Hx)|].
  assert (DC : forall p n, 0x10000 <= p -> p + n <= RTA_SEGTOP -> (forall a, p <= a < p + n -> drv_cell a) ->
            (forall a, p <= a < p + n -> ~
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.CstaticNeA.errno_cell a) ->
            0x10000 <= fst (p, n) /\ fst (p, n) + snd (p, n) <= RTA_SEGTOP
            /\ forall a, fst (p, n) <= a < fst (p, n) + snd (p, n) ->
              OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.CstaticNeA.client_static_ne a).
  { intros p n H1 H2 H3 H4. cbn [fst snd]. split; [exact H1|]. split; [exact H2|]. intros a Ha.
    split; [apply drv_cell_static; exact (H3 a Ha)| exact (H4 a Ha)]. }
  constructor; [apply DC; [unfold SSP_GUARD; lia| unfold SSP_GUARD, RTA_SEGTOP; lia|
                intros a Ha; unfold drv_cell; right; left; exact Ha|
                intros a Ha HE; apply (proj1
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.CstaticNeA.errno_cell_addr a))
                  in HE; unfold SSP_GUARD in Ha; lia]|].
  constructor; [apply DC; [unfold g_read_stage; lia| unfold g_read_stage, RTA_SEGTOP; lia|
                intros a Ha; unfold drv_cell; right; right; left; exact Ha|
                intros a Ha HE; apply (proj1
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.CstaticNeA.errno_cell_addr a))
                  in HE; unfold g_read_stage in Ha; lia]|].
  constructor; [apply DC; [unfold TR_INIT; lia| unfold TR_INIT, RTA_SEGTOP; lia|
                intros a Ha; unfold drv_cell; right; right; right; exact Ha|
                intros a Ha HE; apply (proj1
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.CstaticNeA.errno_cell_addr a))
                  in HE; unfold TR_INIT in Ha; lia]|].
  constructor.
Qed.
End DrvSt.

(** ** 2. The harness frame and its shadow *)
Lemma shad_lt_SHTOP : forall x, 0 <= x < UTOP -> SHB <= shad x < SHTOP.
Proof.
  intros x Hx. unfold SHTOP, shad, UTOP, SHB in *. pose proof (Z.div_pos x 8 ltac:(lia) ltac:(lia)).
  pose proof (Z.div_lt_upper_bound x 8 (0x800000000000 / 8) ltac:(lia) ltac:(cbn; lia)). cbn in *. lia.
Qed.

Lemma outside_ff : forall F0 x, 0 <= F0 -> F0 + 1568 <= UTOP ->
  (x < F0 \/ F0 + 1568 <= x) -> (x < shad F0 \/ shad (F0 + 1567) + 1 <= x) ->
  outside [sha_of F0 1568; (F0, F0 + 1568)] x.
Proof.
  intros F0 x H0 H1 HF HS. unfold sha_of. cbn [outside].
  replace (F0 + 1568 - 1) with (F0 + 1567) by lia. split; [lia|]. split; [lia| exact I].
Qed.

(** the stack's shadow above a 8-aligned sp lies above a frame below sp *)
Lemma shad_above : forall F0 sp a, 0 <= F0 -> F0 + 1568 <= sp -> sp mod 8 = 0 -> sp <= a ->
  shad (F0 + 1567) + 1 <= shad a.
Proof.
  intros F0 sp a H0 H1 H8 Ha. unfold shad.
  assert (D1 : (F0 + 1567) / 8 <= (sp - 1) / 8) by (apply Z.div_le_mono; lia).
  assert (D2 : (sp - 1) / 8 + 1 = sp / 8).
  { apply Z.mod_divide in H8; [| lia]. destruct H8 as (q & ->).
    replace (q * 8 - 1) with ((q - 1) * 8 + 7) by lia. rewrite Z.div_add_l by lia. rewrite Z.div_mul by lia.
    change (7 / 8) with 0. lia. }
  assert (D3 : sp / 8 <= a / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

Lemma zsh_agree' : forall (m m' : mem) a, m' (wa (shad a)) = m (wa (shad a)) -> zshR asegs m a 1 -> zshR asegs m' a 1.
Proof.
  intros m m' a E (H0 & H1 & H). split; [exact H0|]. split; [exact H1|]. intros i Hi. cbn in Hi.
  assert (i = 0%nat) by lia. subst i. rewrite <- (H 0%nat Hi). unfold mrd.
  replace (shad a + Z.of_nat 0) with (shad a) by lia. rewrite E. reflexivity.
Qed.

(** frameAX's keep, as an agreement and a writability keep *)
Lemma agree_of_frameAX : forall {St : Type} (c : rcX) (s s' : St) m m' sp X (P : Z -> Prop),
  frameAX c s s' m m' sp X -> (forall x, P x -> 0 <= x < 2 ^ 64 /\ keptAX c (bv_unsigned sp) x /\ outside X x) ->
  agree_on P m m' /\ wkeep P m m'.
Proof.
  intros St c s s' m m' sp X P (F1 & _) HP. split.
  - intros w Hw. destruct (HP _ Hw) as (R & K & O). destruct (F1 _ R K O) as [E _].
    unfold wa in E. rewrite Z_to_bv_bv_unsigned in E. exact E.
  - intros w Hw Hv. destruct (HP _ Hw) as (R & K & O). destruct (F1 _ R K O) as [_ W].
    unfold wa in W. rewrite Z_to_bv_bv_unsigned in W. exact (W Hv).
Qed.

(** ** 3. The crossing, the loop, the theorem *)
Section Tr4.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.
Hypothesis CF_DRV : LOOPMAX + COPYMAX + 4 * FUZZ_COST <= CREDIT_DRV.

(** road (A)'s driver allocator and the callees *)
Variable ptrD : Type.
Variable rmalloc : Z -> ubsan_halts.Spec.Monad.M PState (option ptrD).
Variable rfree : ptrD -> ubsan_halts.Spec.Monad.M PState unit.
Variable paddr : ptrD -> Z.
Hypothesis MALL : malloc_implA RT ps_so rmalloc paddr.
Hypothesis MCPY : memcpy_evtA RT.
Hypothesis VPR : vprintf_emit0_implA RT OUT_rep ERR_rep IO_FP ps_so set_so_ps.
Hypothesis FREE : free_implA RT ps_so rfree paddr.
Hypothesis FRN : free_null_evtA RT.

(** the harness model (road (A)'s effects / zlib calls) and its contract (DrvCallA r7's rfuzz_one_stmtA) *)
Variable ptrE : Type.
Variable e : rt_eff (@ubsan_halts.Spec.Monad.M PState) ptrE.
Variable z : rt_zc (@ubsan_halts.Spec.Monad.M PState) ptrE.
Variable addr : ptrE -> Z.
Variable fuel : nat.
Variable rt_ff5 : rts RT -> Z.
Variable rt_slot5 : rts RT -> Z -> Prop.
(** r1 (asan r12): the class-5 flag byte of a slot *)
Variable rt_flag5 : rts RT -> Z -> Z.
(** r3 (asan r13, condition 3): envAX's conjunct 30's runtime parameter (DrvEnvA r4) *)
Variable rt_allowB : rts RT -> Prop.
Variable cstk : rt_callee -> Z.
Variable hstk : rt_hcallee -> Z.
Variable fcstk : Z.
Variable fsstk : Z.
Hypothesis FUZZ : @rfuzz_one_stmtA PState ptrE e z addr (rts RT) (ART RT) (rt_live RT) (rt_frames RT) (rt_sp0 RT) (rt_ceil RT)
                    rt_ff5 rt_slot5 client_static rt_flag5 rt_allowB cstk hstk fcstk fsstk.
(** the model's leaf facts (DrvMstA.Mst_rt_fuzz_one at the instance; rt_fuzz_one ends in ret 0) *)
Hypothesis FZ_SO : forall d s r s', mleaf (rt_fuzz_one e z fuel d) s r s' -> ps_so s' = ps_so s.
Hypothesis FZ_R0 : forall d s r s', mleaf (rt_fuzz_one e z fuel d) s r s' -> r = 0.

(** the runtime laws the crossing reads (named; the R2 list) *)
Hypothesis ART_sha : forall Σ m, ART RT Σ m -> sha_consts m.
Hypothesis ART_live_place : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) ->
  RTA_SEGTOP <= p /\ p + n <= rt_sp0 RT Σ - STACK_WIN_X /\ apart_shA (p, p + n).
Hypothesis ART_ff5_slot : forall Σ m, ART RT Σ m -> rt_frames RT Σ = [] -> rt_slot5 Σ (rt_ff5 Σ).
(* r1 (G7): DrvEnvA r3's L2, envAX's conjuncts 19 / 21 as they read *)
Hypothesis ART_slot_place : forall Σ m f, ART RT Σ m -> rt_slot5 Σ f ->
  ((RTA_SEGTOP <= f /\ f + rta_ff_cls <= shad 0) \/ SHTOP <= f) /\ f + rta_ff_cls <= rt_sp0 RT Σ - STACK_WIN_X
  /\ (shad f + rta_ff_sh <= f \/ f + rta_ff_cls <= shad f).
(* r3 (asan r13): conjunct 30 at the driver's state (DrvEnvA r4) *)
Hypothesis ART_allowB : forall Σ m, ART RT Σ m -> rt_allowB Σ.
Hypothesis ART_live_ff_apart : forall Σ m p n f, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> rt_slot5 Σ f ->
  p + n <= f \/ f + rta_ff_cls <= p.
(** r1 (asan r12): a slot's flag byte lies with the runtime's fake-stack metadata (RtEnvAXLaws' ART_flag_place, as
    it reads there, at RT: one discharge at RT_B serves both) *)
Hypothesis ART_flag_place : forall Σ m f, ART RT Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= rt_sp0 RT Σ - STACK_WIN_X
  /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (rt_live RT Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).
(** L4: the handed-out fake frames are a function of the memory *)
Hypothesis ART_fs_det : forall Σ1 Σ2 m, ART RT Σ1 m -> ART RT Σ2 m -> rt_frames RT Σ1 = rt_frames RT Σ2.
(** L3: with the stack's shadow zero above the ceiling, the virtual shadow resets *)
Hypothesis ART_vsh_reset : forall Σ m, ART RT Σ m ->
  (forall a, rt_ceil RT Σ <= a -> a + 8 <= USTACK_TOP -> a mod 8 = 0 -> zshR asegs m a 1) ->
  exists Σ', ART RT Σ' m /\ rt_vsh RT Σ' = [] /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ
             /\ rt_sp0 RT Σ' = rt_sp0 RT Σ.
(** the instance's callee stack budgets fit the driver's room below its sp *)
Hypothesis CSTK : forall k, 0 <= cstk k <= LOFIT - 1792.
Hypothesis HSTK : forall h, 0 <= hstk h <= LOFIT - 1792.
Hypothesis FCSTK : 0 <= fcstk <= LOFIT - 1792.
Hypothesis FSSTK : 0 <= fsstk <= LOFIT - 1792.
(** r14 (        , envAX r14's conjuncts 31 / 32 at the harness call): the runtime's stack origin is one
    constant of the run (RTBA: rt_sp0 = l_sp0 LAY, rtba_lay), and the driver's LIB is W5A's LIB_A (A5InstA:
    LIB := LIB_A, so LIB_A_of is the identity there) *)
Variable SP0 : Z.
Hypothesis ART_sp0 : forall Σ m, ART RT Σ m -> rt_sp0 RT Σ = SP0.
Hypothesis LIB_A_of : forall m, LIB m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.L_libA.LIB_A m.

Definition fzA (d : list Z) : ubsan_halts.Spec.Monad.M PState Z := rt_fuzz_one e z fuel d.

Lemma CLXN_FP_static4 : forall x, CLXN_FP IO_FP x -> client_static x.
Proof using IO_img.
  intros x [Hx|[Hx|[Hx|[Hx|Hx]]]].
  - exact (proj1 (IO_img _ Hx)).
  - exact (proj1 (LIB_img _ Hx)).
  - apply drv_cell_static. right; left. exact Hx.
  - apply drv_cell_static. right; right; left. exact Hx.
  - apply drv_cell_static. right; right; right. exact Hx.
Qed.

Lemma CLXN_FP_not_incb : forall x, CLXN_FP IO_FP x -> x <> IN_CB.
Proof using IO_img XENV_img XTR.
  intros x Hx E. subst x. pose proof XTR as (_ & _ & _ & INFP).
  destruct Hx as [Hx|[Hx|[Hx|[Hx|Hx]]]].
  - exact (not_in_ranges_of_outside _ _ (proj1 (proj2 (proj2 (XENV_img _ INFP)))) Hx).
  - exact (not_in_ranges_of_outside _ _ (proj2 (proj2 (proj2 (XENV_img _ INFP)))) Hx).
  - apply (proj1 (proj2 (XENV_img _ INFP))). right; left. exact Hx.
  - apply (proj1 (proj2 (XENV_img _ INFP))). right; right; left. exact Hx.
  - apply (proj1 (proj2 (XENV_img _ INFP))). right; right; right. exact Hx.
Qed.

(** TCTXL at a new runtime state and memory: the facts that move, the rest kept *)
Lemma TCTXL_move : forall (XE XE' : mem -> Prop) (Σ Σ' : rts RT) so so' usp buf cap plen d owned lo payload
    c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m',
  TCTXL RT OUT_rep ERR_rep LIB XE Σ so usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m ->
  ART RT Σ' m' -> mem_inv asegs m' -> CLXN OUT_rep ERR_rep LIB XE' so' m' -> stk asegs m' lo (usp - 160) ->
  rt_sp0 RT Σ' - STACK_WIN <= lo -> incl (tr_live plen owned buf cap) (rt_live RT Σ') -> rt_frames RT Σ' = [] ->
  rt_vsh RT Σ' = [] ->
  agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m' -> agree_on (fun x => d <= x < d + plen) m m' ->
  TCTXL RT OUT_rep ERR_rep LIB XE' Σ' so' usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m'.
Proof.
  intros XE XE' Σ Σ' so so' usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m'
    (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & R1 & R2 & R3 & R4 & B16 & UT & INC & ND & FRS & VS & PL & PB & BP & P0 & P1 & CAP)
    ART1 MI1 CLX1 ST1 R1' INC' FRS' VS' AG AGD.
  split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|].
  split; [apply (main_frame_agree_nw m m' usp _ _ _ _ _ _ _ _ FR0); eapply agree_sub; [exact AG|]; intros x Hx; cbv beta in *; lia|].
  split; [apply (tr_frame_agree_nw m m' _ _ _ _ _ _ _ _ _ _ TF0); eapply agree_sub; [exact AG|]; intros x Hx; cbv beta in *; lia|].
  split; [exact ST1|]. split; [exact R1'|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
  split; [exact B16|]. split; [exact UT|]. split; [exact INC'|]. split; [exact ND|]. split; [exact FRS'|]. split; [exact VS'|].
  split; [exact PL|]. split; [exact PB|].
  split; [apply (bytes_at_agree asegs m m' _ _ BP); eapply agree_sub; [exact AGD|]; intros x Hx; cbv beta in *; lia|].
  split; [exact P0|]. split; [exact P1| exact CAP].
Qed.

(** *** The crossing: loop head -> tr_loop_top -> the harness -> the fuzz call's return *)
Lemma tr_crossA : forall (Σ : rts RT) (so : stdout_st) (usp buf cap plen d owned lo k : Z) (payload : list byte) (gp : word)
    (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state)
    (s : PState) (K : Z -> ubsan_halts.Spec.Monad.M PState Z) (Q : Z -> PState -> machine_state -> Prop),
  usp <= SP0 ->
  at_loopS RT OUT_rep ERR_rep XENV LIB Σ so usp buf cap plen d owned lo k payload gp c0 c1 c2 c3 c4 c5 c6 c7
    x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m ms ->
  d + plen + 8 <= lo -> ps_so s = so ->
  (forall (Σ' : rts RT) (m' : mem) (s' : PState) (ms' : machine_state),
     at_fret RT OUT_rep ERR_rep XENV XENV_FP LIB Σ' so usp buf cap plen d owned lo k payload gp c0 c1 c2 c3 c4 c5 c6 c7
       x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m' ms' ->
     ps_so s' = so -> ubsan_halts.Spec.Monad.implM asegs (K 0) s' Q ms') ->
  ubsan_halts.Spec.Monad.implM asegs (ubsan_halts.Spec.Monad.mbind (fzA (map bv_unsigned payload)) K) s Q ms.
Proof using AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR FUZZ FZ_SO FZ_R0 ART_sha ART_live_place
  ART_ff5_slot ART_slot_place ART_allowB ART_live_ff_apart ART_flag_place ART_fs_det ART_vsh_reset CSTK HSTK FCSTK FSSTK SP0 ART_sp0 LIB_A_of.
  intros Σ so usp buf cap plen d owned lo k payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m ms
    s K Q USP HL DL HS KONT.
  destruct HL as (HT & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s3 & t3 & t4 & t5 & t6 & F & fc & ->).
  pose proof HT as (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & LO1 & LO8 & LOF & LOS & B16 & UT & INC & ND & FRS & VS
                    & PL & PB & BP & P0 & P1 & CAP).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof XTR as ((_ & XATX) & XINCB & _ & INFP).
  pose proof (proj1 (XENV_img IN_CB INFP)) as CSI. pose proof (client_static_range _ CSI) as RGI.
  pose proof CLX0 as (_ & _ & X0 & _).
  assert (B16' : (usp - 160) mod 16 = 0).
  { apply Z.mod_divide; [lia|]. apply Z.mod_divide in B16; [| lia]. destruct B16 as (q & ->). exists (q - 10). lia. }
  assert (B8 : (usp - 160) mod 8 = 0).
  { pose proof B16' as B16c. apply Z.mod_divide in B16c; [| lia]. destruct B16c as (q & E). rewrite E.
    replace (q * 16) with ((2 * q) * 8) by lia. apply Z_mod_mult. }
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 160)) = usp - 160) by (apply unsigned_lit; ul).
  (* the payload: the copy (a live block) or the empty static *)
  assert (PAY : In (d, plen) (tr_live plen owned buf cap) \/ (plen = 0 /\ 0x10000 <= d < RTA_SEGTOP)).
  { destruct (Z.eq_dec plen 0) as [Z0|NZ].
    - right. destruct (P0 Z0) as [-> _]. split; [exact Z0| unfold TR_EMPTY, RTA_SEGTOP; lia].
    - left. rewrite (P1 ltac:(lia)). unfold tr_live. rewrite (proj2 (Z.eqb_neq plen 0) NZ). left. reflexivity. }
  assert (DPOS : 0 < d /\ (0 < plen -> RTA_SEGTOP <= d /\ apart_shA (d, d + plen)
                                         /\ (forall f, rt_slot5 Σ f -> d + plen <= f \/ f + rta_ff_cls <= d))).
  { destruct (Z.eq_dec plen 0) as [Z0|NZ].
    - destruct (P0 Z0) as [-> _]. split; [unfold TR_EMPTY; lia| intros HP; exfalso; lia].
    - rewrite (P1 ltac:(lia)).
      assert (IN : In (owned, plen) (rt_live RT Σ)).
      { apply INC. unfold tr_live. rewrite (proj2 (Z.eqb_neq plen 0) NZ). left. reflexivity. }
      pose proof (af_live_range RT AF Σ m owned plen ART0 IN) as (R1 & _).
      pose proof (ART_live_place Σ m owned plen ART0 IN) as (L1 & _ & L3).
      split; [lia| intros _; split; [exact L1| split; [exact L3|]]].
      intros f Hf. exact (ART_live_ff_apart Σ m owned plen f ART0 IN Hf). }
  (* the loop head: IN_CB := 1, then the call *)
  pose proof (tr_loop_top (usp - 160) ra gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d) a0 a1 a2 a3 a4 a5 a6 a7
                (Z_to_bv 64 owned) s3 (Z_to_bv 64 k) s8 s9 s10 s11 t3 t4 t5 t6 (Z_to_bv 8 0) F fc m (XINCB m X0) MI0) as W1.
  eapply ubsan_halts.Spec.Monad.implM_evt; [exact W1|]. clear W1.
  intros ms1 (m1 & -> & MU1 & WM1 & MI1 & IC1).
  assert (AG01 : agree_on (fun x => x <> IN_CB) m m1).
  { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [outside]. split; [lia| exact I]. }
  assert (AGF1 : agree_on (CLXN_FP IO_FP) m m1).
  { eapply agree_sub; [exact AG01|]. intros x Hx. exact (CLXN_FP_not_incb x Hx). }
  assert (CLX1 : CLXN OUT_rep ERR_rep LIB (XSUSP XENV XENV_FP) so m1).
  { apply (CLXN_keep OUT_rep ERR_rep IO_FP LIB OUT_loc ERR_loc LIB_loc _ _ so m m1 CLX0 AGF1 (wkeep_of_agree _ _ _ AGF1)).
    apply (XSUSP_set_XENV XENV XENV_FP XTR m m1 (Z_to_bv 8 1) X0); [| exact IC1].
    intros a (Ha & Hn). apply AG01. exact Hn. }
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 160) ART0); [ul| |exact WM1].
    intros a Ha. apply AG01. intros E. apply Ha. right; left. rewrite E. exact CSI. }
  assert (ST1 : stk asegs m1 lo (usp - 160)).
  { apply (stk_agree_nw asegs m m1 _ _ ST0). eapply agree_sub; [exact AG01|]. intros x Hx. cbv beta in *. ul. }
  assert (AGD1 : agree_on (fun x => d <= x < d + plen) m m1).
  { eapply agree_sub; [exact AG01|]. intros x Hx. cbv beta in *. destruct (Z.eq_dec plen 0) as [Z0|NZ]; [lia|].
    destruct DPOS as (_ & DP). destruct (DP ltac:(lia)) as (DS & _). intros E. subst x.
    unfold RTA_SEGTOP, SEGTOP_A in *. lia. }
  assert (BP1 : bytes_at asegs m1 d payload).
  { apply (bytes_at_agree asegs m m1 _ _ BP). eapply agree_sub; [exact AGD1|]. intros x Hx; cbv beta in *; lia. }
  pose proof (rt_ceil_nil RT Σ VS) as CE.
  (* the harness: DrvFuzzA r2's fuzz_call_drv at the driver's config *)
  assert (EF : Z_to_bv 64 e_fuzz = Z_to_bv 64 rta_entry_entry) by reflexivity.
  unfold entry_st. rewrite EF.
  eapply ubsan_halts.Spec.Monad.implM_bind.
  { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Lib.ITreeLeaf.implM_reach.
    exact (fuzz_call_drv e z addr RT AF rt_ff5 rt_slot5 client_static rt_flag5 rt_allowB ART_sha ART_live_place ART_ff5_slot ART_slot_place ART_allowB
             cstk hstk fcstk fsstk FUZZ fuel (Z_to_bv 64 RET_FUZZ) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2
             (Z_to_bv 64 plen) (Z_to_bv 64 d) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k)
             (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 s Σ (tr_live plen owned buf cap) lo d plen
             payload (drv_st IO_FP XENV_FP)
             ART1 MI1 ltac:(rewrite EU; exact ST1) ltac:(rewrite EU; ul) ltac:(unfold STACK_WIN_X, STACK_WIN, ASTK in *; lia) LO8 VS FRS
             INC ND (drv_st_27 IO_FP XENV_FP IO_img XENV_img) ltac:(unfold TP_A, TP_AX; reflexivity)
             (LIB_A_of m1 (proj1 (proj2 (proj2 (proj2 CLX1)))))
             ltac:(rewrite EU; rewrite (ART_sp0 Σ m1 ART1); lia) (fc_ok fc)
             ltac:(rewrite EU; exact B16') ltac:(rewrite EU; ul) ltac:(ul) ltac:(rewrite EU; ul)
             ltac:(intros kk; pose proof (CSTK kk); rewrite EU; ul) ltac:(intros hh; pose proof (HSTK hh); rewrite EU; ul)
             ltac:(rewrite EU; ul) ltac:(rewrite EU; ul)
             (proj1 DPOS) ltac:(lia) DL BP1 ltac:(rewrite PL; rewrite Nat2Z.id; reflexivity) PAY ltac:(lia)). }
  (* r1 (asan r12): the post's cells FC after F0 *)
  intros r s' ms2 ((t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m2 & F0 & FCs
                    & -> & FC' & EN2 & FRM2 & ZF2 & REL2 & G5 & F0P) & LEAF).
  pose proof (FZ_R0 _ _ _ _ LEAF) as R0. pose proof (FZ_SO _ _ _ _ LEAF) as SO2. subst r.
  rewrite (ret_pc_even RET_FUZZ) by lia.
  unfold drv_rc in EN2, FRM2, G5.
  destruct EN2 as (Σ2 & ART2 & MI2 & ST2 & LOSP2 & SEG2 & W02 & LC2 & CU2 & BU2 & INC2 & FRI2 & SHC2 & SD2 & STP2 & L82
                   & AO2 & AL2 & LL2 & _ & FFL2 & _ & SL2 & SB2 & ND2 & LOE2 & FCL2 & ST272 & TPA2 & FLG2).
  (* r1: conjuncts 19 / 21 (G7's disjunctions) are not read here; dropped, so no lia below case-splits them *)
  cbn [rcX_live rcX_b rcX_ff rcX_lo rcX_st rcX_flag map app] in *.
  rewrite EU in ST2, LOSP2, ZF2.
  (* G5's two arms: the config's slot with its cells (fake), or a frame in the free stack with none (real) *)
  assert (G5' : (F0 = rt_ff5 Σ /\ FCs = [(F0 + 2040, F0 + 2048); (rt_flag5 Σ (rt_ff5 Σ), rt_flag5 Σ (rt_ff5 Σ) + 1)])
                \/ (lo <= F0 /\ F0 + 1568 <= usp - 160 /\ FCs = [])).
  { destruct G5 as [(G5f & EC)|(G1 & G2 & G3)].
    - left. destruct G5f as (E0 & _ & _). cbn [rcX_ff] in E0. split; [exact E0| exact EC].
    - right. rewrite EU in G2. split; [exact G1| split; [exact G2| exact G3]]. }
  clear G5.
  (* r1 (G7): the harness frame lies below sp, and above the image: below the low shadow or above the shadow *)
  assert (FF0 : ((RTA_SEGTOP <= F0 /\ F0 + 1568 <= shad 0) \/ SHTOP <= F0) /\ F0 + 1568 <= usp - 160).
  { destruct G5' as [(E0 & _)|(G1 & G2 & _)].
    - subst F0. pose proof (ART_slot_place Σ m1 (rt_ff5 Σ) ART1 (ART_ff5_slot Σ m1 ART1 FRS)) as (S1 & S2 & _).
      unfold rta_ff_cls in *.
      split; [destruct S1 as [(S1a & S1b)|S1]; [left; split; lia| right; exact S1]| ul].
    - split; [right; lia| exact G2]. }
  destruct FF0 as (FF1 & FF2).
  assert (SHT : SHTOP = 0x800000000000 / 8 + SHB) by reflexivity.
  assert (SEGSH : RTA_SEGTOP < SHB) by (unfold RTA_SEGTOP, SHB; lia).
  assert (SH0 : shad 0 = SHB) by reflexivity.
  assert (SHTV : SHTOP <= usp - 160) by ul.
  pose proof (shad_lt_SHTOP 0 ltac:(unfold UTOP; lia)) as (SZ1 & SZ2).
  assert (FFS : RTA_SEGTOP <= F0) by (destruct FF1 as [(F1a & _)|F1]; lia).
  (* r1 (G7): the frame lies apart from the user-space shadow (below it, or above it); FF1's disjunction is then
     dropped, so no lia below case-splits it *)
  assert (FSH : forall y, SHB <= y < SHTOP -> y < F0 \/ F0 + 1568 <= y).
  { intros y Hy. destruct FF1 as [(F1a & F1b)|F1]; [right| left]; lia. }
  clear FF1.
  (* r1: the slot's cells (the fake arm's FC) miss the image, the stack above the floor, the live blocks and the
     user-space shadow: the flag word by L2 (the slot's class frame), the flag byte by ART_flag_place *)
  assert (OC : forall x, (0 <= x < RTA_SEGTOP \/ lo <= x \/ (exists p n, In (p, n) (rt_live RT Σ) /\ p <= x < p + n)
                          \/ (exists a, 0 <= a < UTOP /\ x = shad a)) -> outside FCs x).
  { intros x Hx. destruct G5' as [(E0 & ->)|(_ & _ & ->)]; [| exact I].
    pose proof (ART_ff5_slot Σ m1 ART1 FRS) as SL.
    pose proof (ART_slot_place Σ m1 (rt_ff5 Σ) ART1 SL) as (S1 & S2 & _).
    pose proof (ART_flag_place Σ m1 (rt_ff5 Σ) ART1 SL) as (FP1 & FP2 & FP3 & FP4 & _).
    assert (WL : rt_sp0 RT Σ - STACK_WIN_X <= lo) by (unfold STACK_WIN_X, STACK_WIN, ASTK in *; lia).
    subst F0. unfold apart_shA, rta_ff_cls in *. cbn [fst snd] in FP3. cbn [outside].
    (* each case destructs only the disjunctions it reads *)
    destruct Hx as [Hx|[Hx|[(p & n & Hin & Hx)|(a & Ha & ->)]]].
    - clear S1 FP3. split; [lia| split; [lia| exact I]].
    - clear S1 FP3. split; [lia| split; [lia| exact I]].
    - clear S1 FP3. pose proof (ART_live_ff_apart Σ m1 p n (rt_ff5 Σ) ART1 Hin SL) as LF. pose proof (FP4 p n Hin) as LP.
      unfold rta_ff_cls in LF.
      split; [destruct LF as [LF|LF]; lia| split; [destruct LP as [LP|LP]; lia| exact I]].
    - pose proof (shad_lt_top a Ha) as (A1 & A2).
      split; [destruct S1 as [(S1a & S1b)|S1]; lia| split; [destruct FP3 as [F3|F3]; lia| exact I]]. }
  assert (OUTST : forall x, 0 <= x < RTA_SEGTOP -> outside [sha_of F0 1568; (F0, F0 + 1568)] x).
  { intros x Hx. apply outside_ff; [lia| unfold UTOP; ul| lia|].
    left. pose proof (shad_lt_SHTOP F0 ltac:(unfold UTOP; ul)) as (S1 & _). lia. }
  assert (OUTSK : forall x, usp - 160 <= x < USTACK_TOP -> outside [sha_of F0 1568; (F0, F0 + 1568)] x).
  { intros x Hx. apply outside_ff; [lia| unfold UTOP; ul| lia|].
    right. pose proof (shad_lt_SHTOP (F0 + 1567) ltac:(unfold UTOP; ul)) as (_ & S2). lia. }
  (* r1: the config as the call's frame names it (drv_rc unfolded, with its flag byte) *)
  assert (KST : forall x, CLXN_FP IO_FP x \/ in_ranges XENV_FP x -> 0 <= x < 2 ^ 64
                  /\ keptAX (mkRcX (tr_live plen owned buf cap) UTOP (rt_ff5 Σ) lo (drv_st IO_FP XENV_FP)
                                   (rt_flag5 Σ (rt_ff5 Σ)))
                       (bv_unsigned (Z_to_bv 64 (usp - 160))) x
                  /\ outside ([sha_of F0 1568; (F0, F0 + 1568)] ++ FCs) x).
  { intros x Hx. assert (CS : client_static x) by (destruct Hx as [Hx|Hx]; [exact (CLXN_FP_static4 _ Hx)| exact (proj1 (XENV_img _ Hx))]).
    pose proof (client_static_range _ CS). split; [unfold SEGTOP_A in *; lia|].
    split; [right; right; left; exact (drv_st_cover IO_FP XENV_FP x Hx)|].
    apply outside_app_fs; [apply OUTST; unfold RTA_SEGTOP, SEGTOP_A in *; lia|].
    apply OC. left. unfold RTA_SEGTOP, SEGTOP_A in *. lia. }
  destruct (agree_of_frameAX _ _ _ _ _ _ _ _ FRM2 KST) as (AGS & WKS).
  assert (KSK : forall x, usp - 160 <= x < USTACK_TOP -> 0 <= x < 2 ^ 64
                  /\ keptAX (mkRcX (tr_live plen owned buf cap) UTOP (rt_ff5 Σ) lo (drv_st IO_FP XENV_FP)
                                   (rt_flag5 Σ (rt_ff5 Σ)))
                       (bv_unsigned (Z_to_bv 64 (usp - 160))) x
                  /\ outside ([sha_of F0 1568; (F0, F0 + 1568)] ++ FCs) x).
  { intros x Hx. split; [ul|]. split; [left; left; rewrite EU; lia|].
    apply outside_app_fs; [exact (OUTSK x Hx)| apply OC; right; left; lia]. }
  destruct (agree_of_frameAX _ _ _ _ _ _ _ (fun x => usp - 160 <= x < USTACK_TOP) FRM2 KSK) as (AGK & _).
  assert (KCP : forall x, d <= x < d + plen -> 0 <= x < 2 ^ 64
                  /\ keptAX (mkRcX (tr_live plen owned buf cap) UTOP (rt_ff5 Σ) lo (drv_st IO_FP XENV_FP)
                                   (rt_flag5 Σ (rt_ff5 Σ)))
                       (bv_unsigned (Z_to_bv 64 (usp - 160))) x
                  /\ outside ([sha_of F0 1568; (F0, F0 + 1568)] ++ FCs) x).
  { intros x Hx. assert (NZ : 0 < plen) by lia.
    destruct DPOS as (DP0 & DP). destruct (DP NZ) as (DS & AP & DFF).
    destruct PAY as [IN|(Z0 & _)]; [| lia].
    split; [unfold RTA_SEGTOP in DS; ul|]. split; [left; right; left; exists d, plen; split; [exact IN| lia]|].
    apply outside_app_fs;
      [| apply OC; right; right; left; exists d, plen; split; [apply INC; exact IN| lia]].
    apply outside_ff; [lia| unfold UTOP; ul| |].
    - destruct G5' as [(E0 & _)|(G1 & _)].
      + subst F0. destruct (DFF (rt_ff5 Σ) (ART_ff5_slot Σ m1 ART1 FRS)) as [D1|D1]; unfold rta_ff_cls in *; lia.
      + left. lia.
    - pose proof (shad_lt_SHTOP F0 ltac:(unfold UTOP; ul)) as (S1 & _).
      pose proof (shad_lt_SHTOP (F0 + 1567) ltac:(unfold UTOP; ul)) as (_ & S2).
      unfold apart_shA in AP. cbn [fst snd] in AP.
      destruct AP as [AP|AP]; [left; lia| right; lia]. }
  destruct (agree_of_frameAX _ _ _ _ _ _ _ (fun x => d <= x < d + plen) FRM2 KCP) as (AGC & _).
  (* the runtime state after the call: no frame (L4), the virtual shadow reset (L3) *)
  destruct REL2 as (Σr & ARTr & FRr).
  assert (FRS2 : rt_frames RT Σ2 = []) by (rewrite (ART_fs_det Σ2 Σr m2 ART2 ARTr); exact FRr).
  assert (ZS2 : forall a, rt_ceil RT Σ2 <= a -> a + 8 <= USTACK_TOP -> a mod 8 = 0 -> zshR asegs m2 a 1).
  { intros a H1 H2 H3. destruct (Z_lt_le_dec (a + 8) (usp - 160 + 1)) as [Hlt|Hge].
    - apply ZF2; [lia| lia| exact H3].
    - assert (HA : usp - 160 <= a) by lia.
      assert (Z1 : zshR asegs m1 a 1).
      { apply acc8_zshR; [exact H3|]. apply (af_acc_stack RT AF Σ m1 a 8 ART1); [ul| rewrite CE; lia]. }
      apply (zsh_agree' m1 m2 a); [| exact Z1].
      assert (KSH : forall x, x = shad a -> 0 <= x < 2 ^ 64
                      /\ keptAX (mkRcX (tr_live plen owned buf cap) UTOP (rt_ff5 Σ) lo (drv_st IO_FP XENV_FP)
                                       (rt_flag5 Σ (rt_ff5 Σ)))
                           (bv_unsigned (Z_to_bv 64 (usp - 160))) x
                      /\ outside ([sha_of F0 1568; (F0, F0 + 1568)] ++ FCs) x).
      { intros x ->. pose proof (shad_lt_SHTOP a ltac:(unfold UTOP; ul)) as (S1 & S2).
        split; [unfold SHB, USTACK_TOP in *; lia|].
        split; [right; left; exists a; split; [left; rewrite EU; lia| split; [unfold UTOP; ul| reflexivity]]|].
        apply outside_app_fs; [| apply OC; right; right; right; exists a; split; [unfold UTOP; ul| reflexivity]].
        (* r1 (G7): the stack's shadow lies above a frame below the low shadow, below one above the shadow *)
        apply outside_ff; [lia| unfold UTOP; ul| apply FSH; lia| right].
        exact (shad_above F0 (usp - 160) a ltac:(lia) FF2 B8 HA). }
      destruct (agree_of_frameAX _ _ _ _ _ _ _ (fun x => x = shad a) FRM2 KSH) as (AGH & _).
      unfold wa. apply AGH. rewrite unsigned_lit; [reflexivity|].
      pose proof (shad_lt_SHTOP a ltac:(unfold UTOP; ul)) as (S1 & S2). unfold SHB, USTACK_TOP in *. lia. }
  destruct (ART_vsh_reset Σ2 m2 ART2 ZS2) as (Σ3 & ART3 & VS3 & LV3 & FR3 & SP3).
  (* the driver's invariant, statics suspended, at the return *)
  assert (CLX2 : CLXN OUT_rep ERR_rep LIB (XSUSP XENV XENV_FP) so m2).
  { apply (CLXN_keep OUT_rep ERR_rep IO_FP LIB OUT_loc ERR_loc LIB_loc _ _ so m1 m2 CLX1).
    - eapply agree_sub; [exact AGS|]. intros x Hx. left. exact Hx.
    - eapply wkeep_sub; [exact WKS|]. intros x Hx. left. exact Hx.
    - apply (XSUSP_loc XENV XENV_FP XTR m1 m2 (proj1 (proj2 (proj2 CLX1)))).
      intros a Ha. apply AGS. right. exact Ha. }
  assert (HT2 : TCTXL RT OUT_rep ERR_rep LIB (XSUSP XENV XENV_FP) Σ3 so usp buf cap plen d owned lo payload
                  c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m2).
  { apply (TCTXL_move XENV (XSUSP XENV XENV_FP) Σ Σ3 so so usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7
             x0 x1 x2 x3 x4 x5 x6 x7 m m2 HT ART3 MI2 CLX2 ST2).
    - rewrite SP3. unfold STACK_WIN_X, STACK_WIN, ASTK in *. lia.
    - rewrite LV3. intros p Hp. apply INC2. exact Hp.
    - rewrite FR3. exact FRS2.
    - exact VS3.
    - apply (agree_trans _ m m1 m2); [eapply agree_sub; [exact AG01|]; intros x Hx; cbv beta in *; ul| exact AGK].
    - apply (agree_trans _ m m1 m2); [exact AGD1| exact AGC]. }
  apply (KONT Σ3 m2 s' _); [| rewrite SO2; exact HS].
  split; [exact HT2|].
  exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, s3, t3', t4', t5', t6', F', (mkFc fc' FC'). reflexivity.
Qed.

(** *** The loop, by induction on the calls left *)
Lemma rc_S : forall {Mo : Type -> Type} {ptr : Type} (ops : ZTarget.target_ops Mo ptr) (fz : list Z -> Mo Z) d n rc,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.run_calls_g ops fz d (S n) rc
  = ZTarget.bind ops (fz d) (fun rc' => ZTarget.bind ops (ZTarget.out_stdout ops
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.ZHarness.Zdecimal rc' ++ [10]))
                                          (fun _ =>
                               OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.run_calls_g
                                            ops fz d n rc')).
Proof. reflexivity. Qed.

Lemma tr_loopA : forall (n : nat) (Σ : rts RT) (so : stdout_st) (usp buf cap plen d owned lo : Z) (payload : list byte)
    (gp : word) (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state)
    (o : option ptrD) (s : PState),
  usp <= SP0 ->
  at_loopS RT OUT_rep ERR_rep XENV LIB Σ so usp buf cap plen d owned lo (Z.of_nat (S n)) payload gp c0 c1 c2 c3 c4 c5 c6 c7
    x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m ms ->
  (S n <= 4)%nat -> d + plen + 8 <= lo -> ps_so s = so ->
  (so = stdout_init \/ exists j, (j + S n < 500)%nat /\ so = so_lines j) ->
  (match o with None => plen = 0 /\ owned = 0 | Some q => paddr q = owned /\ 0 < plen end) ->
  ubsan_halts.Spec.Monad.implM asegs (loop_prog ptrD rmalloc rfree fzA (map bv_unsigned payload) (S n) o) s
    (fun r s' ms' => rtarget_run_postA RT OUT_rep ERR_rep XENV LIB usp buf cap gp x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11
                       c0 c1 c2 c3 c4 c5 c6 c7 r s' ms') ms.
Proof using AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR VPR FREE FRN FUZZ FZ_SO FZ_R0 ART_sha
  ART_live_place ART_ff5_slot ART_slot_place ART_allowB ART_live_ff_apart ART_flag_place ART_fs_det ART_vsh_reset CSTK HSTK FCSTK
  FSSTK SP0 ART_sp0 LIB_A_of.
  induction n as [|n IH]; intros Σ so usp buf cap plen d owned lo payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7
    s8 s9 s10 s11 m ms o s USP HL H4 DL HS Hso HO.
  - (* the last call: the crossing, the emit, then the tail *)
    unfold loop_prog. rewrite rc_S. cbn [ZTarget.bind ZTarget.ret ZTarget.out_stdout lopsD Target.ops].
    apply MonadX.implM_bind_assoc.
    apply (tr_crossA Σ so usp buf cap plen d owned lo _ payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7
             s8 s9 s10 s11 m ms s _ _ USP HL DL HS).
    intros Σ' m' s' ms' HF HS'. cbv beta.
    apply MonadX.implM_bind_assoc. cbv beta.
    change (Target.pieces_emit_of
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.ZHarness.Zdecimal 0 ++ [10])) with
      pieces_emit_0.
    apply (tr_emitA RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
             XTR VPR Σ' so usp buf cap plen d owned lo _ payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7
             s8 s9 s10 s11 m' ms' s' _ _ HF ltac:(lia) HS').
    + destruct Hso as [->|(j & Hj & ->)]; [left; reflexivity| right; exists j; split; [lia| reflexivity]].
    + intros m'' s'' ms'' SO'' [(K1 & _)|(K1 & HF'')]; [lia|].
      cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.run_calls_g ZTarget.ret lopsD
        Target.ops]. apply MonadX.implM_retb.
      apply (tr_tailA RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
               ptrD rfree paddr FREE FRN Σ' (emit0_next so) usp buf cap plen d owned lo payload gp c0 c1 c2 c3 c4 c5 c6 c7
               x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m'' ms'' o s'' HF'' SO'').
      * destruct Hso as [->|(j & Hj & ->)]; [exists 0%nat; split; [lia| reflexivity]|].
        exists (S j). split; [lia| apply emit0_next_lines'].
      * exact HO.
  - (* a call with more to come: the crossing, the emit, then the loop again *)
    unfold loop_prog. rewrite rc_S. cbn [ZTarget.bind ZTarget.ret ZTarget.out_stdout lopsD Target.ops].
    apply MonadX.implM_bind_assoc.
    apply (tr_crossA Σ so usp buf cap plen d owned lo _ payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7
             s8 s9 s10 s11 m ms s _ _ USP HL DL HS).
    intros Σ' m' s' ms' HF HS'. cbv beta.
    apply MonadX.implM_bind_assoc. cbv beta.
    change (Target.pieces_emit_of
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.ZHarness.Zdecimal 0 ++ [10])) with
      pieces_emit_0.
    apply (tr_emitA RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
             XTR VPR Σ' so usp buf cap plen d owned lo _ payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7
             s8 s9 s10 s11 m' ms' s' _ _ HF ltac:(lia) HS').
    + destruct Hso as [->|(j & Hj & ->)]; [left; reflexivity| right; exists j; split; [lia| reflexivity]].
    + intros m'' s'' ms'' SO'' [(K1 & HL'')|(K1 & _)]; [| lia].
      replace (Z.of_nat (S (S n)) - 1) with (Z.of_nat (S n)) in HL'' by lia.
      apply (IH Σ' (emit0_next so) usp buf cap plen d owned lo payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7
               s8 s9 s10 s11 m'' ms'' o s'' USP HL'' ltac:(lia) DL SO'').
      * destruct Hso as [->|(j & Hj & ->)]; [right; exists 0%nat; split; [lia| reflexivity]|].
        right. exists (S j). split; [lia| apply emit0_next_lines'].
      * exact HO.
Qed.

(** *** target_run's statement (DrvTRunA r1) for target_run_g over road (A)'s driver ops and the harness model *)
Theorem rtarget_run_A :
  rtarget_run_stmtA RT OUT_rep ERR_rep XENV LIB (fun cfg payload =>
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.target_run_g (lopsD ptrD rmalloc
    rfree) fzA payload [cfg]).
Proof using AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR CF_DRV MALL MCPY VPR FREE FRN FUZZ FZ_SO FZ_R0
  ART_sha ART_live_place ART_ff5_slot ART_slot_place ART_allowB ART_live_ff_apart ART_flag_place ART_fs_det ART_vsh_reset CSTK HSTK
  FCSTK FSSTK SP0 ART_sp0 LIB_A_of.
  intros Σ usp buf cap cp L pp plen c0b payload gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    c0 c1 c2 c3 c4 c5 c6 c7 F fc m s HP HS.
  (* r14: the driver's entry sp is at or below the stack origin (TPRE), which is the run's SP0 *)
  assert (USP : usp <= SP0)
    by (destruct HP as (HA0 & _ & _ & _ & _ & _ & _ & U0 & _); rewrite <- (ART_sp0 Σ m HA0); exact U0).
  apply (tr_proA RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR CF_DRV
           ptrD rmalloc rfree paddr MALL MCPY fzA Σ usp buf cap cp L pp plen c0b payload gp t0 t1 t2 a4 a5 a6 a7
           x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 c0 c1 c2 c3 c4 c5 c6 c7 F fc m s _ HP HS).
  intros Σ1 d owned lo o m1 s1 ms (HT & ra & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                                   & F1 & fc1 & ->) HS1 HO DL.
  pose proof (tr_calls_rangeA L c0b) as TCR.
  replace (Z.to_nat (tr_calls L c0b)) with (S (Z.to_nat (tr_calls L c0b) - 1)) by lia.
  apply (tr_loopA (Z.to_nat (tr_calls L c0b) - 1) Σ1 stdout_init usp buf cap plen d owned lo payload gp c0 c1 c2 c3 c4 c5 c6 c7
           x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 m1 _ o s1 USP).
  - split; [exact HT|].
    replace (Z.of_nat (S (Z.to_nat (tr_calls L c0b) - 1))) with (tr_calls L c0b) by lia.
    exists ra, t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', (Z_to_bv 64 cp), t3', t4', t5', t6', F1, fc1. reflexivity.
  - lia.
  - exact DL.
  - exact HS1.
  - left. reflexivity.
  - exact HO.
Qed.

(** ** r2 (R1 option 2,             ): the crossing, the loop and target_run at J.
    The walk-level judgment JM (W5D/ImplJA) in place of implM, the runtime state the ghost; the callees their J forms
    (DrvContractsJ's MALLOC / VPR / FREE; DrvFuzzA's rfuzz_one_stmtJ, whose post gives the ghost at the harness's
    return: fz_ghostJ).  After the harness the driver resets the virtual shadow at the GHOST (L3 at J,
    [ART_vsh_resetJ]: the reset state is accounted the same, its allowance and ARTM carried), and the walk moves its
    ghost there (ImplJAProofs.JM_ghost / GH_move).  L4 (ART_fs_det) is not needed at J: the ghost's frames come with
    fz_ghostJ. *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MALLJ : malloc_implJ step nexit silent MR RT ps_so rmalloc paddr.
Hypothesis VPRJ : vprintf_emit0_implJ step nexit silent MR RT OUT_rep ERR_rep IO_FP ps_so set_so_ps.
Hypothesis FREEJ : free_implJ step nexit silent MR RT ps_so rfree paddr.
(* r3 (errno (ii')): the instance statics without errno *)
Hypothesis FUZZJ : @rfuzz_one_stmtJ PState ptrE e z addr RT rt_ff5 rt_slot5
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.CstaticNeA.client_static_ne rt_flag5 rt_allowB
  cstk hstk
                     fcstk fsstk step nexit silent MR.
(** L3 at J: the reset runtime state is accounted as the old one (RT_B: vsh0 changes only l_vsh, which neither
    rtA_allow nor ARTM_A reads) *)
Hypothesis ART_vsh_resetJ : forall Σ m, ART RT Σ m ->
  (forall a, rt_ceil RT Σ <= a -> a + 8 <= USTACK_TOP -> a mod 8 = 0 -> zshR asegs m a 1) ->
  exists Σ', ART RT Σ' m /\ rt_vsh RT Σ' = [] /\ rt_live RT Σ' = rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ
             /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_allow RT Σ' = rt_allow RT Σ /\ (forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo)
             (* r4 (kfix-f1-r2, F3): the reset keeps the credit (RtbaVshJ r2) *)
             /\ rt_credit RT Σ' = rt_credit RT Σ.
Local Notation JMs := (JM step nexit silent MR RT (St := PState)).

Lemma tr_crossJ : forall (Σ : rts RT) (so : stdout_st) (usp buf cap plen d owned lo k : Z) (payload : list byte) (gp : word)
    (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state)
    (s : PState) (K : Z -> ubsan_halts.Spec.Monad.M PState Z) (Q : Z -> PState -> rts RT -> machine_state -> Prop),
  usp <= SP0 ->
  at_loopS RT OUT_rep ERR_rep XENV LIB Σ so usp buf cap plen d owned lo k payload gp c0 c1 c2 c3 c4 c5 c6 c7
    x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m ms ->
  d + plen + 8 <= lo -> ps_so s = so ->
  (* r4 (kfix-f1-r2, F3): TLOOP's credit and live room at the k calls still to go (W5D/A/D_trdefs l.208-209) *)
  1 <= k -> k * FUZZ_COST <= rt_credit RT Σ -> Z.of_nat (length (rt_live RT Σ)) + FUZZ_LEAK * k <= 10 ->
  (forall (Σ' : rts RT) (m' : mem) (s' : PState) (ms' : machine_state),
     at_fret RT OUT_rep ERR_rep XENV XENV_FP LIB Σ' so usp buf cap plen d owned lo k payload gp c0 c1 c2 c3 c4 c5 c6 c7
       x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m' ms' ->
     ps_so s' = so ->
     (k - 1) * FUZZ_COST <= rt_credit RT Σ' -> Z.of_nat (length (rt_live RT Σ')) + FUZZ_LEAK * (k - 1) <= 10 ->
     JMs (K 0) s' Q Σ' ms') ->
  JMs (ubsan_halts.Spec.Monad.mbind (fzA (map bv_unsigned payload)) K) s Q Σ ms.
Proof using AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR FUZZJ FZ_SO FZ_R0 ART_sha ART_live_place
  ART_ff5_slot ART_slot_place ART_allowB ART_live_ff_apart ART_flag_place ART_vsh_resetJ MR_mat CSTK HSTK FCSTK FSSTK SP0 ART_sp0 LIB_A_of.
  intros Σ so usp buf cap plen d owned lo k payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m ms
    s K Q USP HL DL HS K1 CRk LVk KONT.
  assert (FC0 : 0 <= FUZZ_COST) by (unfold FUZZ_COST; apply Z.pow_nonneg; lia).
  destruct HL as (HT & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s3 & t3 & t4 & t5 & t6 & F & fc & ->).
  pose proof HT as (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & LO1 & LO8 & LOF & LOS & B16 & UT & INC & ND & FRS & VS
                    & PL & PB & BP & P0 & P1 & CAP).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof XTR as ((_ & XATX) & XINCB & _ & INFP).
  pose proof (proj1 (XENV_img IN_CB INFP)) as CSI. pose proof (client_static_range _ CSI) as RGI.
  pose proof CLX0 as (_ & _ & X0 & _).
  assert (B16' : (usp - 160) mod 16 = 0).
  { apply Z.mod_divide; [lia|]. apply Z.mod_divide in B16; [| lia]. destruct B16 as (q & ->). exists (q - 10). lia. }
  assert (B8 : (usp - 160) mod 8 = 0).
  { pose proof B16' as B16c. apply Z.mod_divide in B16c; [| lia]. destruct B16c as (q & E). rewrite E.
    replace (q * 16) with ((2 * q) * 8) by lia. apply Z_mod_mult. }
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 160)) = usp - 160) by (apply unsigned_lit; ul).
  assert (PAY : In (d, plen) (tr_live plen owned buf cap) \/ (plen = 0 /\ 0x10000 <= d < RTA_SEGTOP)).
  { destruct (Z.eq_dec plen 0) as [Z0|NZ].
    - right. destruct (P0 Z0) as [-> _]. split; [exact Z0| unfold TR_EMPTY, RTA_SEGTOP; lia].
    - left. rewrite (P1 ltac:(lia)). unfold tr_live. rewrite (proj2 (Z.eqb_neq plen 0) NZ). left. reflexivity. }
  assert (DPOS : 0 < d /\ (0 < plen -> RTA_SEGTOP <= d /\ apart_shA (d, d + plen)
                                         /\ (forall f, rt_slot5 Σ f -> d + plen <= f \/ f + rta_ff_cls <= d))).
  { destruct (Z.eq_dec plen 0) as [Z0|NZ].
    - destruct (P0 Z0) as [-> _]. split; [unfold TR_EMPTY; lia| intros HP; exfalso; lia].
    - rewrite (P1 ltac:(lia)).
      assert (IN : In (owned, plen) (rt_live RT Σ)).
      { apply INC. unfold tr_live. rewrite (proj2 (Z.eqb_neq plen 0) NZ). left. reflexivity. }
      pose proof (af_live_range RT AF Σ m owned plen ART0 IN) as (R1 & _).
      pose proof (ART_live_place Σ m owned plen ART0 IN) as (L1 & _ & L3).
      split; [lia| intros _; split; [exact L1| split; [exact L3|]]].
      intros f Hf. exact (ART_live_ff_apart Σ m owned plen f ART0 IN Hf). }
  pose proof (tr_loop_top (usp - 160) ra gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d) a0 a1 a2 a3 a4 a5 a6 a7
                (Z_to_bv 64 owned) s3 (Z_to_bv 64 k) s8 s9 s10 s11 t3 t4 t5 t6 (Z_to_bv 8 0) F fc m (XINCB m X0) MI0) as W1.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W1|]. clear W1.
  intros ms1 (m1 & -> & MU1 & WM1 & MI1 & IC1).
  assert (AG01 : agree_on (fun x => x <> IN_CB) m m1).
  { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [outside]. split; [lia| exact I]. }
  assert (AGF1 : agree_on (CLXN_FP IO_FP) m m1).
  { eapply agree_sub; [exact AG01|]. intros x Hx. exact (CLXN_FP_not_incb x Hx). }
  assert (CLX1 : CLXN OUT_rep ERR_rep LIB (XSUSP XENV XENV_FP) so m1).
  { apply (CLXN_keep OUT_rep ERR_rep IO_FP LIB OUT_loc ERR_loc LIB_loc _ _ so m m1 CLX0 AGF1 (wkeep_of_agree _ _ _ AGF1)).
    apply (XSUSP_set_XENV XENV XENV_FP XTR m m1 (Z_to_bv 8 1) X0); [| exact IC1].
    intros a (Ha & Hn). apply AG01. exact Hn. }
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 160) ART0); [ul| |exact WM1].
    intros a Ha. apply AG01. intros E. apply Ha. right; left. rewrite E. exact CSI. }
  assert (ST1 : stk asegs m1 lo (usp - 160)).
  { apply (stk_agree_nw asegs m m1 _ _ ST0). eapply agree_sub; [exact AG01|]. intros x Hx. cbv beta in *. ul. }
  assert (AGD1 : agree_on (fun x => d <= x < d + plen) m m1).
  { eapply agree_sub; [exact AG01|]. intros x Hx. cbv beta in *. destruct (Z.eq_dec plen 0) as [Z0|NZ]; [lia|].
    destruct DPOS as (_ & DP). destruct (DP ltac:(lia)) as (DS & _). intros E. subst x.
    unfold RTA_SEGTOP, SEGTOP_A in *. lia. }
  assert (BP1 : bytes_at asegs m1 d payload).
  { apply (bytes_at_agree asegs m m1 _ _ BP). eapply agree_sub; [exact AGD1|]. intros x Hx; cbv beta in *; lia. }
  pose proof (rt_ceil_nil RT Σ VS) as CE.
  assert (EF : Z_to_bv 64 e_fuzz = Z_to_bv 64 rta_entry_entry) by reflexivity.
  unfold entry_st. rewrite EF.
  eapply JM_bind.
  { apply JM_reach.
    exact (fuzz_call_drvJ e z addr RT AF rt_ff5 rt_slot5
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5D.CstaticNeA.client_static_ne rt_flag5
      rt_allowB ART_sha ART_live_place ART_ff5_slot ART_slot_place ART_allowB
             cstk hstk fcstk fsstk step nexit silent MR FUZZJ fuel (Z_to_bv 64 RET_FUZZ) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2
             (Z_to_bv 64 plen) (Z_to_bv 64 d) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k)
             (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 s Σ (tr_live plen owned buf cap) lo d plen
             payload (drv_st IO_FP XENV_FP)
             ART1 MI1 ltac:(rewrite EU; exact ST1) ltac:(rewrite EU; ul) ltac:(unfold STACK_WIN_X, STACK_WIN, ASTK in *; lia) LO8 VS FRS
             INC ND (drv_st_27_ne IO_FP XENV_FP IO_img XENV_img) ltac:(unfold TP_A, TP_AX; reflexivity)
             (LIB_A_of m1 (proj1 (proj2 (proj2 (proj2 CLX1)))))
             ltac:(rewrite EU; rewrite (ART_sp0 Σ m1 ART1); lia) (fc_ok fc)
             ltac:(rewrite EU; exact B16') ltac:(rewrite EU; ul) ltac:(ul) ltac:(rewrite EU; ul)
             ltac:(intros kk; pose proof (CSTK kk); rewrite EU; ul) ltac:(intros hh; pose proof (HSTK hh); rewrite EU; ul)
             ltac:(rewrite EU; ul) ltac:(rewrite EU; ul)
             (proj1 DPOS) ltac:(lia) DL BP1 ltac:(rewrite PL; rewrite Nat2Z.id; reflexivity) PAY ltac:(lia)
             (* r3 (F1): the jal at         sets ra =        ; the driver's s0 here is plen (<= 2^29), below sp *)
             ltac:(reflexivity)
             ltac:(unfold
               OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.R_unwind_chain.fp_stop; left;
               rewrite EU;
                   rewrite (unsigned_lit plen) by lia; unfold STACK_WIN_X, STACK_WIN, ASTK in *; lia)
             (* r4 (kfix-f1-r2, F3): the credit and the live room, from TLOOP's at k >= 1 *)
             ltac:(clear - K1 CRk; unfold FUZZ_COST in *; lia) ltac:(unfold FUZZ_LEAK in LVk; lia)). }
  (* the ghost at the return (fz_ghostJ), and (r4) the harness's credit / live post *)
  intros r s' Σg ms2 (((t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m2 & F0 & FCs
                    & -> & FC' & EN2 & FRM2 & ZF2 & REL2 & G5 & F0P) & (ARTg & INCg & FRg & SPg & CEg) & CRg & LVg) & LEAF).
  cbn [ms_mem] in ARTg.
  pose proof (FZ_R0 _ _ _ _ LEAF) as R0. pose proof (FZ_SO _ _ _ _ LEAF) as SO2. subst r.
  rewrite (ret_pc_even RET_FUZZ) by lia.
  unfold drv_rc in EN2, FRM2, G5, INCg.
  destruct EN2 as (Σ2 & ART2 & MI2 & ST2 & LOSP2 & SEG2 & W02 & LC2 & CU2 & BU2 & INC2 & FRI2 & SHC2 & SD2 & STP2 & L82
                   & AO2 & AL2 & LL2 & _ & FFL2 & _ & SL2 & SB2 & ND2 & LOE2 & FCL2 & ST272 & TPA2 & FLG2).
  cbn [rcX_live rcX_b rcX_ff rcX_lo rcX_st rcX_flag map app] in *.
  rewrite EU in ST2, LOSP2, ZF2.
  assert (G5' : (F0 = rt_ff5 Σ /\ FCs = [(F0 + 2040, F0 + 2048); (rt_flag5 Σ (rt_ff5 Σ), rt_flag5 Σ (rt_ff5 Σ) + 1)])
                \/ (lo <= F0 /\ F0 + 1568 <= usp - 160 /\ FCs = [])).
  { destruct G5 as [(G5f & EC)|(G1 & G2 & G3)].
    - left. destruct G5f as (E0 & _ & _). cbn [rcX_ff] in E0. split; [exact E0| exact EC].
    - right. rewrite EU in G2. split; [exact G1| split; [exact G2| exact G3]]. }
  clear G5.
  assert (FF0 : ((RTA_SEGTOP <= F0 /\ F0 + 1568 <= shad 0) \/ SHTOP <= F0) /\ F0 + 1568 <= usp - 160).
  { destruct G5' as [(E0 & _)|(G1 & G2 & _)].
    - subst F0. pose proof (ART_slot_place Σ m1 (rt_ff5 Σ) ART1 (ART_ff5_slot Σ m1 ART1 FRS)) as (S1 & S2 & _).
      unfold rta_ff_cls in *.
      split; [destruct S1 as [(S1a & S1b)|S1]; [left; split; lia| right; exact S1]| ul].
    - split; [right; lia| exact G2]. }
  destruct FF0 as (FF1 & FF2).
  assert (SHT : SHTOP = 0x800000000000 / 8 + SHB) by reflexivity.
  assert (SEGSH : RTA_SEGTOP < SHB) by (unfold RTA_SEGTOP, SHB; lia).
  assert (SH0 : shad 0 = SHB) by reflexivity.
  assert (SHTV : SHTOP <= usp - 160) by ul.
  pose proof (shad_lt_SHTOP 0 ltac:(unfold UTOP; lia)) as (SZ1 & SZ2).
  assert (FFS : RTA_SEGTOP <= F0) by (destruct FF1 as [(F1a & _)|F1]; lia).
  assert (FSH : forall y, SHB <= y < SHTOP -> y < F0 \/ F0 + 1568 <= y).
  { intros y Hy. destruct FF1 as [(F1a & F1b)|F1]; [right| left]; lia. }
  clear FF1.
  assert (OC : forall x, (0 <= x < RTA_SEGTOP \/ lo <= x \/ (exists p n, In (p, n) (rt_live RT Σ) /\ p <= x < p + n)
                          \/ (exists a, 0 <= a < UTOP /\ x = shad a)) -> outside FCs x).
  { intros x Hx. destruct G5' as [(E0 & ->)|(_ & _ & ->)]; [| exact I].
    pose proof (ART_ff5_slot Σ m1 ART1 FRS) as SL.
    pose proof (ART_slot_place Σ m1 (rt_ff5 Σ) ART1 SL) as (S1 & S2 & _).
    pose proof (ART_flag_place Σ m1 (rt_ff5 Σ) ART1 SL) as (FP1 & FP2 & FP3 & FP4 & _).
    assert (WL : rt_sp0 RT Σ - STACK_WIN_X <= lo) by (unfold STACK_WIN_X, STACK_WIN, ASTK in *; lia).
    subst F0. unfold apart_shA, rta_ff_cls in *. cbn [fst snd] in FP3. cbn [outside].
    destruct Hx as [Hx|[Hx|[(p & n & Hin & Hx)|(a & Ha & ->)]]].
    - clear S1 FP3. split; [lia| split; [lia| exact I]].
    - clear S1 FP3. split; [lia| split; [lia| exact I]].
    - clear S1 FP3. pose proof (ART_live_ff_apart Σ m1 p n (rt_ff5 Σ) ART1 Hin SL) as LF. pose proof (FP4 p n Hin) as LP.
      unfold rta_ff_cls in LF.
      split; [destruct LF as [LF|LF]; lia| split; [destruct LP as [LP|LP]; lia| exact I]].
    - pose proof (shad_lt_top a Ha) as (A1 & A2).
      split; [destruct S1 as [(S1a & S1b)|S1]; lia| split; [destruct FP3 as [F3|F3]; lia| exact I]]. }
  assert (OUTST : forall x, 0 <= x < RTA_SEGTOP -> outside [sha_of F0 1568; (F0, F0 + 1568)] x).
  { intros x Hx. apply outside_ff; [lia| unfold UTOP; ul| lia|].
    left. pose proof (shad_lt_SHTOP F0 ltac:(unfold UTOP; ul)) as (S1 & _). lia. }
  assert (OUTSK : forall x, usp - 160 <= x < USTACK_TOP -> outside [sha_of F0 1568; (F0, F0 + 1568)] x).
  { intros x Hx. apply outside_ff; [lia| unfold UTOP; ul| lia|].
    right. pose proof (shad_lt_SHTOP (F0 + 1567) ltac:(unfold UTOP; ul)) as (_ & S2). lia. }
  assert (KST : forall x, CLXN_FP IO_FP x \/ in_ranges XENV_FP x -> 0 <= x < 2 ^ 64
                  /\ keptAX (mkRcX (tr_live plen owned buf cap) UTOP (rt_ff5 Σ) lo (drv_st IO_FP XENV_FP)
                                   (rt_flag5 Σ (rt_ff5 Σ)))
                       (bv_unsigned (Z_to_bv 64 (usp - 160))) x
                  /\ outside ([sha_of F0 1568; (F0, F0 + 1568)] ++ FCs) x).
  { intros x Hx. assert (CS : client_static x) by (destruct Hx as [Hx|Hx]; [exact (CLXN_FP_static4 _ Hx)| exact (proj1 (XENV_img _ Hx))]).
    pose proof (client_static_range _ CS). split; [unfold SEGTOP_A in *; lia|].
    split; [right; right; left; exact (drv_st_cover IO_FP XENV_FP x Hx)|].
    apply outside_app_fs; [apply OUTST; unfold RTA_SEGTOP, SEGTOP_A in *; lia|].
    apply OC. left. unfold RTA_SEGTOP, SEGTOP_A in *. lia. }
  destruct (agree_of_frameAX _ _ _ _ _ _ _ _ FRM2 KST) as (AGS & WKS).
  assert (KSK : forall x, usp - 160 <= x < USTACK_TOP -> 0 <= x < 2 ^ 64
                  /\ keptAX (mkRcX (tr_live plen owned buf cap) UTOP (rt_ff5 Σ) lo (drv_st IO_FP XENV_FP)
                                   (rt_flag5 Σ (rt_ff5 Σ)))
                       (bv_unsigned (Z_to_bv 64 (usp - 160))) x
                  /\ outside ([sha_of F0 1568; (F0, F0 + 1568)] ++ FCs) x).
  { intros x Hx. split; [ul|]. split; [left; left; rewrite EU; lia|].
    apply outside_app_fs; [exact (OUTSK x Hx)| apply OC; right; left; lia]. }
  destruct (agree_of_frameAX _ _ _ _ _ _ _ (fun x => usp - 160 <= x < USTACK_TOP) FRM2 KSK) as (AGK & _).
  assert (KCP : forall x, d <= x < d + plen -> 0 <= x < 2 ^ 64
                  /\ keptAX (mkRcX (tr_live plen owned buf cap) UTOP (rt_ff5 Σ) lo (drv_st IO_FP XENV_FP)
                                   (rt_flag5 Σ (rt_ff5 Σ)))
                       (bv_unsigned (Z_to_bv 64 (usp - 160))) x
                  /\ outside ([sha_of F0 1568; (F0, F0 + 1568)] ++ FCs) x).
  { intros x Hx. assert (NZ : 0 < plen) by lia.
    destruct DPOS as (DP0 & DP). destruct (DP NZ) as (DS & AP & DFF).
    destruct PAY as [IN|(Z0 & _)]; [| lia].
    split; [unfold RTA_SEGTOP in DS; ul|]. split; [left; right; left; exists d, plen; split; [exact IN| lia]|].
    apply outside_app_fs;
      [| apply OC; right; right; left; exists d, plen; split; [apply INC; exact IN| lia]].
    apply outside_ff; [lia| unfold UTOP; ul| |].
    - destruct G5' as [(E0 & _)|(G1 & _)].
      + subst F0. destruct (DFF (rt_ff5 Σ) (ART_ff5_slot Σ m1 ART1 FRS)) as [D1|D1]; unfold rta_ff_cls in *; lia.
      + left. lia.
    - pose proof (shad_lt_SHTOP F0 ltac:(unfold UTOP; ul)) as (S1 & _).
      pose proof (shad_lt_SHTOP (F0 + 1567) ltac:(unfold UTOP; ul)) as (_ & S2).
      unfold apart_shA in AP. cbn [fst snd] in AP.
      destruct AP as [AP|AP]; [left; lia| right; lia]. }
  destruct (agree_of_frameAX _ _ _ _ _ _ _ (fun x => d <= x < d + plen) FRM2 KCP) as (AGC & _).
  (* the ghost's zero stack shadow above its ceiling, then L3 at J *)
  assert (ZS2 : forall a, rt_ceil RT Σg <= a -> a + 8 <= USTACK_TOP -> a mod 8 = 0 -> zshR asegs m2 a 1).
  { intros a H1 H2 H3. destruct (Z_lt_le_dec (a + 8) (usp - 160 + 1)) as [Hlt|Hge].
    - apply ZF2; [lia| lia| exact H3].
    - assert (HA : usp - 160 <= a) by lia.
      assert (Z1 : zshR asegs m1 a 1).
      { apply acc8_zshR; [exact H3|]. apply (af_acc_stack RT AF Σ m1 a 8 ART1); [ul| rewrite CE; lia]. }
      apply (zsh_agree' m1 m2 a); [| exact Z1].
      assert (KSH : forall x, x = shad a -> 0 <= x < 2 ^ 64
                      /\ keptAX (mkRcX (tr_live plen owned buf cap) UTOP (rt_ff5 Σ) lo (drv_st IO_FP XENV_FP)
                                       (rt_flag5 Σ (rt_ff5 Σ)))
                           (bv_unsigned (Z_to_bv 64 (usp - 160))) x
                      /\ outside ([sha_of F0 1568; (F0, F0 + 1568)] ++ FCs) x).
      { intros x ->. pose proof (shad_lt_SHTOP a ltac:(unfold UTOP; ul)) as (S1 & S2).
        split; [unfold SHB, USTACK_TOP in *; lia|].
        split; [right; left; exists a; split; [left; rewrite EU; lia| split; [unfold UTOP; ul| reflexivity]]|].
        apply outside_app_fs; [| apply OC; right; right; right; exists a; split; [unfold UTOP; ul| reflexivity]].
        apply outside_ff; [lia| unfold UTOP; ul| apply FSH; lia| right].
        exact (shad_above F0 (usp - 160) a ltac:(lia) FF2 B8 HA). }
      destruct (agree_of_frameAX _ _ _ _ _ _ _ (fun x => x = shad a) FRM2 KSH) as (AGH & _).
      unfold wa. apply AGH. rewrite unsigned_lit; [reflexivity|].
      pose proof (shad_lt_SHTOP a ltac:(unfold UTOP; ul)) as (S1 & S2). unfold SHB, USTACK_TOP in *. lia. }
  destruct (ART_vsh_resetJ Σg m2 ARTg ZS2) as (Σ3 & ART3 & VS3 & LV3 & FR3 & SP3 & AL3 & AM3 & CR3).
  assert (CLX2 : CLXN OUT_rep ERR_rep LIB (XSUSP XENV XENV_FP) so m2).
  { apply (CLXN_keep OUT_rep ERR_rep IO_FP LIB OUT_loc ERR_loc LIB_loc _ _ so m1 m2 CLX1).
    - eapply agree_sub; [exact AGS|]. intros x Hx. left. exact Hx.
    - eapply wkeep_sub; [exact WKS|]. intros x Hx. left. exact Hx.
    - apply (XSUSP_loc XENV XENV_FP XTR m1 m2 (proj1 (proj2 (proj2 CLX1)))).
      intros a Ha. apply AGS. right. exact Ha. }
  assert (HT2 : TCTXL RT OUT_rep ERR_rep LIB (XSUSP XENV XENV_FP) Σ3 so usp buf cap plen d owned lo payload
                  c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m2).
  { apply (TCTXL_move XENV (XSUSP XENV XENV_FP) Σ Σ3 so so usp buf cap plen d owned lo payload c0 c1 c2 c3 c4 c5 c6 c7
             x0 x1 x2 x3 x4 x5 x6 x7 m m2 HT ART3 MI2 CLX2 ST2).
    - rewrite SP3. unfold STACK_WIN_X, STACK_WIN, ASTK in *. lia.
    - rewrite LV3. intros p Hp. apply INCg. exact Hp.
    - rewrite FR3. exact FRg.
    - exact VS3.
    - apply (agree_trans _ m m1 m2); [eapply agree_sub; [exact AG01|]; intros x Hx; cbv beta in *; ul| exact AGK].
    - apply (agree_trans _ m m1 m2); [exact AGD1| exact AGC]. }
  (* the walk's ghost moves to the reset state *)
  apply (JM_ghost step nexit silent MR RT (K 0) s' Q Σg Σ3 _ (fun c0 HGc => GH_move RT Σg Σ3 _ c0 AL3 AM3 HGc)).
  apply (KONT Σ3 m2 s' _); [| rewrite SO2; exact HS| rewrite CR3; clear - CRk CRg; nia| rewrite LV3; unfold FUZZ_LEAK in *; lia].
  split; [exact HT2|].
  exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, s3, t3', t4', t5', t6', F', (mkFc fc' FC'). reflexivity.
Qed.

Lemma tr_loopJ : forall (n : nat) (Σ : rts RT) (so : stdout_st) (usp buf cap plen d owned lo : Z) (payload : list byte)
    (gp : word) (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state)
    (o : option ptrD) (s : PState),
  usp <= SP0 ->
  at_loopS RT OUT_rep ERR_rep XENV LIB Σ so usp buf cap plen d owned lo (Z.of_nat (S n)) payload gp c0 c1 c2 c3 c4 c5 c6 c7
    x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m ms ->
  (S n <= 4)%nat -> d + plen + 8 <= lo -> ps_so s = so ->
  (so = stdout_init \/ exists j, (j + S n < 500)%nat /\ so = so_lines j) ->
  (match o with None => plen = 0 /\ owned = 0 | Some q => paddr q = owned /\ 0 < plen end) ->
  (* r4 (kfix-f1-r2, F3): TLOOP's credit and live room at the S n calls still to go *)
  Z.of_nat (S n) * FUZZ_COST <= rt_credit RT Σ -> Z.of_nat (length (rt_live RT Σ)) + FUZZ_LEAK * Z.of_nat (S n) <= 10 ->
  JMs (loop_prog ptrD rmalloc rfree fzA (map bv_unsigned payload) (S n) o) s
    (fun r s' Σ' ms' => rtarget_run_postJ RT OUT_rep ERR_rep XENV LIB usp buf cap gp x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11
                          c0 c1 c2 c3 c4 c5 c6 c7 r s' Σ' ms') Σ ms.
Proof using AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR VPRJ FREEJ FRN FUZZJ FZ_SO FZ_R0 ART_sha
  ART_live_place ART_ff5_slot ART_slot_place ART_allowB ART_live_ff_apart ART_flag_place ART_vsh_resetJ MR_mat CSTK HSTK FCSTK
  FSSTK SP0 ART_sp0 LIB_A_of.
  induction n as [|n IH]; intros Σ so usp buf cap plen d owned lo payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7
    s8 s9 s10 s11 m ms o s USP HL H4 DL HS Hso HO CRn LVn.
  - unfold loop_prog. rewrite rc_S. cbn [ZTarget.bind ZTarget.ret ZTarget.out_stdout lopsD Target.ops].
    apply JM_bind_assoc.
    apply (tr_crossJ Σ so usp buf cap plen d owned lo _ payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7
             s8 s9 s10 s11 m ms s _ _ USP HL DL HS ltac:(lia) CRn LVn).
    intros Σ' m' s' ms' HF HS' _ _. cbv beta.
    apply JM_bind_assoc. cbv beta.
    change (Target.pieces_emit_of
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.ZHarness.Zdecimal 0 ++ [10])) with
      pieces_emit_0.
    apply (tr_emitJ RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
             XTR step nexit silent MR MR_mat VPRJ Σ' so usp buf cap plen d owned lo _ payload gp c0 c1 c2 c3 c4 c5 c6 c7
             x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m' ms' s' _ _ HF ltac:(lia) HS').
    + destruct Hso as [->|(j & Hj & ->)]; [left; reflexivity| right; exists j; split; [lia| reflexivity]].
    + intros m'' s'' ms'' SO'' [(K1 & _)|(K1 & HF'')]; [lia|].
      cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.run_calls_g ZTarget.ret lopsD
        Target.ops]. apply JM_retb.
      apply (tr_tailJ RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
               ptrD rfree paddr FRN step nexit silent MR MR_mat FREEJ Σ' (emit0_next so) usp buf cap plen d owned lo payload
               gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m'' ms'' o s'' HF'' SO'').
      * destruct Hso as [->|(j & Hj & ->)]; [exists 0%nat; split; [lia| reflexivity]|].
        exists (S j). split; [lia| apply emit0_next_lines'].
      * exact HO.
  - unfold loop_prog. rewrite rc_S. cbn [ZTarget.bind ZTarget.ret ZTarget.out_stdout lopsD Target.ops].
    apply JM_bind_assoc.
    apply (tr_crossJ Σ so usp buf cap plen d owned lo _ payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7
             s8 s9 s10 s11 m ms s _ _ USP HL DL HS ltac:(lia) CRn LVn).
    intros Σ' m' s' ms' HF HS' CR' LV'. cbv beta.
    replace (Z.of_nat (S (S n)) - 1) with (Z.of_nat (S n)) in CR', LV' by lia.
    apply JM_bind_assoc. cbv beta.
    change (Target.pieces_emit_of
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.ZHarness.Zdecimal 0 ++ [10])) with
      pieces_emit_0.
    apply (tr_emitJ RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
             XTR step nexit silent MR MR_mat VPRJ Σ' so usp buf cap plen d owned lo _ payload gp c0 c1 c2 c3 c4 c5 c6 c7
             x0 x1 x2 x3 x4 x5 x6 x7 s8 s9 s10 s11 m' ms' s' _ _ HF ltac:(lia) HS').
    + destruct Hso as [->|(j & Hj & ->)]; [left; reflexivity| right; exists j; split; [lia| reflexivity]].
    + intros m'' s'' ms'' SO'' [(K1 & HL'')|(K1 & _)]; [| lia].
      replace (Z.of_nat (S (S n)) - 1) with (Z.of_nat (S n)) in HL'' by lia.
      apply (IH Σ' (emit0_next so) usp buf cap plen d owned lo payload gp c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7
               s8 s9 s10 s11 m'' ms'' o s'' USP HL'' ltac:(lia) DL SO'').
      * destruct Hso as [->|(j & Hj & ->)]; [right; exists 0%nat; split; [lia| reflexivity]|].
        right. exists (S j). split; [lia| apply emit0_next_lines'].
      * exact HO.
      * exact CR'.
      * exact LV'.
Qed.

(** target_run's statement at J (W5D/DrvTRunJ) for target_run_g over road (A)'s driver ops and the harness model *)
Theorem rtarget_run_J :
  rtarget_run_stmtJ step nexit silent MR RT OUT_rep ERR_rep XENV LIB
    (fun cfg payload => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5P.P.Target_rt.target_run_g
      (lopsD ptrD rmalloc rfree) fzA payload [cfg]).
Proof using AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR CF_DRV MALLJ MCPY VPRJ FREEJ FRN FUZZJ FZ_SO
  FZ_R0 ART_sha ART_live_place ART_ff5_slot ART_slot_place ART_allowB ART_live_ff_apart ART_flag_place ART_vsh_resetJ MR_mat CSTK
  HSTK FCSTK FSSTK SP0 ART_sp0 LIB_A_of.
  intros Σ usp buf cap cp L pp plen c0b payload gp t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    c0 c1 c2 c3 c4 c5 c6 c7 F fc m s HP HS.
  (* r14: the driver's entry sp is at or below the stack origin (TPRE), which is the run's SP0 *)
  assert (USP : usp <= SP0)
    by (destruct HP as (HA0 & _ & _ & _ & _ & _ & _ & U0 & _); rewrite <- (ART_sp0 Σ m HA0); exact U0).
  apply (tr_proJ RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img XTR CF_DRV
           ptrD rmalloc rfree paddr MCPY fzA step nexit silent MR MR_mat MALLJ Σ usp buf cap cp L pp plen c0b payload gp
           t0 t1 t2 a4 a5 a6 a7 x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 c0 c1 c2 c3 c4 c5 c6 c7 F fc m s _ HP HS).
  intros Σ1 d owned lo o m1 s1 ms (HT & ra & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                                   & F1 & fc1 & ->) HS1 HO DL CRL LVL.
  pose proof (tr_calls_rangeA L c0b) as TCR.
  replace (Z.to_nat (tr_calls L c0b)) with (S (Z.to_nat (tr_calls L c0b) - 1)) by lia.
  apply (tr_loopJ (Z.to_nat (tr_calls L c0b) - 1) Σ1 stdout_init usp buf cap plen d owned lo payload gp c0 c1 c2 c3 c4 c5 c6 c7
           x0 x1 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 m1 _ o s1 USP).
  - split; [exact HT|].
    replace (Z.of_nat (S (Z.to_nat (tr_calls L c0b) - 1))) with (tr_calls L c0b) by lia.
    exists ra, t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', (Z_to_bv 64 cp), t3', t4', t5', t6', F1, fc1. reflexivity.
  - lia.
  - exact DL.
  - exact HS1.
  - left. reflexivity.
  - exact HO.
  (* r4 (kfix-f1-r2, F3): tr_proJ r2's credit and live room at k = tr_calls L c0b *)
  - replace (Z.of_nat (S (Z.to_nat (tr_calls L c0b) - 1))) with (tr_calls L c0b) by lia. exact CRL.
  - replace (Z.of_nat (S (Z.to_nat (tr_calls L c0b) - 1))) with (tr_calls L c0b) by lia. exact LVL.
Qed.
End Tr4.
