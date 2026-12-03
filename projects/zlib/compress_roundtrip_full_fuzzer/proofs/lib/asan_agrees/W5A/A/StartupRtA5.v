(*                    (            , the class-5 start-up fact for       's RTA -> RT_B lift at main).
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
   ART_B (g-residue's W5AB/RT_B) = ART_A + no frames + the class-5 fake-stack metadata at FSB.  ART_A's fs_rep covers
   classes 0 / 2 / 1 only, so the lift needs, at main's memory and for main's own Σ, the class-5 metadata at its
   initial value fs0_init 5 = (hint 0, 512 flags 0):  [C5 Σ m] := fs_cls_rep_v (l_FSB (lay Σ)) 5 (fs0_init 5) m, i.e.
   the hint word FSB+40 holds 0, the 512 flag bytes at fl_base FSB 5 are 0, and every class-5 frame (2048 B at
   frame_addr FSB 5 p) and its shadow (256 B) are writable.
   1. [rim_fs5]: C5 at the start-up state (sigma0, mH FULL model A'), from the same hs_fs_ok checks rim_fs_v reads for
      classes 0 / 2 / 1 (hs_fs_ok is part of every hole state's hs_rt_ok): the hint and flags in the zero ranges
      [FSB, FSB+0x58) and [FSB+0x1000, FSB+0xb09000), the frames' shadow in [shad FSB+0x1200, shad FSB+0x161200).
   2. [RTA5] = RTA with ART strengthened by C5 (every other field RTA's own, so ASTA / sigma0_ok / the allow list are
      RTA's by conversion).  HandoffA.hs_start is generic in RT, so START at RTA5 is the old proof with Hart paired
      with rim_fs5 ([hs_start_rt5]); [start_startm5] unpacks it to STARTM at RTA plus C5 for STARTM's own Σ and ms.
   3. [startup_rtAH_target_tidc5]: StartupRtAI.startup_rtAH_target_tidc with MAIN also given [C5 Σ (ms_mem ms)] and
      (1b,                     , AF_DRV's start-up witness) [drv_consts (ms_mem ms)], and T_NIL for ONE valid tid
      (         ); tidc itself is unchanged (StartupRtAI, not edited).
   Header: only StartupRtAI is Required (it loads everything); the rest is Import.  R5 (      ) put 9 W5A/A texts into
   live that c13 also holds, so a user-level Require of one of them is ambiguous in every c13 twin until the re-base.
   The target image is named only as Tgt_compress_roundtrip_full_fuzzer_asan.M.*, never by its logical path, so the
   text is the same over c13 (TaskSpecification.Problems) and over c14 (ProcessOversight,             's retarget). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Canon Stdio.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.StartupRtAI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_iface.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_iodefs.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_xdefs.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.PropExec.
Local Instance sa5_fx : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.PropExec.FPState := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.PropExec.fx0.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.SpinAlg.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AgentLib.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AsanAcct.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanAcctImages.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AxSymExec3.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AxSymExec3Sound.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.AxSymRun3.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanCore.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlan.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanSound2.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanPlanImages.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanInit.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanTablesA.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanNodesIface.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanNodesMmA.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanNodesMmB.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.SumsAsanClose.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanNodesStartX.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanNodesStartXAsan.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanSmearA.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanHeapSortA.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanStartup.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.AS.AsanStartupCertRz.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffKit.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffStart.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffImage.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffArgv.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffCLX.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffA.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_fs_defs.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_state.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_rep.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_init.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_init_mem.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffRT.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffLIB.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.TopA_start.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.StartupRtACert.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.HandoffSTARTM.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.StartupRtA.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.StartupRtAM.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.StartupRtAH.
Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.StartupRtAI.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.
(* kitfix4 alias stage: Module DMH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1 expanded *)

(** ** 1. The class-5 metadata at the start-up state *)

Definition C5 (Σ : rtsA) (m : mem) : Prop := fs_cls_rep_v (l_FSB (lay Σ)) 5 (fs0_init 5) m.

Lemma rim_fs5 : forall (A : atable) (nx0 : nat) (LIMIT : Z) (SINV : env -> mem -> Prop) (argH : env -> word -> bool) (FS0 : Fs),
  (forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None) ->
  APS.hull_ok A ->
  (forall (E : env) (a : word), argH E a = true -> CEIL <= bv_unsigned a) ->
  forall (E : env) (ch : acs) (R : bvmap 5 word) (FULL : mem) (model : Model),
  APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model ->
  forall A' : list (Z * Z), (forall p : word, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true) ->
  hs_fs_ok ch = true -> C5 (sigma0 A E ch model) (mH FULL model A').
Proof.
  intros A nx0 LIMIT SINV argH FS0 SH HU AH E ch R FULL model HC A' HA' Hok.
  assert (Hz0 : sym_zero ch (eFSB ch) 0 0x58 = true)
    by (unfold hs_fs_ok in Hok; repeat rewrite Bool.andb_true_iff in Hok; tauto).
  assert (Hz1 : sym_zero ch (eFSB ch) 0x1000 0xb08000 = true)
    by (unfold hs_fs_ok in Hok; repeat rewrite Bool.andb_true_iff in Hok; tauto).
  assert (Hz2 : sym_zero ch (eFSBsh ch) 0x1200 0x160000 = true)
    by (unfold hs_fs_ok in Hok; repeat rewrite Bool.andb_true_iff in Hok; tauto).
  assert (Hal : fact_ok (kn ch) (KAlign (eFSB ch) 8) = true)
    by (unfold hs_fs_ok in Hok; repeat rewrite Bool.andb_true_iff in Hok; tauto).
  pose proof (fact_ok_sound _ _ _ _ _ (rim_know A nx0 LIMIT SINV argH FS0 E ch R FULL model HC) Hal) as HK.
  cbn [kentry_ok] in HK. destruct HK as [_ HK].
  assert (H8 : AX2S.uE E (eFSB ch) mod 8 = 0) by exact HK.
  destruct (sym_zero_sound A nx0 LIMIT SINV argH FS0 SH HU AH E ch R FULL model HC A' HA' _ _ _ Hz1) as (_ & B0 & B1 & _).
  change (2 ^ 47) with 140737488355328 in B1.
  assert (Hlt : AX2S.uE E (eFSB ch) < 2 ^ 48) by (change (2 ^ 48) with 281474976710656; lia).
  unfold C5, fs_cls_rep_v.
  change (l_FSB (lay (sigma0 A E ch model))) with (AX2S.uE E (eFSB ch)).
  cbn [fss_hint fss_flags fs0_init].
  change (Z.to_nat (NF 5)) with 512%nat.
  split; [|split].
  - (* the hint word at FSB+40 is 0 *)
    unfold fs_hintv.
    replace (AX2S.uE E (eFSB ch) + 8 * 5) with (AX2S.uE E (eFSB ch) + 0 + 40) by lia.
    apply (zero_cells A nx0 LIMIT SINV argH FS0 SH HU AH E ch R FULL model HC A' HA' (eFSB ch) 0 0x58 40 [C8 (Z_to_bv 64 0)] Hz0).
    + cbn [cells_wf cell_wf]. split; exact I.
    + lia.
    + cbn [cells_size csize]. lia.
    + reflexivity.
  - (* the 512 flag bytes at fl_base FSB 5 are 0 *)
    unfold fs_flags. rewrite map_repeat. unfold b8.
    replace (fl_base (AX2S.uE E (eFSB ch)) 5) with (AX2S.uE E (eFSB ch) + 0x1000 + 31744)
      by (unfold fl_base; change (flags_off 5) with 31744; lia).
    exact (zero_u8arr A nx0 LIMIT SINV argH FS0 SH HU AH E ch R FULL model HC A' HA' (eFSB ch) 0x1000 0xb08000 31744 512 Hz1
             ltac:(lia) ltac:(lia)).
  - (* every class-5 frame and its shadow is writable *)
    unfold fs_free_frames. intros p Hp _.
    change (NF 5) with 512 in Hp. change (fsz 5) with 2048.
    change (Z.to_nat 2048) with 2048%nat. change (Z.to_nat (2048 / 8)) with 256%nat.
    split.
    + exists (repeat (Z_to_bv 8 0) 2048).
      replace (frame_addr (AX2S.uE E (eFSB ch)) 5 p) with (AX2S.uE E (eFSB ch) + 0x1000 + (0x8000 + 5242880 + p * 2048))
        by (unfold frame_addr; change (fsz 5) with 2048; change (5 * 2 ^ 20) with 5242880; lia).
      apply (zero_cells A nx0 LIMIT SINV argH FS0 SH HU AH E ch R FULL model HC A' HA' (eFSB ch) 0x1000 0xb08000
               (0x8000 + 5242880 + p * 2048) [CB 2048 (repeat (Z_to_bv 8 0) 2048)] Hz1).
      * cbn [cells_wf cell_wf]. split; [apply repeat_length | exact I].
      * lia.
      * cbn [cells_size csize]. lia.
      * cbn [cells_bytes cbytes cells_size csize]. rewrite app_nil_r, Nat.add_0_r. reflexivity.
    + exists (repeat (Z_to_bv 8 0) 256).
      assert (Hsh : shad (frame_addr (AX2S.uE E (eFSB ch)) 5 p) = AX2S.uE E (eFSBsh ch) + 0x1200 + (0xA0000 + p * 256)).
      { rewrite (uE_eFSBsh A nx0 LIMIT SINV argH FS0 E ch R FULL model HC Hlt).
        unfold frame_addr. change (fsz 5) with 2048. change (5 * 2 ^ 20) with 5242880.
        replace (AX2S.uE E (eFSB ch) + 0x9000 + 5242880 + p * 2048) with (AX2S.uE E (eFSB ch) + (0x9000 + 5242880 + p * 2048))
          by lia.
        rewrite (shad_aligned_add _ _ H8) by lia.
        replace (0x9000 + 5242880 + p * 2048) with ((0x1200 + 0xA0000 + p * 256) * 8) by lia.
        rewrite Z.div_mul by lia. lia. }
      rewrite Hsh.
      apply (zero_cells A nx0 LIMIT SINV argH FS0 SH HU AH E ch R FULL model HC A' HA' (eFSBsh ch) 0x1200 0x160000
               (0xA0000 + p * 256) [CB 256 (repeat (Z_to_bv 8 0) 256)] Hz2).
      * cbn [cells_wf cell_wf]. split; [apply repeat_length | exact I].
      * lia.
      * cbn [cells_size csize]. lia.
      * cbn [cells_bytes cbytes cells_size csize]. rewrite app_nil_r, Nat.add_0_r. reflexivity.
Qed.

(** the pure class-5 facts of ART_B at the initial metadata, for       's lift *)
Lemma flags_ok5_init : flags_ok 5 (fss_flags (fs0_init 5)).
Proof.
  cbn [fss_flags fs0_init]. change (Z.to_nat (NF 5)) with 512%nat. split.
  - rewrite repeat_length. reflexivity.
  - apply Forall_forall. intros z Hz. apply repeat_spec in Hz. left. exact Hz.
Qed.

(** ** 1b. drv_consts at the start-up state (                  ,           s1: AF_DRV's start-up witness).
    drv_consts' four writable cells (the GOT entries of stderr / __stack_chk_guard / LLVMFuzzerInitialize and the stderr
    variable) and the shadow of its two read-only strings, read off the hole state exactly as HandoffLIB reads LIB_A:
    every start-up hole state knows them at these values ([HS_asan_drv], by computation), so no start-up step wrote
    them. *)
Definition DRV_RO_CELLS : list (Z * list cell) :=
  [(GOT_STDERR, [C8 (Z_to_bv 64 STDERR_VAR)]); (STDERR_VAR, [C8 (Z_to_bv 64 STDERR_FILE)]);
   (GOT_SSP, [C8 (Z_to_bv 64 SSP_GUARD)]); (GOT_LLVMINIT, [C8 (Z_to_bv 64 0)]);
   (shad (S_SHORT - 2), [CB 5 (repeat z8 5)]); (shad (S_OVER - 5), [CB 5 (repeat z8 5)]);
   (* r-cmp (       ,           s1): the bcmp cells (D_defs.cmp_cells), at their start-up values *)
   (CMP_FLAGS, [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]); (CMP_REALS, [C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_memcmp)); C8 (Z_to_bv 64 (symaddr Symbols.Asan.s_bcmp))])].

Definition hs_drv_ok (ch : acs) : bool := forallb (fun p => hs_cells ch (fst p) (snd p)) DRV_RO_CELLS.

Lemma drv_of_cells : forall m, Forall (fun p => ro_cells asegs m (fst p) (snd p)) DRV_RO_CELLS -> drv_consts m.
Proof.
  intros m H. rewrite Forall_forall in H.
  assert (E : forall a cs, In (a, cs) DRV_RO_CELLS -> ro_cells asegs m a cs) by (intros a cs Hi; exact (H (a, cs) Hi)).
  assert (S1 : ro_cells asegs m (shad (S_SHORT - 2)) [CB 5 (repeat z8 5)])
    by (apply E; unfold DRV_RO_CELLS; cbn [In]; repeat (first [left; reflexivity | right])).
  assert (S2 : ro_cells asegs m (shad (S_OVER - 5)) [CB 5 (repeat z8 5)])
    by (apply E; unfold DRV_RO_CELLS; cbn [In]; repeat (first [left; reflexivity | right])).
  destruct S1 as (_ & B1). destruct S2 as (_ & B2). cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
  (*                      (images v6, the G12 S_SHORT group): S_SHORT mod 8 = 2 now (it was 0), so S_SHORT - 2 is
     the 8-aligned start of its shadow run; the old run (at the shadow of S_SHORT minus 7) ended one granule short of
     S_SHORT + 31 *)
  pose proof (acc_zero_run asegs m (S_SHORT - 2) 5 ltac:(unfold S_SHORT; reflexivity) ltac:(unfold S_SHORT; lia) B1) as A1.
  pose proof (acc_zero_run asegs m (S_OVER - 5) 5 ltac:(unfold S_OVER; reflexivity) ltac:(unfold S_OVER; lia) B2) as A2.
  change (8 * Z.of_nat 5) with 40 in A1, A2.
  unfold drv_consts, stderr_cells.
  split; [split|split; [|split; [|split; [|split]]]].
  - apply E. unfold DRV_RO_CELLS. cbn [In]. repeat (first [left; reflexivity | right]).
  - apply E. unfold DRV_RO_CELLS. cbn [In]. repeat (first [left; reflexivity | right]).
  - apply E. unfold DRV_RO_CELLS. cbn [In]. repeat (first [left; reflexivity | right]).
  - apply E. unfold DRV_RO_CELLS. cbn [In]. repeat (first [left; reflexivity | right]).
  - apply (acc_sub asegs m (S_SHORT - 2) 40 S_SHORT 31 A1); lia.
  - apply (acc_sub asegs m (S_OVER - 5) 40 S_OVER 31 A2); lia.
  - (* r-cmp: the bcmp cells *)
    unfold cmp_cells. split; apply E; unfold DRV_RO_CELLS; cbn [In]; repeat (first [left; reflexivity | right]).
Qed.

Section DrvLib.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (FS0 : Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.

(** HandoffLIB.hs_lib_gen's argument for DRV_RO_CELLS *)
Theorem hs_drv_gen : forall A' : list (Z * Z),
  (forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb A' p = true) ->
  hs_drv_ok ch = true -> drv_consts (mH FULL model A').
Proof using A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC.
  intros A' HA' HT. unfold hs_drv_ok in HT. rewrite forallb_forall in HT.
  apply drv_of_cells. apply Forall_forall. intros p Hp.
  exact (hi_ro_cells A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok argH_high E ch R FULL model HC A' HA' _ _ (HT p Hp)).
Qed.
End DrvLib.

(** ** 2. RTA5: RTA with ART strengthened by C5 and drv_consts; START at RTA5 and STARTM at RTA + C5 + drv_consts *)

Definition RTA5 : rt_sig :=
  mkRTS rtsA (fun Σ m => ART_A Σ m /\ C5 Σ m /\ drv_consts m) ARTM_A rtA_live rtA_frames rtA_allow rtA_sp0 rtA_credit
    (fun Σ => l_vsh (lay Σ)).

(*                     (lps         ;    ; CALL B; the Dba2c-cert (the A twin of Db3c) certificate family): the 7706 launch (HandoffA's Section
   form: ph sp brk0 mbase inp draw with Hsp Hva Hve VLAUNCH LOK), START ... cwd (Hcwd, Hchan), the hole over the RUN's
   list (HandoffKit.hole_of_canon_run; main's premises read at the image-ROM twin with_rom (seg_rom asegs) c', the
   form AsmTopRtJ.main_realizes_run_atJ gives), and the start-up from AsanStartup.asan_startupF (the frame form) at
   the CONFIG_RSEQ flag r := kb_rseq (in_kernel inp).
   The certificate is a family of Section HYPOTHESES (Section StartupCert, TopA_start's StartupGen form) together with
   the three per-hole-state facts the hand-off reads (hs_all_ok, hs_drv_ok, the entry counts): the Dba2c-cert (the A twin of Db3c) certificate
   (AsanStartupCertRz) has its holes at RtSymsA.s_memset + 0, not at main, so hs_all_ok is false on its states
   (RESULT          r1).  When a certificate with its holes at main exists, startup_rtAH_target_tidc5 is
   startup_rtAH_target_tidc5_cert at it, with the three facts by vm_compute.
   REMOVED: HS_asan_drv (the old certificate's per-state check; now the Section hypothesis cHS_drv), the old-launch
   hs_start_rt5 / hs_hole_startm_spm5 / MAINspTC5 / topGz_holes_spTC5 / asan_startup_PHTC5_lim /
   startup_rtAH_target_tidc5 (restated below over the run; the closed top waits for the certificate). *)

Section StartRT5.
Variables (A : atable) (nx0 : nat) (LIMIT : Z) (fs : Fs).
Variables (ph : PhdrInfo) (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
Local Notation argv := (in_argv inp).
Local Notation envp := (in_envp inp).
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv argv.
Hypothesis Hve : valid_envp envp.
Hypothesis VLAUNCH : valid_launch inp.
Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp.
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis Hsegtop : img_hi A = SEGTOP_A.
Hypothesis Hshoff : shadow_off A = SHB.
Hypothesis Hlim : LIMIT = VMLIMIT.

#[local] Notation SINV := (SINV0 A ph sp brk0 mbase inp draw).
#[local] Notation argH := (argH0 sp inp draw).

Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH fs E ch R FULL model.
Hypothesis HT : hs_start_ok ch = true.
Hypothesis HTR : hs_rt_ok A ch = true.
Hypothesis HTD : hs_drv_ok ch = true.
Variable cwd : Fs.path.
Hypothesis Hcwd : m_cwd model = cwd.
Hypothesis Hchan : m_channel_reader model = true.

Variable LIB : mem -> Prop.
#[local] Notation Σ0 := (sigma0 A E ch model).
Hypothesis HLIB : LIB (mH FULL model (rtA_allow Σ0)).

(** HandoffRT.hs_start_rt at RTA5: the same START proof, with ART_A paired with the class-5 fact and drv_consts *)
Theorem hs_start_rt5 : START RTA5 OUT_repA ERR_repA XENVA LIB argv fs cwd (canon_cfg asegs R a_main FULL model).
Proof.
  pose proof (hsa_argH_high sp brk0 mbase inp draw Hsp Hva Hve LOK) as AH.
  destruct (rt_init_glue A nx0 LIMIT SINV argH fs SEGS_in_hull HULL_ok AH Hsegtop Hshoff Hlim E ch R FULL model HC HTR)
    as (Hallow & Hawf & Hminv & Hartm & Hsp0 & Hart & Hsig).
  assert (Hfs : hs_fs_ok ch = true)
    by (pose proof HTR as H; unfold hs_rt_ok in H; repeat rewrite Bool.andb_true_iff in H; tauto).
  pose proof (rim_fs5 A nx0 LIMIT SINV argH fs SEGS_in_hull HULL_ok AH E ch R FULL model HC (rtA_allow Σ0) Hallow Hfs) as H5.
  pose proof (hs_drv_gen A nx0 LIMIT SINV argH fs SEGS_in_hull HULL_ok AH E ch R FULL model HC (rtA_allow Σ0) Hallow HTD) as HD.
  pose proof (hsa_sp0 A nx0 LIMIT fs ph sp brk0 mbase inp draw Hsp Hva Hve LOK E ch R FULL model HC) as Husp.
  rewrite Husp in Hsp0, Hsig.
  exact (hs_start A nx0 LIMIT fs ph sp brk0 mbase inp draw Hsp Hva Hve VLAUNCH LOK SEGS_in_hull HULL_ok Hsegtop E ch R FULL
           model HC HT cwd Hcwd Hchan RTA5 LIB Σ0 Hallow Hawf Hminv Hartm Hsp0 (conj Hart (conj H5 HD)) Hsig HLIB).
Qed.

End StartRT5.

Section StartM5.
(** HandoffSTARTM.start_startm at RTA5: STARTM at RTA, plus C5 and drv_consts for STARTM's own Σ and ms *)
Lemma start_startm5 : forall (fs : Fs) (argv : list (list byte)) (cwd : Fs.path) (LIB : mem -> Prop) (c : config),
  START RTA5 OUT_repA ERR_repA XENVA LIB argv fs cwd c ->
  exists (Σ : rts RTA) (usp ap : Z) (ms : machine_state),
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM RTA OUT_repA ERR_repA XENVA LIB argv Σ usp ap ms /\ ASTA RTA Σ (PMfd fds0 fs) (eq ms) c
    /\ C5 Σ (ms_mem ms) /\ drv_consts (ms_mem ms).
Proof.
  intros fs argv cwd LIB c HS. unfold START in HS.
  destruct HS as (Σ & usp & ap & gp & t0 & t1 & t2 & s0 & s1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7
                  & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & HA & (Hart & H5 & HD) & Hinv & Hclx & Hargv & Hstk
                  & Hsig & Husp).
  exists Σ, usp, ap.
  eexists. split; [|split; [exact (ASTA_PMc_PM RTA5 Σ fds0 fs cwd _ c HA)|]].
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM.
    exists gp, t0, t1, t2, s0, s1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, F, fc, m.
    split; [reflexivity|].
    split; [exact Hart|]. split; [exact Hinv|]. split; [exact Hclx|]. split; [exact Hargv|].
    split; [exact Hstk|]. split; [exact Hsig|]. exact Husp.
  - split; [exact H5| exact HD].
Qed.
End StartM5.

Section StartH5.
Variables (A : atable) (nx0 : nat) (LIMIT : Z) (fs : Fs).
Variables (ph : PhdrInfo) (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
Local Notation argv := (in_argv inp).
Local Notation envp := (in_envp inp).
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv argv.
Hypothesis Hve : valid_envp envp.
Hypothesis VLAUNCH : valid_launch inp.
Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp.
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis Hsegtop : img_hi A = SEGTOP_A.
Hypothesis Hshoff : shadow_off A = SHB.
Hypothesis Hlim : LIMIT = VMLIMIT.

#[local] Notation SINV := (SINV0 A ph sp brk0 mbase inp draw).
#[local] Notation argH := (argH0 sp inp draw).

Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH fs E ch R FULL model.
Hypothesis HT : hs_start_ok ch = true.
Hypothesis HTR : hs_rt_ok A ch = true.
Hypothesis HTD : hs_drv_ok ch = true.
Variable cwd : Fs.path.
Hypothesis Hcwd : m_cwd model = cwd.
Hypothesis Hchan : m_channel_reader model = true.

Variable LIB : mem -> Prop.
#[local] Notation Σ0 := (sigma0 A E ch model).
Hypothesis HLIB : LIB (mH FULL model (rtA_allow Σ0)).

(**      the hole over the run's list asegs ++ vt, main given STARTM, ASTA at the image-ROM twin, the entry sp, the
    hole's model, C5 and drv_consts, at every config c' with the run's ROM *)
Theorem hs_hole_startm_spm5_run : forall (vt : list Segment) T,
  (forall (Σ : rts RTA) (usp ap : Z) (ms : machine_state) (c' : config),
     ms_rom (cfg_ms c') = seg_rom (asegs ++ vt) ->
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM RTA OUT_repA ERR_repA XENVA LIB argv Σ usp ap ms ->
     ASTA RTA Σ (PMfd fds0 fs) (eq ms) (with_rom (seg_rom asegs) c') ->
     bv_unsigned (vm_init_sp (m_vmmaps (cfg_model c'))) = bv_unsigned sp ->
     cfg_model c' = model ->
     C5 Σ (ms_mem ms) -> drv_consts (ms_mem ms) ->
     realizes (asegs ++ vt) c' T) ->
  srealizes (asegs ++ vt) (APS.cfg_of (asegs ++ vt) R a_main FULL model) T.
Proof using A nx0 LIMIT fs ph sp brk0 mbase inp draw Hsp Hva Hve VLAUNCH LOK SEGS_in_hull HULL_ok Hsegtop Hshoff Hlim E ch R FULL model HC HT HTR HTD cwd Hcwd Hchan LIB HLIB.
  intros vt T Hmain. unfold APS.cfg_of.
  apply (hole_of_canon_run asegs vt R a_main FULL model T
           (fun c => START RTA5 OUT_repA ERR_repA XENVA LIB argv fs cwd c /\ cfg_model c = model)).
  - split; [eapply hs_start_rt5; eassumption | reflexivity].
  - intros c' Hrom (HS & Hm).
    assert (Hm' : cfg_model c' = model) by exact Hm.
    destruct (start_startm5 fs argv cwd LIB _ HS) as (Σ & usp & ap & ms & HM & HA & H5 & HD).
    apply (Hmain Σ usp ap ms c' Hrom HM HA); [| exact Hm' | exact H5 | exact HD].
    rewrite Hm'. eapply hsa_sp0; eassumption.
Qed.
End StartH5.

(** ** 3. The start-up over the run's list, the certificate a family of Section hypotheses *)

Section StartupCert.
  Variable cIT0 : bool -> itab.
  Hypothesis cIT0_ok : forall r : bool, itab_sound ASEGS (cIT0 r).
  Variable cHS : bool -> nat -> option acs.
  Variable cplan : bool -> plan.
  Variable cshape : bool -> shape.
  Variables cKC0 cBFUEL cFUEL : bool -> nat.
  Hypothesis ccert : forall r : bool,
    check ASEGS (cIT0 r) ASAN_A NX0 AsanInit.LIMIT XN0 XE0 XB0 (cHS r) (cKC0 r) (cBFUEL r) (cFUEL r) None
          (asan_a_init r) (cplan r) = COk (cshape r).
  Hypothesis cshape_holes : forall r : bool, holes_only (cshape r) = true.
  Hypothesis ctidok : forall r : bool, tidok false false (cplan r) = true.
  (* the hand-off facts of every hole state: at main's entry with the checks the hand-off reads, the driver's
     constant cells, the entry counts *)
  Hypothesis cHS_ok : forall r h ch, cHS r h = Some ch -> hs_all_ok ch = true.
  Hypothesis cHS_drv : forall r h ch, cHS r h = Some ch -> hs_drv_ok ch = true.
  Hypothesis cHS_counts : forall r h ch, cHS r h = Some ch ->
    a_eager ch <= ENTRY_EAGER /\ a_totsz ch <= ENTRY_TOTSZ /\ (length (a_maps ch) <= ENTRY_MAPS)%nat.

Section StartupTC5.
  Variable T : word -> TSet.
  (*                (T_NIL line): ONE valid tid with [] in its set; the hole union's [] (the checker's HOLES_nil) is
     the only use *)
  Hypothesis T_NIL : exists t, tid_ok t /\ T t [].

  (** main's entry over the run's list (sp, mbase, inp fix the run's vDSO pair), at every config c' with the run's ROM,
      its premises read at the image-ROM twin, with the frame against [mo] and the tid lps picked *)
  Definition MAINspTC5 (sp mbase : word) (inp : ProcInput) (mo : Model) : Prop :=
    forall (t : word) (Σ : rts RTA) (usp ap : Z) (ms : machine_state) (c' : config),
      ms_rom (cfg_ms c') = seg_rom (run_segments asegs inp sp mbase) ->
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM RTA OUT_repA ERR_repA XENVA LIB_A (in_argv inp) Σ usp ap ms ->
      ASTA RTA Σ (PMfd fds0 (in_fs inp)) (eq ms) (with_rom (seg_rom asegs) c') ->
      bv_unsigned (vm_init_sp (m_vmmaps (cfg_model c'))) = bv_unsigned sp ->
      mstrip (cfg_model c') = mstrip mo -> m_tid (cfg_model c') = Some t -> tid_ok t ->
      entry_counts (cfg_model c') -> C5 Σ (ms_mem ms) -> drv_consts (ms_mem ms) ->
      realizes (run_segments asegs inp sp mbase) c' (T t).

  Lemma topGz_holes_spTC5 : forall (r : bool) (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw) (mo : Model),
    valid_sp sp -> valid_argv (in_argv inp) -> valid_envp (in_envp inp) -> valid_launch inp ->
    entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp -> m_channel_reader mo = true ->
    MAINspTC5 sp mbase inp mo ->
    holes_stmtF (SMF := MkStartModel mo tt) ASEGS (vdso_segments (in_kernel inp) sp mbase) ASAN_A NX0 AsanInit.LIMIT
      (cHS r) (SINV0 ASAN_A APH sp brk0 mbase inp draw) (argH0 sp inp draw) (HOLEST T) (in_fs inp).
  Proof.
    intros r sp brk0 mbase inp draw mo Hsp Hva Hve VLAUNCH LOK Hmc MAIN.
    intros h ch Hh E R FULL model HC Hst (t & Ht & Hok). cbn [sm_model] in Hst.
    destruct (cHS_counts r h ch Hh) as (C1 & C2 & C3).
    pose proof (cs_ok_entry_counts _ _ (in_fs inp) E ch R FULL model C1 C2 C3 HC) as Hcnt.
    pose proof (cHS_ok r h ch Hh) as HT. unfold hs_all_ok in HT.
    apply andb_prop in HT as [HT HTL]. apply andb_prop in HT as [HT HTR]. apply andb_prop in HT as [Hpc HTS].
    apply Z.eqb_eq in Hpc. rewrite Hpc. unfold HOLEST. rewrite Ht.
    assert (Hchan : m_channel_reader model = true) by (rewrite (mstrip_chan mo model Hst); exact Hmc).
    assert (HR : srealizes (ASEGS ++ vdso_segments (in_kernel inp) sp mbase)
                   (cfg_of (ASEGS ++ vdso_segments (in_kernel inp) sp mbase) R a_main FULL model) (T t)).
    { exact (hs_hole_startm_spm5_run ASAN_A NX0 AsanInit.LIMIT (in_fs inp) APH sp brk0 mbase inp draw Hsp Hva Hve VLAUNCH LOK
               asan_in_hull asan_hull_ok asan_segtop asan_shoff asan_lim E ch R FULL model HC HTS HTR (cHS_drv r h ch Hh)
               (m_cwd model) eq_refl Hchan LIB_A
               (hs_lib ASAN_A NX0 AsanInit.LIMIT _ _ (in_fs inp) asan_in_hull asan_hull_ok
                  (hsa_argH_high sp brk0 mbase inp draw Hsp Hva Hve LOK) E ch R FULL model HC HTL)
               (vdso_segments (in_kernel inp) sp mbase) (T t)
               (fun Σ usp ap ms c' Hrom HM HA Hi Hm H5 HD =>
                  MAIN t Σ usp ap ms c' Hrom HM HA Hi (eq_trans (f_equal mstrip Hm) Hst)
                       (eq_trans (f_equal m_tid Hm) Ht) Hok (eq_ind_r entry_counts Hcnt Hm) H5 HD)). }
    apply (srz_conseq _ _ (T t) _ HR).
    intros tr. exact (iff_sym (t_or_nil_eq _ (srealizes_nonempty _ _ _ HR) tr)).
  Qed.

  Theorem asan_startup_PHTC5_lim : forall lim, AsanInit.LIMIT <= lim -> forall en inp,
    valid_entry (mkImage ASEGS Tgt_compress_roundtrip_full_fuzzer_asan.M.init_pc APH) en inp -> valid_input_either inp ->
    MAINspTC5 (en_sp en) (en_mmap_base en) inp
      (cfg_model (init_config ASEGS Tgt_compress_roundtrip_full_fuzzer_asan.M.init_pc APH (en_sp en) (en_brk en)
                    (en_mmap_base en) (en_draw en) lim inp)) ->
    srealizes (run_segments ASEGS inp (en_sp en) (en_mmap_base en))
      (init_config (run_segments ASEGS inp (en_sp en) (en_mmap_base en)) Tgt_compress_roundtrip_full_fuzzer_asan.M.init_pc
                   APH (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp)
      (fun tr => exists t, tid_ok t /\ T t tr).
  Proof.
    intros lim Hlim en inp Hve Hvi MAIN.
    destruct en as [sp brk0 mbase draw]. cbn [en_sp en_brk en_mmap_base en_draw] in *.
    destruct Hvi as (Hva & Hvenv & _ & (Huid & _) & _ & _ & _ & Hsv & _ & VLAUNCH & Hchr & _).
    rewrite (valid_entry_sv48 _ _ _ Hsv) in Hve. destruct Hve as (Hsp & Hbrk & Hmb & _ & LOK).
    set (r := kb_rseq (in_kernel inp)).
    assert (HOLES_agree : forall h E E' ot fs', env_agree NX0 E E' -> HOLEST T h E ot fs' = HOLEST T h E' ot fs')
      by (intros; reflexivity).
    assert (HOLES_nil : forall h E ot fs', HOLEST T h E ot fs' []).
    { intros h E [t|] fs'; unfold HOLEST; [left; reflexivity | exists (Z_to_bv 64 1); split; [exact tid_ok_one | left; reflexivity]]. }
    assert (HOLES_union : forall h E fs', t_eq (HOLEST T h E None fs') (fun tr => exists t, tid_ok t /\ HOLEST T h E (Some t) fs' tr)).
    { intros h E fs' tr. unfold HOLEST. split; intros H; exact H. }
    pose proof (topGz_holes_spTC5 r sp brk0 mbase inp draw
                  (cfg_model (init_config ASEGS Tgt_compress_roundtrip_full_fuzzer_asan.M.init_pc APH sp brk0 mbase draw lim inp))
                  Hsp Hva Hvenv VLAUNCH LOK Hchr MAIN) as HOLES_soundF.
    pose proof (asan_startupF sp brk0 mbase inp draw lim Hlim Hsp Hbrk Hmb Hva Hvenv VLAUNCH LOK Huid (cIT0 r) (cIT0_ok r)
                  (cHS r) (cplan r) (cshape r) (cKC0 r) (cBFUEL r) (cFUEL r) (ccert r) (ctidok r)
                  (HOLEST T) HOLES_agree HOLES_nil HOLES_union HOLES_soundF) as RZ.
    apply (srz_conseq _ _ _ _ RZ).
    intros tr.
    pose proof (sd_holes_only (HOLEST T) t_nil (E0 ASAN_A APH sp brk0 mbase inp draw) None (in_fs inp)
                  (fun tr' => exists t, tid_ok t /\ t_or_nil (T t) tr') (cshape r)
                  (fun h tr' => iff_refl _) (cshape_holes r) tr) as Hsd.
    rewrite Hsd. split.
    + intros (t & Hok & [E | H]).
      * subst tr. destruct T_NIL as (t0 & Hok0 & H0). exists t0. split; [exact Hok0 | exact H0].
      * exists t. split; [exact Hok | exact H].
    + intros (t & Hok & H). exists t. split; [exact Hok | right; exact H].
  Qed.
End StartupTC5.

(** ** 4. The top over the run's list (certificate-parametric): StartupRtAI's counts, C5 and drv_consts handed to
    main, main in the main_realizes_run_atJ form (realizes over run_segments at c', premises at its image-ROM twin) *)

Theorem startup_rtAH_target_tidc5_cert : forall (T : ProcInput -> word -> TSet) en inp,
  (exists t, tid_ok t /\ T inp t []) ->
  valid_entry (mkImage Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments Tgt_compress_roundtrip_full_fuzzer_asan.M.init_pc Tgt_compress_roundtrip_full_fuzzer_asan.M.phdrs) en inp -> valid_input inp ->
  (forall (t : word) (Σ : rts RTA) (usp ap : Z) (ms : machine_state) (c' : config),
     ms_rom (cfg_ms c') = seg_rom (run_segments Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments inp (en_sp en) (en_mmap_base en)) ->
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvMainA1.STARTM RTA OUT_repA ERR_repA XENVA LIB_A (in_argv inp) Σ usp ap ms ->
     ASTA RTA Σ (fun _ => True) (eq ms) (with_rom (seg_rom Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments) c') ->
     m_fds (cfg_model c') = fds0 -> m_fs (cfg_model c') = in_fs inp ->
     alloc_top (m_vmmaps (cfg_model c')) = @alloc_ceiling (ceiling_of_sp (bv_unsigned (en_sp en))) ->
     mstrip (cfg_model c') = mstrip (TopLevel.mo0 Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments SanitizerBudgets.lim_target en inp) ->
     m_tid (cfg_model c') = Some t -> tid_ok t ->
     entry_counts (cfg_model c') -> vm_limit (m_vmmaps (cfg_model c')) = SanitizerBudgets.lim_target ->
     C5 Σ (ms_mem ms) -> drv_consts (ms_mem ms) ->
     realizes (run_segments Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments inp (en_sp en) (en_mmap_base en)) c' (T inp t)) ->
    srealizes (run_segments Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments inp (en_sp en) (en_mmap_base en))
      (init_config (run_segments Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments inp (en_sp en) (en_mmap_base en))
         Tgt_compress_roundtrip_full_fuzzer_asan.M.init_pc Tgt_compress_roundtrip_full_fuzzer_asan.M.phdrs (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) SanitizerBudgets.lim_target inp)
      (fun tr => exists t, tid_ok t /\ T inp t tr).
Proof using cIT0 cIT0_ok cHS cplan cshape cKC0 cBFUEL cFUEL ccert cshape_holes ctidok cHS_ok cHS_drv cHS_counts.
  intros T en inp T_NIL Hve Hvi MAIN.
  pose proof (valid_input_either_of_valid_input _ Hvi) as Hvi'.
  pose proof Hvi' as (_ & _ & _ & _ & _ & _ & _ & Hsv & _).
  assert (Hceil : bv_unsigned (en_sp en) - stack_max_size = @alloc_ceiling (ceiling_of_sp (bv_unsigned (en_sp en)))).
  { rewrite <- (TopLevel.mo0_alloc_top Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments SanitizerBudgets.lim_target en inp).
    exact (TopLevel.mo0_alloc_top_ceiling Tgt_compress_roundtrip_full_fuzzer_asan.M.loaded_segments
             Tgt_compress_roundtrip_full_fuzzer_asan.M.init_pc Tgt_compress_roundtrip_full_fuzzer_asan.M.phdrs
             SanitizerBudgets.lim_target en inp Hsv Hve). }
  apply (asan_startup_PHTC5_lim (T inp) T_NIL SanitizerBudgets.lim_target LIMIT_le_target en inp Hve Hvi').
  intros t Σ usp ap ms c' Hrom HM HA Hi Hfr Ht Hok Hcnt H5 HD.
  apply asta_pmfd_split in HA. destruct HA as (HG & Hfd & Hfs).
  apply (MAIN t Σ usp ap ms c' Hrom HM HG Hfd Hfs).
  - unfold alloc_top. rewrite Hi. exact Hceil.
  - exact Hfr.
  - exact Ht.
  - exact Hok.
  - exact Hcnt.
  - rewrite (mstrip_vm_limit _ _ Hfr). reflexivity.
  - exact H5.
  - exact HD.
Qed.
End StartupCert.

(*         #-11-25 (owner):          's pending cert-close-A5-A (edccefbe), applied after           's A
   certificate (Cert2: all 8 hole states at s_main + 0) and its StartupRtACert d3a (HS_asan_ok). *)
(** every start-up hole state of the certificate knows DRV_RO_CELLS (both CONFIG_RSEQ flags) *)
Lemma HS_asan_drv : forall (r : bool) h ch, HS_asan_r r h = Some ch -> hs_drv_ok ch = true.
Proof.
  intros [|] h ch H; unfold HS_asan_r, StartupHSAsanRz.HS_asan_t, StartupHSAsanRz.HS_asan_f in H;
  repeat match type of H with
         | (if Nat.eqb h ?k then Some ?x else _) = Some ch =>
             destruct (Nat.eqb h k); [injection H as <-; vm_compute; reflexivity|]
         end;
  discriminate H.
Qed.

(** the entry counts of every hole state (both flags) *)
Lemma hs_asan_counts : forall (r : bool) h ch, HS_asan_r r h = Some ch ->
  a_eager ch <= ENTRY_EAGER /\ a_totsz ch <= ENTRY_TOTSZ /\ (length (a_maps ch) <= ENTRY_MAPS)%nat.
Proof.
  intros [|] h ch H; unfold HS_asan_r, StartupHSAsanRz.HS_asan_t, StartupHSAsanRz.HS_asan_f in H;
  repeat match type of H with
         | (if Nat.eqb h ?k then Some ?x else _) = Some ch =>
             destruct (Nat.eqb h k); [injection H as <-; split; [|split];
               first [apply Z.leb_le | apply Nat.leb_le]; vm_compute; reflexivity|]
         end;
  discriminate H.
Qed.

(** ** 5. The top at the round trip's certificate (AsanStartupCertRz) *)
Definition startup_rtAH_target_tidc5 :=
  startup_rtAH_target_tidc5_cert IT0_r IT0_ok HS_asan_r startup_plan_r startup_shape_r KC0_r BFUEL_r FUEL_r
    startup_cert startup_shape_holes startup_tidok HS_asan_ok HS_asan_drv hs_asan_counts.
(* (as a Theorem with its full statement written out, if the owner's SU5D_stmt wants an exact match by `exact`) *)
