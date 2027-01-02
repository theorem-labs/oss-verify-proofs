(*                      (api r2         , ASan pin         , lps         ): ARM 27 [op_mutate] of the r2 ASan target_run:
   the pieces the head (A27_mutA) and the tail (A27_tlA) both use. Port of the 11-15         D17b/DUA/Sp/A27_exA
   (      ;           's e12 base) to r2:
     Section Fr27: target_run's frame at its out slot (the word 568) and above / below it: unchanged (r2's
       ArmStmtA.aframe_cells has the out slot at 568 too: aflo_cells_size = 568);
     mode_eqb27: the model's mode tests (N) against the machine's (Z): unchanged;
     u16_two_u8A10: an     LOCAL COPY of the row-A_A10 route file's image-free lemma (                 ), unchanged;
     exit27M / exit27A: EVERY WAY OUT of the arm. r2: every way out jumps to the SHARED way out + 0x5658 with the raw
       result in s8; A27_tailA.a27o_x (r2) loads s6 = SHB (456) and s4 = the op index (424, ax_424) and reaches the
       clamp + 0x5660, where      's A_tr_closeA.arm_clampQ_introA / arm_endR_introA close (11-15: from + 0x4f78 with
       the raw result in s6). The register file at the way out is ArmStmtA.arm_regsA's with s4 / s6 / s8 free.
   Every proof here ends in Qed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS ArmKit25A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASegKitA ATopKitA AFrameWA ASpKitS ASpPres A_tr_tailA A_tr_closeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A27_pcA A27_tailA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

(** the frame's out slot (the word 568 of target_run's frame): its cell, and the frame after its store; the cells
    above it (576 ..) and below it (0 .. 568) *)
Section Fr27.
  Context {rc : runConstT}.
  Lemma aframe_out27 : forall F T X hv sn st h2 fsv (m : mem), aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F + 568) [C8 hv].
  Proof.
    intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F)
                    (aflo_cells (ac_fr F) T X) (C8 hv :: afhi_cells sn st h2 fsv))) in H.
    destruct H as [_ H]. rewrite aflo_cells_size in H. change (Z.of_nat 568) with 568 in H.
    change (C8 hv :: afhi_cells sn st h2 fsv) with ([C8 hv] ++ afhi_cells sn st h2 fsv) in H.
    exact (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F + 568)
                           [C8 hv] _) H)).
  Qed.

  Lemma aframe_out_set27 : forall F T X hv hv' sn st h2 fsv (m m' : mem), aframeA F T X hv sn st h2 fsv m ->
    munch [(ac_s1 F + 568, ac_s1 F + 576)] m m' -> wmono psegs m m' ->
    rw_cells psegs m' (ac_s1 F + 568) [C8 hv'] -> aframeA F T X hv' sn st h2 fsv m'.
  Proof.
    intros F T X hv hv' sn st h2 fsv m m' H MU WM HN. unfold aframeA, aframe_cells in *.
    apply (AFrameWA.rw_cells_set_cellS m m' (ac_s1 F) (aflo_cells (ac_fr F) T X) (afhi_cells sn st h2 fsv)
             (C8 hv) (C8 hv') H eq_refl).
    - rewrite aflo_cells_size. change (Z.of_nat 568) with 568. change (Z.of_nat (csize (C8 hv))) with 8.
      replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) by lia. exact MU.
    - exact WM.
    - rewrite aflo_cells_size. change (Z.of_nat 568) with 568. exact HN.
  Qed.

  Lemma aframe_hi27 : forall F T X hv sn st h2 fsv (m : mem), aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F + 576) (afhi_cells sn st h2 fsv).
  Proof.
    intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F)
                    (aflo_cells (ac_fr F) T X) (C8 hv :: afhi_cells sn st h2 fsv))) in H.
    destruct H as [_ H]. rewrite aflo_cells_size in H. change (Z.of_nat 568) with 568 in H.
    change (C8 hv :: afhi_cells sn st h2 fsv) with ([C8 hv] ++ afhi_cells sn st h2 fsv) in H.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F + 568)
                    [C8 hv] _)) in H.
    destruct H as [_ H]. change (Z.of_nat (cells_size [C8 hv])) with 8 in H.
    replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) in H by lia. exact H.
  Qed.

  Lemma aframe_lo27 : forall F T X hv sn st h2 fsv (m : mem), aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F) (aflo_cells (ac_fr F) T X).
  Proof.
    intros F T X hv sn st h2 fsv m H. unfold aframeA, aframe_cells in H.
    exact (proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F)
                           (aflo_cells (ac_fr F) T X) (C8 hv :: afhi_cells sn st h2 fsv)) H)).
  Qed.

  Lemma rwc_eq27 : forall (m : mem) A B cs, rw_cells psegs m B cs -> B = A -> rw_cells psegs m A cs.
  Proof. intros m A B cs H ->. exact H. Qed.
End Fr27.

(** the model's mode tests (N, on Z.to_N b mod 3) against the machine's (Z, on b mod 3): the patched
    DUA/Sp/A27_mutA's mode_eqb27, its words *)
Lemma mode_eqb27 : forall u k, 0 <= u -> 0 <= k -> ((Z.to_N u mod 3 =? Z.to_N k)%N = (u mod 3 =? k)).
Proof.
  intros u k U K. change (Z.to_N u mod 3)%N with (Z.to_N u mod Z.to_N 3)%N. rewrite <- Z2N.inj_mod by lia.
  pose proof (Z.mod_pos_bound u 3 ltac:(lia)) as B.
  destruct (Z.eqb_spec (u mod 3) k) as [E|E].
  - apply N.eqb_eq. rewrite E. reflexivity.
  - apply N.eqb_neq. intros H. apply Z2N.inj in H; [contradiction| lia| lia].
Qed.

(**     LOCAL COPY (                   copy it, same name, rather than wait for the whole route file):       's
    image-free u16_two_u8A10 from the row-A_A10 route file D17b/DUA/Tr2/Sp/A10_topPA (           's; e12 base l.57-66),
    statement and proof unchanged. Two inlined byte reads are the 16-bit read: the value, and the VM record after them *)
Lemma u16_two_u8A10 : forall (c : vmc) (P : list byte),
  u16_val c P = u8_val c P + 256 * u8_val (set_pc c (u8_pc c)) P
  /\ set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))) = set_pc c (u16_pc c P).
Proof.
  intros c P. unfold u16_val, u16_pc, u16_fun, obyte, u8_val, u8_pc, set_pc. cbn.
  destruct (mv_pc c <? mv_frame_end c) eqn:E1; cbn.
  - destruct (mv_pc c + 1 <? mv_frame_end c) eqn:E2; cbn; split; reflexivity.
  - rewrite ?E1. cbn. split; reflexivity.
Qed.

Section Exit27A.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation LIB := librep.

  (** EVERY WAY OUT: from the shared way out + 0x5658 with the raw result r in s8 (a27o_x: s6, s4 again) to the clamp
      entry, at the walk's post; the model frame in ArmKit25A.mf's form *)
  Lemma exit27M : forall F RNG RNGe (d de : DS) se (m me : mem) ce T Xe hve sn st h2 fsv (r K : Z) FRe fce
      (x1 x5 x6 x7 s0 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> cells_size fsv = 104%nat ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNGe -> fpA F RNGe ->
    MemInvAc LIB hp AI glob_shzA F RNGe de se me ce -> aframeA F T Xe hve sn st h2 fsv me -> ax_424 Xe = Z.of_N 27 ->
    afkA F m -> presFA AI F (winVA F) m me -> dinv de ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.mf K d de -> 0 <= K -> 239 * K <= ARM_OUT_MAX ->
    0 <= r < 2^64 -> frm0 fce ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNGe
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 27%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
         (r, de) se RNGe)
      (MS (mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 (wz (shadow_of (ac_fr F))) (wz r) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192))
               x28 x29 x30 x31)
          FRe (wz A27_pcA.A27_X) fce None me (seg_rom psegs)).
  Proof.
    intros F RNG RNGe d de se m me ce T Xe hve sn st h2 fsv r K FRe fce
           x1 x5 x6 x7 s0 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x28 x29 x30 x31
           AOK ESP FSV FPK FPe MC AF E424 AK PR DI MF K0 KB RB FC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FPe as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (C424 : rw_cells psegs me (ac_s1 F + 424) [C8 (wz (Z.of_N 27))])
      by (rewrite <- E424; exact (AFrameWA.aframe_wordA F T Xe hve sn st h2 fsv me 53%nat ltac:(lia) AF)).
    assert (C456 : rw_cells psegs me (ac_s1 F + 456) [C8 (wz SHB)])
      by exact (AFrameWA.aframe_wordA F T Xe hve sn st h2 fsv me 57%nat ltac:(lia) AF).
    eapply (A27_tailA.a27o_x FRe fce (ac_s1 F) (V_A F) _ RNGe me (Z.of_N 27));
      [ unfold ARM_STACK_A in *; lia | unfold ARM_STACK_A in *; lia | exact C424 | exact C456
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| unfold ARM_STACK_A in *; lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| unfold ARM_STACK_A in *; lia| lia]
      | ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    refine (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNGe 27%N r d de se T Xe hve sn st h2 fsv m me
              x1 (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x28 x29 x30 x31
              FRe fce RB _).
    apply A_tr_closeA.arm_endR_introA;
      [ exact FPK | exact FV
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub;
          [exact FSTK| unfold A_TRF_SIZE, ARM_STACK_A in *; lia| unfold A_TRF_SIZE, ARM_STACK_A in *; lia]
      | exists ce; exact MC | exact AF
      | exact (ASpKitS.afk_keepVA AI F m me AOK PR AK)
      | eapply (ASpPres.presFA_weaken AI F (winVA F));
          [exact PR| intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia]
      | exact DI
      | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.mf_arm_frame K d de MF KB)
      | exact FC ].
  Qed.

  (** the same with the model frame in A_ksiteS.mfA's form (the head's ways out) *)
  Lemma exit27A : forall F RNG RNGe (d de : DS) se (m me : mem) ce T Xe hve sn st h2 fsv (r K : Z) FRe fce
      (x1 x5 x6 x7 s0 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x28 x29 x30 x31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> cells_size fsv = 104%nat ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNGe -> fpA F RNGe ->
    MemInvAc LIB hp AI glob_shzA F RNGe de se me ce -> aframeA F T Xe hve sn st h2 fsv me -> ax_424 Xe = Z.of_N 27 ->
    afkA F m -> presFA AI F (winVA F) m me -> dinv de -> mfA K d de -> 0 <= K -> 239 * K <= ARM_OUT_MAX ->
    0 <= r < 2^64 -> frm0 fce ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNGe
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 27%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
         (r, de) se RNGe)
      (MS (mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 (wz (shadow_of (ac_fr F))) (wz r) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192))
               x28 x29 x30 x31)
          FRe (wz A27_pcA.A27_X) fce None me (seg_rom psegs)).
  Proof.
    intros F RNG RNGe d de se m me ce T Xe hve sn st h2 fsv r K FRe fce
           x1 x5 x6 x7 s0 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x28 x29 x30 x31
           AOK ESP FSV FPK FPe MC AF E424 AK PR DI MF K0 KB RB FC.
    exact (exit27M F RNG RNGe d de se m me ce T Xe hve sn st h2 fsv r K FRe fce
             x1 x5 x6 x7 s0 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x28 x29 x30 x31
             AOK ESP FSV FPK FPe MC AF E424 AK PR DI (ATopKitA.mf_of_mfA K d de MF) K0 KB RB FC).
  Qed.
End Exit27A.
