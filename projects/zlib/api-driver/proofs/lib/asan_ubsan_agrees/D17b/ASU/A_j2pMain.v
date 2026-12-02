From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanEmbed Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ALayout. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AHeapP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AInstance.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ExitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require UnregA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzTopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pFldC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShd. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pImg2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShz. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pKb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pExit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pLay. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pFake. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pPenv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pGsh. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStack. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pAux. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pHeap. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pDepScan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pRep2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pDep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Definition j2p_fp {rc : runConstT} (RNG : footprint) (usp : Z) (L : ABase.alayout) (argv envp : list (list byte))
    (top : word) (execfn : list byte) : Prop :=
  (forall b, 0 <= b < 2 ^ 64 -> RNG b 0%nat)

  /\ rng RNG (usp - MainEntry.A_STKW) (ABase.al_top L - (usp - MainEntry.A_STKW))
  /\ rng RNG (usp - MainEntry.A_STKW) (usp + 8 * Z.of_nat (length argv) + 16 - (usp - MainEntry.A_STKW))
  /\ rng RNG (shadow_of (usp - MainEntry.A_STKW)) (shadow_of (ABase.al_top L) - shadow_of (usp - MainEntry.A_STKW))
  /\ rng RNG (shadow_of (usp - MainEntry.A_STKW)) (shadow_of (usp - 48) - shadow_of (usp - MainEntry.A_STKW))
  /\ rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)
  /\ rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo)
  /\ rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (ABase.al_t L) 4096 /\ rng RNG (ABase.al_ctx L) 65536
  /\ rng RNG (ABase.al_nodes L) 1048576 /\ rng RNG (ABase.al_store L) 8388608
  /\ rng RNG (ABase.al_space_beg L + K_SPACE_SIZE) K_SPACE_EXTRA
  /\ rng RNG (ABase.al_fake L) 11571200 /\ rng RNG (shad (ABase.al_fake L)) (shlen 11571200)
  /\ rng RNG (ALayout.al_dtls L) 4096
  /\ rng RNG (shad (ABase.al_space_beg L) - 4096) (shlen K_SPACE_SIZE + 4096)
  /\ rng RNG (str_base top argv envp execfn) (total_arg_bytes argv + 8)
  /\ CalleeF6a.win_shad_rng RNG (str_base top argv envp execfn) (total_arg_bytes argv + 8).

Lemma stage_scan : allz_pos 65536 AddrAU.d_read_stage = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Section JMAIN.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.

  Hypothesis HSP : valid_sp (en_sp en).
  Hypothesis HVA : valid_argv (in_argv inp).
  Hypothesis HVE : valid_envp (in_envp inp).
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp.
  Hypothesis HSEC : SECRET = entry_secret en.
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (jL (bv_unsigned (en_sp en)) V A_J2P_U).

  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).

  Lemma j_amp_stage : (exists sj, length sj = Z.to_nat A_mainStmt.A_READ_STAGE_LEN
                                  /\ rw_cells psegs m A_mainStmt.A_READ_STAGE [CB (Z.to_nat A_mainStmt.A_READ_STAGE_LEN) sj]).
  Proof.
    unfold A_mainStmt.A_READ_STAGE_LEN, A_mainStmt.A_READ_STAGE.
    exists (repeat (Z_to_bv 8 0) (Z.to_nat AddrAU.dz_read_stage)). split; [apply repeat_length|].
    rewrite <- (repeat_length (Z_to_bv 8 0) (Z.to_nat AddrAU.dz_read_stage)) at 1.
    apply A_j2pDep.rw_cells_of_bytes;
      [vm_compute; discriminate | rewrite repeat_length, Z2Nat.id by lia; vm_compute; discriminate |].
    intros i Hi. rewrite repeat_length in Hi. rewrite nth_error_repeat by lia.
    assert (R : 0 <= Z.of_nat i < 65536) by lia.
    assert (HN : m (wa (AddrAU.d_read_stage + Z.of_nat i)) = None).
    { apply (j_img_none en inp w V m mo J AddrAU.d_read_stage (AddrAU.d_read_stage + 65536) ltac:(vm_compute; reflexivity)).
      rewrite wa_unsigned; [lia | change (2 ^ 64) with 18446744073709551616; lia]. }
    assert (S : s3z (AddrAU.d_read_stage + Z.of_nat i) = true) by (apply (allz_pos_ok 65536 _ stage_scan); lia).
    destruct (s3z_byte _ S ltac:(lia)) as [R1 W1]. split.
    - unfold mrd. rewrite HN. exact R1.
    - unfold wview in W1 |- *. rewrite HN. exact W1.
  Qed.

  Lemma j_amp_exit : ExitA.exit_kitA UnregA.UPRE_A m.
  Proof.
    split; [|exact (j_upre en inp w V m mo J)]. apply (j_exit_cells en inp w V m mo J).
    jpvar V J 44%nat P. change (2 ^ 31) with 2147483648. lia.
  Qed.

  Lemma j_sm_free : forall c, 0 <= c <= 10 -> FrameOccA.sm_free LL [] c.
  Proof.
    intros c Hc. exists 0. split; [|intros []]. split; [lia|]. unfold AFake_iface.fk_nframes.
    apply Z.pow_pos_nonneg; lia.
  Qed.

  Theorem j2p_amain_pre : forall FREE RESV RNG (s : PStateA),
    incl (RESV_of LL) RESV -> j2p_fp RNG usp LL (in_argv inp) (in_envp inp) (ed_top (en_draw en)) (in_execfn inp) ->
    psa_m s = jst LL -> psa_so s = Stdio.stdout_init ->
    A_mainStmt.amain_preA RESV (AInstanceF.AI_of FREE) GlobShzTopA.glob_shzTopA (ExitA.exit_kitA UnregA.UPRE_A)
      LL RNG s [] m usp usp (j_lo en) (in_argv inp).
  Proof.
    intros FREE RESV RNG s HRV FP HPM HPS.
    destruct FP as (H0 & Rstk & Rsp & Rstks & Rsps & Rimg & Rimgs & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10
                    & RA & WA).
    pose proof A_J2P_U_len as HU.

    pose proof (MainEntry.launch_bounds en inp HSP HVA HVE LOK) as (S1 & S2 & S3 & S4 & S5).
    assert (P47 : 2 ^ 47 = 140737488355328) by reflexivity. rewrite P47 in S3.
    pose proof (j_afake_geom en inp w V m mo J HAT A_J2P_U HU) as GEO.
    constructor.
    - eapply j_amp_argv; eassumption.
    - exact (j_amp_argc en inp w V m mo J).
    - exact HVA.
    - rewrite AInstanceF.AI_of_E, HPM.
      exact (j_aheap en inp w V m mo J HAT RNG H0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10).
    - intros b [].
    - exact (proj1 (proj2 GEO)).
    - apply j_sm_free; lia.
    - apply j_sm_free; lia.
    - apply j_sm_free; lia.
    - apply j_sm_free; lia.
    - apply j_sm_free; lia.
    - exists 0, 1. change (AFake_iface.fk_nframes 3) with 2048. split; [lia|]. split; [lia|]. split; [lia|].
      split; intros [].
    - exact (j_amp_traces en V).
    - exact (aresv_of LL RESV HRV).
    - exact (j_amp_mtr en V).
    - exact (j_amp_ftr en V).
    - exact (j_amp_trm en V).
    - exact (j_amp_trf en V).
    - exact (j_amp_zal en V).
    - exact (j_amp_dslc en inp w V m mo J).
    - split; [exact j_amp_stage|]. split; [exact (j_stage_shz en inp w V m mo J) | exact (j_stage_win en inp w V m mo J)].
    - exact (j_amp_aefI en inp w V m mo J).
    - exact (j_amp_errno en inp w V m mo J).
    - exact (j_amp_stdout_ptr en inp w V m mo J).
    - rewrite HPS. exact (j_amp_stdout en inp w V m mo J).
    - exact (j_amp_stderr en inp w V m mo J).
    - exact (j_amp_cli en inp w V m mo J).
    - exact (j_amp_egot en inp w V m mo J).
    - exact (j_amp_ssp en inp w V m mo J).
    - exact (j_rt_cells en inp w V m mo J).
    - exact (j_amp_artc en inp w V m mo J).
    - exact (j_amp_relro en inp w V m mo J).
    - exact (j_gsh_top en inp w V m mo J).
    - exact (j_amp_gshS en inp w V m mo J).
    - exact (j_amp_dslw en inp w V m mo J).
    - exact (j_penv en inp w V m mo J).
    - exact j_amp_exit.
    - exact (j_inv _ _ _ _ _ _ J).
    - eapply j_amp_auxv; eassumption.
    - split; [lia|]. change (2 ^ 47) with 140737488355328. lia.
    - rewrite P47. pose proof (InitMem.total_arg_bytes_nonneg (in_argv inp)).
      lia.
    - eapply j_amp_stk; eassumption.
    - eapply j_amp_lo; eauto.
    - eapply j_amp_sp0; eauto.
    - eapply j_amp_shz; eauto.
    - eapply j_amp_shw; eauto.
    - eapply j_amp_usp; eauto.
    - exact Rstk.
    - exact Rsp.
    - exact Rstks.
    - exact Rsps.
    - exact Rimg.
    - exact Rimgs.
    - unfold AFake_iface.afake_rng. split; [exact R7|]. split; [exact R8 | exact R9].
  Qed.
End JMAIN.
