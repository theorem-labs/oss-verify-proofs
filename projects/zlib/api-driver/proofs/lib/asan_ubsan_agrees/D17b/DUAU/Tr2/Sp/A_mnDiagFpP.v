(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (B7 AFPR,           item 4,           , DEV):       's A_mnDiagA.afprintf_diag_stmtA from
   D6A/AFprintfIcA.fprintf_run_seA_ok. main's fprintf(stderr, fmt, arg) for the usage, cannot-open, read-error and
   too-big messages, through ASan's interceptor, against Driver.s_diag's stderr_fprintf. One lemma for any of main's
   .rodata formats with one argument (afprintf_msgA):
   - the format's bytes from the image (computed); pc_str from afdiag_pre's cli_strs_okA (its row's shadow zero, the
     R segment's shadow writable) and the image's shadow footprint;
   - musl's prefix string (pfx_ok) from cli_strs_okA's eighth row the same way;
   - the stack region: the 64-aligned part of the AFDIAG_STK window below sp, its shadow zero and writable
     (afdiag_pre's stk_shz0 / stk_shw); the call runs on it from its low end.
   The post weakened to afdiag_post as in DUA/Sp/A_mnDiagFwP. Two section hypotheses: printf_common's HighMem contract
   (D6A/PcgHStmtA.pcg_stmtH) and, for the three %s messages, afdiag_str -> fpr_arg_okA (AFPR (e)). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_fmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Stdio_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require MonadF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require F_printf_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require I_printf_commonG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanFwrite6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanMemset6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeSnp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mnDiagFwP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnDiagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import PcgHStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AFprintfStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AFprintfIcA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation zb := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.zb.
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.

(** the formats without their NUL *)
Definition fmtA_usage : list Z := removelast FMT_usage.
Definition fmtA_open : list Z := removelast FMT_cannot_open.
Definition fmtA_read : list Z := removelast FMT_read_error.
Definition fmtA_big : list Z := removelast FMT_too_big.
Lemma fmtA_usage_nul : fmtA_usage ++ [0] = FMT_usage. Proof. vm_compute. reflexivity. Qed.
Lemma fmtA_open_nul : fmtA_open ++ [0] = FMT_cannot_open. Proof. vm_compute. reflexivity. Qed.
Lemma fmtA_read_nul : fmtA_read ++ [0] = FMT_read_error. Proof. vm_compute. reflexivity. Qed.
Lemma fmtA_big_nul : fmtA_big ++ [0] = FMT_too_big. Proof. vm_compute. reflexivity. Qed.

Lemma bytes_pos_decA : forall bs, forallb (fun c => (0 <? c) && (c <? 256)) bs = true -> Forall (fun c => 0 < c < 256) bs.
Proof.
  intros bs H. apply Forall_forall. intros c Hc. pose proof (proj1 (forallb_forall _ _) H c Hc) as X.
  apply andb_prop in X. destruct X as [X1 X2]. apply Z.ltb_lt in X1, X2. lia.
Qed.

(** one of main's rows, with its NUL: its shadow is zero *)
Lemma cli_row_shzA : forall (m : mem) P n, cli_strs_okA m -> In (P, n) CLI_STRS_A -> 0 <= P -> 0 < n -> shz psegs m P n.
Proof.
  intros m P n (CF & _) IN H0 H1.
  pose proof (proj1 (Forall_forall _ _) CF _ IN) as X. cbn [fst snd] in X.
  exact (shz0_shz psegs m P n H0 H1 X).
Qed.

(** a range of the image, 64 bytes clear of its end: its 64-aligned hull's shadow is in the image's shadow footprint *)
Lemma win_shad_rng_imgA : forall (RNG : footprint) P n,
  rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
  AddrAU.img_lo <= P -> 0 < n -> P + n + 64 <= AddrAU.img_hi -> CalleeF6a.win_shad_rng RNG P n.
Proof.
  intros RNG P n R H1 H2 H3.
  unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R| |];
    unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
    Z.div_mod_to_equations; lia.
Qed.

(** a format row of main's: pc_str *)
Lemma pc_str_cliA : forall (RNG : footprint) (m : mem) A fmt,
  cli_strs_okA m -> rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
  bytes_at psegs m A (zb (fmt ++ [0])) -> Forall (fun c => 0 < c < 256) fmt ->
  In (A, zlength fmt + 1) CLI_STRS_A -> A + zlength fmt + 1 + 64 <= (AddrAU.seg0_hi + 0x1000) ->
  I_printf_commonG.pc_str RNG m A fmt.
Proof.
  intros RNG m A fmt CLI RIMGS BY HF IN W64.
  pose proof (proj1 (Forall_forall _ _) cli_strs_boundsA _ IN) as (B0 & B1 & B2). cbn [fst snd] in B0, B1, B2.
  pose proof (cli_row_shzA m A (zlength fmt + 1) CLI IN ltac:(lia) ltac:(lia)) as SZ.
  pose proof (A_mnDiagFwP.cli_msg_winA m A (zlength fmt + 1) CLI ltac:(lia) ltac:(lia) ltac:(lia)) as WN.
  destruct (AsanFwrite6a.rclean_of_shz_win m A (zlength fmt + 1) ltac:(lia) ltac:(lia) SZ WN) as (RC & _).
  split; [rewrite F_fmt_fp_lib.zb_app in BY; exact BY|]. split; [exact HF|].
  split; [lia|]. split; [unfold StdioFiles.GLOBALS_TOP; lia|].
  exists (64 * (A / 64)), (64 * ((A + (zlength fmt + 1) + 63) / 64)). split.
  - destruct RC as [SH _]. cbn [Stdio_kit.r_lo Stdio_kit.r_hi Stdio_kit.r_rlo Stdio_kit.r_rhi] in SH.
    replace (A + zlength fmt + 1) with (A + (zlength fmt + 1)) by lia. exact SH.
  - exact (win_shad_rng_imgA RNG A (zlength fmt + 1) RIMGS ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.

(** musl's prefix string: cli_strs_okA's eighth row *)
Lemma pfx_ok_cliA : forall (RNG : footprint) (m : mem),
  cli_strs_okA m -> rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
  CalleeSnp6a.pfx_ok RNG m.
Proof.
  intros RNG m CLI RIMGS. unfold CalleeSnp6a.pfx_ok, CalleeSnp6a.A6A_PFX.
  assert (IN : In (AddrAU.a_printf_core_3, 9) CLI_STRS_A) by (apply A_mnDiagFwP.in_cli_decA; vm_compute; reflexivity).
  split; [| split].
  - apply AsanMemset6a.am_unpoisoned_of_shz; [lia| lia| lia|].
    change Segs6a.s6a_segs with psegs. exact (cli_row_shzA m AddrAU.a_printf_core_3 9 CLI IN ltac:(lia) ltac:(lia)).
  - exact (A_mnDiagFwP.cli_msg_winA m AddrAU.a_printf_core_3 9 CLI ltac:(lia) ltac:(lia) ltac:(lia)).
  - exact (win_shad_rng_imgA RNG AddrAU.a_printf_core_3 9 RIMGS ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.

Section DiagFp. Context {rc : runConstT}.
  Hypothesis PCGH : pcg_stmtH.

  (** fprintf(stderr, A, arg) for one of main's format rows [A, A + |fmt|] (with its NUL) *)
  Lemma afprintf_msgA : forall (A : Z) (fmt : list Z) (arg : parg) (ps : list (list Z)) (r : Z) (RNG : footprint)
      (s : PStateA)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    afdiag_pre RNG sp tp lo m -> FP.frm0 fc ->
    bytes_at psegs m A (zb (fmt ++ [0])) -> Forall (fun c => 0 < c < 256) fmt ->
    In (A, zlength fmt + 1) CLI_STRS_A -> A + zlength fmt + 1 + 64 <= (AddrAU.seg0_hi + 0x1000) ->
    pass1_ok (fmt ++ [0]) = true -> printf_pieces (fmt ++ [0]) [arg] = Some (ps, r) ->
    fp_calls (length (fmt ++ [0])) (fmt ++ [0]) [arg] = [] ->
    fpr_arg_okA RNG m (bv_unsigned sp) a2 arg ->
    a0 = wz RSTDERR -> a1 = wz A ->
    implMDA RNG (stderr_fprintf (St:=PStateA) ps) s
      (afdiag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m s RNG)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz AddrAU.f___interceptor_trampoline_fprintf) fc None m (seg_rom psegs)).
  Proof.
    intros until lo. intros PRE FRM BY HF IN W64 P1 PP FPC AOK A0 A1.
    destruct PRE as (SE & (errv & ERR) & (canary & SSP) & CLI & ARTC & RT & MI & ST & LO & HLO & SP47 & SHZ & SHW & TP
                     & RSTK & RSTKS & RIMG & RIMGS).
    destruct SE as (flags & mode & e & wend & tail & FC & FL40 & WST & E63).
    assert (ENV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv m).
    { clear - ARTC. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells in ARTC.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv.
      repeat match type of ARTC with _ /\ _ => let H1 := fresh "C" in destruct ARTC as [H1 ARTC] end.
      repeat (match goal with |- _ /\ _ => split end); assumption. }
    pose proof (proj1 (Forall_forall _ _) cli_strs_boundsA _ IN) as (B0 & B1 & B2). cbn [fst snd] in B0, B1, B2.
    pose proof (pc_str_cliA RNG m A fmt CLI RIMGS BY HF IN W64) as PSTR.
    pose proof (pfx_ok_cliA RNG m CLI RIMGS) as PFX.
    unfold HIGHMEM_LO in HLO. unfold AFDIAG_STK in LO, SHZ, SHW.
    pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rq.
    (* the stack region: [Lw, Hw), the 64-aligned part of [sp - AFDIAG_STK, sp - 8) *)
    remember (64 * ((bv_unsigned sp - 16384 + 63) / 64)) as Lw eqn:EL.
    remember (64 * ((bv_unsigned sp - 8) / 64)) as Hw eqn:EH.
    assert (LH : bv_unsigned sp - 16384 <= Lw <= bv_unsigned sp - 16384 + 63 /\ bv_unsigned sp - 71 <= Hw <= bv_unsigned sp - 8)
      by (subst Lw Hw; Z.div_mod_to_equations; lia).
    assert (LM : Lw mod 64 = 0) by (subst Lw; rewrite Z.mul_comm; apply Z.mod_mul; lia).
    assert (HM : Hw mod 64 = 0) by (subst Hw; rewrite Z.mul_comm; apply Z.mod_mul; lia).
    clear EL EH.
    pose proof (shz0_shz psegs m Lw (Hw - Lw) ltac:(lia) ltac:(lia)
                  (ShadowKitA.shz0_sub psegs m (bv_unsigned sp - 16384) 16384 Lw (Hw - Lw)
                     ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SHZ)) as SZS.
    assert (AWS : Callee6a.asan_win m Lw (Hw - Lw)).
    { split; [unfold amem_rng, HIGHMEM_LO; right; lia|]. split; [lia|].
      exists Lw, Hw. split; [exact LM|]. split; [exact HM|]. split; [lia|]. split; [lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
      eapply (ShadowKitA.shw_sub psegs m (bv_unsigned sp - 16384) 16384); [lia| lia| lia| lia| lia| exact SHW]. }
    destruct (AsanFwrite6a.rclean_of_shz_win m Lw (Hw - Lw) ltac:(lia) ltac:(lia) SZS AWS) as (RCS & _).
    assert (E1 : 64 * ((Lw + (Hw - Lw) + 63) / 64) = Hw) by (Z.div_mod_to_equations; lia).
    assert (E2 : 64 * (Lw / 64) = Lw) by (Z.div_mod_to_equations; lia).
    rewrite E1, E2 in RCS. replace (Lw + (Hw - Lw)) with Hw in RCS by lia.
    assert (RRS : Stdio_kit.rrng RNG (Stdio_kit.mkRegion Lw Hw Lw Hw)).
    { unfold Stdio_kit.rrng, AsanEmbed.shad, AsanEmbed.ASHOFF. cbn [Stdio_kit.r_rlo Stdio_kit.r_rhi].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSTKS| |];
        unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia. }
    destruct (stk_split psegs m lo Lw (bv_unsigned sp) ST ltac:(lia)) as [STa STb].
    pose proof (fprintf_run_seA_ok (St:=PStateA) PCGH) as FRP. unfold fprintf_run_seA_stmt in FRP.
    eapply ImplAKit.implMDA_mono.
    { apply A_mnDiagFwP.implMDA_of_implAM_fw.
      eapply (FRP RNG (Stdio_kit.mkRegion Lw Hw Lw Hw)) with (A := A) (fmt := fmt) (arg := arg) (ps := ps) (r := r)
        (lo := Lw) (canary := canary) (flags := flags) (mode := mode) (e := e) (wend := wend) (tail := tail);
        clear FRP.
      all: cbn [Stdio_kit.r_lo Stdio_kit.r_hi].
      all: first [ exact FC | exact FL40 | exact WST | exact E63 | exact A0 | exact A1 | exact PSTR | exact PFX
                 | exact P1 | exact PP | exact FPC | exact AOK | exact STb | exact SSP | exact MI | exact FRM | exact ENV
                 | exact RCS | exact RRS | exact RIMG
                 | (unfold FPR_STK_SE; lia)
                 | (unfold F_printf_iface.STATIC_SPLIT; lia)
                 | (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH; lia)
                 | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSTK| lia| lia])
                 | lia
                 | match goal with |- ?g => idtac "FPR-OPEN:" g; fail 1 end ]. }
    cbv beta. intros [] s' RNG' ms' (-> & PO).
    unfold fprintf_se_postA in PO.
    destruct PO as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m'
                    & -> & MU & WM & MI' & ST' & (flags' & mode' & tail' & FC' & FL') & SSP' & ->).
    unfold afdiag_post. split; [reflexivity|]. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl|].
    exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m'.
    split; [reflexivity|].
    split. { eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [exact WM|]. split; [exact MI'|].
    split.
    { eapply stk_merge; [| exact ST' | lia].
      eapply stk_transport_disjoint; [exact STa | exact MU | exact WM |]. cbn [disjoint_from]. lia. }
    split.
    { exists flags', mode', 0, 0, tail'.
      split; [exact FC'|]. split; [exact FL'|]. split; [left; reflexivity| lia]. }
    split.
    { exists errv. eapply rw_cells_transport; [exact ERR| exact MU| exact WM|].
      cbn [cells_size csize Nat.add disjoint_from]. unfold RERRNO_A. lia. }
    (* the stack's shadow: below HighMem, apart from the stack window and stderr's FILE *)
    unfold AFDIAG_STK. unfold stk_shz0, shz0, u8ro in SHZ |- *.
    eapply bytes_at_transport; [exact SHZ| exact MU|].
    rewrite repeat_length. unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    cbn [disjoint_from].
    split; [left; Z.div_mod_to_equations; lia|]. split; [right; Z.div_mod_to_equations; lia| exact I].
  Qed.

  (** too big: "cli: input >= %u bytes, refused\n" with 67108864 *)
  Lemma afprintf_bigA : forall (RNG : footprint) (s : PStateA)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    afdiag_pre RNG sp tp lo m -> FP.frm0 fc -> a0 = wz RSTDERR -> a1 = wz A_FMT_BIG -> a2 = wz 67108864 ->
    implMDA RNG (stderr_fprintf (St:=PStateA) pieces_too_big) s
      (afdiag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m s RNG)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz AddrAU.f___interceptor_trampoline_fprintf) fc None m (seg_rom psegs)).
  Proof.
    intros until lo. intros PRE FRM A0 A1 A2.
    pose proof PRE as (_ & _ & _ & _ & _ & _ & MI & _).
    eapply (afprintf_msgA A_FMT_BIG fmtA_big (PA_u 67108864) pieces_too_big 38);
      [ exact PRE | exact FRM
      | apply ro_bytes_at; [exact MI| unfold A_FMT_BIG; lia| vm_compute; discriminate|
                            apply ro_bytes_b_sound; vm_compute; reflexivity]
      | apply bytes_pos_decA; vm_compute; reflexivity
      | apply A_mnDiagFwP.in_cli_decA; vm_compute; reflexivity
      | vm_compute; discriminate
      | vm_compute; reflexivity
      | rewrite fmtA_big_nul; exact printf_pieces_too_big
      | vm_compute; reflexivity
      | subst a2; cbn [fpr_arg_okA]; rewrite unsigned_lit by lia; split; [lia| reflexivity]
      | exact A0 | exact A1 ].
  Qed.

  (** a %s message: the format row, the pieces of Spec/Stdio, the argument from afdiag_str (AFPR (e)) *)
  Ltac afstr_case A fmt arg ps r NUL PIECES AFS :=
    eapply (afprintf_msgA A fmt arg ps r);
      [ eassumption | eassumption
      | apply ro_bytes_at; [eassumption| unfold A; lia| vm_compute; discriminate|
                            apply ro_bytes_b_sound; vm_compute; reflexivity]
      | apply bytes_pos_decA; vm_compute; reflexivity
      | apply A_mnDiagFwP.in_cli_decA; vm_compute; reflexivity
      | vm_compute; discriminate
      | vm_compute; reflexivity
      | rewrite NUL; apply PIECES;
        lazymatch goal with |- _ < ?X - 256 => let v := eval vm_compute in X in change X with v end; lia
      | rewrite NUL; reflexivity
      | exact AFS
      | eassumption | eassumption ].

  (** AFPR (e): a %s argument's facts from afdiag_str *)
  Hypothesis AFSTR : forall (RNG : footprint) (m : mem) (w : word) (s : list Z) (lo sp : Z),
    afdiag_str RNG m (bv_unsigned w) s lo sp -> fpr_arg_okA RNG m sp w (PA_s s).

  (**       's statement *)
  Theorem afprintf_diag_okA : afprintf_diag_stmtA.
  Proof.
    unfold afprintf_diag_stmtA.
    intros d RNG s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      PRE A0 ARGS FRM.
    pose proof PRE as (_ & _ & _ & _ & _ & _ & MI & _).
    destruct d as [str0 | str0 | str0 | | | |]; hnf in ARGS; try contradiction;
      cbn [Driver.io_diag Driver.io_S Driver.s_diag].
    - destruct ARGS as (A1 & AS). pose proof AS as (_ & _ & LS & _).
      afstr_case A_FMT_USAGE fmtA_usage (PA_s str0) (pieces_usage str0) (14 + zlength str0) fmtA_usage_nul
        printf_pieces_usage (AFSTR _ _ _ _ _ _ AS).
    - destruct ARGS as (A1 & AS). pose proof AS as (_ & _ & LS & _).
      afstr_case A_FMT_OPEN fmtA_open (PA_s str0) (pieces_cannot_open str0) (18 + zlength str0) fmtA_open_nul
        printf_pieces_cannot_open (AFSTR _ _ _ _ _ _ AS).
    - destruct ARGS as (A1 & AS). pose proof AS as (_ & _ & LS & _).
      afstr_case A_FMT_READ fmtA_read (PA_s str0) (pieces_read_error str0) (20 + zlength str0) fmtA_read_nul
        printf_pieces_read_error (AFSTR _ _ _ _ _ _ AS).
    - destruct ARGS as (A1 & A2). exact (afprintf_bigA RNG s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                                           F fc m lo PRE FRM A0 A1 A2).
  Qed.
End DiagFp.
