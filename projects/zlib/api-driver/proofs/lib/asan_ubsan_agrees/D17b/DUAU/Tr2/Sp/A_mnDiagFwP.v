(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (B7 AFWR,           item 4,           , DEV):       's A_mnDiagA.afwrite_diag_stmtA proved. main's
   fwrite(msg, len, 1, stderr) for the out-of-memory, short-header and config-overrun messages, through ASan's
   interceptor, against Driver.s_diag's stderr_fwrite (= Spec/Stdio.stdio_write 2 [] msg, the message being
   non-empty). One lemma for any message of main's seven .rodata literals (afwrite_msgA) over
   D6A/AsanFwriteSe6a.fwrite_run_seA:
   - the message's bytes from the image (.rodata, computed);
   - its shadow from afdiag_pre's cli_strs_okA: zero (shz0 over the literal with its NUL, cut to the message), and
     the R segment's writable shadow for its 64-aligned hull (Callee6a.asan_win);
   - its footprint, and its hull's shadow footprint, inside the image's (afdiag_pre's last two rng facts);
   - ashenv from the runtime cells (DUA/Sp/PenvKeepA.artcells_ashenvP's proof).
   The post weakened to afdiag_post: errno and the stack's shadow lie outside the call's munch; stderr's FILE ends
   at its zero-size buffer (stderr_wfile0A's second form). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Stdio_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanFwriteSe6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_mnDiagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation zb := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.zb.
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.

(** the message is non-empty, so stderr_fwrite writes it *)
Lemma stderr_fwrite_posA : forall (bs : list Z), 0 < zlength bs -> stderr_fwrite (St:=PStateA) bs = stdio_write 2 [] bs.
Proof. intros bs H. unfold stderr_fwrite. destruct (Z.ltb_spec 0 (zlength bs)); [reflexivity| lia]. Qed.

(** computed side facts *)
Lemma bytes_range_decA : forall bs, forallb (fun c => (0 <=? c) && (c <? 256)) bs = true -> Forall (fun c => 0 <= c < 256) bs.
Proof.
  intros bs H. apply Forall_forall. intros c Hc. pose proof (proj1 (forallb_forall _ _) H c Hc) as X.
  apply andb_prop in X. destruct X as [X1 X2]. apply Z.leb_le in X1. apply Z.ltb_lt in X2. lia.
Qed.

Lemma in_cli_decA : forall P n, existsb (fun pn => (fst pn =? P) && (snd pn =? n)) CLI_STRS_A = true -> In (P, n) CLI_STRS_A.
Proof.
  intros P n H. apply existsb_exists in H. destruct H as ([a b] & IN & E). cbn [fst snd] in E.
  apply andb_prop in E. destruct E as [E1 E2]. apply Z.eqb_eq in E1, E2. subst. exact IN.
Qed.

(** one of main's literals, its NUL cut off: its shadow is zero *)
Lemma cli_msg_shzA : forall (m : mem) P n, cli_strs_okA m -> In (P, n + 1) CLI_STRS_A ->
  0 <= P -> 0 < n -> P + n + 1 <= 2 ^ 60 -> shz psegs m P n.
Proof.
  intros m P n (CF & _) IN H0 H1 H2.
  pose proof (proj1 (Forall_forall _ _) CF _ IN) as X. cbn [fst snd] in X.
  apply (shz0_shz psegs); [lia| lia|].
  exact (ShadowKitA.shz0_sub psegs m P (n + 1) P n H0 (Z.le_refl P) H1 ltac:(lia) ltac:(lia) X).
Qed.

(** a range of the R segment, 64 bytes clear of its end: its 64-aligned hull's shadow is writable *)
Lemma cli_msg_winA : forall (m : mem) P n, cli_strs_okA m -> AddrAU.seg0_lo <= P -> P + n + 64 <= (AddrAU.seg0_hi + 0x1000) -> 0 < n ->
  Callee6a.asan_win m P n.
Proof.
  intros m P n (_ & SW) H1 H2 H3.
  split; [unfold amem_rng, SHB; left; lia|]. split; [lia|].
  exists (64 * (P / 64)), (64 * ((P + n + 63) / 64)).
  assert (B : AddrAU.img_lo <= 64 * (P / 64) /\ 64 * (P / 64) <= P /\ P + n <= 64 * ((P + n + 63) / 64)
              /\ 64 * ((P + n + 63) / 64) <= (AddrAU.seg0_hi + 0x1000)) by (Z.div_mod_to_equations; lia).
  split; [rewrite Z.mul_comm; apply Z.mod_mul; lia|]. split; [rewrite Z.mul_comm; apply Z.mod_mul; lia|].
  split; [lia|]. split; [lia|].
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
  eapply (ShadowKitA.shw_sub psegs m AddrAU.seg0_lo ((AddrAU.seg0_hi + 0x1000) - AddrAU.seg0_lo)); [lia| lia| lia| lia| lia| exact SW].
Qed.

Section DiagFw. Context {rc : runConstT}.

  (** an implAM call contract (AsanW/MonadF) read as implMDA: the footprint stays (A_s0kit.implMDA_of_implAM's) *)
  Lemma implMDA_of_implAM_fw : forall {A} RNG (c : Monad.M PStateA A) s (Q : A -> PStateA -> machine_state -> Prop) ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.MonadF.implAM RNG c s Q ms ->
    implMDA RNG c s (fun a s' RNG' ms' => RNG' = RNG /\ Q a s' ms') ms.
  Proof. intros A RNG c s Q ms H. exact H. Qed.

  (** fwrite(P, |bs|, 1, stderr) for one of main's literals [P, P + |bs|] (with its NUL) *)
  Lemma afwrite_msgA : forall (P : Z) (bs : list Z) (RNG : footprint) (s : PStateA)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    afdiag_pre RNG sp tp lo m ->
    bytes_at psegs m P (zb bs) -> Forall (fun c => 0 <= c < 256) bs -> 0 < zlength bs ->
    In (P, zlength bs + 1) CLI_STRS_A -> AddrAU.seg0_lo <= P -> P + zlength bs + 64 <= (AddrAU.seg0_hi + 0x1000) ->
    a0 = wz P -> a1 = wz (zlength bs) -> a2 = wz 1 -> a3 = wz RSTDERR ->
    implMDA RNG (stdio_write (St:=PStateA) 2 [] bs) s
      (afdiag_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m s RNG)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz AddrAU.f___interceptor_trampoline_fwrite) fc None m (seg_rom psegs)).
  Proof.
    intros until lo. intros PRE SRC BYT LS IN P1 P2 A0 A1 A2 A3.
    destruct PRE as (SE & (errv & ERR) & (canary & SSP) & CLI & ARTC & RT & MI & ST & LO & HLO & SP47 & SHZ & SHW & TP
                     & RSTK & RSTKS & RIMG & RIMGS).
    destruct SE as (flags & mode & e & wend & tail & FC & FL40 & WST & E63).
    assert (ENV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv m).
    { clear - ARTC. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells in ARTC.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv.
      repeat match type of ARTC with _ /\ _ => let H1 := fresh "C" in destruct ARTC as [H1 ARTC] end.
      repeat (match goal with |- _ /\ _ => split end); assumption. }
    pose proof (cli_msg_shzA m P (zlength bs) CLI IN ltac:(lia) LS ltac:(lia)) as MSHZ.
    pose proof (cli_msg_winA m P (zlength bs) CLI P1 P2 LS) as MWIN.
    unfold HIGHMEM_LO in HLO. unfold AFDIAG_STK in LO, SHZ.
    eapply ImplAKit.implMDA_mono.
    { apply implMDA_of_implAM_fw.
      eapply (AsanFwriteSe6a.fwrite_run_seA (St:=PStateA) RNG) with (bs := bs) (p := P) (lo := lo) (canary := canary)
        (flags := flags) (mode := mode) (e := e) (wend := wend) (tail := tail);
        [ exact FC | exact FL40 | exact WST | exact E63 | exact SRC | exact BYT | lia
        | exact A0 | exact A1 | exact A2 | exact A3
        | exact ST | unfold AsanFwriteSe6a.FW_STK_SE; lia
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH; lia | exact SP47
        | exact SSP | exact MI | exact ENV
        | left; lia | left; lia
        | exact MSHZ | exact MWIN
        | exact RSTK | exact RIMG | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RIMG| lia| lia]
        | ].
      unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RIMGS| |];
        unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia. }
    cbv beta. intros [] s' RNG' ms' (-> & PO).
    unfold AsanFwriteSe6a.fwrite_se6a_post in PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mode' & m'
                    & -> & MU & WM & MI' & ST' & FC' & SSP' & ->).
    unfold afdiag_post. split; [reflexivity|]. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le_refl|].
    exists t0', t1', t2', (wz 1), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m'.
    split; [reflexivity|].
    split. { eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia. }
    split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|].
    split.
    { exists flags, mode', RSTDERR_BUF, RSTDERR_BUF, tail.
      split; [exact FC'|]. split; [exact FL40|]. split; [right; split; reflexivity| lia]. }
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

  (**       's statement *)
  Theorem afwrite_diag_okA : afwrite_diag_stmtA.
  Proof.
    unfold afwrite_diag_stmtA.
    intros d RNG s ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      PRE A3 (A2 & ARGS).
    pose proof PRE as (_ & _ & _ & _ & _ & _ & MI & _).
    destruct d; hnf in ARGS; try contradiction; destruct ARGS as (A0 & A1);
      cbn [Driver.io_diag Driver.io_S Driver.s_diag]; rewrite stderr_fwrite_posA by (vm_compute; reflexivity).
    - eapply (afwrite_msgA A_MSG_OOM (concat pieces_oom));
        [ exact PRE
        | apply ro_bytes_at; [exact MI| unfold A_MSG_OOM; lia| vm_compute; discriminate|
                              apply ro_bytes_b_sound; vm_compute; reflexivity]
        | apply bytes_range_decA; vm_compute; reflexivity
        | vm_compute; reflexivity
        | apply in_cli_decA; vm_compute; reflexivity
        | unfold A_MSG_OOM; lia
        | vm_compute; discriminate
        | exact A0
        | rewrite A1; f_equal; vm_compute; reflexivity
        | exact A2 | exact A3 ].
    - eapply (afwrite_msgA A_MSG_SHORT (concat pieces_short_hdr));
        [ exact PRE
        | apply ro_bytes_at; [exact MI| unfold A_MSG_SHORT; lia| vm_compute; discriminate|
                              apply ro_bytes_b_sound; vm_compute; reflexivity]
        | apply bytes_range_decA; vm_compute; reflexivity
        | vm_compute; reflexivity
        | apply in_cli_decA; vm_compute; reflexivity
        | unfold A_MSG_SHORT; lia
        | vm_compute; discriminate
        | exact A0
        | rewrite A1; f_equal; vm_compute; reflexivity
        | exact A2 | exact A3 ].
    - eapply (afwrite_msgA A_MSG_OVER (concat pieces_cfg_overrun));
        [ exact PRE
        | apply ro_bytes_at; [exact MI| unfold A_MSG_OVER; lia| vm_compute; discriminate|
                              apply ro_bytes_b_sound; vm_compute; reflexivity]
        | apply bytes_range_decA; vm_compute; reflexivity
        | vm_compute; reflexivity
        | apply in_cli_decA; vm_compute; reflexivity
        | unfold A_MSG_OVER; lia
        | vm_compute; discriminate
        | exact A0
        | rewrite A1; f_equal; vm_compute; reflexivity
        | exact A2 | exact A3 ].
  Qed.
End DiagFw.
