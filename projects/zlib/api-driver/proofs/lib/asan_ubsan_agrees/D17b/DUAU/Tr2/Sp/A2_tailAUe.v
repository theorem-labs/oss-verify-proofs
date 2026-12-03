(*                      (                                     ;                    layout): ROUTE KIT
   D17b/DUAU/Tr2/Sp/A2_tailAUe.v, the END of arm 2's CALL site, FRESH in the shape of          's ASan A_A02_tail.a2A_finA:
   from target_run+0x2b34 (snez s4,s3 ; ld s5,368(s1)), +0x2b3c the two locals' shadow poisoned again (0xf8; the band's
   shadow back at ASpFrame.fkband_cells; the invariant by A1_fkwA.minvo_bandA), j +0x35e4 the accounting clamp
   (Sites.acct_post_r2.acct_post_clamp_r2A) to the arm's post. Also: the note line's length (a2_line_okAU), the tail's
   frame bundle tbA and its carry through a V-window site (tbA_presFA). At the RA-1 instance LIB / LibRepA.hpA.
   Symbol plus offset only. *)
(* ---- the note line of arm 2's model is 1 .. 239 bytes long and bytes (BEFORE the image imports, as          's
        A_A02_tail: A26_linesA's tactics see the names they were written over) ---- *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc.
Import -(notations) ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ByteFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import A26_linesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require A2_modelA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma a2_line_okAU : forall two n used rc, 1 <= zlength (A2_modelA.s2A_line two n used rc) <= 239
  /\ Forall (fun ch => 0 <= ch < 256) (A2_modelA.s2A_line two n used rc).
Proof. intros. unfold A2_modelA.s2A_line. split; [line_len26| line_bytes26]. Qed.

(* ---- the tail ---- *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts Printf_zlines12 Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_hsiteA A_zallocA A_ksiteS A_ksiteA A1_fkwA AFpZoneA
  A_rsiteA ArmTopKitA ASpKitW RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 a2A_call_stmtA_r2 note_siteA_r2 report_siteGP_r2
  acct_post_r2 acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A02_walk AU_A21_libF AU_A21_lib AU_A02_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require A2_modelA ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation CB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB.
#[local] Abbreviation C8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8.
#[local] Abbreviation C1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1.
#[local] Abbreviation cells_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size.
#[local] Abbreviation a2_band_sh := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.a2A_call_stmtA_r2.a2_band_sh.
Local Notation wz z := (Z_to_bv 64 z).
Module WK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.
Module PR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.
Module LF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.
Module FK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_fkwA.
Module LW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.
Module AP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.

(* ===================================================================== *)
(** the D-state frames: ArmKit25A.mf / A_ksiteS.mfA (the same fields), an arm frame from one *)
(* ===================================================================== *)
Lemma arm_frame_of_mfA : forall (d d' : DS) K, A_ksiteS.mfA K d d' -> 0 <= K <= 64 -> arm_frame d d'.
Proof.
  intros d d' K A HK. destruct A.
  constructor; try congruence; unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX; try lia; assumption.
Qed.

Lemma mfA_trans : forall (k1 k2 : Z) (d d' d'' : DS), A_ksiteS.mfA k1 d d' -> A_ksiteS.mfA k2 d' d'' -> 0 <= k1 -> 0 <= k2 ->
  A_ksiteS.mfA (k1 + k2) d d''.
Proof.
  intros k1 k2 d d' d'' A B H1 H2. destruct A, B. constructor; try congruence; try lia.
  - destruct mfa_out as [n1 E1], mfa_out0 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - destruct mfa_arena as [n1 E1], mfa_arena0 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
Qed.

Section A2TailAU.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

  #[local] Ltac scr_lia :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS, A_V_OFF, A_V_SIZE in *; lia.

  (** the four scratch runs and their shadow ride through a step that keeps the client addresses outside a window missing
      the real frame [s1, s1 + 536) (AU_A21_libF.pscratchA_presFA's scratch half) *)
  Lemma scrkA_presFA : forall F (W : Z -> Prop) (m m' : mem), actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ W a) -> presFA AI F W m m' -> PR.scrkA F m -> PR.scrkA F m'.
  Proof.
    intros F W m m' AOK S1 TOP NWs P (P1 & P2 & P3 & P4 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
    pose proof (actx_okA_site F AOK) as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc). unfold ARM_STACK_A in ALS.
    unfold PR.scrkA. unfold shz0, shw, u8ro in *.
    split; [destruct P1 as (j & P1); exists j; eapply LF.rw_cells_presFA; [exact P| |exact P1]; intros a Ha;
            change (Z.of_nat _) with 64 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [destruct P2 as (j & P2); exists j; eapply LF.rw_cells_presFA; [exact P| |exact P2]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [destruct P3 as (j & P3); exists j; eapply LF.rw_cells_presFA; [exact P| |exact P3]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [destruct P4 as (j & P4); exists j; eapply LF.rw_cells_presFA; [exact P| |exact P4]; intros a Ha;
            change (Z.of_nat _) with 32 in Ha; apply LF.aclient_stk; [scr_lia| apply NWs; scr_lia]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z1]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W1]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z2]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W2]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z3]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W3]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z4]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha]|].
    eapply LF.wr_at_presFA; [exact P| |exact W4]; intros a Ha;
      apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32 a); [scr_lia| scr_lia| scr_lia| scr_lia| lia| intros x Hx; apply NWs; scr_lia| exact Ha].
  Qed.

  (** the tail's frame bundle: the slots, the scratch runs, the locals band (dlen37.i = dl, slen38.i = u), its shadow *)
  Definition tbA (F : actxA) (m : mem) (dl u : Z) : Prop :=
    pslotsA F m /\ PR.scrkA F m
    /\ (exists j0 j1 j2, rw_cells psegs m (ac_fr F + 32) [CB 32 j0; C8 (wz dl); CB 24 j1; C8 (wz u); CB 376 j2])
    /\ rw_cells psegs m (shadow_of (ac_fr F) + 4) a2_band_sh.

  (** the bundle rides through a site whose post keeps the client addresses outside V *)
  Lemma tbA_presFA : forall F (m m' : mem) dl u, actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    presFA AI F (winVA F) m m' -> tbA F m dl u -> tbA F m' dl u.
  Proof.
    intros F m m' dl u AOK S1 TOP P (PS & SK & (j0 & j1 & j2 & B) & SH).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmTopKitA.v_below_spA F AOK) as [VB _].
    assert (NWs : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a) by (intros a Ha Hw; unfold winVA in Hw; lia).
    pose proof (actx_okA_site F AOK) as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP' & FKR & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    split; [eapply LF.pslotsA_presFA; [exact S1| exact TOP| exact NWs| exact P| exact PS]|].
    split; [eapply scrkA_presFA; [exact AOK| exact S1| exact TOP| exact NWs| exact P| exact SK]|].
    split.
    { exists j0, j1, j2. eapply LF.rw_cells_presFA; [exact P| |exact B]. intros a Ha.
      change (Z.of_nat _) with 448 in Ha. right; right; left. eexists. split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      split; [unfold A_V_OFF, A_V_SIZE in VSZ; lia| intros Hw; unfold winVA, V_A, A_V_OFF in Hw; lia]. }
    eapply LF.rw_cells_presFA; [exact P| |exact SH]; intros a Ha.
    change (Z.of_nat (cells_size a2_band_sh)) with 56 in Ha.
    apply (LF.aclient_shadow_fk AI F (winVA F) _ (ac_fr F + 32) 448 a INF);
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size];
      try (unfold A_V_OFF, A_V_SIZE in VSZ; lia); try (clear - FR32; Z.div_mod_to_equations; lia).
    - intros x Hx Hw. unfold winVA, V_A, A_V_OFF in Hw. lia.
    - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
      rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *. lia.
  Qed.

  (** the two locals' shadow bytes inside a2_band_sh, and the band's shadow back at fkband_cells once both are 0xf8 *)
  Lemma a2_band_bytesA : forall (m : mem) B, rw_cells psegs m (B + 4) a2_band_sh ->
    rw_cells psegs m (B + 8) [C1 (Z_to_bv 8 0)] /\ rw_cells psegs m (B + 12) [C1 (Z_to_bv 8 0)].
  Proof.
    intros m B H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.a2A_call_stmtA_r2.a2_band_sh in H.
    set (fk := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) in *.
    assert (S0 : cells_size (firstn 4 fk) = 4%nat) by reflexivity.
    assert (S2 : cells_size (firstn 3 (skipn 5 fk)) = 3%nat) by reflexivity.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [_ H].
    rewrite S0 in H. apply PR.rw_cells_consA in H as [H8 H].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [_ H].
    rewrite S2 in H. apply PR.rw_cells_consA in H as [H12 _].
    split; [eapply PR.rw_cells_eqaddrA; [exact H8| lia]| eapply PR.rw_cells_eqaddrA; [exact H12| cbn; lia]].
  Qed.

  Lemma band_sh_poisonA : forall (m m1 : mem) B, 0 <= B -> B + 60 <= 2^64 ->
    rw_cells psegs m (B + 4) a2_band_sh ->
    munch [(B + 8, B + 9); (B + 12, B + 13)] m m1 -> wmono psegs m m1 ->
    rw_cells psegs m1 (B + 8) [C1 (Z_to_bv 8 248)] -> rw_cells psegs m1 (B + 12) [C1 (Z_to_bv 8 248)] ->
    rw_cells psegs m1 (B + 4) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells.
  Proof.
    intros m B0 B BL BH H MU WM P8 P12. rename B0 into m1.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.a2A_call_stmtA_r2.a2_band_sh in H.
    set (fk := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells) in *.
    assert (E : fk = firstn 4 fk ++ [C1 (Z_to_bv 8 248)] ++ firstn 3 (skipn 5 fk)
                     ++ [C1 (Z_to_bv 8 248)] ++ skipn 9 fk) by reflexivity.
    assert (S0 : cells_size (firstn 4 fk) = 4%nat) by reflexivity.
    assert (S2 : cells_size (firstn 3 (skipn 5 fk)) = 3%nat) by reflexivity.
    assert (S4 : cells_size (skipn 9 fk) = 47%nat) by reflexivity.
    assert (S5 : cells_size [C1 (Z_to_bv 8 248)] = 1%nat) by reflexivity.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H0 H].
    rewrite S0 in H. apply PR.rw_cells_consA in H as [_ H].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m _ _ _)) in H as [H1 H].
    rewrite S2 in H. apply PR.rw_cells_consA in H as [_ H2].
    assert (H0' : rw_cells psegs m1 (B + 4) (firstn 4 fk))
      by (eapply rw_cells_transport; [exact H0| exact MU| exact WM| rewrite S0; cbn [disjoint_from]; lia]).
    assert (H1' : rw_cells psegs m1 (B + 9) (firstn 3 (skipn 5 fk))).
    { eapply PR.rw_cells_eqaddrA; [eapply rw_cells_transport; [exact H1| exact MU| exact WM|]| cbn; lia].
      rewrite S2. cbn [disjoint_from cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]. lia. }
    assert (H2' : rw_cells psegs m1 (B + 13) (skipn 9 fk)).
    { eapply PR.rw_cells_eqaddrA; [eapply rw_cells_transport; [exact H2| exact MU| exact WM|]| cbn; lia].
      rewrite S4. cbn [disjoint_from cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize]. lia. }
    rewrite E.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m1 _ _ _)). split; [exact H0'|].
    rewrite S0. apply PR.rw_cells_joinA; [eapply PR.rw_cells_eqaddrA; [exact P8| lia]|]. rewrite S5.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABytes.rw_cells_app psegs m1 _ _ _)).
    split; [eapply PR.rw_cells_eqaddrA; [exact H1'| lia]|]. rewrite S2.
    apply PR.rw_cells_joinA; [eapply PR.rw_cells_eqaddrA; [exact P12| lia]|]. rewrite S5.
    eapply PR.rw_cells_eqaddrA; [exact H2'| lia].
  Qed.

  (* ===================================================================== *)
  (** the sites, the laws (                    ONE LAWS hypothesis with Lets), the allocator law HEAPFK *)
  (* ===================================================================== *)
  Hypothesis LAWS : LW.asan_lawsA_r2 AI glob_shzA.
  Let GS_ACI := LW.al_gs_frame _ _ LAWS.
  Let ACI_DSLC := LW.al_aci_dslc _ _ LAWS.
  Let ACI_ERRNO := LW.al_aci_errno _ _ LAWS.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Let ACI_AUXV := LW.al_aci_auxv _ _ LAWS.
  Let ACI_FILE := LW.al_aci_file _ _ LAWS.
  Let ACI_BUF := LW.al_aci_buf _ _ LAWS.
  Let ACI_SSP := LW.al_aci_ssp _ _ LAWS.
  Let ACI_BUFH := LW.al_aci_bufh _ _ LAWS.
  Let ACI_RSEG := LW.al_aci_rseg _ _ LAWS.
  (** the representation's two laws at LIB (acct_post_r2's shapes) *)
  Hypothesis LRF : AP.lr_frame_lawA LIB.
  Hypothesis LRV : AP.lr_vm_lawA LIB.
  (** the accounting clamp at +0x35e4 *)
  Hypothesis ACCT : AP.acct_post_clamp_r2A_stmt LIB LibRepA.hpA AI glob_shzA.

  (** [a2_endA]: +0x2b34 (keep's return, the no-report branch): snez s4,s3 ; ld s5,368(s1) ; +0x2b3c the two locals'
      shadow poisoned again (0xf8) ; j +0x35e4, the clamp, to the arm's post *)
  Lemma a2_endA : forall (F : actxA) (RNG0 RNG : footprint) (m00 m : mem) (d00 d4 : DS) (s : PStateA) (c : vmc)
      (dl u rcv K : Z) (s0 : word) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x25 x28 x29 x30 x31 : word),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
    fpA F RNG0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
    MemInvAc LIB LibRepA.hpA AI glob_shzA F RNG d4 s m c ->
    tbA F m dl u -> presFA AI F (winArmA F) m00 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d00 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d00 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d00 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d00 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d00 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d00 ->
    dinv d4 -> A_ksiteS.mfA K d00 d4 -> 0 <= K <= 64 -> -2^31 <= rcv < 2^31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
      (fun ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG
         /\ arm_postA LIB LibRepA.hpA AI glob_shzA F 2%N d00 m00 (wz (ac_gp F)) (wz RATP_A) s0
              (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA 2 (rc_okZ rcv) d4) s RNG ms')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 s0 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
              x18 (wz rcv) x20 x21 (wz 2) (wz (shadow_of (ac_fr F))) (wz 1) x25 (wz (V_A F)) (wz (V_A F + 576))
              x28 x29 x30 x31)
         FR (wz WK.AU_UU_TAIL) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 m d00 d4 s c dl u rcv K s0 FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x25
           x28 x29 x30 x31 AOK ESP ETOP FP0 FPK MC (PS & SK & (j0 & j1 & j2 & B) & SH) PR0 NOK NLE NSK DI MF K0 RC FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB LibRepA.hpA glob_shzA F RNG0 RNG RNG
                  d4 s m c AOKs MC FPK FP0) as FP.
    destruct (proj1 (A_minvA.MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG d4 s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZS & SW & SZV & GLOB & VH & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    unfold A_V_OFF, A_V_SIZE in VSZ.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    assert (SF : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply A_minvA.shadow_of_div.
    assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    assert (SFB : SHB <= shadow_of (ac_fr F) /\ shadow_of (ac_fr F) + 64 <= ac_lo F)
      by (rewrite SF; unfold SHB; clear - BK AL ALO IMG0 VSZ; Z.div_mod_to_equations; lia).
    unfold SHB in SFB.
    destruct (PR.arm2_slotsA F m PS) as (_ & _ & _ & _ & S368).
    (* ==== +0x2b34: snez s4,s3 ; ld s5,368(s1) ==== *)
    eapply (WK.au2_s5 FR fc (ac_s1 F) (V_A F) (shadow_of (ac_fr F)) _ RNG m rcv (wz (ac_fr F + 160)));
      [ exact RC | lia | lia | exact MI | exact S368 | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia] |].
    (* ==== +0x2b3c: li a0,-8 ; sb a0,8(s7) ; sb a0,12(s7) ; j +0x35e4 ==== *)
    destruct (a2_band_bytesA m (shadow_of (ac_fr F)) SH) as (B8 & B12).
    eapply (WK.au2_x FR fc (ac_s1 F) (V_A F) (shadow_of (ac_fr F)) _ RNG m (Z_to_bv 8 0) (Z_to_bv 8 0));
      [ lia | lia | exact MI | exact B8 | exact B12
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia] |].
    intros m' MU WM MI' P8 P12.
    assert (E8 : Z_to_bv 8 (-8) = Z_to_bv 8 248) by (apply bv_eq; reflexivity).
    rewrite E8 in P8, P12.
    set (Wb := [(shadow_of (ac_fr F) + 8, shadow_of (ac_fr F) + 9); (shadow_of (ac_fr F) + 12, shadow_of (ac_fr F) + 13)]) in *.
    assert (FW : FK.band_ivsA F Wb).
    { unfold FK.band_ivsA, Wb, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS.
      repeat (apply Forall_cons; [cbn [fst snd]; split; [lia| right; lia]|]). apply Forall_nil. }
    destruct (FK.minvo_bandA LIB LibRepA.hpA AI glob_shzA LRF GS_ACI ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE
                ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG F RNG d4 s m m' c LA LBL errv Wb AOKs MO MU WM MI' FW) as (MO' & PRb).
    assert (DJs : disjoint_from Wb (ac_s1 F) 536) by (unfold Wb; cbn [disjoint_from]; lia).
    assert (DJh : disjoint_from Wb (shadow_of (ac_s1 F)) 68).
    { unfold Wb; cbn [disjoint_from]. rewrite !A_minvA.shadow_of_div in *. unfold SHB in *.
      clear - SF ALO ALS ESP BK AL IMG0 VSZ. Z.div_mod_to_equations. lia. }
    assert (PS' : pslotsA F m') by exact (PR.pslotsA_munchA F m m' Wb PS MU WM DJs).
    assert (SK' : PR.scrkA F m')
      by (eapply PR.scrkA_munchA; [exact SK| exact MU| exact WM| lia| rewrite ESP; clear - A32; Z.div_mod_to_equations; lia
                                  | exact DJs| exact DJh]).
    assert (B' : rw_cells psegs m' (ac_fr F + 32) [CB 32 j0; C8 (wz dl); CB 24 j1; C8 (wz u); CB 376 j2]).
    { eapply rw_cells_transport; [exact B| exact MU| exact WM|]. change (Z.of_nat _) with 448.
      unfold Wb; cbn [disjoint_from]. rewrite SF in *. unfold SHB in *. clear - SF BK AL AH IMG0 VSZ. Z.div_mod_to_equations. lia. }
    assert (SH' : rw_cells psegs m' (shadow_of (ac_fr F) + 4) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)
      by (eapply band_sh_poisonA; [lia| lia| exact SH| exact MU| exact WM| exact P8| exact P12]).
    assert (PSC' : pscratchA F m').
    { destruct SK' as (R1 & R2 & R3 & R4 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4).
      split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
      split; [exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes [CB 32 j0; C8 (wz dl); CB 24 j1; C8 (wz u); CB 376 j2]);
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS;
              exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitW.rw_cells_as_CB m' _ _ 448 B' eq_refl)|].
      split; [exact SH'|]. split; [exact Z1|]. split; [exact W1|]. split; [exact Z2|]. split; [exact W2|].
      split; [exact Z3|]. split; [exact W3|]. split; [exact Z4| exact W4]. }
    assert (MC' : MemInvAc LIB LibRepA.hpA AI glob_shzA F RNG d4 s m' c)
      by (apply (proj2 (A_minvA.MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG d4 s m' c)); exists LA, LBL, errv; exact MO').
    (* ==== the clamp: +0x35e4 = acct_tailK_r2.A_TAIL_CLAMP ==== *)
    set (rcz := if rcv =? 0 then 0 else 1).
    assert (RZ : Z.min rcz 2 = rc_okZ rcv)
      by (subst rcz; unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rcv =? 0); reflexivity).
    assert (EA : WK.AU_ACCT = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP)
      by (unfold WK.AU_ACCT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP; reflexivity).
    rewrite EA, <- RZ.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono; [| intros ms'' H''; split; [exact FPK| exact H'']].
    pose proof (ACCT LRF LRV GS_ACI ACI_FILE ACI_BUF F RNG 2%N d00 d4 m00 m' s c rcz x1 x5 x6 x7 s0 (wz (-8)) x11 x12 x13 x14
                  x15 x16 x17 x18 (wz rcv) x25 x28 x29 x30 x31 FR fc) as KA.
    unfold AP.acct_goalA, arm_regsA in KA. rewrite <- ESP in KA.
    apply KA; [subst rcz; destruct (rcv =? 0); lia|].
    unfold AP.acct_preA.
    split; [exact AOK|]. split; [exact ESP|]. split; [exact ETOP|]. split; [exact FP|].
    split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|].
    split; [subst rcz; destruct (rcv =? 0); lia|]. split; [cbn; lia|].
    split; [exact MC'|]. split; [exact PS'|]. split; [exact PSC'|].
    split; [eapply A_hsiteA.presFA_transA; [exact PR0| exact PRb]|].
    split; [exact DI|]. split; [exact (arm_frame_of_mfA d00 d4 K MF K0)| exact FRM].
  Qed.
End A2TailAU.
