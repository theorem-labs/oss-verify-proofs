(*                      EDITION 3 (REPLACE of the placed ed.2         ;             route S,                      ): over the NEW
   sibling                           ed.1 (= the placed dcopy_call_site_r2 ed.3 + ONE premise `AMalloc_iface.aresv_ok (ac_L F)
   RESV` right after `actx_siteA F -> fpA F RNG ->`;          's finding: A_copyCS l.133 needs it). The ONLY changes from ed.2:
   the Require of the site and `Module DC` name dcopy_call_site_r2R (the hypothesis name dcopy_call_site_r2 and its type text
   DC.dcopy_call_site_r2_stmt .. stay), and ONE proof bullet `- exact RESVOK.` at the copy call (the arm's own premise
   aresv_ok (ac_L F) RESV, intro'd as RESVOK). No new row hypothesis; the conclusion is unchanged.
   EDITION 2 (supersedes         ): over Sites/dcopy_call_site_r2 ED.3 (                   /       ), which
   adds ONE premise, PenvA.penvA RNG m at the granted memory. The only change here: one bullet at the copy call (after
   `- exact GP.`), m := m3, RNG := RNG3, proved as the refused branch proves the same goal (A_ksiteA.penvA_m_zkeepA over
   ZP3 / HP2 / HP3 / PENm2, and MIA.penvA_rng_mono over FPL3 / PENr2). dcopy_call_site_r2 ED.3 is not placed yet (    ).
   Edition-1 header:
                        (claim AU_A12;         R1, R3,    ,    ,     ,     ; RA-1 ed.2): the PROOF of Seg/AU_A12.v
   (ASan+UBSan arm 12, OP_DEF_COPY, api r2         , pin             82286177, lps         ), symbol plus offset. Top theorem:
   AU_A12_proof (Section ArmAU12I). Route:          's Pf/AU_A21_proof.v (        ) and my UBSan U_A12_proof (        ) over
   the AU vocabulary: dcopy_AU12 = arm_stmtA 12 from the AU sites as Section hypotheses (free srep / trep / hp), then
   ArmBudA.arm_stmtAxB_of0 with BK12 / BKK12 (   ) at the RA-1 instance. The machine pieces: Pf/AU_A12_walkF (evtF form).
   Flow (target_run+0xe00 .. the +0x35e4 clamp): hn word at s1 + 504 (ASpFrame.A_SCR4, inside pscratchA) := 0; want_def
   (want_def_siteA_r2 ED.3 want_def_siteA_r2_stmt3: for hn <> 0 its post keeps the shadow byte value and writability of
   [hn, hn + 8)); NULL -> rc 2; dsl_zalloc (zalloc_siteA_r2) refused -> rc 2; deflateCopy (dcopy_call_site_r2); dsl_note
   (note_siteA_r2, or at the pending representation HL.librepPendA when rc = Z_OK); rc <> Z_OK -> rc 1; else dsl_hput
   (A_hputLS.hput_siteLA_stmt) -> rc 0; every exit through acct_post_r2.acct_post_clamp_r2A.
   Section hypotheses of the instance Section ArmAU12I, each a published statement at LIBA / HPA:
     want_def_siteA_r2_stmt3, zalloc_siteA_r2, dcopy_call_site_r2, note_siteA_r2, note_siteA_r2_pend, hput_siteLA,
     acct_post_clamp_r2A, the acct_post_r2 laws LRF LRV GSF ACIF ACIB, zalloc's laws MSETF LR_ARENA ACI_DSLC ACI_ERRNO
     ACI_GOTSTD ACI_STDC ACI_AUXV, penvA's ACI_SSP ACI_BUFH ACI_RSEG (A_ksiteA.penvA_m_zkeepA), the model op Z12 (R4), and
     BK12 / BKK12 : ArmBudA.bud_keepA / blk_keepA at 12 (   ).
   Imports: all placed in       (want_def_siteA_r2 ED.3          since       's round l0bo; my walk piece                
            since round l0br). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Cells Step InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA ShadowA StackA ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells VmRepA DState ArmSpecA DslMonad DslRunD DslZlibD DslZlibDA ZArmsGen ZArmsD ZHooksD DslPrimD BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_ksiteS A_ksiteA AFpZoneA ShadowKitA A_zallocA A_hnslotA A_hputLS LibRepA RelroLawsA AKitDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_copyL.   (* copy_line, zline_def_copy: image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts.   (* bytes_ok_*: qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_def_siteA_r2 zalloc_siteA_r2 dcopy_call_site_r2R note_siteA_r2 acct_tailK_r2 acct_post_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require acct_tailK_r2_proof.   (* tail_sepA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A12.   (* the row statement, ed.2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_lib AU_A21_libF.   (*          's shared frame facts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A12_walkF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module WK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A12_walkF.
Module LF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.
Module L21 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.
Module HN := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.
Module HL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hputLS.
Module WD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.
Module ZS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.zalloc_siteA_r2.
Module DC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dcopy_call_site_r2R.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module AP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.
Module MIA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.
Module IK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.

Lemma AU12_ENTRY_arm : WK.AU12_ENTRY = A_ARM_ENTRY 12.
Proof. vm_compute. reflexivity. Qed.

(** eight bytes as one word cell (11-15 D17b/Both/DUA/Sp/A_defcopyA.v l.74 rw_cells_CB8_C8CA, restated,    ) *)
Lemma rw_cells_CB8_C8A12 : forall m A bs, rw_cells psegs m A [CB 8 bs] -> rw_cells psegs m A [C8 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.le8_of_bytes. exact HL.
Qed.

(** library-step frames (A_ksiteS.mfA) compose, and arm 12's total (want_def 6 + deflateCopy 5 + the note 1 = 12) is an arm
    frame (         's AU_A21_lib.arm_frame_mfA1 / mfA2 proofs, for any k up to 12) *)
Lemma mfA_trans12 : forall k1 k2 (d d1 d2 : DS), 0 <= k1 -> 0 <= k2 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k1 d d1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k2 d1 d2 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA (k1 + k2) d d2.
Proof.
  intros k1 k2 d d1 d2 K1 K2 A B. destruct A, B.
  constructor; try congruence; try lia.
  - destruct mfa_out as [n1 E1], mfa_out0 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - destruct mfa_arena as [n1 E1], mfa_arena0 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
Qed.
Lemma arm_frame_mfAk : forall k (d d1 : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k d d1 -> 0 <= k <= 12 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d1.
Proof.
  intros k d d1 A K. destruct A.
  constructor; try congruence;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX; try lia; assumption.
Qed.

(** the arena grant moves no counted field (11-15 A_defcopyA.v l.87 mf_zgrantA, mfA form,    ) *)
Lemma mfA_zgrantA12 : forall (d : DS) p t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 0 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA d p t).
Proof.
  intros d p t H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.zgrantA.
  constructor; cbn; try reflexivity; try lia; first [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.
(** the copy note's line (11-15 D17b/DP/Sp/P_dcopyO.v l.109, my U_A12_proof copy_line_lenO, over          's AU_A21_lib.sdecZ_lengthA;    ) *)
Lemma copy_line_lenA : forall tag rc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength tag <= 200 ->
  1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_copyL.copy_line tag rc) <= 239.
Proof.
  intros tag rc LT. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_copyL.copy_line, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength, DslZlib.nl in *.
  cbv delta [DslBytes.byte] in *.
  pose proof (L21.sdecZ_lengthA rc) as L1. cbv delta [DslBytes.byte] in L1. generalize dependent (sdecZ rc). intros.
  rewrite !length_app. cbn [Datatypes.length]. lia.
Qed.
(** dsl_hput's D-state step is a 0-graded frame (my U_A12_proof mf0_hput_shapeO over A_hsiteS.u8DA, mfA form;    ) *)
Lemma mfA0_hput_shape12 : forall (dA dk : DS) slot X,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.kill_frame
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.hclr slot (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA dA))) dk ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc dA <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe dA ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 0 dA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dk X).
Proof.
  intros dA dk slot X [E _] PC. rewrite E.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.hclr.
  destruct dA; cbn in *. destruct (Z.leb_spec d_fe d_pc); cbn; constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma rw_cells_nilA12 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Lemma mod64_mod32A : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

Section ArmAU12.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  (** the library's representations (A_hputLS / my AU dcopy site are stated over LibRepA.librepA of them) and hp *)
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> Prop.
  Variable trepA : mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation ZKD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.zkillD_def (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD).
  #[local] Abbreviation ZKI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.zkillD_inf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD).

  (** the sites (R3,     ), each the published statement *)
  Hypothesis want_def_siteA_r2_stmt3 : WD.want_def_siteA_r2_stmt3 RESV LIB hp AI glob_shzA.
  Hypothesis zalloc_siteA_r2 : ZS.zalloc_siteA_r2_stmt RESV LIB hp AI glob_shzA.
  Hypothesis dcopy_call_site_r2 : DC.dcopy_call_site_r2_stmt RESV srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  Hypothesis note_siteA_r2 : NS.note_siteA_r2_stmt LIB hp AI glob_shzA.
  Hypothesis note_siteA_r2_pend : forall o pv n nb,
    NS.note_siteA_r2_stmt (HL.librepPendA srep_defA srep_infA trepA tfpA o pv n nb) hp AI glob_shzA.
  Hypothesis hput_siteLA : HL.hput_siteLA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA ZKD ZKI.
  Hypothesis acct_post_clamp_r2A : AP.acct_post_clamp_r2A_stmt LIB hp AI glob_shzA.
  (** the laws the accounting tail takes (acct_post_r2) *)
  Hypothesis LRF : AP.lr_frame_lawA LIB.
  Hypothesis LRV : AP.lr_vm_lawA LIB.
  Hypothesis GSF : AP.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : AP.aci_file_factA AI.
  Hypothesis ACIB : AP.aci_buf_factA AI.
  (** the laws zalloc_siteA_r2 takes beyond those (its premises MSETF, LR_ARENA, ACI_DSLC, ACI_ERRNO, the RELRO laws,
      ACI_AUXV; 11-15 A_defcopyA.v l.164-206 Section hypotheses of the same names) *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d = (p, n) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks b ->
    LIB m b ps LA LBL -> LIB m d ps ((p, A, n) :: LA) LBL.
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) /\
    fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) /\
    fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL + 8 <= snd iv.
  (** penvA's memory half through the allocator call (A_ksiteA.penvA_m_zkeepA's Section facts; 11-15 A_defcopyA.v l.197-199) *)
  Hypothesis ACI_SSP : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) /\
    fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___stack_chk_guard /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) /\
    fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ofl_lock /\ (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) /\
    fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.seg0_lo /\ (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.seg0_hi + 0x1000)) <= snd iv.
  (** the model op (R4) *)
  Hypothesis Z12 : zstepD 12%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_def_copy
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD
                                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.

  (** read / writable facts survive a step that keeps exactly the bytes they cover *)
  Lemma bytes_at_keep_at : forall (m m' : mem) A bs,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m A bs ->
    (forall i, (i < length bs)%nat -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + Z.of_nat i)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + Z.of_nat i))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m' A bs.
  Proof.
    intros m m' A bs (H0 & H1 & H) E. split; [exact H0|]. split; [exact H1|].
    intros i Hi. rewrite <- (H i Hi). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd. rewrite (E i Hi). reflexivity.
  Qed.
  Lemma wr_at_keep_at : forall (m m' : mem) A n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m A n ->
    (forall i, 0 <= i < n -> wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + i)) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (A + i)) <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at psegs m' A n.
  Proof. intros m m' A n (H0 & H1 & H) E. split; [exact H0|]. split; [exact H1|]. intros i Hi. apply E; [exact Hi| apply H; exact Hi]. Qed.

  #[local] Ltac scr_lia12 :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS, A_V_OFF, A_V_SIZE in *; lia.

  (** the arm's scratch (pscratchA) at the join when the arm passed hn = s1 + 504 to want_def: pieces 1 - 3, 5, 6 ride
      through [presFA F W] as in          's AU_A21_libF.pscratchA_presFA (W touches the real frame only in the hn word);
      SCR4 is rebuilt from the hn word at m' and its other 24 bytes; its shadow from the kept hn shadow byte (want_def ED.3)
      and the other three bytes *)
  Lemma pscratchA_hn : forall F (W : Z -> Prop) (m0 m' : mem) w,
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 536 -> W a -> ac_s1 F + 504 <= a < ac_s1 F + 512) ->
    (forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ W a) ->
    presFA AI F W m0 m' -> pscratchA F m0 ->
    rw_cells psegs m' (ac_s1 F + 504) [C8 w] ->
    m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + 504)))
      = m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + 504))) ->
    (wview psegs m0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + 504))) <> None ->
     wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + 504))) <> None) ->
    pscratchA F m'.
  Proof.
    intros F W m0 m' w AOK S1 TOP NWs NWf P (P1 & P2 & P3 & P4 & P5 & P6 & Z1 & W1 & Z2 & W2 & Z3 & W3 & Z4 & W4) HW SE SWv.
    pose proof (actx_okA_site F AOK) as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP' & FKR & FKA & VLOC0 & _).
    destruct VLOC0 as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc). unfold ARM_STACK_A in ALS.
    assert (NW' : forall a, ac_s1 F <= a < ac_s1 F + 536 -> ~ (ac_s1 F + 504 <= a < ac_s1 F + 512) -> ~ W a)
      by (intros a Ha Hn Hw; apply Hn; apply NWs; assumption).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in P4, Z4, W4.
    (* SCR4 at m0: its two parts *)
    destruct P4 as (j & P4).
    pose proof (rw_cells_split_CB psegs m0 (ac_s1 F + 504) [] 32 j [] [8; 24]%nat P4 eq_refl) as P4s.
    cbn [mk_CB_cells app] in P4s.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m0 _ [_] _) P4s) as [_ R24].
    change (Z.of_nat (cells_size [CB 8 (firstn 8 j)])) with 8 in R24.
    assert (Z4a : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m0 (ac_s1 F + 504) 8)
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m0 (ac_s1 F + 504) 32); [lia| lia| lia| lia| lia| exact Z4]).
    assert (Z4b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m0 (ac_s1 F + 504 + 8) 24)
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m0 (ac_s1 F + 504) 32); [lia| lia| lia| lia| lia| exact Z4]).
    assert (W4a : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m0 (ac_s1 F + 504) 8)
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub psegs m0 (ac_s1 F + 504) 32); [lia| lia| lia| lia| lia| exact W4]).
    assert (W4b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m0 (ac_s1 F + 504 + 8) 24)
      by (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub psegs m0 (ac_s1 F + 504) 32); [lia| lia| lia| lia| lia| exact W4]).
    (* the one shadow byte of the hn word: nshz (s1 + 504) 8 = 1 *)
    assert (N1 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_s1 F + 504) 8) = 1).
    { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia. clear - A32 S1. Z.div_mod_to_equations. lia. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
    split; [destruct P1 as (j1 & P1); exists j1; eapply LF.rw_cells_presFA; [exact P| |exact P1]; intros a Ha;
            change (Z.of_nat _) with 64 in Ha; apply LF.aclient_stk; [scr_lia12| apply NW'; scr_lia12]|].
    split; [destruct P2 as (j2 & P2); exists j2; eapply LF.rw_cells_presFA; [exact P| |exact P2]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply LF.aclient_stk; [scr_lia12| apply NW'; scr_lia12]|].
    split; [destruct P3 as (j3 & P3); exists j3; eapply LF.rw_cells_presFA; [exact P| |exact P3]; intros a Ha;
            change (Z.of_nat _) with 8 in Ha; apply LF.aclient_stk; [scr_lia12| apply NW'; scr_lia12]|].
    split.
    { (* SCR4: the hn word at m' as 8 bytes, then the 24 carried bytes *)
      assert (R24' : rw_cells psegs m' (ac_s1 F + 504 + 8) [CB 24 (firstn 24 (skipn 8 j))]).
      { eapply LF.rw_cells_presFA; [exact P| |exact R24]. intros a Ha. change (Z.of_nat _) with 24 in Ha.
        apply LF.aclient_stk; [lia| apply NW'; lia]. }
      pose proof HW as [[HWf _] _].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes_length _ HWf) as HL. cbn [cells_size csize] in HL.
      assert (HB : rw_cells psegs m' (ac_s1 F + 504) [CB 8 (cells_bytes [C8 w])]).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact HW| | | reflexivity].
        - first [ (cbn [cells_wf]; split; [exact HL| exact I]) | (cbn; split; [first [exact HL| reflexivity| lia]| exact I]) ].
        - cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity. }
      assert (X : rw_cells psegs m' (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4)
                    ([] ++ [CB 8 (cells_bytes [C8 w]); CB 24 (firstn 24 (skipn 8 j))] ++ [])).
      { cbn [app]. apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m' _ [_] _)).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4. split; [exact HB|].
        change (Z.of_nat (cells_size [CB 8 (cells_bytes [C8 w])])) with 8. exact R24'. }
      pose proof (rw_cells_merge psegs m' _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
      eexists. exact Y. }
    split.
    { destruct P5 as (j5 & P5); exists j5; eapply LF.rw_cells_presFA; [exact P| |exact P5]; intros a Ha.
      change (Z.of_nat _) with 448 in Ha. right; right; left. eexists. split; [exact INF|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      split; [scr_lia12| apply NWf; scr_lia12]. }
    split.
    { eapply LF.rw_cells_presFA; [exact P| |exact P6]; intros a Ha.
      change (Z.of_nat (cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells)) with 56 in Ha.
      apply (LF.aclient_shadow_fk AI F W _ (ac_fr F + 32) 448 a INF);
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size];
        try scr_lia12.
      - intros x Hx. apply NWf. lia.
      - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia.
        rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in *. lia. }
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z1]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia12| scr_lia12| scr_lia12| scr_lia12| lia| intros x Hx; apply NW'; scr_lia12| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W1]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64 a); [scr_lia12| scr_lia12| scr_lia12| scr_lia12| lia| intros x Hx; apply NW'; scr_lia12| exact Ha]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z2]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia12| scr_lia12| scr_lia12| scr_lia12| lia| intros x Hx; apply NW'; scr_lia12| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W2]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8 a); [scr_lia12| scr_lia12| scr_lia12| scr_lia12| lia| intros x Hx; apply NW'; scr_lia12| exact Ha]|].
    split; [eapply LF.bytes_at_presFA; [exact P| |exact Z3]; intros a Ha; rewrite repeat_length in Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia12| scr_lia12| scr_lia12| scr_lia12| lia| intros x Hx; apply NW'; scr_lia12| exact Ha]|].
    split; [eapply LF.wr_at_presFA; [exact P| |exact W3]; intros a Ha;
            apply (LF.aclient_shadow_stk AI F W (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8 a); [scr_lia12| scr_lia12| scr_lia12| scr_lia12| lia| intros x Hx; apply NW'; scr_lia12| exact Ha]|].
    (* SCR4's shadow: [hn, hn + 8) by the kept byte, [hn + 8, hn + 32) through presFA, glued at the granule boundary *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4.
    split.
    { change 32 with (8 + 24).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_app psegs m' (ac_s1 F + 504) 8 24); [lia| lia| lia| lia| lia| lia| |].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro.
        eapply bytes_at_keep_at; [exact Z4a|]. intros i Hi. rewrite repeat_length in Hi.
        assert (I0 : i = 0%nat) by lia. subst i. rewrite Z.add_0_r. exact SE.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro.
        eapply LF.bytes_at_presFA; [exact P| |exact Z4b]; intros a Ha; rewrite repeat_length in Ha.
        apply (LF.aclient_shadow_stk AI F W (ac_s1 F + 504 + 8) 24 a); [lia| lia| lia| lia| lia| intros x Hx; apply NW'; lia| exact Ha]. }
    change 32 with (8 + 24).
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_app psegs m' (ac_s1 F + 504) 8 24); [lia| lia| lia| lia| lia| lia| |].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw.
      eapply wr_at_keep_at; [exact W4a|]. intros i Hi.
      rewrite N1 in Hi. assert (I0 : i = 0) by lia. subst i. rewrite Z.add_0_r. exact SWv.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw.
      eapply LF.wr_at_presFA; [exact P| |exact W4b]; intros a Ha.
      apply (LF.aclient_shadow_stk AI F W (ac_s1 F + 504 + 8) 24 a); [lia| lia| lia| lia| lia| intros x Hx; apply NW'; lia| exact Ha].
  Qed.

  #[local] Ltac slot_lia12 :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *; lia.

  (** the hn word's shadow byte rides through presFA over V's window (it shadows stack bytes at / above sp outside V) *)
  Lemma presFA_hn_sh : forall F (m m' : mem) hn, presFA AI F (winVA F) m m' ->
    0 <= hn -> ac_sp F <= hn -> hn + 8 <= 2^47 -> ~ winVA F hn ->
    m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn))
      = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn))
    /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn)) <> None ->
        wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of hn)) <> None).
  Proof.
    intros F m m' hn P H0 H1 H2 NW. apply P.
    - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB. pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc).
      Z.div_mod_to_equations. lia.
    - right; right; right; right. exists hn. split; [left; lia|]. split; [exact NW| reflexivity].
  Qed.

  (** what arm 12 writes in target_run's frames, end to end: V, and the hn word (want_def's hnWinA at hn = s1 + 504) *)
  Definition W12 (F : actxA) (a : Z) : Prop := winVA F a \/ (ac_s1 F + 504 <= a < ac_s1 F + 512).

  (** the arm's slots through [presFA F W] when W touches the real frame only in the hn word (the slot runs [0, 112),
      [176, 232), [240, 360), [368, 480) miss it; AU_A21_libF.pslotsA_presFA's proof) *)
  Lemma pslotsA_hn : forall F (W : Z -> Prop) (m m' : mem), ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    (forall a, ac_s1 F <= a < ac_s1 F + 536 -> W a -> ac_s1 F + 504 <= a < ac_s1 F + 512) ->
    presFA AI F W m m' -> pslotsA F m -> pslotsA F m'.
  Proof.
    intros F W m m' S1 TOP NW P (s' & SC & R1 & R2 & R3 & R4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_runs_size s') as (Z1 & Z2 & Z3 & Z4).
    assert (NW' : forall a, ac_s1 F <= a < ac_s1 F + 504 -> ~ W a) by (intros a Ha Hw; pose proof (NW a ltac:(lia) Hw); lia).
    exists s'. split; [exact SC|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4 in *.
    split; [|split; [|split]].
    - eapply LF.rw_cells_presFA; [exact P| |exact R1]. intros a Ha. rewrite Z1 in Ha. apply LF.aclient_stk; [slot_lia12| apply NW'; slot_lia12].
    - eapply LF.rw_cells_presFA; [exact P| |exact R2]. intros a Ha. rewrite Z2 in Ha. apply LF.aclient_stk; [slot_lia12| apply NW'; slot_lia12].
    - eapply LF.rw_cells_presFA; [exact P| |exact R3]. intros a Ha. rewrite Z3 in Ha. apply LF.aclient_stk; [slot_lia12| apply NW'; slot_lia12].
    - eapply LF.rw_cells_presFA; [exact P| |exact R4]. intros a Ha. rewrite Z4 in Ha. apply LF.aclient_stk; [slot_lia12| apply NW'; slot_lia12].
  Qed.

  (** EVERY EXIT (U_A12's dcopy_exit, AU form): at the tail's rc clamp +0x35e4 with s4 = rcz (<= 2), the arm's memory mn,
      the invariant at the noted / filed D-state dn; the frames ride from the entry m through W12 *)
  Lemma dcopy_exitA : forall F RNG RNGn (d dn : DS) (m mn : mem) (sn : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
      (cn : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (rcz : Z) (w : word)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s9 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    0 <= rcz <= 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNGn ->
    MemInvAc LIB hp AI glob_shzA F RNGn dn sn mn cn -> pslotsA F m -> pscratchA F m ->
    presFA AI F (W12 F) m mn -> rw_cells psegs mn (ac_s1 F + 504) [C8 w] ->
    mn (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + 504)))
      = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + 504))) ->
    (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + 504))) <> None ->
     wview psegs mn (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + 504))) <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv dn -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d dn ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNGn
      (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNGn
         /\ arm_postA LIB hp AI glob_shzA F 12 d m (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
              (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 12) rcz dn) sn RNGn ms'')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (arm_regsA F ra (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A)
            t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rcz) (wz (Z.of_N 12)) s9 t3 t4 t5 t6)
         FR (wz WK.AU12_ACCT) fc None mn (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros until fc. intros AOK S1SP S1TOP FP NOK NLE NSK RCB FPK MC PSL PSC PR HN SE SWv DIn AFn FRMn.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & _).
    pose proof VLOC as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL. unfold ARM_STACK_A in ALS.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2_proof.tail_sepA F AOK S1SP) as SEP.
    unfold V_A, A_V_OFF, A_V_SIZE in SEP.
    assert (EA : WK.AU12_ACCT = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP) by (vm_compute; reflexivity).
    rewrite EA.
    assert (EZ : Z.min rcz 2 = rcz) by lia.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono;
      [| intros ms'' H''; split; [exact FPK| rewrite <- EZ; exact H'']].
    eapply (acct_post_clamp_r2A LRF LRV GSF ACIF ACIB F RNGn 12%N d dn m mn sn cn rcz); [lia|].
    rewrite EZ. unfold AP.acct_preA.
    split; [exact AOK|]. split; [exact S1SP|]. split; [exact S1TOP|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG RNGn RNGn dn sn mn cn AOKs MC FPK FP)|].
    split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [cbn; lia|].
    split; [exact MC|].
    split.
    { eapply (pslotsA_hn F (W12 F) m mn); [exact S1SP| lia| | exact PR| exact PSL].
      intros a Ha [Hw|Hw]; [unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw; lia| exact Hw]. }
    split.
    { eapply (pscratchA_hn F (W12 F) m mn w); [exact AOK| exact S1SP| lia| | | exact PR| exact PSC| exact HN| exact SE| exact SWv].
      - intros a Ha [Hw|Hw]; [unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw; lia| exact Hw].
      - intros a Ha [Hw|Hw]; [unfold winVA, V_A, A_V_OFF, A_V_SIZE in Hw; lia| lia]. }
    split.
    { eapply (LF.presFA_widen AI F); [| exact PR].
      intros x [X|X]; [exact (LF.winVA_arm F x X)|].
      unfold winArmA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4. right; right; right; right; left. lia. }
    split; [exact DIn|]. split; [exact AFn| exact FRMn].
  Qed.

  Theorem dcopy_AU12 : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 12%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1SP S1TOP FP [c MIc] PSL PSC DI ROOM RESVOK NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (proj1 (MIA.MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MIc) as (LA & LBL & errv & MO).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD.
    (* ==== the accounting after the op: accountD = modify account_funA (as          's AU_A21) ==== *)
    eapply (IK.implMDA_bind RNG _ _ s
              (fun p s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
                 (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                    /\ arm_postA LIB hp AI glob_shzA F 12 d m (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
                         (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 12) (fst p) (snd p)) s' RNG' ms'') ms')).
    2: { intros p s' RNG' ms' H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
         unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify. cbv beta.
         apply IK.implMDA_ret. exact H. }
    (* ==== the op: dtD_step 12 = zstepD 12 = op_def_copy ==== *)
    match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step ?T 12%N d] =>
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step T 12%N d) with (zstepD 12%N d) end.
    rewrite Z12. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_def_copy.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & SMF3 & UZ2 & UZ1 & RV & VIM & VAB & SMF0 & SMF23 & ATR).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    assert (ALS' : ac_lo F + 131072 <= ac_sp F) by (unfold ARM_STACK_A in ALS; exact ALS).
    destruct ROOM as (RM & PROG0).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FFAK & FV & FVS & FFR & FFRS).
    (* V in target_run's fake frame: its bounds (as A_hnslotA.V_belowA) *)
    assert (VR : 0 <= V_A F /\ V_A F + A_V_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP).
    { pose proof VLOC as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc) as AH. unfold A_V_SIZE in VR.
    unfold arm_regsA. rewrite <- AU12_ENTRY_arm.
    (* ==== the hn word: pscratchA's SCR4 run [s1 + 504, + 32), its first 8 bytes as one word ==== *)
    pose proof PSC as (_ & _ & _ & (j4 & P4) & _ & _ & _ & _ & _ & _ & _ & _ & Z4 & W4).
    pose proof (rw_cells_split_CB psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) [] 32 j4 []
                  [8; 24]%nat P4 eq_refl) as P4s.
    cbn [mk_CB_cells app] in P4s.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _) P4s) as [HC0 HCr].
    pose proof (rw_cells_CB8_C8A12 _ _ _ HC0) as HW0.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 in HW0, HCr, Z4, W4.
    (* ==== +0xe00: hn := 0 ; want_def(V, &hn) ==== *)
    (* the walk to want_def's entry FIRST (its memory m1 must exist before the bind's intermediate post is made) *)
    match goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA ?R ?cc ?ss ?QQ ?ms =>
        apply (LF.implMDA_evtF R cc ss QQ (fun ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA R cc ss QQ ms') ms);
        [| intros ms' Hms; exact Hms] end.
      eapply (WK.au12F_s0 _ RNG (ac_s1 F) (V_A F) _ m FR fc); [lia| lia| lia| exact MI| exact HW0| |].
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]. }
      intros m1 HN1 MU1 WM1 MI1. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      replace (ac_s1 F + 512) with (ac_s1 F + 504 + 8) in MU1 by lia.
      (* the invariant across the store (A_hnslotA: hn at / above sp, below the auxv bound, ArmStmtA r5) *)
      assert (MO1 : MIA.MemInvAo LIB hp AI glob_shzA F RNG d s m1 c LA LBL errv).
      { eapply (HN.minvo_hnA LIB hp AI glob_shzA); first [exact LRF| exact GSF| exact AOKs| exact MO| exact MU1| exact WM1| exact MI1| lia]. }
      pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ01 & SW1 & _).
      (* hn's shadow byte: zero at m (pscratchA), untouched by the store *)
      assert (SH0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + 504) 8).
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m (ac_s1 F + 504) 32); [lia| lia| lia| lia| lia| exact Z4]. }
      assert (SH1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m1 (ac_s1 F + 504) 8).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact SH0| exact MU1|].
        intros i Hi0. rewrite repeat_length in Hi0. cbn [outside]. split; [| exact I].
        assert (Hi : Z.of_nat i < Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_s1 F + 504) 8)) by lia.
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val in Hi by lia.
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB. clear - Hi S1SP ALO ALS' AL. Z.div_mod_to_equations. lia. }
      eapply IK.implMDA_bind.
      { eapply (want_def_siteA_r2_stmt3 F RNG d s m1 c LA LBL errv (ac_s1 F + 504)).
      - exact AOKs.
      - exact FP.
      - exact MO1.
      - exact DI.
      - exact SMF0.
      - exact SMF3.
      - apply atraces_inA; [exact ATR|]. unfold ATRACES_A. cbn [In]. solve [repeat (first [left; reflexivity| right])].
      - apply Forall_forall. intros r Hr. apply atraces_inA; [exact ATR|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.D2W_FREE_RAS in Hr. cbn [In] in Hr.
        repeat destruct Hr as [<-|Hr]; try contradiction; unfold ATRACES_A; cbn [In]; solve [repeat (first [left; reflexivity| right])].
      - exact PROG0.
      - exact RM.
      - exact RESVOK.
      - exact S1SP.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
          [| | | | | exact SZ01]; unfold ARM_STACK_A, WD.WD_STACK_A, KILL_STACK_A in *; lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw in *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
          [| | | | | exact SW1]; unfold ARM_STACK_A, WD.WD_STACK_A, KILL_STACK_A in *; lia.
      - right. split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4; reflexivity|].
        split; [eexists; exact HN1|]. split; [exact SH1|]. split; lia.
      - unfold WK.AU12_RET_WD. vm_compute. reflexivity.
      - exact FRM. }
    cbv beta. intros [w d1] s1 RNG1 ms1 [FPK1 PO1].
    unfold WD.wdA_postA3 in PO1. cbv beta iota in PO1.
    destruct PO1 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR1 & fc1 & m2 & c1 & pv
                     & -> & FRM1 & MC1 & PR1 & DI1 & MF1 & BW1 & HNC1 & SHK1 & WRES).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even WK.AU12_RET_WD) by (unfold WK.AU12_RET_WD; cbn; lia).
    (* ---- the frame facts from the entry m to m2 (the store, then want_def) ---- *)
    assert (HNZ : ac_s1 F + 504 <> 0) by lia.
    assert (PR01 : presFA AI F (W12 F) m m1).
    { eapply (LF.presFA_widen AI F); [| eapply HN.presFA_hnA; first [exact AOKs| exact HP| exact MU1| exact WM1| lia]].
      intros x [X|[_ X]]; [left; exact X| right; lia]. }
    assert (PR12 : presFA AI F (W12 F) m1 m2).
    { eapply (LF.presFA_widen AI F); [| exact PR1]. unfold WD.hnWinA. intros x [X|[_ X]]; [left; exact X| right; lia]. }
    pose proof (LF.presFA_trans AI F (W12 F) m m1 m2 PR01 PR12) as PR02.
    set (shn := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_s1 F + 504)) in *.
    assert (SHB01 : 0 <= shn < 2^64 /\ (shn < ac_s1 F + 504 \/ ac_s1 F + 512 <= shn)).
    { subst shn. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB. clear - S1SP ALO ALS' AL AH AAB AB47. Z.div_mod_to_equations. lia. }
    assert (SE1 : m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa shn) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa shn)).
    { apply MU1. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by lia. cbn [outside]. split; [lia| exact I]. }
    destruct (SHK1 HNZ) as [SE12 SW12].
    assert (SE02 : m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa shn) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa shn)) by (rewrite SE12; exact SE1).
    assert (SW02 : wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa shn) <> None -> wview psegs m2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa shn) <> None)
      by (intros X; apply SW12; apply WM1; exact X).
    destruct (HNC1 HNZ) as (w2 & HN2 & HNV2).
    destruct w as [[[[slot hnv] z] ds]|].
    2: { (* ===== want_def found no stream: SKIP (+0xe14 j +0x35e4 with s4 = 2) ===== *)
      subst pv. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
      apply IK.implMDA_ret.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      eapply (WK.au12F_s1 _ RNG1 (ac_s1 F) (V_A F) 0 m2 FR1 fc1); [lia| intros _| intros PNZ; exfalso; exact (PNZ eq_refl)].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.DSL_SKIP with 2.
      eapply (dcopy_exitA F RNG RNG1 d d1 m m2 s1 c1 2 w2).
      + exact AOK.
      + exact S1SP.
      + exact S1TOP.
      + exact FP.
      + exact NOK.
      + exact NLE.
      + exact NSK.
      + lia.
      + exact FPK1.
      + exact MC1.
      + exact PSL.
      + exact PSC.
      + exact PR02.
      + exact HN2.
      + exact SE02.
      + exact SW02.
      + exact DI1.
      + exact (arm_frame_mfAk 6 d d1 MF1 ltac:(lia)).
      + exact FRM1. }
    (* ===== a stream at pv: dsl_zalloc(V, 112), the CALL (sites/au/zalloc_siteA_r2) ===== *)
    destruct WRES as (PVP & SLT & HNR & NTH & PWSL). subst w2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG RNG1 RNG1 d1 s1 m2 c1 AOKs MC1 FPK1 FP) as FP1.
    destruct (proj1 (MIA.MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1 m2 c1) MC1) as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & SPC2 & MI2 & STK2 & AUX2
                       & RTC2 & SZ02 & SW2 & SHZV2 & GLOB2 & VH2 & (PENm2 & PENr2)).
    eapply LF.implMDA_walk.
    { intros P HPw. eapply (WK.au12F_s1 _ RNG1 (ac_s1 F) (V_A F) pv m2 FR1 fc1); [lia| intros PZ; lia| intros _; exact HPw]. }
    eapply IK.implMDA_bind.
    { eapply (zalloc_siteA_r2 MSETF LRF LR_ARENA GSF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACIF ACIB
                F RNG1 d1 s1 m2 c1 LA2 LBL2 errv2 (ac_sp F) 112 FR1 fc1).
      - exact AOKs.
      - exact FP1.
      - exact MO2.
      - exact RESVOK.
      - exact STK2.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.ZALLOC_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK. lia.
      - lia.
      - clear - A32. Z.div_mod_to_equations. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
          [| | | | | exact SZ02];
          unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.ZALLOC_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK in *; lia.
      - lia. }
    cbv beta. intros [ok d3] st3 RNG3 ms3 [FPL3 PO3].
    unfold ZS.zallocA_siteA_post in PO3.
    destruct PO3 as (z0 & z1 & z2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & z3 & z4 & z5 & z6 & m3 & -> & ZC3 & VH3 & CASE).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even WK.AU12_RET_ZA) by (unfold WK.AU12_RET_ZA; cbn; lia).
    pose proof ZC3 as (MI3 & ST3 & ERR3 & AUX3 & SOE3 & AEF3 & SO3 & PAY3 & CFG3 & SPC3 & RTC3 & SZ03 & SW3 & SHZV3 & GLOB3 & KEEP3 & PR23 & ZP3).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le (ac_L F) _ _ FPL3) as FPK3.
    (* the hn word and its shadow byte through the allocator call (presFA over V's window) *)
    assert (NWV : ~ winVA F (ac_s1 F + 504)) by (unfold winVA, V_A, A_V_OFF, A_V_SIZE in *; lia).
    pose proof (HN.hn_cell_keepA AI F m2 m3 (ac_s1 F + 504) (wz hnv) AOKs PR23 ltac:(lia) ltac:(lia) HN2) as HN3.
    destruct (presFA_hn_sh F m2 m3 (ac_s1 F + 504) PR23 ltac:(lia) ltac:(lia) ltac:(lia) NWV) as [SE23 SW23].
    assert (SE03 : m3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa shn) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa shn)) by (subst shn; rewrite SE23; exact SE02).
    assert (SW03 : wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa shn) <> None -> wview psegs m3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa shn) <> None)
      by (subst shn; intros X; apply SW23; apply SW02; exact X).
    assert (PR03 : presFA AI F (W12 F) m m3).
    { eapply LF.presFA_trans; [exact PR02|]. eapply (LF.presFA_widen AI F); [| exact PR23]. intros x X. left. exact X. }
    destruct ok.
    2: { (* ======== the arena refused: DSL_SKIP, back at +0xe2c with a0 = 0 -> the tail with s4 = 2 ======== *)
      destruct CASE as (Ed3 & Ea0 & V3 & CH3 & SCR3 & HP3 & LR3). subst d3. cbn [negb].
      assert (MC3 : MemInvAc LIB hp AI glob_shzA F RNG3 d1 st3 m3 c1).
      { exists LA2, LBL2, errv2.
        split; [exact V3|]. split; [exact REL2|]. split; [exact WF2|]. split; [exact CH3|]. split; [exact SCR3|].
        split; [exact HP3|]. split; [exact LR3|]. split; [exact AEF3|]. split; [exact SO3|]. split; [exact PAY3|]. split; [exact CFG3|].
        split; [exact IB12|]. split; [exact IB22|]. split; [exact IB32|]. split; [exact ERR3|]. split; [exact SPC3|].
        split; [exact MI3|]. split; [exact ST3|]. split; [exact AUX3|]. split; [exact RTC3|]. split; [exact SZ03|]. split; [exact SW3|].
        split; [exact SHZV3|]. split; [exact GLOB3|]. split; [exact VH3|].
        split.
        - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA AI);
            first [ exact AOKs| exact ZP3| exact HP2| exact HP3| exact PENm2| exact ACI_AUXV| exact ACI_DSLC| exact ACI_ERRNO
                  | exact ACI_GOTSTD| exact ACI_STDC| exact ACIF| exact ACIB| exact GSF| exact LRF| exact MSETF
                  | exact ACI_SSP| exact ACI_BUFH| exact ACI_RSEG ].
        - eapply (MIA.penvA_rng_mono); [exact FPL3| exact PENr2]. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
      apply IK.implMDA_ret.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      subst b0.
      eapply (WK.au12F_s2 _ RNG3 0 m3 FR1 fc1); [lia| intros _| intros X; exfalso; apply X; reflexivity].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.DSL_SKIP with 2.
      eapply (dcopy_exitA F RNG RNG3 d d1 m m3 st3 c1 2 (wz hnv)).
      + exact AOK.
      + exact S1SP.
      + exact S1TOP.
      + exact FP.
      + exact NOK.
      + exact NLE.
      + exact NSK.
      + lia.
      + exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK1 FPK3).
      + exact MC3.
      + exact PSL.
      + exact PSC.
      + exact PR03.
      + exact HN3.
      + exact SE03.
      + exact SW03.
      + exact DI1.
      + exact (arm_frame_mfAk 6 d d1 MF1 ltac:(lia)).
      + exact FRM1. }
    (* ======== granted: the fresh zeroed 128-byte block at A heads the arena; back at +0xe2c with a0 = A + 16 ======== *)
    destruct CASE as (p & A & Ed3 & Ea0 & RBR & LIVE & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & ZB3 & RA3 & RS3). subst d3 b0. cbn [negb].
    assert (GP : DC.zinl_grantA srep_defA srep_infA trepA tfpA hp AI glob_shzA F d1 s1 c1 LA2 LBL2 m2 (ac_sp F) 112 errv2 st3 RNG3 m3 p A).
    { unfold DC.zinl_grantA. split; [exact ZC3|]. split; [exact VH3|]. split; [exact RBR|]. split; [exact LIVE|]. split; [exact V3|].
      split; [exact REL3|]. split; [exact WF3|]. split; [exact CH3|]. split; [exact SCR3|]. split; [exact HP3|]. split; [exact LR3|].
      split; [exact ZB3|]. split; [exact RA3| exact RS3]. }
    assert (FP3 : fpA F RNG3) by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.fpA_monoK; [exact FPL3| exact FP1]).
    pose proof MF1 as [_ _ _ MFE1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MAN1 MPC1 MOB1 _ _ _ _].
    pose proof RM as (RM1 & RM2 & RM3).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX in RM2, RM3.
    pose proof RBR as RBR'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_range, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in RBR'.
    eapply LF.implMDA_walk.
    { intros P HPw. eapply (WK.au12F_s2 _ RNG3 (A + 16) m3 FR1 fc1); [lia| intros X; exfalso; lia| intros _; exact HPw]. }
    (* ==== the copy call: sites/au/dcopy_call_site_r2 at sp = ac_sp F ==== *)
    eapply IK.implMDA_bind.
    { eapply (dcopy_call_site_r2 F d1 s1 st3 RNG3 m2 m3 c1 LA2 LBL2 errv2 p A pv hnv slot z ds).
      - exact AOKs.
      - exact FP3.
      - exact RESVOK.
      - exact GP.
      - (* ed.2: dcopy_call_site_r2 ED.3's penvA RNG3 m3 (the refused branch's proof of the same goal) *)
        split.
        + eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.penvA_m_zkeepA AI);
            first [ exact AOKs| exact ZP3| exact HP2| exact HP3| exact PENm2| exact ACI_AUXV| exact ACI_DSLC| exact ACI_ERRNO
                  | exact ACI_GOTSTD| exact ACI_STDC| exact ACIF| exact ACIB| exact GSF| exact LRF| exact MSETF
                  | exact ACI_SSP| exact ACI_BUFH| exact ACI_RSEG ].
        + eapply (MIA.penvA_rng_mono); [exact FPL3| exact PENr2].
      - exact IB12.
      - exact IB22.
      - exact IB32.
      - exact DI1.
      - lia.
      - lia.
      - exact SLT.
      - exact NTH.
      - exact PWSL.
      - lia.
      - lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
          [| | | | | exact SZ03]; unfold ARM_STACK_A, DC.DCOPY_STACK_A in *; lia.
      - unfold WK.AU12_RET_COPY. vm_compute. reflexivity.
      - exact FRM1. }
    cbv beta. intros [[od rcv] d4] st4 RNG4 ms4 [FPK4 PO4].
    unfold DC.dcopy_postA in PO4. cbv beta iota in PO4.
    destruct PO4 as (c0' & c1' & c2' & e1 & e2 & e3 & e4 & e5 & e6 & e7 & c3' & c4' & c5' & c6' & FR4 & fc4 & m4 & -> & FRM4 & RCR & DI4 & MF4 & PR34 & OD).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even WK.AU12_RET_COPY) by (unfold WK.AU12_RET_COPY; cbn; lia).
    (* ---- the frame facts at m4 (deflateCopy's presFA over V's window) ---- *)
    pose proof (HN.hn_cell_keepA AI F m3 m4 (ac_s1 F + 504) (wz hnv) AOKs PR34 ltac:(lia) ltac:(lia) HN3) as HN4.
    destruct (presFA_hn_sh F m3 m4 (ac_s1 F + 504) PR34 ltac:(lia) ltac:(lia) ltac:(lia) NWV) as [SE34 SW34].
    assert (SE04 : m4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa shn) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa shn)) by (subst shn; rewrite SE34; exact SE03).
    assert (SW04 : wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa shn) <> None -> wview psegs m4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa shn) <> None)
      by (subst shn; intros X; apply SW34; apply SW03; exact X).
    assert (PR04 : presFA AI F (W12 F) m m4).
    { eapply LF.presFA_trans; [exact PR03|]. eapply (LF.presFA_widen AI F); [| exact PR34]. intros x X. left. exact X. }
    (* the D-state frames so far: d -> d1 (want_def 6) -> the grant (0) -> d4 (deflateCopy 5) *)
    assert (MF04 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 11 d d4).
    { replace 11 with ((6 + 0) + 5) by reflexivity.
      eapply mfA_trans12; [lia| lia| eapply mfA_trans12; [lia| lia| exact MF1| apply mfA_zgrantA12; lia]| exact MF4]. }
    pose proof MF04 as [_ _ _ MFE4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MAN4 MPC4 MOB4 _ _ _ _].
    set (cg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_arena c1 A (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_live c1 + (16 + 112))) in *.
    (* the line's tag, as A_copyL's zline_def_copy elaborates it (no string notation needed here) *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_copyL.zline_def_copy rcv RCR) as ZL1.
    match type of ZL1 with context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_copyL.copy_line ?t rcv] => set (tag := t) in ZL1 end.
    assert (TAGL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength tag <= 200) by (subst tag; vm_compute; discriminate).
    pose proof (copy_line_lenA tag rcv TAGL) as LL1.
    set (line := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_copyL.copy_line tag rcv) in *.
    assert (LB1 : Forall (fun ch => 0 <= ch < 256) line).
    { subst line tag. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_copyL.copy_line, DslZlib.nl.
      repeat first [ apply KitFacts.bytes_ok_s | apply KitFacts.bytes_ok_sdecZ | apply KitFacts.bytes_ok_nil | apply KitFacts.bytes_ok_app
                   | (apply KitFacts.bytes_ok_cons; [lia|]) ]. }
    (* ==== +0xe40: s3 := rc ; dsl_note(V, "def_copy rc=%d\n", rc) ==== *)
    eapply LF.implMDA_walk.
    { intros P HPw. eapply (WK.au12F_s3 _ RNG4 (V_A F) (wz rcv) m4 FR4 fc4). exact HPw. }
    destruct od as [dd|].
    2: { (* ======== rc <> Z_OK: the note under LIB, then LIBERR (+0xe5c -> +0x21e0 -> the tail with s4 = 1) ======== *)
      destruct OD as (RCNZ & MC4).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG3 RNG4 RNG4 _ _ _ _ AOKs MC4 FPK4 FP3) as FP4.
      eapply IK.implMDA_bind.
      { eapply (note_siteA_r2 F RNG4 d4 st4 m4 cg OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_copy_rc line
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i rcv] OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__54 (ac_sp F) []).
        - exact AOKs.
        - exact FP4.
        - exact MC4.
        - exact SMF0.
        - exact SMF3.
        - unfold NS.NOTE_STACK_A, ARM_STACK_A. lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [List.length Z.of_nat]. lia.
        - clear - A32. Z.div_mod_to_equations. lia.
        - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. lia.
        - vm_compute. reflexivity.
        - cbn [NS.args_staticA NS.arg_staticA app]. split; [| exact I]. split; [lia|]. rewrite Z_to_bv_unsigned. apply mod64_mod32A.
        - exact ZL1.
        - vm_compute. reflexivity.
        - exact LL1.
        - exact LB1.
        - lia.
        - exact FRM4. }
      cbv beta. intros [[] d5] st5 RNG5 ms5 [FPK5 PO5].
      unfold NS.note_postA in PO5.
      destruct PO5 as (r0 & r1 & r2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & r3 & r4 & r5 & r6 & FR5 & fc5 & m5 & -> & FRM5 & Ed5 & MC5 & PR45 & MU5 & WM5 & KP5).
      cbn [snd] in Ed5. subst d5. cbn [snd] in MC5.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even WK.AU12_RET_NOTE) by (unfold WK.AU12_RET_NOTE; cbn; lia).
      pose proof (HN.hn_cell_keepA AI F m4 m5 (ac_s1 F + 504) (wz hnv) AOKs PR45 ltac:(lia) ltac:(lia) HN4) as HN5.
      destruct (presFA_hn_sh F m4 m5 (ac_s1 F + 504) PR45 ltac:(lia) ltac:(lia) ltac:(lia) NWV) as [SE45 SW45].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB hp glob_shzA F RNG4 RNG5 RNG5 _ _ _ _ AOKs MC5 FPK5 FP4) as FP5.
      pose proof FP5 as (FSTK5 & _).
      (* the model: match None => ret DSL_LIBERR *)
      cbv beta iota.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
      apply IK.implMDA_ret.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
      eapply (WK.au12F_s4 _ RNG5 (ac_s1 F) rcv (wz hnv) m5 FR5 fc5); [lia| lia| lia| exact HN5| | intros _|
        intros X; exfalso; apply RCNZ; rewrite X; reflexivity].
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK5| lia| lia]. }
      eapply WK.aufailF_s.
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.DSL_LIBERR with 1.
      eapply (dcopy_exitA F RNG RNG5 d _ m m5 st5 _ 1 (wz hnv)).
      + exact AOK.
      + exact S1SP.
      + exact S1TOP.
      + exact FP.
      + exact NOK.
      + exact NLE.
      + exact NSK.
      + lia.
      + exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK1 FPK3) FPK4) FPK5).
      + exact MC5.
      + exact PSL.
      + exact PSC.
      + eapply LF.presFA_trans; [exact PR04|]. eapply (LF.presFA_widen AI F); [| exact PR45]. intros x X. left. exact X.
      + exact HN5.
      + subst shn. rewrite SE45. exact SE04.
      + subst shn. intros X. apply SW45. apply SW04. exact X.
      + apply L21.vnote_dA_dinv; [lia| lia| exact DI4].
      + eapply (arm_frame_mfAk 12); [| lia]. replace 12 with (11 + 1) by reflexivity.
        eapply mfA_trans12; [lia| lia| exact MF04| apply L21.vnote_dA_mf; lia].
      + exact FRM5. }
    (* ======== Z_OK: the copy is PENDING, the note under it, then dsl_hput files it ======== *)
    destruct OD as (RC0 & nb & MP4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI _ hp glob_shzA F RNG3 RNG4 RNG4 _ _ _ _ AOKs MP4 FPK4 FP3) as FP4.
    eapply IK.implMDA_bind.
    { eapply (note_siteA_r2_pend (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z dd) (A + 16) hnv nb
                F RNG4 d4 st4 m4 cg OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_copy_rc line
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i rcv] OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__54 (ac_sp F) []).
      - exact AOKs.
      - exact FP4.
      - exact MP4.
      - exact SMF0.
      - exact SMF3.
      - unfold NS.NOTE_STACK_A, ARM_STACK_A. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [List.length Z.of_nat]. lia.
      - clear - A32. Z.div_mod_to_equations. lia.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. lia.
      - vm_compute. reflexivity.
      - cbn [NS.args_staticA NS.arg_staticA app]. split; [| exact I]. split; [lia|]. rewrite Z_to_bv_unsigned. apply mod64_mod32A.
      - exact ZL1.
      - vm_compute. reflexivity.
      - exact LL1.
      - exact LB1.
      - lia.
      - exact FRM4. }
    cbv beta. intros [[] d5] st5 RNG5 ms5 [FPK5 PO5].
    unfold NS.note_postA in PO5.
    destruct PO5 as (r0 & r1 & r2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & r3 & r4 & r5 & r6 & FR5 & fc5 & m5 & -> & FRM5 & Ed5 & MP5 & PR45 & MU5 & WM5 & KP5).
    cbn [snd] in Ed5. subst d5. cbn [snd] in MP5.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even WK.AU12_RET_NOTE) by (unfold WK.AU12_RET_NOTE; cbn; lia).
    pose proof (HN.hn_cell_keepA AI F m4 m5 (ac_s1 F + 504) (wz hnv) AOKs PR45 ltac:(lia) ltac:(lia) HN4) as HN5.
    destruct (presFA_hn_sh F m4 m5 (ac_s1 F + 504) PR45 ltac:(lia) ltac:(lia) ltac:(lia) NWV) as [SE45 SW45].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI _ hp glob_shzA F RNG4 RNG5 RNG5 _ _ _ _ AOKs MP5 FPK5 FP4) as FP5.
    pose proof FP5 as (FSTK5 & _).
    assert (MF05 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 12 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true line d4)).
    { replace 12 with (11 + 1) by reflexivity. eapply mfA_trans12; [lia| lia| exact MF04| apply L21.vnote_dA_mf; lia]. }
    pose proof MF05 as [MPR5 _ _ MFE5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MAN5 MPC5 MOB5 _ _ _ _].
    (* the model: Some dd, rc = Z_OK: hput, then DSL_OK *)
    cbv beta iota. rewrite RC0. replace (Z_OK =? Z_OK) with true by reflexivity.
    cbv iota.
    (* ==== +0xe58: rc = 0: a3 := hn, a1 := K_DEF ; +0x2e74: dsl_hput(V, K_DEF, the copy, hn) ==== *)
    eapply LF.implMDA_walk.
    { intros P HPw. eapply (WK.au12F_s4 _ RNG5 (ac_s1 F) Z_OK (wz hnv) m5 FR5 fc5); [lia| lia| unfold Z_OK; lia| exact HN5| | |].
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK5| lia| lia].
      - intros X. exfalso. apply X. reflexivity.
      - intros _. eapply WK.auputF_s0. exact HPw. }
    destruct (proj1 (MIA.MemInvAc_iff _ hp AI glob_shzA F RNG5 _ st5 m5 _) MP5) as (LA5 & LBL5 & errv5 & MO5).
    eapply IK.implMDA_bind.
    { eapply (hput_siteLA F RNG5 _ st5 m5 _ LA5 LBL5 errv5 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z dd) (A + 16) hnv nb (ac_sp F) []).
      - exact AOKs.
      - exact FP5.
      - exact MO5.
      - apply L21.vnote_dA_dinv; [lia| lia| exact DI4].
      - rewrite MPR5. exact PROG0.
      - apply rw_cells_nilA12. lia.
      - cbn. lia.
      - clear - A32. Z.div_mod_to_equations. lia.
      - unfold ARM_STACK_A, KILL_STACK_A. lia.
      - left. split; [reflexivity| exists z, dd; reflexivity].
      - lia.
      - unfold WK.AU12_RET_HPUT. vm_compute. reflexivity.
      - exact FRM5. }
    cbv beta. intros [slot7 d7] st7 RNG7 ms7 [FPK7 PO7].
    unfold HL.hputLA_postA in PO7.
    destruct PO7 as (ra7 & u0 & u1 & u2 & e0 & e1' & e2' & e3' & e4' & e5' & e6' & e7' & u3 & u4 & u5 & u6 & FR7 & fc7 & m7 & dk & c7
                     & -> & FRM7 & MC7 & FRc7 & PR57 & Eslot & KF7 & DK7 & Ed7 & DI7 & SL16 & PW7 & BW7).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even WK.AU12_RET_HPUT) by (unfold WK.AU12_RET_HPUT; cbn; lia).
    pose proof (HN.hn_cell_keepA AI F m5 m7 (ac_s1 F + 504) (wz hnv) AOKs PR57 ltac:(lia) ltac:(lia) HN5) as HN7.
    destruct (presFA_hn_sh F m5 m7 (ac_s1 F + 504) PR57 ltac:(lia) ltac:(lia) ltac:(lia) NWV) as [SE57 SW57].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
    apply IK.implMDA_ret.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta. cbn [fst snd].
    eapply WK.auputF_s1.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.DSL_OK with 0.
    eapply (dcopy_exitA F RNG RNG7 d d7 m m7 st7 c7 0 (wz hnv)).
    + exact AOK.
    + exact S1SP.
    + exact S1TOP.
    + exact FP.
    + exact NOK.
    + exact NLE.
    + exact NSK.
    + lia.
    + exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK1 FPK3) FPK4) FPK5) FPK7).
    + exact MC7.
    + exact PSL.
    + exact PSC.
    + eapply LF.presFA_trans; [exact PR04|]. eapply LF.presFA_trans; [eapply (LF.presFA_widen AI F); [| exact PR45]; intros x X; left; exact X|].
      eapply (LF.presFA_widen AI F); [| exact PR57]. intros x X. left. exact X.
    + exact HN7.
    + subst shn. rewrite SE57, SE45. exact SE04.
    + subst shn. intros X. apply SW57. apply SW45. apply SW04. exact X.
    + exact DI7.
    + eapply (arm_frame_mfAk 12); [| lia]. replace 12 with (12 + 0) by reflexivity.
      eapply mfA_trans12; [lia| lia| exact MF05|]. rewrite Ed7. eapply mfA0_hput_shape12; [exact KF7| lia].
    + exact FRM7.
  Qed.
End ArmAU12.

(** ---- the row statement, RA-1 EDITION 2 (Seg/AU_A12.v): taken AT THE AU INSTANCE
   librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA.
   dcopy_AU12 above stays at the free srep / trep / hp; here it is used at the instance, and every Section hypothesis is the
   same published statement as above, taken at that instance (the composition discharges it there). ---- *)
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section ArmAU12I.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation ZKDI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.zkillD_def (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD).
  #[local] Abbreviation ZKII := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.zkillD_inf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD).

  Hypothesis want_def_siteA_r2_stmt3 : WD.want_def_siteA_r2_stmt3 RESV LIBA HPA AI glob_shzA.
  Hypothesis zalloc_siteA_r2 : ZS.zalloc_siteA_r2_stmt RESV LIBA HPA AI glob_shzA.
  Hypothesis dcopy_call_site_r2 : DC.dcopy_call_site_r2_stmt RESV
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA HPA AI glob_shzA.
  Hypothesis note_siteA_r2 : NS.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis note_siteA_r2_pend : forall o pv n nb,
    NS.note_siteA_r2_stmt (HL.librepPendA
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA o pv n nb) HPA AI glob_shzA.
  Hypothesis hput_siteLA : HL.hput_siteLA_stmt
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA HPA AI glob_shzA ZKDI ZKII.
  Hypothesis acct_post_clamp_r2A : AP.acct_post_clamp_r2A_stmt LIBA HPA AI glob_shzA.
  Hypothesis LRF : AP.lr_frame_lawA LIBA.
  Hypothesis LRV : AP.lr_vm_lawA LIBA.
  Hypothesis GSF : AP.gs_frame_lawA AI glob_shzA.
  Hypothesis ACIF : AP.aci_file_factA AI.
  Hypothesis ACIB : AP.aci_buf_factA AI.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d = (p, n) :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks b ->
    LIBA m b ps LA LBL -> LIBA m d ps ((p, A, n) :: LA) LBL.
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) /\
    fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) /\
    fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) /\
    fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___stack_chk_guard /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) /\
    fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ofl_lock /\ (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) /\
    fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.seg0_lo /\ (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.seg0_hi + 0x1000)) <= snd iv.
  Hypothesis Z12 : zstepD 12%N = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_def_copy
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD
                                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.
  Hypothesis BK12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 12%N.
  Hypothesis BKK12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 12%N.

  Theorem AU_A12_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A12.AU_A12_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A12.AU_A12_stmt.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.arm_stmtAxB_of0; [exact BK12| exact BKK12|].
    eapply dcopy_AU12; eassumption.
  Qed.
End ArmAU12I.
