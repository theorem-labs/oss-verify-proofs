(*                       (api r2         , ASan pin          =                            , lps         ): D17b/DUA/Tr2/Seg/A_SegBase.v = the shared head of the r2 ASan target_run segment
   statements: the imports, the cut points and the context / frame / join-register helpers of the 11-15
   D17b/DUA/Sp/ASpFrags.v (before its Section) over the r2 ASan vocabulary D17b/DUA/Tr2 (ArmStmtA, ASpInv,
   SpineStmtA, ASpFrame), and the 11-15 ekit lemma. Plan:                                      Made by
                                from my r2 ASpFrags.v. Never edit; it is the statement files' base. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ASpFrame ASpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DriverD DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require BudDef.   (* C: the arm budget (       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le.

(** the trace offsets of target_run's cut points (Orig/: the original's; the table in the header) *)
Definition A_TR_REP : Z := AddrA.f_target_run + 0x544.
Definition A_TR_LOOP : Z := AddrA.f_target_run + 0x830.
Definition A_TR_VOP : Z := AddrA.f_target_run + 0x860.
Definition A_TR_FL : Z := AddrA.f_target_run + 0x898.      (** the dispatch block: steps++, op, the table jump *)
Definition A_TR_JOIN : Z := AddrA.f_target_run + 0x56cc.   (** = ArmStmtA.A_ARM_EXIT *)
Definition A_TR_UNR : Z := AddrA.f_target_run + 0x5ff0.
Definition A_TR_TD : Z := AddrA.f_target_run + 0x6094.
Definition A_TR_TDO : Z := AddrA.f_target_run + 0x6098.     (** the outer teardown loop's head (k in a0) *)
Definition A_TR_TD1 : Z := AddrA.f_target_run + 0x60a4.     (** its inner body *)
Definition A_TR_TDI : Z := AddrA.f_target_run + 0x60b8.     (** its inner tail *)
Definition A_TR_TDT : Z := AddrA.f_target_run + 0x60c4.     (** its outer tail *)
Definition A_TR_TD2I : Z := AddrA.f_target_run + 0x60cc.    (** the second loop's head *)
Definition A_TR_TD2 : Z := AddrA.f_target_run + 0x60d4.     (** its body *)
Definition A_TR_TD2T : Z := AddrA.f_target_run + 0x60e0.    (** its tail *)
Definition A_TR_END : Z := AddrA.f_target_run + 0x60e8.
Definition A_TR_REL : Z := AddrA.f_target_run + 0x611c.
Definition A_TR_SUM : Z := AddrA.f_target_run + 0x6150.
Definition A_TR_RE : Z := AddrA.f_target_run + 0x62ec.
Definition A_TR_X : Z := AddrA.f_target_run + 0x6310.

(** the context facts every fragment may use (the glue proves spctx_okA once from dtarget_run_stmtA's binders) *)
(** Orig/: way (A): ac_sp F is the frame's top, ac_s1 F = tr_s1 SPE its base *)
Definition spctx_okA {rc : runConstT} (F : actxA) (K : spconst) (SPE : Z) : Prop :=
  actx_okA F
  (* target_run's own fake frame, class 5 (actx_okA names some class) *)
  /\ In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake A_TR_FKC)
           (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC)) (ac_fk F)
  /\ ac_sp F = ac_s1 F + A_TRF_SIZE /\ ac_s1 F = tr_s1 SPE /\ SPE mod 16 = 0
  /\ ac_lo F + TR_STACK_A <= SPE /\ SPE + 128 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_sp0 (ac_L F)
  /\ SPE <= ac_ab F
  /\ ab3_addr (ac_buf F) < ac_cfg F /\ ac_cfg F + zlength (k_cfg K) <= ac_pay F
  /\ ac_pay F + zlength (k_prog K) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
  /\ ab3_size (ac_buf F) <= 2^26 /\ ab3_size (ac_buf F) mod 8 = 0
  /\ Forall (fun b => 0 <= b < 256) (k_prog K) /\ Forall (fun b => 0 <= b < 256) (k_cfg K)
  /\ 1 <= k_repeats K <= 4
  /\ (k_step_max K = 1024 \/ k_step_max K = 4096 \/ k_step_max K = 16384 \/ k_step_max K = 65536).

(** Orig/: what the spine holds of target_run's frames between two fragments: its own words [T]; the arms' scratch
    words, the two out slots and S's two words with ANY contents (an arm, the VOP frame and the summary overwrite
    them and nobody reads them across a cut); the arms' locals in the fake frame in their between-arms state *)
Definition sprivXA {rc : runConstT} (F : actxA) (SPE : Z) (T : atrsA) (sv : svregs) (m : mem) : Prop :=
  (exists (X : ascrA) (hv sn sw h2 : word), sprivA F SPE T X hv sn sw h2 sv m) /\ afkA F m.

(** r2 (          ): the join's register file target_run+0x56cc: lregsA with s5 free (the join's `li s5,1` at
    target_run+0x56d8 restores it; an arm and the VOP frame use s5); s8 = FB + 160 again (the accounting tail's
    `ld s8,520(s1)` at +0x56c8 and the VOP paths keep it) *)
Definition jregsA {rc : runConstT} (F : actxA) (SPE : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 x21 (wz SHB) (wz (shadow_of (ac_fr F))) (wz (ac_fr F + 160)) (wz (V_A F + 576))
      (wz (V_A F)) (wz (V_A F + 192)) x28 x29 x30 x31.
Lemma jregsA_l : forall {rc : runConstT} F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31,
  lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31
  = jregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 1) x28 x29 x30 x31.
Proof. reflexivity. Qed.

Section SegBase.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation TGT := (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation KILL := (z_killD zkill_def zkill_inf).
  #[local] Abbreviation MINV := (MemInvA librep hp AI glob_shzA).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFA F SPE)).
  (** how the exit kit crosses a fragment (U: SpineGlueU's ekit_pres;                 ): the runtime cells come back
      through the heap's AI_rtcells and the globals' shadow through MemInvA's glob_shzA, at the target memory *)
  Definition ekit_presA : Prop :=
    forall F W m m', presFA AI F W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.artcells m' -> glob_shzA m' ->
      exit_kitA m -> exit_kitA m'.

  Lemma ekit_MemInvA : ekit_presA -> forall F W RNG d st m m', presFA AI F W m m' -> MINV F RNG d st m' ->
    exit_kitA m -> exit_kitA m'.
  Proof.
    intros EKP F W RNG d st m m' HP (c & LA & LBL & errv & HM) EK. decompose [and] HM.
    eapply EKP; [exact HP| eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_rtcells; eassumption| assumption
                 | exact EK].
  Qed.
End SegBase.
