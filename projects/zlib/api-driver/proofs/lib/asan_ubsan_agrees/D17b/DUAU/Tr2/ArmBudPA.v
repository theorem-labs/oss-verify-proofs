(*                        (api r2          ASAN+UBSAN, lps         ; for row AU_A04;                       ;     proposal
         ,            's     YES        under these names: a NEW text, not an edition of the placed ArmBudA):                          (module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudPA) = the AU P FORM of the
   inlined arm and its budget lift. AU arm 4 needs it: its deflateParams call (Sites/deflateParams_siteO_r2) needs
   ZArmsD.dslp_params_d2 / dslp_params_c1 false, which hold at a stream with ZdRdiBlkDefU.dsk_blk, and dsk_blk comes only from
   BudDef.bud_pre's dblk (BlkSite's want_def_site_blk_pre), which ArmStmtA.arm_stmtA and ArmBudA.arm_stmtAxT do not have.
   Sources: 11-15 Both A4A.params_AP (arm_stmtAxP 4; ruling                        ), the ASan r2 D17b/DUA/Tr2/ArmBudA.v
   arm_stmtAxP + ArmBudA2.v arm_stmtAxB_ofP, my UBSan du/ArmBudP_r2.v arm_stmtPxB_ofP.
   [arm_stmtAxTP k] = ArmBudA.arm_stmtAxT k with BudDef.bud_pre d LAST (its premises word for word and in their order, then
   bud_pre), the post arm_stmtA's. [arm_stmtAxB_ofTP] = ArmBudA.arm_stmtAxB_ofT's proof, with bud_pre also passed to the core.
   No image value occurs in this file. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require BlkDef BlkLift DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ablk3 := (aptrA * Z * Z)%type.

Section ArmBudPA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation ASTB := (arm_stmtAxB RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA exit_kitA).
  #[local] Abbreviation BKA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation BKKA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

  (** ArmBudA.arm_stmtAxT with [bud_pre] LAST (arm_stmtAxB's premises word for word), arm_stmtA's post *)
  Definition arm_stmtAxTP (k : N) : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
           (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_s1 F = ac_sp F ->
      ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
      fpA F RNG -> MemInvA librep hp AI glob_shzA F RNG d s m -> pslotsA F m -> pscratchA F m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> arm_roomA d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_nbits d = 0 ->
      gp = wz (ac_gp F) -> tp = wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
      s6 = wz (Z.of_N k) -> s4 = wz (V_A F + 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      exit_kitA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
      trrec_okA (ac_L F) m (ac_sp F) (bv_unsigned s0) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BudDef.bud_pre d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step TGT k)
                   (fun r => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N k) r) d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA librep hp AI glob_shzA F k d m gp tp s0 r s' RNG' ms')
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  (** the lift from the P form (ArmBudA.arm_stmtAxB_ofT's proof, bud_pre passed to the core too) *)
  Theorem arm_stmtAxB_ofTP : forall (PS : DS -> Prop) k,
    (forall F RNG d s m, MemInvA librep hp AI glob_shzA F RNG d s m -> PS d) -> arm_stmtAxTP k -> BKA PS k -> BKKA PS k -> ASTB k.
  Proof.
    intros PS k MPS AX BKk BKKk. unfold arm_stmtAxB.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
      AOK ES1 ETOP FP MI PSL PSC DI AR RV NOK NLE NSK NB Egp Etp Es6 Es4 FC XK SM2 TRR BPRE.
    pose proof BPRE as [S1 [BP KP]].
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.implMDA_mono.
    - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.implMDA_tall_and RNG _ _ _
                (fun p : (unit * DS) * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA =>
                   dbud (BUD_W * (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BlkDef.dblk (snd (fst p)))).
      + eapply AX; eassumption.
      + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.tall_mbind.
        * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BlkLift.tall_and2.
          -- apply (BKk d s (BUD_W * (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps d - 1) + BUD_F));
               [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F RNG d s m MI)| exact BP].
          -- apply (BKKk d s (BUD_W * (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_steps d - 1) + BUD_F));
               [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F RNG d s m MI)| exact BP| exact KP].
        * intros [r d1] st1 [H1 K1]. cbn [fst snd] in H1, K1 |- *.
          rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.accountD_eqA.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.modifyD.
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.tall_mret. cbn [fst snd].
          split; [eapply dbud_eqh; [exact H1| exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.account_funA_h_steps _ _ _))]
                 | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BlkDef.dblk_eqh _ _ K1
                            (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.account_funA_h_steps _ _ _)))].
    - intros [u d'] s' RNG' ms' [[FK PO] [BD KD]]. split; [exact FK|]. split; [exact PO|]. cbn [fst snd] in BD, KD |- *.
      unfold arm_postA in PO.
      destruct PO as (ra' & t0' & t1' & t2' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & s2' & s3' & s4' & s6' & s9'
                      & t3' & t4' & t5' & t6' & FR' & fc' & m' & _ & _ & _ & _ & _ & _ & FL).
      destruct FL as (rc1 & d4 & _ & _ & AF & ->).
      unfold bud_post. split; [| exact KD]. eapply dbud_mono; [exact BD|].
      rewrite (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.account_funA_h_steps _ _ _)).
      pose proof (af_steps _ _ AF) as ES. lia.
  Qed.
End ArmBudPA.
