(*                                SITE ArmBudP_r2, UBSan (DU), PROVED (           ,    ,    ,     ; the     's word of       ):
   the P FORM of the r2 UBSan arm contract and its budget lift, from 11-15 D17b/DslSpec/ArmBudU.v l.57-82 (arm_stmtUxP: the
   x form with bud_pre d LAST and the post unchanged; arm_stmtUxB_ofP: the P form plus BudLift.bud_keep / BlkLift.blk_keep at
   PS gives the xB form), carried to the r2 UBSan arm contract D17b/DU/Tr2/ArmStmtP (arm_stmtPx / arm_stmtPxB) as
                                (         , md5         ) carries arm_stmtUxB_of. Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.ArmBudP_r2.
   Why: an arm whose own walk needs the budget's per-slot fact (UBSan arm 4: dsk_blk of the want_def stream for the D2 / C1
   premises of deflateParams_siteO_r2, as 11-15 package D17b/DU/Sp/A4.v l.1-21 takes it from bud_pre through
   BlkSite.want_def_site_blk_pre / wk_some) proves arm_stmtPxP k and lifts it here.
   The definition arm_stmtPxP is arm_stmtPx's text (D17b/DU/Tr2/ArmStmtP) with ONE premise more, bud_pre d, LAST. The proof of
   arm_stmtPxB_ofP is ArmBud_r2.arm_stmtPxB_of's (its own text: 11-15 ArmBudP.v:68-99 carried) with the arm's premise list
   extended by the bud_pre it already intros (BPRE); arm_stmtPxP_of lifts every x-form proof. The 11-15 proofs are not
   copied (stored replay); these are new, over published texts. Use (   ): in the arm's Section, prove
   [arm_stmtPxP zstepD zkill_def zkill_inf zser_def zser_inf librep hp k], then
   [ArmBudP_r2.arm_stmtPxB_ofP .. PS k MPS core BK<k> BKK<k> : arm_stmtPxB .. k]. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.   (* P_ARM_ENTRY *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BlkLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import ArmBud_r2.   (* account_fun_h_steps, tall_mbind, tall_mret; LAST *)
Import ListNotations.
Import ITree.Exc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

Section ArmBudP_r2.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  #[local] Abbreviation ASTX := (arm_stmtPx zstepD zkill_def zkill_inf zser_def zser_inf librep hp).
  #[local] Abbreviation ASTB := (arm_stmtPxB zstepD zkill_def zkill_inf zser_def zser_inf librep hp).
  #[local] Abbreviation BK := (bud_keep zstepD zkill_def zkill_inf zser_def zser_inf).
  #[local] Abbreviation BKK := (blk_keep zstepD zkill_def zkill_inf zser_def zser_inf).

  (** the P form: arm_stmtPx with bud_pre LAST, the post unchanged (11-15 ArmBudU.arm_stmtUxP l.58) *)
  Definition arm_stmtPxP (k : N) : Prop :=
    forall (F : actxP) (d : DS) (s : PState)
           (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
      pactx_ok F -> MemInvP librep hp F d s m -> pscratch F m -> dinv d -> arm_room d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
      d_nbits d = 0 ->
      gp = wz (ac_gp F) -> tp = wz RATP -> s5 = wz (Z.of_N k) -> frm0 fc -> ExitKitU.exit_kitU m -> bud_pre d ->
      implM psegs (bindD (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) k)
                         (fun r => accountD (Z.of_N k) r) d) s
            (arm_postP librep hp F k d m gp tp)
            (MS (arm_regsP F ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6)
                FR (wz (P_ARM_ENTRY k)) fc None m (seg_rom psegs)).

  (** every x-form proof is a P-form proof (11-15 ArmBudU.arm_stmtUxP_of l.70) *)
  Lemma arm_stmtPxP_of : forall k, ASTX k -> arm_stmtPxP k.
  Proof. intros k AX. unfold arm_stmtPxP. intros. apply AX; assumption. Qed.

  (** the lift (11-15 ArmBudU.arm_stmtUxB_ofP l.79): ArmBud_r2.arm_stmtPxB_of's proof, the arm given its bud_pre too *)
  Theorem arm_stmtPxB_ofP : forall (PS : DS -> Prop) k,
    (forall F d s m, MemInvP librep hp F d s m -> PS d) -> arm_stmtPxP k -> BK PS k -> BKK PS k -> ASTB k.
  Proof.
    intros PS k MPS AX BKk BKKk. unfold arm_stmtPxB.
    intros F d s ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
      AOK MI SC DI AR NOK NLE NSK NB Egp Etp Es5 FC XK BPRE.
    pose proof BPRE as [S1 [BP KP]].
    eapply implM_mono.
    - eapply (implM_tall_and psegs _ _ _
                (fun p : (unit * DS) * PState => dbud (BUD_W * (d_steps d - 1) + BUD_F + BUD_W) (snd (fst p))
                                                 /\ dblk (snd (fst p)))).
      + eapply AX; eassumption.
      + unfold bindD. eapply tall_mbind.
        * eapply tall_and2.
          -- apply (BKk d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F d s m MI)| exact BP].
          -- apply (BKKk d s (BUD_W * (d_steps d - 1) + BUD_F)); [unfold BUD_W, BUD_F; lia| exact DI| exact (MPS F d s m MI)| exact BP| exact KP].
        * intros [r d1] st1 [H1 K1]. cbn [fst snd] in H1, K1 |- *. rewrite accountD_eq.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify, modifyD. apply tall_mret. cbn [fst snd].
          split; [eapply dbud_eqh; [exact H1| exact (proj1 (account_fun_h_steps _ _ _))]
                 | exact (dblk_eqh _ _ K1 (proj1 (account_fun_h_steps _ _ _)))].
    - intros [u d'] s' ms' [PO [BD KD]]. split; [exact PO|]. cbn [fst snd] in BD, KD |- *.
      unfold arm_postP in PO.
      destruct PO as (ra' & t0' & t1' & t2' & s0' & s1' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & s2' & s5' & s10'
                      & t3' & t4' & t5' & t6' & FR' & fc' & m' & _ & _ & _ & _ & _ & FL).
      destruct FL as (rc1 & d4 & _ & _ & AF & ->).
      unfold bud_post. split; [| exact KD]. eapply dbud_mono; [exact BD|].
      rewrite (proj2 (account_fun_h_steps _ _ _)). pose proof (af_steps _ _ AF) as ES. lia.
  Qed.
End ArmBudP_r2.
