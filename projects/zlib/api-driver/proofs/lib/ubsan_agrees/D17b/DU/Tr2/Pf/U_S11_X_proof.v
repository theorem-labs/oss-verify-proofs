(*                         PROOF of target_run segment U_S11_X (api r2          UBSAN, pin             ubsan         ,
   lps         ): D17b/DU/Tr2/Seg/U_S11_X.frag_X_stmtP, entry target_run+0x2c34, exit ret.
   Route: the 11-15 plain frag_X_proof (D17b/DP/Sp/P_fr_end.v:142-161) and its walk tr_X (D17b/DP/Sp/P_tr_RX.v:89-140),
   the same steps with the r2 UBSan values (        UBSan section; the 11-15 UBSan text is stored replay, not used):
   - r2 UBSan return path, 19 instructions, no branch: [ld a0,104(sp)] any_failed; [seqz a0,a0]; [add a0,a0,-1];
     [and a0,a0,3] (a0 = any_failed ? 3 : 0; r2 has no status word); 13 restores from the saves at SPF+1208
     (ra @1304 .. s11 @1208); [add sp,sp,1312]; [ret].
   - frame 1312, released whole: scratch [SPF,+48), band C [+48,+64), scratch [+64,+96), band A [+96,+144),
     scratch [+144,+152), band B [+152,+264), line [+264,+504), V [+504,+1152), locals [+1152,+1208), saves [+1208,+1312).
   Section hypotheses: NONE. The 11-15 frag_X_proof used neither of its Section's hypotheses (AMP P_fr_end.v:45,
   FREE P_fr_end.v:46). presP_refl is proved locally under its 11-15 name (RULING    ; 11-15 source D17b/DP/Sp/P_fr_lib.v:331). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Cells Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_S11_X.   (* LAST: the fixed statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** the return value on r2: no status word, so [any_failed ? 3 : 0] (11-15 P_tr_RX.tr_retval had the status argument) *)
Definition tr_retval_u (af : Z) : Z := if af =? 0 then 0 else 3.

(** two adjacent cell runs are one run *)
Lemma rw_cells_cat : forall m A B c1 c2,
  rw_cells psegs m A c1 -> rw_cells psegs m B c2 -> B = A + Z.of_nat (cells_size c1) -> rw_cells psegs m A (c1 ++ c2).
Proof. intros m A B c1 c2 H1 H2 ->. apply (proj2 (rw_cells_app psegs m A c1 c2)). split; assumption. Qed.

Local Ltac csz := unfold const_cellsC, const_cells, const_cellsB, saves_cells; cbn [cells_size csize Nat.add]; lia.

(** ** tr_X_u: the r2 UBSan return path target_run+0x2c34 .. ret (port of 11-15 P_tr_RX.tr_X) *)
Lemma tr_X_u : forall (Q : machine_state -> Prop) (SPF cfg cfg_len lo af rep : Z) (k : pconst)
    (scr sc2 sc3 line loc : list byte) (vcs : list cell)
    (sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SPF -> SPF + 1312 <= 2^64 ->
  rw_cells psegs m SPF [CB 48 scr] -> rw_cells psegs m (SPF + 48) (const_cellsC SPF) ->
  rw_cells psegs m (SPF + 64) [CB 32 sc2] -> rw_cells psegs m (SPF + 96) (const_cells k af rep) ->
  rw_cells psegs m (SPF + 144) [CB 8 sc3] -> rw_cells psegs m (SPF + 152) (const_cellsB k rep) ->
  rw_cells psegs m (SPF + 264) [CB 240 line] -> rw_cells psegs m (SPF + 504) vcs -> cells_size vcs = 648%nat ->
  rw_cells psegs m (SPF + 1152) [CB 56 loc] ->
  rw_cells psegs m (SPF + 1208) (saves_cells sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1) ->
  stk psegs m lo SPF -> lo <= SPF -> mem_inv psegs m ->
  (af = 0 \/ af = 1) ->
  (stk psegs m lo (SPF + 1312) ->
     evt psegs Q (MS (mkR sv1 (Z_to_bv 64 (SPF + 1312)) x3 x4 x5 x6 x7 sv8 sv9 (Z_to_bv 64 (tr_retval_u af)) x11 x12 x13 x14 x15 x16 x17
                        sv18 sv19 sv20 sv21 sv22 sv23 sv24 sv25 sv26 sv27 x28 x29 x30 x31)
           F (ret_pc sv1) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_X) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SC BC S2 BA S3 BB LN V VS LC SV ST LOS MI AFR K.
  unfold plregs, P_FNV_BASIS, P_VH_OFF, P_VH_END, P_X in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof BA as BA0. unfold const_cells in BA. unfold saves_cells in SV.
  (* the 13 restores, [add sp,sp,1312], [ret]; the frame merged into one run for the release *)
  assert (TAIL : forall y10 : word, y10 = Z_to_bv 64 (tr_retval_u af) ->
    evt psegs Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17 x18
                        (Z_to_bv 64 1469598103934665603) (Z_to_bv 64 8) x21 (Z_to_bv 64 (SPF + 696)) (Z_to_bv 64 255)
                        (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (SPF + 1080)) x26 (Z_to_bv 64 1) x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2c44))) fc None m (seg_rom psegs))).
  { intros y10 ->.
    do 13 zstep.
    assert (FR : rw_cells psegs m SPF ([CB 48 scr] ++ const_cellsC SPF ++ [CB 32 sc2] ++ const_cells k af rep ++ [CB 8 sc3]
                                       ++ const_cellsB k rep ++ [CB 240 line] ++ vcs ++ [CB 56 loc]
                                       ++ saves_cells sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1)).
    { apply (rw_cells_cat m SPF (SPF + 48)); [exact SC| | csz].
      apply (rw_cells_cat m (SPF + 48) (SPF + 64)); [exact BC| | csz].
      apply (rw_cells_cat m (SPF + 64) (SPF + 96)); [exact S2| | csz].
      apply (rw_cells_cat m (SPF + 96) (SPF + 144)); [exact BA0| | csz].
      apply (rw_cells_cat m (SPF + 144) (SPF + 152)); [exact S3| | csz].
      apply (rw_cells_cat m (SPF + 152) (SPF + 264)); [exact BB| | csz].
      apply (rw_cells_cat m (SPF + 264) (SPF + 504)); [exact LN| | csz].
      apply (rw_cells_cat m (SPF + 504) (SPF + 1152)); [exact V| | rewrite VS; lia].
      apply (rw_cells_cat m (SPF + 1152) (SPF + 1208)); [exact LC| | csz].
      unfold saves_cells. exact SV. }
    clear SC BC S2 BA BA0 S3 BB LN V LC SV.
    zstep.
    pose proof (stk_release psegs _ lo SPF _ ST FR ltac:(lia)) as ST'.
    rewrite !cells_size_app, VS in ST'.
    unfold const_cellsC, const_cells, const_cellsB, saves_cells in ST'. cbn [cells_size csize Nat.add] in ST'.
    replace (SPF + Z.of_nat 1312) with (SPF + 1312) in ST' by lia. clear ST FR.
    zstep. apply K. exact ST'. }
  destruct AFR as [-> | ->].
  - do 4 zstep. apply (TAIL _). unfold tr_retval_u. cbn.
    first [reflexivity | apply bv_eq; vm_compute; reflexivity].
  - do 4 zstep. apply (TAIL _). unfold tr_retval_u. cbn.
    first [reflexivity | apply bv_eq; vm_compute; reflexivity].
Qed.

Section Frags.
  Context {rc : runConstT}.

  (** 11-15 D17b/DP/Sp/P_fr_lib.v:331 presP_refl, over the r2 UBSan presP (RULING    ) *)
  Lemma presP_refl : forall F W m, presP F W m m.
  Proof. intros F W m a _ _. split; [reflexivity| exact (fun H => H)]. Qed.

  (** ** frag_X (port of 11-15 P_fr_end.frag_X_proof) *)
  Lemma U_S11_X_proof : frag_X_stmtP.
  Proof.
    unfold frag_X_stmtP. intros F K d st m s sv rep any_failed x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP RH SPR FL.
    destruct RH as ((vjunk & VJ & VJS) & S0 & HP & (errv & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX)).
    pose proof SP as ((A16 & ALO & ALS & AAB & AB47 & INB) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct SPR as ((scr & SCR) & (sc2 & SCR2) & (sc3 & SCR3) & (BC & BA & BB) & (line & LINE) & (loc & LOC) & SAV).
    unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF in *.
    pose proof ALLOCINJ as (_ & AEF2 & _).
    unfold flags_slots in FL.
    eapply (tr_X_u _ (ac_sp F) (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_lo F) (ps_af s) (ps_rep s) (ac_k F) scr sc2 sc3 line loc vjunk
              (sv27 sv) (sv26 sv) (sv25 sv) (sv24 sv) (sv23 sv) (sv22 sv) (sv21 sv) (sv20 sv) (sv19 sv) (sv18 sv) (sv9 sv) (sv8 sv) (sv1 sv)
              m FR fc x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz rep) x11 x12 x13 x14 x15 x16 x17 x18 x21 (wz 16) x28 x29 x30 x31);
      [lia| lia| exact SCR| exact BC| exact SCR2| exact BA| exact SCR3| exact BB| exact LINE| exact VJ| exact VJS
      | exact LOC| exact SAV| exact ST| lia| exact MEMI| rewrite FL; destruct any_failed; cbn; lia|].
    intros ST'. apply evt_done.
    exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, m, errv, (Z_to_bv 64 (d_sched32 d)).
    split. { unfold tr_retval_u, wz. rewrite FL. destruct any_failed; reflexivity. }
    split; [exact MEMI|]. split; [exact ST'|]. split; [exact ERR|]. split; [exact AUX|]. split; [exact HP|]. split; [exact SO|].
    split; [exact AEF2|]. apply presP_refl.
  Qed.
End Frags.

Print Assumptions U_S11_X_proof.
