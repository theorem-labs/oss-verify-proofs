(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame SUSpInv ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S11_X.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
Definition tr_retval_su (af : Z) : Z := if af =? 0 then 0 else 3.

 
Lemma rw_cells_cat_su : forall m A B c1 c2,
  rw_cells psegsUS m A c1 -> rw_cells psegsUS m B c2 -> B = A + Z.of_nat (cells_size c1) -> rw_cells psegsUS m A (c1 ++ c2).
Proof. intros m A B c1 c2 H1 H2 ->. apply (proj2 (rw_cells_app psegsUS m A c1 c2)). split; assumption. Qed.

Local Ltac csz := unfold saves_cells; cbn [cells_size csize Nat.add]; lia.

 
Lemma tr_X_su : forall (Q : machine_state -> Prop) (SPF lo af s10v : Z) (k : suconst)
    (scr line : list byte) (vcs : list cell)
    (sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + SU_TR_FRAME <= 2^64 ->
  rw_cells psegsUS m SPF [CB 64 scr] ->
  rw_cells psegsUS m (SPF + SU_BAND_OFF) (const_cellsSU SPF k af) ->
  rw_cells psegsUS m (SPF + SU_S_OFF) [CB 240 line] ->
  rw_cells psegsUS m (SPF + SU_V_OFF) vcs -> cells_size vcs = 648%nat ->
  rw_cells psegsUS m (SPF + SU_SAVES_OFF) (saves_cells sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1) ->
  stk psegsUS m lo SPF -> lo <= SPF -> mem_inv psegsUS m ->
  (af = 0 \/ af = 1) ->
  (stk psegsUS m lo (SPF + SU_TR_FRAME) ->
     evt psegsUS Q (MS (mkR sv1 (Z_to_bv 64 (SPF + SU_TR_FRAME)) x3 x4 x5 x6 x7 sv8 sv9 (Z_to_bv 64 (tr_retval_su af))
                            x11 x12 x13 x14 x15 x16 x17 sv18 sv19 sv20 sv21 sv22 sv23 sv24 sv25 sv26 sv27 x28 x29 x30 x31)
           F (ret_pc sv1) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF s10v x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 SU_X) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SC BA LN V VS SV ST LOS MI AFR K.
  unfold slregsSU, SU_X, SU_BAND_OFF, SU_S_OFF, SU_V_OFF, SU_SAVES_OFF, SU_TR_FRAME, SU_VH_END, SU_VH_OFF,
    SU_FNV_BASIS, SU_FNV_PRIME in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof BA as BA0. unfold const_cellsSU in BA. unfold saves_cells in SV.
   
  assert (TAIL : forall y10 : word, y10 = Z_to_bv 64 (tr_retval_su af) ->
    evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 1008)) (Z_to_bv 64 (SPF + 624)) y10
                        x11 x12 x13 x14 x15 x16 x17
                        (Z_to_bv 64 1469598103934665603) (Z_to_bv 64 255) x20 (Z_to_bv 64 16) (Z_to_bv 64 1099511628211)
                        (Z_to_bv 64 1) (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 s10v) x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0xb88))) fc None m (seg_rom psegsUS))).
  { intros y10 ->.
    do 13 zstep.
    assert (FR : rw_cells psegsUS m SPF ([CB 64 scr] ++ const_cellsSU SPF k af ++ [CB 240 line] ++ vcs
                                       ++ saves_cells sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1)).
    { apply (rw_cells_cat_su m SPF (SPF + 64)); [exact SC| | csz].
      apply (rw_cells_cat_su m (SPF + 64) (SPF + 192)); [exact BA0| | rewrite const_cellsSU_size; lia].
      apply (rw_cells_cat_su m (SPF + 192) (SPF + 432)); [exact LN| | csz].
      apply (rw_cells_cat_su m (SPF + 432) (SPF + 1080)); [exact V| | rewrite VS; lia].
      unfold saves_cells. exact SV. }
    clear SC BA BA0 LN V SV.
    zstep.
    pose proof (stk_release psegsUS _ lo SPF _ ST FR ltac:(lia)) as ST'.
    rewrite !cells_size_app, VS, const_cellsSU_size in ST'.
    unfold saves_cells in ST'. cbn [cells_size csize Nat.add] in ST'.
    replace (SPF + Z.of_nat 1184) with (SPF + 1184) in ST' by lia. clear ST FR.
    zstep. apply K. exact ST'. }
  destruct AFR as [-> | ->].
  - do 4 zstep. apply (TAIL _). unfold tr_retval_su. cbn.
    first [reflexivity | apply bv_eq; vm_compute; reflexivity].
  - do 4 zstep. apply (TAIL _). unfold tr_retval_su. cbn.
    first [reflexivity | apply bv_eq; vm_compute; reflexivity].
Qed.

Section FragsSU.
  Context {rc : runConstT}.

   
  Lemma presSU_refl_su : forall F W m, presSU F W m m.
  Proof using. intros F W m a _ _. split; [reflexivity| exact (fun H => H)]. Qed.

   
  Lemma SU_S11_X_proof : frag_X_stmtSU.
  Proof using.
    unfold frag_X_stmtSU. intros F K d st m s sv rep s10v any_failed
      x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 FR fc SP RH SPR FL.
    destruct RH as ((vjunk & VJ & VJS) & S0 & HP & BP).
    destruct BP as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SOP & PRE & SYS & SB & BRK & MEMI & ST & AUX).
    destruct SP as ((A16 & ALO & ALS & AAB & AB47 & INB & KC) & _).
    pose proof ATOP_lo as AL.
    destruct SPR as ((scr & SCR) & BAND & (line & LINE) & SAV).
    unfold SUCONSTS in BAND. unfold sv_cellsSU in SAV.
    pose proof AEF as (_ & AEF2 & _).
    unfold flags_slotsSU in FL.
    unfold hregsSU.
    eapply (tr_X_su _ (ac_sp F) (ac_lo F) (ps_af s) s10v (ac_k F) scr line vjunk
              (sv27 sv) (sv26 sv) (sv25 sv) (sv24 sv) (sv23 sv) (sv22 sv) (sv21 sv) (sv20 sv) (sv19 sv) (sv18 sv) (sv9 sv) (sv8 sv) (sv1 sv)
              m FR fc x1 (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz rep) x11 x12 x13 x14 x15 x16 x17 (wz (ac_cfg F)) x25 x27 x28 x29 x30 x31);
      [unfold ARM_STACK_SU, SU_DS_FRAME in *; lia | unfold SU_TR_FRAME in *; lia
      | exact SCR| exact BAND| exact LINE| exact VJ| exact VJS| exact SAV| exact ST
      | unfold ARM_STACK_SU, SU_DS_FRAME in *; lia | exact MEMI| rewrite FL; destruct any_failed; cbn; lia|].
    intros ST'. apply evt_done.
    exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, m,
      (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))), (Z_to_bv 64 (d_sched32 d)).
    split. { unfold tr_retval_su, wz. rewrite FL. destruct any_failed; reflexivity. }
    split; [exact MEMI|]. split; [exact ST'|]. split; [exact ERR|]. split; [exact AUX|]. split; [exact HP|].
    split; [exact SO|]. split; [exact AEF2|]. split; [apply presSU_refl_su|]. exact SYS.
  Qed.
End FragsSU.
