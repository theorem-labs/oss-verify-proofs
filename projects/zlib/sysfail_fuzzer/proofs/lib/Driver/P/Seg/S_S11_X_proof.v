(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_S11_X.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

 
 
 
Lemma stk_cat_XS : forall m lo mid hi A cs,
  stk psegsS m lo mid -> rw_cells psegsS m A cs -> A = mid -> hi = A + Z.of_nat (cells_size cs) -> lo <= mid ->
  stk psegsS m lo hi.
Proof. intros m lo mid hi A cs S C -> -> L. apply stk_release; assumption. Qed.

Lemma stk_frame_XS : forall m lo SPF (scr line : list byte) (k : sconst) (af rep : Z) (vcs svs : list cell),
  stk psegsS m lo SPF -> lo <= SPF ->
  rw_cells psegsS m SPF [CB 72 scr] -> rw_cells psegsS m (SPF + 72) (const_cellsS k af rep) ->
  rw_cells psegsS m (SPF + 240) [CB 240 line] -> rw_cells psegsS m (SPF + 480) vcs -> cells_size vcs = 648%nat ->
  rw_cells psegsS m (SPF + 1128) svs -> cells_size svs = 104%nat ->
  stk psegsS m lo (SPF + 1232).
Proof.
  intros m lo SPF scr line k af rep vcs svs ST LO SC BD LN V VS SV SVS.
  assert (S1 : stk psegsS m lo (SPF + 72)) by (eapply stk_cat_XS; [exact ST| exact SC| reflexivity| cbn [cells_size csize Nat.add]; lia| lia]).
  assert (S2 : stk psegsS m lo (SPF + 240)) by (eapply stk_cat_XS; [exact S1| exact BD| reflexivity| rewrite const_cellsS_size; lia| lia]).
  assert (S3 : stk psegsS m lo (SPF + 480)) by (eapply stk_cat_XS; [exact S2| exact LN| reflexivity| cbn [cells_size csize Nat.add]; lia| lia]).
  assert (S4 : stk psegsS m lo (SPF + 1128)) by (eapply stk_cat_XS; [exact S3| exact V| reflexivity| rewrite VS; lia| lia]).
  eapply stk_cat_XS; [exact S4| exact SV| reflexivity| rewrite SVS; lia| lia].
Qed.

 
 
 
Local Ltac unfX := unfold slregs, S_FNV_PRIME, S_FNV_BASIS, S_VH_OFF, S_VH_END, S_X in *.

Lemma tr_X_S : forall (Q : machine_state -> Prop) (SPF lo af rep : Z) (k : sconst) (scr line : list byte) (vcs : list cell)
    (sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + S_TR_FRAME <= 2^64 ->
  rw_cells psegsS m SPF [CB 72 scr] -> rw_cells psegsS m (SPF + 72) (const_cellsS k af rep) ->
  rw_cells psegsS m (SPF + 240) [CB 240 line] -> rw_cells psegsS m (SPF + 480) vcs -> cells_size vcs = 648%nat ->
  rw_cells psegsS m (SPF + 1128) (saves_cells sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1) ->
  stk psegsS m lo SPF -> lo <= SPF -> mem_inv psegsS m -> 0 <= af <= 1 ->
  (forall y10 : word, y10 = Z_to_bv 64 (if af =? 0 then 0 else 3) -> stk psegsS m lo (SPF + 1232) ->
     evt psegsS Q (MS (mkR sv1 (Z_to_bv 64 (SPF + 1232)) x3 x4 x5 x6 x7 sv8 sv9 y10 x11 x12 x13 x14 x15 x16 x17
                        sv18 sv19 sv20 sv21 sv22 sv23 sv24 sv25 sv26 sv27 x28 x29 x30 x31)
           F (ret_pc sv1) fc None m (seg_rom psegsS))) ->
  evt psegsS Q (MS (slregs SPF x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x26 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_X) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SC BD LN V VS SV ST LOS MI AFR K.
  pose proof (stk_frame_XS m lo SPF scr line k af rep vcs (saves_cells sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1)
                ST LOS SC BD LN V VS SV eq_refl) as ST'.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold S_TR_FRAME in SPB. unfX.
  unfold const_cellsS in BD. unfold saves_cells in SV.
   
  zstep. zstep. zstep. zstep.
   
  do 13 zstep. zstep. zstep.
  eapply K; [| exact ST'].
  assert (AF : af = 0 \/ af = 1) by lia.
  destruct AF as [-> | ->]; apply bv_eq; vm_compute; reflexivity.
Qed.

 
Lemma presS_reflXS : forall (F : actxS) (W : Z -> Prop) (m : word -> option byte), presS F W m m.
Proof. intros F W m a _ _. split; [reflexivity| exact (fun H => H)]. Qed.

 
 
 
Section FragXS.
  Context {rc : runConstT}.

  Lemma frag_X_proofS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_S11_X.frag_X_stmtS.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg.S_S11_X.frag_X_stmtS.
    intros F K d st m s sv rep any_failed x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 FR fc SP RH SPR FL.
    destruct RH as ((vjunk & VJ & VJS) & S0 & HP & BASE).
    destruct BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SOP & PRL & SYS & SBUF & BRK & MEMI & ST & AUX).
    pose proof SP as ((A16 & ALO & LOSP & SPAB & AB47 & INB & PKC) & _). pose proof (@ATOP_lo rc) as AL.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
    destruct SPR as ((scr & SCR) & BD & (line & LINE) & SAV).
    unfold SCONSTS, S_BAND_OFF in BD. unfold S_S_OFF in LINE. unfold S_V_OFF in VJ. unfold S_SAVES_OFF in SAV.
    pose proof AEF as (_ & AEF2 & _).
    unfold flags_slotsS in FL.
    destruct sv as [s27 s26 s25 s24 s23 s22 s21 s20 s19 s18 s9 s8 s1].
    unfold sv_cellsS in SAV. cbn [sv1 sv8 sv9 sv18 sv19 sv20 sv21 sv22 sv23 sv24 sv25 sv26 sv27] in *.
    unfold hregsS.
    eapply (tr_X_S _ (ac_sp F) (ac_lo F) (ps_af s) (ps_rep s) (ac_k F) scr line vjunk
              s27 s26 s25 s24 s23 s22 s21 s20 s19 s18 s9 s8 s1 m FR fc);
      [clear - AL ALO LOSP; lia| unfold S_TR_FRAME; clear - SPAB AB47; lia| exact SCR| exact BD| exact LINE| exact VJ| exact VJS| exact SAV
      | exact ST| lia| exact MEMI| rewrite FL; destruct any_failed; cbn; lia| ].
    intros y10 E ST'. apply evt_done.
    exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, m,
      (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))), (Z_to_bv 64 (d_sched32 d)).
    split. { rewrite E, FL. destruct any_failed; reflexivity. }
    split; [exact MEMI|]. split; [exact ST'|]. split; [exact ERR|]. split; [exact AUX|]. split; [exact HP|].
    split; [exact SO|]. split; [exact AEF2|]. split; [apply presS_reflXS|]. exact SYS.
  Qed.
End FragXS.
