(*                        (api r2          PLAIN, pin                     , lps         ): the proof of segment P_S11_X
   (                                    , fixed statement of           ),                 11-15                      
   (frag_X_proof) and D17b/DP/Sp/P_tr_RX.v (tr_X).
   r2 code (target_run+0x3dbc .. ret, 19 instructions, no branch): ld a0 <- any_failed @88; seqz; addi -1; andi 3 (so
   a0 = any_failed ? 3 : 0; the 11-15 code branched on any_failed and returned the status word, which r2 does not have);
   the 13 restores from the saves [SPF+1224, SPF+1328); addi sp,1328; ret.
   Section hypotheses: NONE. The 11-15 frag_X_proof (P_fr_end.v:142) uses neither of its Section's hypotheses AMP
   (P_fr_end.v:45) nor FREE (P_fr_end.v:46): the segment calls nothing. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.   (* presP_refl (built w2 module,    ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_S11_X.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* ===================================================================== *)
(** ** The frame of 1,328 bytes is whole again: stk extends from the floor to SPF + 1328 *)
(* ===================================================================== *)
(* Local frame bookkeeping (   ): the 11-15 tr_X (D17b/DP/Sp/P_tr_RX.v:122-135) merged the frame cells with rw_cells_app and
   released them with Lib/Frame.stk_release in one chunk; these two lemmas do the same release band by band over the r2
   layout (scratch 80, band A 184, op spill 8, prime 8, line 240, V 648, locals 56, saves 104 = 1328). *)
Lemma stk_cat_X : forall m lo mid hi A cs,
  stk psegs m lo mid -> rw_cells psegs m A cs -> A = mid -> hi = A + Z.of_nat (cells_size cs) -> lo <= mid -> stk psegs m lo hi.
Proof. intros m lo mid hi A cs S C -> -> L. apply stk_release; assumption. Qed.

Lemma stk_frame_X : forall m lo SPF (scr line loc : list byte) (k : pconst) (af rep hn : Z) (vcs svs : list cell),
  stk psegs m lo SPF -> lo <= SPF ->
  rw_cells psegs m SPF [CB 80 scr] -> rw_cells psegs m (SPF + 80) (const_cells k af rep) ->
  rw_cells psegs m (SPF + 264) [C8 (Z_to_bv 64 hn)] -> rw_cells psegs m (SPF + 272) [C8 (Z_to_bv 64 P_FNV_PRIME)] ->
  rw_cells psegs m (SPF + 280) [CB 240 line] -> rw_cells psegs m (SPF + 520) vcs -> cells_size vcs = 648%nat ->
  rw_cells psegs m (SPF + 1168) [CB 56 loc] -> rw_cells psegs m (SPF + 1224) svs -> cells_size svs = 104%nat ->
  stk psegs m lo (SPF + 1328).
Proof.
  intros m lo SPF scr line loc k af rep hn vcs svs ST LO SC BD HN PR LN V VS LC SV SVS.
  assert (S1 : stk psegs m lo (SPF + 80)) by (eapply stk_cat_X; [exact ST| exact SC| reflexivity| cbn [cells_size csize Nat.add]; lia| lia]).
  assert (S2 : stk psegs m lo (SPF + 264)) by (eapply stk_cat_X; [exact S1| exact BD| reflexivity| rewrite const_cells_size; lia| lia]).
  assert (S3 : stk psegs m lo (SPF + 272)) by (eapply stk_cat_X; [exact S2| exact HN| reflexivity| cbn [cells_size csize Nat.add]; lia| lia]).
  assert (S4 : stk psegs m lo (SPF + 280)) by (eapply stk_cat_X; [exact S3| exact PR| reflexivity| cbn [cells_size csize Nat.add]; lia| lia]).
  assert (S5 : stk psegs m lo (SPF + 520)) by (eapply stk_cat_X; [exact S4| exact LN| reflexivity| cbn [cells_size csize Nat.add]; lia| lia]).
  assert (S6 : stk psegs m lo (SPF + 1168)) by (eapply stk_cat_X; [exact S5| exact V| reflexivity| rewrite VS; lia| lia]).
  assert (S7 : stk psegs m lo (SPF + 1224)) by (eapply stk_cat_X; [exact S6| exact LC| reflexivity| cbn [cells_size csize Nat.add]; lia| lia]).
  eapply stk_cat_X; [exact S7| exact SV| reflexivity| rewrite SVS; lia| lia].
Qed.

(* ===================================================================== *)
(** ** tr_X_r2: the r2 return path target_run+0x3dbc .. ret *)
(* ===================================================================== *)
Lemma tr_X_r2 : forall (Q : machine_state -> Prop) (SPF lo af rep hn cfg cfg_len : Z) (k : pconst) (scr line loc : list byte) (vcs : list cell)
    (sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 ->
  rw_cells psegs m SPF [CB 80 scr] -> rw_cells psegs m (SPF + 80) (const_cells k af rep) ->
  rw_cells psegs m (SPF + 264) [C8 (Z_to_bv 64 hn)] -> rw_cells psegs m (SPF + 272) [C8 (Z_to_bv 64 P_FNV_PRIME)] ->
  rw_cells psegs m (SPF + 280) [CB 240 line] -> rw_cells psegs m (SPF + 520) vcs -> cells_size vcs = 648%nat ->
  rw_cells psegs m (SPF + 1168) [CB 56 loc] ->
  rw_cells psegs m (SPF + 1224) (saves_cells sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1) ->
  stk psegs m lo SPF -> lo <= SPF -> mem_inv psegs m -> 0 <= af <= 1 ->
  (forall y10 : word, y10 = Z_to_bv 64 (if af =? 0 then 0 else 3) -> stk psegs m lo (SPF + 1328) ->
     evt psegs Q (MS (mkR sv1 (Z_to_bv 64 (SPF + 1328)) x3 x4 x5 x6 x7 sv8 sv9 y10 x11 x12 x13 x14 x15 x16 x17
                        sv18 sv19 sv20 sv21 sv22 sv23 sv24 sv25 sv26 sv27 x28 x29 x30 x31)
           F (ret_pc sv1) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfg_len x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_X) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SC BD HN PR LN V VS LC SV ST LOS MI AFR K.
  pose proof (stk_frame_X m lo SPF scr line loc k af rep hn vcs (saves_cells sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1)
                ST LOS SC BD HN PR LN V VS LC SV eq_refl) as ST'.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold plregs, P_FNV_BASIS, P_X in *.
  unfold const_cells in BD. unfold saves_cells in SV.
  (* ld a0,88(sp) ; seqz a0,a0 ; addi a0,a0,-1 ; andi a0,a0,3 *)
  zstep. zstep. zstep. zstep.
  (* 13 restores ; addi sp,sp,1328 ; ret *)
  do 13 zstep. zstep. zstep.
  eapply K; [| exact ST'].
  assert (AF : af = 0 \/ af = 1) by lia.
  destruct AF as [-> | ->]; apply bv_eq; vm_compute; reflexivity.
Qed.

(* ===================================================================== *)
(** ** frag_X: "return any_failed ? 3 : 0" *)
(* ===================================================================== *)
Section FragX.
  Context {rc : runConstT}.

  Lemma frag_X_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.P_S11_X.frag_X_stmtP.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.P_S11_X.frag_X_stmtP. intros F K d st m s sv rep any_failed x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 FR fc
      SP RH SPR FL.
    destruct RH as ((vjunk & VJ & VJS) & S0 & HP & (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX)).
    pose proof SP as ((A16 & ALO & LOSP & SPAB & AB47 & INB) & _). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct SPR as ((scr & SCR) & (BD & PR) & (hn & HN) & (line & LINE) & (loc & LOC) & SAV).
    pose proof AEF as (_ & AEF2 & _).
    unfold flags_slots in FL.
    destruct sv as [s27 s26 s25 s24 s23 s22 s21 s20 s19 s18 s9 s8 s1].
    unfold sv_cells in SAV. cbn [sv1 sv8 sv9 sv18 sv19 sv20 sv21 sv22 sv23 sv24 sv25 sv26 sv27] in *.
    unfold hregsP.
    unfold P_PRIME_OFF, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF, P_HN_OFF, P_BAND_OFF in *.
    eapply (tr_X_r2 _ (ac_sp F) (ac_lo F) (ps_af s) (ps_rep s) hn (ac_cfg F) (pk_cfg_len (ac_k F)) (ac_k F) scr line loc vjunk
              s27 s26 s25 s24 s23 s22 s21 s20 s19 s18 s9 s8 s1 m FR fc);
      [lia| lia| exact SCR| exact BD| exact HN| exact PR| exact LINE| exact VJ| exact VJS| exact LOC| exact SAV
      | exact ST| lia| exact MEMI| rewrite FL; destruct any_failed; cbn; lia| ].
    intros y10 E ST'. apply evt_done.
    exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, m, errv, (Z_to_bv 64 (d_sched32 d)).
    split. { rewrite E, FL. destruct any_failed; reflexivity. }
    split; [exact MEMI|]. split; [exact ST'|]. split; [exact ERR|]. split; [exact AUX|]. split; [exact HP|]. split; [exact SO|].
    split; [exact AEF2|]. apply presP_refl.
  Qed.
End FragX.

Check (@frag_X_proof : forall rc : runConstT, @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg.P_S11_X.frag_X_stmtP rc).
Print Assumptions frag_X_proof.
