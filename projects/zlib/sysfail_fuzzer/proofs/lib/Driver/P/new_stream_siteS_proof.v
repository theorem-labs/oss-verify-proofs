(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP RDriver_ctx TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp Require Import PSpMD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib PA_minv PA_zsite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import zalloc_siteAS dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import new_stream_siteS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Instance Op_S_TR_FRAME_n : ZifyClasses.CstOp S_TR_FRAME := { TCst := 1232 ; TCstInj := eq_refl }.
Add Zify CstOp Op_S_TR_FRAME_n.
#[local] Instance Op_S_V_OFF_n : ZifyClasses.CstOp S_V_OFF := { TCst := 480 ; TCstInj := eq_refl }.
Add Zify CstOp Op_S_V_OFF_n.
#[local] Instance Op_S_DS_FRAME_n : ZifyClasses.CstOp S_DS_FRAME := { TCst := 336 ; TCstInj := eq_refl }.
Add Zify CstOp Op_S_DS_FRAME_n.
#[local] Instance Op_S_DS_SAVES_OFF_n : ZifyClasses.CstOp S_DS_SAVES_OFF := { TCst := 232 ; TCstInj := eq_refl }.
Add Zify CstOp Op_S_DS_SAVES_OFF_n.
#[local] Instance Op_ARM_STACK_S_n : ZifyClasses.CstOp ARM_STACK_S := { TCst := 65536 ; TCstInj := eq_refl }.
Add Zify CstOp Op_ARM_STACK_S_n.
#[local] Instance Op_VSIZE_n : ZifyClasses.CstOp VSIZE := { TCst := 648 ; TCstInj := eq_refl }.
Add Zify CstOp Op_VSIZE_n.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Definition NS_ENTRY_S : Z := AddrPS.f_new_stream.
Definition NS_RET_Z_S : Z := (addr! (AddrPS.f_new_stream + 0x10)).    

 
Lemma ns_w_entryS : forall (Q : machine_state -> Prop) (SP : Z) (w0 w1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP + -16 -> SP <= 2^64 -> rw_cells psegsS m (SP + -16) [C8 w0; C8 w1] -> mem_inv psegsS m ->
  (forall m' : word -> option byte,
     rw_cells psegsS m' (SP + -16) [C8 w0; C8 x1] -> munch [(SP + -16, SP)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 NS_RET_Z_S) (Z_to_bv 64 (SP + -16)) x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 112) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrPS.f_dsl_zalloc) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 NS_ENTRY_S) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB FR MI K. unfold NS_ENTRY_S, NS_RET_Z_S in *.
  pose proof (munch_refl [(SP + -16, SP)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep. zstep. zstep.
  eapply K; [exact FR| exact MU| exact WM| assumption].
Qed.

 
Lemma ns_w_nullS : forall (Q : machine_state -> Prop) (SP : Z) (w0 x1 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP + -16 -> SP <= 2^64 -> rw_cells psegsS m (SP + -16) [C8 w0; C8 x1] ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (ret_pc x1) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 NS_RET_Z_S) (Z_to_bv 64 (SP + -16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 NS_RET_Z_S) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB FR K. unfold NS_RET_Z_S in *.
  zstep. try (let B := fresh "B" in br_t B; try clear B).
  zstep. zstep.
  try (replace (SP + -16 + 16) with SP by lia).
  zstep. exact K.
Qed.

 
Lemma ns_w_fillS : forall (Q : machine_state -> Prop) (SP s : Z) (w0 x1 z0 z1 z2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SP + -16 -> SP <= 2^64 -> 0 < s -> s + 112 <= SP + -16 -> s mod 8 = 0 ->
  rw_cells psegsS m (SP + -16) [C8 w0; C8 x1] -> rw_cells psegsS m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]] ->
  rw_cells psegsS m (s + 64) [C8 z0; C8 z1; C8 z2] -> mem_inv psegsS m ->
  (forall (m' : word -> option byte) (z11 z12 z13 : word),
     rw_cells psegsS m' (s + 64) [C8 (Z_to_bv 64 AddrPS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrPS.f_fa_zfree_hook); C8 (Z_to_bv 64 0)] ->
     munch [(s + 64, s + 88)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) z11 z12 z13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 NS_RET_Z_S) (Z_to_bv 64 (SP + -16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 s) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 NS_RET_Z_S) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB S0 SB S8 FR FA ZS MI K. unfold NS_RET_Z_S, PDSL_STATICS in *.
  lazymatch type of FA with rw_cells _ _ ?a _ => let v := eval vm_compute in a in change a with v in FA end.
  pose proof (munch_refl [(s + 64, s + 88)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  zstep. let B := fresh "B" in br_f B; try clear B.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep.
   
  zstep. zstep.
  try (replace (SP + -16 + 16) with SP by lia).
  zstep.
  eapply K; [exact ZS| exact MU| exact WM| assumption].
Qed.

 
 
 
Lemma fresh_apartW {rc : runConstT} : forall st (LB LA LBL : list block) (b b' : block) m,
  RHEAP st (LB ++ (b :: LA) ++ LBL) m -> In b' (LB ++ LA ++ LBL) ->
  blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
Proof.
  intros st LB LA LBL b b' m HP Hb'.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (ND' : List.NoDup (map blk_id (b :: (LB ++ LA ++ LBL)))).
  { eapply Permutation_NoDup; [| exact ND]. apply Permutation_map. apply Permutation_sym. apply Permutation_middle. }
  cbn [map] in ND'. inversion ND' as [|x l NI ND'']; subst.
  assert (NE : blk_id b <> blk_id b') by (intros E; apply NI; rewrite E; apply in_map; exact Hb').
  eapply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [apply in_or_app; right; left; reflexivity| | exact NE].
  apply in_app_or in Hb'. destruct Hb' as [H|H]; [apply in_or_app; left; exact H|]. apply in_or_app; right; right; exact H.
Qed.

 
Lemma presS_fresh14 {rc : runConstT} : forall F st LA LBL (p : bptr) (A : Z) m m' W,
  RHEAP st (ac_lb F ++ ((p, A, 16 + 112) :: LA) ++ LBL) m -> sactx_ok F -> rblock_range A (16 + 112) ->
  munch W m m' -> wmono psegsS m m' ->
  Forall (fun iv : Z * Z => A <= fst iv /\ snd iv <= A + 128) W -> presS F (winVS F) m m'.
Proof.
  intros F st LA LBL p A m m' W HP AOK BR MU WM FW a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
  split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < A \/ A + 128 <= x) -> outside W x).
  { intros x H1. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
    split; [| apply IH; exact F2]. lia. }
  unfold pclientS, winVS, plib_wS, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI in *.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. lia.
  - destruct HC as (b & Hb & Hr).
    pose proof (fresh_apartW st (ac_lb F) LA LBL (p, A, 16 + 112) b m HP ltac:(apply in_or_app; left; exact Hb)) as D.
    cbn [blk_addr blk_size fst snd] in D. apply OUT. lia.
  - apply OUT. lia.
Qed.

Lemma zero112_split : forall m A,
  rw_cells psegsS m (A + 16) [CB (Z.to_nat 112) (repeat (Z_to_bv 8 0) (Z.to_nat 112))] ->
  rw_cells psegsS m (A + 16) [CB 64 (repeat (Z_to_bv 8 0) 64)]
  /\ (exists z0 z1 z2 : word, rw_cells psegsS m (A + 16 + 64) [C8 z0; C8 z1; C8 z2])
  /\ rw_cells psegsS m (A + 16 + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)].
Proof.
  intros m A H.
  pose proof (rw_cells_split_CB psegsS m (A + 16) [] 112 (repeat (Z_to_bv 8 0) 112) [] [64; 24; 24]%nat H eq_refl) as S.
  cbn [mk_CB_cells app] in S.
  pose proof (proj1 (rw_cells_app psegsS m (A + 16) [_] _) S) as [S1 S23].
  pose proof (proj1 (rw_cells_app psegsS m _ [_] _) S23) as [S2 S3].
  cbn [cells_size csize Nat.add] in S2, S3. change (Z.of_nat 64) with 64 in S2, S3. change (Z.of_nat 24) with 24 in S3.
  split; [exact S1|]. split.
  - pose proof (rw_cells_cb_wordsS m (A + 16 + 64) [] 3 _ [] S2) as W. cbn [zcells zjunks app] in W.
    eexists _, _, _. exact W.
  - replace (A + 16 + 64 + 24) with (A + 16 + 88) in S3 by lia. exact S3.
Qed.

Lemma zfresh_join : forall m A,
  rw_cells psegsS m (A + 16) [CB 64 (repeat (Z_to_bv 8 0) 64)] ->
  rw_cells psegsS m (A + 16 + 64) [C8 (Z_to_bv 64 AddrPS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrPS.f_fa_zfree_hook); C8 (Z_to_bv 64 0)] ->
  rw_cells psegsS m (A + 16 + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)] ->
  rw_cells psegsS m (A + 16) ZdStmtDP.fresh_zstream_cells.
Proof.
  intros m A R1 R2 R3.
  replace ZdStmtDP.fresh_zstream_cells with
    ([CB 64 (repeat (Z_to_bv 8 0) 64)] ++ ([C8 (Z_to_bv 64 AddrPS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrPS.f_fa_zfree_hook); C8 (Z_to_bv 64 0)]
     ++ [CB 24 (repeat (Z_to_bv 8 0) 24)])) by reflexivity.
  apply (proj2 (rw_cells_app psegsS m _ _ _)). split; [exact R1|].
  cbn [cells_size csize Nat.add]. change (Z.of_nat 64) with 64.
  apply (proj2 (rw_cells_app psegsS m _ _ _)). split; [exact R2|].
  cbn [cells_size csize Nat.add]. change (Z.of_nat 24) with 24.
  replace (A + 16 + 64 + 24) with (A + 16 + 88) by lia. exact R3.
Qed.

Lemma mod16_down16 : forall sp, sp mod 16 = 0 -> (sp + -16) mod 16 = 0.
Proof. intros sp H. replace (sp + -16) with (sp + -1 * 16) by lia. rewrite Z_mod_plus_full. exact H. Qed.

 
 
 
Section NewStreamGenS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_ARENA : LR_ARENA_lawS librep.
  Hypothesis MALLOC : rmalloc_stmt_e.
  Hypothesis TW : towrite_stmt.

  Theorem new_stream_siteS_gen : new_stream_siteS_stmt librep hp.
  Proof.
    intros ZSITE F d st m c sp FR fc x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK MI DI FAR SPLO SPHI SP16 RA FRM0.
    pose proof (ZSITE LR_FRAME LR_VM LR_ARENA MALLOC TW) as ZS. clear ZSITE.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SBF & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold NEW_STREAM_DEPTH_S, P_ZALLOC_STACK, RMALLOC_STACK in SPLO.
     
    destruct (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STL STH].
    destruct (stk_carve psegsS m (ac_lo F) sp 16 STL ltac:(lia)) as [STL2 [junk JK]].
    replace (sp - Z.of_nat 16) with (sp + -16) in STL2, JK by lia.
    pose proof (rw_cells_cb_wordsS m (sp + -16) [] 2 junk [] JK) as JW. cbn [zcells zjunks app] in JW.
    set (w0 := zjunk (firstn 8 junk)) in JW. set (w1 := zjunk (firstn 8 (skipn 8 junk))) in JW.
    destruct (stk_carve psegsS m sp (ac_sp F) (Z.to_nat (ac_sp F - sp)) STH ltac:(lia)) as [_ [jh JH]].
    replace (ac_sp F - Z.of_nat (Z.to_nat (ac_sp F - sp))) with sp in JH by lia.
     
    unfold wz. apply implM_prefix'.
    eapply (ns_w_entryS _ sp (Z_to_bv 64 w0) (Z_to_bv 64 w1) m FR fc); [lia| lia| exact JW| exact MEMI|].
    intros m1 JW1 MU1 WM1 MI1. apply evt_done.
    assert (STa : stk psegsS m1 (ac_lo F) (sp + -16)) by (eapply stk_transport_disjoint; [exact STL2| exact MU1| exact WM1| cbn; lia]).
    assert (FRK01 : forall A0 cs, rw_cells psegsS m A0 cs -> sp <= A0 -> rw_cells psegsS m1 A0 cs).
    { intros A0 cs H HA. eapply rw_cells_transport; [exact H| exact MU1| exact WM1|]. cbn. lia. }
    assert (PR01 : presS F (winVS F) m m1).
    { intros a Ha HC. split; [| intros X; apply WM1; exact X]. apply MU1. rewrite wa_unsigned by lia. cbn [outside].
      unfold pclientS, winVS, plib_wS, GLOBALS_TOP, PRELRO_LO in HC.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[HC NU]]].
      - split; [lia| exact I].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
        split; [lia| exact I].
      - split; [lia| exact I]. }
    assert (V1 : VAT psegsS m1 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; cbn; lia]. }
    assert (STb : stk psegsS m1 (sp + -16) sp).
    { pose proof (stk_of_rw_cells psegsS m1 _ _ JW1) as X. cbn [cells_size csize Nat.add] in X. replace (sp + -16 + Z.of_nat 16) with sp in X by lia. exact X. }
    assert (JH1 : rw_cells psegsS m1 sp [CB (Z.to_nat (ac_sp F - sp)) jh]) by (apply FRK01; [exact JH| lia]).
    assert (STc : stk psegsS m1 sp (ac_sp F)).
    { pose proof (stk_of_rw_cells psegsS m1 _ _ JH1) as X. cbn [cells_size csize] in X.
      replace (sp + Z.of_nat (Z.to_nat (ac_sp F - sp) + 0)) with (ac_sp F) in X by lia. exact X. }
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)) by (eapply stk_merge; [eapply stk_merge; [exact STa| exact STb| lia]| exact STc| lia]).
     
    set (W1 := [(sp + -16, sp)]) in *.
    assert (WB1 : wbelow W1 (ac_lo F) (ac_sp F)) by (subst W1; repeat constructor; cbn; lia).
    assert (SO1 : stdout_file m1 (ps_so st)) by (eapply stdout_file_frame; [exact SO| exact MU1| exact WM1| exact WB1| lia]).
    assert (SCR1 : scratch_ok m1 d LA).
    { eapply (PA_fr_lib.scratch_ok_frame st (ac_lb F ++ LA ++ LBL) m m1 W1 d d LA); [exact SCR| reflexivity| exact HP| | exact MU1| exact WM1| ].
      - intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb.
      - subst W1. constructor; [left; cbn; lia| constructor]. }
    assert (WA1 : warm W1 (ac_lo F) (ac_sp F + S_V_OFF + 648) []) by (subst W1; apply warm_cons_stk; [lia| lia| apply warm_nil]).
    assert (SI : scr_ivs LA []) by (intros iv []).
    assert (MC1 : MemInvSc librep hp F d st m1 c).
    { eapply (minvc_close_arm librep hp LR_FRAME LR_VM F d d st st m m1 W1 [] c c LA LBL);
        try first [exact V1| exact V| exact REL| exact WF| exact CH| exact HP| exact BRK| exact LR| exact AEF| exact PAY| exact CFG
                  | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact SYS| exact SBF| exact AUX| exact GZ| exact AOK
                  | exact MU1| exact WM1| exact WA1| exact SI| exact MI1| exact ST1| exact SO1| exact SCR1| reflexivity]. }
    pose proof MC1 as (LA1 & LBL1 & V1' & REL1 & WF1 & CH1 & SCR1' & HP1 & BRK1 & LR1 & AEF1 & SO1' & PAY1 & CFG1 & IB11 & IB21 & IB31
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1' & AUX1 & GZ1).
     
    change SIZEOF_z_stream with (Z.to_N 112).
    eapply implM_post_evt.
    { eapply (ZS F d st m1 c LA1 LBL1 (sp + -16) 112 FR fc);
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact CH1| exact SCR1'| exact HP1| exact BRK1| exact LR1| exact AEF1| exact SO1'
              | exact PAY1| exact CFG1| exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact SYS1| exact SB1
              | exact MEMI1| exact AUX1| exact STa| exact FRM0
              | (apply mod16_down16; exact SP16)| (unfold P_ZALLOC_STACK, RMALLOC_STACK; lia)| lia]. }
    intros [ok d'] st' ms' PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & ZC & CB2 & SYS2 & SB2 & CASE).
    pose proof ZC as (MI2 & ST2 & ERR2 & AUX2 & SOE & AEF2 & SO2 & PAY2 & CFG2 & UP2 & UR2 & FRK2 & PR12 & RP12).
    replace (ret_pc (Z_to_bv 64 NS_RET_Z_S)) with (Z_to_bv 64 NS_RET_Z_S) by (apply bv_eq; vm_compute; reflexivity).
     
    assert (JW2 : rw_cells psegsS m2 (sp + -16) [C8 (Z_to_bv 64 w0); C8 x1]) by (apply FRK2; [exact JW1| lia| cbn; lia]).
    assert (JH2 : rw_cells psegsS m2 sp [CB (Z.to_nat (ac_sp F - sp)) jh]) by (apply FRK2; [exact JH1| lia| cbn [cells_size csize]; lia]).
    assert (STb2 : stk psegsS m2 (sp + -16) sp).
    { pose proof (stk_of_rw_cells psegsS m2 _ _ JW2) as X. cbn [cells_size csize Nat.add] in X. replace (sp + -16 + Z.of_nat 16) with sp in X by lia. exact X. }
    assert (STc2 : stk psegsS m2 sp (ac_sp F)).
    { pose proof (stk_of_rw_cells psegsS m2 _ _ JH2) as X. cbn [cells_size csize] in X.
      replace (sp + Z.of_nat (Z.to_nat (ac_sp F - sp) + 0)) with (ac_sp F) in X by lia. exact X. }
    assert (ST2' : stk psegsS m2 (ac_lo F) (ac_sp F)) by (eapply stk_merge; [eapply stk_merge; [exact ST2| exact STb2| lia]| exact STc2| lia]).
    assert (PR02 : presS F (winVS F) m m2) by (eapply presS_trans; [exact PR01| exact PR12]).
    assert (FRK02 : forall A0 cs, rw_cells psegsS m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + S_V_OFF -> rw_cells psegsS m2 A0 cs).
    { intros A0 cs H HA HB. apply FRK2; [apply FRK01; [exact H| exact HA]| lia| exact HB]. }
    destruct ok.
    2:{  
      destruct CASE as (-> & -> & V2 & CH2 & SCR2 & HP2 & LR2).
      eapply (ns_w_nullS _ sp (Z_to_bv 64 w0) x1 m2 FR fc); [lia| lia| exact JW2|].
      apply evt_done. unfold new_streamS_post.
      exists t0, t1, t2, (wz 0), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m2.
      split; [reflexivity|]. split; [exact SOE|]. split; [exact FRK02|]. split; [exact PR02|].
      split; [reflexivity|]. split; [reflexivity|].
      exists LA1, LBL1.
      split; [exact V2|]. split; [exact REL1|]. split; [exact WF1|]. split; [exact CH2|]. split; [exact SCR2|]. split; [exact HP2|].
      split; [exact CB2|]. split; [exact LR2|]. split; [exact AEF2|]. split; [exact SO2|]. split; [exact PAY2|]. split; [exact CFG2|].
      split; [exact IB11|]. split; [exact IB21|]. split; [exact IB31|]. split; [exact ERR2|]. split; [exact UP2|]. split; [exact UR2|].
      split; [exact SYS2|]. split; [exact SB2|]. split; [exact MI2|]. split; [exact ST2'|]. split; [exact AUX2|].
      first [ exact GZ
            | split; [ exact (proj1 GZ)
                     | destruct (proj2 GZ1) as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
                       unfold S_SC_ASTR in CK |- *;
                       eapply rpres_rw_cells;
                         [ exact RP12 | exact CK
                         | replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
                           unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; cbn; lia
                         | intros a Ha; replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 in Ha
                             by (vm_compute; reflexivity); unfold vwin_al in *; cbn in Ha; lia ] ] ]. }
     
    destruct CASE as (p & A & -> & -> & RBR & LIVE & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & LR2 & ZB2).
    pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
    destruct (zero112_split m2 A ZB2) as (Z64 & (z0 & z1 & z2 & ZH) & Z24).
    assert (FAR2 : rw_cells psegsS m2 (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]]).
    { eapply rpres_rw_cells; [exact RP12| eapply rw_cells_transport; [exact FAR| exact MU1| exact WM1| unfold PDSL_STATICS; cbn; lia]
                             | unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PDSL_STATICS; right; left; cbn; lia
                             | intros a Ha; unfold vwin_al, PDSL_STATICS in *; cbn in Ha; lia]. }
     
    eapply (ns_w_fillS _ sp (A + 16) (Z_to_bv 64 w0) x1 z0 z1 z2 m2 FR fc);
      [lia| lia| lia| lia| clear - BA2; Z.div_mod_to_equations; lia| exact JW2| exact FAR2| exact ZH| exact MI2|].
    intros m3 z11 z12 z13 ZH3 MU3 WM3 MI3.
    apply evt_done. unfold new_streamS_post.
    exists t0, t1, t2, (wz (A + 16)), z11, z12, z13, a4, a5, a6, a7, t3, t4, t5, t6, m3.
    split; [reflexivity|]. split; [exact SOE|].
    assert (DJ3 : forall A0 n, sp <= A0 -> disjoint_from [(A + 16 + 64, A + 16 + 88)] A0 n) by (intros A0 n HA; cbn; lia).
    split; [intros A0 cs H HA HB; eapply rw_cells_transport; [exact (FRK02 A0 cs H HA HB)| exact MU3| exact WM3| apply DJ3; exact HA]|].
    assert (PR23 : presS F (winVS F) m2 m3).
    { eapply (presS_fresh14 F st' LA1 LBL1 p A m2 m3 _); [exact HP2| exact AOK| exact RBR| exact MU3| exact WM3|].
      constructor; [cbn [fst snd]; lia| constructor]. }
    split; [eapply presS_trans; [exact PR02| exact PR23]|].
    exists p, A. split; [reflexivity|]. split; [reflexivity|]. split; [exact RBR|]. split; [exact LIVE|].
    assert (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2'| exact MU3| exact WM3| cbn; lia]).
    assert (V3 : VAT psegsS m3 (ac_sp F + S_V_OFF) (zgrow_c c A (16 + 112))).
    { unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3| rewrite vcells_size; cbn; lia]. }
    assert (LR3 : librep m3 d (pws c) LA1 LBL1).
    { apply (LR_FRAME m2 m3 d (pws c) LA1 LBL1 LR2); [| eapply arena_chain_blocks_of; exact CH1].
      intros a Ha.
      assert (R : 0 <= a < 2^64 /\ ~ (A + 16 + 64 <= a < A + 16 + 88)).
      { destruct Ha as [(b0 & Hb & Hr)|[(b0 & Hb & Hr)|Ha]].
        - assert (HbL : In b0 (ac_lb F ++ LA1 ++ LBL1)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
          pose proof (fresh_apartW st' (ac_lb F) LA1 LBL1 (p, A, 16 + 112) b0 m2 HP2 HbL) as D. cbn [blk_addr blk_size fst snd] in D.
          clear - Hr Q1 Q4 D AH. lia.
        - apply In_lib_arena in Hb.
          assert (HbL : In b0 (ac_lb F ++ LA1 ++ LBL1)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
          pose proof (fresh_apartW st' (ac_lb F) LA1 LBL1 (p, A, 16 + 112) b0 m2 HP2 HbL) as D. cbn [blk_addr blk_size fst snd] in D.
          clear - Hr Q1 Q4 D AH. lia.
        - unfold PLIB_W_LO, PLIB_W_HI in Ha. clear - Ha BA5. lia. }
      destruct R as [Ra Rn]. apply MU3. rewrite wa_unsigned by exact Ra. cbn [outside]. split; [exact Rn| exact I]. }
    pose proof (zgrant_fields d p (16 + 112)) as ZGF.
    split.
    -  
      assert (NL3 : MemInvScNL hp F (zgrant d p (16 + 112)) st' m3 (zgrow_c c A (16 + 112)) ((p, A, 16 + 112) :: LA1) LBL1
                      (Z_to_bv 64 (DslZlibS.zt_errno (d_t (zgrant d p (16 + 112)))))).
      { eapply (minvc_close_growP_NL hp F d (zgrant d p (16 + 112)) st st' m1 m2 m3 [(A + 16 + 64, A + 16 + 88)]
                  c (zgrow_c c A (16 + 112)) LA1 LBL1 p A 112 (sp + -16));
          first [exact AOK| exact IB11| exact IB21| exact IB31| exact ZC| exact CH2| exact SCR2| exact HP2
                | exact CB2| exact RBR| exact SYS2| exact SB2| exact MU3| exact WM3| exact MI3| exact ST3| exact V3| exact REL2| exact WF2
                | lia
                | (unfold wgrow; constructor; [right; right; cbn [fst snd]; lia| constructor])
                | (destruct ZGF as (X & _); exact X)
                | (cbn; reflexivity) | reflexivity
                | (destruct ZGF as (_ & X); decompose [and] X; assumption)
                | (split; [ exact (proj1 GZ1)
                          | destruct (proj2 GZ1) as (saR1 & CKR1 & AOR1); exists saR1; split; [| exact AOR1]; unfold S_SC_ASTR in CKR1 |- *;
                            eapply rpres_rw_cells;
                             [ exact RP12 | exact CKR1
                             | match goal with |- context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 by (vm_compute; reflexivity) end; unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; cbn; lia
                             | intros aR1 HaR1; match type of HaR1 with context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 in HaR1 by (vm_compute; reflexivity) end; unfold vwin_al in *; cbn in HaR1; lia ] ]) ]. }
      apply (proj2 (MemInvSc_NL (librepG librep) hp F _ st' m3 _)).
      exists ((p, A, 16 + 112) :: LA1), LBL1. split; [exact NL3|].
      exists p, A, (16 + 112), LA1, d.
      destruct ZGF as (EA1 & ZGR). split; [reflexivity|]. split; [exact EA1|].
      decompose [and] ZGR. split; [assumption|]. split; [assumption|]. split; [assumption|].
      change (pws (zgrow_c c A (16 + 112))) with (pws c). exact LR3.
    -  
      eapply zfresh_join;
        [ eapply rw_cells_transport; [exact Z64| exact MU3| exact WM3| cbn; lia]
        | exact ZH3
        | eapply rw_cells_transport; [exact Z24| exact MU3| exact WM3| cbn; lia] ].
  Qed.
End NewStreamGenS.
