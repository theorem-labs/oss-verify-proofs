(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_iface.                                                                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.                                                               
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateIeq InflateHead GzHeader Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtHrepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU HookU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiRepU HookRawU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zi Require ZiInflHmU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zi Require ZiInflHmWU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflProofHkUEW. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require H_updwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts.                                                           
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.                                                 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflLiftU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require Import BridgeKit RegsFull.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import FlGen6u FlInf6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require HarnessFacts InflateHmBridge InflateCarDef InflateCarrier
     InflateCarInflate InflateInvCall InflateIeqApi InflateIeqHarness InflateIeq16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflCarU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiKeepRq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICall6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICall6B. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICallN6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require CalleeKits6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICall6 ICall6B ICallN6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateArms InflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInitCellU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtHkU HookGU HookGUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICall6Any ICall6BAny.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RHeapHdr4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflProofHkUEQW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtZcEQWU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
                                                                         
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module OC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.

                                                                                                                         
Lemma zw_jalr : forall (za : Z), 0 <= za < 2 ^ 64 -> za mod 2 = 0 -> forall (Q : machine_state -> Prop) (m : mem) F fc
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegsUS Q (MS (mkR (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 za)
                       x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 F (Z_to_bv 64 za) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 za)
                       x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 F (Z_to_bv 64 (addr! (AddrUS.f_updatewindow + 0x6c))) fc None m (seg_rom psegsUS)).
Proof.
  intros za ZA0 ZA2 Q m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 K.
  unfold H_updwinU.U_UW_RA_ZA in K. zstep. try rewrite ret_pc_even by lia. exact K.
Qed.

                                                                                       
Lemma rcl_widen : forall (LB1 LB2 : list block) SP SP' a, rclient_addr LB1 SP a -> (forall b, In b LB1 -> In b LB2) -> SP' <= SP ->
  rclient_addr LB2 SP' a.
Proof.
  intros LB1 LB2 SP SP' a [H|[H|(b & Hb & H1)]] HI HS; [left; lia| right; left; exact H| right; right; exists b; split; [apply HI; exact Hb| exact H1]].
Qed.

Local Ltac inl := cbn [In]; repeat (first [ left; reflexivity | right ]).

Lemma rcr_widen : forall (LB1 LB2 : list block) SP A n, rclient_range LB1 SP A n -> (forall b, In b LB1 -> In b LB2) ->
  rclient_range LB2 SP A n.
Proof.
  intros LB1 LB2 SP A n [H|[H|(b & Hb & H1)]] HI; [left; exact H| right; left; exact H| right; right; exists b; split; [apply HI; exact Hb| exact H1]].
Qed.

                                                     
                                       
Lemma inf_leave_p_ask : forall a a' flush w,
  snd (HarnessFacts.inf_leave_p a flush w) = snd (HarnessFacts.inf_leave_p a' flush w).
Proof.
  intros a a' flush w. unfold HarnessFacts.inf_leave_p. cbv zeta.
  destruct (HarnessFacts.leave_need _ _ _ _); [| reflexivity].
  destruct (is_window_blk (w_s (RESTORE w))); reflexivity.
Qed.

Lemma inflate_p_ask : forall iv a a' s zc flush,
  snd (HarnessFacts.inflate_p iv a s zc flush) = snd (HarnessFacts.inflate_p iv a' s zc flush).
Proof.
  intros iv a a' s zc flush. destruct (Inflate.inflateStateCheck s) eqn:Hc.
  { unfold HarnessFacts.inflate_p. rewrite Hc. reflexivity. }
  rewrite (InflateHmBridge.inflate_p_went iv a s zc flush Hc), (InflateHmBridge.inflate_p_went iv a' s zc flush Hc).
  destruct (InflateArms.inf_loop iv flush (InflateHmBridge.went s zc)) as [stop w].
  destruct stop as [|rc]; cbv beta iota; [apply inf_leave_p_ask| reflexivity].
Qed.

                                                                                                                       
Lemma inflate_p_ask_ibw : forall iv b g s zc flush sz, snd (HarnessFacts.inflate_p iv (Some (b, g)) s zc flush) = Some sz ->
  is_self_blk (fst (fst (HarnessFacts.inflate_p iv (Some (b, g)) s zc flush))) = is_self_blk s
  /\ is_window_blk (fst (fst (HarnessFacts.inflate_p iv (Some (b, g)) s zc flush))) = Some b
  /\ sz = mul32 (arr_len (is_window (fst (fst (HarnessFacts.inflate_p iv (Some (b, g)) s zc flush))))) 1.
Proof.
  intros iv b g s zc flush sz H. destruct (Inflate.inflateStateCheck s) eqn:Hc.
  { exfalso. unfold HarnessFacts.inflate_p in H. rewrite Hc in H. cbn in H. discriminate H. }
  rewrite (InflateHmBridge.inflate_p_went iv (Some (b, g)) s zc flush Hc) in H |- *.
  pose proof (ZiInflHmU.inf_loop_ibw iv flush (InflateHmBridge.went s zc)) as K. rewrite ZiInflHmU.ibw_went in K.
  revert H K. destruct (InflateArms.inf_loop iv flush (InflateHmBridge.went s zc)) as [stop w]. cbn [snd]. intros H K.
  destruct stop as [|rc]; cbv beta iota in H |- *; [| cbn [snd] in H; discriminate H].
  unfold HarnessFacts.inf_leave_p in H |- *. cbv zeta in H |- *.
  destruct (HarnessFacts.leave_need _ _ _ _); [| cbv beta iota in H; cbn [snd] in H; discriminate H].
  destruct (is_window_blk (w_s (RESTORE w))) eqn:EW; cbv beta iota in H |- *; [cbn [snd] in H; discriminate H|].
  cbn [snd] in H. injection H as <-. cbn [fst].
  match goal with |- context [HarnessFacts.leave_tail ?fl ?s1 ?c ?r] => pose proof (ZiInflHmU.ibw_leave_tail fl s1 c r) as E1 end.
  match goal with |- context [HarnessFacts.uw_core ?s1 ?src ?e ?cp] => pose proof (ZiInflHmU.ibw_uw_core s1 src e cp) as E2 end.
  rewrite E2 in E1. pose proof (ZiInflHmU.ibw_restore w) as E3. rewrite K in E3.
  unfold ZiInflHmU.ibw in E1, E3. injection E1 as F1 F2 F3. injection E3 as G1 _ _.
  rewrite F1, F2, F3. unfold ZiInflHmU.ibw in K. injection K as K1 _ _.
  split; [exact K1| split; reflexivity].
Qed.

                                                                         
Lemma iset_head0 : forall s, is_head s = 0 -> iset_head s 0 = s.
Proof. intros [] H; cbn in H |- *; subst; reflexivity. Qed.

                                                
Lemma bmap_key : forall bl LBL b blk, bmap bl LBL b = Some blk -> In b (map fst bl).
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk0 LBL] b blk H; cbn in H; try discriminate H.
  destruct (b' =? b)%N eqn:E; [apply N.eqb_eq in E; subst b'; left; reflexivity| right; eapply IH; exact H].
Qed.

                                                                                                           
Lemma isk_inv_new : forall s S W, InflateCarDef.CAR s ->
  S mod 8 = 0 -> (0 < S /\ (S + ZiRepU.IS_SIZE <= AddrUS.img_lo \/ AddrUS.img_hi <= S)) -> S + ZiRepU.IS_SIZE <= 2^47 ->
  is_window_blk s <> None -> W <> 0 -> (0 < W /\ (W + arr_len (is_window s) <= AddrUS.img_lo \/ AddrUS.img_hi <= W)) ->
  W + arr_len (is_window s) <= 2^47 -> ZiRepU.isk_inv s S W.
Proof.
  intros s S W (((SR & _ & WN) & SI & _) & _) V1 V2 V3 NB HW P1 P2.
  unfold InflateInv.SRNGq in SR. unfold InflateInv.sinv in SI. cbv zeta in SI.
  ZiInflCarU.hsimpl_in SR. ZiInflCarU.hsimpl_in WN. ZiInflCarU.hsimpl_in SI.
  destruct SR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A34 & _).
  destruct SI as (S1 & S2 & _).
  unfold ZiRepU.isk_inv.
  destruct (is_window_blk s) as [b|] eqn:EB; [| exfalso; apply NB; reflexivity].
  destruct WN as (WL & WS).
  split; [exact V1|]. split; [exact V2|]. split; [exact V3|].
  split; [split; intros H; [exfalso; exact (HW H)| discriminate H]|].
  split; [intros _; split; [lia|]; split; [exact WL|]; split; [exact P1| exact P2]|].
  split; [destruct WS as [WS|WS]; [left; exact WS| right; split; [exact HW| rewrite WL; exact WS]]|].
  split; [intros _; lia| exact A34].
Qed.

                                                                                                      
Lemma wview_off : forall (M : mem) y, 0 <= y < 2 ^ 64 -> (y + 1 <= AddrUS.img_lo \/ AddrUS.img_hi <= y) ->
  wview psegsUS M (wa y) = M (wa y).
Proof. intros M y Hy Ho. apply ref_wview_overlay. rewrite wa_unsigned by lia. exact Ho. Qed.

Lemma stk_wr : forall (M : mem) a n, stk psegsUS M a (a + n) -> 0 <= n -> wr_at psegsUS M a n.
Proof. intros M a n (K0 & K1 & K) Hn. split; [lia|]. split; [lia|]. intros i Hi. exact (proj1 (K (a + i) ltac:(lia))). Qed.

                                                                                                                
Lemma zsrep_of_stk : forall za zf (m' : mem) pv S z' inp ai outp ao,
  stk psegsUS m' pv (pv + 112) -> 0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 ->
  izs_cells FL_MSGA m' pv inp ai outp ao z' S za zf -> MemRel.cell Segs6u.s6u_segs m' (pv + 88) 4 (zs_data_type z') ->
  ZRepU.zmsgU (zs_msg z') = Some (FL_MSGA (zs_msg z')) ->
  0 <= zs_total_in z' < 2^64 -> 0 <= zs_total_out z' < 2^64 -> 0 <= zs_adler z' < 2^64 -> -2^31 <= zs_data_type z' < 2^31 ->
  ZRepU.zsrep_hz za zf m' pv S z' /\ zi_cursors m' pv inp ai outp ao.
Proof.
  intros za zf m' pv S z' inp ai outp ao SK P0 P8 PB IZ DT MSG R1 R2 R3 R4.
  pose proof SK as (K0 & K1 & K).
  assert (WR : forall o n, 0 <= o -> o + n <= 112 -> 0 <= n -> wr_at psegsUS m' (pv + o) n).
  { intros o n H1 H2 H3. split; [lia|]. split; [lia|]. intros i Hi. exact (proj1 (K (pv + o + i) ltac:(lia))). }
  assert (HC8 : forall o v, 0 <= o -> o + 8 <= 112 -> MemRel.cell Segs6u.s6u_segs m' (pv + o) 8 v ->
                  rw_cells psegsUS m' (pv + o) [C8 (Z_to_bv 64 v)]).
  { intros o v H1 H2 C. pose proof (WR o 8 H1 H2 ltac:(lia)) as W.
    split; [| exact W]. apply CellBridge.cell_ro_cells_C8; [exact C| lia| lia]. }
  assert (HC4 : forall o v, 0 <= o -> o + 4 <= 112 -> MemRel.cell Segs6u.s6u_segs m' (pv + o) 4 v ->
                  rw_cells psegsUS m' (pv + o) [C4 (Z_to_bv 64 v)]).
  { intros o v H1 H2 C. pose proof (WR o 4 H1 H2 ltac:(lia)) as W.
    split; [| exact W]. apply CellBridge.cell_ro_cells_C4; [exact C| lia| lia]. }
  unfold izs_cells, ExSmallIface.cell8, ExSmallIface.cell4 in IZ.
  destruct IZ as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96).
  rewrite <- (Z.add_0_r pv) in Z0.
                                               
  assert (RS : exists rs : word, rw_cells psegsUS m' (pv + 104) [C8 rs]).
  { destruct (stk_split psegsUS m' pv (pv + 104) (pv + 112) SK ltac:(lia)) as [_ SKr].
    replace (pv + 112) with (pv + 104 + 8) in SKr by lia.
    destruct (stk_carve psegsUS m' (pv + 104) (pv + 104 + 8) 8 SKr ltac:(lia)) as (_ & junk & JK).
    replace (pv + 104 + 8 - Z.of_nat 8) with (pv + 104) in JK by lia.
    pose proof JK as [[WF _] _]. cbn in WF. destruct WF as [LJ _].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_read psegsUS m' (pv + 104) [CB 8 junk] 0 (CB 8 junk) JK eq_refl)
      as RJ.
    rewrite Z.add_0_r in RJ. cbn [cbytes csize] in RJ.
    exists (Z_to_bv 64 (bytes_le_to_Z junk)). split; [| exact (WR 104 8 ltac:(lia) ltac:(lia) ltac:(lia))].
    apply CellBridge.cell_ro_cells_C8; [| lia | lia]. apply CellBridge.cell_ov.
    rewrite <- LJ, ZiInitCellU.le_roundtrip. rewrite LJ. exact RJ. }
  destruct RS as (rs & CRS).
  split; [| split; [| split; [| split]]].
  - unfold ZRepU.zsrep_hz.
    split; [apply HC8; [lia| lia| exact Z56]|]. split; [apply HC8; [lia| lia| exact Z64]|].
    split; [apply HC8; [lia| lia| exact Z72]|]. split; [apply HC8; [lia| lia| exact Z80]|].
    split; [apply HC8; [lia| lia| exact Z16]|]. split; [apply HC8; [lia| lia| exact Z40]|].
    split; [apply HC4; [lia| lia| exact DT]|]. split; [apply HC8; [lia| lia| exact Z96]|].
    split; [exists (FL_MSGA (zs_msg z')); split; [exact MSG| apply HC8; [lia| lia| exact Z48]]|].
    split.
    { exists (Z_to_bv 64 inp), (Z_to_bv 64 ai), (Z_to_bv 64 outp), (Z_to_bv 64 ao), rs.
      split; [apply HC8; [lia| lia| exact Z0]|]. split; [apply HC4; [lia| lia| exact Z8]|].
      split; [apply HC8; [lia| lia| exact Z24]|]. split; [apply HC4; [lia| lia| exact Z32]| exact CRS]. }
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [exact P0|]. split; [exact P8| exact PB].
  - apply HC8; [lia| lia| exact Z0].
  - apply HC4; [lia| lia| exact Z8].
  - apply HC8; [lia| lia| exact Z24].
  - apply HC4; [lia| lia| exact Z32].
Qed.

                                                                                                      
Lemma out_cells_of_stk : forall (m' : mem) outp out_cap (out : list Z),
  stk psegsUS m' outp (outp + out_cap) -> ExSmallIface.holds Segs6u.s6u_segs m' outp out ->
  0 <= Z.of_nat (length out) <= out_cap ->
  exists junk', rw_cells psegsUS m' outp [CB (length out) (to_bytes out);
                                        CB (Z.to_nat (out_cap - Z.of_nat (length out))) junk'].
Proof.
  intros m' outp out_cap out SK HO OL.
  destruct (stk_split psegsUS m' outp (outp + Z.of_nat (length out)) (outp + out_cap) SK ltac:(lia)) as [SK1 SK2].
  destruct (stk_carve psegsUS m' (outp + Z.of_nat (length out)) (outp + out_cap) (Z.to_nat (out_cap - Z.of_nat (length out)))
              SK2 ltac:(lia)) as (_ & junk' & JK).
  replace (outp + out_cap - Z.of_nat (Z.to_nat (out_cap - Z.of_nat (length out)))) with (outp + Z.of_nat (length out)) in JK
    by lia.
  exists junk'. apply ZiInflProofHkUEW.rw_CB_join; [| exact JK].
  pose proof SK1 as (K0 & K1 & K).
  split; [split|].
  - cbn [cells_wf cell_wf]. unfold to_bytes. rewrite length_map. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r.
    apply CellBridge.ov_bytes_at; [lia| unfold to_bytes; rewrite length_map; lia|].
    unfold to_bytes. rewrite length_map. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.ov_rdn. exact HO.
  - cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. exact (proj1 (K (outp + i) ltac:(lia))).
Qed.

Section ZiInflW.
  Context {rc : runConstT}.
                                                                                                                      
                                                                                                                   
                                                  
  Context {hi : ZiStmtHkU.hook_inst} {HKOK : HookGU.HkOk hi}.
  Variable den_err : word -> word.                                                                         
  #[local] Abbreviation zaH := (ZRepU.hk_za (ZiStmtHkU.hi_kind hi)).
  #[local] Abbreviation zfH := (ZRepU.hk_zf (ZiStmtHkU.hi_kind hi)).
  #[local] Abbreviation hdrH := (ZRepU.hk_hdr (ZiStmtHkU.hi_kind hi)).
  Let HDR_lo : 0 <= hdrH <= 32 := proj1 HookGU.hk_hdr_ok.
                                                               
  Let REQ1 : forall n, 0 <= n <= 2 ^ 23 -> ZiStmtHkU.hi_req hi n 1 = hdrH + n := HookGU.hk_req1.
                                                                              
  Let HX_sub : forall a, ZiStmtHkU.hi_X hi a -> HookU.hook_X a := HookGU.hk_x_sub.

                                                                                
  Lemma rcw_of_range : forall (LB1 LB2 : list block) SP A n k, rclient_range LB1 SP A n -> (forall b, In b LB1 -> In b LB2) ->
    0 <= k <= n -> ATOP <= SP -> rclient_write_ok LB2 (A, A + k).
  Proof.
    intros LB1 LB2 SP A n k [H|[H|(b & Hb & H1 & H2)]] HI Hk AT; unfold rclient_write_ok; cbn [fst snd].
    - left. lia.
    - right; left. destruct H as (H1 & H2 & H3 & _ & H5 & H6). repeat split; lia.
    - right; right. exists b. split; [apply HI; exact Hb| lia].
  Qed.

                                                                                                                   
                                                                     
  Lemma stk_chain : forall (LB' : list block) SP (X : Z -> Prop) (m0 m1 m3 m4 : mem) a n,
    wr_at psegsUS m0 a n -> (a + n <= AddrUS.img_lo \/ AddrUS.img_hi <= a) -> wmono psegsUS m0 m1 -> rpres LB' SP X m1 m3 ->
    wmono psegsUS m3 m4 -> (forall y, a <= y < a + n -> rclient_addr LB' SP y /\ ~ X y) -> stk psegsUS m4 a (a + n).
  Proof.
    intros LB' SP X m0 m1 m3 m4 a n (W0 & W1 & W) HO WM1 RP WM4 CL.
    split; [lia|]. split; [lia|]. intros y Hy.
    assert (Hy' : 0 <= y < 2 ^ 64) by lia.
    assert (Ho : y + 1 <= AddrUS.img_lo \/ AddrUS.img_hi <= y) by lia.
    pose proof (W (y - a) ltac:(lia)) as Wy. replace (a + (y - a)) with y in Wy by lia.
    pose proof (WM1 _ Wy) as Wy1. destruct (CL y Hy) as [CLy NXy]. destruct (RP y Hy' CLy NXy) as (E3 & W3).
    pose proof (WM4 _ (W3 Wy1)) as Wy4. split; [exact Wy4|].
    rewrite (wview_off m4 y Hy' Ho) in Wy4. unfold mrd. destruct (m4 (wa y)) as [bb|]; [exists bb; reflexivity| contradiction].
  Qed.
  

  Lemma stk_chain_rw : forall (LB' : list block) SP (X : Z -> Prop) (m0 m1 m3 m4 : mem) a n,
    wr_at psegsUS m0 a n -> wmono psegsUS m0 m1 -> StoreOk.mem_grows m0 m1 -> rpres LB' SP X m1 m3 ->
    wmono psegsUS m3 m4 -> StoreOk.mem_grows m3 m4 -> (forall y, a <= y < a + n -> rclient_addr LB' SP y /\ ~ X y) ->
    MemRel.mapped m0 a n -> stk psegsUS m4 a (a + n).
  Proof.
    intros LB' SP X m0 m1 m3 m4 a n (W0 & W1 & W) WM1 MG1 RP WM4 MG4 CL MP.
    split; [lia|]. split; [lia|]. intros y Hy.
    assert (Hy' : 0 <= y < 2 ^ 64) by lia.
    pose proof (W (y - a) ltac:(lia)) as Wy. replace (a + (y - a)) with y in Wy by lia.
    pose proof (WM1 _ Wy) as Wy1. destruct (CL y Hy) as [CLy NXy]. destruct (RP y Hy' CLy NXy) as (E3 & W3).
    pose proof (WM4 _ (W3 Wy1)) as Wy4. split; [exact Wy4|].
    assert (M0 : m0 (wa y) <> None) by (apply MP; rewrite wa_unsigned by lia; lia).
    assert (M3 : m3 (wa y) <> None) by (rewrite E3; exact (MG1 _ M0)).
    pose proof (MG4 _ M3) as M4.
    unfold mrd. destruct (m4 (wa y)) as [bb|]; [exists bb; reflexivity| contradiction].
  Qed.

  Section Case.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
              (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header).
    Hypothesis CBRK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st)) <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried.                                            
    Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
    Variables (sT : inflate_state) (S W : Z) (junk : list byte).                                                                                      
    Hypothesis PRE : zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist sT.
    Hypothesis RQ : ZiSeqR.rqp sT = ZiSeqR.rqp ist.                                                                   
    Hypothesis SAt : srep_inf_at_hz zaH zfH hdrH m (bmap (d_blocks d) LBL) HA pv z sT S W 0.
    Hypothesis CUR : zi_cursors m pv inp (zlength inb) outp out_cap.
    Hypothesis OUT : rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk].

    Definition wR0 : bvmap 5 word := mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

                                                                                                              
                                                                                
    Definition infl_JWQ (sz : Z) : Prop :=
      exists (regs' : bvmap 5 word) (m1 : mem) (nout : Z),
        0 <= nout <= out_cap
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.frame_mod m m1
             ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT)))
        /\ W = 0
        /\ OC.msteps psegsUS (@OP.mkst (OP.mkFP FR fc) wR0 (Z_to_bv 64 U_INFLATE) m (seg_rom psegsUS))
                           (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrUS.f_updatewindow + 0x6c))) m1 (seg_rom psegsUS))
        /\ getr regs' 13 = Z_to_bv 64 zaH /\ getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 11 = Z_to_bv 64 sz
        /\ getr regs' 12 = Z_to_bv 64 1 /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp - 320)
        /\ getr regs' 3 = gp /\ getr regs' 4 = tp
        /\ ICall6Any.TWFQ wR0 regs' (FlGen6u.IP pv S W) inp outp sT (mkZCall inb out_cap z) flush
             zaH zfH sz m1.

                                                                                                          
    Lemma infl_G_model : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      InflateCarDef.CAR ist -> InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false ->
      exists x items, sz = mul32 items 1 /\ 0 <= items < 2 ^ 32
        /\ InflateHead.inflate_hm ivar_16 (hooksD (ZiStmtHkU.hi_req hi) G0) ist (mkZCall inb out_cap z) flush hd
             (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
           = Prog.MRet (x, ZiInflHmWU.hk_after (ZiStmtHkU.hi_req hi) items 1 (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []))
        /\ InflateHmBridge.brel (fst x)
             (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z) flush))
        /\ InflateHmBridge.htie (fst x)           
             (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z) flush)).
    Proof.
      intros ans sz CARi ZC N4 ASK AEB.
      pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
      exact (ZiInflHmWU.hm_ask_grant (ZiStmtHkU.hi_req hi) G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
               (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans sz G ASK AEB).
    Qed.

                                                                                                    
    Lemma infl_W_tohook : forall (Q : machine_state -> Prop) (regs' : bvmap 5 word) (m1 : mem),
      OC.msteps psegsUS (@OP.mkst (OP.mkFP FR fc) wR0 (Z_to_bv 64 U_INFLATE) m (seg_rom psegsUS))
                      (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrUS.f_updatewindow + 0x6c))) m1 (seg_rom psegsUS)) ->
      getr regs' 13 = Z_to_bv 64 zaH ->
      (forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
         regs' = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 zaH)
                     x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ->
         evt psegsUS Q (MS (mkR (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                              (Z_to_bv 64 zaH) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                              x29 x30 x31)
                        FR (Z_to_bv 64 zaH) fc None m1 (seg_rom psegsUS))) ->
      evt psegsUS Q (MS wR0 FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegsUS)).
    Proof.
      intros Q regs' m1 MS1 E13 K.
      eapply evt_cut; [| intros ms' H'; exact H'].
      eapply (evt_of_msteps_mkR psegsUS (fun ms => evt psegsUS Q ms) wR0 FR _ _ fc m m1 (seg_rom psegsUS) regs');
        [unfold wR0; apply rfull_mkR| exact MS1|].
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
      subst regs'. assert (E : x13 = Z_to_bv 64 zaH) by exact E13. subst x13.
      apply (zw_jalr zaH ltac:(pose proof (@HookGU.hk_za_ok hi HKOK); lia) HookGU.hk_za_even). exact (K x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                             x29 x30 x31 eq_refl).
    Qed.

    Lemma sd_alloc_n_self : forall dd : DS, sd_alloc_n dd (d_alloc_n dd) = dd.
    Proof. intros []. reflexivity. Qed.

                                                                                                                             
    Lemma infl_W_hookpre : forall (m1 : mem) (nout : Z),
      0 <= nout <= out_cap ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame.frame_mod m m1
        ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT))) ->
      (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> 0 < pv -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> outp + out_cap <= ab ->
      munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m1 /\ wmono psegsUS m m1
      /\ hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) tp fc lo ab.
    Proof.
      intros m1 nout NO FM PVI PV0 PVR PVAB OPL OUTR OAB.
      pose proof OPL as (OP0 & OUI).
      pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                         & SCH & AN0 & AN1 & CFG & IDS).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL.
      assert (FMR : munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
                           ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m1
                    /\ wmono psegsUS m m1 /\ StoreOk.mem_grows m m1).
      { eapply ZiInflProofHkUEQW.infl_fm_R; try eassumption; unfold ZSTRM_SIZE' in PVAB; lia. }
      destruct FMR as (MU & WM & MG).
      assert (IMG : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m1 (sd_alloc_n d (d_alloc_n d)) /\ rw_cells psegsUS m1 RERRNO [C4 errv]
                    /\ rauxv_ok m1 ab /\ mem_inv psegsUS m1 /\ stk psegsUS m1 lo (bv_unsigned sp)).
      { eapply ZiInflProofHkUEQW.infl_image_R; eassumption. }
      destruct IMG as (AEF' & ERR' & AUX' & MI' & ST'). rewrite sd_alloc_n_self in AEF'.
      assert (HP' : RHEAP st (LB ++ LBL) m1).
      { eapply ZiInflProofHkUEQW.infl_heap_R; eassumption. }
      split; [exact MU|]. split; [exact WM|].
      unfold hook_preR. rewrite !unsigned_lit by (unfold H_updwinU.U_UW_RA_ZA; lia).
      split; [exact HP'|]. split; [exact AEF'|]. split; [exact ERR'|]. split; [exact AUX'|]. split; [exact MI'|].
      split; [exact (proj1 (stk_split psegsUS m1 lo (bv_unsigned sp - 320) (bv_unsigned sp) ST' ltac:(unfold HOOK_STACK_U in *; lia)))|].
      split; [exact ATL|]. split; [unfold HOOK_STACK_U; lia|]. split; [lia|]. split; [exact AB|].
      split; [lia|]. split; [exact TP|]. split; [unfold H_updwinU.U_UW_RA_ZA; reflexivity|]. split; [exact FRM|].
      split; [exact SCH|]. split; [exact AN0|]. split; [unfold ZI2_TICKS in AN1; lia| exact CFG].
    Qed.

                                                                                                                                        
    Lemma infl_W_twf3Q : forall (regs' : bvmap 5 word) (sz : Z) (m1 m3 : mem),
      ICall6Any.TWFQ wR0 regs' (FlGen6u.IP pv S W) inp outp sT (mkZCall inb out_cap z) flush
        zaH zfH sz m1 ->
      rpres (LB ++ LBL) (bv_unsigned sp - 320) (ZiStmtHkU.hi_X hi) m1 m3 -> stk psegsUS m3 lo (bv_unsigned sp - 320) ->
      (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      0 < outp /\ ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      (forall a, outp <= a < outp + out_cap -> ~ ZiStmtHkU.hi_X hi a) ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp)inp (zlength inb) ->
      ICall6Any.TWFQ wR0 regs' (FlGen6u.IP pv S W) inp outp sT (mkZCall inb out_cap z) flush
        zaH zfH sz m3.
    Proof.
      intros regs' sz m1 m3 TW RP ST3 PVI PVR OPL OUTR ONX INI INR.
      pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & ATL & LOSP & SPAB & AB & _).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      destruct IV as (_ & (S0 & SI) & S47 & _).
      unfold IS_SIZE, ISLayout.isl_SIZE in SI, S47, ES, ENS.
      pose proof OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVR.
      assert (NX : forall a, (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) -> ~ (ZiStmtHkU.hi_X hi) a).
      { intros a Ha HX. apply HX_sub in HX; unfold HookU.hook_X, PAEF_BLOCK in HX. lia. }
      assert (LIB : forall b, In b LB -> In b (LB ++ LBL)) by (intros b Hb; apply in_or_app; left; exact Hb).
      assert (REF : forall b, In b (LB ++ LBL) -> In b (LB ++ LBL)) by (intros b Hb; exact Hb).
      apply (ICall6Any.twf_localQ wR0 regs' _ inp outp sT _ flush _ _ sz m1 m3); [| | exact TW].
      - change (bv_unsigned (PropExec.getr wR0 2)) with (bv_unsigned sp).
        cbn [FlGen6u.ip_p FlGen6u.ip_strm zc_avail_out zc_input].
        intros a Ha. pose proof (bv_unsigned_in_range 64 a) as Ra. change (bv_modulus 64) with (2 ^ 64) in Ra.
        rewrite <- (Z_to_bv_bv_unsigned a). change (Z_to_bv 64 (bv_unsigned a)) with (wa (bv_unsigned a)).
        assert (CL : rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) (bv_unsigned a)).
        { destruct Ha as [H|[H|[H|[H|H]]]].
          - left. unfold FL_ZWD in H. lia.
          - right; right. exists blkS. split; [apply in_or_app; right; exact INS| unfold FL_ISTATE_N in H; lia].
          - eapply rcl_widen; [eapply rclient_range_addr; [exact PVR| lia]| exact REF| lia].
          - eapply rcl_widen; [eapply rclient_range_addr; [exact OUTR| exact H]| exact REF| lia].
          - eapply rcl_widen; [eapply rclient_range_addr; [exact INR| cbn [zc_input] in H; unfold ZIface.zlength, Prelim.zlength in *; lia]| exact REF| lia]. }
        assert (NXa : ~ (ZiStmtHkU.hi_X hi) (bv_unsigned a)).
        {  
          destruct Ha as [H|[H|[H|[H|H]]]]; [apply NX| apply NX| apply NX| apply ONX| apply NX];
            unfold FL_ZWD, FL_ISTATE_N in H; cbn [zc_input zc_avail_out] in H; unfold ZIface.zlength, Prelim.zlength in *; lia. }
        exact (proj1 (RP (bv_unsigned a) Ra CL NXa)).
      - change (bv_unsigned (PropExec.getr wR0 2)) with (bv_unsigned sp).
        intros a Ha. pose proof (bv_unsigned_in_range 64 a) as Ra. change (bv_modulus 64) with (2 ^ 64) in Ra.
        unfold FL_FRA, FL_ZWD in Ha.
        destruct ST3 as (_ & _ & STW). destruct (STW (bv_unsigned a) ltac:(lia)) as (WV & _).
        rewrite U2Kit.wview_above in WV by lia. unfold wa in WV. rewrite Z_to_bv_bv_unsigned in WV. exact WV.
    Qed.

                                                                                                                      
                                                                                             
    Lemma infl_W_rod3 : forall (m1 m3 : mem) (nout : Z),
      munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m1 ->
      rpres (LB ++ LBL) (bv_unsigned sp - 320) (ZiStmtHkU.hi_X hi) m1 m3 -> mem_inv psegsUS m3 -> ArmStmtSU.prelro_cells0 m ->
      (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> 0 < pv -> 0 <= nout ->
      0 < outp /\ ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) -> nout <= out_cap ->
      InflRod6.rod6_clear m3.
    Proof.
      intros m1 m3 nout MU RP MI3 URO PVI PV0 N0 (OP0 & OUI) NO.
      destruct (ZiInflProofHkUEQW.out_place_apart m outp out_cap OUI) as (OA_RO & _). clear OUI.
      pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & ATL & LOSP & _). unfold ZI_STACK_U in LOSP.
      pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (_ & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _). unfold IS_SIZE, ISLayout.isl_SIZE in SI.
      unfold ZSTRM_SIZE' in PVI.
      apply ZiInflLiftU.du_rod6; [exact MI3|].
      intros a Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_HI in Ha.
      assert (Ra : 0 <= a < 2 ^ 64) by lia.
      assert (CL : rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) a).
      { right; left. split; [lia|]. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia. }
      assert (NXa : ~ (ZiStmtHkU.hi_X hi) a) by (let HXs := fresh "HXs" in intro HXs; apply HX_sub in HXs; revert HXs; unfold HookU.hook_X, PAEF_BLOCK; lia).
      unfold SymEx2Expr.zw. change (Z_to_bv 64 a) with (wa a).
      rewrite (proj1 (RP a Ra CL NXa)). rewrite MU.
      - exact (URO a Ha).
      - rewrite wa_unsigned by lia. destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app outside]; [repeat split; lia|].
        destruct (IWP W0) as (_ & _ & (WP0 & WI) & _). repeat split; lia.
    Qed.

    Lemma infl_W_padmapQ : forall (m1 m3 : mem) (nout : Z),
      munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m1 ->
      rpres (LB ++ LBL) (bv_unsigned sp - 320) (ZiStmtHkU.hi_X hi) m1 m3 ->
      0 <= nout <= out_cap ->
      ExSmallIface.all_apart ((bv_unsigned sp - FlGen6u.FL_FRA, FlGen6u.FL_FRA) :: (pv, 112) :: (outp, out_cap)
                              :: (inp - 4, zlength inb + 4) :: FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT)) ->
      InflPadPlace.pad_place psegsUS m inp ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) inp (zlength inb) -> (bv_unsigned sp <= inp -> bv_unsigned sp + 4 <= inp) ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      (forall b, In b (LB ++ LBL) -> MemRel.mapped m3 (blk_addr b - 4) 4) ->
      MemRel.mapped m3 (inp - InflInvC.IPAD) InflInvC.IPAD.
    Proof using HDR_lo HX_sub PRE SAt den_err.
      intros m1 m3 nout MU RP NO APX PAD INR HS INI HDR x Hx.
      pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & ATL & LOSP & SPAB & AB & _).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (_ & (S0 & SI) & S47 & _ & IWP & _). unfold IS_SIZE, ISLayout.isl_SIZE in SI.
      assert (NB : 0 <= zlength inb) by (unfold zlength; lia).
      pose proof (bv_unsigned_in_range 64 x) as Rx. change (bv_modulus 64) with (2 ^ 64) in Rx.

      assert (AP5 : ExSmallIface.apart (bv_unsigned sp - FlGen6u.FL_FRA) FlGen6u.FL_FRA (inp - 4) (zlength inb + 4)
                    /\ ExSmallIface.apart pv 112 (inp - 4) (zlength inb + 4)
                    /\ ExSmallIface.apart outp out_cap (inp - 4) (zlength inb + 4)
                    /\ ExSmallIface.apart (inp - 4) (zlength inb + 4) S 7176
                    /\ (W <> 0 -> ExSmallIface.apart (inp - 4) (zlength inb + 4) W (2 ^ is_wbits sT))).
      { revert APX. unfold FlGen6u.iblocks, FlGen6u.FL_ISTATE_N. cbn [FlGen6u.ip_p FlGen6u.ip_w].
        destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [ExSmallIface.all_apart ExSmallIface.apart_from_all app]; intros APX;
          first [solve [clear - APX W0; repeat split; tauto]| (repeat split; tauto)]. }
      destruct AP5 as (AF & AZ & AO & AS & AW). unfold ExSmallIface.apart, FlGen6u.FL_FRA in AF, AZ, AO, AS.

      assert (KEEP : rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) (bv_unsigned x) -> m3 x <> None).
      { intros CL.
        assert (NXa : ~ (ZiStmtHkU.hi_X hi) (bv_unsigned x))
          by (let HXs := fresh "HXs" in intro HXs; apply HX_sub in HXs; revert HXs; unfold HookU.hook_X, PAEF_BLOCK; lia).
        rewrite <- (Z_to_bv_bv_unsigned x). change (Z_to_bv 64 (bv_unsigned x)) with (wa (bv_unsigned x)).
        rewrite (proj1 (RP (bv_unsigned x) Rx CL NXa)). rewrite MU.
        - destruct PAD as (pd & (PL & _) & (_ & _ & PM)).
          assert (Li : (Z.to_nat (bv_unsigned x - (inp - 4)) < length (to_bytes pd))%nat)
            by (unfold to_bytes; rewrite length_map, PL; lia).
          pose proof (PM _ Li) as Pi.
          replace (inp - 4 + Z.of_nat (Z.to_nat (bv_unsigned x - (inp - 4)))) with (bv_unsigned x) in Pi by lia.
          rewrite (ref_mrd_overlay m (wa (bv_unsigned x))) in Pi by (rewrite wa_unsigned by lia; lia).
          rewrite Pi. intros E. apply nth_error_None in E. lia.
        - rewrite wa_unsigned by lia. destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app outside]; [repeat split; lia|].
          destruct (IWP W0) as (_ & WL & _). rewrite WL. specialize (AW W0). unfold ExSmallIface.apart in AW.
           
          repeat split; first [ solve [clear - Hx AF NB; lia] | solve [clear - Hx AZ NB; lia] | solve [clear - Hx AO NB NO; lia]
                              | solve [clear - Hx AS NB; lia] | solve [clear - Hx AW NB; lia]
                              | solve [clear - Hx AF AZ AO AS AW HS NB NO; lia] | lia ]. }
      destruct INR as [Hst|[(R1 & R2 & _)|(b & Hb & B0 & B1)]].
      -
        specialize (HS Hst). apply KEEP. left. lia.
      -
        exfalso. lia.
      - destruct (Z_lt_le_dec (bv_unsigned x) (blk_addr b)) as [HH|HH].
        +
          apply (HDR b Hb x). lia.
        +
          apply KEEP. right; right. exists b. split; [exact Hb| lia].
    Qed.

    Lemma grant_apart_inpQ : forall (pst3 : PState) (m3 : mem) q (A sz : Z),
      @RHeapHdr4.rheap_hdr4_stmt rc -> RHEAP pst3 ((q, A, sz) :: LB ++ LBL) m3 -> 1 <= sz ->
      (forall R k, rclient_range (LB ++ LBL) (bv_unsigned sp) R k -> 0 <= k -> A + sz <= R \/ R + k <= A) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) inp (zlength inb) -> (bv_unsigned sp <= inp -> bv_unsigned sp + 4 <= inp) ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      A + sz <= inp - 4 \/ inp - 4 + (zlength inb + 4) <= A.
    Proof.
      intros pst3 m3 q A sz LAW HP3 SZ1 FRA INR HS INI.
      pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & ATL & LOSP & SPAB & AB & _).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      assert (NB : 0 <= zlength inb) by (unfold zlength; lia).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, sz) HP3 (or_introl eq_refl)) as (RA1 & _ & RA3 & RA4 & _).
      cbn [blk_addr blk_size fst snd] in RA1, RA3, RA4.
      destruct INR as [Hst|[(R1 & R2 & _)|(b & Hb & B0 & B1)]].
      - specialize (HS Hst). left. lia.
      - exfalso. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (_ & _ & B3 & _).
        assert (RB : rclient_range (LB ++ LBL) (bv_unsigned sp) (blk_addr b) (blk_size b)).
        { right; right. exists b. split; [exact Hb| lia]. }
        destruct (FRA _ _ RB B3) as [F|F]; [| right; lia].
        assert (NE : (q, A, sz) <> b).
        { intros E. subst b. cbn [blk_addr blk_size fst snd] in F. lia. }
        destruct (proj1 (LAW pst3 _ m3 b HP3 (or_intror Hb)) (q, A, sz) (or_introl eq_refl) NE)
          as [H|H]; cbn [blk_addr blk_size fst snd] in H; [left; lia| lia].
    Qed.

                                                                                                                   
                                                                                                                    
                                                       
    Lemma infl_G_P : forall (m1 m3 m4 : mem) (pst3 : PState) (q : bptr) (A items : Z) (g4 : Z -> Z) (ist' : inflate_state)
        (zr : ZRet) (hd' : GzHeader.gz_header) (n' : Z) (sJ : inflate_state),
      sJ = fst (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush)) ->
      InflateCarDef.CAR ist -> InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush) = Some items ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> W = 0 -> 0 <= items <= 2 ^ 23 ->
      wmono psegsUS m m1 -> StoreOk.mem_grows m m1 ->
      rpres (LB ++ LBL) (bv_unsigned sp - 320) (ZiStmtHkU.hi_X hi) m1 m3 -> wmono psegsUS m3 m4 -> StoreOk.mem_grows m3 m4 ->
      RHEAP pst3 ((q, A, (ZiStmtHkU.hi_req hi) items 1) :: LB ++ LBL) m3 -> wr_at psegsUS m3 (A + hdrH) items ->
      FL_IREP m4 (IP pv S (A + hdrH)) sJ ->
      izs_cells FL_MSGA m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                (out_cap - zlength (zr_output zr)) (zr_strm zr) S zaH zfH ->
      MemRel.cell Segs6u.s6u_segs m4 (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      ExSmallIface.holds Segs6u.s6u_segs m4 outp (zr_output zr) ->
      0 <= zlength (zr_output zr) <= out_cap -> -4 <= zr_consumed zr <= zlength inb ->
      ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 -> Forall (fun b => 0 <= b < 256) (zr_output zr) ->
      (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv 112 ->
      ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) -> rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      (forall a, outp <= a < outp + out_cap -> ~ ZiStmtHkU.hi_X hi a) ->
      0 <= out_cap ->
      [] = @nil N
      /\ Permutation (map fst [(Z.to_N (d_alloc_n d), (q, (ZiStmtHkU.hi_req hi) items 1))] ++ inf_blks ist) (inf_blks ist')
      /\ ZiRepU.srep_inf_h (ZiStmtHkU.hi_kind hi) m4 (bmap (d_blocks (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q, (ZiStmtHkU.hi_req hi) items 1)) :: d_blocks d)) n'))
                           ([(q, A, (ZiStmtHkU.hi_req hi) items 1)] ++ LBL)) HA pv (zr_strm zr) ist'
      /\ zi_cursors m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                    (out_cap - zlength (zr_output zr))
      /\ (exists junk', rw_cells psegsUS m4 outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
      /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
      /\ (0 <> 0 -> True)
      /\ Forall (fun b => 0 <= b < 256) (zr_output zr).
    Proof.
      intros m1 m3 m4 pst3 q A items g4 ist' zr hd' n' sJ ESJ CARi ZC N4 ASKJ SQJ RQJ W0 IB WM1 MG1 RP3 WM4 MG4 HP3 WRW3 IR4 IZ4
             DT4 HO4 OL CR MSG Q1 Q2 Q3 Q4 FB PVI PVR OUI OUTR ONX OC0.
      pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & ATL & LOSP & _ & _ & _ & _ & _ & _ & _ & AN0 & _ & _ & IDS).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL. pose proof (@ATOP_hi rc) as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, (ZiStmtHkU.hi_req hi) items 1) HP3 (or_introl eq_refl))
        as (RA1 & RA2 & RA3 & RA4 & RA5).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. pose proof (REQ1 items ltac:(lia)) as RQ1. rewrite RQ1 in RA3, RA4, RA5. clear RQ1.
                                                                                                                            
      clear RA2.
      pose proof SAt as (ZS0 & GA0 & _ & _ & _ & RGT & BLK & (WRS & _ & WRP) & (APS & _) & IVT).
      destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      unfold IS_SIZE, ISLayout.isl_SIZE in ES, ENS.
                                                                                                                   
      pose proof IVT as (_ & V2 & V3 & V4 & _).
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by exact N4.
      assert (H0T : is_head sT = 0).
      { unfold ZRepU.gzh_addr in GA0. destruct (is_head sT =? 0) eqn:E; [apply Z.eqb_eq in E; exact E| lia]. }
      pose proof (ZiInflCarU.CAR_SEQ ist sT CARi SQ RGT) as CART.
      assert (CARJ : InflateCarDef.CAR sJ)
        by (rewrite ESJ; exact (InflateCarInflate.car_p ivar_16 eq_refl (Some (Z.to_N (d_alloc_n d), g4)) sT
                                  (mkZCall inb out_cap z) flush CART ZC N4')).
      assert (H0J : is_head sJ = 0)
        by (rewrite ESJ; exact (ZiInflHmU.head0_p ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush H0T)).
      assert (IBJ : is_self_blk sJ = is_self_blk sT /\ is_window_blk sJ = Some (Z.to_N (d_alloc_n d))
                    /\ items = mul32 (arr_len (is_window sJ)) 1)
        by (rewrite ESJ; exact (inflate_p_ask_ibw ivar_16 (Z.to_N (d_alloc_n d)) g4 sT (mkZCall inb out_cap z) flush items ASKJ)).
      destruct IBJ as (SBJ & WBJ & LNJ).
      pose proof IR4 as ((SCJ & L1J & L2J & L3J & WCJ & _ & WLJ) & _ & _).
      cbn [FlGen6u.ip_p FlGen6u.ip_strm FlGen6u.ip_w] in SCJ, WCJ, WLJ.
      assert (HWA : A + hdrH <> 0) by (idtac; lia).
      assert (LN : arr_len (is_window sJ) = items).
      { pose proof (WLJ HWA) as E. pose proof CARJ as (_ & _ & W15 & _).
        assert (LB0 : 0 <= arr_len (is_window sJ) < 2 ^ 32).
        { rewrite E. destruct (Z_lt_le_dec (is_wbits sJ) 0) as [Hn|Hn]; [rewrite (Z.pow_neg_r 2 _ Hn); lia|].
          split; [apply Z.pow_nonneg; lia|]. apply Z.le_lt_trans with (2 ^ 15); [apply Z.pow_le_mono_r; lia| lia]. }
        rewrite LNJ. unfold mul32. rewrite Z.mul_1_r. symmetry. apply wrap32_id. exact LB0. }
      assert (BNEW : Z.to_N (d_alloc_n d) <> is_self_blk sT).
      { intros E. pose proof IDS as (IDF & _). pose proof (bmap_key _ _ _ _ LBS) as K. rewrite <- E in K.
        apply in_map_iff in K. destruct K as (x0 & Ex0 & Hx0). rewrite Forall_forall in IDF.
        pose proof (IDF x0 Hx0) as L0. cbv beta in L0. rewrite Ex0, Z2N.id in L0 by lia. lia. }
      assert (LIB : forall b0, In b0 LB -> In b0 (LB ++ LBL)) by (intros b0 Hb0; apply in_or_app; left; exact Hb0).
      assert (CLR : forall a0 n0, rclient_range (LB ++ LBL) (bv_unsigned sp) a0 n0 ->
                      (a0 + n0 <= AddrUS.img_lo \/ AddrUS.img_hi <= a0) ->
                      forall y, a0 <= y < a0 + n0 -> rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) y /\ ~ (ZiStmtHkU.hi_X hi) y).
      { intros a0 n0 HRa HO y Hy. split.
        - eapply rcl_widen; [exact (RMalloc_iface.rclient_range_addr _ _ _ _ _ HRa Hy)| auto| lia].
        -                                                                                               
          let HXs := fresh "HXs" in intro HXs; apply HX_sub in HXs; revert HXs; unfold HookU.hook_X, PAEF_BLOCK.
          first [solve [clear - HO Hy; lia]| lia]. }
                                                                                          
      assert (SKP : stk psegsUS m4 pv (pv + 112)).
      { eapply stk_chain; [exact WRP| exact PVI| exact WM1| exact RP3| exact WM4|].
        exact (CLR pv 112 PVR PVI). }
      assert (RS : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
        by (right; right; exists blkS; split; [apply in_or_app; right; exact INS| lia]).
      assert (SO : S + 7176 <= AddrUS.img_lo \/ AddrUS.img_hi <= S) by (unfold IS_SIZE, ISLayout.isl_SIZE in V2; lia).
      assert (SKS : stk psegsUS m4 S (S + 7176)).
      { eapply stk_chain; [exact WRS| exact SO| exact WM1| exact RP3| exact WM4|]. exact (CLR S 7176 RS SO). }
      assert (WRO : wr_at psegsUS m outp out_cap).
      { pose proof OUT as [_ WO]. cbn [cells_size csize Nat.add] in WO. rewrite Nat.add_0_r, Z2Nat.id in WO by lia.
        exact WO. }
      assert (SKO : stk psegsUS m4 outp (outp + out_cap)).
      { destruct OUI as [OUI|(_ & MAPO)].
        - eapply stk_chain; [exact WRO| exact OUI| exact WM1| exact RP3| exact WM4|]. exact (CLR outp out_cap OUTR OUI).
        -  
          eapply stk_chain_rw; [exact WRO| exact WM1| exact MG1| exact RP3| exact WM4| exact MG4| | exact MAPO].
          intros y Hy. split; [| exact (ONX y Hy)].
          eapply rcl_widen; [exact (RMalloc_iface.rclient_range_addr _ _ _ _ _ OUTR Hy)| auto| lia]. }
      pose proof ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & PB).
      destruct (zsrep_of_stk _ _ m4 pv S (zr_strm zr) _ _ _ _ SKP P0 P8 PB IZ4 DT4 MSG Q1 Q2 Q3 Q4) as [ZSJ CUJ].
      assert (WRW : wr_at psegsUS m4 (A + hdrH) items) by exact (wr_at_transport psegsUS m3 m4 _ _ WRW3 WM4).
      assert (FRA : forall R k, rclient_range (LB ++ LBL) (bv_unsigned sp) R k -> 0 <= k ->
                      A + (hdrH + items) <= R \/ R + k <= A).
      {                                                                                                          
        intros R k HRk Hk.
        pose proof (fresh_apart pst3 (LB ++ LBL) m3 q A ((ZiStmtHkU.hi_req hi) items 1) (bv_unsigned sp) R k HP3 HRk Hk
                      ltac:(first [solve [clear - ATL LOSP AL; lia]| lia])) as FX.
        rewrite (REQ1 items ltac:(first [solve [clear - IB; lia]| lia])) in FX. exact FX. }
      assert (OL' : 0 <= Z.of_nat (length (zr_output zr)) <= out_cap) by (unfold Prelim.zlength in OL; exact OL).
      split; [reflexivity|].
      split.
      {                                                              
        assert (WBT : is_window_blk sT = None) by (apply (proj1 V4); exact W0).
        pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        pose proof SQJ as SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQJ0.
        destruct SQJ0 as (ECJ & _). injection ECJ as _ _ _ _ _ _ _ _ _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
        assert (E1 : is_window_blk ist = None) by (clear - EWB0 WBT; congruence).
        assert (E2 : is_window_blk ist' = Some (Z.to_N (d_alloc_n d))) by (clear - EWBq WBJ; congruence).
        assert (E3 : is_self_blk ist' = is_self_blk ist) by (clear - ESBq SBJ ESB0; congruence).
        unfold inf_blks. rewrite E1, E2, E3. cbn [map fst app oblk]. apply perm_swap. }
      split.
      {                                                                                                   
        unfold ZiRepU.srep_inf_h, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x_hz.
        exists sJ. split; [exact (conj SQJ RQJ)|]. exists S, (A + hdrH), 0.
        replace (d_blocks (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q, (ZiStmtHkU.hi_req hi) items 1)) :: d_blocks d)) n'))
          with ((Z.to_N (d_alloc_n d), (q, (ZiStmtHkU.hi_req hi) items 1)) :: d_blocks d) by reflexivity.
        change ([(q, A, (ZiStmtHkU.hi_req hi) items 1)] ++ LBL) with ((q, A, (ZiStmtHkU.hi_req hi) items 1) :: LBL).
        unfold ZiRepU.srep_inf_at_hz.
        split; [exact ZSJ|].
        split; [unfold ZRepU.gzh_addr; rewrite H0J; reflexivity|].
        split; [rewrite (iset_head0 _ H0J); exact SCJ|].
        split; [split; [exact L1J| split; [exact L2J| exact L3J]]|].
        split; [exact WCJ|].
        split; [exact (ZiInflCarU.isk_ranges_of_car _ CARJ)|].
        split.
        { unfold ZiRepU.isk_blocks_hz. rewrite SBJ, WBJ, LN. split.
          - exists blkS. cbn [bmap]. rewrite (proj2 (N.eqb_neq _ _) BNEW). split; [exact LBS|].
                                                                                                             
            unfold IS_SIZE, ISLayout.isl_SIZE. first [solve [clear - ES ENS HDR_lo; lia]| lia].
          - cbn [ZRepU.ogrant_at_hz]. exists (q, A, (ZiStmtHkU.hi_req hi) items 1). cbn [bmap]. rewrite N.eqb_refl.
            split; [reflexivity|]. cbn [blk_addr blk_size fst snd]. rewrite (REQ1 items ltac:(lia)). lia. }
        split.
        { unfold ZiRepU.isk_wr, IS_SIZE, ISLayout.isl_SIZE. rewrite LN.
          split; [exact (stk_wr _ _ _ SKS ltac:(lia))|].
          split; [intros _; exact WRW| exact (stk_wr _ _ _ SKP ltac:(lia))]. }
        split.
        { unfold ZiRepU.isk_apart. rewrite LN. split; [exact APS|]. intros _.
          pose proof (FRA pv 112 PVR ltac:(lia)) as F1.
          pose proof (FRA S 7176 RS ltac:(lia)) as F2.
                                                                    
          unfold IS_SIZE, ISLayout.isl_SIZE. split; first [clear - F1 F2 HDR_lo; lia | lia]. }
        apply isk_inv_new; [exact CARJ| exact (proj1 IVT)| exact V2| exact V3| rewrite WBJ; discriminate| exact HWA| |].
                                                                                                               
        - rewrite LN. first [solve [clear - RA1 RA3 RA5 HDR_lo; lia]| lia].
        - rewrite LN. idtac. first [solve [clear - RA4 AH HDR_lo; lia]| lia]. }
      split; [exact CUJ|].
      split.
      { destruct (out_cells_of_stk m4 outp out_cap (zr_output zr) SKO HO4 OL') as (junk' & OC). exists junk'. exact OC. }
      split; [exact CR|].
      split; [exact (proj2 OL)|].
      split; [intros NE; exfalso; exact (NE eq_refl)| exact FB].
    Qed.

                                                                                           
     
    Local Ltac oa_cell H := let O := fresh "OAx" in pose proof H as O; unfold ZiInflProofHkUEW.hideP in O;
      destruct O as (_ & OAa & OAb & _ & _); clear - OAa OAb; lia.

    Lemma infl_G_coreQ : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      @RHeapHdr4.rheap_hdr4_stmt rc ->
      InflCallC.postc_stmt -> (HookGUE.zalloc_hook_granted_gE hi) ->
      InflateCarDef.CAR ist -> InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false ->
      infl_JWQ sz ->
                                                                                   
      ExSmallIface.all_apart ((bv_unsigned sp - FlGen6u.FL_FRA, FlGen6u.FL_FRA) :: (pv, 112) :: (outp, out_cap)
                              :: (inp - 4, zlength inb + 4) :: FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT)) ->
      ArmStmtSU.prelro_cells0 m ->
                                              
      (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> 0 < pv -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp)inp (zlength inb) ->
      (bv_unsigned sp <= inp -> bv_unsigned sp + 4 <= inp) ->
      InflPadPlace.pad_place psegsUS m inp ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      (forall a, outp <= a < outp + out_cap -> ~ ZiStmtHkU.hi_X hi a) ->
      outp + out_cap <= ab ->

      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                             (mkZCall inb out_cap z) flush)) in
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      ZiInflProofHkUEW.infl_goal (hi := hi) den_err d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd.
    Proof.
      intros ans sz LAW POSTC ZAG CARi ZC N4 ASK AEB JW APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR HS PAD ODJ ONX OAB MR.
      change (ZiInflProofHkUEW.hideP (bv_unsigned sp <= inp -> bv_unsigned sp + 4 <= inp)) in HS.
      destruct (infl_G_model ans sz CARi ZC N4 ASK AEB) as (x & items & Esz & IR32 & RUN & BR & HT).
      assert (EIT : sz = items) by (rewrite Esz; unfold mul32; rewrite Z.mul_1_r; apply wrap32_id; exact IR32).
      clear Esz. subst sz.
      unfold ZiInflProofHkUEW.infl_goal, zliftD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog. apply implM_getD'. cbv beta.
      rewrite RUN. cbv beta iota. unfold ZiInflHmWU.hk_after. rewrite AEB.
      cbn [zg_log zg_tick zg_sched32 zg_cfg rev app replayD].
      apply implM_prefix'.
      destruct JW as (regs' & m1 & nout & NO & FM & W0 & MS1 & R13 & R10 & R11 & R12 & R2 & R3 & R4 & TW).
      change (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6) FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegsUS))
        with (MS wR0 FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegsUS)).
      eapply (infl_W_tohook _ regs' m1 MS1 R13).
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
      apply evt_done.
      assert (E11 : x11 = Z_to_bv 64 items) by (rewrite ER in R11; exact R11).
      assert (E12 : x12 = Z_to_bv 64 1) by (rewrite ER in R12; exact R12).
      assert (E2 : x2 = Z_to_bv 64 (bv_unsigned sp - 320)) by (rewrite ER in R2; exact R2).
      assert (E4 : x4 = tp) by (rewrite ER in R4; exact R4).
      assert (E3 : x3 = gp) by (rewrite ER in R3; exact R3).
      subst x11 x12 x2 x4 x3.
                                                       
      assert (IB : 0 <= items <= 2 ^ 23).
      { pose proof TW as TW'. destruct TW' as (M0x & (spx & sx & cx & rx & pdx & T) & _). cbv zeta in T.
        destruct T as (_ & _ & _ & _ & _ & HX & _ & Esx & W8x & _).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflCtx6.LX in HX. cbn [w_s w_c w_r] in HX.
        destruct HX as (_ & (HwX & _) & _).
        rewrite Esx. split; [apply Z.pow_nonneg; lia| apply Z.pow_le_mono_r; [lia| destruct HwX; lia]]. }
      assert (IB1 : 1 <= items).
      { pose proof TW as TW'. destruct TW' as (M0x & (spx & sx & cx & rx & pdx & T) & _). cbv zeta in T.
        destruct T as (_ & _ & _ & _ & _ & HX & _ & Esx & W8x & _).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflCtx6.LX in HX. cbn [w_s w_c w_r] in HX.
        destruct HX as (_ & (HwX & _) & _).
        rewrite Esx. pose proof (Z.pow_pos_nonneg 2 (is_wbits sx) ltac:(lia) ltac:(destruct HwX; lia)). lia. }
      destruct (infl_W_hookpre m1 nout NO FM PVI PV0 PVR PVAB OPL OUTR OAB) as (MU1 & WM1 & HPRE).
                                           
      apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := items) (size := 1);
          [exact HPRE| lia| lia| idtac; lia| exact AEB| exact CBRK]. }
      cbv beta. intros r pst3 ms3 HR. destruct r as [q|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & A
                  & E4 & CB3 & FRM3 & HP3 & SO3 & HDR3 & (body & BODY) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4.
      apply evt_done. apply implM_modify_seq. cbn [replayD]. apply implMD_ret. cbv beta.
                                                                                                     
      set (RH := mkR (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) gp tp t0' t1' t2' x8 x9
                     (Z_to_bv 64 (A + hdrH)) a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                     t3' t4' t5' t6').
      edestruct (@ICall6BAny.inflate_fl_inbQ (OP.mkFP FR' fc') wR0 regs' RH m3 (FlGen6u.IP pv S W) sT (mkZCall inb out_cap z) flush
                   (bv_unsigned sp) (bv_unsigned ra) inp outp ATOP zaH zfH (A + hdrH)
                   items (Z.to_N (d_alloc_n d))) as (regs4 & m4 & nout4 & g4 & INB).
      14: {
        cbv zeta in INB.
        destruct INB as (Eg & MS4 & NO4 & FM4 & E10 & E2' & E1' & RK4 & (EN4 & CR4 & IR4 & IZ4 & HO4 & DT4)).
        destruct CR4 as (CR4a & CR4b). pose proof (conj (Z.le_trans (-4) 0 _ ltac:(lia) CR4a) CR4b) as CR4. clear CR4a CR4b.
        assert (EPC : ret_pc (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) = Z_to_bv 64 FL_A_ZB)
          by (rewrite ret_pc_even by (unfold H_updwinU.U_UW_RA_ZA; first [reflexivity | lia]); reflexivity).
        rewrite EPC. fold RH.
        eapply evt_cut; [| intros ms' H'; exact H'].
        eapply (evt_of_msteps_mkR psegsUS _ RH FR' _ _ fc' m3 m4 (seg_rom psegsUS) regs4); [unfold RH; apply rfull_mkR| exact MS4|].
        intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 EY.
        apply evt_done. cbv beta. cbn [fst snd]. apply implM_modify_ret'. apply evt_done. cbv beta.
                                                                                                                        
        assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
        assert (AQ : InflateIeqHarness.AQ (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) (Some (Z.to_N (d_alloc_n d), g4)))
          by (cbn; reflexivity).
        destruct (InflateIeq16.SEQ_INFL16G _ _ ist sT (mkZCall inb out_cap z) flush AQ CARi ZC N4' SQ) as (EASK & (ZEQ & SQR) & EDT).
        set (pJ := HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush) in *.
        set (pM := HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z) flush) in *.
        destruct x as [[ist' zr] hd']. cbn [fst snd] in BR |- *.
        pose proof BR as (_ & _ & _ & BR4). cbn [snd] in BR4.
        assert (EZ : snd (fst pJ) = zr).
        { rewrite (ZiInflHmU.zret_eq (snd (fst pM)) (snd (fst pJ)) ZEQ EDT). symmetry. exact BR4. }
        assert (H0M : is_head (fst (fst pM)) = 0).                           
        { apply ZiInflHmU.head0_p.
          assert (H0T : is_head sT = 0).
          { pose proof SAt as (_ & GA0 & _). unfold ZRepU.gzh_addr in GA0.
            destruct (is_head sT =? 0) eqn:E; [apply Z.eqb_eq in E; exact E| lia]. }
          rewrite <- H0T. destruct SQ as (ECh & _). unfold InflateIeq.icoreq in ECh. congruence. }
        pose proof (ZiInflHmU.brel_SEQ (ist', zr) (fst pM) (fst (fst pJ)) BR (HT H0M) SQR) as SQJ. cbn [fst] in SQJ.
        rewrite EZ in E10, EN4, CR4, IZ4, HO4, DT4.
                                                                                
        assert (KP : forall r, In r FL_KEEP ->
                  PropExec.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25
                                     y26 y27 y28 y29 y30 y31) r = PropExec.getr wR0 r)
          by (intros r Hr; rewrite <- EY; exact (RK4 r Hr)).
        assert (Y1 : y1 = ra) by (rewrite EY in E1'; rewrite Z_to_bv_bv_unsigned in E1'; exact E1').
        assert (Y2 : y2 = sp) by (rewrite EY in E2'; rewrite Z_to_bv_bv_unsigned in E2'; exact E2').
        assert (Y10 : y10 = Z_to_bv 64 (zr_rc zr)) by (rewrite EY in E10; exact E10).
        assert (Y3 : y3 = gp) by exact (KP 3%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y4 : y4 = tp) by exact (KP 4%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y8 : y8 = s0) by exact (KP 8%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y9 : y9 = s1) by exact (KP 9%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y18 : y18 = s2) by exact (KP 18%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y19 : y19 = s3) by exact (KP 19%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y20 : y20 = s4) by exact (KP 20%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y21 : y21 = s5) by exact (KP 21%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y22 : y22 = s6) by exact (KP 22%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y23 : y23 = s7) by exact (KP 23%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y24 : y24 = s8) by exact (KP 24%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y25 : y25 = s9) by exact (KP 25%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y26 : y26 = s10) by exact (KP 26%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y27 : y27 = s11) by exact (KP 27%bv ltac:(unfold FL_KEEP; inl)).
        subst y1 y2 y3 y4 y8 y9 y10 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27.
        cbv zeta in MR. fold pM in MR. rewrite <- BR4 in MR.
        destruct MR as (MSG & Q1 & Q2 & Q3 & Q4 & RCV & FB).
        pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                           & SCH & AN0 & AN1 & CFG & IDS).
        unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
        replace (Z_to_bv 64 (bv_unsigned ra)) with (ret_pc ra).
        2:{ pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
            pose proof (ret_pc_even (bv_unsigned ra) ltac:(lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP. rewrite Z_to_bv_bv_unsigned. exact ERP. }
                                                                                                   
        destruct (U2Kit.munch_of_frame_mod _ _ _ FM4) as [MU4 WM4].
        pose proof (@ATOP_hi rc) as AH.
        pose proof (bv_unsigned_in_range 64 sp) as RSP. change (bv_modulus 64) with (2 ^ 64) in RSP.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, (ZiStmtHkU.hi_req hi) items 1) HP3 (or_introl eq_refl))
          as (RA1 & RA2 & RA3 & RA4 & RA5).
        cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. pose proof (REQ1 items ltac:(lia)) as RQ1. rewrite RQ1 in RA3, RA4, RA5. clear RQ1.
        pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
        destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
        destruct IV as (_ & (S0 & SI) & S47 & _). unfold IS_SIZE, ISLayout.isl_SIZE in SI, S47, ES, ENS.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS)))
          as (RS1 & RS2 & RS3 & RS4 & RS5).
        pose proof OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVR, PVAB. cbn [zc_avail_out zc_input] in NO4.
         
        pose proof (ZiInflProofHkUEQW.out_place_apart m outp out_cap OUI) as OAP.
        let T := type of OAP in change (ZiInflProofHkUEW.hideP T) in OAP. try rewrite Z.mul_1_r in RA1. try rewrite Z.mul_1_r in RA2. try rewrite Z.mul_1_r in RA3. try rewrite Z.mul_1_r in RA4. try rewrite Z.mul_1_r in RA5.
                                                                                                                      
                                                                            
        clear RA2 RS2 SP16 RAE.
        assert (AA : ATOP <= ab)
          by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
        assert (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 320)) = bv_unsigned sp - 320) by (apply unsigned_lit; lia).
        pose proof RP3 as RP3'. rewrite SPU in RP3'. pose proof ST3 as ST3'. rewrite SPU in ST3'.
        set (W4 := [(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout4); (S, S + 7176);
                    (A + hdrH, A + hdrH + items)]).
        assert (MU4' : munch W4 m3 m4).
        { revert MU4. unfold U2Kit.fm_ivs, FlGen6u.wz, FlGen6u.iblocks, FlGen6u.FL_ISTATE_N, FL_IFR.
          cbn [map fst snd FlGen6u.ip_p FlGen6u.ip_w FlGen6u.ip_strm].
          replace (A + hdrH =? 0) with false by (symmetry; apply Z.eqb_neq; idtac; lia).
                                                                                                                   
                                                          
          cbn [map fst snd app]. idtac.
          rewrite !unsigned_lit by first [solve [clear - RSP LOSP ATL AL AH PV0 PVAB AB OP0 OAB OCAP NO4 RS1 RS3 RS4 ES ENS
                                                         RA1 RA3 RA4 HDR_lo IB SPAB AA; lia]| lia].
          replace (bv_unsigned sp - 464 + 464) with (bv_unsigned sp) by lia. intros MU; exact MU. }
         
        assert (DJ4 : forall A0 n, AddrUS.img_lo <= A0 -> A0 + n <= AddrUS.img_hi -> 0 <= n -> (A0 + n <= outp \/ outp + out_cap <= A0) ->
                        disjoint_from W4 A0 n).
        { intros A0 n H1 H2 H3 H4. unfold W4. cbn [disjoint_from].
          repeat split; first [solve [clear - H1 H2 H3 H4 PVI NO4 OP0 LOSP ATL AL RA1 RA3 RA5 RS1 RS3 RS5 ES ENS HDR_lo; lia]| lia]. }
         
        assert (OFF4 : forall a, AddrUS.img_lo <= a < AddrUS.seg2_lo -> outside W4 a).
        { intros a Ha. unfold W4. cbn [outside].
          pose proof OAP as OAx. unfold ZiInflProofHkUEW.hideP in OAx. destruct OAx as (OA_RO & _).
          repeat split; first [solve [clear - Ha PVI OA_RO NO4 OP0 LOSP ATL AL RA1 RA3 RA5 RS1 RS3 RS5 ES ENS HDR_lo; lia]| lia]. }
        unfold ZiInflProofHkUEW.zi_hook_postD, ZiStmt2DUE.zi_hook_post_e.
        exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m4.
        exists [(Z.to_N (d_alloc_n d), (q, (ZiStmtHkU.hi_req hi) items 1))], [(q, A, (ZiStmtHkU.hi_req hi) items 1)], (@nil N), LBL.
        split; [reflexivity|]. split; [exact CB3|]. split; [exact FRM3|]. split; [exact RCV|].
        split; [cbn [fold_right app]; rewrite d_alloc_n_sd; reflexivity|].
        split; [unfold ZI2_TICKS in *; rewrite d_alloc_n_sd, m32_small by lia; lia|].
        split; [intros b [E|[]]; cbn [fst] in E; subst b; unfold ZI2_TICKS in *; rewrite d_alloc_n_sd, m32_small by lia;
                rewrite Z2N.id by lia; lia|].
        split; [constructor; [intros []| constructor]|].
        split; [cbn; split; [reflexivity| split; [reflexivity| exact I]]|].
        split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
        split.
        { cbn [app]. eapply RHEAP_perm; [| apply Permutation_middle].
          eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU4'| exact WM4|].
          assert (INC : forall b, In b LB -> In b ((q, A, (ZiStmtHkU.hi_req hi) items 1) :: LB ++ LBL))
            by (intros b Hb; right; apply in_or_app; left; exact Hb).
          assert (INC2 : forall b, In b (LB ++ LBL) -> In b ((q, A, (ZiStmtHkU.hi_req hi) items 1) :: LB ++ LBL))
            by (intros b Hb; right; exact Hb).
          unfold W4.
          constructor; [left; cbn [fst]; lia|].
          constructor; [exact (rcw_of_range (LB ++ LBL) _ (bv_unsigned sp) pv 112 112 PVR INC2 ltac:(lia) ltac:(lia))|].
          constructor; [exact (rcw_of_range (LB ++ LBL) _ (bv_unsigned sp) outp out_cap nout4 OUTR INC2 ltac:(lia) ltac:(lia))|].
          constructor; [right; right; exists blkS; split; [right; apply in_or_app; right; exact INS| cbn [fst snd]; lia]|].
          constructor; [right; right; exists (q, A, (ZiStmtHkU.hi_req hi) items 1); split; [left; reflexivity|];
                        cbn [fst snd blk_addr blk_size]; rewrite (REQ1 items ltac:(lia)); lia|].
          constructor. }
        split; [exact SO3|].
        split.
        { destruct AEF3 as (AR3 & NC3 & EL3 & (rest3 & RL3 & EXT3)).
          unfold dd_tick, PAEF_BLOCK, PAEF_EXT in AR3, NC3, EL3, EXT3.
          unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks] in *.
          split; [eapply rw_cells_transport; [exact AR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; [lia| lia| lia| oa_cell OAP]]|].
          split; [eapply rw_cells_transport; [exact NC3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; [lia| lia| lia| oa_cell OAP]]|].
          split; [eapply rw_cells_transport; [exact EL3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; [lia| lia| lia| oa_cell OAP]]|].
          exists rest3. split; [exact RL3|].
          eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT3| exact MU4'| exact WM4| apply DJ4; [lia| lia| lia| oa_cell OAP]]. }
        split; [eapply U2Kit.mem_inv_munch; [exact MI3| exact MU4'|]; intros a Ha; apply OFF4; lia|].
        split.
        {                                                                                                 
          assert (ST1 : stk psegsUS m1 lo (bv_unsigned sp)) by (apply U2Kit.stk_wmono with (M := m); [exact ST| lia| exact WM1]).
          assert (ST3h : stk psegsUS m3 (bv_unsigned sp - 320) (bv_unsigned sp)).
          { destruct ST1 as (_ & _ & STW1). split; [lia|]. split; [lia|]. intros a Ha.
            destruct (STW1 a ltac:(lia)) as (WV1 & bb & MR1).
            assert (CLa : rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) a) by (left; lia).
            assert (NXa : ~ (ZiStmtHkU.hi_X hi) a) by (let HXs := fresh "HXs" in intro HXs; apply HX_sub in HXs; revert HXs; unfold HookU.hook_X, PAEF_BLOCK; lia).
            destruct (RP3' a ltac:(lia) CLa NXa) as (E3 & W3).
            split; [exact (W3 WV1)|]. exists bb. unfold mrd in *. rewrite E3. exact MR1. }
          apply U2Kit.stk_wmono with (M := m3); [| lia| exact WM4].
          exact (stk_merge psegsUS m3 lo (bv_unsigned sp - 320) (bv_unsigned sp) ST3' ST3h ltac:(lia)). }
        split; [unfold RERRNO; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny]; eapply rw_cells_transport; [exact ERR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; [lia| lia| lia| oa_cell OAP]]|].
        split.
        { eapply rauxv_ok_frame; [exact AUX3| exact MU4'| exact WM4|]. unfold W4, RAUXV_CELL.
          pose proof OAP as OAx. unfold ZiInflProofHkUEW.hideP in OAx. destruct OAx as (_ & _ & _ & _ & OA_LIBC).
          repeat (apply Forall_cons;
                  [cbn [fst snd]; clear - PVI PVAB OA_LIBC OP0 NO4 OAB LOSP ATL AL SPAB AA RA1 RA3 RA4 RA5 RS1 RS3 RS4 RS5 ES ENS SI HDR_lo; lia|]).
          apply Forall_nil. }
        split.
        {                                                                                                           
                                                                                                                            
          pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
          destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
          eapply rpres_trans.
          { eapply ZiInflProofHkUEQW.infl_rpres_R; try eassumption; try lia; congruence. }
          eapply rpres_trans.
          { eapply rpres_weaken; [exact RP3'| lia| auto| intros a Ha; right; right; right; right; exact Ha]. }
          eapply rpres_of_munch'; [exact MU4'| exact WM4|].
          intros a Ha HC HX. unfold W4. cbn [outside].
          pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(lia)) as FA. rewrite (REQ1 items ltac:(lia)) in FA.
          assert (XP : ~ (pv <= a < pv + 112)).
          { intros Hx. apply HX. left. unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. lia. }
          assert (XO : ~ (outp <= a < outp + nout4))
            by (intros Hx; apply HX; right; right; left; first [solve [clear - Hx NO4; lia]| lia]).
          assert (XS : ~ (S <= a < S + 7176)).
          { intros Hx. apply HX. right; left. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
            split; [rewrite <- ESB0; exact LBS| first [solve [clear - Hx ES ENS HDR_lo; lia]| lia]]. }
                                                                                                                          
          assert (XF : bv_unsigned sp <= a \/ a < bv_unsigned sp - 464).
          { destruct HC as [H|[H|(b & Hb & H1)]];
              [left; first [solve [clear - H; lia]| lia]| right; first [solve [clear - H ATL LOSP AL; lia]| lia]|].
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (B1 & B2 & B3 & B4 & B5).
            right; first [solve [clear - H1 B1 B3 B4 ATL LOSP AL; lia]| lia]. }
                                                                                        
          repeat split; first [clear - XF XP XO XS FA HDR_lo; lia | lia]. }
                                                           
        assert (ASKJ : snd pJ = Some items) by (rewrite EASK; unfold pM; rewrite (inflate_p_ask ivar_16 _ ans); exact ASK).
        assert (WRW3 : wr_at psegsUS m3 (A + hdrH) items).
        { pose proof BODY as (_ & WRB). cbn [cells_size csize] in WRB. rewrite Nat.add_0_r, Z2Nat.id in WRB by lia.
          rewrite Z.mul_1_r in WRB. exact WRB. }
        rewrite EN4 in IZ4, NO4. cbn [zc_input zc_avail_out] in IZ4, NO4, CR4.
                                                                                                                      
        pose proof (ZiKeepRq.ask_rqp ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) (Some (Z.to_N (d_alloc_n d), g4))
                      (ist', zr) ist sT (mkZCall inb out_cap z) flush BR RQ) as RQJ.
        cbn [fst] in RQJ.
        exact (infl_G_P m1 m3 m4 pst3 q A items g4 ist' zr hd' _ (fst (fst pJ)) eq_refl CARi ZC N4 ASKJ SQJ RQJ W0 IB WM1 (proj2 FM)
                 RP3' WM4 (proj2 FM4) HP3 WRW3 IR4 IZ4 DT4 HO4 NO4 CR4 MSG Q1 Q2 Q3 Q4 FB PVI PVR OUI OUTR ONX (proj1 OCAP)). }
      - rewrite unsigned_lit in RP3, ST3 by (pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & ATL & LOSP & SPAB & AB & _);
                                              unfold ZI_STACK_U in LOSP; pose proof (bv_unsigned_in_range 64 sp) as RS;
                                              change (bv_modulus 64) with (2 ^ 64) in RS; pose proof (@ATOP_lo rc) as AL;
                                              try unfold ATOP_MIN in AL; lia).
        exact (infl_W_twf3Q regs' items m1 m3 TW RP3 ST3 PVI PVR OPL OUTR ONX INI INR).
      - rewrite unsigned_lit in RP3 by (pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & ATL & LOSP & SPAB & AB & _);
                                              unfold ZI_STACK_U in LOSP; pose proof (bv_unsigned_in_range 64 sp) as RS;
                                              change (bv_modulus 64) with (2 ^ 64) in RS; pose proof (@ATOP_lo rc) as AL;
                                              try unfold ATOP_MIN in AL; lia).
        apply (infl_W_padmapQ m1 m3 nout MU1 RP3 NO APX PAD INR HS INI).
        intros b Hb. exact (proj2 (LAW pst3 _ m3 b HP3 (or_intror Hb))).
      - intros r Hr. rewrite ER. unfold FL_KEEP in Hr. cbn [In] in Hr.
        repeat (destruct Hr as [<-|Hr]; [reflexivity|]). destruct Hr.
      - change (PropExec.getr wR0 2) with sp. unfold SymEx2Expr.zw. symmetry. apply Z_to_bv_bv_unsigned.
      - change (PropExec.getr wR0 1) with ra. unfold SymEx2Expr.zw. symmetry. apply Z_to_bv_bv_unsigned.
      - reflexivity.
      - reflexivity.
      - pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & ATL & LOSP & _). unfold ZI_STACK_U in LOSP. unfold FL_FRA. lia.
      - pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & SPAB & AB & _). lia.
      - rewrite unsigned_lit in RP3 by (pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & ATL & LOSP & SPAB & AB & _);
                                         unfold ZI_STACK_U in LOSP; pose proof (bv_unsigned_in_range 64 sp) as RS;
                                         change (bv_modulus 64) with (2 ^ 64) in RS; pose proof (@ATOP_lo rc) as AL;
                                         try unfold ATOP_MIN in AL; lia).
        exact (infl_W_rod3 m1 m3 nout MU1 RP3 MI3 URO PVI PV0 ltac:(lia) OPL ltac:(lia)).
      -                                                                        
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, (ZiStmtHkU.hi_req hi) items 1) HP3 (or_introl eq_refl)) as RB.
        pose proof RB as (RA1 & RA2 & RA3 & RA4 & RA5).
        cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. pose proof (REQ1 items ltac:(lia)) as RQ1. rewrite RQ1 in RA3, RA4, RA5. clear RQ1.
        destruct BODY as (_ & WRB). cbn [cells_size csize] in WRB. rewrite Nat.add_0_r, Z2Nat.id in WRB by lia.
        rewrite Z.mul_1_r in WRB.
        apply (ZiInflLiftU.du_blk_okz hdrH
                 (fun b' => if (b' =? Z.to_N (d_alloc_n d))%N then Some (q, A, (ZiStmtHkU.hi_req hi) items 1) else None)
                 (Z.to_N (d_alloc_n d)) m3 (A + hdrH) items).
        + intros b' blk Hb. destruct (b' =? Z.to_N (d_alloc_n d))%N; [injection Hb as <-; exact RB| discriminate Hb].
        + exact (proj2 HookGU.hk_hdr_ok).
        + lia.
        + exists (q, A, (ZiStmtHkU.hi_req hi) items 1). rewrite N.eqb_refl. split; [reflexivity|].
          cbn [blk_addr blk_size fst snd]. rewrite (REQ1 items ltac:(lia)). lia.
        + lia.
        + exact WRB.
        + idtac. lia.
      -                                                                                              
        pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & ATL & LOSP & _). unfold ZI_STACK_U in LOSP.
        pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, (ZiStmtHkU.hi_req hi) items 1) HP3 (or_introl eq_refl))
          as (RA1 & RA2 & RA3 & RA4 & RA5).
        cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. pose proof (REQ1 items ltac:(lia)) as RQ1. rewrite RQ1 in RA3, RA4, RA5. clear RQ1.
        pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & _).
        destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
        unfold IS_SIZE, ISLayout.isl_SIZE in ES, ENS.
        assert (LIB : forall b, In b LB -> In b (LB ++ LBL)) by (intros b Hb; apply in_or_app; left; exact Hb).
        assert (FRA : forall R k, rclient_range (LB ++ LBL) (bv_unsigned sp) R k -> 0 <= k ->
                        A + (hdrH + items) <= R \/ R + k <= A).
        { intros R k HRk Hk. pose proof (fresh_apart pst3 (LB ++ LBL) m3 q A ((ZiStmtHkU.hi_req hi) items 1) (bv_unsigned sp) R k HP3 HRk Hk ltac:(lia)) as FX. rewrite (REQ1 items ltac:(lia)) in FX. exact FX. }
        cbn [all_apart]. split; [| exact APX].
        unfold FlGen6u.iblocks, FlGen6u.FL_ISTATE_N. cbn [FlGen6u.ip_p FlGen6u.ip_w FlGen6u.ip_strm zc_avail_out zc_input].
        rewrite W0. cbn [Z.eqb app apart_from_all]. unfold ExSmallIface.apart, FlGen6u.FL_FRA.
        split; [left; lia|].
        split; [destruct (FRA pv 112 PVR ltac:(lia)); [left| right]; unfold ZSTRM_SIZE' in *; lia|].
        split; [destruct (FRA outp out_cap OUTR ltac:(lia)); [left| right]; lia|].
        split; [pose proof HP3 as HP3r; rewrite (REQ1 items ltac:(first [solve [clear - IB HDR_lo; lia]| lia])) in HP3r;
                destruct (grant_apart_inpQ pst3 m3 q A (hdrH + items) LAW HP3r ltac:(lia) FRA INR HS INI);
                [left| right]; unfold ZIface.zlength, Prelim.zlength in *; lia|].
        split; [| exact I].
        assert (RS : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176).
        { right; right. exists blkS. split; [apply in_or_app; right; exact INS| lia]. }
        destruct (FRA S 7176 RS ltac:(lia)); [left| right]; lia.
      - exact POSTC.
    Qed.
  End Case.
End ZiInflW.
