(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import OpenFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StaticCopyAU A_stgHA StaticTakeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.  From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.  From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.  From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.  From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_take. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_hget. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_stageSU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_hsiteSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ArmReadA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKit25SA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StaticStageAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require BlkFactsKA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require MinvcIoSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation u8DA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA.
Local Notation wz z := (Z_to_bv 64 z).



Definition hsrc_ofA (kind : Z) (d : DS) : list byte :=
  match fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.hgetDA kind (snd (choiceDA 3 d))) with
  | Some (_, e) => match h_p e with Some o => to_bytes (zobj_bytes o) | None => [] end
  | None => []
  end.

 
Lemma pws_pwordA : forall c slot, (N.to_nat slot < length (mv_h c))%nat ->
  nthN slot (pws c) 0 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.pword slot (mv_h c).
Proof.
  intros c slot LT. unfold pws, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.pword. rewrite nthN_nth.
  rewrite <- (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)). cbn [fst snd]. reflexivity.
Qed.

 
Lemma stage_same_arenaS : forall v payload cap kind hsrc,
  mv_arena (snd (stage_res v payload cap kind hsrc)) = mv_arena v.
Proof.
  intros v payload cap kind hsrc. unfold stage_res, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_stage.take_src, fill_src, take_vmc.
  destruct (u8_val v payload mod 3 =? 1); [cbn; reflexivity|].
  destruct (u8_val v payload mod 3 =? 2). { destruct (_ =? 0); cbn; reflexivity. }
  destruct (hget_res (set_pc v (u8_pc v)) payload kind) as [[[k p] n]|].
  - destruct (p =? 0); [destruct (_ =? 0); cbn; reflexivity| cbn; reflexivity].
  - destruct (_ =? 0); cbn; reflexivity.
Qed.


Section StageIoA.
  Context {rc : runConstT}.

  

  Local Lemma writable_readable (mm : word -> option byte) x :
    wview psegsAUS mm x <> None -> exists y, Mem.mrd psegsAUS mm x = Some y.
  Proof.
    unfold wview,Mem.mrd. destruct (mm x) as [b|];[intros _;now exists b|].
    unfold seg_rom,memory_read. change (Z.of_N 1) with 1.
    destruct (find_segment psegsAUS (bv_unsigned x) 1) as [seg|] eqn:E;[|contradiction].
    assert (all_read : Forall (fun a=>seg_readable a=true) psegsAUS) by (repeat constructor).
    pose proof (TopLevel.fs_in _ _ _ _ E) as member.
    apply Forall_forall with (x:=seg) in all_read;[|exact member]. rewrite all_read.
    destruct (seg_writable seg);[|contradiction]. change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes].
    destruct (segment_byte_at (seg_bytes seg) _) as [y|];[intros _;now exists y|contradiction].
  Qed.

  Lemma rw_cells_CB_hiS : forall (m m' : mem) A n (junk : list byte), rw_cells psegsAUS m A [CB n junk] ->
    wmono psegsAUS m m' -> AddrAUS.img_hi <= A -> exists junk', rw_cells psegsAUS m' A [CB n junk'].
  Proof.
    intros m m' A n junk RC WM HI.
    pose proof (stk_of_rw_cells psegsAUS m A _ RC) as ST. cbn [cells_size csize] in ST. rewrite Nat.add_0_r in ST.
    assert (ST' : stk psegsAUS m' A (A + Z.of_nat n)).
    { destruct ST as (S0 & S1 & S). split; [exact S0|]. split; [exact S1|]. intros a Ha.
      destruct (S a Ha) as [Wa _]. pose proof (WM _ Wa) as Wa'. split; [exact Wa'|].
      unfold Mem.mrd. destruct (m' (Mem.wa a)) as [b|] eqn:E; [exists b; reflexivity|].
      exfalso. unfold wview in Wa'. rewrite E in Wa'.
      rewrite ref_find_segment_none in Wa' by (try rewrite Mem.wa_unsigned by lia; lia). apply Wa'. reflexivity. }
    destruct (stk_carve psegsAUS m' A (A + Z.of_nat n) n ST' ltac:(lia)) as [_ (junk' & RC')].
    replace (A + Z.of_nat n - Z.of_nat n) with A in RC' by lia. exists junk'. exact RC'.
  Qed.

  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.

  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_fa_ready <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_win + 32)
          \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl_alloc_armed + 32)
          \/ (exists a', ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b)) /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a')) ->
         m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.

  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
    (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds))
    /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
    /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
    /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs))
    /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some o -> (o = DslZlibS.ZO_raw bs \/ o = DslZlibS.ZO_zbuf bs) ->
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegsAUS m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arenaA LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.

   
  Lemma stage_hitA : forall m (d : DS) c LA LBL PAY CFG kind,
    (kind = K_RAW \/ kind = K_ZBUF) ->
    librep m d (pws c) LA LBL -> vm_rel hp PAY CFG d c -> vm_wf d ->
    forall slot e o, fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.hgetDA kind (snd (choiceDA 3 d))) = Some (slot, e) ->
      h_p e = Some o ->
      exists bs p A t, (o = ZO_raw bs \/ o = ZO_zbuf bs) /\ zobj_bytes o = bs /\ h_n e = zlength bs
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.pword slot (mv_h c) = A + 16 /\ In (p, A, t) (lib_arenaA LA)
        /\ 16 + zlength bs <= t /\ bytes_at psegsAUS m (A + 16) (to_bytes bs) /\ hsrc_ofA kind d = to_bytes bs.
  Proof.
    intros m d c LA LBL PAY CFG kind HK LR REL WF slot e o HG EO.
    pose proof (u8_simA hp PAY CFG d c REL WF) as (_ & R1 & W1 & K1). unfold choiceDA in HG |- *.
    destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd] in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.hget_sim hp PAY CFG kind d1 _ R1 W1) as HS.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.hgetDA kind d1) as [g d2] eqn:EG. cbn [fst snd] in HG.
    subst g.
    destruct HS as (_ & _ & _ & Ee & SLT & HKe & p & _ & _ & _ & PW). vmcbn_in PW.
    assert (EH : d_h d1 = d_h d) by (destruct K1 as (_ & _ & _ & ? & _); assumption).
    rewrite EH in Ee.
    assert (INe : In e (d_h d)). { rewrite Ee, nthN_nth. apply nth_In. rewrite (vw_h_len _ WF). lia. }
    pose proof (LR_KINDS m d (pws c) LA LBL e LR INe) as (_ & _ & _ & _ & KR & KZ).
    assert (OB : exists bs, o = ZO_raw bs \/ o = ZO_zbuf bs).
    { destruct HK as [-> | ->].
      - destruct (proj1 KR HKe) as [bs Hbs]. exists bs. left. congruence.
      - destruct (proj1 KZ HKe) as [bs Hbs]. exists bs. right. congruence. }
    destruct OB as [bs Ho].
    pose proof (LR_BYTES m d (pws c) LA LBL slot o bs LR SLT ltac:(rewrite <- Ee; exact EO) Ho)
      as (EN & BA & pA & A & t & INA & EA & SZ).
    assert (PWE : nthN slot (pws c) 0 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.pword slot (mv_h c)).
    { apply pws_pwordA.
      pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                         & HSR & _).
      rewrite <- (hs_rel_length hp _ _ HSR), (vw_h_len _ WF). lia. }
    rewrite PWE in BA, EA.
    exists bs, pA, A, t. split; [exact Ho|]. split; [destruct Ho as [-> | ->]; reflexivity|]. split; [rewrite Ee; exact EN|].
    split; [exact EA|]. split; [exact INA|]. split; [exact SZ|]. split; [rewrite <- EA; exact BA|].
    unfold hsrc_ofA, choiceDA. rewrite EU. cbn [fst snd]. rewrite EG. cbn [fst]. rewrite EO.
    destruct Ho as [-> | ->]; reflexivity.
  Qed.

   
Local Lemma shz_subL : forall (mm : word -> option BvBase.byte) P len P' len', shz psegsAUS mm P len -> 0 <= P -> P <= P' ->
  0 < len' -> P' + len' <= P + len -> shz psegsAUS mm P' len'.
Proof.
  intros mm P len P' len' (r & RL & U) P0 L1 L2 L3.
  set (g0 := Z.shiftr P 3). set (gl := Z.shiftr (P + len - 1) 3).
  set (g0' := Z.shiftr P' 3). set (gl' := Z.shiftr (P' + len' - 1) 3).
  assert (EQ : g0 = P / 8 /\ gl = (P + len - 1) / 8 /\ g0' = P' / 8 /\ gl' = (P' + len' - 1) / 8).
  { subst g0 gl g0' gl'. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. repeat split. }
  destruct EQ as (E0 & El & E0' & El').
  assert (M1 : g0 <= g0') by (rewrite E0, E0'; apply Z.div_le_mono; lia).
  assert (M2 : gl' <= gl) by (rewrite El, El'; apply Z.div_le_mono; lia).
  assert (M3 : g0' <= gl') by (rewrite E0', El'; apply Z.div_le_mono; lia).
  assert (NL : Z.of_nat (nshz P len) = gl - g0 + 1) by (unfold nshz; fold g0 gl; rewrite Z2Nat.id; lia).
  assert (NL' : Z.of_nat (nshz P' len') = gl' - g0' + 1) by (unfold nshz; fold g0' gl'; rewrite Z2Nat.id; lia).
  exists (if gl' =? gl then r else 0). split.
  - destruct (Z.eqb_spec gl' gl) as [Eg|Eg]; [| left; reflexivity].
    destruct RL as [R0|(R1 & R2)]; [left; exact R0| right; split; [exact R1|]].
    rewrite El, El' in Eg. Z.div_mod_to_equations. lia.
  - unfold u8ro, shadow_of in *. destruct U as (UA & UL & UB).
    unfold shz_bytes in *. rewrite length_app, repeat_length in UL. cbn [length] in UL.
    split; [lia|]. split.
    { rewrite length_app, repeat_length. cbn [length]. lia. }
    intros i Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
    replace (Z.shiftr P' 3 + SHB + Z.of_nat i) with (Z.shiftr P 3 + SHB + Z.of_nat (Z.to_nat (g0' - g0) + i)) by (fold g0 g0'; lia).
    rewrite (UB (Z.to_nat (g0' - g0) + i)%nat) by (rewrite length_app, repeat_length; cbn [length]; lia).
    assert (HN : (Nat.pred (nshz P len) = Z.to_nat (gl - g0))%nat) by lia.
    assert (HN' : (Nat.pred (nshz P' len') = Z.to_nat (gl' - g0'))%nat) by lia.
    rewrite HN, HN'.
    destruct (Nat.lt_ge_cases i (Z.to_nat (gl' - g0'))) as [Li|Li].
    + rewrite nth_error_app1 by (rewrite repeat_length; lia).
      rewrite nth_error_app1 by (rewrite repeat_length; lia).
      rewrite !nth_error_repeat by lia. reflexivity.
    + assert (Ei : i = Z.to_nat (gl' - g0')) by lia. subst i.
      rewrite (nth_error_app2 (repeat (Z_to_bv 8 0) (Z.to_nat (gl' - g0')))) by (rewrite repeat_length; lia).
      rewrite repeat_length, Nat.sub_diag. cbn [nth_error].
      destruct (Z.eqb_spec gl' gl) as [Eg|Eg].
      * rewrite nth_error_app2 by (rewrite repeat_length; lia). rewrite repeat_length.
        replace (Z.to_nat (g0' - g0) + Z.to_nat (gl' - g0') - Z.to_nat (gl - g0))%nat with 0%nat by lia. reflexivity.
      * assert (Lt : gl' < gl) by (clear - Eg M2; lia).
        rewrite nth_error_app1 by (rewrite repeat_length; clear - Lt M1 M3; lia).
        rewrite nth_error_repeat by (clear - Lt M1 M3; lia). reflexivity.
Qed.

Local Lemma asan_win_subL : forall (mm : word -> option BvBase.byte) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mm P n -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mm P' n'.
Proof.
  intros mm P n P' n' (AM & NS & RLO & RHI & R1 & R2 & R3 & R4 & W) L1 L2 L3.
  split; [unfold amem_rng in *; lia|]. split; [lia|].
   
  exists RLO, RHI. split; [exact R1|]. split; [exact R2|]. split; [lia|]. split; [lia|]. exact W.
Qed.

Local Lemma asan_win_wmonoL : forall (mm mm' : word -> option BvBase.byte) P n,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mm P n -> wmono psegsAUS mm mm' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mm' P n.
Proof.
  intros mm mm' P n (AM & NS & RLO & RHI & R1 & R2 & R3 & R4 & W) WM.
  split; [exact AM|]. split; [exact NS|].
  exists RLO, RHI. split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw, wr_at in *.
  destruct W as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
  intros i Hi. apply WM. apply W2. exact Hi.
Qed.

Local Lemma win_shad_rng_subL : forall (RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG' P n -> 0 <= P -> P <= P' -> 0 <= n' ->
  P' + n' <= P + n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG' P' n'.
Proof.
  intros RNG' P n P' n' H HP L1 L2 L3. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in *.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact H | |];
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
    rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

   
  

   

  Definition splitmA (lo hi : Z) (m m' : mem) : mem :=
    fun x => if andb (lo <=? bv_unsigned x) (bv_unsigned x <? hi) then m x else m' x.

  Lemma splitmA_in : forall lo hi m m' x, lo <= bv_unsigned x < hi -> splitmA lo hi m m' x = m x.
  Proof.
    intros lo hi m m' x H. unfold splitmA.
    destruct (Z.leb_spec lo (bv_unsigned x)); destruct (Z.ltb_spec (bv_unsigned x) hi); cbn [andb];
      first [reflexivity | exfalso; lia].
  Qed.
  Lemma splitmA_out : forall lo hi m m' x, ~ (lo <= bv_unsigned x < hi) -> splitmA lo hi m m' x = m' x.
  Proof.
    intros lo hi m m' x H. unfold splitmA.
    destruct (Z.leb_spec lo (bv_unsigned x)); destruct (Z.ltb_spec (bv_unsigned x) hi); cbn [andb];
      first [reflexivity | exfalso; lia].
  Qed.

  Lemma wview_ptA : forall (m1 m2 : mem) x, m1 x = m2 x -> wview psegsAUS m1 x = wview psegsAUS m2 x.
  Proof. intros m1 m2 x E. unfold wview. rewrite E. reflexivity. Qed.

  Lemma wa_bvuA : forall x : word, wa (bv_unsigned x) = x.
  Proof. intros x. unfold wa. apply bv_eq. rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity| apply bv_unsigned_in_range]. Qed.

  Lemma outside_appA : forall W1 W2 x, outside (W1 ++ W2) x <-> outside W1 x /\ outside W2 x.
  Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x; cbn [app outside]; [tauto|]. rewrite IH. tauto. Qed.

  Lemma split_munch_loA : forall W0 lo hi m m', munch (W0 ++ [(lo, hi)]) m m' -> munch W0 m (splitmA lo hi m m').
  Proof.
    intros W0 lo hi m m' MU x HX.
    destruct (Z_lt_le_dec (bv_unsigned x) lo) as [L|L]; [| destruct (Z_lt_le_dec (bv_unsigned x) hi) as [L'|L']].
    - rewrite splitmA_out by lia. apply MU. apply (proj2 (outside_appA _ _ _)). split; [exact HX| cbn [outside]; split; [lia| exact I]].
    - rewrite splitmA_in by lia. reflexivity.
    - rewrite splitmA_out by lia. apply MU. apply (proj2 (outside_appA _ _ _)). split; [exact HX| cbn [outside]; split; [lia| exact I]].
  Qed.
  Lemma split_munch_hiA : forall lo hi m m', munch [(lo, hi)] (splitmA lo hi m m') m'.
  Proof. intros lo hi m m' x HX. cbn [outside] in HX. destruct HX as [HX _]. rewrite splitmA_out by exact HX. reflexivity. Qed.
  Lemma split_munch_backA : forall lo hi m m', munch [(lo, hi)] m' (splitmA lo hi m m').
  Proof. intros lo hi m m' x HX. cbn [outside] in HX. destruct HX as [HX _]. rewrite splitmA_out by exact HX. reflexivity. Qed.

  Lemma split_wmono_loA : forall lo hi m m', wmono psegsAUS m m' -> wmono psegsAUS m (splitmA lo hi m m').
  Proof.
    intros lo hi m m' WM x H.
    destruct (Z_lt_le_dec (bv_unsigned x) lo) as [L|L]; [| destruct (Z_lt_le_dec (bv_unsigned x) hi) as [L'|L']].
    - rewrite (wview_ptA (splitmA lo hi m m') m' x) by (apply splitmA_out; lia). apply WM, H.
    - rewrite (wview_ptA (splitmA lo hi m m') m x) by (apply splitmA_in; lia). exact H.
    - rewrite (wview_ptA (splitmA lo hi m m') m' x) by (apply splitmA_out; lia). apply WM, H.
  Qed.
  Lemma split_wmono_hiA : forall lo hi m m', wmono psegsAUS m m' -> wmono psegsAUS (splitmA lo hi m m') m'.
  Proof.
    intros lo hi m m' WM x H.
    destruct (Z_lt_le_dec (bv_unsigned x) lo) as [L|L]; [| destruct (Z_lt_le_dec (bv_unsigned x) hi) as [L'|L']].
    - rewrite (wview_ptA (splitmA lo hi m m') m' x) in H by (apply splitmA_out; lia). exact H.
    - rewrite (wview_ptA (splitmA lo hi m m') m x) in H by (apply splitmA_in; lia). apply WM, H.
    - rewrite (wview_ptA (splitmA lo hi m m') m' x) in H by (apply splitmA_out; lia). exact H.
  Qed.
  Lemma split_wmono_backA : forall lo hi m m',
    (forall x, lo <= bv_unsigned x < hi -> wview psegsAUS m x <> None) -> wmono psegsAUS m' (splitmA lo hi m m').
  Proof.
    intros lo hi m m' WR x H.
    destruct (Z_lt_le_dec (bv_unsigned x) lo) as [L|L]; [| destruct (Z_lt_le_dec (bv_unsigned x) hi) as [L'|L']].
    - rewrite (wview_ptA (splitmA lo hi m m') m' x) by (apply splitmA_out; lia). exact H.
    - rewrite (wview_ptA (splitmA lo hi m m') m x) by (apply splitmA_in; lia). apply WR; lia.
    - rewrite (wview_ptA (splitmA lo hi m m') m' x) by (apply splitmA_out; lia). exact H.
  Qed.
  Lemma split_mem_invA : forall lo hi m m', mem_inv psegsAUS m -> mem_inv psegsAUS m' -> mem_inv psegsAUS (splitmA lo hi m m').
  Proof. intros lo hi m m' M1 M2 a b E. unfold splitmA in E. destruct (andb _ _); [exact (M1 a b E)| exact (M2 a b E)]. Qed.

   
  Lemma rw_cells_CB_prefixA : forall (m : mem) A n k bs, rw_cells psegsAUS m A [CB (n + k) bs] ->
    rw_cells psegsAUS m A [CB n (firstn n bs)].
  Proof.
    intros m A n k bs ((WF & BA) & WR). cbn [cells_wf cell_wf cells_bytes cbytes] in WF, BA. rewrite app_nil_r in BA.
    destruct WF as [LEN _].
    split; [split|].
    - cbn [cells_wf cell_wf]. split; [rewrite length_firstn; lia| exact I].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. rewrite <- (firstn_skipn n bs) in BA.
      apply (proj1 (Mem.bytes_at_app _ _ _ _ _)) in BA. exact (proj1 BA).
    - cbn [cells_size csize] in WR |- *. destruct WR as (W0 & W1 & W2). split; [lia|]. split; [lia|].
      intros i Hi. apply W2. lia.
  Qed.
  Lemma rw_cells_CB_suffixA : forall (m : mem) A n k bs, rw_cells psegsAUS m A [CB (n + k) bs] ->
    rw_cells psegsAUS m (A + Z.of_nat n) [CB k (skipn n bs)].
  Proof.
    intros m A n k bs ((WF & BA) & WR). cbn [cells_wf cell_wf cells_bytes cbytes] in WF, BA. rewrite app_nil_r in BA.
    destruct WF as [LEN _].
    split; [split|].
    - cbn [cells_wf cell_wf]. split; [rewrite length_skipn; lia| exact I].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. rewrite <- (firstn_skipn n bs) in BA.
      apply (proj1 (Mem.bytes_at_app _ _ _ _ _)) in BA. destruct BA as [_ BA].
      rewrite length_firstn in BA. replace (Init.Nat.min n (length bs)) with n in BA by lia. exact BA.
    - cbn [cells_size csize] in WR |- *. destruct WR as (W0 & W1 & W2). split; [lia|]. split; [lia|].
      intros i Hi. replace (A + Z.of_nat n + i) with (A + (Z.of_nat n + i)) by lia. apply W2. lia.
  Qed.
  Lemma rw_cells_CB_appA : forall (m : mem) A n k x y, rw_cells psegsAUS m A [CB n x] ->
    rw_cells psegsAUS m (A + Z.of_nat n) [CB k y] -> rw_cells psegsAUS m A [CB (n + k) (x ++ y)].
  Proof.
    intros m A n k x y ((WF1 & BA1) & WR1) ((WF2 & BA2) & WR2).
    cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in *. rewrite app_nil_r in BA1, BA2.
    destruct WF1 as [L1 _]. destruct WF2 as [L2 _].
    split; [split|].
    - cbn [cells_wf cell_wf]. split; [rewrite length_app; lia| exact I].
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply (proj2 (Mem.bytes_at_app _ _ _ _ _)). split; [exact BA1|].
      rewrite L1. exact BA2.
    - cbn [cells_size csize]. destruct WR1 as (W10 & W11 & W12). destruct WR2 as (W20 & W21 & W22).
      split; [lia|]. split; [lia|]. intros i Hi.
      destruct (Z_lt_le_dec i (Z.of_nat n)) as [Li|Li]; [apply W12; lia|].
      replace (A + i) with (A + Z.of_nat n + (i - Z.of_nat n)) by lia. apply W22. lia.
  Qed.

  Lemma presFA_transA : forall F W (m1 m2 m3 : mem), presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as (E1 & W1). destruct (P2 a Ha HC) as (E2 & W2).
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.

  Theorem stage_siteSA_io : stage_siteSA_io_stmt librep hp AI.
  Proof using All.
    pose proof stage_hitA as hit. unfold stage_siteSA_io_stmt.
    intros F RNG d s m c LA LBL errv sp junk FR fc
           x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK FP MO DI PLP SCD SPLO SPHI SP16.
    remember AddrAUS.d_sc_io as D eqn:ED_io. try rewrite <- ED_io in SCD.
    remember K_RAW as kind eqn:EK in |- *.
    assert (HK : kind = K_RAW \/ kind = K_ZBUF) by (left; exact EK).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A, STAGE_DEPTH_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_DS_FRAME in *.
     
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FK.
      unfold V_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_OFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_SIZE, VSIZE in *. lia. }
     
    assert (VBLK : forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= V_A F \/ V_A F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_SIZE <= ab3_addr b).
    { intros b Hb. destruct VFK as (cf & INF & VSZ).
      destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DJ.
      unfold ab3_addr, ab3_size. cbn in DJ |- *. unfold V_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_OFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_SIZE in *. lia. }
     
    destruct (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL STH].
    assert (FSTKk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
     
    assert (MC0 : MemInvAc librep hp AI F RNG d s m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI F RNG d s m c)); exists LA, LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmReadA.rd_pre_ofA librep hp AI F RNG d s m c AOK MC0 PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RV0 & RP0 & VIM0 & PL0).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (vw_cur _ WF) as (CU1 & CU2 & CU3).
     
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in BK.
     
    assert (BK0 : AddrAUS.img_hi <= Ab) by (clear - BK; lia). clear BK.
    assert (INBL : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap pb) Ab nb)
                     (LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL) as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
     
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & C1 & C2 & C3 & C4
                       & J1 & J2 & J3).
    assert (TLE : scr_tailA LA = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]).
    { unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity. }
    assert (INL : forall b, In b (scr_tailA LA) -> In b (ac_lb F ++ LA ++ LBL)).
    { intros b Hb. apply in_or_app. right. apply in_or_app. left. apply In_scr_tailA. exact Hb. }
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP (INL (p1, A1, 8208) ltac:(rewrite TLE; cbn; tauto))) as (B11 & _ & B13).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP (INL (p2, A2, 16400) ltac:(rewrite TLE; cbn; tauto))) as (B21 & _ & B23).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP (INL (p3, A3, 32784) ltac:(rewrite TLE; cbn; tauto))) as (B31 & _ & B33).
    unfold ab3_addr, ab3_size in B11, B13, B21, B23, B31, B33. cbn [fst snd] in B11, B13, B21, B23, B31, B33.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in B11, B21, B31.
    assert (B10 : AddrAUS.img_hi <= A1) by (clear - B11; lia). assert (B20 : AddrAUS.img_hi <= A2) by (clear - B21; lia).
    assert (B30 : AddrAUS.img_hi <= A3) by (clear - B31; lia). clear B11 B21 B31.
     
    pose proof MinvcIoSA.io_in_imgA as (II0 & II1 & II2).
    pose proof MinvcIoSA.io_in_dslcA as (ID1 & ID2).
    pose proof MinvcIoSA.img_below_shbA as SHI.
    assert (IHA : AddrAUS.img_hi <= ATOP)
      by (eapply Z.le_trans; [| exact AL]; let X := fresh "X" in intro X; vm_compute in X; discriminate X).
    rewrite <- ED_io in II1, II2, ID1, ID2.
    replace (Z.to_nat (Z.of_N SC_IO_CAP_A + 1)) with (Z.to_nat (Z.of_N SC_IO_CAP_A) + 1)%nat in SCD by lia.
    remember (Z.of_N SC_IO_CAP_A) as cap eqn:ECAP0. try rewrite <- ECAP0 in SCD.
    assert (CAPN : cap = 32768) by (subst cap; vm_compute; reflexivity).
    pose proof (rw_cells_CB_prefixA m D (Z.to_nat cap) 1 junk SCD) as DCk.
    pose proof (rw_cells_CB_suffixA m D (Z.to_nat cap) 1 junk SCD) as DLAST.
    set (jk := firstn (Z.to_nat cap) junk) in DCk.
    assert (WRIO : forall x, D <= bv_unsigned x < D + cap -> wview psegsAUS m x <> None).
    { intros x Hx. destruct SCD as (_ & (W0 & W1 & W2)). cbn [cells_size csize] in W2.
      rewrite <- (wa_bvuA x). replace (bv_unsigned x) with (D + (bv_unsigned x - D)) by lia. apply W2. lia. }
    pose proof GLOB as (GTAB & _).
    assert (INR : In (D, 32769) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A).
    { rewrite ED_io. vm_compute. repeat first [left; reflexivity | right]. }
    assert (NRL : ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.relro_globA D).
    { rewrite ED_io. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.relro_globA. lia. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.glob_okA m D 32769 GTAB INR NRL) as (SHZR & AWR).
    assert (SLD0 : shz psegsAUS m D cap /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m D cap
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG D cap
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG D cap).
    { split; [eapply shz_subL; [exact SHZR| lia| lia| lia| lia]|].
      split; [eapply asan_win_subL; [exact AWR| lia| lia| lia]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMG| lia| lia]|].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMGS| |];
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
        rewrite ?shadow_of_div; unfold SHB in *; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia. }
    pose proof (proj1 (proj2 SLD0)) as AWD. pose proof AWD as (AMD & _).
    assert (RSB : forall x, D <= x < D + cap -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (Z.shiftr x 3 + SHB) 1).
    { intros x Hx. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FIMGS| |];
        rewrite ?shadow_of_div; unfold SHB in *; rewrite ?Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
        Z.div_mod_to_equations; lia. }
     
    assert (SLP : forall P' n', mv_prog c <= P' -> P' + n' <= mv_prog c + mv_prog_len c -> 0 < n' ->
       shz psegsAUS m P' n' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P' n'
       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P' n' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P' n').
    { intros P' n' H1 H2 H3. rewrite E1 in H1, H2. rewrite E2 in H2.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ _ pb Ab nb P' n' HP INBL); lia. }
    set (P := to_bytes (d_prog d)) in *.
     
    assert (HS : forall k p n, hget_res (set_pc c (u8_pc c)) P kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegsAUS m p (hsrc_ofA kind d) /\ Z.of_nat (length (hsrc_ofA kind d)) = n /\ 0 <= p /\ p + n <= ac_lo F
       /\ (D + cap <= p \/ p + n <= D) /\ (p + n <= V_A F \/ V_A F + VSIZE <= p)
       /\ (forall P' n', p <= P' -> P' + n' <= p + n -> 0 < n' ->
             shz psegsAUS m P' n' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P' n'
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P' n' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P' n')).
    { intros k p n HG PNZ.
      pose proof (u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (_ & R1 & W1 & KK1).
      remember (snd (u8DA d)) as du eqn:Edu.
      assert (EPGu : d_prog du = d_prog d) by (destruct KK1 as [X _]; exact X).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.hget_sim hp (ac_pay F) (ac_cfg F) kind du
                    (set_pc c (u8_pc c)) R1 W1) as HGS.
      rewrite EPGu in HGS. fold P in HGS.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.hgetDA kind du) as [g du2] eqn:EG.
      assert (HGeq : fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.hgetDA kind (snd (choiceDA 3 d))) = g).
      { unfold choiceDA. rewrite (surjective_pairing (u8DA d)). cbn [snd]. rewrite <- Edu, EG. reflexivity. }
      destruct g as [[slot e]|].
      2:{ destruct HGS as (_ & _ & _ & HN). rewrite HN in HG. discriminate HG. }
      destruct HGS as (_ & _ & _ & Ee & SLT & HKe & pw & HRES & Hp & Pr & PW). vmcbn_in PW.
      rewrite HRES in HG. injection HG as <- <- <-.
      destruct (h_p e) as [o|] eqn:EO.
      2:{ exfalso. apply PNZ. apply (proj1 (LR_HP_NONE pw)). exact Hp. }
      destruct (hit m d c LA LBL (ac_pay F) (ac_cfg F) kind HK LR REL WF slot e o HGeq EO)
        as (bs & pA & A & t & Ho & Eb & EN & EA & INA & SZ & BA & HSRC).
      clear Ho HK.
      rewrite HSRC, PW, EA, EN.
      assert (INAL : In (pA, A, t) (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.In_lib_arenaA; exact INA).
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP INAL) as (G1 & _ & G3).
      unfold ab3_addr, ab3_size in G1, G3. cbn [fst snd] in G1, G3.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in G1.
      assert (G10 : AddrAUS.img_hi <= A) by (clear - G1; lia). clear G1.
      assert (INAB : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap pA) A t) (LBa F LA LBL)).
      { change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap pA) A t)
          with (to_ablock (pA, A, t)). apply In_LBa_l. exact INAL. }
      unfold zlength in *.
      split; [exact BA|].
      split; [unfold to_bytes; rewrite length_map; reflexivity|].
      split; [lia|]. split; [lia|].
      split; [left; lia|].
      split. { destruct (VBLK _ INAL) as [X|X]; unfold ab3_addr, ab3_size in X; cbn [fst snd] in X;
               unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_SIZE, VSIZE in *; lia. }
      intros P' n' H1 H2 H3. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ _ pA A t P' n' HP INAB); lia. }
     
    assert (HITS : forall slot e o,
        fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.hgetDA kind (snd (choiceDA 3 d))) = Some (slot, e) ->
        h_p e = Some o ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.pword slot (mv_h c) <> 0
        /\ h_n e = zlength (zobj_bytes o) /\ hsrc_ofA kind d = to_bytes (zobj_bytes o)).
    { intros slot e o HG EO.
      destruct (hit m d c LA LBL (ac_pay F) (ac_cfg F) kind HK LR REL WF slot e o HG EO)
        as (bs & pA & A & t & Ho & Eb & EN & EA & INA & SZ & BA & HSRC).
      rewrite Eb, EA. split; [| split; [exact EN| exact HSRC]].
      assert (INAL : In (pA, A, t) (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.In_lib_arenaA; exact INA).
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP INAL) as (G1 & _ & _).
      unfold ab3_addr, ab3_size in G1. cbn [fst snd] in G1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in G1. lia. }
     
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run RNG (stageD (St:=PStateA) (ptr:=aptrA) SC_IO_CAP_A kind)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stageDfA SC_IO_CAP_A kind));
      [intros s0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stageD_runA|].
    cbv beta.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stage_sim hp (ac_pay F) (ac_cfg F) SC_IO_CAP_A kind d c
                  (hsrc_ofA kind d) REL WF ltac:(rewrite <- ECAP0; lia)
                  ltac:(destruct HK as [E|E]; rewrite E; cbv; discriminate)
                  (fun pv H => proj1 (LR_HP_NONE pv) H) HITS) as (SB & SR & SW' & SK).
    rewrite <- ECAP0 in SB, SR. fold P in SB, SR.
    assert (KR : 0 <= kind < 2^31) by (destruct HK as [E|E]; rewrite E; unfold K_RAW, K_ZBUF; lia). clear HK.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stageDf_prstep SC_IO_CAP_A kind d) as PS.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stageDf_bytes SC_IO_CAP_A kind d DI) as FBI.
    rewrite (surjective_pairing (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stageDfA SC_IO_CAP_A kind d)).
    set (inb := fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stageDfA SC_IO_CAP_A kind d)) in *.
    set (d' := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stageDfA SC_IO_CAP_A kind d)) in *.
    set (staged := fst (stage_res c P cap kind (hsrc_ofA kind d))) in *.
    set (vf := snd (stage_res c P cap kind (hsrc_ofA kind d))) in *.
    assert (DI' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d') by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep_dinv; [exact PS| lia| exact DI]).
    pose proof (stage_len c P cap kind (hsrc_ofA kind d) ltac:(lia) ltac:(rewrite E3, E5; lia)) as SL. fold staged in SL.
    assert (LENn : Z.of_nat (length staged) = zlength inb)
      by (rewrite <- SB; unfold to_bytes, zlength; rewrite length_map; reflexivity).
    pose proof SK as (KP & KC & KF & KH & KT & KA & KB & KS & KN & _).
     
    assert (SLD : forall P' n', D <= P' -> P' + n' <= D + cap -> 0 < n' ->
        shz psegsAUS m P' n' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P' n' /\ ExecF.rng RNG P' n' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P' n').
    { intros v n L H N. destruct SLD0 as (S & A & R & W). split; [eapply shz_subL;[exact S|lia..]|].
      split;[eapply asan_win_subL;[exact A|lia..]|]. split;[eapply ExecF.rng_sub;[exact R|lia..]|].
      eapply win_shad_rng_subL;[exact W|lia..]. }
    assert (RDS : ExecF.rng RNG (shadow_of D) (Z.of_nat (nshz D cap))).
    { eapply ExecF.rng_sub;[exact FIMGS| |];rewrite ?shadow_of_div,?ShzArithA.nshz_val by lia;
      unfold SHB;Z.div_mod_to_equations;lia. }
    destruct PEN as (PEN0 & ERRV & SYSC & SBUF & GZB).
    change (wz A_STAGE_BYTES) with (wz A_stgHA.A_STG).
    eapply (StaticStageAU.dsl_stage_specA _ RNG sp (ac_lo F) (V_A F) D cap kind c P m FR fc (hsrc_ofA kind d) jk);
      [ exact AsanCalleeF6a.asan_memcpy_run6aF_ok
      |
      | exact V | exact PB | exact MI | exact PRE | exact STL | exact DCk | exact SHB0 | exact SZV0 | exact SZP0
      | idtac
      | exact RTC
      | exact KR
      | exact HS
      | idtac | exact SP16 | idtac | idtac | idtac | idtac
      | idtac | exact RV0 | exact VIM0 | idtac | exact RP0 | exact PL0
      | idtac | idtac | idtac | idtac
      | idtac
      | idtac
      | exact SLP | exact SLD | exact RDS | exact FIMG | exact FSTKk
      | idtac
      | exact FV | exact FVS
      | idtac | idtac ].
    

    2: (unfold stk_shz0 in SZ0 |- *; unfold StaticCopyAU.STG_STACK;
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZ0]).
    2: lia.
    2: (unfold StaticCopyAU.STG_STACK; lia).
    2: lia.
    2: (unfold StaticCopyAU.STG_STACK, HIGHMEM_LO; lia).
    2: lia.
    2: (right; lia).
    2: (rewrite E1, E2; lia).
    2: lia.
    2: (split;[rewrite ED_io;vm_compute;congruence|lia]).
    2: (clear - AMD;unfold amem_rng in *;destruct AMD as [(A & B)|(A & B)];[left|right];lia).
    2: lia.
    2: (right;lia).
    2: (right;rewrite E1;lia).
    2: (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub;
          [exact FSTKS| lia
          | rewrite !shadow_of_div; unfold SHB; clear - TOP SPHI; Z.div_mod_to_equations; lia]).
    2: (rewrite E1, E2; apply RPG; lia).
    2: (rewrite E1, E2; apply RPG; lia).
     
    unfold StaticCopyAU.stgK. intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 V' PB' MI' ST' BD' MU WM SHB' SZV' SZP' SZS'.
    fold staged vf in V', BD'.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    unfold StaticCopyAU.stgW, StaticCopyAU.STG_STACK in MU.
    set (W := [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (D, D + cap); (sp - (48 + 4096), sp)]) in *.
    set (W0 := [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (sp - (48 + 4096), sp)]).
    assert (MU0 : munch (W0 ++ [(D, D + cap)]) m m').
    { intros x HX. apply MU. subst W W0. apply (proj1 (outside_appA _ _ _)) in HX. cbn [outside] in *. tauto. }
    assert (WA0 : warmA F W0 []).
    { subst W0. apply warmA_cons_V; [lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_SIZE; lia|].
      apply warmA_cons_V; [lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_V_SIZE; lia|].
      apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    assert (SI0 : scr_ivsA LA []) by (intros iv []).
     
    set (m1 := splitmA D (D + cap) m m').
    assert (MU1 : munch W0 m m1) by (apply split_munch_loA; exact MU0).
    assert (WM1 : wmono psegsAUS m m1) by (apply split_wmono_loA; exact WM).
    assert (MUb : munch [(D, D + cap)] m' m1) by (apply split_munch_backA).
    assert (WMb : wmono psegsAUS m' m1) by (apply split_wmono_backA; exact WRIO).
    assert (MI1 : mem_inv psegsAUS m1) by (apply split_mem_invA; [exact MI| exact MI']).
    assert (STH1 : stk psegsAUS m1 sp (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STH| exact MU1| exact WM1|]. subst W0. cbn [disjoint_from].
      unfold VSIZE in VT. repeat split; lia. }
    assert (STL1 : stk psegsAUS m1 (ac_lo F) sp).
    { eapply stk_transport_disjoint; [exact ST'| exact MUb| exact WMb|]. cbn [disjoint_from]. split; [right; lia| exact I]. }
    assert (STF1 : stk psegsAUS m1 (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact STL1| exact STH1| lia]).
    assert (SO1 : stdout_file m1 (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.stdout_file_munchA; [exact SO| exact MU1| exact WM1| |]; subst W0; cbn [disjoint_from];
        repeat split; lia. }
    assert (V1 : VAT psegsAUS m1 (V_A F) vf).
    { unfold VAT in *. eapply rw_cells_transport; [exact V'| exact MUb| exact WMb|]. rewrite vcells_size.
      cbn [disjoint_from]. split; [right; lia| exact I]. }
    assert (SZ1 : stk_shz0 psegsAUS m1 (ac_sp F) ARM_STACK_A).
    { unfold ARM_STACK_A. unfold stk_shz0, shz0, u8ro in SZ0 |- *. eapply bytes_at_transport; [exact SZ0| exact MU1|].
      rewrite repeat_length. rewrite nshz_val by lia. rewrite shadow_of_div. subst W0. cbn [disjoint_from].
      unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in *.
      clear - RV0 ALO ALS AL AH AB47 AAB SPLO SPHI VIM0. Z.div_mod_to_equations. repeat split; lia. }
    assert (SCR1 : scratch_okA m1 d' LA).
    { unfold scratch_okA. rewrite KT. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      destruct (rw_cells_CB_hiS m m1 (A1 + 16) 8192 j1 J1 WM1 ltac:(lia)) as (j1' & J1').
      destruct (rw_cells_CB_hiS m m1 (A2 + 16) 16384 j2 J2 WM1 ltac:(lia)) as (j2' & J2').
      destruct (rw_cells_CB_hiS m m1 (A3 + 16) 32768 j3 J3 WM1 ltac:(lia)) as (j3' & J3').
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1', j2', j3'.
      split; [exact ELA|].
      split; [eapply rw_cells_transport; [exact C1| exact MU1| exact WM1|];
              subst W0; cbn [disjoint_from cells_size csize Nat.add]; repeat split; lia|].
      split; [eapply rw_cells_transport; [exact C2| exact MU1| exact WM1|];
              subst W0; cbn [disjoint_from cells_size csize Nat.add]; repeat split; lia|].
      split; [eapply rw_cells_transport; [exact C3| exact MU1| exact WM1|];
              subst W0; cbn [disjoint_from cells_size csize Nat.add]; repeat split; lia|].
      split; [eapply rw_cells_transport; [exact C4| exact MU1| exact WM1|];
              subst W0; cbn [disjoint_from cells_size csize Nat.add]; repeat split; lia|].
      split; [exact J1'|]. split; [exact J2'| exact J3']. }
    assert (EAR : mv_arena vf = mv_arena c) by (subst vf; apply stage_same_arenaS).
    assert (EHV : mv_h vf = mv_h c) by (subst vf; apply (proj2 (proj2 (proj2 (stage_same_prog _ _ _ _ _))))).
     
    pose proof PS as (pcS & rS & EdS & BdS & RdS).
    assert (DUP : d' = sd_rng (sd_pc d (d_pc d')) (d_rng d')) by (rewrite EdS; destruct d; reflexivity).
    assert (DPC : d_pc d <= d_pc d' <= d_fe d) by (clear - EdS BdS CU1 CU2 CU3;rewrite EdS;destruct d;cbn in *;lia).
    assert (ESTP : d_steps d' = d_steps d) by (rewrite EdS; destruct d; reflexivity).
    assert (GZ' : forall i0 g, (i0 < 16)%N -> h_p (nthN i0 (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g).
    { intros i0 g HI0 HG0. rewrite ESTP. rewrite KH in HG0. exact (GZB i0 g HI0 HG0). }
    assert (SYS1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m1 (zt_sys (d_t d'))).
    { rewrite KT. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sys_cells_imgSAU; [exact SYSC| exact MU1|].
      subst W0; cbn [disjoint_from]; repeat split; lia. }
    assert (SBUF1 : sbufs_cellsA m1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sbufs_cellsA_img; [exact SBUF| exact MU1|].
      subst W0; cbn [disjoint_from]; repeat split; lia. }
     
    assert (MC1 : MemInvAo librep hp AI F RNG d' s m1 vf LA LBL errv).
    { eapply (minvo_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d d' s s m m1 W0 [] c vf LA LBL errv
                MO0 AOK MU1 WM1 WA0 SI0 MI1 STF1 SO1 eq_refl SZ1 SCR1 V1 SR SW' EAR EHV); try eassumption. }
     
    assert (MU2 : munch [(sp - 0, sp); (AddrAUS.d_sc_io, AddrAUS.d_sc_io + 32769)] m1 m').
    { intros x HX. apply (split_munch_hiA D (D + cap) m m'). cbn [outside] in HX |- *. destruct HX as (_ & H2 & _).
      split; [rewrite ED_io; lia| exact I]. }
    assert (WM2 : wmono psegsAUS m1 m') by (apply split_wmono_hiA; exact WM).
    assert (DLAST' : rw_cells psegsAUS m' (D + Z.of_nat (Z.to_nat cap)) [CB 1 (skipn (Z.to_nat cap) junk)]).
    { eapply rw_cells_transport; [exact DLAST| exact MU| exact WM|]. cbn [cells_size csize Nat.add].
      subst W. cbn [disjoint_from]. repeat split; lia. }
    assert (STIO:stk psegsAUS m' D (D+Z.of_nat (Z.to_nat cap))).
    { split;[lia|]. split;[lia|]. intros a H. assert (WX:wview psegsAUS m' (Mem.wa a)<>None).
      { apply WM,WRIO. rewrite Mem.wa_unsigned by lia;lia. } exact (conj WX (writable_readable _ _ WX)). }
    destruct (stk_carve psegsAUS m' D _ (Z.to_nat cap) STIO ltac:(lia)) as [_ [junk' CAPCELLS]].
    replace (D + Z.of_nat (Z.to_nat cap) - Z.of_nat (Z.to_nat cap)) with D in CAPCELLS by lia.
    pose proof (rw_cells_CB_appA m' D (Z.to_nat cap) 1 _ _ CAPCELLS DLAST') as CELLS2.
    assert (E32 : (Z.to_nat cap + 1)%nat = 32769%nat).
    { apply Nat2Z.inj. rewrite Nat2Z.inj_add, Z2Nat.id by lia. rewrite CAPN. vm_compute. reflexivity. }
    rewrite E32 in CELLS2. rewrite ED_io in CELLS2.
    assert (MC' : MemInvAo librep hp AI F RNG d' s m' vf LA LBL errv).
    { eapply (MinvcIoSA.minvo_io_storeA librep hp AI LR_FRAME_S GS_FRAME ACI_DSLC F RNG d' s m1 m' vf LA LBL errv sp 0);
        [exact AOK| exact MC1| lia| lia| lia| exact MU2| exact WM2| exact MI'| exact ST'| exact CELLS2]. }
     
    assert (PR1 : presFA AI F (winVA F) m m1).
    { eapply presF_armA; [exact HP| exact AOK| exact MU1| exact WM1| exact WA0| exact SI0]. }
    assert (PR2 : presFA AI F (winVA F) m1 m').
    { intros a Ha HC.
      assert (NI : ~ (D <= a < D + cap)).
      { intros IN. unfold aclientA in HC.
        destruct HC as [(H1 & _)|[(b & Hb & Hr)|[(b & Hb & Hr & _)|[(H1 & H2)|(a' & Ha' & _ & Ea)]]]].
        - lia.
        - assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
          pose proof (blkA_range AI _ _ _ F LA LBL m _ HP HbL) as (K1 & _ & _).
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in K1. lia.
        - pose proof (FKA _ Hb) as FK.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in FK. lia.
        - apply H2. unfold alib_w. left. lia.
        - subst a. rewrite shadow_of_div in IN. unfold SHB in *.
          assert (Q : 0 <= a' / 8) by (apply Z.div_pos; [destruct Ha' as [Ha'|(b & Hb & Hr)]; [lia|]| lia];
            pose proof (FKA _ Hb) as FK;
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in FK; lia).
          lia. }
      split.
      - apply (split_munch_hiA D (D + cap) m m'). rewrite Mem.wa_unsigned by lia. cbn [outside]. split; [exact NI| exact I].
      - intros X. apply WM2, X. }
    assert (PRA : presFA AI F (winVA F) m m') by (eapply presFA_transA; [exact PR1| exact PR2]).
     
    unfold stageA_post. cbv beta iota.
    exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m', vf.
    split; [rewrite <- LENn; reflexivity|].
    split; [reflexivity|]. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl|].
    split; [exact MC'|]. split; [exact EHV|]. split; [exact EAR|].
    split; [exact DUP|]. split; [exact DPC|]. split; [exact DI'|].
    split; [rewrite <- LENn; lia|]. split; [exact FBI|].
    split;[rewrite SB;exact BD'|].
    split. { eapply munch_weaken; [| exact MU]. subst W. unfold stageWA, STAGE_DEPTH_A.
             intros a Ha; cbn in Ha |- *; lia. }
    split; [exact WM| exact PRA].
  Qed.
End StageIoA.
