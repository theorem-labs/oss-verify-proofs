(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA.  From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA.  From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.  From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.  From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_take. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_hget. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_stageSU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_hsiteSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import stage_siteSA_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKit25SA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_stageSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require BlkFactsKA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation u8DA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteS.u8DA.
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

 
Lemma prstep_mfS : forall (d d' : DS), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep d d' -> d_pc d <= d_fe d ->
  mfA 0 d d'.
Proof.
  intros d d' (pc & r & -> & B & R) LE. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia.
  all: exists []; reflexivity.
Qed.

Section StageA.
  Context {rc : runConstT}.

  

  Lemma rw_cells_CB_hiS : forall (m m' : mem) A n (junk : list byte), rw_cells psegsAS m A [CB n junk] ->
    wmono psegsAS m m' -> AddrAS.img_hi <= A -> exists junk', rw_cells psegsAS m' A [CB n junk'].
  Proof.
    intros m m' A n junk RC WM HI.
    pose proof (stk_of_rw_cells psegsAS m A _ RC) as ST. cbn [cells_size csize] in ST. rewrite Nat.add_0_r in ST.
    assert (ST' : stk psegsAS m' A (A + Z.of_nat n)).
    { destruct ST as (S0 & S1 & S). split; [exact S0|]. split; [exact S1|]. intros a Ha.
      destruct (S a Ha) as [Wa _]. pose proof (WM _ Wa) as Wa'. split; [exact Wa'|].
      unfold Mem.mrd. destruct (m' (Mem.wa a)) as [b|] eqn:E; [exists b; reflexivity|].
      exfalso. unfold wview in Wa'. rewrite E in Wa'.
      rewrite ref_find_segment_none in Wa' by (try rewrite Mem.wa_unsigned by lia; lia). apply Wa'. reflexivity. }
    destruct (stk_carve psegsAS m' A (A + Z.of_nat n) n ST' ltac:(lia)) as [_ (junk' & RC')].
    replace (A + Z.of_nat n - Z.of_nat n) with A in RC' by lia. exists junk'. exact RC'.
  Qed.

  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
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
    h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegsAS m (nthN i ps 0) (to_bytes bs)
    /\ exists p A t, In (p, A, t) (lib_arenaA LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t.









   
  Lemma stage_hitA : forall m (d : DS) c LA LBL PAY CFG kind,
    (kind = K_RAW \/ kind = K_ZBUF) ->
    librep m d (pws c) LA LBL -> vm_rel hp PAY CFG d c -> vm_wf d ->
    forall slot e o, fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.hgetDA kind (snd (choiceDA 3 d))) = Some (slot, e) ->
      h_p e = Some o ->
      exists bs p A t, (o = ZO_raw bs \/ o = ZO_zbuf bs) /\ zobj_bytes o = bs /\ h_n e = zlength bs
        /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.pword slot (mv_h c) = A + 16 /\ In (p, A, t) (lib_arenaA LA)
        /\ 16 + zlength bs <= t /\ bytes_at psegsAS m (A + 16) (to_bytes bs) /\ hsrc_ofA kind d = to_bytes bs.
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















































  Theorem stage_siteSA : stage_siteSA_stmt librep hp AI.
  Proof.
    unfold stage_siteSA_stmt.
    intros F RNG d s m c LA LBL errv sp D i kind FR fc
           x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK FP MO DI PLP HI SCD DR HK SPLO SPHI SP16.
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A, STAGE_DEPTH_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpFrame.SA_DS_FRAME in *.
     
    assert (VT : V_A F + VSIZE <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FK.
      unfold V_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpFrame.SA_V_OFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpFrame.SA_V_SIZE, VSIZE in *. lia. }
     
    assert (VBLK : forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= V_A F \/ V_A F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpFrame.SA_V_SIZE <= ab3_addr b).
    { intros b Hb. destruct VFK as (cf & INF & VSZ).
      destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DJ.
      unfold ab3_addr, ab3_size. cbn in DJ |- *. unfold V_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpFrame.SA_V_OFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpFrame.SA_V_SIZE in *. lia. }
     
    destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as [STL STH].
    assert (FSTKk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ac_lo F) (sp - ac_lo F))
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]).
     
    assert (MC0 : MemInvAc librep hp AI F RNG d s m c)
      by (apply (proj2 (MemInvAc_iff librep hp AI F RNG d s m c)); exists LA, LBL, errv; exact MO0).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.rd_pre_ofA librep hp AI F RNG d s m c AOK MC0 PLP)
      as (WFC & PRE & PB & SHB0 & SZV0 & SZP0 & RV0 & RP0 & VIM0 & PL0).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (vw_cur _ WF) as (CU1 & CU2 & CU3).
     
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
     
    assert (BK0 : AddrAS.img_hi <= Ab) by (clear - BK; lia). clear BK.
    assert (INBL : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb)
                     (LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pb) Ab nb)
        with (to_ablock (pb, Ab, nb)). apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (A_hsiteSA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL) as RPG.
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
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in B11, B21, B31.
    assert (B10 : AddrAS.img_hi <= A1) by (clear - B11; lia). assert (B20 : AddrAS.img_hi <= A2) by (clear - B21; lia).
    assert (B30 : AddrAS.img_hi <= A3) by (clear - B31; lia). clear B11 B21 B31.
     
    remember (Z.of_N (scr_capA i)) as cap eqn:ECAP0.
    assert (SEL : exists (pk : aptrA) (Ak : Z) (jk : list byte) (capk : Z),
        capk = cap /\ D = Ak + 16 /\ In (pk, Ak, 16 + capk) (scr_tailA LA) /\ rw_cells psegsAS m D [CB (Z.to_nat capk) jk]
        /\ 8192 <= capk <= 32768).
    { assert (WZE : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 -> wz x = wz y -> x = y).
      { intros x y Hx Hy E. apply (f_equal bv_unsigned) in E.
        rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit in E by lia. exact E. }
      subst cap. destruct i as [|[|[|i']]]; [| | | clear - HI; lia]; cbn [scr_cellA] in SCD.
      - assert (ED : D = A1 + 16) by (apply WZE; [exact DR| lia| exact (rw_cells_C8_eqHA _ _ _ _ SCD C1)]).
        exists p1, A1, j1, 8192. split; [reflexivity|]. split; [exact ED|].
        split; [rewrite TLE; cbn; tauto|]. split; [rewrite ED; exact J1| lia].
      - assert (ED : D = A2 + 16) by (apply WZE; [exact DR| lia| exact (rw_cells_C8_eqHA _ _ _ _ SCD C2)]).
        exists p2, A2, j2, 16384. split; [reflexivity|]. split; [exact ED|].
        split; [rewrite TLE; cbn; tauto|]. split; [rewrite ED; exact J2| lia].
      - assert (ED : D = A3 + 16) by (apply WZE; [exact DR| lia| exact (rw_cells_C8_eqHA _ _ _ _ SCD C3)]).
        exists p3, A3, j3, 32768. split; [reflexivity|]. split; [exact ED|].
        split; [rewrite TLE; cbn; tauto|]. split; [rewrite ED; exact J3| lia]. }
    destruct SEL as (pk & Ak & jk & capk & ECAP & ED & TLk & DCk & CAPR). subst capk.
     
    assert (KD : (AddrAS.img_hi <= Ak /\ Ak + (16 + cap) <= (SHB - 4096)) \/ (HIGHMEM_LO <= Ak /\ Ak + (16 + cap) <= ATOP)).
    { pose proof (blkA_range AI _ _ _ F LA LBL m _ HP (INL _ TLk)) as (K1 & _ & _).
      unfold ab3_addr, ab3_size in K1. cbn [fst snd] in K1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in K1. exact K1. }
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP (INL _ TLk)) as (_ & _ & K3).
    unfold ab3_addr, ab3_size in K3. cbn [fst snd] in K3.
    assert (K10 : AddrAS.img_hi <= Ak) by (clear - KD; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in KD; lia).
    pose proof KD as KDh. change (id ((AddrAS.img_hi <= Ak /\ Ak + (16 + cap) <= (SHB - 4096))
                                      \/ (HIGHMEM_LO <= Ak /\ Ak + (16 + cap) <= ATOP))) in KDh. clear KD.
    assert (INLk : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pk) Ak (16 + cap)) (LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pk) Ak (16 + cap))
        with (to_ablock (pk, Ak, 16 + cap)). apply In_LBa_l. apply INL. exact TLk. }
    set (S := [(D, D + cap)]).
    assert (SI : scr_ivsA LA S).
    { intros iv [<-|[]]. exists (pk, Ak, 16 + cap). split; [exact TLk|]. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    pose proof (scr_factsA_of AI _ _ _ F LA LBL m S HP SI) as SF.
     
    assert (SLP : forall P' n', mv_prog c <= P' -> P' + n' <= mv_prog c + mv_prog_len c -> 0 < n' ->
       shz psegsAS m P' n' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m P' n'
       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P' n' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG P' n').
    { intros P' n' H1 H2 H3. rewrite E1 in H1, H2. rewrite E2 in H2.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ _ pb Ab nb P' n' HP INBL); lia. }
    assert (SLD : forall P' n', D <= P' -> P' + n' <= D + cap -> 0 < n' ->
       shz psegsAS m P' n' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m P' n'
       /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P' n' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG P' n').
    { intros P' n' H1 H2 H3. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ _ pk Ak (16 + cap) P' n' HP INLk); lia. }
    pose proof (A_hsiteSA.blk_rng_subA AI _ _ _ _ _ pk Ak (16 + cap) D cap HP INLk ltac:(lia) ltac:(lia) ltac:(lia))
      as (RD & RDS).
    set (P := to_bytes (d_prog d)) in *.
     
    assert (HS : forall k p n, hget_res (set_pc c (u8_pc c)) P kind = Some (k, p, n) -> p <> 0 ->
       bytes_at psegsAS m p (hsrc_ofA kind d) /\ Z.of_nat (length (hsrc_ofA kind d)) = n /\ 0 <= p /\ p + n <= ac_lo F
       /\ (D + cap <= p \/ p + n <= D) /\ (p + n <= V_A F \/ V_A F + VSIZE <= p)
       /\ (forall P' n', p <= P' -> P' + n' <= p + n -> 0 < n' ->
             shz psegsAS m P' n' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m P' n'
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P' n' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG P' n')).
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
      destruct (stage_hitA m d c LA LBL (ac_pay F) (ac_cfg F) kind HK LR REL WF slot e o HGeq EO)
        as (bs & pA & A & t & Ho & Eb & EN & EA & INA & SZ & BA & HSRC).
      clear Ho HK.
      rewrite HSRC, PW, EA, EN.
      assert (INAL : In (pA, A, t) (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.In_lib_arenaA; exact INA).
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP INAL) as (G1 & _ & G3).
      unfold ab3_addr, ab3_size in G1, G3. cbn [fst snd] in G1, G3.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in G1.
      assert (G10 : AddrAS.img_hi <= A) by (clear - G1; lia). clear G1.
      assert (INAB : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pA) A t) (LBa F LA LBL)).
      { change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap pA) A t)
          with (to_ablock (pA, A, t)). apply In_LBa_l. exact INAL. }
      unfold zlength in *.
      split; [exact BA|].
      split; [unfold to_bytes; rewrite length_map; reflexivity|].
      split; [lia|]. split; [lia|].
      split. { destruct (sfa_blk _ _ _ _ SF (D, D + cap) (pA, A, t) (or_introl eq_refl)
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact INA)) as [X|X];
               unfold ab3_addr, ab3_size in X; cbn [fst snd] in X; lia. }
      split. { destruct (VBLK _ INAL) as [X|X]; unfold ab3_addr, ab3_size in X; cbn [fst snd] in X;
               unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpFrame.SA_V_SIZE, VSIZE in *; lia. }
      intros P' n' H1 H2 H3. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.BlkFactsKA.blk_factsK AI _ _ _ _ _ pA A t P' n' HP INAB); lia. }
     
    assert (HITS : forall slot e o,
        fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.hgetDA kind (snd (choiceDA 3 d))) = Some (slot, e) ->
        h_p e = Some o ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.pword slot (mv_h c) <> 0
        /\ h_n e = zlength (zobj_bytes o) /\ hsrc_ofA kind d = to_bytes (zobj_bytes o)).
    { intros slot e o HG EO.
      destruct (stage_hitA m d c LA LBL (ac_pay F) (ac_cfg F) kind HK LR REL WF slot e o HG EO)
        as (bs & pA & A & t & Ho & Eb & EN & EA & INA & SZ & BA & HSRC).
      rewrite Eb, EA. split; [| split; [exact EN| exact HSRC]].
      assert (INAL : In (pA, A, t) (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hsiteSA.In_lib_arenaA; exact INA).
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP INAL) as (G1 & _ & _).
      unfold ab3_addr, ab3_size in G1. cbn [fst snd] in G1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in G1. lia. }
     
    eapply (A_hsiteSA.implMDA_run RNG (stageD (St:=PStateA) (ptr:=aptrA) (scr_capA i) kind)
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stageDfA (scr_capA i) kind));
      [intros s0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stageD_runA|].
    cbv beta.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stage_sim hp (ac_pay F) (ac_cfg F) (scr_capA i) kind d c
                  (hsrc_ofA kind d) REL WF ltac:(rewrite <- ECAP0; lia)
                  ltac:(destruct HK as [E|E]; rewrite E; cbv; discriminate)
                  (fun pv H => proj1 (LR_HP_NONE pv) H) HITS) as (SB & SR & SW' & SK).
    rewrite <- ECAP0 in SB, SR. fold P in SB, SR.
    assert (KR : 0 <= kind < 2^31) by (destruct HK as [E|E]; rewrite E; unfold K_RAW, K_ZBUF; lia). clear HK.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stageDf_prstep (scr_capA i) kind d) as PS.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stageDf_bytes (scr_capA i) kind d DI) as FBI.
    rewrite (surjective_pairing (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stageDfA (scr_capA i) kind d)).
    set (inb := fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stageDfA (scr_capA i) kind d)) in *.
    set (d' := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKitM1SA.stageDfA (scr_capA i) kind d)) in *.
    set (staged := fst (stage_res c P cap kind (hsrc_ofA kind d))) in *.
    set (vf := snd (stage_res c P cap kind (hsrc_ofA kind d))) in *.
    assert (MF : mfA 0 d d') by (apply prstep_mfS; [exact PS| lia]).
    assert (DI' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d') by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmKit25SA.prstep_dinv; [exact PS| lia| exact DI]).
    pose proof (stage_len c P cap kind (hsrc_ofA kind d) ltac:(lia) ltac:(rewrite E3, E5; lia)) as SL. fold staged in SL.
    assert (LENn : Z.of_nat (length staged) = zlength inb)
      by (rewrite <- SB; unfold to_bytes, zlength; rewrite length_map; reflexivity).
    pose proof SK as (KP & KC & KF & KH & KT & KA & KB & KS & KN & _).
     
    destruct PEN as (PEN0 & ERRV & SYSC & SBUF & GZB & ASTR).
    assert (ERES : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_stageSA.stage_resA c P cap kind (hsrc_ofA kind d)
                   = stage_res c P cap kind (hsrc_ofA kind d)) by reflexivity.
    assert (SLP0 := SLP (mv_prog c) (mv_prog_len c) ltac:(lia) ltac:(lia) ltac:(rewrite E2; unfold zlength in *; lia)).
    assert (SLD0 := SLD D cap ltac:(lia) ltac:(lia) ltac:(lia)).
    change (wz A_STAGE_BYTES) with (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_stageSA.A_STAGE_W).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_stageSA.A_dsl_stage_specA
                x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc RNG sp (V_A F) D c P cap kind (ac_lo F) jk
                (hsrc_ofA kind d) m x5 x6 x7 x14 x15 x16 x17 x28 x29 x30 x31
                PRE KR _ SP16 _ _ _ _ _ _ _ _ _ _ V PB MI STL DCk _ _ _ SHB0 SZV0 SZP0 (proj1 SLD0) _
                (proj1 (proj2 SLP0)) (proj1 (proj2 SLD0)) RTC RV0 RP0 _ VIM0 FSTKk FIMG FV FVS
                (proj1 (proj2 (proj2 SLP0))) _ (proj1 (proj2 (proj2 SLD0))) _
                (proj2 (proj2 (proj2 SLP0))) (proj2 (proj2 (proj2 SLD0))) _).
      -   lia.
      -   lia.
      -   unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_stageSA.A_STAGE_BAND; lia.
      -   lia.
      -   right. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_stageSA.A_STAGE_BAND; lia.
      -   rewrite E1, E2; unfold zlength in *; lia.
      -   lia.
      -   lia.
      -  
        destruct (VBLK _ (INL _ TLk)) as [X|X]; unfold ab3_addr, ab3_size in X; cbn [fst snd] in X; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpFrame.SA_V_SIZE, VSIZE in *; lia.
      -   left. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_stageSA.A_STAGE_BAND; lia.
      -  
        destruct (sfa_blk _ _ _ _ SF (D, D + cap) (pb, Ab, nb) (or_introl eq_refl) ltac:(apply in_or_app; left; exact INB)) as [X|X];
          unfold ab3_addr, ab3_size in X; cbn [fst snd] in X; rewrite E1, E2; unfold zlength in *; lia.
      -  
        intros k p n HG PNZ. destruct (HS k p n HG PNZ) as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
        split; [exact B1|]. split; [exact B2|]. split; [lia|]. split; [lia|]. split; [left; lia|].
        intros N0. exact (B7 p n ltac:(lia) ltac:(lia) N0).
      -   rewrite E2; unfold zlength in *; lia.
      -   left; lia.
      -  
        unfold stk_shz0 in SZ0. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub psegsAS m (ac_sp F - 131072) 131072);
          [lia| lia| lia| lia| lia| exact SZ0].
      -   unfold id, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in KDh; unfold amem_rng, SHB, HIGHMEM_LO; lia.
      -   rewrite E1, E2; apply RPG; lia.
      -  
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FSTKS| |];
          rewrite ?shadow_of_div; unfold SHB in *; clear - TOP SPHI SPLO AB47 ALO ALS; Z.div_mod_to_equations; lia.
      -  
        intros x Hx. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RDS| |];
          rewrite ?shadow_of_div; unfold nshz, SHB in *; rewrite ?Z.shiftr_div_pow2 in * by lia; Z.div_mod_to_equations; lia. }
     
    intros ms' (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & junk' & m' & EMS & MU & WM & MI' & V' & PB'
                & ST' & BD').
    rewrite ERES in EMS, V', BD'. fold staged vf in EMS, V', BD'. subst ms'.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_stageSA.A_stageW in MU.
    set (W := [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (D, D + cap); (sp - 2304, sp)]) in *.
    assert (WA : warmA F W S).
    { subst W S. apply warmA_cons_V; [lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpFrame.SA_V_SIZE; lia|]. apply warmA_cons_V; [lia| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpFrame.SA_V_SIZE; lia|].
      apply warmA_cons_scr; [left; reflexivity|]. apply warmA_cons_stk; [lia| lia|]. apply warmA_nil. }
    assert (STH' : stk psegsAS m' sp (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STH| exact MU| exact WM|]. subst W. cbn [disjoint_from].
      unfold VSIZE in VT. repeat split; lia. }
    assert (STF' : stk psegsAS m' (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact ST'| exact STH'| lia]).
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply A_hsiteSA.stdout_file_munchA; [exact SO| exact MU| exact WM| |]; subst W; cbn [disjoint_from];
        repeat split; lia. }
    assert (SZS2 : stk_shz0 psegsAS m' (ac_sp F) 131072).
    { unfold stk_shz0, shz0, u8ro in SZ0 |- *. eapply bytes_at_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
      rewrite nshz_val by lia. rewrite shadow_of_div. subst W. cbn [disjoint_from].
      unfold amem_rng, VSIZE, SHB, HIGHMEM_LO in *.
      unfold id in KDh.
      clear - RV0 KDh ED CAPR ALO ALS AL AH AB47 AAB SPLO SPHI VIM0. Z.div_mod_to_equations. repeat split; lia. }
    assert (SCR' : scratch_okA m' d' LA).
    { unfold scratch_okA. rewrite KT. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      destruct (rw_cells_CB_hiS m m' (A1 + 16) 8192 j1 J1 WM ltac:(lia)) as (j1' & J1').
      destruct (rw_cells_CB_hiS m m' (A2 + 16) 16384 j2 J2 WM ltac:(lia)) as (j2' & J2').
      destruct (rw_cells_CB_hiS m m' (A3 + 16) 32768 j3 J3 WM ltac:(lia)) as (j3' & J3').
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1', j2', j3'.
      split; [exact ELA|].
      split; [eapply rw_cells_transport; [exact C1| exact MU| exact WM|];
              subst W; cbn [disjoint_from cells_size csize Nat.add]; repeat split; lia|].
      split; [eapply rw_cells_transport; [exact C2| exact MU| exact WM|];
              subst W; cbn [disjoint_from cells_size csize Nat.add]; repeat split; lia|].
      split; [eapply rw_cells_transport; [exact C3| exact MU| exact WM|];
              subst W; cbn [disjoint_from cells_size csize Nat.add]; repeat split; lia|].
      split; [eapply rw_cells_transport; [exact C4| exact MU| exact WM|];
              subst W; cbn [disjoint_from cells_size csize Nat.add]; repeat split; lia|].
      split; [exact J1'|]. split; [exact J2'| exact J3']. }
    assert (EAR : mv_arena vf = mv_arena c) by (subst vf; apply stage_same_arenaS).
    assert (EHV : mv_h vf = mv_h c) by (subst vf; apply (proj2 (proj2 (proj2 (stage_same_prog _ _ _ _ _))))).
     
    pose proof PS as (pcS & rS & EdS & BdS & RdS).
    assert (DUP : d' = sd_rng (sd_pc d (d_pc d')) (d_rng d')) by (rewrite EdS; destruct d; reflexivity).
    assert (DPC : d_pc d <= d_pc d' <= d_fe d) by (rewrite EdS; destruct d; cbn in *; lia).
    assert (ESTP : d_steps d' = d_steps d) by (rewrite EdS; destruct d; reflexivity).
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (zt_sys (d_t d'))).
    { rewrite KT. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sys_cells_imgSA; [exact SYSC| exact MU|]. subst W; cbn [disjoint_from]; repeat split; lia. }
    assert (SBUF' : sbufs_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sbufs_cellsA_img; [exact SBUF| exact MU|]. subst W; cbn [disjoint_from]; repeat split; lia. }
    assert (GZ' : forall i0 g, (i0 < 16)%N -> h_p (nthN i0 (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g).
    { intros i0 g HI0 HG0. rewrite ESTP. rewrite KH in HG0. exact (GZB i0 g HI0 HG0). }
    assert (MC' : MemInvAo librep hp AI F RNG d' s m' vf LA LBL errv).
    { eapply (minvo_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d d' s s m m' W S c vf LA LBL errv
                MO0 AOK MU WM WA SI MI' STF' SO' eq_refl SZS2 SCR' V' SR SW' EAR EHV); try eassumption. }
    assert (PRA : presFA AI F (winVA F) m m') by (eapply presF_armA; eassumption).
     
    unfold stageA_post. cbv beta iota.
    exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m', vf.
    split; [rewrite <- LENn; reflexivity|].
    split; [reflexivity|]. split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl|].
    split; [exact MC'|]. split; [exact EHV|]. split; [exact EAR|].
    split; [exact DUP|]. split; [exact DPC|]. split; [exact DI'|].
    split; [rewrite <- LENn; lia|]. split; [exact FBI|].
    split. { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.SysStep.rw_cells_bytes_at _ _ _ _ BD') as BA. cbn [cells_bytes] in BA. rewrite SB.
              
             apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_app in BA. exact (proj1 BA). }
    split. { eapply munch_weaken; [| exact MU]. subst W. unfold stageWA, STAGE_DEPTH_A.
             intros a Ha; cbn in Ha |- *; lia. }
    split; [exact WM| exact PRA].
  Qed.
End StageA.
