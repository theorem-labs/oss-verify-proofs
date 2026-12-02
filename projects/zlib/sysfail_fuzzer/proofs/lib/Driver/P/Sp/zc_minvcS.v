(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib PA_minv PA_minvR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LawTsysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition zcXS (dst dcap dlc slc : Z) (a : Z) : Prop :=
  (dst <= a < dst + dcap) \/ (dlc <= a < dlc + 8) \/ (slc <> 0 /\ slc <= a < slc + 8) \/ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12).

 
Lemma tail4_eqS : forall {A : Type} (l l' : list A) (a b c e a' b' c' e' : A),
  l ++ [a; b; c; e] = l' ++ [a'; b'; c'; e'] -> l = l' /\ a = a' /\ b = b' /\ c = c' /\ e = e'.
Proof.
  intros A l l' a b c e a' b' c' e' H.
  replace (l ++ [a; b; c; e]) with ((((l ++ [a]) ++ [b]) ++ [c]) ++ [e]) in H by (rewrite <- !app_assoc; reflexivity).
  replace (l' ++ [a'; b'; c'; e']) with ((((l' ++ [a']) ++ [b']) ++ [c']) ++ [e']) in H by (rewrite <- !app_assoc; reflexivity).
  apply app_inj_tail in H as [H E4]. apply app_inj_tail in H as [H E3]. apply app_inj_tail in H as [H E2].
  apply app_inj_tail in H as [H E1]. tauto.
Qed.

 
Lemma scr_tail4S : forall (LA0 : list block) b4 b3 b2 b1, scr_tail (LA0 ++ [b4; b3; b2; b1]) = [b3; b2; b1].
Proof.
  intros LA0 b4 b3 b2 b1. unfold scr_tail. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
  rewrite skipn_app, skipn_all2 by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia. reflexivity.
Qed.

 
Lemma cs_CB8192S : forall j : list byte, Z.of_nat (cells_size [CB 8192 j]) = 8192. Proof. intros j. vm_compute. reflexivity. Qed.
Lemma cs_CB32768S : forall j : list byte, Z.of_nat (cells_size [CB 32768 j]) = 32768. Proof. intros j. vm_compute. reflexivity. Qed.
Lemma z16384S : Z.of_nat 16384 = 16384. Proof. vm_compute. reflexivity. Qed.
Lemma n16384S : Z.to_nat 16384 = 16384%nat. Proof. vm_compute. reflexivity. Qed.

 
Lemma rclient_range_subS : forall LB SP A n A' n', rclient_range LB SP A n -> A <= A' -> A' + n' <= A + n -> rclient_range LB SP A' n'.
Proof.
  intros LB SP A n A' n' R H1 H2. unfold rclient_range in *.
  destruct R as [R|[R|(b & Hb & R1 & R2)]]; [left; lia| right; left; lia| right; right; exists b; split; [exact Hb| lia]].
Qed.

Section ZcMinvcS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawS librep.
  Hypothesis LR_TSYS : LawTsysS.LR_TSYS_lawS librep.

   
  Lemma scr_apartS : forall st (LB LA LBL LA0 : list block) m b4 b3 b2 b1,
    RHEAP st (LB ++ LA ++ LBL) m -> LA = LA0 ++ [b4; b3; b2; b1] ->
    (blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1)
    /\ (blk_addr b3 + blk_size b3 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b3).
  Proof.
    intros st LB LA LBL LA0 m b4 b3 b2 b1 HP ELA.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (ND4 : List.NoDup (map blk_id [b4; b3; b2; b1])).
    { rewrite ELA, !map_app in ND. apply NoDup_app_remove_l in ND. apply NoDup_app_remove_r in ND.
      apply NoDup_app_remove_l in ND. exact ND. }
    cbn [map] in ND4.
    apply NoDup_cons_iff in ND4 as [_ ND3]. apply NoDup_cons_iff in ND3 as [N3 ND2]. apply NoDup_cons_iff in ND2 as [N2 _].
    assert (IN : forall b, In b [b4; b3; b2; b1] -> In b (LB ++ LA ++ LBL)).
    { intros b Hb. apply in_or_app. right. apply in_or_app. left. rewrite ELA. apply in_or_app. right. exact Hb. }
    split.
    - assert (NE : blk_id b1 <> blk_id b2) by (intros E; apply N2; rewrite E; cbn; tauto).
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (IN b1 ltac:(cbn; tauto)) (IN b2 ltac:(cbn; tauto)) NE);
        [left| right]; assumption.
    - assert (NE : blk_id b3 <> blk_id b2) by (intros E; apply N3; rewrite E; cbn; tauto).
      destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (IN b3 ltac:(cbn; tauto)) (IN b2 ltac:(cbn; tauto)) NE);
        [left| right]; assumption.
  Qed.

   
  Lemma arena_chain_cellS : forall m head ar LA b A sz, arena_chain psegsS m head ar LA -> In (b, A, sz) LA ->
    exists nx, rw_cells psegsS m A [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 sz)].
  Proof.
    intros m head ar. revert head. induction ar as [|[b0 t] ar IH]; intros head [|[[b' A'] sz'] LA] b A sz CH Hin; cbn in CH, Hin;
      try contradiction.
    destruct CH as (Eb & Es & Eh & A0 & T & nx & CELLS & CH'). destruct Hin as [E|Hin].
    - injection E as E1 E2 E3. subst. exists nx. exact CELLS.
    - exact (IH nx LA b A sz CH' Hin).
  Qed.

   
  Lemma zc_pad0S : forall m head ar LA b A, arena_chain psegsS m head ar LA -> In (b, A, 8208) LA ->
    bytes_at psegsS m (A + 16 - 4) (to_bytes [0; 0; 0; 0]).
  Proof.
    intros m head ar LA b A CH IN.
    destruct (arena_chain_cellS _ _ _ _ _ _ _ CH IN) as (nx & CC).
    pose proof (proj1 (rw_cells_app psegsS m A [C8 (Z_to_bv 64 nx)] [C8 (Z_to_bv 64 8208)]) CC) as [_ CS2].
    change (Z.of_nat (cells_size [C8 (Z_to_bv 64 nx)])) with 8 in CS2.
    pose proof (rw_cells_bytes_at _ _ _ _ CS2) as ZB2.
    replace (cells_bytes [C8 (Z_to_bv 64 8208)]) with (to_bytes [16; 32; 0; 0] ++ to_bytes [0; 0; 0; 0]) in ZB2
      by (vm_compute; repeat first [apply bv_eq; vm_compute; reflexivity | f_equal]).
    apply bytes_at_app in ZB2. destruct ZB2 as [_ ZB2].
    replace (A + 8 + Z.of_nat (length (to_bytes [16; 32; 0; 0]))) with (A + 16 - 4) in ZB2 by (cbn; clear; lia).
    exact ZB2.
  Qed.

  

  Lemma zc_scoutS : forall LB SP (X : Z -> Prop) m m' (D dcap : Z) (N k1 k2 : nat) (j bs1 bs2 : list byte),
    rpres LB SP X m m' -> rw_cells psegsS m D [CB N j] -> rclient_range LB SP D (Z.of_nat N) ->
    (forall a, D + dcap <= a < D + Z.of_nat N -> ~ X a) -> 0 <= dcap -> (Z.to_nat dcap <= N)%nat ->
    rw_cells psegsS m' D [CB k1 bs1; CB k2 bs2] -> (k1 + k2)%nat = Z.to_nat dcap ->
    exists j', rw_cells psegsS m' D [CB N j'].
  Proof.
    intros LB SP X m m' D dcap N k1 k2 j bs1 bs2 PR J RC NX D0 KD DST KS.
    assert (ESUM : sum_nat [Z.to_nat dcap; (N - Z.to_nat dcap)%nat] = N) by (cbn [sum_nat]; lia).
    pose proof (rw_cells_split_CB psegsS m D [] N j [] [Z.to_nat dcap; (N - Z.to_nat dcap)%nat] J ESUM) as JS.
    cbn [mk_CB_cells app] in JS.
    lazymatch type of JS with rw_cells _ _ _ (CB _ _ :: CB _ ?h :: _) => set (hi := h) in JS end.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) JS) as [_ JH]. clear JS.
    cbn [cells_size csize Nat.add] in JH. rewrite ?Nat.add_0_r in JH.
    assert (JH' : rw_cells psegsS m' (D + Z.of_nat (Z.to_nat dcap)) [CB (N - Z.to_nat dcap) hi]).
    { eapply rpres_rw_cells; [exact PR| exact JH| |].
      - eapply rclient_range_subS; [exact RC| lia| cbn [cells_size csize]; lia].
      - intros a Ha. cbn [cells_size csize] in Ha. apply NX. lia. }
    assert (JH2 : rw_cells psegsS m' (D + Z.of_nat (cells_size [CB k1 bs1; CB k2 bs2])) [CB (N - Z.to_nat dcap) hi]).
    { replace (D + Z.of_nat (cells_size [CB k1 bs1; CB k2 bs2])) with (D + Z.of_nat (Z.to_nat dcap)) by (cbn [cells_size csize]; lia).
      exact JH'. }
    pose proof (proj2 (rw_cells_app psegsS m' D [CB k1 bs1; CB k2 bs2] [CB (N - Z.to_nat dcap) hi]) (conj DST JH2)) as J3C.
    cbn [app] in J3C.
    pose proof (rw_cells_merge psegsS m' D [] [CB k1 bs1; CB k2 bs2; CB (N - Z.to_nat dcap) hi] [] J3C) as JM.
    cbn [cells_size csize cells_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes app Nat.add] in JM.
    rewrite !app_nil_r, !Nat.add_0_r in JM.
    replace (k1 + (k2 + (N - Z.to_nat dcap)))%nat with N in JM by lia.
    eexists. exact JM.
  Qed.

   
  Lemma zc_preS : forall F (d : DS) st m c,
    sactx_ok F -> MemInvSc librep hp F d st m c ->
    exists LA LBL,
      MemInvScNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) /\ librep m d (pws c) LA LBL
      /\ RHEAP st (ac_lb F ++ LA ++ LBL) m /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m d
      /\ rw_cells psegsS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]
      /\ Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried /\ rauxv_ok m (ac_ab F) /\ mem_inv psegsS m
      /\ stk psegsS m (ac_lo F) (ac_sp F - S_DS_FRAME) /\ ATOP <= ac_lo F /\ ac_lo F + 32768 <= ac_sp F - S_DS_FRAME
      /\ ac_sp F - S_DS_FRAME <= ac_ab F /\ ac_ab F <= 2^47 /\ (ac_sp F - S_DS_FRAME) mod 16 = 0
      /\ 0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d < 2^31 /\ Forall (fun b => 0 <= b < 256) (d_cfg d)
      /\ prelro_cells0 m.
  Proof.
    intros F d st m c AOK MC.
    destruct (proj1 (MemInvSc_NL librep hp F d st m c) MC) as (LA & LBL & NL & LR).
    exists LA, LBL. split; [exact NL|]. split; [exact LR|].
    destruct NL as (V & REL & WF & CH & SC & HP & BRK & AEF & SOF & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB &
                    MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    unfold ARM_STACK_S, S_TR_FRAME in ALO, AAB.
    split; [exact HP|]. split; [exact AEF|]. split; [exact ERR|]. split; [exact BRK|]. split; [exact AUX|].
    split; [exact MEMI|].
    split.
    { destruct (stk_split psegsS m (ac_lo F) (ac_sp F - S_DS_FRAME) (ac_sp F) ST ltac:(unfold S_DS_FRAME in *; lia)) as [X _].
      exact X. }
    split; [exact CE|]. split; [lia|]. split; [unfold S_DS_FRAME in *; lia|]. split; [exact AB47|].
    split; [unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity|].
    split; [exact (vw_sched32 _ WF)|]. split; [exact (vw_alloc_n _ WF)|]. split; [exact (vw_cfg _ WF)|].
    exact PRE.
  Qed.

  

  Lemma zc_closeS : forall F (d d' : DS) st st' m m' (c : vmc) LA LBL (e' n' dcap dlc slc : Z) (k1 k2 : nat)
      (bs1 bs2 : list byte) (LA0 : list block) (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z) (wl ws : word),
    sactx_ok F ->
    MemInvScNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
     
    0 <= dcap <= 16384 ->
    ac_sp F - S_DS_FRAME <= dlc -> dlc + 8 <= ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF ->
    (slc = 0 \/ (ac_sp F - S_DS_FRAME <= slc /\ slc + 8 <= ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF)) ->
     
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - S_DS_FRAME) (zcXS (A2 + 16) dcap dlc slc) m m' ->
    RHEAP st' (ac_lb F ++ LA ++ LBL) m' -> Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried -> ps_so st' = ps_so st ->
    d' = sd_alloc_n (sd_t d (DslZlibS.zt_set_errno (d_t d) e')) n' -> 0 <= n' < 2^31 ->
    aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d' -> mem_inv psegsS m' -> stk psegsS m' (ac_lo F) (ac_sp F - S_DS_FRAME) ->
    rw_cells psegsS m' RERRNO [C4 (Z_to_bv 64 e')] -> rauxv_ok m' (ac_ab F) ->
    rw_cells psegsS m' (A2 + 16) [CB k1 bs1; CB k2 bs2] -> (k1 + k2)%nat = Z.to_nat dcap ->
    rw_cells psegsS m' dlc [C8 wl] -> (slc <> 0 -> rw_cells psegsS m' slc [C8 ws]) ->
    - 2 ^ 31 <= e' < 2 ^ 31 ->
    MemInvSc librep hp F d' st' m' c /\ presS F (winArmS F) m m'.
  Proof.
    intros F d d' st st' m m' c LA LBL e' n' dcap dlc slc k1 k2 bs1 bs2 LA0 p1 p2 p3 p4 A1 A2 A3 A4 wl ws
           AOK MI LR ELA DCR DL1 DL2 SLR PR HP' CB' HSO ED NR AEF' MI' ST' ERR' AUX' DST' KS DLC' SLC' ERG.
    destruct MI as (V & REL & WF & CH & SC & HP & BRK & AEF & SOF & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB &
                    MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_S, S_TR_FRAME in ALO, AAB.
     
    assert (EP : d_prog d' = d_prog d) by (subst d'; reflexivity).
    assert (EC : d_cfg d' = d_cfg d) by (subst d'; reflexivity).
    assert (EA : d_arena d' = d_arena d) by (subst d'; reflexivity).
    assert (EH : d_h d' = d_h d) by (subst d'; reflexivity).
    assert (EB : d_blocks d' = d_blocks d) by (subst d'; reflexivity).
    assert (EST : d_steps d' = d_steps d) by (subst d'; reflexivity).
    assert (EE : DslZlibS.zt_errno (d_t d') = e') by (subst d'; reflexivity).
    assert (ESY : DslZlibS.zt_sys (d_t d') = DslZlibS.zt_sys (d_t d)) by (subst d'; reflexivity).
     
    destruct SC as (T1 & T2 & T3 & T4 & LA0' & q1 & q2 & q3 & q4 & A1' & A2' & A3' & A4' & j1 & j2 & j3 & ELA' & SCS & J1 & J2 & J3).
    rewrite ELA in ELA'. apply tail4_eqS in ELA' as (_ & E4 & E3 & E2 & E1).
    apply pair_equal_spec in E4 as [E4 _]. apply pair_equal_spec in E4 as [<- <-].
    apply pair_equal_spec in E3 as [E3 _]. apply pair_equal_spec in E3 as [<- <-].
    apply pair_equal_spec in E2 as [E2 _]. apply pair_equal_spec in E2 as [<- <-].
    apply pair_equal_spec in E1 as [E1 _]. apply pair_equal_spec in E1 as [<- <-].
    assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app. right. apply in_or_app. left. rewrite ELA. apply in_or_app. right. repeat first [apply in_eq | apply in_cons]. }
    assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app. right. apply in_or_app. left. rewrite ELA. apply in_or_app. right. repeat first [apply in_eq | apply in_cons]. }
    assert (IN3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app. right. apply in_or_app. left. rewrite ELA. apply in_or_app. right. repeat first [apply in_eq | apply in_cons]. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1) as (R11 & R12 & R13 & R14 & R15).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2) as (R21 & R22 & R23 & R24 & R25).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN3) as (R31 & R32 & R33 & R34 & R35).
    cbn [blk_addr blk_size fst snd] in R11, R12, R13, R14, R15, R21, R22, R23, R24, R25, R31, R32, R33, R34, R35.
    destruct (scr_apartS st (ac_lb F) LA LBL LA0 m _ _ _ _ HP ELA) as [SEP12 SEP32].
    cbn [blk_addr blk_size fst snd] in SEP12, SEP32.
     
    set (Sd := [(A2 + 16, A2 + 16 + dcap)]).
    assert (SI : scr_ivs LA Sd).
    { intros iv Hiv. subst Sd. destruct Hiv as [<-|[]]. exists (p2, A2, 16400). rewrite ELA, scr_tail4S.
      split; [solve [repeat first [apply in_eq | apply in_cons] | cbn; tauto]|]. cbn [blk_addr blk_size fst snd]. lia. }
    assert (LOHI : ac_lo F <= ac_sp F) by (unfold S_DS_FRAME in *; lia).
    assert (PRA : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - S_DS_FRAME) (armX (ac_lo F) (ac_sp F) Sd) m m').
    { eapply rpres_weaken; [exact PR| lia| intros b Hb; exact Hb|].
      intros a X. unfold zcXS in X. unfold armX. destruct X as [X|[X|[X|X]]].
      - right. left. exists (A2 + 16, A2 + 16 + dcap). split; [subst Sd; apply in_eq| cbn [fst snd]; clear - X; lia].
      - left. left. clear - X DL1 DL2 ALO. lia.
      - destruct SLR as [SLR|SLR]; [clear - X SLR; lia|]. left. left. clear - X SLR ALO. lia.
      - right. right. exact X. }
     
    assert (V' : VAT psegsS m' (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rpres_rw_cells; [exact PR| exact V| |].
      - unfold rclient_range. left. unfold S_V_OFF, S_DS_FRAME. lia.
      - intros a Ha X. rewrite vcells_size in Ha. unfold zcXS in X. unfold VSIZE, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF, PAEF_BLOCK in *.
        destruct X as [X|[X|[X|X]]]; destruct SLR as [SLR|SLR];
          first [clear - Ha X SLR DCR DL1 DL2 A16 CE ALO AAB AB47 AL AH R21 R22 R23 R24 R25; lia | lia]. }
     
    assert (ST2 : stk psegsS m' (ac_lo F) (ac_sp F)).
    { pose proof (stk_of_rw_cells psegsS m' dlc [C8 wl] DLC') as SDL.
      destruct ST' as (L0 & L1 & LL). destruct ST as (M0 & M1 & MM).
      split; [exact L0|]. split; [exact M1|]. intros a Ha.
      destruct (Z_lt_le_dec a (ac_sp F - S_DS_FRAME)) as [Lo|Hi]; [apply LL; lia|].
      assert (CASE : (dlc <= a < dlc + 8) \/ (slc <> 0 /\ slc <= a < slc + 8)
                     \/ (~ (dlc <= a < dlc + 8) /\ ~ (slc <> 0 /\ slc <= a < slc + 8))) by (clear; lia).
      destruct CASE as [C|[C|[C1 C2]]].
      - destruct SDL as (_ & _ & SD). apply SD. cbn [cells_size csize Nat.add]. lia.
      - pose proof (stk_of_rw_cells psegsS m' slc [C8 ws] (SLC' (proj1 C))) as SSL. destruct SSL as (_ & _ & SS).
        apply SS. cbn [cells_size csize Nat.add]. lia.
      - assert (NX : ~ zcXS (A2 + 16) dcap dlc slc a).
        { unfold zcXS, PAEF_BLOCK. intros [X|[X|[X|X]]];
            [clear - X Hi R24 CE ALO DCR; lia| exact (C1 X)| exact (C2 X)| clear - X Hi CE AL ALO; lia]. }
        destruct (PR a ltac:(clear - Ha CE AL AAB AB47; lia) ltac:(unfold rclient_addr; left; clear - Hi; lia) NX) as [E W].
        destruct (MM a ltac:(clear - Ha; lia)) as [Wm (bb & Hb)]. split; [apply W; exact Wm|]. exists bb. unfold mrd in *. rewrite E. exact Hb. }
     
    assert (J2' : exists j2', rw_cells psegsS m' (A2 + 16) [CB 16384 j2']).
    { eapply (zc_scoutS (ac_lb F ++ LA ++ LBL) (ac_sp F - S_DS_FRAME) (zcXS (A2 + 16) dcap dlc slc) m m' (A2 + 16) dcap
                16384 k1 k2 j2 bs1 bs2 PR J2); [ | | clear - DCR; lia | rewrite <- n16384S; clear - DCR; lia | exact DST' | exact KS ].
      - unfold rclient_range. right. right. exists (p2, A2, 16400). split; [exact IN2|]. rewrite z16384S.
        cbn [blk_addr blk_size fst snd]. clear; lia.
      - intros a Ha X. rewrite z16384S in Ha. unfold zcXS, PAEF_BLOCK in X.
        destruct X as [X|[X|[X|X]]]; destruct SLR as [SLR|SLR]; clear - Ha X SLR DCR DL1 R24 R25 CE ALO AL; lia. }
    destruct J2' as (j2' & J2').
    assert (ETI : DslZlibS.zt_in_ok (d_t d') = DslZlibS.zt_in_ok (d_t d)) by (subst d'; reflexivity).
    assert (ETO : DslZlibS.zt_out_ok (d_t d') = DslZlibS.zt_out_ok (d_t d)) by (subst d'; reflexivity).
    assert (ETD : DslZlibS.zt_dict_ok (d_t d') = DslZlibS.zt_dict_ok (d_t d)) by (subst d'; reflexivity).
    assert (ETW : DslZlibS.zt_win_ok (d_t d') = DslZlibS.zt_win_ok (d_t d)) by (subst d'; reflexivity).
    assert (SC' : scratch_ok m' d' LA).
    { unfold scratch_ok. rewrite ETI, ETO, ETD, ETW.
      split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2', j3. split; [exact ELA|].
      split.
      { eapply (statics_ptrs_R (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) Sd st (ac_lb F) LA LBL m m' HP SI CE LOHI PRA);
          [exact SCS| cbn; lia]. }
      split.
      { eapply rpres_rw_cells; [exact PR| exact J1| |].
        - unfold rclient_range. right. right. exists (p1, A1, 8208). split; [exact IN1|].
          rewrite cs_CB8192S. cbn [blk_addr blk_size fst snd]. clear; lia.
        - intros a Ha X. rewrite cs_CB8192S in Ha. unfold zcXS, PAEF_BLOCK in X.
          destruct X as [X|[X|[X|X]]]; destruct SLR as [SLR|SLR]; clear - Ha X SLR SEP12 DCR DL1 R14 R15 CE ALO AL; lia. }
      split; [exact J2'|].
      eapply rpres_rw_cells; [exact PR| exact J3| |].
      - unfold rclient_range. right. right. exists (p3, A3, 32784). split; [exact IN3|].
        rewrite cs_CB32768S. cbn [blk_addr blk_size fst snd]. clear; lia.
      - intros a Ha X. rewrite cs_CB32768S in Ha. unfold zcXS, PAEF_BLOCK in X.
        destruct X as [X|[X|[X|X]]]; destruct SLR as [SLR|SLR]; clear - Ha X SLR SEP32 DCR DL1 R34 R35 CE ALO AL; lia. }
     
    assert (LR1 : librep m' d (pws c) LA LBL).
    { eapply (librep_R librep LR_FRAME_S (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) Sd st (ac_lb F) LA LBL m m' HP SI CE LOHI PRA);
        [exact LR| eapply arena_chain_blocks_of; exact CH]. }
    assert (LR2 : librep m' d' (pws c) LA LBL).
    { apply (LR_TSYS m' m' d d' (pws c) LA LBL (DslZlibS.zt_sys (d_t d)) e' LR1);
        lazymatch goal with
        | |- _ <= _ < _ => exact ERG
        | |- @eq _ _ _ => subst d'; reflexivity
        | |- _ => intros a _; reflexivity
        end. }
     
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    pose proof (lb_not_tail st (ac_lb F) LA LBL m (ac_buf F) HP INB) as BNT.
    assert (INBL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    split.
    2: { exact (presS_armR F st LA LBL m m' Sd HP AOK PRA SI (fun _ _ => I)). }
    exists LA, LBL.
    split; [exact V'|].
    split; [subst d'; exact REL|].
    split. { subst d'. destruct WF. constructor; cbn; first [exact NR | assumption]. }
    split. { rewrite EA. eapply (arena_chain_R (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) Sd st (ac_lb F) LA LBL m m' HP SI CE LOHI PRA);
               [exact CH| intros b Hb; exact Hb]. }
    split; [exact SC'|].
    split; [exact HP'|].
    split; [exact CB'|].
    split; [exact LR2|].
    split; [exact AEF'|].
    split; [rewrite HSO; eapply (stdout_file_R (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) Sd st (ac_lb F) LA LBL m m' HP SI CE LOHI PRA); exact SOF|].
    split. { rewrite EP. eapply (bytes_at_blk_R (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) Sd st (ac_lb F) LA LBL m m' HP SI CE LOHI PRA (ac_buf F));
               [exact INBL| exact BNT| clear - B1 B2; unfold zlength in *; lia| rewrite to_bytes_length; clear - B3; unfold zlength in *; lia
               | exact PAY]. }
    split. { rewrite EC. eapply (bytes_at_blk_R (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) Sd st (ac_lb F) LA LBL m m' HP SI CE LOHI PRA (ac_buf F));
               [exact INBL| exact BNT| exact B1| rewrite to_bytes_length; clear - B2 B3; unfold zlength in *; lia| exact CFG]. }
    rewrite EP, EC.
    split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
    split; [rewrite EE; exact ERR'|].
    split; [eapply (stdout_ptr_cells_R (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) Sd st (ac_lb F) LA LBL m m' HP SI CE LOHI PRA); exact SOP|].
    split; [eapply (prelro_cells0_R (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) Sd st (ac_lb F) LA LBL m m' HP SI CE LOHI PRA); exact PRE|].
    split; [rewrite ESY; eapply (sys_cells_R (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) Sd st (ac_lb F) LA LBL m m' HP SI CE LOHI PRA); exact SYSC|].
    split; [eapply (sbufs_cellsS_R (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) Sd st (ac_lb F) LA LBL m m' HP SI CE LOHI PRA); exact SB|].
    split; [exact MI'|]. split; [exact ST2|]. split; [exact AUX'|].
    rewrite EH, EST.
    split; [exact (proj1 GZ)| eapply (astr_okS_R (ac_lo F) (ac_sp F) (ac_sp F - S_DS_FRAME) Sd st (ac_lb F) LA LBL m m' HP SI CE LOHI PRA); exact (proj2 GZ)].
  Qed.
End ZcMinvcS.
