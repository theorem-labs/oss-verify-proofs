(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg F_memcpy RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE RMalloc_ifaceP RDriver_ctx TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_aflag P_u16_u64 PA_fr_lib PA_lib PA_minv PA_sites PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_zsite.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm U_u8 U_u32 H_u16 H_bounded H_take H_stage A26_model A26_sim.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP SpinePure LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_take_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import U_take_SU cstr_raw_SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import zalloc_siteA_r2 dsl_zalloc_spec_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import cstr_siteG_SU.    

Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
 
#[local] Instance Op_SU_TR_FRAME_c : ZifyClasses.CstOp SU_TR_FRAME := { TCst := 1184 ; TCstInj := eq_refl }.
Add Zify CstOp Op_SU_TR_FRAME_c.
#[local] Instance Op_SU_V_OFF_c : ZifyClasses.CstOp SU_V_OFF := { TCst := 432 ; TCstInj := eq_refl }.
Add Zify CstOp Op_SU_V_OFF_c.
#[local] Instance Op_SU_DS_FRAME_c : ZifyClasses.CstOp SU_DS_FRAME := { TCst := 352 ; TCstInj := eq_refl }.
Add Zify CstOp Op_SU_DS_FRAME_c.
#[local] Instance Op_SU_DS_SAVES_OFF_c : ZifyClasses.CstOp SU_DS_SAVES_OFF := { TCst := 248 ; TCstInj := eq_refl }.
Add Zify CstOp Op_SU_DS_SAVES_OFF_c.
#[local] Instance Op_ARM_STACK_SU_c : ZifyClasses.CstOp ARM_STACK_SU := { TCst := 65536 ; TCstInj := eq_refl }.
Add Zify CstOp Op_ARM_STACK_SU_c.
#[local] Instance Op_VSIZE_c : ZifyClasses.CstOp VSIZE := { TCst := 648 ; TCstInj := eq_refl }.
Add Zify CstOp Op_VSIZE_c.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma munch_catO : forall (W1 W2 : list (Z * Z)) (m1 m2 m3 : mem), munch W1 m1 m2 -> munch W2 m2 m3 -> munch (W1 ++ W2) m1 m3.
Proof.
  intros W1 W2 m1 m2 m3 H1 H2 x O.
  assert (OO : outside W1 (bv_unsigned x) /\ outside W2 (bv_unsigned x)).
  { clear H1 H2. induction W1 as [|[l h] W1 IH]; cbn [app outside] in O |- *; [split; [exact I| exact O]|].
    destruct O as [Oa Ob]. destruct (IH Ob) as [X Y]. split; [split; [exact Oa| exact X]| exact Y]. }
  destruct OO as [O1 O2]. rewrite (H2 x O2). exact (H1 x O1).
Qed.
Lemma cb_zero_snocO : forall (m : mem) A (n : nat), rw_cells psegsUS m A [CB (n + 1) (repeat (Z_to_bv 8 0) (n + 1))] ->
  rw_cells psegsUS m A [CB n (repeat (Z_to_bv 8 0) n)] /\ rw_cells psegsUS m (A + Z.of_nat n) [CB 1 [Z_to_bv 8 0]].
Proof.
  intros m A n H.
  assert (H' : rw_cells psegsUS m A ([CB n (repeat (Z_to_bv 8 0) n)] ++ [CB 1 [Z_to_bv 8 0]])).
  { eapply (InitMem.rw_cells_recast psegsUS); [exact H| | |].
    - cbn. split; [apply repeat_length| split; [reflexivity| exact I]].
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. rewrite repeat_app. reflexivity.
    - cbn [app cells_size csize]. lia. }
  apply (proj1 (rw_cells_app psegsUS m A _ _)) in H'. cbn [cells_size csize] in H'. rewrite Nat.add_0_r in H'. exact H'.
Qed.
Lemma cb_snocO : forall (m : mem) A (n : nat) (bs : list byte) (b : byte), length bs = n ->
  rw_cells psegsUS m A [CB n bs] -> rw_cells psegsUS m (A + Z.of_nat n) [CB 1 [b]] ->
  rw_cells psegsUS m A [CB (length (bs ++ [b])) (bs ++ [b])].
Proof.
  intros m A n bs b L H1 H2.
  assert (H' : rw_cells psegsUS m A ([CB n bs] ++ [CB 1 [b]])).
  { apply (proj2 (rw_cells_app psegsUS m A _ _)). split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  eapply (InitMem.rw_cells_recast psegsUS); [exact H'| | |].
  - cbn [cells_wf cell_wf]. split; [reflexivity| exact I].
  - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [app cells_size csize]. rewrite length_app. cbn [length]. lia.
Qed.

 
Lemma stk_of_rpres : forall LB SP (X : Z -> Prop) m m' lo hi, rpres LB SP X m m' -> stk psegsUS m lo hi -> SP <= lo ->
  (forall a, lo <= a < hi -> ~ X a) -> stk psegsUS m' lo hi.
Proof.
  intros LB SP X m m' lo hi RP (H1 & H2 & H) LS NX. split; [exact H1|]. split; [exact H2|].
  intros a Ha. destruct (H a Ha) as [W (b & R)].
  destruct (RP a ltac:(lia) ltac:(left; lia) (NX a Ha)) as [E WV].
  split; [exact (WV W)|]. exists b. unfold mrd in *. rewrite E. exact R.
Qed.

Local Ltac fr_side WA HP SI CE MU WM := try first [exact WA| exact HP| exact SI| exact CE| exact MU| exact WM].
Local Ltac readdrG a' :=
  lazymatch goal with
  | |- rw_cells _ _ ?a _ => replace a with a' by first [ cbn [cells_size csize Nat.add]; clear; lia | cbn; clear; lia ]
  end.
Local Ltac readdrH H a' :=
  lazymatch type of H with
  | rw_cells _ _ ?a _ => replace a with a' in H by first [ cbn [cells_size csize Nat.add]; clear; lia | cbn; clear; lia ]
  end.



Lemma cs_take_w_range : forall v payload cap, 0 <= cap -> mv_pc v <= mv_frame_end v ->
  0 <= take_w v payload cap /\ u16_pc v payload + take_w v payload cap <= mv_frame_end v /\ take_w v payload cap <= cap.
Proof.
  intros v payload cap Hc LE. pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [R B].
  unfold take_w, u16_val, u16_pc in *. pose proof (Z.mod_pos_bound (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) (cap + 1) ltac:(lia)).
  destruct (Z.ltb_spec (snd (u16_fun (mv_frame_end v) payload (mv_pc v))) (mv_frame_end v)); lia.
Qed.

Section CstrSiteSU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_ARENA : LR_ARENA_lawSU librep.
  Hypothesis MALLOC : RMallocE.rmalloc_stmt_e.
  Hypothesis TW : towrite_stmt.

  Lemma implM_prefixC : forall {A} (c0 : Monad.M PState A) s Q ms,
    evt psegsUS (fun ms' => implM psegsUS c0 s Q ms') ms -> implM psegsUS c0 s Q ms.
  Proof using Type. intros A c0 s Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

  Theorem cstr_siteG_SU_gen : cstr_siteG_SU_stmt librep hp.
  Proof using rc librep hp LR_FRAME LR_VM LR_ARENA MALLOC TW.
    intros ZSITE F cap d st m c sp frame FR fc x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           CAPB AOK MI DI FRM FSZ SP16 SPS LOC RAE FRM0.
    pose proof (ZSITE LR_FRAME LR_VM LR_ARENA MALLOC TW) as ZS. clear ZSITE.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SBF & MEMI & STF & AUX & GZ).
    lazymatch type of GZ with _ /\ _ => destruct GZ as [GZ ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold CSTR_DEPTH_SU, ZALLOC_STACK, RMALLOC_STACK in LOC.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof PRE as (_ & _ & _ & _ & PL & PCFEc & FEPL & _ & _).
    pose proof (wf_pc c WFC) as Rpc. unfold zu64 in Rpc.
    assert (ZPL : zlength (d_prog d) = mv_prog_len c) by (rewrite <- PL, to_bytes_length; reflexivity).
    assert (PLEN : mv_prog c + mv_prog_len c <= ATOP) by (rewrite E1, <- ZPL; exact PTOP).
    assert (PCFE : d_pc d <= d_fe d) by (pose proof PCFEc as X; rewrite E3, E5 in X; exact X).
    assert (CAPR : Z.of_N cap <= 65535) by lia.
    unfold wz in *.
    set (P := to_bytes (d_prog d)) in *.
    set (capz := Z.of_N cap) in *.
    assert (CAP0 : 0 <= capz) by (subst capz; lia).
    assert (CAPV : 1 <= capz <= 4096) by (subst capz; lia).
    destruct (stk_split _ _ _ sp _ STF ltac:(lia)) as [ST SThi].
     
    unfold DslPrimD.dsl_cstr.
    eapply (implMD_run_bind (DslPrimD.dsl_take DslZlib.Lz cap) (takeD cap)); [intros st0; apply dsl_take_run|].
    pose proof (take_sim hp (ac_pay F) (ac_cfg F) cap d c REL WF CAPR) as (SBY & SR & SW & SK).
    fold capz in SBY, SR. fold P in SBY, SR. unfold take_src in SBY, SR. cbn [fst snd] in SBY, SR.
    pose proof (takeD_prstep cap d) as PS.
    pose proof (takeD_bytes cap d (vw_prog _ WF)) as FBI.
    assert (GZt : forall i g, (i < 16)%N -> h_p (nthN i (d_h (snd (takeD cap d))) h_empty) = Some (ZO_gz g) ->
                  GzBoundS.gz_runU (d_steps (snd (takeD cap d))) g)
      by (destruct PS as (pp & rr & Edt & _); rewrite Edt; destruct d; exact GZ).
    set (lit := fst (takeD cap d)) in *. set (dt := snd (takeD cap d)) in *.
    assert (MF : mf 0 d dt) by (apply prstep_mf; [exact PS| exact PCFE]).
    assert (DI' : dinv dt) by (eapply prstep_dinv; [exact PS| exact PCFE| exact DI]).
    pose proof (cs_take_w_range c P capz CAP0 PCFEc) as (TW0 & TW1 & TW2).
    pose proof (u16_bounds (mv_frame_end c) P (mv_pc c) PCFEc) as [U16R PC1R].
    change (snd (u16_fun (mv_frame_end c) P (mv_pc c))) with (u16_pc c P) in PC1R.
    assert (LENn : zlength lit = take_w c P capz).
    { pose proof (f_equal (@length _) SBY) as SL. rewrite to_bytes_length, length_firstn, length_skipn in SL.
      unfold zlength. cbv delta [DslBytes.byte] in SL |- *. clear - SL TW0 TW1 FEPL PL PC1R Rpc. lia. }
    pose proof SK as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (LR0 : 0 <= Z.of_nat (length lit) <= capz)
      by (unfold zlength in LENn; cbv delta [DslBytes.byte] in LENn |- *; clear - LENn TW0 TW2; lia).
    cbv beta.
     
    apply implM_prefixC.
    assert (HV0 : zu64 (ac_sp F + SU_V_OFF)) by (unfold zu64; clear - AL CE ALO AAB AB47; lia).
    assert (LO0 : ac_lo F + 48 <= sp) by (clear - LOC; lia).
    assert (SPH0 : sp <= 2^64) by (clear - AAB AB47 SPS; lia).
    eapply (csSU_enter x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (ac_sp F + SU_V_OFF) (ac_lo F)
              HV0 LO0 SPH0); [exact ST| exact MEMI|].
    intros m1 j MU1 WM1 MI1 ST1 CF1. set (lw := Z_to_bv 64 0) in CF1. unfold cs_frameSU in CF1.
    change [CB 8 j; C8 lw; C8 x18; C8 x9; C8 x8; C8 x1] with ([CB 8 j] ++ ([C8 lw] ++ [C8 x18; C8 x9; C8 x8; C8 x1])) in CF1.
    apply (proj1 (rw_cells_app psegsUS m1 _ _ _)) in CF1. destruct CF1 as [CFa CF1].
    apply (proj1 (rw_cells_app psegsUS m1 _ _ _)) in CF1. destruct CF1 as [CFb CFc].
    readdrH CFb (sp + -40). readdrH CFc (sp + -32).
    assert (V1 : VAT psegsUS m1 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in V |- *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1|].
      rewrite VmCells.vcells_size. cbn [disjoint_from]. clear - SPS. split; [right; lia| exact I]. }
    assert (PAY1 : bytes_at psegsUS m1 (ac_pay F) P).
    { eapply bytes_at_transport; [exact PAY| exact MU1|]. cbn [disjoint_from]. rewrite PL.
      clear - PLEN E1 CE LOC. split; [left; lia| exact I]. }
     
    eapply evt_cut.
    { eapply (U_take_SU_proof.U_dsl_take_SU_proof (sp + -48) (ac_sp F + SU_V_OFF) (sp + -40) c P capz (ac_lo F) lw m1 FR fc);
        [ exact V1 | rewrite E1; unfold u8ro; exact PAY1 | exact MI1 | exact PRE | clear - CAP0 CAPR; lia
        | exact CFb | clear - SP16; Z.div_mod_to_equations; lia | left; clear - SPS; lia | right; clear; lia
        | right; clear - PLEN CE LOC; lia
        | exact ST1 | clear - LOC; lia | clear - SPS; lia | clear - PLEN CE LOC; lia ]. }
    cbv beta. intros ms' PO. unfold U_dsl_take_SU_post in PO.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & OC2).
    assert (SLICE2 : 0 < take_w c P capz ->
              ac_pay F <= take_ptrSU c P /\ take_ptrSU c P + take_w c P capz <= ac_pay F + zlength (d_prog d)
              /\ bytes_at psegsUS m2 (take_ptrSU c P) (to_bytes lit)).
    { intros POS.
      assert (TWE0 : mv_frame_end c <= u16_pc c P -> take_w c P capz = 0)
        by (intros GE; unfold take_w; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
      destruct (Z_lt_ge_dec (u16_pc c P) (mv_frame_end c)) as [LT|GE];
        [| rewrite (TWE0 ltac:(clear - GE; lia)) in POS; clear - POS; lia].
      assert (TPE : take_ptrSU c P = mv_prog c + u16_pc c P)
        by (unfold take_ptrSU; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
      rewrite TPE, E1.
      split; [clear - PC1R Rpc; lia|]. split; [rewrite ZPL; clear - TW1 FEPL; lia|].
      rewrite SBY.
      unfold u8ro in PB2.
      pose proof (bytes_at_skipn m2 (mv_prog c) P (Z.to_nat (u16_pc c P)) PB2) as SK1.
      replace (Z.of_nat (Nat.min (Z.to_nat (u16_pc c P)) (length P))) with (u16_pc c P) in SK1
        by (clear - PC1R Rpc FEPL PL; lia).
      rewrite E1 in SK1. apply bytes_at_firstn. exact SK1. }
    set (len := take_w c P capz) in *.
    assert (CFa2 : rw_cells psegsUS m2 (sp + -48) [CB 8 j]).
    { eapply rw_cells_transport; [exact CFa| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize Nat.add].
      clear - SPS. repeat split; try exact I; lia. }
    assert (CFc2 : rw_cells psegsUS m2 (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1]).
    { eapply rw_cells_transport; [exact CFc| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize Nat.add].
      clear - SPS. repeat split; try exact I; lia. }
    assert (CF2 : cs_frameSU x1 x8 x9 x18 sp m2 j (Z_to_bv 64 len)).
    { unfold cs_frameSU.
      change [CB 8 j; C8 (Z_to_bv 64 len); C8 x18; C8 x9; C8 x8; C8 x1]
        with ([CB 8 j] ++ ([C8 (Z_to_bv 64 len)] ++ [C8 x18; C8 x9; C8 x8; C8 x1])).
      apply (proj2 (rw_cells_app psegsUS m2 _ _ _)). split; [exact CFa2|].
      apply (proj2 (rw_cells_app psegsUS m2 _ _ _)). split.
      - readdrG (sp + -40). exact OC2.
      - readdrG (sp + -32). exact CFc2. }
    pose proof (munch_catO _ _ _ _ _ MU1 MU2) as MU12. cbn [app] in MU12.
    pose proof (wmono_trans psegsUS _ _ _ WM1 WM2) as WM12.
    set (W12 := [(sp - 48, sp); (ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (sp + -40, sp + -40 + 8); (sp + -48 - 48, sp + -48)]) in *.
    assert (WA : warm W12 (ac_lo F) (ac_sp F + SU_V_OFF + 648) []).
    { subst W12. apply warm_cons_stk; [clear - LOC; lia| clear - SPS; lia|]. apply warm_cons_stk; [clear - ALO; lia| clear; lia|].
      apply warm_cons_stk; [clear - LOC; lia| clear - SPS; lia|]. apply warm_cons_stk; [clear - LOC; lia| clear - SPS; lia|]. apply warm_nil. }
    assert (SI : scr_ivs LA []) by (intros iv []).
    pose proof (lb_not_tail st (ac_lb F) LA LBL m (ac_buf F) HP INB) as BNT.
    assert (INBL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
     
    assert (FRM2 : rw_cells psegsUS m2 sp frame).
    { eapply rw_cells_transport; [exact FRM| exact MU12| exact WM12|]. subst W12. cbn [disjoint_from].
      clear - FSZ SPS. repeat split; try exact I; lia. }
    assert (SThi2 : stk psegsUS m2 sp (ac_sp F)).
    { eapply stk_transport_disjoint; [exact SThi| exact MU12| exact WM12|]. subst W12. cbn [disjoint_from].
      clear - SPS. repeat split; try exact I; lia. }
    assert (CH2 : arena_chain psegsUS m2 (mv_arena (take_vmc c P capz)) (d_arena dt) LA).
    { rewrite KA. change (mv_arena (take_vmc c P capz)) with (mv_arena c).
      eapply arena_chain_frame_arm; fr_side WA HP SI CE MU12 WM12; [intros b Hb; exact Hb| exact CH]. }
    assert (SCR2 : scratch_ok m2 dt LA).
    { eapply (PA_fr_lib.scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact KT| exact HP| | exact MU12| exact WM12|].
      - intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb.
      - subst W12. constructor; [left; cbn; clear - CE LOC; lia|]. constructor; [left; cbn; clear - CE ALO; lia|].
        constructor; [left; cbn; clear - CE LOC; lia|]. constructor; [left; cbn; clear - CE LOC; lia| constructor]. }
    assert (HP2 : RHEAP st (ac_lb F ++ LA ++ LBL) m2) by (eapply RHEAP_frame_arm; fr_side WA HP SI CE MU12 WM12).
    assert (LR2 : librep m2 dt (pws (take_vmc c P capz)) LA LBL).
    { change (pws (take_vmc c P capz)) with (pws c).
      apply (LR_VM m2 d dt (pws c) LA LBL); [| exact KH| exact KT| exact KB| exact KA].
      eapply librep_frame_arm; fr_side WA HP SI CE MU12 WM12; first [exact LR_FRAME| exact LR| (eapply arena_chain_blocks_of; exact CH)]. }
    assert (AEF2 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m2 dt).
    { assert (AEF' : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m2 d) by (eapply aef_cells_frame_arm; fr_side WA HP SI CE MU12 WM12; exact AEF).
      unfold aef_cells in AEF' |- *. rewrite KC, KS, KN. exact AEF'. }
    assert (SO2 : stdout_file m2 (ps_so st)).
    { eapply RDriver_ctx.stdout_file_munch; [exact MU12| exact WM12| | exact SO]. intros a Ha. unfold RDriver_ctx.stdout_addr in Ha. subst W12. cbn [outside].
      clear - Ha CE AL AH ALO LOC SPS. repeat split; try exact I; lia. }
    assert (PAY2 : bytes_at psegsUS m2 (ac_pay F) (to_bytes (d_prog dt))).
    { rewrite KP. eapply bytes_at_blk_frame_arm; fr_side WA HP SI CE MU12 WM12;
        first [exact INBL| exact BNT| exact PAY| (unfold zlength in *; rewrite ?to_bytes_length; clear - IB1 IB2 IB3; lia)]. }
    assert (CFG2 : bytes_at psegsUS m2 (ac_cfg F) (to_bytes (d_cfg dt))).
    { rewrite KC. eapply bytes_at_blk_frame_arm; fr_side WA HP SI CE MU12 WM12;
        first [exact INBL| exact BNT| exact CFG| (unfold zlength in *; rewrite ?to_bytes_length; clear - IB1 IB2 IB3; lia)]. }
    assert (ERR2 : rw_cells psegsUS m2 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t dt)))]).
    { rewrite KT. eapply errno_frame_arm; fr_side WA HP SI CE MU12 WM12; exact ERR. }
    assert (UP2 : stdout_ptr_cells m2) by (eapply stdout_ptr_cells_frame_arm; fr_side WA HP SI CE MU12 WM12; exact UP).
    assert (UR2 : prelro_cells0 m2) by (eapply prelro_cells0_frame_arm; fr_side WA HP SI CE MU12 WM12; exact UR).
    assert (SYS2 : TrampSysStmtSU.sys_cells m2 (DslZlibS.zt_sys (d_t dt))).
    { rewrite KT. eapply sys_cells_frame_arm; fr_side WA HP SI CE MU12 WM12; exact SYS. }
    assert (SB2 : sbufs_cellsSU m2) by (eapply sbufs_cellsSU_frame_arm; fr_side WA HP SI CE MU12 WM12; exact SBF).
    assert (AUX2 : rauxv_ok m2 (ac_ab F)) by (eapply rauxv_ok_frame_arm; fr_side WA HP SI CE MU12 WM12; [clear - AAB; lia| exact AUX]).
    assert (PR12 : presSU F (winVSU F) m m2).
    { intros a Ha HC. split; [| intros X; apply WM12; exact X]. apply MU12. rewrite wa_unsigned by (clear - Ha; lia).
      unfold pclientSU, winVSU, plib_wSU, GLOBALS_TOP, PRELRO_LO in HC. cbv beta in HC. subst W12. cbn [outside].
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[HC NU]]].
      - clear - H1 H2 SPS. repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (B1 & _ & _ & B4 & _).
        clear - Hr B1 B4 CE ALO LOC SPS. repeat split; try exact I; lia.
      - clear - HC AL CE ALO LOC SPS. repeat split; try exact I; lia. }
    assert (RP12 : rpres (ac_lb F ++ LA ++ LBL) sp (winVSU F) m m2).
    { eapply (rpres_of_munch st (ac_lb F ++ LA ++ LBL) sp (ac_lo F) (winVSU F) W12 m m2 HP MU12 WM12); [| exact CE| clear - CE AL; lia].
      subst W12. unfold winVSU.
      constructor; [right; cbn; clear - LOC; lia|]. constructor; [left; intros a Ha; cbn in Ha; lia|].
      constructor; [right; cbn; clear - LOC; lia|]. constructor; [right; cbn; clear - LOC; lia| constructor]. }
     
    eapply (csSU_mid x1 x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (ac_sp F + SU_V_OFF) (ac_lo F)
              HV0 LO0 SPH0 _ m2 j len); [clear - TW0 TW2 CAPR; lia| exact CF2|].
    apply evt_done.
    unfold DslPrimD.dsl_dup. cbv beta zeta.
    lazymatch goal with |- implM _ ((if ?g then _ else _) _) _ _ _ => replace g with false end.
    2:{ symmetry. change (DslState.DSL_BUF_MAX DslZlib.Lz) with 65536%N. rewrite lengthN_length.
        apply orb_false_iff; split; [apply orb_false_iff; split|]; apply N.ltb_ge; clear - LR0 CAPV; lia. }
    cbv iota.
    replace (lengthN lit + 1)%N with (Z.to_N (len + 1)).
    2:{ rewrite lengthN_length. unfold zlength in LENn. cbv delta [DslBytes.byte] in LENn |- *. clear - LENn TW0. lia. }
    eapply implMD_bind.
    { eapply (ZS F dt st m2 (take_vmc c P capz) LA LBL (sp + -48) (len + 1) FR fc);
        [ exact AOK | exact V2 | exact SR | exact SW | exact CH2 | exact SCR2 | exact HP2 | exact BRK | exact LR2 | exact AEF2 | exact SO2
        | exact PAY2 | exact CFG2 | exact IB1 | rewrite KC; exact IB2 | rewrite KP; exact IB3 | exact ERR2 | exact UP2 | exact UR2
        | exact SYS2 | exact SB2 | exact MI2 | exact AUX2 | exact ST2
        | unfold ZALLOC_STACK, RMALLOC_STACK; clear - LOC; lia | clear - SPS; lia | clear - SP16; Z.div_mod_to_equations; lia
        | clear - TW0 TW2 CAPV; lia | exact FRM0 ]. }
    intros ok d9 st9 ms9 PO. cbv beta. apply implMD_ret.
    unfold zallocA_post in PO.
    destruct PO as (u0 & u1 & u2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & u3 & u4 & u5 & u6 & m3 & -> & ZC & CB3 & CASE).
    unfold wz in *.
    pose proof ZC as (MI3 & ST3 & ERR3 & AUX3 & SOE & AEF3 & SO3 & PAY3 & CFG3 & UP3 & UR3 & SYS3 & SB3 & FRK & PR3 & RP3).
    assert (CF3 : cs_frameSU x1 x8 x9 x18 sp m3 j (Z_to_bv 64 len)).
    { unfold cs_frameSU in CF2 |- *. apply (FRK _ _ CF2); [clear; lia| cbn [cells_size csize Nat.add]; clear - SPS; lia]. }
    assert (FRM3 : rw_cells psegsUS m3 sp frame) by (apply (FRK _ _ FRM2); [clear; lia| clear - FSZ; lia]).
    assert (SThi3 : stk psegsUS m3 sp (ac_sp F)).
    { eapply stk_of_rpres; [exact RP3| exact SThi2| clear; lia|]. intros a Ha. unfold vwin_al. clear - Ha. lia. }
    pose proof (presSU_trans F (winVSU F) m m2 m3 PR12 PR3) as PR13.
    assert (RP23 : rpres (ac_lb F ++ LA ++ LBL) sp (winVSU F) m2 m3).
    { eapply rpres_weaken; [exact RP3| clear; lia| intros b Hb; exact Hb|].
      intros a Xa. unfold vwin_al in Xa. unfold winVSU. clear - Xa. lia. }
    pose proof (rpres_trans _ _ _ _ _ _ RP12 RP23) as RP13.
     
    assert (ASTR3 : astr_okSU m3).
    { assert (ASTR2 : astr_okSU m2)
        by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.astr_okSU_frame_arm; fr_side WA HP SI CE MU12 WM12; exact ASTRm).
      destruct ASTR2 as (saK & CK & AOKK). exists saK. split; [| exact AOKK].
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.USpPres.rpres_rw_cells _ _ _ m2 m3); [exact RP3| exact CK| |].
      - right; left. unfold SU_SC_ASTR, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP.
        replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity). cbn. lia.
      - intros a Ha Xa. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.vwin_al in Xa.
        replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity).
        unfold SU_SC_ASTR in Ha. clear - Ha Xa AL CE ALO LOC SPS. cbn in *. lia. }
    destruct ok.
    -  
      destruct CASE as (p & A & Ed9 & Ea0 & BR & LOK & V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & LR3 & BP3). subst d9 z0.
      pose proof BR as (RA1 & RA2 & RA3 & RA4 & RA5).
      assert (APB : forall b, In b (ac_lb F ++ LA ++ LBL) -> blk_addr b + blk_size b <= A \/ A + (16 + (len + 1)) <= blk_addr b).
      { intros b Hb.
        assert (HbL : In b (ac_lb F ++ ((p, A, 16 + (len + 1)) :: LA) ++ LBL)).
        { apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb|]. apply in_or_app; right.
          apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
        assert (NE : blk_id (p, A, 16 + (len + 1)) <> blk_id b).
        { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND. intros E.
          apply in_app_or in Hb. destruct Hb as [Hb|Hb].
          - symmetry in E.
            exact (nodup_map_split blk_id (ac_lb F) (((p, A, 16 + (len + 1)) :: LA) ++ LBL) b (p, A, 16 + (len + 1)) ND Hb
                     ltac:(apply in_or_app; left; left; reflexivity) E).
          - rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND.
            apply NoDup_cons_iff in ND. destruct ND as [NI _].
            apply NI. rewrite E. apply in_map. exact Hb. }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP3
                      ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) HbL NE) as DJ.
        cbn in DJ. clear - DJ. lia. }
      pose proof (APB (ac_buf F) INBL) as DJB.
      replace (Z.to_nat (len + 1)) with (Z.to_nat len + 1)%nat in BP3 by (clear - TW0; lia).
      destruct (cb_zero_snocO _ _ _ BP3) as [Cq1 Cq2].
      eapply (csSU_copy x1 x3 (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (ac_sp F + SU_V_OFF) (ac_lo F)
                HV0 LO0 SPH0 _ m3 j len (take_ptrSU c P) (A + 16) (to_bytes lit) (repeat (Z_to_bv 8 0) (Z.to_nat len)));
        [ exact ST3 | exact CF3 | exact MI3 | clear - RA1; lia | clear - RA4 AH TW0; lia | clear - TW0 TW2 CAPR; lia
        | rewrite to_bytes_length; unfold zlength in LENn; cbv delta [DslBytes.byte] in LENn |- *; clear - LENn; lia
        | exact Cq1 | | left; clear - RA4 CE TW0; lia | ].
      { intros LP. destruct (SLICE2 LP) as (P1 & P2 & P3).
        unfold zlength in *. cbv delta [DslBytes.byte] in *.
        split; [unfold zu64; clear - P1 P2 PPOS PTOP AH TW0; lia|]. split; [clear - P2 PTOP AH; lia|]. split.
        - eapply rpres_bytes_at; [exact RP3| exact P3| |].
          + right; right. exists (ac_buf F). split; [exact INBL|]. rewrite to_bytes_length.
            clear - P1 P2 IB1 IB2 IB3 LENn. lia.
          + intros a Ha. unfold vwin_al. rewrite to_bytes_length in Ha.
            clear - Ha P2 PTOP CE ALO LENn. lia.
        - clear - DJB P1 P2 IB1 IB2 IB3 TW0. lia. }
      intros m4 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 MU4 WM4 MI4 ST4 DST4.
      assert (T4 : forall A0 cs, rw_cells psegsUS m3 A0 cs ->
                 (A0 + Z.of_nat (cells_size cs) <= A + 16 \/ A + 16 + len <= A0) -> rw_cells psegsUS m4 A0 cs).
      { intros A0 cs H D. eapply rw_cells_transport; [exact H| exact MU4| exact WM4|]. cbn [disjoint_from]. split; [exact D| exact I]. }
      assert (O4 : forall a, 0 <= a < 2^64 -> ~ (A + 16 <= a < A + 16 + len) -> m4 (wa a) = m3 (wa a)).
      { intros a Ha N. apply MU4. rewrite wa_unsigned by exact Ha. cbn [outside]. split; [exact N| exact I]. }
      assert (EL : map byte_of lit ++ repeatN 1 0 = lit ++ [0]) by (rewrite (DslPrimD.map_byte_of_id lit FBI); reflexivity).
      assert (ZB : zlength (lit ++ [0]) = len + 1)
        by (unfold zlength in *; cbv delta [DslBytes.byte] in *; rewrite length_app; cbn [length]; clear - LENn; lia).
      assert (ST4F : stk psegsUS m4 (ac_lo F) (ac_sp F)).
      { assert (S2 : stk psegsUS m4 sp (ac_sp F))
          by (eapply stk_transport_disjoint; [exact SThi3| exact MU4| exact WM4| cbn; clear - RA4 CE ALO LOC TW0; lia]).
        eapply stk_merge; [exact ST4| exact S2| clear - LOC SPS; lia]. }
      assert (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) (zgrow_c (take_vmc c P capz) A (16 + (len + 1)))).
      { unfold VAT in V3 |- *. apply (T4 _ _ V3). rewrite VmCells.vcells_size. right. clear - RA4 CE ALO. lia. }
      assert (LR4 : librep m4 dt (pws (take_vmc c P capz)) LA LBL).
      { apply (LR_FRAME m3 m4 dt (pws (take_vmc c P capz)) LA LBL LR3); [| eapply arena_chain_blocks_of; exact CH2].
        intros a Ha.
        assert (R : 0 <= a < 2^64 /\ ~ (A + 16 <= a < A + 16 + len)).
        { unfold PLIB_W_LO, PLIB_W_HI in Ha. destruct Ha as [(b0 & Hb & Hr)|[(b0 & Hb & Hr)|Ha]].
          - assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 HbL) as (Q1 & _ & _ & Q4 & _). pose proof (APB b0 HbL) as D.
            clear - Hr Q1 Q4 D AH. lia.
          - apply In_lib_arena in Hb.
            assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 HbL) as (Q1 & _ & _ & Q4 & _). pose proof (APB b0 HbL) as D.
            clear - Hr Q1 Q4 D AH. lia.
          - clear - Ha RA5 TW0. lia. }
        destruct R as [Ra Rn]. exact (O4 a Ra Rn). }
       
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.zgrant_fields dt p (16 + (len + 1))) as ZGF.
      assert (NL4 : MemInvSUcNL hp F (zgrant dt p (16 + (len + 1))) st9 m4 (zgrow_c (take_vmc c P capz) A (16 + (len + 1)))
                      ((p, A, 16 + (len + 1)) :: LA) LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t (zgrant dt p (16 + (len + 1))))))).
      { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_zsite.minvc_close_growP_NL hp F dt (zgrant dt p (16 + (len + 1))) st st9 m2 m3 m4 [(A + 16, A + 16 + len)]
                  (take_vmc c P capz) (zgrow_c (take_vmc c P capz) A (16 + (len + 1))) LA LBL p A (len + 1) (sp + -48));
          first [exact AOK| exact IB1| (rewrite KC; exact IB2)| (rewrite KP; exact IB3)| exact ZC| exact CH3| exact SCR3| exact HP3
                | exact CB3| exact BR| exact SYS3| exact SB3| exact GZt| exact MU4| exact WM4| exact MI4| exact ST4F| exact V4| exact REL3| exact WF3
                | (clear - SPS; lia) | (clear - TW0; lia)
                | (constructor; [right; right; cbn; clear - TW0; lia| constructor])
                | (destruct ZGF as (X & _); exact X)
                | (cbn; reflexivity) | reflexivity
                | (destruct ZGF as (_ & X); decompose [and] X; assumption)
                | (split; [exact GZt| exact ASTR3]) ]. }
      assert (MC4 : MemInvSUc (librepG librep) hp F (zgrant dt p (16 + (len + 1))) st9 m4 (zgrow_c (take_vmc c P capz) A (16 + (len + 1)))).
      { apply (proj2 (MemInvSUc_NL (librepG librep) hp F _ st9 m4 _)).
        exists ((p, A, 16 + (len + 1)) :: LA), LBL. split; [exact NL4|].
        exists p, A, (16 + (len + 1)), LA, dt.
        destruct ZGF as (EA1 & ZGR). split; [reflexivity|]. split; [exact EA1|].
        decompose [and] ZGR. split; [assumption|]. split; [assumption|]. split; [assumption|].
        change (pws (zgrow_c (take_vmc c P capz) A (16 + (len + 1)))) with (pws (take_vmc c P capz)). exact LR4. }
      unfold cstrSU_post. cbv beta zeta iota. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_take.take_vmc with take_vmc. rewrite EL.
      exists w5, w6, w7, (Z_to_bv 64 (A + 16)), w11, w12, w13, w14, w15, w16, w17, w28, w29, w30, w31, m4.
      rewrite !ZB.
      split; [reflexivity|]. split; [exact SOE|].
      split. { apply (T4 _ _ FRM3). right. clear - RA4 CE ALO LOC TW0. lia. }
      split. { eapply presSU_trans; [exact PR13|].
               intros a Ha HC. split; [| intros X; apply WM4; exact X]. apply (O4 a Ha).
               unfold pclientSU, winVSU, plib_wSU, GLOBALS_TOP, PRELRO_LO in HC. cbv beta in HC.
               destruct HC as [[H1 H2]|[(b & Hb & Hr)|[HC NU]]].
               - clear - H1 RA4 CE ALO. lia.
               - pose proof (APB b (in_or_app _ _ _ (or_introl Hb))) as D. clear - Hr D. lia.
               - clear - HC RA5 TW0. lia. }
      split. { eapply (rpres_weaken (ac_lb F ++ LA ++ LBL) (ac_lb F) sp sp (winVSU F) (winVSU F));
                 [| clear; lia| intros b Hb; apply in_or_app; left; exact Hb| intros a Xa; exact Xa].
               eapply rpres_trans; [exact RP13|].
               intros a Ha RC NX. split; [| intros X; apply WM4; exact X]. apply (O4 a Ha).
               destruct RC as [RC|[[RC NS]|(b & Hb & Hr)]].
               - clear - RC RA4 CE LOC SPS. lia.
               - clear - RC RA5 TW0. lia.
               - pose proof (APB b Hb) as D. clear - Hr D. lia. }
      split; [exact SK|]. split; [exact MF|]. split; [exact DI'|].
      exists p, A.
      split; [reflexivity|]. split; [reflexivity|]. split; [exact BR|]. split; [exact LOK|]. split; [exact MC4|].
      split. { assert (Cq2' : rw_cells psegsUS m4 (A + 16 + Z.of_nat (Z.to_nat len)) [CB 1 [Z_to_bv 8 0]]).
               { apply (T4 _ _ Cq2). right. clear - TW0. lia. }
               assert (LL : length (to_bytes lit) = Z.to_nat len)
                 by (rewrite to_bytes_length; unfold zlength in LENn; cbv delta [DslBytes.byte] in LENn |- *; clear - LENn; lia).
               pose proof (cb_snocO m4 (A + 16) (Z.to_nat len) (to_bytes lit) (Z_to_bv 8 0) LL DST4 Cq2') as CL.
               lazymatch goal with
               | |- rw_cells _ _ _ [CB ?n ?l] =>
                   replace l with (to_bytes lit ++ [Z_to_bv 8 0]) by (unfold to_bytes; rewrite map_app; reflexivity);
                   replace n with (length (to_bytes lit ++ [Z_to_bv 8 0])) by (rewrite !length_app, to_bytes_length; reflexivity)
               end.
               exact CL. }
      split; [clear - TW0 TW2 CAPV; lia|].
      split; [apply Forall_app; split; [exact FBI| constructor; [clear; lia| constructor]]|].
      apply in_or_app. right. left. reflexivity.
    -  
      destruct CASE as (Ed9 & Ea0 & V3 & CH3 & SCR3 & HP3 & LR3). subst d9 z0.
      eapply (csSU_null x1 x3 (Z_to_bv 64 RATP) x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc sp (ac_sp F + SU_V_OFF) (ac_lo F)
                HV0 LO0 SPH0); [exact ST3| exact CF3| exact MI3|].
      intros m' -> STs.
      assert (ST3F : stk psegsUS m3 (ac_lo F) (ac_sp F)) by (eapply stk_merge; [exact STs| exact SThi3| clear - LOC SPS; lia]).
      unfold cstrSU_post. cbv beta zeta iota. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_take.take_vmc with take_vmc.
      exists u0, u1, u2, (Z_to_bv 64 0), z1, z2, z3, z4, z5, z6, z7, u3, u4, u5, u6, m3.
      split; [reflexivity|]. split; [exact SOE|]. split; [exact FRM3|]. split; [exact PR13|].
      split. { eapply rpres_weaken; [exact RP13| clear; lia| intros b Hb; apply in_or_app; left; exact Hb| intros a Xa; exact Xa]. }
      split; [exact SK|]. split; [exact MF|]. split; [exact DI'|].
      split; [reflexivity|]. split; [reflexivity|].
      exists LA, LBL.
      split; [exact V3|]. split; [exact SR|]. split; [exact SW|]. split; [exact CH3|]. split; [exact SCR3|]. split; [exact HP3|].
      split; [exact CB3|]. split; [exact LR3|]. split; [exact AEF3|]. split; [rewrite SOE in SO3; rewrite SOE; exact SO3|].
      split; [exact PAY3|]. split; [exact CFG3|]. split; [exact IB1|]. split; [rewrite KC; exact IB2|]. split; [rewrite KP; exact IB3|].
      split; [exact ERR3|]. split; [exact UP3|]. split; [exact UR3|]. split; [exact SYS3|]. split; [exact SB3|].
      split; [exact MI3|]. split; [exact ST3F|]. split; [exact AUX3| first [exact GZt| split; [exact GZt| exact ASTR3]]].
  Qed.
End CstrSiteSU.
