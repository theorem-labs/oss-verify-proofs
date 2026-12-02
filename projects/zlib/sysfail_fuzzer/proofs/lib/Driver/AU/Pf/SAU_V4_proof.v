(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import list.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.

Open Scope Z_scope.

Local Lemma live_cnt_relSAU :
  forall (hp : option DslZlibS.zobj -> Z -> Prop) (kind : Z)
         (dh : list (DslState.handle DslZlibS.zobj)) (mh : list (Z * Z * Z)),
    VmRepA.hs_rel hp dh mh ->
    Z.of_N (DslBytes.lengthN
      (filter (fun e => negb (DslState.h_kind e =? 0) &&
                 ((kind =? 0) || DslRunD.kind_matches_u (DslState.h_kind e) kind)) dh)) =
    List.fold_right
      (fun (cell : Z * Z * Z) (n : Z) =>
         let '(kd, _, _) := cell in
         (if negb (kd =? 0) && ((kind =? 0) || (DslBytes.m32 kd =? kind))
          then 1 else 0) + n) 0 mh.
Proof.
  intros hp kind dh. unfold DslRunD.kind_matches_u.
  induction dh as [|e dh IH]; intros [|[[kd p] size] mh] R;
    cbn [VmRepA.hs_rel] in R; try contradiction.
  - reflexivity.
  - destruct R as [[Ek _] Rt]. subst kd. cbn [List.fold_right].
    destruct (negb (DslState.h_kind e =? 0) &&
              ((kind =? 0) || (DslBytes.m32 (DslState.h_kind e) =? kind))) eqn:E.
    + rewrite list_basics.list.filter_cons_True by (rewrite E; exact I).
      cbn [DslBytes.lengthN]. rewrite N2Z.inj_succ, (IH mh Rt). lia.
    + rewrite list_basics.list.filter_cons_False by (rewrite E; exact id).
      rewrite (IH mh Rt). lia.
Qed.

Print Assumptions live_cnt_relSAU.

From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.

Section LiveShort.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  #[local] Abbreviation wz z := (Z_to_bv 64 z).
  #[local] Abbreviation atMS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS.
  #[local] Abbreviation atROM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom.
  #[local] Abbreviation reaches := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
  #[local] Abbreviation live_image := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
  #[local] Abbreviation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.lregsSAU.
  #[local] Abbreviation live_entry := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg.SAU_V_stmts.SAU_V_LIVE.
  #[local] Abbreviation short_cut := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_Vkit.SAU_K_NOTE_FAIL.

  Local Lemma live_short_entrySAU : forall
    (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.actxA)
    (K : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.spconstSAU) (SPE : Z)
    (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (c : VmCells.vmc)
    (payload : list byte) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.spctx_okSAU F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.fpA F RNG ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_Vkit.vop_ctxSAU F RNG c payload m ->
    0 <= mv_pc c -> mv_frame_end c - mv_pc c < 2 ->
    reaches live_image RNG
      (fun ms => exists y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31,
        ms = atMS (lr F SPE y1 y5 y6 y7 y10
                (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_dsl____str__15)
                y12 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31)
                FR (wz short_cut) fc None m (atROM live_image))
      (atMS (lr F SPE x1 x5 x6 x7 (wz live_entry)
              (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_VOP_TABLE) (wz 4)
              x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
             FR (wz live_entry) fc None m (atROM live_image)).
  Proof.
    intros until x31. intros SP FP CTX PC SHORT.
    destruct CTX as (VI & VB & AL & VC & WF & MI & RV & RO & LEN & CUR & FE & REST).
    pose proof (VmCells.wf_pc c WF) as RPC.
    pose proof (VmCells.wf_frame_end c WF) as RFE.
    unfold VmCells.zu64 in RPC, RFE. unfold VmCells.VSIZE in VB, RV.
    assert (IMG : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi)
      by (intro H; vm_compute in H; discriminate H).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpInv.lregsSAU,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg.SAU_V_stmts.SAU_V_LIVE,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.SAUSpFrame.SAU_VOP_TABLE.
    remember (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.V_A F) as V in *.
    VmCells.vat_open VC.
    do 20 first
      [ lazymatch goal with
        | |- reaches _ _ _ (atMS _ _ ?pc _ _ _ _) =>
            unify pc (wz short_cut);
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done;
            do 18 eexists; reflexivity
        end
      | let B := fresh "Br" in brF_f B
      | let B := fresh "Br" in brF_t B
      | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep ].
  Qed.
  Print Assumptions live_short_entrySAU.
End LiveShort.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpCloseSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
Open Scope Z_scope.

Section LiveWalk.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation atMS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS.
#[local] Abbreviation rom := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom.
#[local] Abbreviation img := DAUSImg.psegsAUS.
#[local] Abbreviation entry := SAU_V_stmts.SAU_V_LIVE.
Local Lemma live_walkSAU : forall (F : ArmStmtSAU.actxA) (K : SAUSpInv.spconstSAU) (SPE : Z)
  (RNG : ExecF.footprint) (c : vmc) (payload : list byte) (m : word -> option byte)
  (FR : bvmap 5 word) (fc : bv 32)
  (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
  SAUSpInv.spctx_okSAU F K SPE -> ArmStmtSAU.fpA F RNG -> SAU_Vkit.vop_ctxSAU F RNG c payload m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk img m (ArmStmtSAU.ac_lo F) (ArmStmtSAU.ac_sp F) ->
  2 <= mv_frame_end c - mv_pc c ->
  let pc := mv_pc c in
  let kind := USpTac.zbyte_at payload pc in
  let want := USpTac.zbyte_at payload (pc + 1) in
  let got := List.fold_right (fun (e : Z * Z * Z) (n : Z) =>
    let '(kd, _, _) := e in
    (if negb (kd =? 0) && ((kind =? 0) || (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.m32 kd =? kind))
       then 1 else 0) + n) 0 (mv_h c) in
  let vA := ArmStmtSAU.V_A F in let sp := ArmStmtSAU.ac_sp F in
  ExecF.evtF img RNG (fun ms => exists (m2 : word -> option byte),
    VAT img m2 vA (set_pc c (pc + 2)) /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch
      ((vA + 16, vA + 24) :: (sp - 16, sp) :: nil) m m2 /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono img m m2 /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv img m2 /\
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk img m2 (ArmStmtSAU.ac_lo F) sp /\
    (if 64 <? kind then
       exists (y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y24 y28 y29 y30 y31 : word),
         ms = atMS (SAUSpInv.lregsSAU F SPE (wz SAUSpFrame.SAU_FAIL_TAIL) y5 y6 y7
                    (wz vA) (wz AddrAUS.d_dsl____str__16) (wz kind) y13 y14 y15 y16 y17
                    y20 y22 y24 y28 y29 y30 y31)
                 FR (wz SAUSpFrame.SAU_DSL_VNOTE) fc None m2 (rom img)
     else
       exists (y5 y6 y7 y16 y17 y28 y29 y30 y31 : word),
         ms = atMS (SAUSpInv.lregsSAU F SPE (wz SAU_Vkit.SAU_K_R_TCL) y5 y6 y7
                    (wz vA) (wz AddrAUS.d_dsl____str__17) (wz kind) (wz want) (wz got)
                    (wz (if want =? got then AddrAUS.d_dsl____str__7 else AddrAUS.d_dsl____str__8))
                    y16 y17 (wz want) (wz kind) (wz got) y28 y29 y30 y31)
                 FR (wz SAUSpFrame.SAU_DSL_VNOTE) fc None m2 (rom img)))
    (atMS (SAUSpInv.lregsSAU F SPE x1 x5 x6 x7 (wz entry) (wz SAUSpFrame.SAU_VOP_TABLE) (wz 4)
       x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) FR (wz entry) fc None m (rom img)).
Proof.
  intros until x31. intros SP FP CTX STK NONSHORT.
  cbv zeta.
  lazymatch goal with |- ExecF.evtF _ _ ?p _ => set (Post := p) end.
  destruct CTX as (VI & VB & AL & VC & WF & MI & RV & RO & LEN & CUR & FE & REST).
  pose proof (VmCells.wf_pc c WF) as RPC. pose proof (VmCells.wf_frame_end c WF) as RFE.
  unfold VmCells.zu64 in RPC, RFE. unfold VmCells.VSIZE in VB, RV.
  assert (IMG : 0 <= AddrAUS.img_hi) by (intro H; vm_compute in H; discriminate H).
  unfold SAUSpInv.lregsSAU, SAU_V_stmts.SAU_V_LIVE, SAUSpFrame.SAU_VOP_TABLE.
  assert (ENV : ArmStmtSAU.V_A F + VmCells.VSIZE <= ArmStmtSAU.ac_lo F /\
       ArmStmtSAU.ac_lo F + 16 <= ArmStmtSAU.ac_sp F /\ ATOP <= ArmStmtSAU.ac_lo F /\
       LayoutA.amem_rng (ArmStmtSAU.V_A F) VmCells.VSIZE).
  { clear AL RV. ASpCloseSAU.close_ctxSAU F K SPE SP.
    change (ArmStmtSAU.V_A F + SAUSpFrame.SAU_V_SIZE <= ArmStmtSAU.ac_lo F /\
       ArmStmtSAU.ac_lo F + 16 <= ArmStmtSAU.ac_sp F /\ ATOP <= ArmStmtSAU.ac_lo F /\
       LayoutA.amem_rng (ArmStmtSAU.V_A F) SAUSpFrame.SAU_V_SIZE).
    unfold ArmStmtSAU.ARM_STACK_A in ALS. split; [exact VLO|]. split; [lia|]. split; [lia|exact RV]. }
  destruct ENV as (VLO & S16 & ALO & AMV).
  destruct REST as (SZP & AMP & RP & RPS & SEP & SEPS & SZV & RVS & SEPV & SHB0 & PP & PE & STKR).
  pose proof FP as (_ & _ & IMGR & _).
  assert (IMGpos : 0 < AddrAUS.img_hi) by (vm_compute; reflexivity).
  assert (PRE : U_u8.u8_pre (ArmStmtSAU.V_A F) c payload)
    by (unfold U_u8.u8_pre; repeat first [assumption|split|lia]).
  assert (LP : 0 < mv_prog_len c) by lia.
  assert (SHProg : ShadowA.shz img m (mv_prog c) (mv_prog_len c))
    by (apply ShadowA.shz0_shz; first [assumption|lia]).
  pose proof (U_u8.u8_pre_next _ _ _ PRE) as PRE2.
  remember (ArmStmtSAU.V_A F) as V in *. pose proof VC as CELLS. VmCells.vat_open CELLS.
  Ltac to_reader :=
    do 32 first [lazymatch goal with |- ExecF.evtF _ _ _ (atMS _ _ ?p _ _ _ _) =>
                   unify p (wz dsl_u8_specA_r2.A_DSL_U8F) end
                | let B := fresh "Br" in brF_f B | let B := fresh "Br" in brF_t B
                | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep].
  to_reader.
  eapply ExecF.evtF_cut.
  { eapply (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (ArmStmtSAU.ac_sp F) V c payload (ArmStmtSAU.ac_lo F));
      first [assumption|right; lia|lia]. }
  intros s (a1 & a11 & a12 & a13 & a14 & a15 & mA & -> & WA & MA & IA & VA & PA & STA & SHA & ZA & ZPA).
  idtac "LIVE_FIRST_READ_POST".
  assert (RAread : (mv_pc c <? mv_frame_end c) = true) by (apply Z.ltb_lt; lia).
  unfold U_u8.u8_val; rewrite RAread.
  pose proof VA as CellsA. unfold U_u8.u8_pc in CellsA; rewrite RAread in CellsA.
  VmCells.vat_open CellsA.
  pose proof (USpTac.zbyte_at_range payload (mv_pc c)) as RANGEa.
  Ltac resume_reader outm locality :=
    lazymatch type of locality with
    | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch _ _ ?dest =>
      constr_eq dest outm;
      lazymatch goal with
      | |- ExecF.evtF ?segs ?rng ?post (atMS ?r ?fr ?pc ?fctl None ?curmem ?rom0) =>
        constr_eq curmem outm;
        let z := eval vm_compute in (bv_unsigned pc) in
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.is_closed_lits z;
        let pred := constr:(fun ip : word => ExecF.evtF segs rng post
                                    (atMS r fr ip fctl None curmem rom0)) in
        let next := constr:(ExecF.evtF segs rng post
                             (atMS r fr (Z_to_bv 64 z) fctl None curmem rom0)) in
        cut next; [let H := fresh in intro H;
                   exact (eq_rect (Z_to_bv 64 z) pred H pc
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.Z_to_bv_bv_unsigned pc))
                  | idtac]
      end
    end.
  resume_reader mA WA.
  lazymatch goal with
  | |- ExecF.evtF _ _ _ (atMS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac "LIVE_RETURN_A_LITERAL"
  | _ => fail 1 "LIVE_RETURN_A_NONLITERAL" end.
  first [ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep; idtac "LIVE_RETURN_A_FIRST_STEP"
        | fail 1 "LIVE_RETURN_A_FIRST_STEP_BLOCK" ].
  let rec to_next n := lazymatch goal with
    | |- ExecF.evtF _ _ _ (atMS _ _ ?p _ _ _ _) =>
      first [ unify p (wz dsl_u8_specA_r2.A_DSL_U8F); idtac "LIVE_SECOND_CALL_HEAD"
            | lazymatch n with S ?k =>
                first [first [let B := fresh "Br" in brF_f B | let B := fresh "Br" in brF_t B |
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep]; to_next k
                      | fail 1 "LIVE_BETWEEN_CALLS_BLOCK_REMAINING" n]
              | O => fail 1 "LIVE_BETWEEN_CALLS_BOUND" end ]
    | _ => fail 1 "LIVE_BETWEEN_CALLS_SIDE_CONDITION"
    end in to_next (31%nat).
  eapply ExecF.evtF_cut.
  { eapply (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (ArmStmtSAU.ac_sp F) V (set_pc c (U_u8.u8_pc c)) payload (ArmStmtSAU.ac_lo F));
      cbn [set_pc mv_prog mv_prog_len]; first [assumption|right; lia|lia]. }
  intros s (b1 & b11 & b12 & b13 & b14 & b15 & mB & -> & WB & MB & IB & VBC & PB & STB & SHB0' & ZB & ZPB).
  idtac "LIVE_SECOND_READ_POST".
  resume_reader mB WB.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_trans _ _ _ _ WA WB) as WAB.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_trans img _ _ _ MA MB) as MAB.
  assert (E1 : (mv_pc c <? mv_frame_end c) = true) by (apply Z.ltb_lt; lia).
  assert (E2 : (mv_pc c + 1 <? mv_frame_end c) = true) by (apply Z.ltb_lt; lia).
  unfold U_u8.u8_val, U_u8.u8_pc in *.
  rewrite E1 in *. cbn [set_pc mv_pc mv_frame_end] in *. rewrite E2 in *.
  pose proof (USpTac.zbyte_at_range payload (mv_pc c)) as KIND.
  assert (VB2 : VAT img mB V (set_pc c (mv_pc c + 2))).
  { replace (mv_pc c + 2) with (mv_pc c + 1 + 1) by lia. exact VBC. }
  destruct (64 <? USpTac.zbyte_at payload (mv_pc c)) eqn:EK.
  - pose proof EK as BAD. apply Z.ltb_lt in BAD.
    let rec badwalk n :=
      lazymatch goal with |- ExecF.evtF _ _ _ (atMS _ _ ?p _ _ _ _) =>
        first [ unify p (wz SAUSpFrame.SAU_DSL_VNOTE); idtac "LIVE_BAD_NOTE_HEAD"
              | lazymatch n with S ?k =>
                  first [let B := fresh "Br" in brF_f B | let B := fresh "Br" in brF_t B |
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep]; badwalk k
                | O => fail 1 "LIVE_BAD_NOTE_BOUND" end ] end in badwalk (32%nat).
    apply ExecF.evtF_done. unfold Post. cbv beta iota zeta. exists mB.
    split; [exact VB2|]. split; [exact WAB|]. split; [exact MAB|].
    split; [exact IB|]. split; [exact STB|].
    lazymatch goal with
    | |- ex _ => idtac
    | |- (if ?guard then _ else _) =>
        let Hg := fresh "BadGuard" in assert (Hg : guard = true) by exact EK; rewrite Hg
    end.
    unfold SAUSpInv.lregsSAU; do 15 eexists;
      first [reflexivity | match goal with H : V = ArmStmtSAU.V_A F |- _ =>
             rewrite <- H; reflexivity end].
  - pose proof EK as GOOD. apply Z.ltb_ge in GOOD.
    pose proof (VmCells.wf_h_len c WF) as HL.
    destruct (proj1 (VmCells.VAT_hsplit img mB V (set_pc c (mv_pc c + 2)) HL) VB2)
      as (_ & BLOCK & _). cbn [mv_h set_pc] in BLOCK.
    pose proof (VmCells.wf_h c WF) as HW.
    Ltac single_good :=
      once (first [let B := fresh "Br" in brF_f B | let B := fresh "Br" in brF_t B |
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.StepF.zstep]).
    single_good. idtac "LIVE_GOOD_EDGE_ONE".
    single_good. idtac "LIVE_GOOD_EDGE_TWO".
    single_good. idtac "LIVE_GOOD_EDGE_THREE".
    single_good. idtac "LIVE_GOOD_EDGE_FOUR".
    single_good. idtac "LIVE_GOOD_EDGE_FIVE".
    single_good. idtac "LIVE_GOOD_EDGE_SIX".
    lazymatch goal with |- ExecF.evtF _ _ _ (atMS ?r _ _ _ _ _ _) =>
      first [let h := fresh in assert (h : reg_get r (Z_to_bv 5 18) = wz (V+192)) by
                (simp_regs; reflexivity); idtac "LIVE_HANDLE_BASE_R18" | idtac];
      first [let h := fresh in assert (h : reg_get r (Z_to_bv 5 24) = wz 0) by
                (simp_regs; reflexivity); idtac "LIVE_COUNT_ZERO_R24" | idtac]
    end.
    lazymatch goal with |- ExecF.evtF _ _ _ (atMS _ _ (wz ?pc) _ _ _ _) =>
      pose (FirstSite := pc) end.
    set (qkind := USpTac.zbyte_at payload (mv_pc c)) in *.
    pose (weight := fun e : Z*Z*Z => let '(k,_,_) := e in
      if negb (k =? 0) && ((qkind =? 0) || (DslBytes.m32 k =? qkind)) then 1 else 0).
    pose (countH := fun ys : list (Z*Z*Z) => List.fold_right (fun e a => weight e + a) 0 ys).
    lazymatch goal with |- ExecF.evtF ?ss ?rr _ (atMS ?r ?fr (wz ?pc) ?ctl None ?mm ?ro) =>
      let fw := eval vm_compute in (fetch_word ss (wz pc)) in
      lazymatch fw with Some ?w => let d := eval vm_compute in (decode_any w) in
        lazymatch d with Some (Load _ _ ?dst ?base _,_) =>
          let n := eval vm_compute in (bv_unsigned base) in idtac "LIVE_TYPED_CURSOR_REGISTER" n;
          let j := eval vm_compute in (bv_unsigned dst) in idtac "LIVE_TYPED_FIELD_REGISTER" j;
          assert (BaseAtEntry : reg_get r base = wz (V+192)) by (simp_regs; reflexivity);
          pose (FieldReg := dst); pose (CursorReg := base);
          pose (LoopRegs := fun (cur acc : Z) (junk t12 t13 : word) =>
            @bvmap_set 5 word (Z_to_bv 5 24) (wz acc)
            (@bvmap_set 5 word base (wz cur) (@bvmap_set 5 word dst junk
              (@bvmap_set 5 word (Z_to_bv 5 12) t12 (@bvmap_set 5 word (Z_to_bv 5 13) t13 r)))));
          assert (Rows : forall (rest pre : list (Z*Z*Z)) (acc : Z) (junk t12 t13 : word),
            mv_h c = pre ++ rest -> rest <> nil -> 0 <= acc <= Z.of_nat (length pre) ->
            acc + countH rest = countH (mv_h c) ->
            ExecF.evtF ss rr Post
              (atMS (LoopRegs (V+192+24*Z.of_nat (length pre)) acc junk t12 t13) fr (wz pc) ctl None mm ro))
        end end
    end.
    { intros rest; induction rest as [|[[kd ptr] size] tail IH]; intros pre acc junk t12 t13 EH Nonempty ACC TOTAL.
      - exfalso. apply Nonempty. reflexivity.
      - pose proof HL as Lengths. rewrite EH, app_length in Lengths.
        change NHANDLES with 16%nat in Lengths. cbn [length] in Lengths.
        pose (cur := V+192+24*Z.of_nat (length pre)).
        assert (CurrentRange : V+192 <= cur /\ cur + 24 <= V+576)
          by (unfold cur; lia).
        pose proof BLOCK as Cells. rewrite EH in Cells.
        destruct (proj1 (hcells_split3 img mB (V+192) pre ((kd,ptr),size) tail) Cells)
          as (_ & HEAD & SUFFIX). fold cur in HEAD, SUFFIX.
        pose proof HW as WFrow. rewrite EH, List.Forall_app in WFrow.
        destruct WFrow as (_ & WFrow). pose proof (List.Forall_inv WFrow) as HK.
        cbn [h_wf] in HK. destruct HK as (HK & _). unfold zi31 in HK.
        assert (SlotKind : ov_read_bytes img mB (wz cur) 4 = Some (cbytes (C4 (wz kd)))).
        { eapply (rw_cells_read_at img mB cur _ 0%nat (C4 (wz kd)));
          [exact HEAD | reflexivity | reflexivity | cbn [Z.of_nat]; unfold wa; f_equal; lia]. }
        pose (slotWeight := weight ((kd,ptr),size)).
        assert (NEXT : acc + slotWeight + countH tail = countH (mv_h c)).
        { change (acc + (weight ((kd,ptr),size) + countH tail) = countH (mv_h c)) in TOTAL.
          unfold slotWeight; lia. }
        fold cur. unfold LoopRegs; simp_regs.
    Ltac same_data_address a b :=
      first [reflexivity | change a with b; reflexivity |
        unfold ShadowA.shadow_of; f_equal; lia |
        unfold ShadowA.shadow_of; f_equal; rewrite !Z.shiftr_div_pow2 by lia;
        change (2^3) with 8; Z.div_mod_to_equations; lia | addr_eq_tac].
    lazymatch goal with |- ExecF.evtF ?ss ?rng ?q (atMS ?r ?fr (wz ?pc) ?ctl ?rv ?mm ?ro) =>
      let fw := eval vm_compute in (fetch_word ss (wz pc)) in
      lazymatch fw with Some ?w =>
        let d := eval vm_compute in (decode_any w) in
        lazymatch d with Some (?i,?sz) =>
          eapply (ExecF.evtF_step_acc ss rng); [reflexivity|
            rewrite (StepF.stepF_gen ss r fr (wz pc) ctl rv mm ro w i sz) by (vm_compute; reflexivity);
            exec_pre i; StepF.exec_cbv; simp_is_x0; simp_regs; vnorm_for i;
            lazymatch goal with |- context [ov_read_bytes ?segs ?mem ?a ?n] =>
              let E := fresh "KindAddress" in
              assert (E : a = wz cur) by (same_data_address a (wz cur));
              let RD := fresh "KindRead" in
              assert (RD : ov_read_bytes segs mem a n = Some (cbytes (C4 (wz kd))))
                by (first [exact SlotKind |
                           exact (eq_rect _ (fun ptr => ov_read_bytes segs mem ptr n =
                             Some (cbytes (C4 (wz kd)))) SlotKind a (eq_sym E))]);
              rewrite RD; idtac "LIVE_SLOT_READ_REWRITTEN";
              load_post; idtac "LIVE_SLOT_VALUE_NORMALIZED"; reflexivity
            end
          | first [constructor; [solve_acc_with RV|constructor] | solve_accs]
          | simp_regs; vnorm_for i; StepF.post_step i;
            rewrite ?USpTac.sx32_small by lia; zsimp; idtac "LIVE_SLOT_EDGE_PROVED" ]
        end
      end
    end.
    assert (MaskKind : DslBytes.m32 kd = kd).
    { rewrite DslBytes.m32_mod. apply Z.mod_small. unfold DslBytes.two32. lia. }
    Ltac advance_to_site site :=
      first [lazymatch goal with |- ExecF.evtF _ _ _ (atMS _ _ ?p _ _ _ _) =>
               unify p (wz site) end
            | single_good].
    destruct (Z.eq_dec kd 0) as [EMPTY|NONEMPTY].
    2: destruct (Z.eq_dec qkind 0) as [ANY|TYPED].
    3: destruct (Z.eq_dec kd qkind) as [MATCH|OTHER].
    all: assert (HeadContribution : weight ((kd,ptr),size) =
      (if (kd =? 0) then 0 else if (qkind =? 0) || (kd =? qkind) then 1 else 0)).
    all: try (unfold weight; rewrite MaskKind; destruct (kd =? 0); reflexivity).
    all: first [rewrite (proj2 (Z.eqb_eq _ _) EMPTY) in HeadContribution; subst kd |
                rewrite (proj2 (Z.eqb_neq _ _) NONEMPTY) in HeadContribution].
    all: try rewrite (proj2 (Z.eqb_eq _ _) ANY) in HeadContribution.
    all: try rewrite (proj2 (Z.eqb_neq _ _) TYPED) in HeadContribution.
    all: try rewrite (proj2 (Z.eqb_eq _ _) MATCH) in HeadContribution.
    all: try rewrite (proj2 (Z.eqb_neq _ _) OTHER) in HeadContribution.
    all: cbn [orb] in HeadContribution.
    1: idtac "LIVE_CASE_EMPTY".
    2: idtac "LIVE_CASE_WILDCARD".
    3: idtac "LIVE_CASE_MATCH".
    4: idtac "LIVE_CASE_OTHER".
    all: assert (Wbound : 0 <= slotWeight <= 1) by
      (unfold slotWeight; rewrite HeadContribution; first [lia|
       repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia]).
    all: destruct tail as [|next rest'].
    all: cbn [length] in Lengths.
    all: first [assert (ExitRow : cur+24 = V+576) by (unfold cur; lia) |
                assert (MoreRows : cur+24 < V+576) by (unfold cur; lia)].
    all: lazymatch type of EH with
    | _ = _ ++ _ :: _ :: _ =>
        do 13 once (advance_to_site FirstSite); idtac "LIVE_INDEXED_BACKEDGE"
    | _ = _ ++ _ :: nil =>
        do 13 once (first [
          lazymatch goal with |- ExecF.evtF _ _ _ (atMS _ _ ?p _ _ _ _) =>
            unify p (wz SAUSpFrame.SAU_DSL_VNOTE) end | try single_good]);
        idtac "LIVE_FINAL_ROW_PREFIX"
    end.
    all: lazymatch goal with |- ExecF.evtF _ _ _ (atMS ?r _ ?p _ _ ?mm _) =>
      constr_eq mm mB; cut (reg_get r (Z_to_bv 5 24) = wz (acc+slotWeight))
    end.
    all: lazymatch goal with |- _ -> ExecF.evtF _ _ _ _ => intro RowCount | _ => idtac end.
    all: lazymatch goal with
    | |- ExecF.evtF _ _ _ (atMS ?r _ ?p _ _ _ _) =>
      lazymatch type of EH with
      | _ = ?prefix ++ ?current :: ?nxt :: ?rem =>
        unify p (wz FirstSite);
        let p1 := constr:(prefix ++ current :: nil) in
        assert (PreNext : mv_h c = p1 ++ nxt :: rem)
          by (rewrite <- app_assoc; exact EH);
        assert (AccNext : 0 <= acc+slotWeight <= Z.of_nat (length p1))
          by (rewrite app_length; cbn [length]; lia);
        assert (CursorNext : V+192+24*Z.of_nat (length p1) = cur+24)
          by (rewrite app_length; cbn [length]; unfold cur; lia);
        pose proof (IH p1 (acc+slotWeight) (reg_get r FieldReg)
                    (reg_get r (Z_to_bv 5 12)) (reg_get r (Z_to_bv 5 13)) PreNext
                    ltac:(discriminate) AccNext NEXT) as NextAt;
        rewrite CursorNext in NextAt; idtac "LIVE_IH_NEXT_AT"
      | _ = _ ++ _ :: nil =>
        change (acc+slotWeight+0 = countH (mv_h c)) in NEXT;
        rewrite Z.add_0_r in NEXT;
        assert (GotRange : 0 <= countH (mv_h c) <= 16) by lia;
        pose proof (USpTac.zbyte_at_range payload (mv_pc c+1)) as WantBounds;
        idtac "LIVE_LAST_TOTAL_RANGE"
      end
    | |- _ = _ => idtac end.
    all: lazymatch goal with |- ExecF.evtF _ _ _ _ =>
      revert RowCount; simp_regs; intro RowCount
    | _ => idtac end.
    all: lazymatch goal with |- ExecF.evtF _ _ _ (atMS ?r _ _ _ _ _ _) =>
      lazymatch type of EH with
      | _ = _ ++ _ :: _ :: _ =>
        lazymatch type of NextAt with ExecF.evtF _ _ _ (atMS ?r' _ _ _ _ _ _) =>
          cut (r' = r); [intro RegisterSuccessor; rewrite <- RegisterSuccessor; exact NextAt |
            unfold LoopRegs, FieldReg; simp_regs;
            try (progress rewrite <- RowCount);
            try solve [repeat first [reflexivity|assumption|
              lazymatch goal with |- TNode _ _ _ = TNode _ _ _ => f_equal end |
              lazymatch goal with |- Some _ = Some _ => f_equal end |
              solve [rewrite RowCount; reflexivity | rewrite <- RowCount; reflexivity |
                     f_equal; lia | congruence]]]]
        end
      | _ = _ ++ _ :: nil =>
        lazymatch type of RowCount with ?lhs = ?rhs =>
          first [constr_eq lhs rhs | progress rewrite RowCount | idtac] end;
        try rewrite NEXT;
        destruct (Z.eqb_spec (USpTac.zbyte_at payload (mv_pc c+1)) (countH (mv_h c))) as [Pass|Fail]
      end
    | _ => idtac end.
    all: lazymatch goal with |- ExecF.evtF _ _ _ _ =>
      do 24 once (advance_to_site SAUSpFrame.SAU_DSL_VNOTE);
      lazymatch goal with |- ExecF.evtF _ _ _ (atMS _ _ ?p _ _ _ _) =>
        unify p (wz SAUSpFrame.SAU_DSL_VNOTE); idtac "LIVE_FINAL_NOTE_ENTRY" end
    | _ => idtac end.
    all: lazymatch goal with |- ExecF.evtF _ _ _ (atMS ?reached _ _ _ _ _ _) =>
      apply ExecF.evtF_done; unfold Post; cbv beta iota zeta; exists mB;
      (split; [exact VB2|]); (split; [exact WAB|]); (split; [exact MAB|]);
      (split; [exact IB|]); (split; [exact STB|]);
      lazymatch goal with
      | |- ex _ => idtac
      | |- (if ?guard then _ else _) =>
          let Hg := fresh in assert (Hg : guard = false) by exact EK; rewrite Hg
      end; fold qkind;
      lazymatch goal with |- context [List.fold_right ?g 0 ?rows] =>
        assert (FoldModel : forall zs, List.fold_right g 0 zs = countH zs) by
          (induction zs as [|[[a b] d] zs IHs]; [reflexivity|
           change (weight ((a,b),d) + List.fold_right g 0 zs = weight ((a,b),d) + countH zs);
           rewrite IHs; reflexivity]); rewrite (FoldModel rows); idtac "LIVE_NOTE_FOLD_EXACT"
      end;
      first [rewrite (proj2 (Z.eqb_eq _ _) Pass)|rewrite (proj2 (Z.eqb_neq _ _) Fail)];
      idtac "LIVE_NOTE_SUFFIX_SELECTED";
      try match goal with H : ?v = ArmStmtSAU.V_A ?frame |- _ => rewrite <- H end;
      let value j := constr:(reg_get reached (Z_to_bv 5 j)) in
      let y5 := value (5%Z) in let y6 := value (6%Z) in let y7 := value (7%Z) in
      let y16 := value (16%Z) in let y17 := value (17%Z) in let y28 := value (28%Z) in
      let y29 := value (29%Z) in let y30 := value (30%Z) in let y31 := value (31%Z) in
      exists y5,y6,y7,y16,y17,y28,y29,y30,y31;
      unfold SAUSpInv.lregsSAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR;
      simp_regs;
      lazymatch goal with |- atMS ?leftRegs ?lf ?lp ?lc ?ls ?lm ?lo =
                             atMS ?rightRegs ?rf ?rp ?rcsr ?rs ?rm ?ro =>
        let rec components n :=
          lazymatch n with
          | O => idtac
          | S ?k =>
            let j := eval vm_compute in (Z.of_nat k) in
            let key := eval vm_compute in (bv_key (Z_to_bv 5 j)) in
            let leftSlot := eval cbv beta iota delta [tget] in (tget key leftRegs) in
            let rightSlot := eval cbv beta iota delta [tget] in (tget key rightRegs) in
            first [unify leftSlot rightSlot |
              lazymatch leftSlot with Some ?lw =>
              lazymatch rightSlot with Some ?rw =>
                let h := fresh "NoteValue" in
                first [assert (h : lw = rw) by
                  (change (reg_get leftRegs (Z_to_bv 5 j) = reg_get rightRegs (Z_to_bv 5 j));
                   simp_regs; try fold qkind; try rewrite RowCount; try rewrite NEXT;
                   first [reflexivity|rewrite <- NEXT; congruence|f_equal; lia|congruence])
                  | idtac "LIVE_NOTE_UNMATCHED_REGISTER" j]
              end end | idtac "LIVE_NOTE_SLOT_SHAPE" j];
            components k
          end in components (32%nat);
        let rec assemble dummy :=
          first [reflexivity|assumption|
            lazymatch goal with
            | |- @TNode ?t _ _ _ = TNode _ _ _ => apply (f_equal3 (@TNode t)); assemble dummy
            | |- @Some ?t _ = Some _ => apply (f_equal (@Some t)); assemble dummy
            end] in
        assert (NoteRegisterMap : leftRegs = rightRegs) by (assemble constr:(I));
        idtac "LIVE_NOTE_TREE_EXACT";
        first [rewrite NoteRegisterMap; reflexivity |
          assert (lf = rf) by reflexivity; assert (lp = rp) by reflexivity;
          assert (lc = rcsr) by reflexivity; assert (ls = rs) by reflexivity;
          assert (lm = rm) by reflexivity; assert (lo = ro) by reflexivity;
          now rewrite NoteRegisterMap]
      end
    | _ => idtac end.
    all: lazymatch goal with
    | |- @eq (bvmap 5 word) _ _ => fail 1 "LIVE_SUCCESSOR_MAP_REMAINS_AFTER_LAST_NOTE"
    | |- atMS _ _ _ _ _ _ _ = _ => fail 1 "LIVE_NOTE_REGISTER_MAP"
    | _ => idtac end.
    all: lazymatch type of HeadContribution with ?head = _ =>
      change slotWeight with head; rewrite HeadContribution
    end.
    all: simp_regs; try rewrite ?USpTac.sx32_small by lia; zsimp.
    all: try fold qkind; try rewrite ANY; try rewrite MATCH.
    all: try lazymatch goal with H : ?x <> ?y |- context [Z.lxor ?x ?y] =>
      assert (0 < Z.lxor x y) by
        (assert (0 <= Z.lxor x y) by (apply Z.lxor_nonneg; first [left; lia | lia]);
         assert (Z.lxor x y <> 0) by (intro He; apply zb_lxor_eq0 in He; contradiction); lia)
    end.
    all: repeat first [
       progress rewrite ?Z.lxor_0_l, ?Z.lxor_0_r, ?Z.lxor_nilpotent, ?Z.lor_0_l, ?Z.lor_0_r,
                        ?Z.land_0_l, ?Z.land_0_r, ?Z.add_0_l, ?Z.add_0_r, ?zb_lxor_eqb0
      | match goal with |- context [bv_swrap 32 ?z] =>
          rewrite (bv_swrap_small 32 z) by (change (-2^31 <= z < 2^31); lia)
        end
      | match goal with |- context [Z.land ?v ?mask] =>
          first [change mask with (Z.ones 32); rewrite (Z.land_ones v 32) by lia
                |change mask with (Z.ones 64); rewrite (Z.land_ones v 64) by lia
                |change mask with (Z.ones 8); rewrite (Z.land_ones v 8) by lia
                |change mask with (Z.ones 1); rewrite (Z.land_ones v 1) by lia]
        end
      | progress rewrite Z.mod_small by lia
      | match goal with |- context [?x =? ?y] =>
          first [rewrite (proj2 (Z.eqb_eq x y) ltac:(lia)) | rewrite (proj2 (Z.eqb_neq x y) ltac:(lia))]
        end
      | match goal with |- context [?x <? ?y] =>
          first [rewrite (proj2 (Z.ltb_lt x y) ltac:(lia)) | rewrite (proj2 (Z.ltb_ge x y) ltac:(lia))]
        end
      | progress cbn [Z.b2z andb orb negb] ].
    all: first [solve [reflexivity | f_equal; lia] | idtac].
    all: lazymatch goal with
    | |- context [Z.lxor ?x ?y <? 1] =>
      let Hxy := fresh "XorNonnegative" in
      assert (Hxy : 0 <= Z.lxor x y) by
        (apply Z.lxor_nonneg; split; first [lia|apply bv_unsigned_in_range|zrange_nonneg]);
      let Guard := fresh "XorLessThanOne" in
      assert (Guard : (Z.lxor x y <? 1) = (x =? y)) by
        (rewrite <- zb_lxor_eqb0;
         destruct (Z.ltb_spec (Z.lxor x y) 1);
         destruct (Z.eqb_spec (Z.lxor x y) 0); first [reflexivity|lia]);
      rewrite Guard;
      first [rewrite (proj2 (Z.eqb_neq x y) ltac:(first [lia|congruence]))
            |rewrite (proj2 (Z.eqb_eq x y) ltac:(first [lia|congruence]))]
    end.
    all: cbn [Z.b2z]; rewrite ?Z.land_0_r, ?Z.add_0_r.
    all: try change (Z.land 1 1) with 1.
    all: lazymatch goal with
    | |- context [bv_swrap ?bits ?a] =>
        rewrite (bv_swrap_small bits a) by (change (-2^31 <= a < 2^31); lia)
    | _ => idtac
    end.
    all: first [solve [reflexivity | f_equal; lia] | idtac].
    all: lazymatch goal with |- ?lhs = ?rhs =>
      let rec shape n t :=
        lazymatch n with O => constr:(99%nat) | S ?k =>
          lazymatch t with
          | Z_to_bv 64 ?a => let u := shape k a in constr:((1%nat,u))
          | Z.add ?a ?b => let u := shape k a in let v := shape k b in constr:((2%nat,u,v))
          | Z.land ?a ?b => let u := shape k a in let v := shape k b in constr:((3%nat,u,v))
          | Z.lor ?a ?b => let u := shape k a in let v := shape k b in constr:((4%nat,u,v))
          | Z.lxor ?a ?b => let u := shape k a in let v := shape k b in constr:((5%nat,u,v))
          | Z.b2z ?a => let u := shape k a in constr:((6%nat,u))
          | Z.ltb ?a ?b => let u := shape k a in let v := shape k b in constr:((7%nat,u,v))
          | Z.eqb ?a ?b => let u := shape k a in let v := shape k b in constr:((8%nat,u,v))
          | bv_swrap _ ?a => let u := shape k a in constr:((9%nat,u))
          | Z.modulo ?a _ => let u := shape k a in constr:((10%nat,u))
          | Z.sub ?a ?b => let u := shape k a in let v := shape k b in constr:((11%nat,u,v))
          | bv_unsigned ?a => let u := shape k a in constr:((12%nat,u))
          | 0%Z => constr:(20%nat) | 1%Z => constr:(21%nat)
          | USpTac.zbyte_at _ _ => constr:(22%nat)
          | Z.pos _ => constr:(23%nat) | Z.neg _ => constr:(24%nat)
          | _ => constr:(90%nat)
          end end in
      let l := shape (10%nat) lhs in let r := shape (10%nat) rhs in
      idtac "LIVE_COUNT_FORM" l r
    end.
    }
    lazymatch goal with |- ExecF.evtF _ _ _ (atMS ?r _ _ _ _ _ _) =>
      pose proof (Rows (mv_h c) nil 0 (reg_get r FieldReg)
        (reg_get r (Z_to_bv 5 12)) (reg_get r (Z_to_bv 5 13)) eq_refl
        ltac:(intro E; rewrite E in HL; discriminate) ltac:(cbn; lia) ltac:(lia)) as Start;
      lazymatch type of Start with ExecF.evtF _ _ _ (atMS ?r0 _ _ _ _ _ _) =>
        assert (InitialRegisters : r0 = r) by
          (unfold LoopRegs, FieldReg; simp_regs;
           try replace (V + 192 + 24 * Z.of_nat (length (@nil (Z*Z*Z)))) with (V+192) by (cbn; lia);
           first [reflexivity | repeat first [reflexivity|assumption|
             lazymatch goal with |- TNode _ _ _ = TNode _ _ _ => f_equal end |
             lazymatch goal with |- Some _ = Some _ => f_equal end | solve [f_equal; lia]]]);
        rewrite InitialRegisters in Start; exact Start
      end
    end.
Qed.
End LiveWalk.

Print Assumptions live_walkSAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep ITree Nodes Decode FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA ASpPresSAU ArmReadLemA A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU ASpKitSSAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_VOP_run_ctx SAU_VOP_checks SAU_VOP_note_budget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_Vchk_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Module PLm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Module PFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.
Module PLNm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.
Module KFm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.

Section LiveReportModel.
Local Open Scope list_scope.
Local Lemma live_good_modelSAU : forall (tgt : DslRunD.DslTargetD PStateA aptrA zt zobj) (d : DS) (st : PStateA) (c : vmc)
    (hp : option zobj -> Z -> Prop),
    hs_rel hp (d_h d) (mv_h c) -> 2 <= d_fe d - d_pc d ->
    znth (d_prog d) (d_pc d) <= DslState.DSL_KIND_MAX (DslRunD.dtD_limits tgt) ->
    0 <= znth (d_prog d) (d_pc d + 1) ->
    let kind := znth (d_prog d) (d_pc d) in
    let want := znth (d_prog d) (d_pc d + 1) in
    let got := List.fold_right (fun (cell : Z * Z * Z) (n : Z) =>
      let '(kd, _, _) := cell in
      (if negb (kd =? 0) && ((kind =? 0) || (DslBytes.m32 kd =? kind)) then 1 else 0) + n) 0 (mv_h c) in
    let ok := want =? got in
    DslRunD.vop_checkD psa_so set_so_psa tgt 4 d st =
      DslMonad.bindD (DslPrimD.dsl_vnote psa_so set_so_psa (DslRunD.dtD_limits tgt)
        (DslBytes.s "expect live kind="%string ++ DslBytes.udecZ kind ++
       DslBytes.s " want="%string ++ DslBytes.udecZ want ++ DslBytes.s " got="%string ++
       DslBytes.udecZ got ++ DslBytes.s " "%string ++ DslRunD.pass_fail ok ++ [10])) (fun _ => DslMonad.retD ok) (sd_pc d (d_pc d + 2)) st.
Proof.
    intros tgt d st c hp HR AV GOOD W0 kind want got ok.
    pose proof (live_cnt_relSAU hp kind (d_h d) (mv_h c) HR) as COUNT.
    fold got in COUNT.
    lazymatch type of COUNT with Z.of_N ?n = _ => set (num := n) in COUNT end.
    assert (EQ : (Z.to_N want =? num)%N = ok).
    { unfold ok. fold want in W0. destruct (Z.eqb_spec want got);
      [apply N.eqb_eq|apply N.eqb_neq]; lia. }
    assert (E0 : (2 <=? Z.to_N (d_fe d - d_pc d))%N = true) by (apply N.leb_le; lia).
    assert (E1 : (d_fe d <=? d_pc d) = false) by (apply Z.leb_gt; lia).
    assert (E2 : (d_fe d <=? d_pc d + 1) = false) by (apply Z.leb_gt; lia).
    assert (BK : (DslState.DSL_KIND_MAX (DslRunD.dtD_limits tgt) <? kind) = false)
      by (apply Z.ltb_ge; exact GOOD).
    unfold DslRunD.vop_checkD, DslPrimD.fr_avail.
    rewrite A_vop_libA.bindD_pure_evalSA.
    cbv beta iota zeta delta [fst snd DslRun.DSL_VOP_DIGEST DslRun.DSL_VOP_COUNT
                               DslRun.DSL_VOP_LAST DslRun.DSL_VOP_LIVE Z.eqb Pos.eqb].
    rewrite E0. cbv beta iota zeta delta [negb]. unfold DslPrimD.dsl_u8.
    rewrite A_vop_libA.bindD_pure_evalSA. cbv beta. rewrite E1.
    cbv beta iota zeta delta [fst snd]. fold kind.
    rewrite A_vop_libA.bindD_pure_evalSA. cbv beta.
    change (d_fe (sd_pc d (d_pc d + 1)) <=? d_pc (sd_pc d (d_pc d + 1))) with (d_fe d <=? d_pc d + 1).
    rewrite E2. cbv beta iota zeta delta [fst snd].
    unfold DslMonad.bindD at 1. unfold DslMonad.getD. rewrite Monad.mbind_mret.
    cbv beta iota zeta delta [fst snd]. rewrite BK.
    try change (znth (d_prog (sd_pc d (d_pc d + 1))) (d_pc (sd_pc d (d_pc d + 1)))) with want.
    try change (d_h (sd_pc (sd_pc d (d_pc d+1)) (d_pc (sd_pc d (d_pc d+1))+1))) with (d_h d).
    fold want. lazymatch goal with |- context [(Z.to_N ?v =? ?n)%N] =>
      change v with want;
      first [change n with num |
        assert (Cn : n = num) by
          (unfold num; change (d_h (sd_pc (sd_pc d (d_pc d+1)) (d_pc (sd_pc d (d_pc d+1))+1))) with (d_h d);
           induction (d_h d) as [|e xs IH]; [reflexivity|];
           destruct (negb (DslState.h_kind e =? 0) && ((kind =? 0) || DslRunD.kind_matches_u (DslState.h_kind e) kind)) eqn:He;
           first [rewrite list_basics.list.filter_cons_True by (rewrite He; exact I) |
                  rewrite list_basics.list.filter_cons_False by (rewrite He; exact id)];
           cbn [List.filter DslBytes.lengthN]; rewrite He; cbn [DslBytes.lengthN]; congruence);
        rewrite Cn] end. rewrite EQ. unfold DslBytes.udecN. rewrite COUNT.
    replace (d_pc d + 2) with (d_pc d + 1 + 1) by lia. reflexivity.
Qed.
End LiveReportModel.
Print Assumptions live_good_modelSAU.

Section LiveBranches.
  Local Open Scope list_scope.
  Context {rc : runConstT}.
   
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  #[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
  #[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.

  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).

  #[local] Abbreviation MINV := (MemInvA librep hp AI).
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

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Hypothesis HVNOTE : VOP_note_callerSAU librep hp AI.

Local Lemma live_short_fullSAU :
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
           (s : trslotsSAU) (sv : svregsSAU)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSAU F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE s sv m -> slots_invSAU F K s ->
      dconstSAU K d -> dinv d -> aroomSAU d -> frm0 fc ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = 4 ->
      x10 = wz (SAU_V_ENTRY 4) -> x11 = wz SAU_VOP_TABLE -> x12 = wz 4 ->
      d_fe d - d_pc d < 2 ->
      implMDA RNG ((ok <- vop_checkD psa_so set_so_psa TGT 4 ;; if ok then ret tt else chk_fail) d) st
        (vpostSAU librep hp AI F SPE RNG s sv m)
        (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
            FR (wz (SAU_V_ENTRY 4)) fc None m (seg_rom psegsAUS)).
Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
      x20 x22 x24 x28 x29 x30 x31 FR fc SP FP (c & MCc) SPR SINV DC DI (NF & ROOM & NC)
      FRM PC SUB X10 X11 X12 SHORT.
    subst x10 x11 x12. change (SAU_V_ENTRY 4) with SAU_V_LIVE.
    assert (OB : d_out_bytes d + 239 < 2^63) by lia.
    pose proof MCc as MC. apply MemInvAc_iff in MC. destruct MC as (LA0 & LBL0 & errv0 & MO0).
    pose proof MO0 as (_ & _ & WF0 & _).
    pose proof (vw_cur _ WF0) as (_ & PCFE & FEPROG).
    destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MCc ltac:(lia))
      as (CTX & REL0 & WFentry).
    pose proof REL0 as (_ & _ & EPC & _ & EFE & _).
    apply A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut.
    { exact (live_short_entrySAU F K SPE RNG c _ m FR fc x1 x5 x6 x7 x13 x14 x15 x16 x17
        x20 x22 x24 x28 x29 x30 x31 SP FP CTX ltac:(lia) ltac:(lia)). }
    intros ms (j1 & j5 & j6 & j7 & j10 & j12 & j13 & j14 & j15 & j16 & j17 & j20 & j22 & j24 & j28 & j29 & j30 & j31 & ->).
    apply ExecF.evtF_done.
  set (Qmid := fun (r : bool * DS) st' R' ms' => dconstSAU K (snd r) /\
         SAU_Vchk_lib.chk_midSAU librep hp AI F SPE RNG s sv m r st' R' ms').
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st Qmid).
  2:{ intros v d' st' R' ms' (DC' & MID). eapply SAU_Vchk_lib.chk_finishSAU with (K:=K); eassumption. }
     
    unfold vop_checkD, fr_avail. apply ASpKitTDSAU.implMDA_pure_bindA.
    cbv beta zeta. cbn [fst snd].
    cbn [DslRun.DSL_VOP_DIGEST DslRun.DSL_VOP_COUNT DslRun.DSL_VOP_LAST
         DslRun.DSL_VOP_LIVE DslRun.DSL_VOP_SLOT DslRun.DSL_VOP_OBJ Z.eqb Pos.eqb].
    assert (SHORT2 : (2 <=? Z.to_N (d_fe d - d_pc d))%N = false)
      by (apply N.leb_gt; lia).
    rewrite SHORT2. cbn [negb].
    apply A_zallocA.implMDA_prefix. eapply trSAU_Nfail. apply ExecF.evtF_done.
    eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st
      (fun r st1 R1 ms1 => Qmid (false,snd r) st1 R1 ms1)).
    { eapply (SAU_Vchk_lib.chk_note_to_midSAU librep hp AI HVNOTE) with
          (F:=F) (K:=K) (s:=s) (sv:=sv) (m0:=m) (c:=c) (fmt:=PFm.FMT_expect_live_short)
          (args:=[]) (ok:=false).
      - exact SP.
      - exact FP.
      - exact MCc.
      - exact SPR.
      - apply presFA_refl.
      - exact DC.
      - exact FRM.
      - exact OB.
      - lia.
      - vm_compute. reflexivity.
      - exact I.
      - exact PLNm.line_expect_live_short.
      - vm_compute. reflexivity.
      - vm_compute; split; discriminate.
      - change (KFm.bytes_ok (DslBytes.s "expect live short FAIL"%string ++ [10])).
        apply KFm.bytes_ok_app; [apply KFm.bytes_ok_s|apply KFm.bytes_ok_cons; [lia|apply KFm.bytes_ok_nil]].
      - unfold SAU_Vchk_lib.chk_backSAU.
        intros R' fr' fc' mr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
        rewrite (ret_pc_even SAU_Vkit.SAU_K_R_SHORT) by (vm_compute; intuition congruence).
        apply SAU_Vkit.trSAU_Rshort.
        apply ExecF.evtF_done; do 19 eexists; reflexivity. }
    intros [] d' st' R' ms' OUT. apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. exact OUT.
  Qed.

Local Lemma live_bad_fullSAU :
    forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
           (s : trslotsSAU) (sv : svregsSAU)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSAU F K SPE -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE s sv m -> slots_invSAU F K s ->
      dconstSAU K d -> dinv d -> aroomSAU d -> frm0 fc ->
      1 <= d_pc d -> znth (d_prog d) (d_pc d - 1) = 4 ->
      x10 = wz (SAU_V_ENTRY 4) -> x11 = wz SAU_VOP_TABLE -> x12 = wz 4 ->
      2 <= d_fe d - d_pc d -> 64 < znth (d_prog d) (d_pc d) ->
      implMDA RNG ((ok <- vop_checkD psa_so set_so_psa TGT 4 ;; if ok then ret tt else chk_fail) d) st
        (vpostSAU librep hp AI F SPE RNG s sv m)
        (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
            FR (wz (SAU_V_ENTRY 4)) fc None m (seg_rom psegsAUS)).
Proof.
    intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
      x20 x22 x24 x28 x29 x30 x31 FR fc SP FP (c & MCc) SPR SINV DC DI (NF & ROOM & NC)
      FRM PC SUB X10 X11 X12 AVAIL BAD.
    subst x10 x11 x12. change (SAU_V_ENTRY 4) with SAU_V_LIVE.
    assert (OB : d_out_bytes d + 239 < 2^63) by lia.
    pose proof MCc as MC. apply MemInvAc_iff in MC. destruct MC as (LA0 & LBL0 & errv0 & MO0).
    pose proof MO0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST0 & _).
    pose proof MO0 as (_ & _ & WF0 & _).
    pose proof (vw_cur _ WF0) as ((OP0 & OPPC) & PCFE & FEPROG).
    assert (PC0 : 0 <= d_pc d) by (exact (Z.le_trans _ _ _ OP0 OPPC)).
    destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MCc ltac:(lia))
      as (CTX & REL0 & WFentry).
    pose proof REL0 as (_ & _ & EPC & _ & EFE & _).
    set (kind := znth (d_prog d) (d_pc d)) in BAD.
    assert (KB : USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c) = kind).
    { rewrite EPC. exact (A_vop_libA.zbyte_at_to_bytesSA (d_prog d) (d_pc d)
                            (vw_prog d WFentry) PC0). }
    assert (KR : 0 <= kind < 256) by (rewrite <- KB; apply USpTac.zbyte_at_range).
    assert (BK : (64 <? kind) = true) by (apply Z.ltb_lt; exact BAD).
    pose proof (live_walkSAU F K SPE RNG c (to_bytes (d_prog d)) m FR fc
      x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 SP FP CTX ST0
      ltac:(rewrite EFE, EPC; exact AVAIL)) as WALK.
    cbv beta zeta in WALK. rewrite KB, BK, EPC in WALK.
    apply A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut; [exact WALK|].
    intros ms (m2 & VAT2 & MU2 & WM2 & MI2 & ST2 & j5 & j6 & j7 & j13 & j14 & j15 & j16 & j17
      & j20 & j22 & j24 & j28 & j29 & j30 & j31 & ->).
    apply ExecF.evtF_done. close_ctxSAU F K SPE SP.
    set (dn := sd_pc d (d_pc d + 1 + 1)).
    assert (WIN2 : win_vs F (ac_sp F - 16) [(V_A F + 16,V_A F + 24);(ac_sp F - 16,ac_sp F)]).
    { constructor; [left; cbn; unfold SAU_V_SIZE; lia|]. constructor; [right; cbn; lia|constructor]. }
    replace (d_pc d + 2) with (d_pc d + 1 + 1) in VAT2 by lia.
    destruct (SAU_Vkit.minv_advanceSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
      F K SPE RNG d st m m2 s sv c (d_pc d + 1 + 1) _ (ac_sp F - 16) SP SPR DC MCc
      ltac:(lia) VAT2 MU2 WM2 WIN2 ltac:(unfold ARM_STACK_A in ALS; lia) ltac:(lia) MI2 ST2)
      as ((cn & MCn) & SPRn & PRn & DCn & _). fold dn in MCn, DCn.
    assert (NFn : d_n_fail dn + 2 < 2^63) by (change (d_n_fail d + 2 < 2^63); lia).
  assert (UL : forall v, (List.length (DslBytes.udecZ v) <= 24)%nat).
  { assert (UA : forall f v, (List.length (DslBytes.udigits_aux v f) <= f)%nat).
    { induction f as [|f IH]; intros v; cbn [DslBytes.udigits_aux List.length]; [lia|].
      destruct (v =? 0); cbn [List.length]; [lia|]. rewrite length_app. cbn [List.length]. specialize (IH (v / 10)). lia. }
    intro v. unfold DslBytes.udecZ, DslBytes.dec_fuel. destruct (v =? 0); [cbn;lia|apply UA]. }
  set (Qmid := fun (r : bool * DS) st' R' ms' => dconstSAU K (snd r) /\
         SAU_Vchk_lib.chk_midSAU librep hp AI F SPE RNG s sv m r st' R' ms').
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st Qmid).
  2:{ intros v d' st' R' ms' (DC' & MID). eapply SAU_Vchk_lib.chk_finishSAU with (K:=K); eassumption. }
     
    unfold vop_checkD, fr_avail. apply ASpKitTDSAU.implMDA_pure_bindA.
    cbv beta zeta. cbn [fst snd].
    cbn [DslRun.DSL_VOP_DIGEST DslRun.DSL_VOP_COUNT DslRun.DSL_VOP_LAST
         DslRun.DSL_VOP_LIVE DslRun.DSL_VOP_SLOT DslRun.DSL_VOP_OBJ Z.eqb Pos.eqb].
    assert (E0 : (2 <=? Z.to_N (d_fe d - d_pc d))%N = true) by (apply N.leb_le; lia).
    assert (E1 : (d_fe d <=? d_pc d) = false) by (apply Z.leb_gt; lia).
    assert (E2 : (d_fe d <=? d_pc d + 1) = false) by (apply Z.leb_gt; lia).
    rewrite E0. cbn [negb]. unfold DslPrimD.dsl_u8.
    apply ASpKitTDSAU.implMDA_pure_bindA. cbv beta. rewrite E1. cbn [fst snd].
    apply ASpKitTDSAU.implMDA_pure_bindA. cbv beta.
    change (d_fe (sd_pc d (d_pc d + 1)) <=? d_pc (sd_pc d (d_pc d + 1))) with (d_fe d <=? d_pc d + 1).
    rewrite E2. cbn [fst snd].
    change (DslState.DSL_KIND_MAX (DslRunD.dtD_limits TGT) <? znth (d_prog d) (d_pc d)) with (64 <? kind).
    rewrite BK.
    

    pose (report := (DslMonad.bindD
      (DslPrimD.dsl_vnote psa_so set_so_psa (DslRunD.dtD_limits TGT)
         (DslBytes.s "expect live kind="%string ++ DslBytes.udecZ kind ++
          DslBytes.s " range FAIL"%string ++ [10]))
      (fun _ => DslMonad.retD false) : DslMonad.MD PStateA aptrA zt zobj bool)).
    assert (DROP : forall Q ms,
      implMDA RNG (report dn) st Q ms ->
      implMDA RNG (DslMonad.bindD DslMonad.getD (fun _ : DS => report) dn) st Q ms).
    { intros Q ms H. unfold ImplA.implMDA in H |- *.
      unfold DslMonad.bindD at 1. unfold DslMonad.getD.
      rewrite Monad.mbind_mret. exact H. }
    apply DROP. unfold report.
    eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ dn st
      (fun r st1 R1 ms1 => Qmid (false,snd r) st1 R1 ms1)).
    { eapply (SAU_Vchk_lib.chk_note_to_midSAU librep hp AI HVNOTE) with
          (F:=F) (K:=K) (s:=s) (sv:=sv) (m0:=m) (c:=cn) (fmt:=PFm.FMT_expect_live_range)
          (args:=[PLm.PA_u kind]) (ok:=false).
      - exact SP.
      - exact FP.
      - exact MCn.
      - exact SPRn.
      - exact PRn.
      - exact DCn.
      - exact FRM.
      - exact OB.
      - exact NFn.
      - vm_compute. reflexivity.
      - cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU app].
        split; [split; [lia | rewrite unsigned_lit by lia; apply Z.mod_small; lia] | exact I].
      - apply PLNm.line_expect_live_range; lia.
      - vm_compute; reflexivity.
      - change (1 <= Z.of_nat (List.length (DslBytes.s "expect live kind="%string ++ DslBytes.udecZ kind ++
                                   DslBytes.s " range FAIL"%string ++ [10])) <= 239).
        pose proof (UL kind). rewrite !length_app. cbn [List.length DslBytes.s]. lia.
      - change (KFm.bytes_ok (DslBytes.s "expect live kind="%string ++ DslBytes.udecZ kind ++
                              DslBytes.s " range FAIL"%string ++ [10])).
        repeat first [apply KFm.bytes_ok_app | apply KFm.bytes_ok_s | apply KFm.bytes_ok_udecZ |
                      apply KFm.bytes_ok_cons; [lia|] | apply KFm.bytes_ok_nil].
      - unfold SAU_Vchk_lib.chk_backSAU.
        intros R' fr' fc' mr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
        rewrite (ret_pc_even SAU_FAIL_TAIL) by (vm_compute; intuition congruence).
        apply ExecF.evtF_done; do 19 eexists; reflexivity. }
    intros [] d' st' R' ms' OUT. apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. exact OUT.
Qed.

Print Assumptions live_short_fullSAU.
Print Assumptions live_bad_fullSAU.



Local Lemma live_good_noteSAU : forall (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA)
    (m : mem) (c : vmc) (s : trslotsSAU) (sv : svregsSAU) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc librep hp AI F RNG d st m c ->
    sprivSAU F SPE s sv m -> dconstSAU K d -> aroomSAU d -> frm0 fc ->
    2 <= d_fe d - d_pc d -> znth (d_prog d) (d_pc d) <= 64 ->
    forall (m2 : mem) (j5 j6 j7 j16 j17 j28 j29 j30 j31 : word),
    VAT psegsAUS m2 (V_A F) (set_pc c (mv_pc c + 2)) ->
    munch [(V_A F + 16,V_A F + 24);(ac_sp F - 16,ac_sp F)] m m2 ->
    wmono psegsAUS m m2 -> mem_inv psegsAUS m2 -> stk psegsAUS m2 (ac_lo F) (ac_sp F) ->
    let kind := USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c) in
    let want := USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c + 1) in
    let got := List.fold_right (fun (cell : Z * Z * Z) (n : Z) =>
      let '(kd, _, _) := cell in
      (if negb (kd =? 0) && ((kind =? 0) || (DslBytes.m32 kd =? kind)) then 1 else 0) + n) 0 (mv_h c) in
      implMDA RNG ((ok <- vop_checkD psa_so set_so_psa TGT 4 ;; if ok then ret tt else chk_fail) d) st
        (vpostSAU librep hp AI F SPE RNG s sv m)
        (MS (lregsSAU F SPE (wz SAU_Vkit.SAU_K_R_TCL) j5 j6 j7 (wz (V_A F))
             (wz AddrAUS.d_dsl____str__17) (wz kind) (wz want) (wz got)
             (wz (if want =? got then AddrAUS.d_dsl____str__7 else AddrAUS.d_dsl____str__8))
             j16 j17 (wz want) (wz kind) (wz got) j28 j29 j30 j31)
            FR (wz SAU_DSL_VNOTE) fc None m2 (seg_rom psegsAUS)).
Proof.
    intros F K SPE RNG d st m c s sv FR fc SP FP MCc SPR DC (NF & ROOM & NC) FRM AVAIL GOOD
      m2 j5 j6 j7 j16 j17 j28 j29 j30 j31 VAT2 MU2 WM2 MI2 ST2.
    assert (OB : d_out_bytes d + 239 < 2^63) by lia.
    pose proof MCc as MC. apply MemInvAc_iff in MC. destruct MC as (LA0 & LBL0 & errv0 & MO0).
    pose proof MO0 as (_ & _ & WF0 & _).
    pose proof (vw_cur _ WF0) as ((OP0 & OPPC) & PCFE & FEPROG).
    assert (PC0 : 0 <= d_pc d) by (exact (Z.le_trans _ _ _ OP0 OPPC)).
    destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MCc ltac:(lia))
      as (CTX & REL0 & WFentry).
    pose proof REL0 as (_ & _ & EPC & _ & EFE & _).
    set (kind := znth (d_prog d) (d_pc d)). set (want := znth (d_prog d) (d_pc d + 1)).
    assert (KB : USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c) = kind).
    { rewrite EPC. exact (A_vop_libA.zbyte_at_to_bytesSA (d_prog d) (d_pc d) (vw_prog d WFentry) PC0). }
    assert (WB : USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c+1) = want).
    { assert (PC1 : 0 <= d_pc d + 1) by (clear - PC0; lia).
      rewrite EPC. exact (A_vop_libA.zbyte_at_to_bytesSA (d_prog d) (d_pc d + 1) (vw_prog d WFentry) PC1). }
    assert (KR : 0 <= kind < 256) by (rewrite <- KB; apply USpTac.zbyte_at_range).
    assert (WR : 0 <= want < 256) by (rewrite <- WB; apply USpTac.zbyte_at_range).
    cbv zeta. rewrite KB, WB. set (got := List.fold_right (fun (cell : Z * Z * Z) (n : Z) =>
      let '(kd, _, _) := cell in
      (if negb (kd =? 0) && ((kind =? 0) || (DslBytes.m32 kd =? kind)) then 1 else 0) + n) 0 (mv_h c)).
    set (ok := want =? got). rewrite EPC in VAT2.
    assert (HR : hs_rel hp (d_h d) (mv_h c)) by (clear - REL0; unfold vm_rel in REL0; tauto).
    assert (HL : List.length (mv_h c) = 16%nat).
    { pose proof (hs_rel_length hp (d_h d) (mv_h c) HR) as H.
      rewrite <- H. exact (vw_h_len _ WFentry). }
    assert (GR : 0 <= got <= 16).
    { assert (HRg : forall hs, 0 <= List.fold_right (fun (cell : Z * Z * Z) (n : Z) =>
      let '(kd, _, _) := cell in
      (if negb (kd =? 0) && ((kind =? 0) || (DslBytes.m32 kd =? kind)) then 1 else 0) + n) 0 hs <= Z.of_nat (List.length hs)).
      { induction hs as [|[[kd p] sz] hs IH]; cbn [List.fold_right List.length]; [lia|].
        destruct (negb (kd =? 0) && ((kind =? 0) || (DslBytes.m32 kd =? kind))); lia. }
      specialize (HRg (mv_h c)). rewrite HL in HRg. exact HRg. }
    assert (GOOD_T : kind <= DslState.DSL_KIND_MAX (DslRunD.dtD_limits TGT)) by exact GOOD.
    pose proof (live_good_modelSAU TGT d st c hp HR AVAIL GOOD_T (proj1 WR)) as MODEL.
    cbv beta zeta in MODEL. fold kind want in MODEL. fold got in MODEL. fold ok in MODEL.
    close_ctxSAU F K SPE SP.
    set (dn := sd_pc d (d_pc d + 1 + 1)).
    assert (WIN2 : win_vs F (ac_sp F - 16) [(V_A F + 16,V_A F + 24);(ac_sp F - 16,ac_sp F)]).
    { constructor; [left; cbn; unfold SAU_V_SIZE; lia|]. constructor; [right; cbn; lia|constructor]. }
    replace (d_pc d + 2) with (d_pc d + 1 + 1) in VAT2 by lia.
    destruct (SAU_Vkit.minv_advanceSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
      F K SPE RNG d st m m2 s sv c (d_pc d + 1 + 1) _ (ac_sp F - 16) SP SPR DC MCc
      ltac:(lia) VAT2 MU2 WM2 WIN2 ltac:(unfold ARM_STACK_A in ALS; lia) ltac:(lia) MI2 ST2)
      as ((cn & MCn) & SPRn & PRn & DCn & _). fold dn in MCn, DCn.
    assert (NFn : d_n_fail dn + 2 < 2^63) by (change (d_n_fail d + 2 < 2^63); lia).
  assert (UL : forall v, (List.length (DslBytes.udecZ v) <= 24)%nat).
  { assert (UA : forall f v, (List.length (DslBytes.udigits_aux v f) <= f)%nat).
    { induction f as [|f IH]; intros v; cbn [DslBytes.udigits_aux List.length]; [lia|].
      destruct (v =? 0); cbn [List.length]; [lia|]. rewrite length_app. cbn [List.length]. specialize (IH (v / 10)). lia. }
    intro v. unfold DslBytes.udecZ, DslBytes.dec_fuel. destruct (v =? 0); [cbn;lia|apply UA]. }
    replace (d_pc d + 2) with (d_pc d + 1 + 1) in MODEL by lia. fold dn in MODEL.
    set (line := DslBytes.s "expect live kind="%string ++ DslBytes.udecZ kind ++
       DslBytes.s " want="%string ++ DslBytes.udecZ want ++ DslBytes.s " got="%string ++
       DslBytes.udecZ got ++ DslBytes.s " "%string ++ DslRunD.pass_fail ok ++ [10]) in MODEL.
  set (Qmid := fun (r : bool * DS) st' R' ms' => dconstSAU K (snd r) /\
         SAU_Vchk_lib.chk_midSAU librep hp AI F SPE RNG s sv m r st' R' ms').
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st Qmid).
  2:{ intros v d' st' R' ms' (DC' & MID). eapply SAU_Vchk_lib.chk_finishSAU with (K:=K); eassumption. }
  lazymatch goal with |- implMDA _ _ _ _ ?msn =>
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA at 1; rewrite MODEL;
    change (implMDA RNG (DslMonad.bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line)
                         (fun _ => DslMonad.retD ok) dn) st Qmid msn) end.
    eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ dn st
      (fun r st1 R1 ms1 => Qmid (ok,snd r) st1 R1 ms1)).
    { eapply (SAU_Vchk_lib.chk_note_to_midSAU librep hp AI HVNOTE) with
          (F:=F) (K:=K) (s:=s) (sv:=sv) (m0:=m) (c:=cn) (fmt:=PFm.FMT_expect_live)
          (args:=[PLm.PA_u kind; PLm.PA_u want; PLm.PA_u got; PLm.PA_s (DslRunD.pass_fail ok)]) (ok:=ok).
      - exact SP.
      - exact FP.
      - exact MCn.
      - exact SPRn.
      - exact PRn.
      - exact DCn.
      - exact FRM.
      - exact OB.
      - exact NFn.
      - vm_compute. reflexivity.
      - cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU app].
        split; [split; [lia|rewrite unsigned_lit by lia; apply Z.mod_small; lia]|].
        split; [split; [lia|rewrite unsigned_lit by lia; apply Z.mod_small; lia]|].
        split; [split; [lia|rewrite unsigned_lit by lia; apply Z.mod_small; lia]|].
        split; [destruct ok; vm_compute; reflexivity|exact I].
      - pose proof (PLNm.line_expect_live kind want (Z.to_N got) ok ltac:(lia) ltac:(lia)
           ltac:(rewrite Z2N.id by lia; lia)) as Render.
        unfold DslBytes.udecN in Render. rewrite Z2N.id in Render by lia. exact Render.
      - destruct ok; vm_compute; reflexivity.
      - pose proof (UL kind); pose proof (UL want); pose proof (UL got).
        change (1 <= Z.of_nat (List.length line) <= 239). unfold line, DslRunD.pass_fail.
        destruct ok; rewrite !length_app; cbn [List.length DslBytes.s]; lia.
      - change (KFm.bytes_ok line). unfold line, DslRunD.pass_fail. destruct ok;
        repeat first [apply KFm.bytes_ok_app | apply KFm.bytes_ok_s | apply KFm.bytes_ok_udecZ |
                      apply KFm.bytes_ok_cons; [lia|] | apply KFm.bytes_ok_nil].
      - unfold SAU_Vchk_lib.chk_backSAU.
        intros R' fr' fc' mr t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
        rewrite (ret_pc_even SAU_Vkit.SAU_K_R_TCL) by (vm_compute; intuition congruence).
        eapply (SAU_Vkit.trSAU_Rtcl R' _ F SPE want got); [lia|lia|].
        apply ExecF.evtF_done; do 19 eexists; reflexivity. }
    intros [] d' st' R' ms' OUT. apply ImplAKit.implMDA_ret. apply ExecF.evtF_done. exact OUT.
Qed.

Print Assumptions live_good_noteSAU.

Theorem V_live_proofSAU :
  V_check_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz
    zser_def zser_inf zser_gz zser_fd librep hp AI 4.
Proof.
  unfold V_check_stmtSAU.
  intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
    x20 x22 x24 x28 x29 x30 x31 FR fc SP FP INV SPR SINV DC DI ROOM FRM PC SUB X10 X11 X12.
  destruct (d_fe d - d_pc d <? 2) eqn:AV.
  { apply Z.ltb_lt in AV.
    exact (live_short_fullSAU F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
      x20 x22 x24 x28 x29 x30 x31 FR fc SP FP INV SPR SINV DC DI ROOM FRM PC SUB X10 X11 X12 AV). }
  apply Z.ltb_ge in AV. destruct (64 <? znth (d_prog d) (d_pc d)) eqn:EK.
  { apply Z.ltb_lt in EK.
    exact (live_bad_fullSAU F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
      x20 x22 x24 x28 x29 x30 x31 FR fc SP FP INV SPR SINV DC DI ROOM FRM PC SUB X10 X11 X12 AV EK). }
  pose proof EK as SUPPORTED. apply Z.ltb_ge in SUPPORTED.
  destruct INV as (c & MCc). subst x10 x11 x12. change (SAU_V_ENTRY 4) with SAU_V_LIVE.
  pose proof MCc as MC. apply MemInvAc_iff in MC. destruct MC as (LA0 & LBL0 & errv0 & MO0).
  pose proof MO0 as (_ & _ & WF0 & _). pose proof (vw_cur _ WF0) as (_ & PCFE & FEPROG).
  pose proof MO0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST0 & _).
  destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MCc ltac:(lia))
    as (CTX & REL0 & WFentry).
  pose proof REL0 as (_ & _ & EPC & _ & EFE & _).
  assert (KB : USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c) = znth (d_prog d) (d_pc d)).
  { assert (PC0 : 0 <= d_pc d) by lia. rewrite EPC.
    exact (A_vop_libA.zbyte_at_to_bytesSA (d_prog d) (d_pc d) (vw_prog d WFentry) PC0). }
  assert (KTEST : (64 <? USpTac.zbyte_at (to_bytes (d_prog d)) (mv_pc c)) = false) by (rewrite KB; exact EK).
  pose proof (live_walkSAU F K SPE RNG c (to_bytes (d_prog d)) m FR fc
    x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 SP FP CTX ST0
    ltac:(rewrite EFE, EPC; exact AV)) as WALK.
  cbv beta zeta in WALK. rewrite KTEST in WALK.
  apply A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut; [exact WALK|].
  intros ms (m2 & VAT2 & MU2 & WM2 & MI2 & ST2 & j5 & j6 & j7 & j16 & j17 & j28 & j29 & j30 & j31 & ->).
  apply ExecF.evtF_done.
  exact (live_good_noteSAU F K SPE RNG d st m c s sv FR fc SP FP MCc SPR DC ROOM FRM AV SUPPORTED
    m2 j5 j6 j7 j16 j17 j28 j29 j30 j31 VAT2 MU2 WM2 MI2 ST2).
Qed.
End LiveBranches.
Print Assumptions V_live_proofSAU.
