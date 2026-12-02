(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Strings.String Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Local Lemma v_last_check_evalSAU :
  forall (tgt : DslRunD.DslTargetD ModelA.PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
         (d : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (st : ModelA.PStateA),
    let report := fun (dn : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
                      (line : list Z) (ok : bool) =>
      DslMonad.bindD
        (DslPrimD.dsl_vnote ModelA.psa_so ModelA.set_so_psa (DslRunD.dtD_limits tgt) line)
        (fun _ => DslMonad.retD ok) dn st in
    DslRunD.vop_checkD ModelA.psa_so ModelA.set_so_psa tgt 3 d st =
      if Z.leb (DState.d_fe d) (DState.d_pc d) then
        report d (DslBytes.s "expect last short FAIL"%string ++ [10]) false
      else
        let want := Prelim.znth (DState.d_prog d) (DState.d_pc d) in
        let dn := DState.sd_pc d (DState.d_pc d + 1) in
        if Z.ltb DslState.DSL_NONE want then
          report dn (DslBytes.s "expect last want="%string ++ DslBytes.udecZ want ++
                     DslBytes.s " unknown FAIL"%string ++ [10]) false
        else
          let got := DState.d_last_rc dn in
          let ok := Z.eqb want got in
          report dn (DslBytes.s "expect last want="%string ++ DslBytes.udecZ want ++
                     DslBytes.s " got="%string ++ DslBytes.sdecZ got ++
                     DslBytes.s " "%string ++ DslRunD.pass_fail ok ++ [10]) ok.
Proof.
  intros tgt d st. unfold DslRunD.vop_checkD, DslPrimD.fr_avail.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.bindD_pure_evalSA.
  cbv beta iota zeta delta [fst snd DslRun.DSL_VOP_DIGEST DslRun.DSL_VOP_COUNT
                            DslRun.DSL_VOP_LAST Z.eqb Pos.eqb].
  destruct (Z.leb (DState.d_fe d) (DState.d_pc d)) eqn:Hend.
  - assert (Short : (1 <=? Z.to_N (DState.d_fe d - DState.d_pc d))%N = false).
    { apply N.leb_gt. apply Z.leb_le in Hend. lia. }
    rewrite Short. reflexivity.
  - assert (Avail : (1 <=? Z.to_N (DState.d_fe d - DState.d_pc d))%N = true).
    { apply N.leb_le. apply Z.leb_gt in Hend. lia. }
    rewrite Avail. cbv beta iota zeta delta [negb].
    unfold DslPrimD.dsl_u8. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.bindD_pure_evalSA.
    cbv beta. rewrite Hend. cbv beta iota zeta delta [fst snd].
    unfold DslMonad.bindD at 1. unfold DslMonad.getD.
    rewrite Monad.mbind_mret. cbv beta iota zeta delta [fst snd].
    destruct (Z.ltb DslState.DSL_NONE (Prelim.znth (DState.d_prog d) (DState.d_pc d)));
      reflexivity.
Qed.
Print Assumptions v_last_check_evalSAU.

Local Lemma v_last_target_limitsSAU {rc : RunConst.runConstT} :
  forall RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd,
    DslRunD.dtD_limits
      (@DslZlibDSA.zlib_targetSA rc RESV zstepS zkill_def zkill_inf zkill_gz
         zser_def zser_inf zser_gz zser_fd) = DslZlib.Lz.
Proof. reflexivity. Qed.

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame ArmStmtSAU SAUSpInv ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitSAU ASpCloseSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_V_stmts SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
#[local] Abbreviation WZ z := (Z_to_bv 64 z).

 
Local Ltac last_at pc :=
  lazymatch goal with
  | |- ExecF.evtF _ _ _ (MS _ _ ?k _ _ _ _) => unify k (WZ pc)
  end.

Local Ltac last_seek pc :=
  do 40 first [last_at pc | progress rewrite USpTac.sx32_small by lia
              | let B := fresh "Br" in brF_f B | let B := fresh "Br" in brF_t B | zstep];
  last_at pc.

Local Ltac last_post P :=
  lazymatch goal with |- ExecF.evtF _ _ ?q _ => set (P := q) end.



Local Ltac last_unknown_seek fuel count :=
  tryif last_at SAU_DSL_VNOTE then idtac else
  lazymatch fuel with
  | O => fail 0 "V3 note: seek exhausted before call" count
  | S ?rest =>
      tryif first [progress rewrite USpTac.sx32_small by lia
                  | let B := fresh "Br" in brF_f B
                  | let B := fresh "Br" in brF_t B | zstep]
      then last_unknown_seek rest constr:(S count)
      else tryif last_at SAU_Vkit.SAU_K_TV1
           then fail 0 "V3 note: seek stuck at TV1" count
           else tryif last_at SAU_Vkit.SAU_K_NOTE_CALL
                then fail 0 "V3 note: seek stuck at Ncall" count
                else fail 0 "V3 note: seek stuck outside TV1 and Ncall" count
  end.



Local Ltac last_literal_pc :=
  lazymatch goal with
  | |- ExecF.evtF ?segs ?rng ?post (MS ?r ?fr ?pc ?fc ?rv ?m ?rom) =>
    let n := eval vm_compute in (bv_unsigned pc) in
    tryif StepF.is_closed_lits n then
      let resumed := constr:(ExecF.evtF segs rng post
                        (MS r fr (Z_to_bv 64 n) fc rv m rom)) in
      first [change resumed
            |cut resumed; [let H := fresh in intro H;
               exact (eq_rect (Z_to_bv 64 n)
                 (fun ip : word => ExecF.evtF segs rng post (MS r fr ip fc rv m rom))
                 H pc (MState.Z_to_bv_bv_unsigned pc)) | idtac]]
    else fail 0 "V3 return: PC is not closed"
  end.



Local Ltac last_prepare_note writes mn :=
  lazymatch writes with
  | @nil _ => idtac
  | _ :: _ =>
      lazymatch goal with
      | MU : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch ?w _ ?outm
        |- ExecF.evtF _ _ _ (MS _ _ _ _ None ?current _) =>
          first [constr_eq current mn | fail 1 "V3 u8: note memory differs from returned state"];
          first [constr_eq outm mn | fail 1 "V3 u8: locality is for different memory"];
          last_literal_pc;
          (tryif StepF.step then idtac else fail 0 "V3 u8 return: first literal-PC step");
          (tryif zsimp then idtac else fail 0 "V3 u8 return: first-step normalization")
      | _ => fail 0 "V3 u8: missing reader locality or returned machine state"
      end
  end.

 
Local Ltac last_note P fmt mn writes low :=
  last_prepare_note writes mn;
  (tryif constr_eq fmt constr:(AddrAUS.d_dsl____str__13)
   then last_unknown_seek constr:(40%nat) constr:(O)
   else last_seek SAU_DSL_VNOTE);
  (tryif apply ExecF.evtF_done then idtac else fail 0 "V3 note: terminal event");
  (tryif (unfold P; cbv beta iota) then idtac else fail 0 "V3 note: postcondition");
  let pack := ltac:(exists fmt, mn; do 16 eexists; exists writes, low;
                    split; [reflexivity|]) in
  (tryif first [exists (WZ SAU_Vkit.SAU_K_R_SHORT); pack
        |exists (WZ SAU_FAIL_TAIL); pack
        |exists (WZ SAU_Vkit.SAU_K_R_TDA); pack
        |exists (WZ SAU_Vkit.SAU_K_R_TCL); pack
        |eexists; pack]
   then idtac else fail 0 "V3 note: register, format pointer, or memory witness equality");
  split; [tryif solve [vm_compute; reflexivity] then idtac else fail 0 "V3 note: format predicate"|].

Local Ltac last_return_at cut :=
  lazymatch goal with
  | |- ExecF.evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
    let E := fresh "ReturnAt" in
    assert (E : pc = WZ cut) by
      (first [change (MState.ret_pc (WZ cut) = WZ cut); apply MState.ret_pc_even;
                vm_compute; first [split; congruence | reflexivity]
             | vm_compute; reflexivity]);
    rewrite E; clear E
  end.

Local Ltac last_finish :=
  apply ExecF.evtF_done; do 19 eexists; reflexivity.



Local Ltac last_compare_arith :=
  first [congruence | lia |
    repeat rewrite MState.unsigned_lit_wrap in *;
    Z.div_mod_to_equations; lia].

Local Ltac last_compare_exit dest :=
  last_literal_pc;
  do 8 first [last_at dest
             |progress rewrite USpTac.sx32_small by lia
             |let B := fresh "Br" in brF_t_by B ltac:(last_compare_arith)
             |let B := fresh "Br" in brF_f_by B ltac:(last_compare_arith)
             |zstep];
  last_at dest; last_finish.

Local Ltac last_back dest :=
  do 19 intro; cbv beta zeta;
  first [last_return_at SAU_Vkit.SAU_K_R_SHORT;
         apply SAU_Vkit.trSAU_Rshort; last_finish
        |last_return_at dest; last_finish
        |lazymatch goal with
         | E : ?want = VmCells.mv_last_rc ?c |- _ => try rewrite <- E
         | _ => idtac
         end;
         try match goal with E : ?v = V_A ?f |- _ => is_var v; subst v end;
         first [last_return_at SAU_Vkit.SAU_K_R_TDA;
                eapply SAU_Vkit.trSAU_Rtda; [lia|lia|];
                lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ (WZ (if ?a =? ?b then _ else _)) _ _ _ _) =>
                  destruct (Z.eqb_spec a b); first [last_finish | exfalso; last_compare_arith] end
               |last_return_at SAU_Vkit.SAU_K_R_TCL;
                eapply SAU_Vkit.trSAU_Rtcl; [lia|lia|];
                lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ (WZ (if ?a =? ?b then _ else _)) _ _ _ _) =>
                  destruct (Z.eqb_spec a b); first [last_finish | exfalso; last_compare_arith] end
               |last_compare_exit dest]].

Section LastWalk.
Context {rc : runConstT}.

Local Lemma v_last_walk_to_noteSAU :
  forall (F : actxA) K (SPE : Z) (RNG : ExecF.footprint) (c : VmCells.vmc)
         (payload : list byte) (m : word -> option byte) s sv
         (x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word)
         (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSAU F K SPE -> fpA F RNG -> sprivSAU F SPE s sv m -> slots_invSAU F K s ->
    SAU_Vkit.vop_ctxSAU F RNG c payload m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m (ac_lo F) (ac_sp F) -> frm0 fc -> 1 <= VmCells.mv_pc c ->
    let lr := lregsSAU F SPE in
    let atpc := fun R fr pc ctl mem' =>
      MState.MS R fr pc ctl None mem' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAUS) in
    let short := Z.eqb (VmCells.mv_pc c) (VmCells.mv_frame_end c) in
    let want := USpTac.zbyte_at payload (VmCells.mv_pc c) in
    let got := VmCells.mv_last_rc c in
    let unknown := Z.ltb DslState.DSL_NONE want in
    let ok := if short then false else if unknown then false else Z.eqb want got in
    let cn := if short then c else VmCells.set_pc c (VmCells.mv_pc c + 1) in
    let fmt := if short then Printf_fmts.FMT_expect_last_short
               else if unknown then Printf_fmts.FMT_expect_last_unknown
               else Printf_fmts.FMT_expect_last in
    let args := if short then [] else if unknown then [Printf_model.PA_u want]
                else [Printf_model.PA_u want; Printf_model.PA_i got;
                      Printf_model.PA_s (DslRunD.pass_fail ok)] in
    let dest := if ok then SAU_JOIN else SAU_FAIL_TAIL in
    ExecF.evtF psegsAUS RNG
      (fun ms => exists (ra : word) (A : Z) (mn : word -> option byte)
         (n5 n6 n7 n12 n13 n14 n15 n16 n17 n20 n22 n24 n28 n29 n30 n31 : word)
         (W : list (Z * Z)) (LOW : Z),
         ms = atpc (lr ra n5 n6 n7 (WZ (V_A F)) (WZ A) n12 n13 n14 n15 n16 n17
                       n20 n22 n24 n28 n29 n30 n31) FR (WZ SAU_DSL_VNOTE) fc mn /\
         SAU_VNoteSite.vnote_fmtSAU A fmt = true /\
         SAU_VNoteSite.vnote_argsSAU [n12;n13;n14;n15;n16;n17] args /\
         VmCells.VAT psegsAUS mn (V_A F) cn /\
         (if short then mn = m else True) /\
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m mn /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m mn /\
         ASpKitSAU.win_vs F LOW W /\ ac_lo F + 4096 <= LOW <= ac_sp F /\
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS mn /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS mn (ac_lo F) (ac_sp F) /\
         (forall (RNG' : ExecF.footprint) (fr' : bvmap 5 word) (fc' : bv 32)
            (mr : word -> option byte)
            (r5 r6 r7 r10 r11 r12 r13 r14 r15 r16 r17 r28 r29 r30 r31 : word),
            let rr := lr ra r5 r6 r7 r10 r11 r12 r13 r14 r15 r16 r17
                         n20 n22 n24 r28 r29 r30 r31 in
            ExecF.evtF psegsAUS RNG'
              (fun ms' => exists (a1 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17
                                  a20 a22 a24 a28 a29 a30 a31 : word),
                  ms' = atpc (lr a1 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17
                                 a20 a22 a24 a28 a29 a30 a31) fr' (WZ dest) fc' mr)
              (atpc rr fr' (MState.ret_pc ra) fc' mr)))
      (atpc (lr x1 x5 x6 x7 (WZ SAU_V_stmts.SAU_V_LAST) (WZ SAU_VOP_TABLE) (WZ 3)
                x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
            FR (WZ SAU_V_stmts.SAU_V_LAST) fc m).
Proof.
  intros F K SPE RNG c payload m s sv x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24
    x28 x29 x30 x31 FR fc SP FP PRIV SLOTS CTX STK FRM PC.
  close_ctxSAU F K SPE SP.
  destruct CTX as (VI & VB & ALN & VAT0 & WF & MI & VR & RO & LEN & CUR & FE & PSZ & PAM
                   & PR & PSR & APART & SAPART & VSZ0 & VSR & SVAP & SB & PP & PB & SR).
  pose proof FP as (_ & _ & IR & _).
  pose proof (wf_pc c WF) as RPC. pose proof (wf_frame_end c WF) as RFE.
  pose proof (wf_last_rc c WF) as RRC. unfold zu64 in RPC,RFE. unfold zi31 in RRC.
  assert (POS : 0 < V_A F) by (unfold V_A, SAU_V_OFF; lia).
  assert (PL : 0 < mv_prog_len c) by lia.
  assert (PRE : U_u8.u8_pre (V_A F) c payload).
  { unfold U_u8.u8_pre. repeat first [assumption | split]. }
  assert (PSH : shz psegsAUS m (mv_prog c) (mv_prog_len c)) by (apply shz0_shz; [lia|lia|exact PSZ]).
  pose proof VAT0 as RAW. vat_open RAW.
  cbv beta zeta. unfold lregsSAU. remember (V_A F) as V eqn:EV in *.
  set (want := USpTac.zbyte_at payload (mv_pc c)).
  pose proof (USpTac.zbyte_at_range payload (mv_pc c)) as WR. fold want in WR.
  unfold VSIZE in VB, VR. unfold SAU_V_stmts.SAU_V_LAST, SAU_VOP_TABLE.
  destruct (mv_pc c =? mv_frame_end c) eqn:SH.
  - apply Z.eqb_eq in SH. cbv beta iota. last_post Post.
    last_note Post constr:(AddrAUS.d_dsl____str__12) m (@nil (Z * Z)) (ac_sp F).
    split; [exact I|]. split; [exact VAT0|]. split; [reflexivity|].
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl|].
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl|].
    split; [constructor|]. split; [unfold ARM_STACK_A in ALS; lia|].
    split; [exact MI|]. split; [exact STK|]. last_back SAU_FAIL_TAIL.
  - apply Z.eqb_neq in SH. cbv beta iota. last_post Initial.
    last_seek dsl_u8_specA_r2.A_DSL_U8F.
    eapply ExecF.evtF_cut.
    + eapply (dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (ac_sp F) V c payload (ac_lo F) m FR fc);
        first [assumption | change VSIZE with SAU_V_SIZE; assumption | lia
              | unfold ARM_STACK_A in ALS; lia
              | right; change VSIZE with SAU_V_SIZE; unfold ARM_STACK_A in ALS; lia].
    + intros ms' (y1 & y11 & y12 & y13 & y14 & y15 & mn & -> & MU & WM & MI' & VAT' & RO' & ST' & _).
      assert (READ : (mv_pc c <? mv_frame_end c) = true) by (apply Z.ltb_lt; lia).
      unfold U_u8.u8_val. rewrite READ. fold want.
      unfold U_u8.u8_pc in VAT'. rewrite READ in VAT'.
      pose proof VAT' as RAW'. vat_open RAW'.
      lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ ?pc _ _ _ _) =>
        let norm := eval vm_compute in pc in change pc with norm end.
      assert (WIN : ASpKitSAU.win_vs F (ac_sp F - 16)
        [(V + 16, V + 24); (ac_sp F - 16, ac_sp F)]).
      { unfold ASpKitSAU.win_vs. rewrite <- EV. constructor; [left; cbn; unfold SAU_V_SIZE; lia|].
        constructor; [right; cbn; lia|constructor]. }
      assert (LOW : ac_lo F + 4096 <= ac_sp F - 16 <= ac_sp F) by (unfold ARM_STACK_A in ALS; lia).
      unfold Initial. unfold DslState.DSL_NONE.
      destruct (3 <? want) eqn:UNK.
      * apply Z.ltb_lt in UNK. cbv beta iota. last_post Post.
        last_note Post constr:(AddrAUS.d_dsl____str__13) mn
          ([(V + 16, V + 24); (ac_sp F - 16, ac_sp F)]) (ac_sp F - 16).
        split.
        { cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU].
          split; [split; [lia | rewrite unsigned_lit by lia; apply Z.mod_small; lia]|exact I]. }
        split; [exact VAT'|]. split; [exact I|]. split; [exact MU|]. split; [exact WM|].
        split; [exact WIN|]. split; [exact LOW|]. split; [exact MI'|]. split; [exact ST'|].
        last_back SAU_FAIL_TAIL.
      * apply Z.ltb_ge in UNK. destruct (want =? mv_last_rc c) eqn:CMP;
          [apply Z.eqb_eq in CMP | apply Z.eqb_neq in CMP]; cbv beta iota;
          last_post Post;
          last_note Post constr:(AddrAUS.d_dsl____str__14) mn
            ([(V + 16, V + 24); (ac_sp F - 16, ac_sp F)]) (ac_sp F - 16);
          split.
        1,3: cbn [SAU_VNoteSite.vnote_argsSAU SAU_VNoteSite.vnote_argSAU DslRunD.pass_fail];
          split; [split; [lia | rewrite unsigned_lit by lia; apply Z.mod_small; lia]|];
          split; [split; [lia | rewrite unsigned_lit by lia; reflexivity]|];
          split; [vm_compute; reflexivity | exact I].
        all: split; [exact VAT'|]; split; [exact I|]; split; [exact MU|]; split; [exact WM|];
             split; [exact WIN|]; split; [exact LOW|]; split; [exact MI'|]; split; [exact ST'|].
        -- last_back SAU_JOIN.
        -- last_back SAU_FAIL_TAIL.
Qed.
Print Assumptions v_last_walk_to_noteSAU.
End LastWalk.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import Strings.String ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_fmts Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA ASpPresSAU ArmReadLemA A_minvA ASpKitSAU ASpKitFSAU ASpCloseSAU ASpKitSSAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ASpKitTDSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_VNoteSite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs SAU_VOP_run_ctx SAU_VOP_checks SAU_VOP_note_budget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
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
Section LastProof.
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

  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).

  #[local] Abbreviation PRES F SPE := (presFA AI F (winFSAU F SPE)).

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

Theorem V_last_proofSAU :
  V_check_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz
    zser_def zser_inf zser_gz zser_fd librep hp AI 3.
Proof.
  unfold V_check_stmtSAU.
  intros F K SPE RNG d st m s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
    x20 x22 x24 x28 x29 x30 x31 FR fc SP FP (c & MCc) SPR SINV DC DI ROOM FRM PC SUB X10 X11 X12.
  subst x10 x11 x12. change (SAU_V_ENTRY 3) with SAU_V_LAST.
  destruct ROOM as (NF & OB & NCHK).
  pose proof MCc as MC0. apply MemInvAc_iff in MC0. destruct MC0 as (LA0 & LBL0 & errv0 & MO0).
  pose proof MO0 as (_ & _ & WF0 & _). pose proof (vw_cur _ WF0) as (_ & PCFE & FEPROG).
  pose proof MO0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST0 & _).
  destruct (SAU_Vkit.vop_ctx_ofSAU librep hp AI F K SPE RNG d st m c SP FP MCc ltac:(lia)) as (CTX & REL0 & WFentry).
  pose proof REL0 as (_ & _ & EPC & _ & EFE & _).
  pose proof REL0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ERC & _).
  close_ctxSAU F K SPE SP.
  pose proof (v_last_walk_to_noteSAU F K SPE RNG c _ m s sv
    x1 x5 x6 x7 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 FR fc
    SP FP SPR SINV CTX ST0 FRM ltac:(lia)) as WALK.
  cbv beta zeta in WALK. rewrite EPC, EFE, ERC in WALK.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.zbyte_at_to_bytesSA in WALK by (first [exact (vw_prog _ WFentry)|lia]).
  set (want := znth (d_prog d) (d_pc d)) in *.
  set (got := d_last_rc d) in *.
  set (short := d_pc d =? d_fe d) in WALK.
  set (unknown := DslState.DSL_NONE <? want) in WALK.
  set (ok := if short then false else if unknown then false else (want =? got)) in WALK.
  set (dn := if short then d else sd_pc d (d_pc d + 1)).
  set (fmt := if short then PFm.FMT_expect_last_short else if unknown then PFm.FMT_expect_last_unknown else PFm.FMT_expect_last) in WALK.
  set (args := if short then [] else if unknown then [PLm.PA_u want] else [PLm.PA_u want; PLm.PA_i got; PLm.PA_s (DslRunD.pass_fail ok)]) in WALK.
  set (line := if short then DslBytes.s "expect last short FAIL"%string ++ [10]
               else if unknown then DslBytes.s "expect last want="%string ++ DslBytes.udecZ want ++ DslBytes.s " unknown FAIL"%string ++ [10]
               else DslBytes.s "expect last want="%string ++ DslBytes.udecZ want ++ DslBytes.s " got="%string ++ DslBytes.sdecZ got ++ DslBytes.s " "%string ++ DslRunD.pass_fail ok ++ [10]).
  assert (WR : 0 <= want < 256).
  { subst want. rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.zbyte_at_to_bytesSA by (first [exact (vw_prog _ WFentry)|lia]). apply USpTac.zbyte_at_range. }
  pose proof (vw_last_rc _ WFentry) as GR. fold got in GR.
  assert (TEST : (d_fe d <=? d_pc d) = short).
  { unfold short. destruct (Z.leb_spec (d_fe d) (d_pc d)); symmetry;
      [apply Z.eqb_eq|apply Z.eqb_neq]; lia. }
  assert (MODEL : vop_checkD psa_so set_so_psa TGT 3 d st =
    DslMonad.bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line)
      (fun _ => DslMonad.retD ok) dn st).
  { refine (eq_trans (v_last_check_evalSAU TGT d st) _).
    cbv beta zeta. rewrite !v_last_target_limitsSAU, TEST.
    fold want. change (d_last_rc (sd_pc d (d_pc d + 1))) with got.
    fold unknown. unfold dn, line, ok. destruct short, unknown; reflexivity. }
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut; [exact WALK|].
  intros ms (ra & A & mn & n5 & n6 & n7 & n12 & n13 & n14 & n15 & n16 & n17
     & n20 & n22 & n24 & n28 & n29 & n30 & n31 & W & LOW & -> & FMT & ARGS & VATn & NOM & MU & WM & WV & HLow & MIn & STn & BACK).
  apply ExecF.evtF_done.
  assert (ENTER : MemInvA librep hp AI F RNG dn st mn /\ sprivSAU F SPE s sv mn /\ PRES F SPE m mn).
  { unfold dn. destruct short eqn:E; rewrite ?E in VATn,NOM; cbv iota in VATn,NOM.
    - subst mn. split; [exists c; exact MCc|]. split; [exact SPR|apply presFA_refl].
    - assert (NE : d_pc d <> d_fe d) by (apply Z.eqb_neq; exact E).
      destruct (SAU_Vkit.minv_advanceSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG d st m mn s sv c
        (d_pc d + 1) W LOW SP SPR DC MCc ltac:(lia) VATn MU WM WV (proj1 HLow) (proj2 HLow) MIn STn)
        as (INn & SPRn & PRn & _). auto. }
  destruct ENTER as ((cn & MCn) & SPRn & PRn).
  pose proof MCn as HCn. apply MemInvAc_iff in HCn. destruct HCn as (LAn & LBLn & errn & MOn).
  pose proof MOn as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZn & SWn & _).
  assert (OBn : d_out_bytes dn + 239 < 2^63) by (unfold dn; destruct short; dvcbnA; lia).
  assert (NFn : d_n_fail dn + 2 < 2^63) by (unfold dn; destruct short; dvcbnA; lia).
  assert (REND : PLNm.renders fmt args line).
  { unfold line,fmt,args,ok. destruct short; [apply PLNm.line_expect_last_short|].
    destruct unknown; [apply PLNm.line_expect_last_unknown; lia|]. unfold DslRunD.pass_fail.
    apply PLNm.line_expect_last; lia. }
  assert (NOFP : PLm.fp_calls (List.length fmt) fmt args = []).
  { unfold fmt,args,ok. destruct short,unknown; vm_compute; reflexivity. }
  assert (UL : forall v, (length (DslBytes.udecZ v) <= 24)%nat).
  { assert (UA : forall f v, (length (DslBytes.udigits_aux v f) <= f)%nat).
    { induction f as [|f IH]; intros v; cbn [DslBytes.udigits_aux length]; [lia|].
      destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia. }
    intro v. unfold DslBytes.udecZ, DslBytes.dec_fuel. destruct (v =? 0); [cbn;lia|apply UA]. }
  assert (SL : (length (DslBytes.sdecZ got) <= 25)%nat).
  { unfold DslBytes.sdecZ. destruct (got <? 0); cbn [length]; [pose proof (UL (-got))|pose proof (UL got)]; lia. }
  assert (LBOUND : 1 <= zlength line <= 239).
  { pose proof (UL want). unfold line, zlength, DslRunD.pass_fail.
    destruct short, unknown, ok; rewrite !length_app; cbn [length DslBytes.s]; lia. }
  assert (BYTES : KFm.bytes_ok line).
  { unfold line, DslRunD.pass_fail. destruct short,unknown,ok;
    repeat first [apply KFm.bytes_ok_app | apply KFm.bytes_ok_s | apply KFm.bytes_ok_udecZ | apply KFm.bytes_ok_sdecZ
                  | apply KFm.bytes_ok_cons; [lia|] | apply KFm.bytes_ok_nil]. }
  set (Qfinal := vpostSAU librep hp AI F SPE RNG s sv m).
  set (Qmid := fun (r : bool * DS) (s' : PStateA) (R' : footprint) (ms' : machine_state) =>
      implMDA R' ((if fst r then DslPrimD.ret tt else chk_fail) (snd r)) s' Qfinal ms').
  eapply (ASpKitTDSAU.implMDA_bindDA RNG _ _ d st Qmid).
  2:{ intros a d' st' R' ms' H. exact H. }
  lazymatch goal with |- implMDA _ _ _ _ ?msn =>
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA at 1; rewrite MODEL;
    change (implMDA RNG (DslMonad.bindD (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line)
                         (fun _ => DslMonad.retD ok) dn) st Qmid msn) end.
  eapply ASpKitTDSAU.implMDA_bindDA.
  { eapply (HVNOTE (run_ctxSAU F) RNG dn st mn cn fmt line args A (ac_sp F) []).
    - exact (run_ctx_siteSAU F K SPE SP).
    - exact (fpA_runSAU F K SPE RNG SP FP).
    - exact (minvc_to_runSAU librep hp AI F K SPE s sv RNG dn st mn cn SP SPRn MCn).
    - exact SMF0.
    - destruct SMF3 as (p1 & p2 & R1 & _ & _ & N1 & _). exists p1. split; assumption.
    - cbn [run_ctxSAU ac_sp]; lia.
    - cbn [run_ctxSAU ac_sp]. unfold zlength. cbn [length]. lia.
    - pose proof (proj2 (spctx_s1SAU F K SPE SP)) as A32. clear - A32. Z.div_mod_to_equations; lia.
    - cbn [u64s]. split; [clear - ALS ALO; pose proof (@ATOP_lo _); unfold ARM_STACK_A in *; lia|].
      split; [cbn [length Z.of_nat]; clear - AAB AB47; lia|]. intros i Hi; cbn in Hi; clear - Hi; lia.
    - exact FMT.
    - exact ARGS.
    - exact REND.
    - exact NOFP.
    - exact LBOUND.
    - exact BYTES.
    - exact OBn.
    - exact FRM. }
  cbv beta. intros [] d3 st3 RNG3 ms3 (FK & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR3 & fc3 & m3
    & EMS & FRM3 & ED & MI3 & PR3 & MU3 & WM3 & KEEP3).
  cbn [snd] in ED, MI3. subst ms3.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. apply ExecF.evtF_done. unfold Qmid. cbn [fst snd].
  pose proof (minvc_from_runSAU librep hp AI F K SPE RNG3 d3 st3 mn m3 _ (ac_sp F) SP ltac:(lia)
               STn SZn SWn MU3 WM3 MI3) as MC3.
  pose proof (presFA_from_runSAU AI F K SPE mn m3 (ac_sp F) SP ltac:(lia) PR3 MU3 WM3 KEEP3) as PV3.
  pose proof (sprivSAU_presFA AI F K SPE (winVA F) s sv mn m3 SP SPRn PV3 (win_privSAU_winVA F K SPE SP)) as SPR3.
  assert (PR03 : PRES F SPE m m3).
  { eapply presFA_trans; [exact PRn|]. eapply presFA_weaken; [exact PV3|].
    intros a Ha. apply winVA_winFSAU. exact Ha. }
  specialize (BACK RNG3 FR3 fc3 m3 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut; [exact BACK|].
  intros ms (j1 & j5 & j6 & j7 & j10 & j11 & j12 & j13 & j14 & j15 & j16 & j17 & j20 & j22 & j24 & j28 & j29 & j30 & j31 & ->).
  apply ExecF.evtF_done. unfold Qfinal. destruct ok.
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. apply ExecF.evtF_done. split; [exact FK|].
    exists j1,j5,j6,j7,j10,j11,j12,j13,j14,j15,j16,j17,j20,j22,j24,j28,j29,j30,j31,FR3,fc3,m3.
    split; [reflexivity|]. split; [exact FRM3|]. split; [eexists; exact MC3|]. split; assumption.
  - assert (NF3 : d_n_fail d3 + 2 < 2^63).
    { clear - ED NFn. rewrite ED. unfold SAU_VNoteSite.vnote_dSAU. cbv zeta.
      destruct (d_terse dn); [exact NFn|].
      lazymatch goal with |- context [if ?budget_test then _ else _] =>
        destruct budget_test; exact NFn end. }
    assert (FPR : fpA F RNG3).
    { eapply (fpA_fpk_minv AI librep hp); [exact AOK | eexists; exact MC3 | exact FK | exact FP]. }
    assert (INV3 : MemInvA librep hp AI F RNG3 d3 st3 m3) by (eexists; exact MC3).
    destruct INV3 as (c3 & Hc3). apply MemInvAc_iff in Hc3. destruct Hc3 as (LA & LBL & errv & MO).
    pose proof (minv_wfcA librep hp AI _ _ _ _ _ c3 LA LBL errv AOK MO) as WFC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & CNT & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC
                       & SZ & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB).
    pose proof FPR as (_ & _ & _ & _ & _ & FP6 & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E19 & _).
    pose proof (vw_n_fail _ WF) as RFAIL.
    unfold chk_fail, DslPrimD.modify, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.modifyD.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
    eapply (VOP_failed_joinSAU RNG3 _ (ac_sp F) (ac_gp F) SPE (V_A F) (ac_fr F) c3 m3 FR3 fc3);
      [exact VIM | unfold VSIZE, SAU_V_SIZE in *; lia | rewrite E19; lia | exact V | exact WFC | exact MEMI | exact FP6 | ].
    intros m4 y10 V4 MU4 WM4 MI4. apply ExecF.evtF_done.
    set (d4 := sd_failed (sd_n_fail d3 (d_n_fail d3 + 1)) true).
    assert (REL4 : vm_rel hp (ac_pay F) (ac_cfg F) d4 (vop_failSAU c3)) by
        (clear - REL; subst d4; unfold vop_failSAU; vm_rel_fromA REL).
    assert (WF4 : vm_wf d4).
    { assert (C4 : 0 <= d_n_fail d3 + 1 < 2^63) by lia.
      clear - WF C4. subst d4. destruct WF; constructor; dvcbnA; try assumption; lia. }
    assert (WVS : win_vs F (ac_sp F - 16) [(V_A F + 128, V_A F + 140)]).
    { constructor; [left; cbn; unfold SAU_V_SIZE; lia | constructor]. }
    assert (CL : MemInvA librep hp AI F RNG3 d4 st3 m4 /\ sprivSAU F SPE s sv m4 /\ presFA AI F (winFSAU F SPE) m3 m4).
    { eapply (frag_closeSAU librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F K SPE RNG3 d3 d4 st3 m3 m4
                s sv _ _ LA LBL errv _ (ac_sp F - 16) SP MO SPR3 MU4 WM4 MI4).
      - eapply stk_munchA; [exact STK | exact MU4 | exact WM4 | cbn; unfold SAU_V_SIZE in VLO; split; [lia | exact I]].
      - exact WVS.
      - unfold ARM_STACK_A in ALS; lia.
      - lia.
      - exact V4.
      - exact REL4.
      - exact WF4.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - exact GZB. }
    destruct CL as (CL1 & CL2 & CL3).
    split; [exact FK|]. exists j1,j5,j6,j7,y10,j11,j12,j13,j14,j15,j16,j17,j20,j22,j24,j28,j29,j30,j31,FR3,fc3,m4.
    split; [reflexivity|]. split; [exact FRM3|]. split; [exact CL1|]. split; [exact CL2|].
    eapply presFA_trans; [exact PR03|exact CL3].
Qed.
End LastProof.
Print Assumptions V_last_proofSAU.
