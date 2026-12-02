(*                          (           ,    ,    ):                          = the UBSan (DU) twin of       's                          (        ): hput_siteL_gen proves                                                (        ) for any librep / hp. DU changes: the         vocabulary (V = SPF + 504, V end SPF + 1152, pactx_ok with 6 conjuncts, the three-piece constant band of DU PA_minv.pconsts_transport); the machine part is the 11-15 DU walk                       (dsl_hput_seg / dsl_hput_tail, return dsl_hput+0x40 = U_HPUT_RET; the UBSan dsl_hput keeps kind in s2 and V in s3). *)
(*                          (           ,    ):                          (NEW, no 11-15 twin of this name; its route is the
   11-15 w2 D17b/DP/Sp/A_hputLP.v hput_siteL). THE GENERIC dsl_hput SITE: [hput_siteL_gen] proves                                             librep hp
   for ANY librep / hp, from three laws of the library representation (the arm_machP field shapes lr_frame, lr_hp_none,
   lr_hp_some; P_C_COMPOSE discharges them from the record) and, per call, the pending view's [pend_laws].
   Route: the 11-15 proof of hput_siteL (A_hputLP.v l.318-825), step for step, with the r2 frame (V = SPF + 520, V end
   SPF + 1168) and the 11-15 librepPend / librepPx / x-form-kill reasoning replaced by the pend_laws fields: the victim's
   destructor runs through [pl_kill_def] / [pl_kill_inf] (kill_stmtP over P at the caller's context F), the pending stream is
   filed by [pl_clear] / [pl_file], P is framed by [pl_frame] / [pl_vm] (minvKc_reframeA), the filed librep by LR_FRAME
   (minvc_reframe_h). The machine part is unchanged: Tr2/Sp/H_hputP.dsl_hput_seg / dsl_hput_tail (r2 dsl_hput = the 11-15 code).
   The instance P := the r2 librepPend over Tr2/LibRepP (pend_laws at librepP) is D17b/DP/Tr2/Sp/A_hputLP.v (the 11-15
   module's r2 twin, same names). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_sites PA_model P_aflag U_hclear H_hput A_sitesHP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD SpinePure LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import PendRep_r2.   (* LAST: pend_laws, hput_siteL_stmt_r2 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* RULING      the 11-15 pure lemma P_fr_td.v l.233 (also PA_hput.v l.273), local until       's Tr2/Sp/P_fr_td is built *)
Local Lemma Z_nat_N : forall i, 0 <= i -> N.to_nat (Z.to_N i) = Z.to_nat i.
Proof. intros i Hi. apply Nat2Z.inj. rewrite N_nat_Z, Z2N.id, Z2Nat.id by lia. reflexivity. Qed.

Section HputGen.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the laws of the library representation the site needs (arm_machP field shapes) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.

  Theorem hput_siteL_gen : hput_siteL_stmt_r2 librep hp.
  Proof.
    unfold hput_siteL_stmt_r2. intros P F d st m c kind o pv n nb sp frame
      x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc.
    intros PL AOK MI DINV FRM FSZ SP16 SPLO KO NR RA2 FRM0.
    destruct PL as [PV PLF PLVM PLK PLC PLKD PLKI PLFILE].
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LRP & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, KILL_STACK_P, P_V_OFF, P_DSL_HPUT_r2 in *. unfold wz in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof (rw_cells_bound _ _ _ _ FRM) as FB0.
    destruct (stk_split _ _ _ sp _ ST ltac:(lia)) as [STlo SThi].
    pose proof PAY as PAY0.
    (* the model: slot *)
    unfold DslPrimD.dsl_hput. change (DSL_HANDLES DslZlib.Lz) with 16%N.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 16) (choiceD 16)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB & REL1 & WF1 & K1).
    destruct (u8D d) as [b d1] eqn:EU. cbn [fst snd] in UB, REL1, WF1, K1.
    unfold choiceD. rewrite EU. cbn [fst snd N.eqb].
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- UB in BR.
    set (slotZ := b mod 16). pose proof (Z.mod_pos_bound b 16 ltac:(lia)) as SLR. fold slotZ in SLR.
    replace (Z.to_N b mod 16)%N with (Z.to_N slotZ) by (subst slotZ; rewrite Z2N.inj_mod by lia; reflexivity).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    (* the pending view at the choice byte's D-state *)
    assert (LR1 : P m d1 (pws c) LA LBL) by (eapply PLVM; [exact LRP| exact KH| exact KT| exact KB| exact KA]).
    (* the slot's current entry *)
    destruct (slot_factsA P hp PLK F d c m (pws c) LA LBL slotZ REL WF LRP ltac:(lia))
      as (kd & p0 & n0 & NTH & EKD & HPP & P0R & EN0 & KD & KI & K0 & KDR & KRW & KZB & EP0).
    set (e0 := nthN (Z.to_N slotZ) (d_h d) h_empty) in *.
    assert (Ee0 : nth (Z.to_nat slotZ) (d_h d) h_empty = e0) by (subst e0; rewrite nthN_nth, Z_nat_N by lia; reflexivity).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS0 & _).
    pose proof (hs_rel_length _ _ _ HS0) as HSL. pose proof (vw_h_len _ WF) as DHL.
    assert (HL16 : length (mv_h c) = 16%nat) by (rewrite <- HSL; exact DHL).
    assert (DINV1 : dinv d1).
    { rewrite <- (f_equal snd EU : snd (u8D d) = d1). eapply prstep_dinv; [apply u8D_prstep| destruct (vw_cur _ WF) as (_ & X & _); exact X| exact DINV]. }
    assert (SL16 : (Z.to_N slotZ < 16)%N) by (change 16%N with (Z.to_N 16); apply Z2N.inj_lt; lia).
    assert (DHL1 : (N.to_nat (Z.to_N slotZ) < length (d_h d1))%nat) by (rewrite KH, DHL, Z_nat_N by lia; lia).
    set (enew := hput_e_r2 kind o n).
    (* the hclear step *)
    apply implMD_bind_cps. unfold DslPrimD.dsl_hclear, DslPrimD.handle_at. apply implMD_pure_bind. cbn [fst snd]. rewrite KH. fold e0. rewrite <- EKD.
    (* the machine: dsl_hput's segment *)
    apply implM_prefix'.
    rewrite <- E1 in PAY.
    (* DU: the 11-15 DU walk's Section hypotheses are PRE HK Hp Hn LO SEPV SEPP (zu64 p / n; sp <= vA) *)
    eapply dsl_hput_seg with (lo := ac_lo F) (k0 := kd) (p0 := p0) (n0 := n0) (payload := to_bytes (d_prog d)).
    all: try first [exact PRE| exact V| exact PAY| exact MEMI| exact STlo| (unfold hput_slot; rewrite <- UB; exact NTH)| exact x14].
    all: try (lazymatch goal with
              | |- forall _, _ => fail
              | |- 0 <= ?k < 2^31 => first [lia| destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF; lia]
              | |- zu64 _ => unfold zu64; lia
              | |- mv_prog _ + mv_prog_len _ <= _ => rewrite E1, E2; unfold zlength in *; lia
              | |- _ => lia end).
    - (* ===== no destructor: slot empty, or a byte object ===== *)
      intros NK3 NK4 m' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 V' PB' MI' ST' MU WM. apply evt_done.
      unfold hput_vmc, hput_v1, hput_slot in V', MU. rewrite <- UB in V', MU. fold slotZ in V', MU.
      set (c' := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (hput_list (mv_h c) (Z.to_nat slotZ) (kind, pv, n))) in *.
      assert (PWS' : pws c' = set_nthN (Z.to_N slotZ) (pws c) pv).
      { subst c'. rewrite pws_set_h, hput_list_set_nth, map_set_nth, set_nthN_set_nth, Z_nat_N by (rewrite ?HL16; lia). reflexivity. }
      assert (FRM' : rw_cells psegs m' sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; lia]).
      assert (STF : stk psegs m' (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m' (ac_lo F) sp frame ST' FRM' ltac:(lia)) as X. rewrite FSZ in X. exact X. }
      assert (WB : wbelow [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 192 + 24 * slotZ, ac_sp F + 504 + 192 + 24 * slotZ + 24); (sp - 48, sp)] (ac_lo F) (ac_sp F + 1152))
        by (clear - SLR FSZ SPLO ALO; unfold wbelow; repeat constructor; cbn; lia).
      set (d' := sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) enew)).
      assert (DINV' : dinv d').
      { subst d'. apply dinv_set_h; [exact DINV1| | | |]; rewrite ?set_nthN_set_nth.
        - rewrite length_set_nth, KH. exact DHL.
        - apply Forall_set_nth; [rewrite KH; exact (vw_h _ WF)|]. subst enew. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF; lia.
        - apply Forall_set_nth; [rewrite KH; exact (di_h0 _ DINV)|]. subst enew. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF; intros; lia.
        - apply Forall_set_nth; [rewrite KH; exact (di_bytes _ DINV)|]. subst enew. intros bs' [Eb|Eb]; cbn in Eb;
            destruct KO as [[_ (z' & ds' & ->)]|[_ (z' & s' & ->)]]; discriminate Eb. }
      assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d' c').
      { subst d' c'. pose proof REL1 as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite hput_list_set_nth, set_nthN_set_nth, Z_nat_N, KH by (rewrite ?HL16; lia).
        apply hs_rel_put; [rewrite <- KH; assumption| rewrite HL16; lia|]. subst enew. unfold h_rel, hput_e_r2. cbn. repeat split; try lia.
        apply LR_HP_SOME. exact PV. }
      assert (WF' : vm_wf d') by exact (di_wf _ DINV').
      (* the filed representation, at the old memory: the pending stream into the (cleared) slot *)
      assert (LRF : librep m d' (pws c') LA LBL).
      { rewrite PWS'. subst d'.
        destruct (Z.eq_dec kd 0) as [KZ|KNZ].
        - (* empty slot: file directly *)
          assert (E0 : nthN (Z.to_N slotZ) (d_h d1) h_empty = h_empty).
          { rewrite KH. fold e0. pose proof (proj1 (Forall_forall _ _) (di_h0 _ DINV) e0) as X. apply X; [| rewrite <- EKD; exact KZ].
            rewrite <- Ee0. apply nth_In. rewrite DHL. lia. }
          exact (PLFILE m d1 (pws c) LA LBL (Z.to_N slotZ) LR1 SL16 E0).
        - (* a byte object: clear, then file *)
          assert (NLP : lib_payload (h_p (nthN (Z.to_N slotZ) (d_h d1) h_empty)) = false).
          { rewrite KH. fold e0. destruct (h_p e0) as [[bs'|bs'|z ds|z st0]|] eqn:EPe; try reflexivity; exfalso.
            - apply NK3. apply (proj2 KD). exists z, ds. reflexivity.
            - apply NK4. apply (proj2 KI). exists z, st0. reflexivity. }
          pose proof (PLC m d1 (pws c) LA LBL (Z.to_N slotZ) LR1 NLP) as LR2.
          assert (E0 : nthN (Z.to_N slotZ) (d_h (hclr (Z.to_N slotZ) d1)) h_empty = h_empty).
          { unfold hclr. rewrite d_h_sd_h. apply nthN_set_nthN_same. exact DHL1. }
          pose proof (PLFILE m (hclr (Z.to_N slotZ) d1) (set_nthN (Z.to_N slotZ) (pws c) 0) LA LBL (Z.to_N slotZ) LR2 SL16 E0) as LF.
          unfold hclr in LF. rewrite d_h_sd_h, sd_h_sd_h, !set_nthN_twice in LF. exact LF. }
      assert (MC' : MemInvPc librep hp F d' st m' c').
      { eapply (minvc_reframe_h librep hp LR_FRAME F d d' st m m' _ c c' LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LRF| exact ALLOCINJ| exact SO| exact PAY0| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact WB| exact MI'| exact STF| exact V'| exact REL'| exact WF'].
        all: try (eapply pconsts_transport; [exact BAND| exact MU| exact WM| clear - SLR FSZ; unfold P_BANDC_OFF; cbn; repeat split; lia| clear - SLR FSZ; unfold P_BAND_OFF; cbn; repeat split; lia| clear - SLR FSZ; unfold P_BANDB_OFF; cbn; repeat split; lia]).
        all: subst d' c'; vmcbn; dvcbn; try reflexivity; try assumption. }
      (* the remaining model steps: (kill of a byte object = ret) the slot store, ret slot *)
      assert (TAIL : forall dm : DS, dm = d1 \/ dm = hclr (Z.to_N slotZ) d1 ->
        implM psegs ((OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.modify (fun d0 : DS => sd_h d0 (set_nthN (Z.to_N slotZ) (d_h d0) {| h_kind := kind; h_p := Some o; h_n := n |})) ;;; OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.ret (Z.to_N slotZ)) dm) st
          (hputL_post_r2 librep hp F d m sp frame kind o pv n x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
          (MS (mkR y1 (Z_to_bv 64 sp) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              FR (ret_pc x1) fc None m' (seg_rom psegs))).
      { intros dm Hdm. apply implMD_modify_bind. apply implMD_ret. apply evt_done.
        unfold hputL_post_r2. change (u8D_r2 d) with (u8D d).
        exists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, FR, fc, m', (hclr (Z.to_N slotZ) d1), c'.
        assert (ED : sd_h dm (set_nthN (Z.to_N slotZ) (d_h dm) {| h_kind := kind; h_p := Some o; h_n := n |}) = d').
        { subst d' enew. unfold hput_e_r2. destruct Hdm as [-> | ->]; [reflexivity|]. unfold hclr. rewrite d_h_sd_h, sd_h_sd_h, set_nthN_twice. reflexivity. }
        rewrite ED.
        split; [reflexivity|]. split; [exact FRM0|]. split; [exact MC'|]. split; [exact FRM'|].
        split. { eapply (presP_arm F st LA LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
                 apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_stk; [lia| lia|]. apply wpres_nil. }
        split; [rewrite EU; reflexivity|].
        split; [rewrite EU; cbn [snd]; apply kill_frame_refl|].
        split; [apply dinv_clear_slot; exact DINV1|].
        split; [subst d' enew; unfold hclr, hput_e_r2; rewrite d_h_sd_h, sd_h_sd_h, set_nthN_twice; reflexivity|].
        split; [exact DINV'|]. split; [exact SL16|].
        rewrite PWS'. apply nthN_set_nthN_same. rewrite Z_nat_N by lia. unfold pws. rewrite length_map, HL16. lia. }
      destruct (Z.eq_dec kd 0) as [KZ|KNZ].
      + rewrite (proj2 (Z.eqb_eq _ _) KZ). apply implMD_ret. apply evt_done. cbn [fst snd]. apply TAIL. left. reflexivity.
      + rewrite (proj2 (Z.eqb_neq _ _) KNZ). apply implMD_modify_bind.
        assert (KRET : forall st0, (z_killD zkillD_defP zkillD_infP kd (h_p e0) (h_n e0) : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslMonad.MD PState bptr DslZlib.zt DslZlib.zobj unit) (hclr (Z.to_N slotZ) d1) st0
                                  = mret (tt, hclr (Z.to_N slotZ) d1) st0).
        { intros st0. unfold z_killD. destruct (h_p e0) as [[bs'|bs'|z ds|z st1]|] eqn:EPe; try reflexivity; exfalso.
          - apply NK3. apply (proj2 KD). exists z, ds. reflexivity.
          - apply NK4. apply (proj2 KI). exists z, st1. reflexivity. }
        unfold hclr in KRET |- *.
        eapply (implMD_run _ (fun dd => (tt, dd))); [intros st0; apply KRET|]. apply evt_done. cbn [fst snd]. apply TAIL. right. reflexivity.
    - (* ===== the victim is a deflate stream: deflateEnd, P's own destructor law ===== *)
      intros EK m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 V' PB' MI' ST' FRh MU WM. apply evt_done.
      unfold hput_v1, hput_slot in V', MU, FRh |- *. rewrite <- UB in V', MU |- *. fold slotZ in V', MU |- *.
      set (cK := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (hclear_list (mv_h c) (Z.to_nat slotZ))) in *.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(unfold K_DEF in EK; lia)). apply implMD_modify_bind.
      destruct (proj1 KD EK) as (z & ds & EP).
      change (sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) h_empty)) with (hclr (Z.to_N slotZ) d1).
      unfold z_killD. rewrite EP.
      assert (FRM' : rw_cells psegs m' sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; lia]).
      assert (STF : stk psegs m' (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m' (ac_lo F) (sp + -48) _ ST' FRh ltac:(lia)) as X. cbn [cells_size csize Nat.add] in X.
        replace (sp + -48 + Z.of_nat 48) with sp in X by lia.
        pose proof (stk_release psegs m' (ac_lo F) sp frame X FRM' ltac:(lia)) as Y. rewrite FSZ in Y. exact Y. }
      assert (WB : wbelow [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 192 + 24 * slotZ, ac_sp F + 504 + 192 + 24 * slotZ + 24); (sp - 48, sp)] (ac_lo F) (ac_sp F + 1152))
        by (clear - SLR FSZ SPLO ALO; unfold wbelow; repeat constructor; cbn; lia).
      assert (RELK1 : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slotZ) d1) cK).
      { subst cK. unfold hclr. pose proof REL1 as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite set_nthN_set_nth, Z_nat_N by lia. apply (hs_rel_clearA hp LR_HP_NONE); [assumption| rewrite HL16; lia]. }
      assert (PWSK : set_nthN (Z.to_N slotZ) (pws cK) p0 = pws c).
      { subst cK. rewrite pws_set_h. rewrite <- (pws_set_h c). apply (pws_hclear_restore c slotZ kd p0 n0 NTH). lia. }
      assert (MKc : MemInvPKc P hp F (Z.to_N slotZ) p0 d1 st m' cK LA LBL).
      { eapply (minvKc_reframeA P hp PLF PLVM F d d1 (Z.to_N slotZ) p0 st m m' _ c cK LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LRP| exact ALLOCINJ| exact SO| exact PAY0| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact WB| exact MI'| exact STF| exact V'| exact RELK1| exact WF1| exact PWSK
                    | exact KH| exact KT| exact KB| exact KA| exact KP| exact KC| exact KS| exact KN].
        all: try (eapply pconsts_transport; [exact BAND| exact MU| exact WM| clear - SLR FSZ; unfold P_BANDC_OFF; cbn; repeat split; lia| clear - SLR FSZ; unfold P_BAND_OFF; cbn; repeat split; lia| clear - SLR FSZ; unfold P_BANDB_OFF; cbn; repeat split; lia]).
        all: try reflexivity. all: subst cK; vmcbn; reflexivity. }
      pose proof (PLKD F d1 (Z.to_N slotZ) z ds p0 ltac:(rewrite KH; exact EP)) as KSt. unfold kill_stmtP in KSt.
      unfold U_DEFLATE_END, ArmStmtP.P_DEFLATE_END in *.
      eapply implMD_mono.
      { eapply (KSt st); [exact AOK| exact MKc| exact DINV1| unfold ARM_STACK_P, KILL_STACK_P; rewrite unsigned_lit by lia; lia
                         | rewrite unsigned_lit by lia; clear -SP16; Z.div_mod_to_equations; lia
                         | reflexivity| reflexivity| unfold U_HPUT_RET; rewrite unsigned_lit by lia; reflexivity| reflexivity| exact FRM0]. }
      cbv beta. intros [[] dk0] st2 ms2 PO.
      unfold kill_postP in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
      rewrite (unsigned_lit (sp + -48)) in STK2 by lia.
      rewrite (ret_pc_even U_HPUT_RET) by (unfold U_HPUT_RET; cbn; lia).
      pose proof MIc2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
      destruct (stk_split _ _ _ (sp + -48) _ ST2 ltac:(lia)) as [ST2lo ST2hi].
      assert (FRh2 : rw_cells psegs m2 (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
      { eapply (rw_cells_restore m' m2); [exact FRh| intros a Ha; apply STK2; cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia| cbn [cells_size csize Nat.add]].
        destruct (stk_split _ _ _ (sp + -48 + Z.of_nat 48) _ ST2hi ltac:(cbn; lia)) as [X _]. exact X. }
      assert (FRM2' : rw_cells psegs m2 sp frame).
      { eapply (rw_cells_restore m' m2); [exact FRM'| intros a Ha; apply STK2; lia| rewrite FSZ].
        destruct (stk_split _ _ _ sp _ ST2hi ltac:(lia)) as [_ X]. exact X. }
      (* dk0's shape *)
      pose proof (kf_eq _ _ KF2) as EDK.
      assert (DKH : d_h dk0 = set_nthN (Z.to_N slotZ) (d_h d1) h_empty) by (rewrite EDK; reflexivity).
      assert (DKA : d_arena dk0 = d_arena d1 /\ d_t dk0 = d_t d1 /\ d_prog dk0 = d_prog d1 /\ d_cfg dk0 = d_cfg d1 /\ d_sched32 dk0 = d_sched32 d1 /\ d_alloc_n dk0 = d_alloc_n d1).
      { rewrite EDK. repeat split; reflexivity. }
      destruct DKA as (DKA & DKT & DKP & DKC & DKS & DKN).
      assert (WFK : vmc_wf cK).
      { subst cK. apply set_h_wf; [apply u8_wf; [exact WFC| destruct PRE as (_ & _ & _ & _ & _ & X & _); exact X]| rewrite hclear_list_length; [exact HL16| rewrite HL16; lia]| apply hclear_list_wf; exact (wf_h _ WFC)]. }
      (* the tail of dsl_hput: the slot stores *)
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (dsl_hput_tail sp (ac_sp F + 504) cK slotZ kind pv n (ac_lo F) m2 FR2 fc2);
        [ exact V2| exact WFK| clear -A16; Z.div_mod_to_equations; lia| lia| unfold VSIZE; lia| exact MEMI2| lia
        | destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF; lia| unfold zu64; lia| unfold zu64; lia| exact ST2lo| lia| lia| lia| lia
        | exact FRh2]. }
      cbv beta. intros ms3 PT. unfold hput_tail_post in PT.
      destruct PT as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & ST3).
      apply evt_done. apply implMD_modify_bind. apply implMD_ret. apply evt_done.
      (* the post *)
      set (c3 := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.VmCells.set_h cK (hput_list (mv_h cK) (Z.to_nat slotZ) (kind, pv, n))) in *.
      set (d3 := sd_h dk0 (set_nthN (Z.to_N slotZ) (d_h dk0) {| h_kind := kind; h_p := Some o; h_n := n |})).
      assert (HLK : length (mv_h cK) = 16%nat) by (subst cK; vmcbn; rewrite hclear_list_length; [exact HL16| rewrite HL16; lia]).
      assert (PWS3 : pws c3 = set_nthN (Z.to_N slotZ) (pws cK) pv).
      { subst c3. rewrite pws_set_h, hput_list_set_nth, map_set_nth, set_nthN_set_nth, Z_nat_N by (rewrite ?HLK; lia). reflexivity. }
      assert (FRM3 : rw_cells psegs m3 sp frame) by (eapply rw_cells_transport; [exact FRM2'| exact MU3| exact WM3| cbn; lia]).
      assert (STF3 : stk psegs m3 (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m3 (ac_lo F) sp frame ST3 FRM3 ltac:(lia)) as X. rewrite FSZ in X. exact X. }
      assert (WB3 : wbelow [(ac_sp F + 504 + 192 + 24 * slotZ, ac_sp F + 504 + 192 + 24 * slotZ + 24); (sp - 48, sp)] (ac_lo F) (ac_sp F + 1152))
        by (clear - SLR FSZ SPLO ALO; unfold wbelow; repeat constructor; cbn; lia).
      assert (DHLK : length (d_h dk0) = 16%nat) by (rewrite DKH, length_set_nthN, KH; exact DHL).
      assert (DINV3 : dinv d3).
      { subst d3. apply dinv_set_h; [exact DINV2| | | |]; rewrite ?set_nthN_set_nth.
        - rewrite length_set_nth. exact DHLK.
        - apply Forall_set_nth; [exact (vw_h _ (di_wf _ DINV2))|]. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF; lia.
        - apply Forall_set_nth; [exact (di_h0 _ DINV2)|]. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF; intros; lia.
        - apply Forall_set_nth; [exact (di_bytes _ DINV2)|]. intros bs' [Eb|Eb]; cbn in Eb; destruct KO as [[_ (z' & ds' & ->)]|[_ (z' & s' & ->)]]; discriminate Eb. }
      assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3).
      { subst c3 d3. pose proof REL2 as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite hput_list_set_nth, set_nthN_set_nth, Z_nat_N by (subst cK; vmcbn; rewrite ?hclear_list_length; rewrite ?HL16; lia).
        apply hs_rel_put; [assumption| subst cK; vmcbn; rewrite hclear_list_length; rewrite ?HL16; lia|]. unfold h_rel. cbn. repeat split; try lia.
        apply LR_HP_SOME. exact PV. }
      assert (WF3 : vm_wf d3) by exact (di_wf _ DINV3).
      assert (LRF3 : librep m2 d3 (pws c3) LA2 LBL2).
      { rewrite PWS3. subst d3.
        assert (E0 : nthN (Z.to_N slotZ) (d_h dk0) h_empty = h_empty).
        { rewrite DKH. apply nthN_set_nthN_same. exact DHL1. }
        exact (PLFILE m2 dk0 (pws cK) LA2 LBL2 (Z.to_N slotZ) LR2 SL16 E0). }
      assert (MC3 : MemInvPc librep hp F d3 st2 m3 c3).
      { eapply (minvc_reframe_h librep hp LR_FRAME F dk0 d3 st2 m2 m3 _ cK c3 LA2 LBL2 errv2);
          try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LRF3| exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB1'| exact IB2'| exact IB3'
                    | exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact MU3| exact WM3| exact WB3| exact MI3| exact STF3| exact V3| exact REL3| exact WF3].
        all: try (eapply pconsts_transport; [exact BAND2| exact MU3| exact WM3| clear - SLR FSZ; unfold P_BANDC_OFF; cbn; repeat split; lia| clear - SLR FSZ; unfold P_BAND_OFF; cbn; repeat split; lia| clear - SLR FSZ; unfold P_BANDB_OFF; cbn; repeat split; lia]).
        all: subst d3 c3; try reflexivity; vmcbn; reflexivity. }
      unfold hputL_post_r2. change (u8D_r2 d) with (u8D d).
      exists x1, z5, z6, z7, z10, z11, z12, z13, z14, z15, a6, a7, t3, t4, t5, t6, FR2, fc2, m3, dk0, c3.
      split; [reflexivity|]. split; [exact FRM2|]. split; [exact MC3|]. split; [exact FRM3|].
      split. { eapply presP_trans; [| eapply presP_trans].
               - eapply (presP_arm F st LA LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
                 apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_stk; [lia| lia|]. apply wpres_nil.
               - intros a Ha HCl. apply PR2; [exact Ha|]. unfold pclient in HCl |- *.
                 destruct HCl as [[H1 H2]|[HB|HCl]]; [left; split; [exact H1| intros []]| right; left; exact HB| right; right; exact HCl].
               - eapply (presP_arm F st2 LA2 LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| | intros iv []].
                 apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_stk; [lia| lia|]. apply wpres_nil. }
      split; [rewrite EU; reflexivity|].
      split; [rewrite EU; cbn [snd]; exact KF2|].
      split; [exact DINV2|].
      split; [reflexivity|]. split; [exact DINV3|]. split; [exact SL16|].
      rewrite PWS3. apply nthN_set_nthN_same. rewrite Z_nat_N by lia. unfold pws. rewrite length_map, HLK. lia.
    - (* ===== the victim is an inflate stream: inflateEnd, P's own destructor law ===== *)
      intros EK m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 V' PB' MI' ST' FRh MU WM. apply evt_done.
      unfold hput_v1, hput_slot in V', MU, FRh |- *. rewrite <- UB in V', MU |- *. fold slotZ in V', MU |- *.
      set (cK := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.VmCells.set_h (set_pc c (u8_pc c)) (hclear_list (mv_h c) (Z.to_nat slotZ))) in *.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(unfold K_INF in EK; lia)). apply implMD_modify_bind.
      destruct (proj1 KI EK) as (z & ds & EP).
      change (sd_h d1 (set_nthN (Z.to_N slotZ) (d_h d1) h_empty)) with (hclr (Z.to_N slotZ) d1).
      unfold z_killD. rewrite EP.
      assert (FRM' : rw_cells psegs m' sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU| exact WM| cbn; lia]).
      assert (STF : stk psegs m' (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m' (ac_lo F) (sp + -48) _ ST' FRh ltac:(lia)) as X. cbn [cells_size csize Nat.add] in X.
        replace (sp + -48 + Z.of_nat 48) with sp in X by lia.
        pose proof (stk_release psegs m' (ac_lo F) sp frame X FRM' ltac:(lia)) as Y. rewrite FSZ in Y. exact Y. }
      assert (WB : wbelow [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 192 + 24 * slotZ, ac_sp F + 504 + 192 + 24 * slotZ + 24); (sp - 48, sp)] (ac_lo F) (ac_sp F + 1152))
        by (clear - SLR FSZ SPLO ALO; unfold wbelow; repeat constructor; cbn; lia).
      assert (RELK1 : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N slotZ) d1) cK).
      { subst cK. unfold hclr. pose proof REL1 as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite set_nthN_set_nth, Z_nat_N by lia. apply (hs_rel_clearA hp LR_HP_NONE); [assumption| rewrite HL16; lia]. }
      assert (PWSK : set_nthN (Z.to_N slotZ) (pws cK) p0 = pws c).
      { subst cK. rewrite pws_set_h. rewrite <- (pws_set_h c). apply (pws_hclear_restore c slotZ kd p0 n0 NTH). lia. }
      assert (MKc : MemInvPKc P hp F (Z.to_N slotZ) p0 d1 st m' cK LA LBL).
      { eapply (minvKc_reframeA P hp PLF PLVM F d d1 (Z.to_N slotZ) p0 st m m' _ c cK LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LRP| exact ALLOCINJ| exact SO| exact PAY0| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact WB| exact MI'| exact STF| exact V'| exact RELK1| exact WF1| exact PWSK
                    | exact KH| exact KT| exact KB| exact KA| exact KP| exact KC| exact KS| exact KN].
        all: try (eapply pconsts_transport; [exact BAND| exact MU| exact WM| clear - SLR FSZ; unfold P_BANDC_OFF; cbn; repeat split; lia| clear - SLR FSZ; unfold P_BAND_OFF; cbn; repeat split; lia| clear - SLR FSZ; unfold P_BANDB_OFF; cbn; repeat split; lia]).
        all: try reflexivity. all: subst cK; vmcbn; reflexivity. }
      pose proof (PLKI F d1 (Z.to_N slotZ) z ds p0 ltac:(rewrite KH; exact EP)) as KSt. unfold kill_stmtP in KSt.
      unfold U_INFLATE_END, ArmStmtP.P_INFLATE_END in *.
      eapply implMD_mono.
      { eapply (KSt st); [exact AOK| exact MKc| exact DINV1| unfold ARM_STACK_P, KILL_STACK_P; rewrite unsigned_lit by lia; lia
                         | rewrite unsigned_lit by lia; clear -SP16; Z.div_mod_to_equations; lia
                         | reflexivity| reflexivity| unfold U_HPUT_RET; rewrite unsigned_lit by lia; reflexivity| reflexivity| exact FRM0]. }
      cbv beta. intros [[] dk0] st2 ms2 PO.
      unfold kill_postP in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR2 & fc2 & m2 & -> & FRM2 & MIc2 & PR2 & PA2 & STK2 & DINV2 & KF2 & WMk).
      rewrite (unsigned_lit (sp + -48)) in STK2 by lia.
      rewrite (ret_pc_even U_HPUT_RET) by (unfold U_HPUT_RET; cbn; lia).
      pose proof MIc2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB1' & IB2' & IB3' & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
      destruct (stk_split _ _ _ (sp + -48) _ ST2 ltac:(lia)) as [ST2lo ST2hi].
      assert (FRh2 : rw_cells psegs m2 (sp + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
      { eapply (rw_cells_restore m' m2); [exact FRh| intros a Ha; apply STK2; cbn [cells_size csize length Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha; lia| cbn [cells_size csize Nat.add]].
        destruct (stk_split _ _ _ (sp + -48 + Z.of_nat 48) _ ST2hi ltac:(cbn; lia)) as [X _]. exact X. }
      assert (FRM2' : rw_cells psegs m2 sp frame).
      { eapply (rw_cells_restore m' m2); [exact FRM'| intros a Ha; apply STK2; lia| rewrite FSZ].
        destruct (stk_split _ _ _ sp _ ST2hi ltac:(lia)) as [_ X]. exact X. }
      pose proof (kf_eq _ _ KF2) as EDK.
      assert (DKH : d_h dk0 = set_nthN (Z.to_N slotZ) (d_h d1) h_empty) by (rewrite EDK; reflexivity).
      assert (DKA : d_arena dk0 = d_arena d1 /\ d_t dk0 = d_t d1 /\ d_prog dk0 = d_prog d1 /\ d_cfg dk0 = d_cfg d1 /\ d_sched32 dk0 = d_sched32 d1 /\ d_alloc_n dk0 = d_alloc_n d1).
      { rewrite EDK. repeat split; reflexivity. }
      destruct DKA as (DKA & DKT & DKP & DKC & DKS & DKN).
      assert (WFK : vmc_wf cK).
      { subst cK. apply set_h_wf; [apply u8_wf; [exact WFC| destruct PRE as (_ & _ & _ & _ & _ & X & _); exact X]| rewrite hclear_list_length; [exact HL16| rewrite HL16; lia]| apply hclear_list_wf; exact (wf_h _ WFC)]. }
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (dsl_hput_tail sp (ac_sp F + 504) cK slotZ kind pv n (ac_lo F) m2 FR2 fc2);
        [ exact V2| exact WFK| clear -A16; Z.div_mod_to_equations; lia| lia| unfold VSIZE; lia| exact MEMI2| lia
        | destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF; lia| unfold zu64; lia| unfold zu64; lia| exact ST2lo| lia| lia| lia| lia
        | exact FRh2]. }
      cbv beta. intros ms3 PT. unfold hput_tail_post in PT.
      destruct PT as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & ST3).
      apply evt_done. apply implMD_modify_bind. apply implMD_ret. apply evt_done.
      set (c3 := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.VmCells.set_h cK (hput_list (mv_h cK) (Z.to_nat slotZ) (kind, pv, n))) in *.
      set (d3 := sd_h dk0 (set_nthN (Z.to_N slotZ) (d_h dk0) {| h_kind := kind; h_p := Some o; h_n := n |})).
      assert (HLK : length (mv_h cK) = 16%nat) by (subst cK; vmcbn; rewrite hclear_list_length; [exact HL16| rewrite HL16; lia]).
      assert (PWS3 : pws c3 = set_nthN (Z.to_N slotZ) (pws cK) pv).
      { subst c3. rewrite pws_set_h, hput_list_set_nth, map_set_nth, set_nthN_set_nth, Z_nat_N by (rewrite ?HLK; lia). reflexivity. }
      assert (FRM3 : rw_cells psegs m3 sp frame) by (eapply rw_cells_transport; [exact FRM2'| exact MU3| exact WM3| cbn; lia]).
      assert (STF3 : stk psegs m3 (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m3 (ac_lo F) sp frame ST3 FRM3 ltac:(lia)) as X. rewrite FSZ in X. exact X. }
      assert (WB3 : wbelow [(ac_sp F + 504 + 192 + 24 * slotZ, ac_sp F + 504 + 192 + 24 * slotZ + 24); (sp - 48, sp)] (ac_lo F) (ac_sp F + 1152))
        by (clear - SLR FSZ SPLO ALO; unfold wbelow; repeat constructor; cbn; lia).
      assert (DHLK : length (d_h dk0) = 16%nat) by (rewrite DKH, length_set_nthN, KH; exact DHL).
      assert (DINV3 : dinv d3).
      { subst d3. apply dinv_set_h; [exact DINV2| | | |]; rewrite ?set_nthN_set_nth.
        - rewrite length_set_nth. exact DHLK.
        - apply Forall_set_nth; [exact (vw_h _ (di_wf _ DINV2))|]. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF; lia.
        - apply Forall_set_nth; [exact (di_h0 _ DINV2)|]. cbn. destruct KO as [[-> _]|[-> _]]; unfold K_DEF, K_INF; intros; lia.
        - apply Forall_set_nth; [exact (di_bytes _ DINV2)|]. intros bs' [Eb|Eb]; cbn in Eb; destruct KO as [[_ (z' & ds' & ->)]|[_ (z' & s' & ->)]]; discriminate Eb. }
      assert (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3).
      { subst c3 d3. pose proof REL2 as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite hput_list_set_nth, set_nthN_set_nth, Z_nat_N by (subst cK; vmcbn; rewrite ?hclear_list_length; rewrite ?HL16; lia).
        apply hs_rel_put; [assumption| subst cK; vmcbn; rewrite hclear_list_length; rewrite ?HL16; lia|]. unfold h_rel. cbn. repeat split; try lia.
        apply LR_HP_SOME. exact PV. }
      assert (WF3 : vm_wf d3) by exact (di_wf _ DINV3).
      assert (LRF3 : librep m2 d3 (pws c3) LA2 LBL2).
      { rewrite PWS3. subst d3.
        assert (E0 : nthN (Z.to_N slotZ) (d_h dk0) h_empty = h_empty).
        { rewrite DKH. apply nthN_set_nthN_same. exact DHL1. }
        exact (PLFILE m2 dk0 (pws cK) LA2 LBL2 (Z.to_N slotZ) LR2 SL16 E0). }
      assert (MC3 : MemInvPc librep hp F d3 st2 m3 c3).
      { eapply (minvc_reframe_h librep hp LR_FRAME F dk0 d3 st2 m2 m3 _ cK c3 LA2 LBL2 errv2);
          try first [exact V2| exact REL2| exact WF2| exact CH2| exact SCR2| exact HP2| exact LRF3| exact AEF2| exact SO2| exact PAY2| exact CFG2| exact IB1'| exact IB2'| exact IB3'
                    | exact ERR2| exact UP2| exact UR2| exact AUX2| exact AOK| exact MU3| exact WM3| exact WB3| exact MI3| exact STF3| exact V3| exact REL3| exact WF3].
        all: try (eapply pconsts_transport; [exact BAND2| exact MU3| exact WM3| clear - SLR FSZ; unfold P_BANDC_OFF; cbn; repeat split; lia| clear - SLR FSZ; unfold P_BAND_OFF; cbn; repeat split; lia| clear - SLR FSZ; unfold P_BANDB_OFF; cbn; repeat split; lia]).
        all: subst d3 c3; try reflexivity; vmcbn; reflexivity. }
      unfold hputL_post_r2. change (u8D_r2 d) with (u8D d).
      exists x1, z5, z6, z7, z10, z11, z12, z13, z14, z15, a6, a7, t3, t4, t5, t6, FR2, fc2, m3, dk0, c3.
      split; [reflexivity|]. split; [exact FRM2|]. split; [exact MC3|]. split; [exact FRM3|].
      split. { eapply presP_trans; [| eapply presP_trans].
               - eapply (presP_arm F st LA LBL m m' _ []); [exact HP| exact AOK| exact MU| exact WM| | intros iv []].
                 apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_stk; [lia| lia|]. apply wpres_nil.
               - intros a Ha HCl. apply PR2; [exact Ha|]. unfold pclient in HCl |- *.
                 destruct HCl as [[H1 H2]|[HB|HCl]]; [left; split; [exact H1| intros []]| right; left; exact HB| right; right; exact HCl].
               - eapply (presP_arm F st2 LA2 LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| | intros iv []].
                 apply wpres_cons_V; [unfold P_V_OFF; lia| unfold P_V_OFF; lia|]. apply wpres_cons_stk; [lia| lia|]. apply wpres_nil. }
      split; [rewrite EU; reflexivity|].
      split; [rewrite EU; cbn [snd]; exact KF2|].
      split; [exact DINV2|].
      split; [reflexivity|]. split; [exact DINV3|]. split; [exact SL16|].
      rewrite PWS3. apply nthN_set_nthN_same. rewrite Z_nat_N by lia. unfold pws. rewrite length_map, HLK. lia.
  Qed.
End HputGen.
