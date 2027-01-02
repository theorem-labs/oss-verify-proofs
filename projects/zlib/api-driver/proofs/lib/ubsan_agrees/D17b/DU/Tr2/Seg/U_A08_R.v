(*                       STAGE R of r2 UBSan arm 8 (the five operands: text flag, time u32, os u8, xflags u8, hcrc flag, and
   their stores into the struct), a8_fields_stmt <- a8_extra_stmt (11-15 P_dhdrO_f.v:216 dhdr_fields; UBSan: the readers are
   calls, du/dsl_flag_spec_r2, D17b/DU/Sp/U_u8.dsl_u8_spec, U_u32). This file: the readers' common precondition from a8K. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState Exec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 H_u16 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep VmCells DriverD ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepPin_r2 HdNew_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require dsl_flag_spec_r2 dsl_flag_spec_r2_proof.   (* PROVED site: no hypothesis *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_model P_fr_mut4.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require P_mut_model P_vop_lib.   (* choiceD, dsl_choice_pure: qualified (its flagD would shadow PA_model's) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_seg U_A08_model U_A08_head U_A08_stages.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation MDP := (MD PState bptr DslZlib.zt DslZlib.zobj).

(** the readers' models POINTWISE, with no axiom (P_mut_model.dsl_choice_pure and P_vop_lib.dsl_u16_pure / dsl_u32_pure prove
    equations of functions by FunctionalExtensionality; implMD_run_bind only needs the pointwise run) *)
Lemma bindD_eval8 : forall {A B} (m : MDP A) (h : DS -> A * DS) (f : A -> MDP B) d s,
  (forall d' s', m d' s' = mret (h d') s') -> bindD m f d s = f (fst (h d)) (snd (h d)) s.
Proof. intros A B m h f d s H. unfold bindD, mbind. rewrite H. reflexivity. Qed.

Lemma dsl_u16_eval8 : forall d s, @dsl_u16 PState bptr DslZlib.zt DslZlib.zobj d s = mret (P_vop_lib.u16D d) s.
Proof.
  intros d s. unfold dsl_u16.
  rewrite (bindD_eval8 _ P_vop_lib.u8D) by (intros; reflexivity). cbv beta.
  rewrite (bindD_eval8 _ P_vop_lib.u8D) by (intros; reflexivity). cbv beta.
  unfold P_vop_lib.u16D. destruct (P_vop_lib.u8D d) as [a d1]. cbn [fst snd]. destruct (P_vop_lib.u8D d1) as [b0 d2]. reflexivity.
Qed.

Lemma dsl_u32_eval8 : forall d s, @dsl_u32 PState bptr DslZlib.zt DslZlib.zobj d s = mret (P_vop_lib.u32D d) s.
Proof.
  intros d s. unfold dsl_u32.
  rewrite (bindD_eval8 _ P_vop_lib.u16D) by exact dsl_u16_eval8. cbv beta.
  rewrite (bindD_eval8 _ P_vop_lib.u16D) by exact dsl_u16_eval8. cbv beta.
  unfold P_vop_lib.u32D. destruct (P_vop_lib.u16D d) as [a d1]. cbn [fst snd]. destruct (P_vop_lib.u16D d1) as [b0 d2]. reflexivity.
Qed.

Lemma dsl_choice_eval8 : forall n d s, @dsl_choice PState bptr DslZlib.zt DslZlib.zobj n d s = mret (P_mut_model.choiceD n d) s.
Proof.
  intros n d s. unfold dsl_choice.
  rewrite (bindD_eval8 _ P_vop_lib.u8D) by (intros; reflexivity). cbv beta.
  unfold P_mut_model.choiceD. destruct (P_vop_lib.u8D d) as [b0 d1]. reflexivity.
Qed.

Section U8R.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** what every reader call (dsl_flag / dsl_u8 / dsl_u32 / dsl_take) needs, from a8K *)
  Lemma a8K_rpre : forall F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc),
    pactx_ok F -> a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    VAT psegs mC (ac_sp F + 504) cC /\ u8ro psegs mC (mv_prog cC) (to_bytes (d_prog dC)) /\ mem_inv psegs mC
    /\ u8_pre (ac_sp F + 504) cC (to_bytes (d_prog dC)) /\ dsl_flag_spec_r2.flag_ok cC
    /\ stk psegs mC (ac_lo F) (ac_sp F) /\ mv_prog cC + mv_prog_len cC <= ac_lo F.
  Proof.
    intros F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC AOK K.
    destruct K as ((LBL & errv & V & REL & WF & BAND & CH & SCR & HP & PA & PH & PT & PB & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                    & ERR & UP & UR & MEMI & ST & AUX) & _).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof REL as (EPR & EPL & EPC & EOO & EFE & ECF & ECL & _).
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog_len _ WF) as PLN. pose proof (vw_cfg_len _ WF) as CLN.
    pose proof (vw_bits _ WF) as BIT. pose proof (vw_nbits _ WF) as NBT.
    pose proof (arena_head_range st (ac_lb F ++ (pre ++ LA0) ++ LBL) mC _ _ (pre ++ LA0) CH HP
                  ltac:(intros b0 Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as AHR.
    pose proof (VAT_lengths _ _ _ V) as (SLN & HLN).
    unfold zlength in *.
    assert (WFC : vmc_wf cC) by (eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) dC cC REL WF); unfold zlength; lia).
    unfold P_V_OFF in V.
    split; [exact V|]. split; [rewrite EPR; exact PAY|]. split; [exact MEMI|].
    split.
    { unfold u8_pre, VSIZE. rewrite EPR, EPL, EPC, EFE. rewrite to_bytes_length. unfold zlength.
      split; [exact WFC|]. repeat split; lia. }
    split; [unfold dsl_flag_spec_r2.flag_ok; pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB);
            rewrite EB, ENB; lia|].
    split; [exact ST|]. rewrite EPR, EPL. unfold zlength. lia.
  Qed.

  (** the model's u32 (two u16 halves, P_vop_lib.u32_funP) is U_u32's four-byte u32_fun *)
  Lemma u32_funP_eq8 : forall fe P pc, P_vop_lib.u32_funP fe P pc = u32_fun fe P pc.
  Proof.
    intros fe P pc. unfold P_vop_lib.u32_funP, u32_fun, u16_fun.
    destruct (obyte fe P pc) as [a p1]. destruct (obyte fe P p1) as [b0 p2]. destruct (obyte fe P p2) as [c0 p3].
    destruct (obyte fe P p3) as [e0 p4]. f_equal. lia.
  Qed.
  (** V's record and the D-state agree after the same cursor move *)
  Lemma rel_set_pc8 : forall PAY CFG (dd : DS) c p, vm_rel hp PAY CFG dd c -> vm_rel hp PAY CFG (sd_pc dd p) (set_pc c p).
  Proof. intros PAY CFG dd c p R. destruct dd, c. unfold vm_rel in *. cbn in *. intuition. Qed.
  Lemma prstep_sd_pc8 : forall (dd : DS) p, d_pc dd <= p <= d_fe dd -> prstep dd (sd_pc dd p).
  Proof. intros dd p H. exists p, (d_rng dd). split; [destruct dd; reflexivity| split; [lia| auto]]. Qed.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.

  (** ONE dsl_flag call at a cut of the phase (V = SPF + 504, sp = SPF): the model's flag, the machine's call, a8K across it *)
  Lemma a8K_flag_step : forall F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc)
      {B} (k : bool -> MD PState bptr DslZlib.zt DslZlib.zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    (forall (mC' : mem) (x1' x11' x12' x13' : word),
       a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (snd (flagD dC)) st mC' (dsl_flag_spec_r2.flag_vmc cC (to_bytes (d_prog dC))) ->
       (forall A0 cs, rw_cells psegs mC A0 cs -> A0 + Z.of_nat (cells_size cs) <= ac_lo F -> rw_cells psegs mC' A0 cs) ->
       implM psegs (k (fst (flagD dC)) (snd (flagD dC))) st Q
         (MS (mkR x1' (Z_to_bv 64 (ac_sp F)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.b2z (fst (flagD dC)))) x11' x12' x13' x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc ra) fc None mC' (seg_rom psegs))) ->
    implM psegs (bindD DslPrimD.dsl_flag k dC) st Q
      (MS (mkR ra (Z_to_bv 64 (ac_sp F)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (ac_sp F + 504)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 dsl_flag_spec_r2.U_DSL_FLAG) fc None mC (seg_rom psegs)).
  Proof.
    intros F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC B k Q FR fc
           ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK K0 KC.
    pose proof (a8K_rpre F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC AOK K0) as (V & PB & MI & PRE & FOK & ST & PLO).
    pose proof K0 as ((LBL & errv & _ & REL & WF & _) & DI & _).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (vw_cur _ WF) as CUR.
    eapply (implMD_run_bind _ flagD); [intros st0; apply dsl_flag_run|].
    apply implM_prefix'.
    eapply evt_cut.
    { eapply (dsl_flag_spec_r2_proof.dsl_flag_spec_r2 (ac_sp F) (ac_sp F + 504) cC (to_bytes (d_prog dC)) (ac_lo F) mC FR fc);
        [exact V| exact PB| exact MI| exact PRE| exact FOK| exact ST| lia| lia| exact PLO]. }
    intros ms' (x1' & x11' & x12' & x13' & m' & -> & MU & WM & MI' & V' & PB' & ST').
    apply evt_done.
    pose proof (flag_sim hp (ac_pay F) (ac_cfg F) dC cC REL WF) as (FV & REL' & WF' & KEEP).
    pose proof KEEP as (KP & KC' & KF & KH & KT & KA & KB & KS & KN & _).
    rewrite <- FV in *.
    eapply KC; [| intros A0 cs HC HA; eapply rw_cells_transport; [exact HC| exact MU| exact WM| cbn; repeat split; try exact I; lia]].
    eapply (a8K_callV librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC (snd (flagD dC)) st mC m'
              cC (dsl_flag_spec_r2.flag_vmc cC (to_bytes (d_prog dC)))
              [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); (ac_sp F - 16, ac_sp F)]);
      first [ exact AOK| exact K0| exact MU| exact WM| exact MI'| exact ST'| exact REL'| exact WF'
            | (unfold P_V_OFF; exact V')
            | (unfold a8_callW, P_V_OFF; repeat constructor; cbn; lia)
            | reflexivity
            | exact KA| exact KH| exact KT| exact KB| exact KP| exact KC'| exact KS| exact KN
            | exact (flagD_dinv dC DI)
            | exact (flagD_mf dC ltac:(lia)) ].
  Qed.

  (** ONE dsl_u8 call for the model's [dsl_choice 256] (dsl.c's dsl_choice(V, 256), compiled to a dsl_u8 call) *)
  Lemma a8K_u8_step : forall F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc)
      {B} (k : N -> MD PState bptr DslZlib.zt DslZlib.zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    (forall (mC' : mem) (x11' x12' x13' : word),
       a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (snd (P_mut_model.choiceD 256 dC)) st mC' (set_pc cC (u8_pc cC)) ->
       (forall A0 cs, rw_cells psegs mC A0 cs -> A0 + Z.of_nat (cells_size cs) <= ac_lo F -> rw_cells psegs mC' A0 cs) ->
       (fst (P_mut_model.choiceD 256 dC) < 256)%N ->
       implM psegs (k (fst (P_mut_model.choiceD 256 dC)) (snd (P_mut_model.choiceD 256 dC))) st Q
         (MS (mkR ra (Z_to_bv 64 (ac_sp F)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (Z.of_N (fst (P_mut_model.choiceD 256 dC)))) x11' x12' x13' x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc ra) fc None mC' (seg_rom psegs))) ->
    implM psegs (bindD (DslPrimD.dsl_choice 256) k dC) st Q
      (MS (mkR ra (Z_to_bv 64 (ac_sp F)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (ac_sp F + 504)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 U_DSL_U8) fc None mC (seg_rom psegs)).
  Proof.
    intros F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC B k Q FR fc
           ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK K0 KC.
    pose proof (a8K_rpre F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC AOK K0) as (V & PB & MI & PRE & FOK & ST & PLO).
    pose proof K0 as ((LBL & errv & _ & REL & WF & _) & DI & _).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (vw_cur _ WF) as CUR.
    eapply (implMD_run_bind _ (P_mut_model.choiceD 256)); [intros st0; rewrite dsl_choice_eval8; reflexivity|].
    apply implM_prefix'.
    eapply evt_cut.
    { eapply (dsl_u8_spec (ac_sp F + 504) cC (to_bytes (d_prog dC)) mC FR fc); [exact V| exact PB| exact MI| exact PRE]. }
    intros ms' (x11' & x12' & x13' & m' & -> & MU & WM & MI' & V' & PB').
    apply evt_done.
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) dC cC REL WF) as (UV & REL' & WF' & KEEP).
    pose proof KEEP as (KP & KC' & KF & KH & KT & KA & KB & KS & KN & _).
    pose proof (u8_val_range cC (to_bytes (d_prog dC))) as UR.
    assert (EC : P_mut_model.choiceD 256 dC = (Z.to_N (fst (P_vop_lib.u8D dC)) mod 256, snd (P_vop_lib.u8D dC))%N).
    { unfold P_mut_model.choiceD. destruct (P_vop_lib.u8D dC). reflexivity. }
    assert (EV : Z.of_N (fst (P_mut_model.choiceD 256 dC)) = u8_val cC (to_bytes (d_prog dC))).
    { rewrite EC. cbn [fst]. rewrite UV. rewrite N2Z.inj_mod. rewrite Z2N.id by lia. apply Z.mod_small. lia. }
    rewrite <- EV in *.
    eapply KC; [| intros A0 cs HC HA; eapply rw_cells_transport; [exact HC| exact MU| exact WM| cbn; repeat split; try exact I; lia]
               | rewrite EC; cbn [fst]; apply N.mod_lt; lia].
    rewrite EC. cbn [snd].
    eapply (a8K_callV librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC (snd (P_vop_lib.u8D dC)) st mC m'
              cC (set_pc cC (u8_pc cC)) [(ac_sp F + 504 + 16, ac_sp F + 504 + 24)]);
      first [ exact AOK| exact K0| exact MU| exact WM| exact MI'| exact REL'| exact WF'
            | (unfold P_V_OFF; exact V')
            | (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; split; [lia| exact I]])
            | (unfold a8_callW, P_V_OFF; repeat constructor; cbn; lia)
            | reflexivity
            | exact KA| exact KH| exact KT| exact KB| exact KP| exact KC'| exact KS| exact KN
            | exact (prstep_dinv dC _ (u8D_prstep dC) ltac:(lia) DI)
            | exact (prstep_mf dC _ (u8D_prstep dC) ltac:(lia)) ].
  Qed.

  (** ONE dsl_u32 call (the time field) *)
  Lemma a8K_u32_step : forall F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (dC : DS) st (mC : mem) (cC : vmc)
      {B} (k : Z -> MD PState bptr DslZlib.zt DslZlib.zobj B) Q (FR : bvmap 5 word) (fc : bv 32)
      (ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC ->
    (forall (mC' : mem) (x1' x11' x12' x13' : word),
       a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre (snd (P_vop_lib.u32D dC)) st mC'
           (set_pc cC (u32_pc cC (to_bytes (d_prog dC)))) ->
       (forall A0 cs, rw_cells psegs mC A0 cs -> A0 + Z.of_nat (cells_size cs) <= ac_lo F -> rw_cells psegs mC' A0 cs) ->
       0 <= fst (P_vop_lib.u32D dC) < 2^32 ->
       implM psegs (k (fst (P_vop_lib.u32D dC)) (snd (P_vop_lib.u32D dC))) st Q
         (MS (mkR x1' (Z_to_bv 64 (ac_sp F)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (fst (P_vop_lib.u32D dC))) x11' x12' x13' x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc ra) fc None mC' (seg_rom psegs))) ->
    implM psegs (bindD DslPrimD.dsl_u32 k dC) st Q
      (MS (mkR ra (Z_to_bv 64 (ac_sp F)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (ac_sp F + 504)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 U_DSL_U32) fc None mC (seg_rom psegs)).
  Proof.
    intros F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC B k Q FR fc
           ra x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK K0 KC.
    pose proof (a8K_rpre F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC st mC cC AOK K0) as (V & PB & MI & PRE & FOK & ST & PLO).
    pose proof K0 as ((LBL & errv & _ & REL & WF & _) & DI & _).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
    pose proof REL as (_ & _ & EPC & _ & EFE & _).
    eapply (implMD_run_bind _ P_vop_lib.u32D); [intros st0; rewrite dsl_u32_eval8; reflexivity|].
    apply implM_prefix'.
    eapply evt_cut.
    { eapply (dsl_u32_spec (ac_sp F) (ac_sp F + 504) cC (to_bytes (d_prog dC)) (ac_lo F) mC FR fc);
        [exact V| exact PB| exact MI| exact PRE| exact ST| lia| lia| exact PLO]. }
    intros ms' (x1' & x11' & x12' & x13' & m' & -> & MU & WM & MI' & V' & PB' & ST').
    apply evt_done.
    pose proof (P_vop_lib.u32D_fun dC FB ltac:(lia)) as EU.
    rewrite u32_funP_eq8 in EU.
    pose proof (u32_bounds (d_fe dC) (to_bytes (d_prog dC)) (d_pc dC) ltac:(lia)) as UB.
    assert (EVAL : fst (P_vop_lib.u32D dC) = u32_val cC (to_bytes (d_prog dC))).
    { rewrite EU. cbn [fst]. unfold u32_val. rewrite EFE, EPC. reflexivity. }
    assert (EPCN : snd (P_vop_lib.u32D dC) = sd_pc dC (u32_pc cC (to_bytes (d_prog dC)))).
    { rewrite EU. cbn [snd]. unfold u32_pc. rewrite EFE, EPC. reflexivity. }
    assert (PCB : d_pc dC <= u32_pc cC (to_bytes (d_prog dC)) <= d_fe dC).
    { unfold u32_pc. rewrite EFE, EPC. destruct (u32_fun (d_fe dC) (to_bytes (d_prog dC)) (d_pc dC)) as [vv pp] eqn:EQ.
      cbn [snd]. cbn [fst snd] in UB. lia. }
    rewrite <- EVAL in *.
    eapply KC; [| intros A0 cs HC HA; eapply rw_cells_transport; [exact HC| exact MU| exact WM| cbn; repeat split; try exact I; lia]
               | rewrite EVAL; unfold u32_val; rewrite EFE, EPC; cbn in UB |- *; lia].
    rewrite EPCN.
    eapply (a8K_callV librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC
              (sd_pc dC (u32_pc cC (to_bytes (d_prog dC)))) st mC m'
              cC (set_pc cC (u32_pc cC (to_bytes (d_prog dC))))
              [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F - 32, ac_sp F)]);
      first [ exact AOK| exact K0| exact MU| exact WM| exact MI'| exact ST'
            | exact (rel_set_pc8 _ _ dC cC _ REL)
            | exact (di_wf _ (prstep_dinv dC _ (prstep_sd_pc8 dC _ PCB) ltac:(lia) DI))
            | (unfold P_V_OFF; exact V')
            | (unfold a8_callW, P_V_OFF; repeat constructor; cbn; lia)
            | reflexivity
            | exact (prstep_dinv dC _ (prstep_sd_pc8 dC _ PCB) ltac:(lia) DI)
            | exact (prstep_mf dC _ (prstep_sd_pc8 dC _ PCB) ltac:(lia)) ].
  Qed.
End U8R.
