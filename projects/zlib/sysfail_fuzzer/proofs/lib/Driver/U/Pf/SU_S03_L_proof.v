(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame SUSpInv ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_frame_hdr_spec_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_Vchk_lib SU_S03_L_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S03_L.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Ltac dvcbnS :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd].
Ltac dvcbnS_in H :=
  cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
       d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
       d_nbits d_sched32 d_alloc_n d_t
       sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
       sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
       sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
       app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
       mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
       mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
       set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd] in H.
Ltac vm_rel_fromS REL :=
  let E1 := fresh "E" in
  pose proof REL as E1; unfold vm_rel in E1 |- *; dvcbnS_in E1; dvcbnS;
  repeat match type of E1 with _ /\ _ => destruct E1 as [? E1] end;
  repeat split; try assumption; try reflexivity; try congruence; try lia.

 
Lemma hbyte_fetchZSU : forall prog p, Forall (fun b => 0 <= b < 256) prog -> 0 <= p ->
  hbyte_r2 (zlength prog) (to_bytes prog) p = fetchZ prog p.
Proof.
  intros prog p FB Hp. unfold hbyte_r2, fetchZ. destruct (Z.ltb_spec p (zlength prog)); [| reflexivity].
  rewrite zbyte_at_to_bytes by assumption. reflexivity.
Qed.

Lemma fetchZ_sndSU : forall prog p, p <= snd (fetchZ prog p) <= Z.max p (zlength prog).
Proof. intros prog p. unfold fetchZ. destruct (Z.ltb_spec p (zlength prog)); cbn; lia. Qed.

Lemma frame_hdr_fun_hdrZSU : forall prog pc, Forall (fun b => 0 <= b < 256) prog -> 0 <= pc ->
  frame_hdr_fun_r2 (zlength prog) (to_bytes prog) pc = hdrZ prog pc.
Proof.
  intros prog pc FB Hpc. unfold frame_hdr_fun_r2, hdrZ.
  rewrite (hbyte_fetchZSU prog pc) by assumption. pose proof (fetchZ_sndSU prog pc) as R1. destruct (fetchZ prog pc) as [raw p1]. cbn in R1.
  rewrite (hbyte_fetchZSU prog p1) by (try assumption; lia). pose proof (fetchZ_sndSU prog p1) as R2. destruct (fetchZ prog p1) as [lenb p2]. cbn in R2.
  destruct (lenb =? 255).
  - rewrite (hbyte_fetchZSU prog p2) by (try assumption; lia). pose proof (fetchZ_sndSU prog p2) as R3. destruct (fetchZ prog p2) as [lo p3]. cbn in R3.
    rewrite (hbyte_fetchZSU prog p3) by (try assumption; lia). destruct (fetchZ prog p3) as [hi p4]. reflexivity.
  - reflexivity.
Qed.

Section ProofSU.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
   
  Hypothesis dsl_frame_hdr_spec_r2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_frame_hdr_spec_r2.dsl_frame_hdr_spec_r2_stmt.

   
  Lemma l0_preSU : forall F K (d : DS) st m c LA LBL,
    spctx_okSU F K -> dconstSU K d ->
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) ->
    u8ro psegsUS m (mv_prog c) (to_bytes (d_prog d)) /\ fetch_pre_r2 (ac_sp F + 432) c (to_bytes (d_prog d))
    /\ mv_prog c + mv_prog_len c <= ac_lo F.
  Proof using.
    intros F K d st m c LA LBL SP DC V REL WF CH HP PAY.
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR.
    unfold SU_V_OFF, SU_TR_FRAME in *. split; [| split].
    - unfold u8ro. rewrite E1. exact PAY.
    - unfold fetch_pre_r2. rewrite E1, E2, E3. unfold VSIZE, zlength in *. rewrite to_bytes_length.
      split; [exact WFC|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia| lia].
    - rewrite E1, E2. unfold zlength in *. lia.
  Qed.

   
   
   
  Lemma frag_L0x_proofSU : frag_L0x_stmtSU librep hp.
  Proof using.
    unfold frag_L0x_stmtSU. intros F K d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP MI DC EXH.
    destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB
                      & MEMI & ST & AUX & G23).
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & _).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & _).
    unfold lregsSU, KLink.wz, SU_V_OFF in *.
    eapply (tr_LXSU _ (ac_sp F) rep c m FR fc); [lia| unfold SU_TR_FRAME in *; lia| exact V| exact WFC| exact MEMI| rewrite E10, E11; exact EXH|].
    apply evt_done. rewrite E10, E11. reflexivity.
  Qed.

   
   
   
  Lemma frag_L0_proofSU : frag_L0_stmtSU librep hp.
  Proof using LR_FRAME LR_VM dsl_frame_hdr_spec_r2.
    unfold frag_L0_stmtSU. intros F K d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP MI SPR DC LIVE VR.
    destruct MI as (c & MC).
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB
                      & MEMI & ST & AUX & G23).
    pose proof (minv_machineSU hp F K d st m c LA LBL SP DC V REL WF CH HP) as (WFC & S1 & S2 & S3 & S4 & S5 & S6 & B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (l0_preSU F K d st m c LA LBL SP DC V REL WF CH HP PAY) as (PB & PRE & PLO).
    pose proof (proj1 SP) as AOK. pose proof SP as (_ & _ & _ & _ & _ & FB1 & _).
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & Erest).
    pose proof (vw_cur _ WF) as CUR.
    unfold loop_live in LIVE. apply andb_prop in LIVE. destruct LIVE as [L1 L2]. apply Z.ltb_lt in L1. apply Z.ltb_lt in L2.
    pose proof (frame_hdr_fun_hdrZSU (d_prog d) (d_pc d) ltac:(rewrite DP; exact FB1) ltac:(lia)) as HF.
    pose proof (frame_hdr_fun_boundsSU (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) ltac:(lia)) as (HB1 & HB2 & HB3).
    unfold l0_d, hdr_d.
    destruct (hdrZ (d_prog d) (d_pc d)) as [[raw pc'] fe'] eqn:EH.
    assert (HR : hdr_raw_r2 (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) = raw) by (unfold hdr_raw_r2; rewrite HF; try rewrite EH; reflexivity).
    assert (HPC : hdr_pc_r2 (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) = pc') by (unfold hdr_pc_r2; rewrite HF; try rewrite EH; reflexivity).
    assert (HFE : hdr_fe_r2 (zlength (d_prog d)) (to_bytes (d_prog d)) (d_pc d) = fe') by (unfold hdr_fe_r2; rewrite HF; try rewrite EH; reflexivity).
    rewrite HR in HB1. rewrite HPC, HFE in HB2. rewrite HFE in HB3.
    cbv beta iota zeta.
    unfold lregsSU, KLink.wz, SU_V_OFF in *.
    assert (HRc : hdr_raw_r2 (mv_prog_len c) (to_bytes (d_prog d)) (mv_pc c) = raw) by (rewrite E2, E3; exact HR).
    eapply (tr_LHSU dsl_frame_hdr_spec_r2 _ (ac_sp F) rep (ac_lo F) c (to_bytes (d_prog d)) m FR fc);
      [lia| unfold SU_TR_FRAME in *; lia| exact V| exact PB| exact MEMI| exact PRE| exact ST| lia| exact PLO| rewrite E10, E11; lia| |].
     
    all: intros m' y12 y13 ERAW V' PB' ST' MU WM MI'.
    all: apply evt_done; exists y12, y13, x14, x15, x16, x17, m'.
    all: rewrite HRc in ERAW; try rewrite HRc.
    all: split; [rewrite E11; first [ rewrite ERAW; reflexivity | rewrite (proj2 (Z.eqb_neq raw 255) ERAW); reflexivity ]|].
    all: split; [exact HB1|].
    all: split; [| split].
     
    1, 4: exists (l0_vmcSU c (to_bytes (d_prog d)));
          eapply (minvc_step librep hp LR_FRAME LR_VM F d _ st m m' (lh_fpSU (ac_sp F)) c (l0_vmcSU c (to_bytes (d_prog d))) AOK MC MU WM);
          [ unfold wbelow, lh_fpSU, SU_V_OFF; repeat constructor; cbn; lia
          | exact MI'
          | exact ST'
          | unfold SU_V_OFF; exact V'
          | unfold l0_vmcSU, hdr_post_vmc_r2; rewrite E2, E3, HPC, HFE; vm_rel_fromS REL
          | unfold l0_vmcSU, hdr_post_vmc_r2; destruct WF; constructor; dvcbnS; try assumption; try lia; (dvcbnS_in vw_cur; lia)
          | reflexivity .. ].
     
    1, 3: eapply sprivSU_frame; [exact SPR| exact MU| exact WM| unfold lh_fpSU, SU_V_OFF; cbn; lia| unfold lh_fpSU, SU_SAVES_OFF, SU_TR_FRAME; cbn; lia].
     
    all: eapply (presSU_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow, lh_fpSU, SU_TR_FRAME; repeat constructor; cbn; lia].
  Qed.
End ProofSU.
