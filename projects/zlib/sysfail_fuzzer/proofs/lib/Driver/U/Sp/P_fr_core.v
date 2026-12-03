(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require anote_siteLSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma fnv_fold2_acct : forall d op rc, fnv_fold d [op; rc] = acct_digest d op rc.
Proof. intros. unfold fnv_fold, acct_digest. cbn [fold_left]. rewrite !fnv_step_spec. reflexivity. Qed.
Lemma norm_rc_small : forall r, 0 <= r <= 2 -> norm_rc r = r.
Proof. intros r Hr. unfold norm_rc, DSL_OK, DSL_LIBERR, DSL_SKIP. destruct (Z.eqb_spec r 0); destruct (Z.eqb_spec r 1); cbn; lia. Qed.

 
Lemma suactx_parts {rc : runConstT} : forall F, suactx_ok F ->
  ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_SU <= ac_sp F - SU_DS_FRAME /\ ac_sp F + SU_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47
  /\ In (ac_buf F) (ac_lb F).
Proof. intros F H. unfold suactx_ok in H. tauto. Qed.

Section FrCore.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
   
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.

  #[local] Abbreviation MINV := (MemInvSU librep hp).
  #[local] Abbreviation MINVc := (MemInvSUc librep hp).

   
   
   
  Notation noteW := anote_siteLSU.noteW_SU (only parsing).    

   
  Lemma presSU_arm_of_note : forall F st L m m',
    RHEAP st (ac_lb F ++ L) m -> suactx_ok F -> munch (noteW F) m m' -> wmono psegsUS m m' -> presSU F (winArmSU F) m m'.
   
  Proof.
    intros F st L m m' HP AOK MU WM a Ha HC. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_SU in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold anote_siteLSU.noteW_SU, pclientSU, PRELRO_LO, winArmSU, winVSU, winDSU, plib_wSU, GLOBALS_TOP, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *. cbn.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - repeat split; lia.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
      repeat split; lia.
    - repeat split; try lia.
  Qed.

  Lemma aminv_machine : forall F (d : DS) st m c LA LBL,
    suactx_ok F ->
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c
    /\ ATOP + 65536 <= ac_sp F - SU_DS_FRAME /\ AddrUS.img_hi + 65536 <= ac_sp F - SU_DS_FRAME /\ ac_sp F + SU_TR_FRAME <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP <= ac_lo F /\ ac_lo F + 65536 <= ac_sp F - SU_DS_FRAME
    /\ 0 < blk_addr (ac_buf F) /\ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP
    /\ mv_prog c + mv_prog_len c <= ATOP /\ 0 <= mv_arena c < 2^64.
   
  Proof.
    intros F d st m c LA LBL (A16 & CE & ALO & AAB & AB47 & INB & PKC) V REL WF CH HP IB1 IB2 IB3.
    pose proof ATOP_lo as AL. unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.    
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR.
    pose proof REL as (E1 & E2 & _).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia. exact (proj1 (VAT_lengths _ _ _ V)). }
    split; [exact WFC|]. pose proof (wf_arena c WFC) as RA. unfold zu64 in RA. rewrite E1, E2. unfold zlength in *. repeat split; lia.
  Qed.

  Lemma presSU_of_munch_in : forall F st L (Wl : list (Z * Z)) m m',
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' -> Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> winArmSU F a) Wl ->
    presSU F (winArmSU F) m m'.
   
  Proof.
    intros F st L Wl m m' HP SPA MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, ~ winArmSU F x -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. apply Hx. apply F1. exact R. }
    apply OUT. unfold pclientSU, winArmSU, winVSU, winDSU, PRELRO_LO, GLOBALS_TOP, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [exact H2| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - lia.
  Qed.

   
  Lemma rw_cells_presSU_none : forall F m m' A cs,
    rw_cells psegsUS m A cs -> presSU F (fun _ => False) m m' -> ac_sp F - SU_DS_FRAME <= A -> rw_cells psegsUS m' A cs.
   
  Proof.
    intros F m m' A cs [[Hwf HB] HW0] PR LoA. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| intros X; exact X])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| intros X; exact X])) as [_ X]. apply X. apply W2'. exact Hi.
  Qed.    

   
   
   
  Definition AINV (F : actxSU) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) : Prop :=
      VAT psegsUS m (ac_sp F + SU_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegsUS m (mv_arena c) (d_arena d) LA /\ scratch_ok m d LA
      /\ RHEAP s (ac_lb F ++ LA ++ LBL) m
      /\ Malloc.c_brk (Malloc.s_ctx (ps_m s)) <> Malloc.BrkUntried
      /\ librep m d (pws c) LA LBL
      /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (ps_so s)
      /\ bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d))
      /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
      /\ rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]
      /\ stdout_ptr_cells m /\ prelro_cells0 m
      /\ TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d))
      /\ sbufs_cellsSU m
      /\ mem_inv psegsUS m /\ stk psegsUS m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F)
      /\ (forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g)    
      /\ astr_okSU m.    

  Lemma AINV_minvc : forall F d s m c LA LBL, AINV F d s m c LA LBL -> MINVc F d s m c.
  Proof. intros F d s m c LA LBL H. exists LA, LBL. exact H. Qed.
  Lemma AINV_minv : forall F d s m c LA LBL, AINV F d s m c LA LBL -> MINV F d s m.
  Proof. intros F d s m c LA LBL H. exists c, LA, LBL. exact H. Qed.
  Lemma minvc_AINV : forall F d s m c, MINVc F d s m c -> exists LA LBL, AINV F d s m c LA LBL.
  Proof. intros F d s m c (LA & LBL & H). exists LA, LBL. exact H. Qed.

  #[local] Abbreviation AINVx := AINV.

   
  Lemma ainv_reframeL : forall F (d d' : DS) st m m' W (c c' : vmc) LA LBL,
    AINVx F d st m c LA LBL -> suactx_ok F ->
    munch W m m' -> wmono psegsUS m m' -> wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) -> mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d ->    
    AINVx F d' st m' c' LA LBL.
   
  Proof.
    intros F d d' st m m' W c c' LA LBL AI AOK MU WM WB MI' ST' V' REL' WF' EAR EHC EA EH ET EB EP EC ES EN EST.
     
    destruct AI as (V & REL & WF & CH & SC & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23 & ASTRm).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME in *.
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    unfold AINV.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WB| exact CE| exact ET].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split; [exact CB|].
    split. { unfold pws. rewrite EHC. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { rewrite ET. unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split. { rewrite ET. eapply sys_cells_frame; [exact SYS| exact MU| exact WM| exact WB| lia]. }
    split; [eapply sbufs_cellsSU_frame; [exact SB| exact MU| exact WM| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    split. { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia. }
    rewrite EH, EST. split; [exact G23|].    
    destruct ASTRm as (saK & CK & AOKK). exists saK. split; [| exact AOKK].    
    eapply rw_cells_transport; [exact CK| exact MU| exact WM| eapply wbelow_disjoint; [exact WB|]].
    replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity). unfold SU_SC_ASTR. cbn. lia.
  Qed.

  Lemma hs_rel_nth_error : forall hs cs i kd p n,
    hs_rel hp hs cs -> nth_error cs i = Some (kd, p, n) -> h_rel hp (nth i hs h_empty) (kd, p, n).
  Proof.
    intros hs cs i kd p n R E. pose proof (hs_rel_length _ _ _ R) as L.
    assert (Hi : (i < length cs)%nat) by (apply nth_error_Some; congruence).
    rewrite <- (nth_error_nth _ _ hzero E). apply hs_rel_nth; [exact R| lia].
  Qed.

  Lemma slot_factsL : forall F (d : DS) c m ps LA LBL i,
    vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> librep m d ps LA LBL -> 0 <= i < 16 ->
    exists kd p n, nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n)
      /\ kd = h_kind (nthN (Z.to_N i) (d_h d) h_empty) /\ hp (h_p (nthN (Z.to_N i) (d_h d) h_empty)) p /\ 0 <= p < 2^64
      /\ n = h_n (nthN (Z.to_N i) (d_h d) h_empty)
      /\ (kd = K_DEF <-> exists z ds, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_def z ds))
      /\ (kd = K_INF <-> exists z st, h_p (nthN (Z.to_N i) (d_h d) h_empty) = Some (ZO_inf z st))
      /\ (kd = 0 -> h_p (nthN (Z.to_N i) (d_h d) h_empty) = None)
      /\ 0 <= kd <= 64.
   
  Proof.
    intros F d c m ps LA LBL i REL WF LR IR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
    pose proof (hs_rel_length _ _ _ HS) as HL. pose proof (vw_h_len _ WF) as DL.
    destruct (nth_error (mv_h c) (Z.to_nat i)) as [[[kd p] n]|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    exists kd, p, n. split; [reflexivity|].
    pose proof (hs_rel_nth_error _ _ _ _ _ _ HS E) as HR. rewrite nthN_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
    destruct HR as (E1 & E2 & E3 & E4).
    assert (IN : In (nth (Z.to_nat i) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
    pose proof (proj1 (LR_KINDS m d ps LA LBL LR) _ IN) as (KD & KI & K0 & _).    
    pose proof (proj1 (Forall_forall _ _) (vw_h _ WF) _ IN) as [KR _].
    subst kd n. repeat (split; [first [assumption| reflexivity]|]). exact KR.
  Qed.    

   
  Lemma minvK_reframeL : forall F (d : DS) i st m m' W (c c' : vmc) LA LBL,
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> librep m d (pws c) LA LBL ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> stdout_ptr_cells m -> prelro_cells0 m ->
    TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->
    rauxv_ok m (ac_ab F) ->
    ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) /\ astr_okSU m) ->    
    suactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
    munch W m m' -> wmono psegsUS m m' -> wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) -> mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) (hclr i d) c' -> mv_arena c' = mv_arena c ->
    pws c' = set_nthN i (pws c) 0 -> (N.to_nat i < length (mv_h c))%nat ->
    MemInvSUKc librep hp F i (nthN i (pws c) 0) d st m' c' LA LBL.
   
  Proof.
    intros F d i st m m' W c c' LA LBL V REL WF CH SC HP CB LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX G23 AOK PEND CEND ABO MU WM WB MI' ST' V' REL' EAR PWSC IL.
     
    destruct G23 as [G23 ASTRm].    
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME in *.
    assert (PWR : set_nthN i (pws c') (nthN i (pws c) 0) = pws c).
    { rewrite PWSC, !set_nthN_set_nth, nthN_nth.
      assert (SR : forall {A} (l : list A) k v dd, (k < length l)%nat -> set_nth k (set_nth k l v) (nth k l dd) = l).
      { intros A l. induction l as [|x l IH]; intros [|k] v dd H; cbn in *; try lia; [reflexivity|]. rewrite IH by lia. reflexivity. }
      apply SR. unfold pws. rewrite length_map. exact IL. }
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF|].
    split. { rewrite EAR. eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WB| exact CE| reflexivity].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split; [exact CB|].
    split. { rewrite PWR. apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split; [eapply aef_cells_frame; [exact AEF| exact MU| exact WM| exact WB| lia]|].
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [eapply sys_cells_frame; [exact SYS| exact MU| exact WM| exact WB| lia]|].
    split; [eapply sbufs_cellsSU_frame; [exact SB| exact MU| exact WM| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    split. { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia. }
    split; [exact G23|].    
    destruct ASTRm as (saK & CK & AOKK). exists saK. split; [| exact AOKK].    
    eapply rw_cells_transport; [exact CK| exact MU| exact WM| eapply wbelow_disjoint; [exact WB|]].
    replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity). unfold SU_SC_ASTR. cbn. lia.
  Qed.
End FrCore.
