(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import towrite_proof_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import zinl_grantO_r2 dsl_zalloc_spec_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require zalloc_siteA_r2.
Import zalloc_siteA_r2 (zgrow_c, zsite_common).    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require zalloc_siteA_r2_proof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_minv.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma zgrow_rel : forall hp PAY CFG (d : DS) c p A t,
  vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (zgrant d p t) (zgrow_c c A t).
 
  Proof.
  intros hp PAY CFG d c p A t REL. pose proof REL as RR. unfold vm_rel in RR |- *. unfold zgrant, zgrow_c. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
  repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption. lia.
Qed.    

Lemma zgrow_wf : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= 4194304 -> vm_wf (zgrant d p t).
Proof. intros d p t WF T0 TL. destruct WF; constructor; unfold zgrant; dvcbn; try assumption. lia. Qed.

Lemma zgrant_fields : forall (d : DS) p t,
  d_arena (zgrant d p t) = (p, t) :: d_arena d /\ d_h (zgrant d p t) = d_h d /\ d_t (zgrant d p t) = d_t d /\ d_blocks (zgrant d p t) = d_blocks d
  /\ d_prog (zgrant d p t) = d_prog d /\ d_cfg (zgrant d p t) = d_cfg d /\ d_sched32 (zgrant d p t) = d_sched32 d /\ d_alloc_n (zgrant d p t) = d_alloc_n d
  /\ d_live (zgrant d p t) = d_live d + t /\ d_pc (zgrant d p t) = d_pc d /\ d_fe (zgrant d p t) = d_fe d /\ d_out_bytes (zgrant d p t) = d_out_bytes d
  /\ d_rng (zgrant d p t) = d_rng d.
Proof. intros d p t. unfold zgrant. dvcbn. repeat split; reflexivity. Qed.

Lemma zgrant_dinv : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> d_live d + t <= 4194304 -> dinv (zgrant d p t).
 
  Proof.
  intros d p t [W L A H0 HB HI] T TL. pose proof (vw_live _ W) as RL.
  constructor; unfold zgrant; dvcbn; try assumption.
  - apply zgrow_wf; [exact W| lia| exact TL].
  - rewrite L. change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - constructor; [cbn; lia| exact A].
Qed.    

Section Sites.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_ARENA : LR_ARENA_lawSU librep.
  Hypothesis MALLOC : rmalloc_stmt_e.
  Hypothesis TW : towrite_stmt.
  #[local] Abbreviation MINVC := (MemInvSUc librep hp).

   
   
  Lemma arena_chain_keep : forall m m' head ar LA,
    (forall b A cs, In b LA -> blk_addr b <= A -> A + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegsUS m A cs -> rw_cells psegsUS m' A cs) ->
    arena_chain psegsUS m head ar LA -> arena_chain psegsUS m' head ar LA.
  Proof.
    intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
    repeat (split; [first [reflexivity| assumption]|]). exists next. split.
    - apply (K (b, A, t) A); [left; reflexivity| cbn; lia| cbn; lia| exact RC].
    - apply IH; [| exact CH']. intros b0 A0 cs Hb. apply K. right. exact Hb.
  Qed.

   
  Lemma librep_grow : forall m m' (d d' : DS) c c' LA LBL p A t st L,
    librep m d (pws c) LA LBL -> arena_blocks_of d LA -> RHEAP st L m -> (forall b, In b LA \/ In b LBL -> In b L) ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    d_arena d' = (p, t) :: d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> mv_h c' = mv_h c ->
    librep m' d' (pws c') ((p, A, t) :: LA) LBL.
  Proof.
    intros m m' d d' c c' LA LBL p A t st L LR ABO HP INL EQ EA EH ET EB EHV.
    unfold pws. rewrite EHV. fold (pws c).
    apply (LR_ARENA m' d' (pws c) LA LBL d p A t EA EH ET EB).
    apply (LR_FRAME m m' d (pws c) LA LBL LR EQ ABO).
  Qed.

   
  Lemma presSU_of_rpresV : forall F st L m m' sp,
    RHEAP st (ac_lb F ++ L) m -> rpres (ac_lb F ++ L) sp (vwin_al (ac_sp F + SU_V_OFF)) m m' ->
    sp <= ac_sp F - SU_DS_FRAME -> ATOP <= ac_sp F - SU_DS_FRAME ->
    presSU F (winVSU F) m m'.
   
  Proof.
    intros F st L m m' sp HP PR SPS CE a Ha HC. pose proof ATOP_lo as AL. apply PR; [exact Ha| |].
    - destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; lia| right; right; destruct HC as (b & Hb & Hr); exists b; split; [apply in_or_app; left; exact Hb| exact Hr]| right; left].
      unfold plib_wSU, ralloc_static, GLOBALS_TOP, PRELRO_LO in *. split; [lia|]. intros R. apply NU. right; left. exact R.
    - intros Xa. unfold pclientSU, winVSU, vwin_al, plib_wSU, GLOBALS_TOP, PRELRO_LO, SU_V_OFF, SU_DS_FRAME in *.
      destruct HC as [[H1 H2]|[HC|[HC NU]]].
      + clear -H1 H2 Xa AL CE. lia.
      + destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
        clear -Hr Q1 Q4 Q5 Xa AL CE. lia.
      + clear -HC NU Xa AL CE. lia.
  Qed.

   
   
  

  Definition zallocA_post (F : actxSU) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem) (sp n : Z)
      (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32) (x1 : word)
      : bool * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR x1 (wz sp) x3 (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR (ret_pc x1) fc None m' (seg_rom psegsUS)
      /\ zsite_common F st st' d LA LBL sp m m' (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))
      /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried
      /\ TrampSysStmtSU.sys_cells m' (DslZlibS.zt_sys (d_t d)) /\ sbufs_cellsSU m'
      /\ match r with
         | (false, d') => d' = d /\ a0 = wz 0 /\ VAT psegsUS m' (ac_sp F + SU_V_OFF) c /\ arena_chain psegsUS m' (mv_arena c) (d_arena d) LA
                          /\ scratch_ok m' d LA /\ RHEAP st' (ac_lb F ++ LA ++ LBL) m' /\ librep m' d (pws c) LA LBL
         | (true, d') => exists (p : bptr) (A : Z),
             d' = zgrant d p (16 + n) /\ a0 = wz (A + 16) /\ rblock_range A (16 + n) /\ d_live d + (16 + n) <= 4194304
             /\ VAT psegsUS m' (ac_sp F + SU_V_OFF) (zgrow_c c A (16 + n)) /\ vm_rel hp (ac_pay F) (ac_cfg F) d' (zgrow_c c A (16 + n)) /\ vm_wf d'
             /\ arena_chain psegsUS m' A (d_arena d') ((p, A, 16 + n) :: LA) /\ scratch_ok m' d' ((p, A, 16 + n) :: LA)
             /\ RHEAP st' (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL) m' /\ librep m' d (pws c) LA LBL
             /\ rw_cells psegsUS m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
         end.

  Lemma zalloc_siteP : forall F (d : DS) st m c LA LBL (sp n : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F ->
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> librep m d (pws c) LA LBL ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> stdout_ptr_cells m -> prelro_cells0 m ->
    TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->
    mem_inv psegsUS m -> rauxv_ok m (ac_ab F) ->
    stk psegsUS m (ac_lo F) sp -> ac_lo F + ZALLOC_STACK <= sp -> sp <= ac_sp F - SU_DS_FRAME -> sp mod 16 = 0 ->
    0 <= n <= 65536 -> frm0 fc ->
    implM psegsUS (@DslPrimD.dsl_zalloc PState bptr DslZlibS.zt DslZlibS.zobj raw_malloc DslZlib.Lz (Z.to_N n) d) st
          (zallocA_post F d st c LA LBL m sp n x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1)
          (MS (mkR x1 (wz sp) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) (wz n) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              FR (wz U_DSL_ZALLOC) fc None m (seg_rom psegsUS)).
  

  Proof using LR_FRAME LR_VM LR_ARENA MALLOC TW.
    intros F d st m c LA LBL sp n FR fc x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      x28 x29 x30 x31 AOK V REL WF CH SCR HP C6 LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI AUX ST LOZ SPS SP16 NR FRM.
    eapply implMD_mono.
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.zalloc_siteA_r2_proof.zalloc_siteA_r2_proof librep hp
               LR_FRAME LR_VM LR_ARENA MALLOC TW F d st m c LA LBL sp n FR fc x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18
               x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK V REL WF CH SCR HP C6 LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP
               UR SYS SB MEMI AUX ST LOZ SPS SP16 NR FRM). }
    cbv beta. intros r st' ms' (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & EMS & ZC & C6' & CASE).
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m'.
    pose proof ZC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SYS' & SB' & _).
    exact (conj EMS (conj ZC (conj C6' (conj SYS' (conj SB' CASE))))).
  Qed.

   
   
   
  Definition wgrow (W : list (Z * Z)) (lo sp vA A n : Z) : Prop :=
    Forall (fun iv : Z * Z => (lo <= fst iv /\ snd iv <= sp) \/ (vA <= fst iv /\ snd iv <= vA + VSIZE) \/ (A + 16 <= fst iv /\ snd iv <= A + 16 + n)) W.

  Lemma wgrow_outside : forall W lo sp vA A n x,
    wgrow W lo sp vA A n -> (x < lo \/ sp <= x) -> ~ (vA <= x < vA + VSIZE) -> ~ (A + 16 <= x < A + 16 + n) -> outside W x.
  Proof.
    intros W lo sp vA A n x WG H1 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
    inversion WG as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
  Qed.
  Lemma wgrow_disjoint : forall W lo sp vA A n B k,
    wgrow W lo sp vA A n -> (B + k <= lo \/ sp <= B) -> (B + k <= vA \/ vA + VSIZE <= B) -> (B + k <= A + 16 \/ A + 16 + n <= B) -> disjoint_from W B k.
  Proof.
    intros W lo sp vA A n B k WG H1 H2 H3. induction W as [|[l h] W IH]; cbn; [exact I|].
    inversion WG as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
  Qed.

  Lemma minvc_close_growP : forall F (d d2 : DS) st st1 m m1 m2 W (c c2 : vmc) LA LBL (p : bptr) (A n sp : Z),
    suactx_ok F ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
     
    zsite_common F st st1 d LA LBL sp m m1 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> sp <= ac_sp F ->
    arena_chain psegsUS m1 A (d_arena (zgrant d p (16 + n))) ((p, A, 16 + n) :: LA) -> scratch_ok m1 (zgrant d p (16 + n)) ((p, A, 16 + n) :: LA) ->
    RHEAP st1 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL) m1 -> Malloc.c_brk (Malloc.s_ctx (ps_m st1)) <> Malloc.BrkUntried ->
    librep m1 d (pws c) LA LBL -> rblock_range A (16 + n) -> 0 <= n ->
    TrampSysStmtSU.sys_cells m1 (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m1 ->
    ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) /\ astr_okSU m1) ->    
     
    munch W m1 m2 -> wmono psegsUS m1 m2 -> wgrow W (ac_lo F) sp (ac_sp F + SU_V_OFF) A n ->
    mem_inv psegsUS m2 -> stk psegsUS m2 (ac_lo F) (ac_sp F) ->
    VAT psegsUS m2 (ac_sp F + SU_V_OFF) c2 -> vm_rel hp (ac_pay F) (ac_cfg F) d2 c2 -> vm_wf d2 -> mv_arena c2 = A -> mv_h c2 = mv_h c ->
    d_arena d2 = (p, 16 + n) :: d_arena d -> d_h d2 = d_h d -> d_t d2 = d_t d -> d_blocks d2 = d_blocks d ->
    d_prog d2 = d_prog d -> d_cfg d2 = d_cfg d -> d_sched32 d2 = d_sched32 d -> d_alloc_n d2 = d_alloc_n d -> d_steps d2 = d_steps d ->    
    MINVC F d2 st1 m2 c2.
   
  Proof.
    intros F d d2 st st1 m m1 m2 W c c2 LA LBL p A n sp AOK IB1 IB2 IB3 ZC SPS CH1 SCR1 HP1 CB1 LR1 BR N0 SYS1 SB1 G23
           MU WM WG MI2 ST2 V2 REL2 WF2 EAR EHV EA EH ET EB EP EC ES EN EST.
    destruct G23 as [G23 ASTRK].
     
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME in *. unfold VSIZE in WG. pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    destruct ZC as (MI1 & ST1 & ERR1 & AUX1 & SOE & AEF1 & SO1 & PAY1 & CFG1 & UP1 & UR1 & FRK & PR1 & ZP1).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (zgrant_fields d p (16 + n)) as (EA1 & _). rewrite EA1 in CH1. cbn [arena_chain] in CH1.
    destruct CH1 as (_ & _ & _ & AP & TR & next & HC & CH1').
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH1').
     
    assert (TBLK : forall b0 A0 cs, In b0 (LA ++ LBL) -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
                   rw_cells psegsUS m1 A0 cs -> rw_cells psegsUS m2 A0 cs).
    { intros b0 A0 cs Hb B1 B2 H.
      assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)).
      { apply in_or_app; right. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
      assert (NE : blk_id (p, A, 16 + n) <> blk_id b0).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP1) as ND.
        intros E.
        rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND. inversion ND as [|x l NI ND']; subst.
        apply NI. rewrite E. apply in_map. exact Hb. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP1 ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) HbL NE) as DJ.
      cbn in DJ.
      eapply rw_cells_transport; [exact H| exact MU| exact WM|].
      eapply wgrow_disjoint; [exact WG| lia| lia| lia]. }
    #[local] Ltac img WG := eapply wgrow_disjoint; [exact WG| cbn; lia| cbn; lia| cbn; lia].
    exists ((p, A, 16 + n) :: LA), LBL.
    split; [exact V2|]. split; [exact REL2|]. split; [exact WF2|].
    split. { rewrite EAR, EA. cbn [arena_chain].
             split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact AP|]. split; [exact TR|]. exists next. split.
             - eapply rw_cells_transport; [exact HC| exact MU| exact WM| img WG].
             - eapply arena_chain_keep; [| exact CH1']. intros b0 A0 cs Hb Ba Bb H. apply (TBLK b0); [apply in_or_app; left; exact Hb| exact Ba| exact Bb| exact H]. }
    split. { pose proof SCR1 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
             pose proof (zgrant_fields d p (16 + n)) as (_ & _ & ET1 & _). rewrite ET1 in T1, T2, T3, T4.
             unfold scratch_ok. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
             exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
             assert (INL : forall b0, In b0 [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b0 (LA ++ LBL)).
             { intros b0 Hb. apply in_or_app. left. destruct LA0 as [|x LA0']; cbn in ELA.
               - injection ELA as E1 E2 E3 E4. rewrite E4. exact Hb.
               - injection ELA as E1 E2. rewrite E2. apply in_or_app. right. right. exact Hb. }
             split; [eapply rw_cells_transport; [exact SCC| exact MU| exact WM| unfold PDSL_STATICS; img WG]|].
             split. { apply (TBLK (p1, A1, 8208)); [apply INL; cbn; tauto| cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 8192 j1])) with 8192; cbn [blk_addr blk_size fst snd]; lia| exact J1]. }
             split. { apply (TBLK (p2, A2, 16400)); [apply INL; cbn; tauto| cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 16384 j2])) with 16384; cbn [blk_addr blk_size fst snd]; lia| exact J2]. }
             apply (TBLK (p3, A3, 32784)); [apply INL; cbn; tauto| cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 32768 j3])) with 32768; cbn [blk_addr blk_size fst snd]; lia| exact J3]. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP1| exact MU| exact WM|].
             eapply Forall_impl; [| exact WG]. intros [l h] X. unfold rclient_write_ok. cbn [fst snd] in X |- *.
             destruct X as [X|[X|X]]; [left; lia| left; lia| right; right]. exists (p, A, 16 + n). split; [apply in_or_app; right; apply in_or_app; left; left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]. }
    split; [exact CB1|].
    split. { eapply (librep_grow m1 m2 d d2 c c2 LA LBL p A (16 + n) st1 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL) LR1 ABO HP1); try assumption.
             - intros b0 Hb. apply in_or_app; right. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb].
             - intros a Ha. apply MU. unfold PLIB_W_LO, PLIB_W_HI in Ha.
               assert (R : 0 <= a < 2^64 /\ ((exists b0, In b0 (LA ++ LBL) /\ blk_addr b0 <= a < blk_addr b0 + blk_size b0) \/ AddrUS.d_fa_n <= a < AddrUS.d_environ)).
               { destruct Ha as [(b0 & Hb & Hr)|[(b0 & Hb & Hr)|Ha]].
                 - assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
                   split; [lia|]. left. exists b0. split; [apply in_or_app; right; exact Hb| exact Hr].
                 - apply In_lib_arena in Hb. assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; right; exact Hb).
                   pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
                   split; [lia|]. left. exists b0. split; [apply in_or_app; left; exact Hb| exact Hr].
                 - split; [lia|]. right. exact Ha. }
               destruct R as [Ra R]. rewrite wa_unsigned by lia.
               destruct R as [(b0 & Hb & Hr)|R].
               + pose proof (TBLK b0 a [] Hb ltac:(lia) ltac:(cbn; lia)) as X.
                  
                 assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)).
                 { apply in_or_app; right. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
                 assert (NE : blk_id (p, A, 16 + n) <> blk_id b0).
                 { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP1) as ND. intros E.
                   rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND. inversion ND as [|x l NI ND']; subst.
                   apply NI. rewrite E. apply in_map. exact Hb. }
                 pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP1 ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) HbL NE) as DJ.
                 cbn in DJ. eapply wgrow_outside; [exact WG| lia| lia| lia].
               + eapply wgrow_outside; [exact WG| lia| lia| lia]. }
    split. { unfold aef_cells in AEF1 |- *. rewrite EC, ES, EN. destruct AEF1 as (Q1 & Q2 & Q3 & rest & LRr & Q4). unfold PAEF_BLOCK, PAEF_EXT in *.
             split; [eapply rw_cells_transport; [exact Q1| exact MU| exact WM| img WG]|].
             split; [eapply rw_cells_transport; [exact Q2| exact MU| exact WM| img WG]|].
             split; [eapply rw_cells_transport; [exact Q3| exact MU| exact WM| img WG]|].
             exists rest. split; [exact LRr|]. eapply rw_cells_transport; [exact Q4| exact MU| exact WM|].
             change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096. img WG. }
    split. { destruct SO1 as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6). exists flags, mode, tail, bufbytes.
             split; [eapply rw_cells_transport; [exact F1| exact MU| exact WM| img WG]|]. split; [exact F2|].
             split; [eapply rw_cells_transport; [exact F3| exact MU| exact WM| change (Z.of_nat (cells_size [CB 1024 bufbytes])) with 1024; img WG]| auto]. }
    assert (TB : forall A0 bs, bytes_at psegsUS m1 A0 bs -> blk_addr (ac_buf F) <= A0 -> A0 + Z.of_nat (length bs) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
                 bytes_at psegsUS m2 A0 bs).
    { intros A0 bs H B1 B2.
      assert (NE : blk_id (p, A, 16 + n) <> blk_id (ac_buf F)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP1) as ND. intros E. symmetry in E.
        exact (PA_minv.nodup_map_split blk_id (ac_lb F) (((p, A, 16 + n) :: LA) ++ LBL) (ac_buf F) (p, A, 16 + n) ND INB ltac:(apply in_or_app; left; left; reflexivity) E). }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP1 ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)
                    ltac:(apply in_or_app; left; exact INB) NE) as DJ. cbn in DJ.
      eapply bytes_at_transport; [exact H| exact MU|]. eapply wgrow_disjoint; [exact WG| lia| lia| lia]. }
    split. { rewrite EP. apply (TB _ _ PAY1); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    split. { rewrite EC. apply (TB _ _ CFG1); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    rewrite EP, EC. split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { rewrite ET. unfold RERRNO in *. eapply rw_cells_transport; [exact ERR1| exact MU| exact WM| img WG]. }
    split. { destruct UP1 as [U1 U2]. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *.
             split; [eapply rw_cells_transport; [exact U1| exact MU| exact WM| img WG]| eapply rw_cells_transport; [exact U2| exact MU| exact WM| img WG]]. }
    split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. rewrite <- (UR1 a Ha). apply MU. unfold wz. rewrite unsigned_lit by lia.
             eapply wgrow_outside; [exact WG| lia| lia| lia]. }
     
    split. { rewrite ET. set (z := DslZlibS.zt_sys (d_t d)) in *. unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in SYS1 |- *.
             destruct SYS1 as (S1 & S2 & S3 & S4 & (junk & S5) & SWF).
             pose proof SWF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
             assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
             { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
             assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
             { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
             unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
             split; [| split; [| split; [| split; [| split]]]].
             - eapply rw_cells_transport; [exact S1| exact MU| exact WM| img WG].
             - eapply rw_cells_transport; [exact S2| exact MU| exact WM|].
               rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. img WG.
             - eapply rw_cells_transport; [exact S3| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity. img WG.
             - eapply rw_cells_transport; [exact S4| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity). img WG.
             - exists junk. eapply rw_cells_transport; [exact S5| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 by reflexivity. img WG.
             - exact SWF. }
    split. { destruct SB1 as ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)). unfold sbufs_cellsSU. unfold SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
             split; [| split; [| split]].
             - exists io. eapply rw_cells_transport; [exact B1| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity). img WG.
             - exists fb. eapply rw_cells_transport; [exact B2| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). img WG.
             - exists sa. eapply rw_cells_transport; [exact B3| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). img WG.
             - exists sw. eapply rw_cells_transport; [exact B4| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). img WG. }
    split; [exact MI2|]. split; [exact ST2|].
    split. { eapply rauxv_ok_frame; [exact AUX1| exact MU| exact WM|].
             eapply Forall_impl; [| exact WG]. intros [l h] X. unfold VSIZE in X. cbn [fst snd] in X |- *. unfold RAUXV_CELL. lia. }
    split. { rewrite EH, EST. exact G23. }    
    destruct ASTRK as (saK & CK & AOKK). exists saK. split; [| exact AOKK]. unfold SU_SC_ASTR in CK |- *.    
    eapply rw_cells_transport; [exact CK| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity). img WG.
  Qed.

  

  Lemma minvc_close_growP_NL : forall F (d d2 : DS) st st1 m m1 m2 W (c c2 : vmc) LA LBL (p : bptr) (A n sp : Z),
    suactx_ok F ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
     
    zsite_common F st st1 d LA LBL sp m m1 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> sp <= ac_sp F ->
    arena_chain psegsUS m1 A (d_arena (zgrant d p (16 + n))) ((p, A, 16 + n) :: LA) -> scratch_ok m1 (zgrant d p (16 + n)) ((p, A, 16 + n) :: LA) ->
    RHEAP st1 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL) m1 -> Malloc.c_brk (Malloc.s_ctx (ps_m st1)) <> Malloc.BrkUntried ->
    rblock_range A (16 + n) -> 0 <= n ->
    TrampSysStmtSU.sys_cells m1 (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m1 ->
    ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) /\ astr_okSU m1) ->    
     
    munch W m1 m2 -> wmono psegsUS m1 m2 -> wgrow W (ac_lo F) sp (ac_sp F + SU_V_OFF) A n ->
    mem_inv psegsUS m2 -> stk psegsUS m2 (ac_lo F) (ac_sp F) ->
    VAT psegsUS m2 (ac_sp F + SU_V_OFF) c2 -> vm_rel hp (ac_pay F) (ac_cfg F) d2 c2 -> vm_wf d2 -> mv_arena c2 = A -> mv_h c2 = mv_h c ->
    d_arena d2 = (p, 16 + n) :: d_arena d -> d_h d2 = d_h d -> d_t d2 = d_t d -> d_blocks d2 = d_blocks d ->
    d_prog d2 = d_prog d -> d_cfg d2 = d_cfg d -> d_sched32 d2 = d_sched32 d -> d_alloc_n d2 = d_alloc_n d -> d_steps d2 = d_steps d ->    
    MemInvSUcNL hp F d2 st1 m2 c2 ((p, A, 16 + n) :: LA) LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d2))).
   
  Proof using.
    intros F d d2 st st1 m m1 m2 W c c2 LA LBL p A n sp AOK IB1 IB2 IB3 ZC SPS CH1 SCR1 HP1 CB1 BR N0 SYS1 SB1 G23
           MU WM WG MI2 ST2 V2 REL2 WF2 EAR EHV EA EH ET EB EP EC ES EN EST.
    destruct G23 as [G23 ASTRK].
     
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME in *. unfold VSIZE in WG. pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    destruct ZC as (MI1 & ST1 & ERR1 & AUX1 & SOE & AEF1 & SO1 & PAY1 & CFG1 & UP1 & UR1 & FRK & PR1 & ZP1).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (zgrant_fields d p (16 + n)) as (EA1 & _). rewrite EA1 in CH1. cbn [arena_chain] in CH1.
    destruct CH1 as (_ & _ & _ & AP & TR & next & HC & CH1').
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH1').
     
    assert (TBLK : forall b0 A0 cs, In b0 (LA ++ LBL) -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
                   rw_cells psegsUS m1 A0 cs -> rw_cells psegsUS m2 A0 cs).
    { intros b0 A0 cs Hb B1 B2 H.
      assert (HbL : In b0 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL)).
      { apply in_or_app; right. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
      assert (NE : blk_id (p, A, 16 + n) <> blk_id b0).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP1) as ND.
        intros E.
        rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND. inversion ND as [|x l NI ND']; subst.
        apply NI. rewrite E. apply in_map. exact Hb. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP1 ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) HbL NE) as DJ.
      cbn in DJ.
      eapply rw_cells_transport; [exact H| exact MU| exact WM|].
      eapply wgrow_disjoint; [exact WG| lia| lia| lia]. }
    unfold MemInvSUcNL.
    split; [exact V2|]. split; [exact REL2|]. split; [exact WF2|].
    split. { rewrite EAR, EA. cbn [arena_chain].
             split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact AP|]. split; [exact TR|]. exists next. split.
             - eapply rw_cells_transport; [exact HC| exact MU| exact WM| img WG].
             - eapply arena_chain_keep; [| exact CH1']. intros b0 A0 cs Hb Ba Bb H. apply (TBLK b0); [apply in_or_app; left; exact Hb| exact Ba| exact Bb| exact H]. }
    split. { pose proof SCR1 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
             pose proof (zgrant_fields d p (16 + n)) as (_ & _ & ET1 & _). rewrite ET1 in T1, T2, T3, T4.
             unfold scratch_ok. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
             exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
             assert (INL : forall b0, In b0 [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b0 (LA ++ LBL)).
             { intros b0 Hb. apply in_or_app. left. destruct LA0 as [|x LA0']; cbn in ELA.
               - injection ELA as E1 E2 E3 E4. rewrite E4. exact Hb.
               - injection ELA as E1 E2. rewrite E2. apply in_or_app. right. right. exact Hb. }
             split; [eapply rw_cells_transport; [exact SCC| exact MU| exact WM| unfold PDSL_STATICS; img WG]|].
             split. { apply (TBLK (p1, A1, 8208)); [apply INL; cbn; tauto| cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 8192 j1])) with 8192; cbn [blk_addr blk_size fst snd]; lia| exact J1]. }
             split. { apply (TBLK (p2, A2, 16400)); [apply INL; cbn; tauto| cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 16384 j2])) with 16384; cbn [blk_addr blk_size fst snd]; lia| exact J2]. }
             apply (TBLK (p3, A3, 32784)); [apply INL; cbn; tauto| cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 32768 j3])) with 32768; cbn [blk_addr blk_size fst snd]; lia| exact J3]. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP1| exact MU| exact WM|].
             eapply Forall_impl; [| exact WG]. intros [l h] X. unfold rclient_write_ok. cbn [fst snd] in X |- *.
             destruct X as [X|[X|X]]; [left; lia| left; lia| right; right]. exists (p, A, 16 + n). split; [apply in_or_app; right; apply in_or_app; left; left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]. }
    split; [exact CB1|].
    split. { unfold aef_cells in AEF1 |- *. rewrite EC, ES, EN. destruct AEF1 as (Q1 & Q2 & Q3 & rest & LRr & Q4). unfold PAEF_BLOCK, PAEF_EXT in *.
             split; [eapply rw_cells_transport; [exact Q1| exact MU| exact WM| img WG]|].
             split; [eapply rw_cells_transport; [exact Q2| exact MU| exact WM| img WG]|].
             split; [eapply rw_cells_transport; [exact Q3| exact MU| exact WM| img WG]|].
             exists rest. split; [exact LRr|]. eapply rw_cells_transport; [exact Q4| exact MU| exact WM|].
             change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096. img WG. }
    split. { destruct SO1 as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6). exists flags, mode, tail, bufbytes.
             split; [eapply rw_cells_transport; [exact F1| exact MU| exact WM| img WG]|]. split; [exact F2|].
             split; [eapply rw_cells_transport; [exact F3| exact MU| exact WM| change (Z.of_nat (cells_size [CB 1024 bufbytes])) with 1024; img WG]| auto]. }
    assert (TB : forall A0 bs, bytes_at psegsUS m1 A0 bs -> blk_addr (ac_buf F) <= A0 -> A0 + Z.of_nat (length bs) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
                 bytes_at psegsUS m2 A0 bs).
    { intros A0 bs H B1 B2.
      assert (NE : blk_id (p, A, 16 + n) <> blk_id (ac_buf F)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP1) as ND. intros E. symmetry in E.
        exact (PA_minv.nodup_map_split blk_id (ac_lb F) (((p, A, 16 + n) :: LA) ++ LBL) (ac_buf F) (p, A, 16 + n) ND INB ltac:(apply in_or_app; left; left; reflexivity) E). }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP1 ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)
                    ltac:(apply in_or_app; left; exact INB) NE) as DJ. cbn in DJ.
      eapply bytes_at_transport; [exact H| exact MU|]. eapply wgrow_disjoint; [exact WG| lia| lia| lia]. }
    split. { rewrite EP. apply (TB _ _ PAY1); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    split. { rewrite EC. apply (TB _ _ CFG1); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    rewrite EP, EC. split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { rewrite ET. unfold RERRNO in *. eapply rw_cells_transport; [exact ERR1| exact MU| exact WM| img WG]. }
    split. { destruct UP1 as [U1 U2]. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *.
             split; [eapply rw_cells_transport; [exact U1| exact MU| exact WM| img WG]| eapply rw_cells_transport; [exact U2| exact MU| exact WM| img WG]]. }
    split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. rewrite <- (UR1 a Ha). apply MU. unfold wz. rewrite unsigned_lit by lia.
             eapply wgrow_outside; [exact WG| lia| lia| lia]. }
     
    split. { rewrite ET. set (z := DslZlibS.zt_sys (d_t d)) in *. unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in SYS1 |- *.
             destruct SYS1 as (S1 & S2 & S3 & S4 & (junk & S5) & SWF).
             pose proof SWF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
             assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
             { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
             assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
             { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
             unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
             split; [| split; [| split; [| split; [| split]]]].
             - eapply rw_cells_transport; [exact S1| exact MU| exact WM| img WG].
             - eapply rw_cells_transport; [exact S2| exact MU| exact WM|].
               rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. img WG.
             - eapply rw_cells_transport; [exact S3| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity. img WG.
             - eapply rw_cells_transport; [exact S4| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity). img WG.
             - exists junk. eapply rw_cells_transport; [exact S5| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 by reflexivity. img WG.
             - exact SWF. }
    split. { destruct SB1 as ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)). unfold sbufs_cellsSU. unfold SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
             split; [| split; [| split]].
             - exists io. eapply rw_cells_transport; [exact B1| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity). img WG.
             - exists fb. eapply rw_cells_transport; [exact B2| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). img WG.
             - exists sa. eapply rw_cells_transport; [exact B3| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). img WG.
             - exists sw. eapply rw_cells_transport; [exact B4| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). img WG. }
    split; [exact MI2|]. split; [exact ST2|].
    split. { eapply rauxv_ok_frame; [exact AUX1| exact MU| exact WM|].
             eapply Forall_impl; [| exact WG]. intros [l h] X. unfold VSIZE in X. cbn [fst snd] in X |- *. unfold RAUXV_CELL. lia. }
    split. { rewrite EH, EST. exact G23. }    
    destruct ASTRK as (saK & CK & AOKK). exists saK. split; [| exact AOKK]. unfold SU_SC_ASTR in CK |- *.    
    eapply rw_cells_transport; [exact CK| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity). img WG.
  Qed.
End Sites.
