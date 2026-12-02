(*                        port of 11-15 D17b/DP/Sp/PA_zsite.v to the r2 vocabulary (Tr2/PSpFrame, Tr2/ArmStmtP,       's
   Tr2/Sp twins of P_aflag / PA_fr_lib / PA_lib / PA_minv / PA_model); zgrow_c / zsite_common / zgrant / vwin_al from the r2 sites
   zinl_grantO_r2 / zinl_mallocO_r2 (one copy,    ); the dsl_zalloc walk =          's proved dsl_zalloc_spec_r2_proof;
   V at SPF + 520 (4 literal(s) 536 -> 520). Lemma names unchanged. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.PA_zsite. *)
(*                     the P twin of                 lines 1-426 (the dsl_zalloc site from an arm and the re-packaging after the caller
   edited the fresh block: zalloc_siteP, minvc_close_growP), by mmap-port                   on that head (V 448 -> 496, frame 320 -> 304) plus hand fixes; machine call P_zalloc.P_dsl_zalloc_spec. *)
(* unit-d            (G2 ORIG_S, the zalloc site family): Orig/ edition r1 of the mover's twin (        ), by hand:
     - V is at SPF + 536 on the original (Orig/ PSpFrame.P_V_OFF): the twin's four literal [ac_sp F + 496] (presP_of_rpresV's
       statement; zalloc_siteP's call of P_dsl_zalloc_spec and its two client-view lines) become [ac_sp F + P_V_OFF] in the
       statement and [ac_sp F + 520] in the proof (after its [unfold P_V_OFF in *]);
     - [minvc_close_growP] takes [PCONSTS_any F m2] as ONE more premise, LAST (the Orig/ MemInvPc's 4th conjunct, the band).
   zalloc_siteP's statement is otherwise the twin's: the call is made at any 16-aligned sp in [lo + P_ZALLOC_STACK, SPF],
   which covers want_inf's frame (SPF - 64), want_def's (SPF - 80) and an arm's (SPF). NOT COMPILED. *)
(* [comment removed for export]












 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_mallocO_r2 zinl_grantO_r2 dsl_zalloc_spec_r2 dsl_zalloc_spec_r2_proof. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_lib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_minv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** pure facts about the granted allocation                          *)
(* ===================================================================== *)
(** V's cell record after a granted dsl_zalloc of total [t] at header address [A] *)
(*        r2: zgrow_c is zinl_grantO_r2.zgrow_c (one copy,    ) *)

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
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.
  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (* ------------------------------------------------------------------ *)
  (** *** the arena chain rides through anything that keeps the blocks of [LA] *)
  Lemma arena_chain_keep : forall m m' head ar LA,
    (forall b A cs, In b LA -> blk_addr b <= A -> A + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegs m A cs -> rw_cells psegs m' A cs) ->
    arena_chain psegs m head ar LA -> arena_chain psegs m' head ar LA.
  Proof.
    intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
    repeat (split; [first [reflexivity| assumption]|]). exists next. split.
    - apply (K (b, A, t) A); [left; reflexivity| cbn; lia| cbn; lia| exact RC].
    - apply IH; [| exact CH']. intros b0 A0 cs Hb. apply K. right. exact Hb.
  Qed.

  (** librep after the caller has edited the fresh block: frame at the OLD chain, then the block joins *)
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

  (** the client's view of an allocator call from an arm: nothing it may look at moved except V's arena/live words *)
  Lemma presP_of_rpresV : forall F st L m m' sp,
    RHEAP st (ac_lb F ++ L) m -> rpres (ac_lb F ++ L) sp (vwin_al (ac_sp F + P_V_OFF)) m m' -> sp <= ac_sp F -> ATOP <= ac_sp F ->
    presP F (winVP F) m m'.
  Proof.
    intros F st L m m' sp HP PR SPS CE a Ha HC. pose proof ATOP_lo as AL. apply PR; [exact Ha| |].
    - destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; lia| right; right; destruct HC as (b & Hb & Hr); exists b; split; [apply in_or_app; left; exact Hb| exact Hr]| right; left].
      unfold plib_w, ralloc_static, GLOBALS_TOP, PRELRO_LO in *. split; [lia|]. intros R. apply NU. right; left. exact R.
    - intros Xa. unfold pclient, winVP, vwin_al, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF in *.
      destruct HC as [[H1 H2]|[HC|[HC NU]]].
      + clear -H1 H2 Xa AL CE. lia.
      + destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
        clear -Hr Q1 Q4 Q5 Xa AL CE. lia.
      + clear -HC NU Xa AL CE. lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** dsl_zalloc from an arm                                          *)
  (** what every outcome leaves: the callee-independent pieces at the new memory, the caller's frames in [sp, SPF+496) intact *)
  (*        r2: zsite_common is zinl_grantO_r2.zsite_common (one copy,    ) *)

  Definition zallocA_post (F : actxP) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem) (sp n : Z)
      (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32) (x1 : word)
      : bool * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (errv' : word),
      ms' = MS (mkR x1 (wz sp) x3 (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR (ret_pc x1) fc None m' (seg_rom psegs)
      /\ zsite_common F st st' d LA LBL sp m m' errv'
      /\ match r with
         | (false, d') => d' = d /\ a0 = wz 0 /\ VAT psegs m' (ac_sp F + P_V_OFF) c /\ arena_chain psegs m' (mv_arena c) (d_arena d) LA
                          /\ scratch_ok m' d LA /\ RHEAP st' (ac_lb F ++ LA ++ LBL) m' /\ librep m' d (pws c) LA LBL
         | (true, d') => exists (p : bptr) (A : Z),
             d' = zgrant d p (16 + n) /\ a0 = wz (A + 16) /\ rblock_range A (16 + n) /\ d_live d + (16 + n) <= 4194304
             /\ VAT psegs m' (ac_sp F + P_V_OFF) (zgrow_c c A (16 + n)) /\ vm_rel hp (ac_pay F) (ac_cfg F) d' (zgrow_c c A (16 + n)) /\ vm_wf d'
             /\ arena_chain psegs m' A (d_arena d') ((p, A, 16 + n) :: LA) /\ scratch_ok m' d' ((p, A, 16 + n) :: LA)
             /\ RHEAP st' (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL) m' /\ librep m' d (pws c) LA LBL
             /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
         end.

  Lemma zalloc_siteP : forall F (d : DS) st m c LA LBL errv (sp n : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
    stk psegs m (ac_lo F) sp -> ac_lo F + P_ZALLOC_STACK <= sp -> sp <= ac_sp F -> sp mod 16 = 0 ->
    0 <= n <= 65536 -> frm0 fc ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N n) d) st
          (zallocA_post F d st c LA LBL m sp n x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1)
          (MS (mkR x1 (wz sp) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) (wz n) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              FR (wz P_DSL_ZALLOC) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros AOK V REL WF CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST LOZ SPS SP16 NR FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_ZALLOC_STACK, RMALLOC_STACK in *. unfold wz.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & _ & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & Erest).
    pose proof (vw_live _ WF) as RL.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    eapply implMD_mono.
    { eapply (dsl_zalloc_spec_r2_proof _ _ MALLOC DslZlib.Lz eq_refl eq_refl eq_refl sp (ac_sp F + 520) n (ac_lo F) (ac_ab F) c d st (ac_lb F ++ LA ++ LBL) m FR fc errv);
        [ exact V| exact WFC| clear - A16; Z.div_mod_to_equations; lia| lia| unfold VSIZE; lia
        | exact E26| rewrite E26; exact RL| lia| exact HP| exact AUX| lia| exact AB47| exact ST| exact CE| lia
        | unfold P_ZALLOC_STACK, RMALLOC_STACK; lia| exact SP16| exact ERR| exact MEMI| exact FRM ]. }
    cbv beta. intros [b d'] st' ms' PO. unfold P_dsl_zalloc_post in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & errv' & -> & MI' & ST' & ERR' & AUX' & SOE & ZP & CASE).
    (* the transports through the allocator call: client chunks outside V's arena/live words *)
    assert (T : forall A0 cs, rw_cells psegs m A0 cs -> rclient_range (ac_lb F ++ LA ++ LBL) sp A0 (Z.of_nat (cells_size cs)) ->
                (forall a, A0 <= a < A0 + Z.of_nat (cells_size cs) -> ~ vwin_al (ac_sp F + 520) a) -> rw_cells psegs m' A0 cs).
    { intros A0 cs H R NX. eapply rpres_rw_cells; [exact ZP| exact H| exact R| exact NX]. }
    #[local] Ltac crng := unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS,
                               PGOT_STDOUT, PSTDOUT_CONST; right; left; cbn; lia.
    #[local] Ltac nwin := unfold vwin_al, PDSL_STATICS, PAEF_BLOCK, PAEF_EXT, PGOT_STDOUT, PSTDOUT_CONST; cbn; intros; lia.
    assert (TBLK : forall b0 A0 cs, In b0 (LA ++ LBL) -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
                   rw_cells psegs m A0 cs -> rw_cells psegs m' A0 cs).
    { intros b0 A0 cs Hb B1 B2 H. assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & _).
      apply (T _ _ H); [right; right; exists b0; split; [exact HbL| lia]| unfold vwin_al; intros; lia]. }
    assert (COMMON : zsite_common F st st' d LA LBL sp m m' errv').
    { unfold zsite_common. split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|]. split; [exact SOE|].
      split. { destruct AEF as (AEF1 & AEF2 & AEF3 & rest & LRr & AEF4). unfold aef_cells.
               split; [apply (T _ _ AEF1); [crng| nwin]|]. split; [apply (T _ _ AEF2); [crng| nwin]|]. split; [apply (T _ _ AEF3); [crng| nwin]|].
               exists rest. split; [exact LRr|].
               assert (S4 : Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]) = 4096) by reflexivity.
               apply (T _ _ AEF4); rewrite S4; [crng| nwin]. }
      split. { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
               exists flags, mode, tail, bufbytes. split; [apply (T _ _ F1); [crng| nwin]|]. split; [exact F2|]. split; [apply (T _ _ F3); [crng| nwin]| auto]. }
      assert (TB : forall A0 bs, bytes_at psegs m A0 bs -> blk_addr (ac_buf F) <= A0 -> A0 + Z.of_nat (length bs) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
                   bytes_at psegs m' A0 bs).
      { intros A0 bs H B1 B2. eapply rpres_bytes_at; [exact ZP| exact H| right; right; exists (ac_buf F); split; [apply in_or_app; left; exact INB| lia]| unfold vwin_al; intros; lia]. }
      split. { apply (TB _ _ PAY); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
      split. { apply (TB _ _ CFG); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
      split. { destruct UP as [U1 U2]. split; [apply (T _ _ U1); [crng| nwin]| apply (T _ _ U2); [crng| nwin]]. }
      split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha.
               eapply rpres_none; [exact ZP| lia| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia| unfold vwin_al; lia| exact (UR a Ha)]. }
      split. { intros A0 cs H LO HI. unfold P_V_OFF in HI. apply (T _ _ H); [left; exact LO| unfold vwin_al; intros; lia]. }
      split. { eapply (presP_of_rpresV F st (LA ++ LBL) m m' sp); [exact HP| exact ZP| lia| lia]. }
      unfold P_V_OFF. exact ZP. }
    (* the statics' scratch pointers and the scratch contents ride through *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    assert (IN1 : In (p1, A1, 8208) (LA ++ LBL)) by (apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2 : In (p2, A2, 16400) (LA ++ LBL)) by (apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN3 : In (p3, A3, 32784) (LA ++ LBL)) by (apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (SCC' : rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))])
      by (apply (T _ _ SCC); [crng| nwin]).
    assert (J1' : rw_cells psegs m' (A1 + 16) [CB 8192 j1]).
    { apply (TBLK _ _ _ IN1); [cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 8192 j1])) with 8192; cbn [blk_addr blk_size fst snd]; lia| exact J1]. }
    assert (J2' : rw_cells psegs m' (A2 + 16) [CB 16384 j2]).
    { apply (TBLK _ _ _ IN2); [cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 16384 j2])) with 16384; cbn [blk_addr blk_size fst snd]; lia| exact J2]. }
    assert (J3' : rw_cells psegs m' (A3 + 16) [CB 32768 j3]).
    { apply (TBLK _ _ _ IN3); [cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 32768 j3])) with 32768; cbn [blk_addr blk_size fst snd]; lia| exact J3]. }
    assert (CH' : arena_chain psegs m' (mv_arena c) (d_arena d) LA).
    { eapply arena_chain_keep; [| exact CH]. intros b0 A0 cs Hb B1 B2 H. apply (TBLK b0); [apply in_or_app; left; exact Hb| exact B1| exact B2| exact H]. }
    assert (LR' : librep m' d (pws c) LA LBL).
    { apply (LR_FRAME m m' d (pws c) LA LBL LR); [| eapply arena_chain_blocks_of; exact CH].
      intros a Ha.
      assert (HR : 0 <= a < 2^64 /\ rclient_addr (ac_lb F ++ LA ++ LBL) sp a /\ ~ vwin_al (ac_sp F + 520) a).
      { unfold rclient_addr, vwin_al, ralloc_static, PLIB_W_LO, PLIB_W_HI, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *.
        destruct Ha as [Ha|[Ha|Ha]].
        - destruct Ha as (b0 & Hb & Hr). assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & _).
          split; [lia|]. split; [right; right; exists b0; split; [exact HbL| exact Hr]| lia].
        - destruct Ha as (b0 & Hb & Hr). apply In_lib_arena in Hb. assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & _).
          split; [lia|]. split; [right; right; exists b0; split; [exact HbL| exact Hr]| lia].
        - split; [lia|]. split; [right; left; lia| lia]. }
      destruct HR as (Ha' & RC & NV). exact (proj1 (ZP a Ha' RC NV)). }
    destruct b.
    - (* granted *)
      destruct CASE as (p & A & m2 & Ed & Ea0 & BR & LOK & HPR & MU & WM & HEAP' & BLK & V'). subst d'.
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      apply (proj1 (rw_cells_app psegs m' A [C8 (Z_to_bv 64 (mv_arena c)); C8 (Z_to_bv 64 (16 + n))] [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])) in BLK.
      destruct BLK as [BH BP]. cbn [cells_size csize Nat.add] in BP. replace (A + Z.of_nat 16) with (A + 16) in BP by lia.
      exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m', errv'.
      split; [subst a0; reflexivity|]. split; [exact COMMON|].
      exists p, A. split; [reflexivity|]. split; [exact Ea0|]. split; [exact BR|]. split; [rewrite <- E26; exact LOK|].
      split; [exact V'|]. split; [apply zgrow_rel; exact REL|]. split; [apply zgrow_wf; [exact WF| lia| rewrite <- E26; exact LOK]|].
      split. { pose proof (zgrant_fields d p (16 + n)) as (EA & _). rewrite EA. cbn [arena_chain].
               split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. exists (mv_arena c). split; [exact BH| exact CH']. }
      split. { unfold scratch_ok. pose proof (zgrant_fields d p (16 + n)) as (_ & _ & ET & _). rewrite ET.
               split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
               exists ((p, A, 16 + n) :: LA0), p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [rewrite ELA; reflexivity|].
               split; [exact SCC'|]. split; [exact J1'|]. split; [exact J2'| exact J3']. }
      split. { eapply RHEAP_perm; [exact HEAP'|]. apply Permutation_middle. }
      split; [exact LR'| exact BP].
    - (* refused *)
      destruct CASE as (WHY & Ed & Ea0 & MU & WM & HEAP' & V'). subst d'.
      exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m', errv'.
      split; [subst a0; reflexivity|]. split; [exact COMMON|].
      split; [reflexivity|]. split; [exact Ea0|]. split; [exact V'|]. split; [exact CH'|].
      split. { unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
               exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|]. split; [exact SCC'|]. split; [exact J1'|]. split; [exact J2'| exact J3']. }
      split; [exact HEAP'| exact LR'].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** re-packaging after the caller edited the fresh block            *)
  (** the edit footprint: pieces of the free stack below [sp], of V, of the fresh block's payload *)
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

  Lemma minvc_close_growP : forall F (d d2 : DS) st st1 m m1 m2 W (c c2 : vmc) LA LBL errv1 (p : bptr) (A n sp : Z),
    pactx_ok F ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    (* zalloc_siteP's granted outcome at m1 *)
    zsite_common F st st1 d LA LBL sp m m1 errv1 -> sp <= ac_sp F ->
    arena_chain psegs m1 A (d_arena (zgrant d p (16 + n))) ((p, A, 16 + n) :: LA) -> scratch_ok m1 (zgrant d p (16 + n)) ((p, A, 16 + n) :: LA) ->
    RHEAP st1 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL) m1 -> librep m1 d (pws c) LA LBL -> rblock_range A (16 + n) -> 0 <= n ->
    (* the edits *)
    munch W m1 m2 -> wmono psegs m1 m2 -> wgrow W (ac_lo F) sp (ac_sp F + P_V_OFF) A n ->
    mem_inv psegs m2 -> stk psegs m2 (ac_lo F) (ac_sp F) ->
    VAT psegs m2 (ac_sp F + P_V_OFF) c2 -> vm_rel hp (ac_pay F) (ac_cfg F) d2 c2 -> vm_wf d2 -> mv_arena c2 = A -> mv_h c2 = mv_h c ->
    d_arena d2 = (p, 16 + n) :: d_arena d -> d_h d2 = d_h d -> d_t d2 = d_t d -> d_blocks d2 = d_blocks d ->
    d_prog d2 = d_prog d -> d_cfg d2 = d_cfg d -> d_sched32 d2 = d_sched32 d -> d_alloc_n d2 = d_alloc_n d ->
    PCONSTS_any F m2 ->   (* Orig/ r1: the band at m2, LAST *)
    MINVC F d2 st1 m2 c2.
  Proof.
    intros F d d2 st st1 m m1 m2 W c c2 LA LBL errv1 p A n sp AOK IB1 IB2 IB3 ZC SPS CH1 SCR1 HP1 LR1 BR N0
           MU WM WG MI2 ST2 V2 REL2 WF2 EAR EHV EA EH ET EB EP EC ES EN BAND2.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *. unfold VSIZE in WG. pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    destruct ZC as (MI1 & ST1 & ERR1 & AUX1 & SOE & AEF1 & SO1 & PAY1 & CFG1 & UP1 & UR1 & FRK & PR1 & ZP1).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (zgrant_fields d p (16 + n)) as (EA1 & _). rewrite EA1 in CH1. cbn [arena_chain] in CH1.
    destruct CH1 as (_ & _ & _ & AP & TR & next & HC & CH1').
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH1').
    (* blocks of the old chain and of the library are disjoint from the fresh block and from the stack and V *)
    assert (TBLK : forall b0 A0 cs, In b0 (LA ++ LBL) -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
                   rw_cells psegs m1 A0 cs -> rw_cells psegs m2 A0 cs).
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
    exists ((p, A, 16 + n) :: LA), LBL, errv1.
    split; [exact V2|]. split; [exact REL2|]. split; [exact WF2|]. split; [exact BAND2|].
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
    split. { eapply (librep_grow m1 m2 d d2 c c2 LA LBL p A (16 + n) st1 (ac_lb F ++ ((p, A, 16 + n) :: LA) ++ LBL) LR1 ABO HP1); try assumption.
             - intros b0 Hb. apply in_or_app; right. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb].
             - intros a Ha. apply MU. unfold PLIB_W_LO, PLIB_W_HI in Ha.
               assert (R : 0 <= a < 2^64 /\ ((exists b0, In b0 (LA ++ LBL) /\ blk_addr b0 <= a < blk_addr b0 + blk_size b0) \/ AddrP.d_fa_n <= a < AddrP.d_environ)).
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
                 (* pointwise: use wgrow_outside with the block facts *)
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
    assert (TB : forall A0 bs, bytes_at psegs m1 A0 bs -> blk_addr (ac_buf F) <= A0 -> A0 + Z.of_nat (length bs) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
                 bytes_at psegs m2 A0 bs).
    { intros A0 bs H B1 B2.
      assert (NE : blk_id (p, A, 16 + n) <> blk_id (ac_buf F)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP1) as ND. intros E. symmetry in E.
        exact (nodup_map_split blk_id (ac_lb F) (((p, A, 16 + n) :: LA) ++ LBL) (ac_buf F) (p, A, 16 + n) ND INB ltac:(apply in_or_app; left; left; reflexivity) E). }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP1 ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)
                    ltac:(apply in_or_app; left; exact INB) NE) as DJ. cbn in DJ.
      eapply bytes_at_transport; [exact H| exact MU|]. eapply wgrow_disjoint; [exact WG| lia| lia| lia]. }
    split. { rewrite EP. apply (TB _ _ PAY1); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    split. { rewrite EC. apply (TB _ _ CFG1); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    rewrite EP, EC. split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO in *. eapply rw_cells_transport; [exact ERR1| exact MU| exact WM| img WG]. }
    split. { destruct UP1 as [U1 U2]. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *.
             split; [eapply rw_cells_transport; [exact U1| exact MU| exact WM| img WG]| eapply rw_cells_transport; [exact U2| exact MU| exact WM| img WG]]. }
    split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. rewrite <- (UR1 a Ha). apply MU. unfold wz. rewrite unsigned_lit by lia.
             eapply wgrow_outside; [exact WG| lia| lia| lia]. }
    split; [exact MI2|]. split; [exact ST2|].
    eapply rauxv_ok_frame; [exact AUX1| exact MU| exact WM|].
    eapply Forall_impl; [| exact WG]. intros [l h] X. unfold VSIZE in X. cbn [fst snd] in X |- *. unfold RAUXV_CELL. lia.
  Qed.

  (* ------------------------------------------------------------------ *)
  (** *** dsl_report(&V, what, rc, p, n) from inside dsl_step (sp = SPF-304) under the packaged relation: A_note.note_siteA's twin.
      The line is the kit's [report_line what rc p] clipped at 239 (it never is: <= 122 bytes); post = pf's [noteA_post]
      (registers of the arm frame kept, [MemInvPc] of vnote_d / vnote_vmc, frame cells, presP winVP, footprint [noteW_A]). *)
End Sites.
