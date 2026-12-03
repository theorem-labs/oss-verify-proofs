(*                       arm 27 (mutate) on r2 PLAIN, glue part 2: the GROW state.                   w2                       
   (GOPEN l.167, fresh_disjoint l.184, ainv_close_grow l.202) and P_fr_mut3.v (presP_of_grow l.255); wgrowP / wgrowP_outside /
   wgrowP_disjoint / arena_chain_keep / arena_chain_sizes (11-15 P_fr_mut2.v l.85-113) are       's       Tr2/Sp/P_fr_mut2 (    
   one copy; my local copies of r6/r7a are in attic/P_A27_G2.v.r7a). r2 changes: AINV =       's Tr2/Sp/P_fr_core.AINV; the band is PCONSTS's two cells
   (SPF+80, 184 bytes; SPF+272, 8 bytes); pactx_ok has 7 conjuncts (           C1); the arm_machP fields read are lr_frame and
   lr_arena (    names LR_FRAME, LR_ARENA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_fr_core P_fr_mut2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** 11-15 P_fr_mut.v l.559 (   ) *)
Lemma nodup_mid_ne {X Y} (f : X -> Y) : forall (l1 l2 : list X) x b, List.NoDup (map f (l1 ++ x :: l2)) -> In b (l1 ++ l2) -> f b <> f x.
Proof.
  intros l1 l2 x b ND IN E. revert ND IN. induction l1 as [|y l1 IH]; cbn; intros ND IN.
  - inversion ND as [|z l NIN ND']; subst. apply NIN. rewrite <- E. apply in_map. exact IN.
  - inversion ND as [|z l NIN ND']; subst. destruct IN as [<-|IN].
    + apply NIN. rewrite map_app. cbn. apply in_or_app. right. left. symmetry. exact E.
    + exact (IH ND' IN).
Qed.

Section ArmG2.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_ARENA : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
      d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL.

  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation AINVx := (AINV librep hp).

  (** what the arm holds between the copy's malloc and its first note (11-15 P_fr_mut2.GOPEN; r2 frame through P_V_OFF) *)
  Definition GOPEN (F : actxP) (dB d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) (errv : word) (p : bptr) (A n : Z) : Prop :=
      VAT psegs m (ac_sp F + P_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ PCONSTS_any F m
      /\ (exists next, rw_cells psegs m A [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 (n + 16))] /\ arena_chain psegs m next (d_arena dB) LA)
      /\ scratch_ok m dB LA
      /\ RHEAP s (ac_lb F ++ ((p, A, n + 16) :: LA) ++ LBL) m /\ librep m dB (pws c) LA LBL
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (ps_so s)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
      /\ rw_cells psegs m RERRNO [C4 errv] /\ stdout_ptr_cells m /\ prelro_cells0 m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F)
      /\ mv_arena c = A /\ 0 < A /\ 0 <= n <= 65536
      /\ d_arena d = (p, n + 16) :: d_arena dB /\ d_h d = d_h dB /\ d_t d = d_t dB /\ d_blocks d = d_blocks dB
      /\ d_prog d = d_prog dB /\ d_cfg d = d_cfg dB.

  (** blocks of the old lists are disjoint from the fresh block (11-15 P_fr_mut2.fresh_disjoint) *)
  Lemma fresh_disjoint : forall F s LA LBL m p A t b0,
    RHEAP s (ac_lb F ++ ((p, A, t) :: LA) ++ LBL) m -> In b0 (LA ++ LBL) \/ In b0 (ac_lb F) ->
    blk_addr b0 + blk_size b0 <= A \/ A + t <= blk_addr b0.
  Proof.
    intros F s LA LBL m p A t b0 HP Hb.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (HbL : In b0 (ac_lb F ++ ((p, A, t) :: LA) ++ LBL)).
    { destruct Hb as [Hb|Hb]; [| apply in_or_app; left; exact Hb].
      apply in_or_app; right. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
    assert (NE : blk_id (p, A, t) <> blk_id b0).
    { destruct Hb as [Hb|Hb].
      - intros E. rewrite map_app in ND. cbn [map app] in ND. apply List.NoDup_app_remove_l in ND. inversion ND as [|x l NI ND']; subst.
        apply NI. rewrite E. apply in_map. exact Hb.
      - intros E. exact (nodup_mid_ne blk_id (ac_lb F) (LA ++ LBL) (p, A, t) b0 ND ltac:(apply in_or_app; left; exact Hb) (eq_sym E)). }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity) HbL NE) as DJ.
    cbn in DJ. lia.
  Qed.

  (** closing the GROW state: the fresh block joins the representation (11-15 P_fr_mut2.ainv_close_grow) *)
  Lemma ainv_close_grow : forall F (dB d d2 : DS) st m m2 W (c c2 : vmc) LA LBL errv (p : bptr) (A n : Z),
    pactx_ok F -> GOPEN F dB d st m c LA LBL errv p A n ->
    munch W m m2 -> wmono psegs m m2 -> wgrowP W (ac_lo F) (ac_sp F) (ac_sp F + P_V_OFF) A n ->
    mem_inv psegs m2 -> stk psegs m2 (ac_lo F) (ac_sp F) ->
    VAT psegs m2 (ac_sp F + P_V_OFF) c2 -> vm_rel hp (ac_pay F) (ac_cfg F) d2 c2 -> vm_wf d2 -> mv_arena c2 = A -> mv_h c2 = mv_h c ->
    d_arena d2 = d_arena d -> d_h d2 = d_h d -> d_t d2 = d_t d -> d_blocks d2 = d_blocks d ->
    d_prog d2 = d_prog d -> d_cfg d2 = d_cfg d -> d_sched32 d2 = d_sched32 d -> d_alloc_n d2 = d_alloc_n d ->
    AINVx F d2 st m2 c2 ((p, A, n + 16) :: LA) LBL errv.
  Proof.
    intros F dB d d2 st m m2 W c c2 LA LBL errv p A n AOK GO MU WM WG MI2 ST2 V2 REL2 WF2 EAR EHV EA EH ET EB EP EC ES EN.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, VSIZE in *.
    destruct GO as (V1 & REL1 & WF1 & BAND1 & (next & HC & CH1) & SC1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB1 & IB2 & IB3 & ERR1 & UP1 & UR1 & MI1 & ST1 & AUX1
                     & EA1 & AP & NR & DA & DH & DT & DBL & DP & DC).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)) as (BA1 & BA2 & BA3 & BA4 & BA5).
    cbn [blk_addr blk_size fst snd] in BA1, BA2, BA3, BA4, BA5.
    assert (ABO : arena_blocks_of dB LA) by (eapply arena_chain_blocks_of; exact CH1).
    (* cells inside a block of the old lists survive *)
    assert (TBLK : forall b0 A0 cs, In b0 (LA ++ LBL) -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
                   rw_cells psegs m A0 cs -> rw_cells psegs m2 A0 cs).
    { intros b0 A0 cs Hb B1 B2 H.
      assert (HbL : In b0 (ac_lb F ++ ((p, A, n + 16) :: LA) ++ LBL)).
      { apply in_or_app; right. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
      pose proof (fresh_disjoint F st LA LBL m p A (n + 16) b0 HP1 (or_introl Hb)) as DJ.
      eapply rw_cells_transport; [exact H| exact MU| exact WM|]. eapply wgrowP_disjoint; [exact WG| lia| lia| lia]. }
    #[local] Ltac img WG := eapply wgrowP_disjoint; [exact WG| cbn; lia| cbn; lia| cbn; lia].
    unfold AINV.
    split; [exact V2|]. split; [exact REL2|]. split; [exact WF2|].
    split. { destruct BAND1 as (af & rp & BD1 & BD2). exists af, rp. unfold PCONSTS, P_BAND_OFF, P_PRIME_OFF in *. split.
             - eapply rw_cells_transport; [exact BD1| exact MU| exact WM| rewrite const_cells_size; img WG].
             - eapply rw_cells_transport; [exact BD2| exact MU| exact WM| img WG]. }
    split. { rewrite EAR, EA, DA. cbn [arena_chain].
             split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact AP|]. split; [lia|]. exists next. split.
             - eapply rw_cells_transport; [exact HC| exact MU| exact WM| img WG].
             - eapply arena_chain_keep; [| exact CH1]. intros b0 A0 cs Hb Ba Bb H. apply (TBLK b0); [apply in_or_app; left; exact Hb| exact Ba| exact Bb| exact H]. }
    split. { pose proof SC1 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
             unfold scratch_ok. rewrite ET, DT. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
             exists ((p, A, n + 16) :: LA0), p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [rewrite ELA; reflexivity|].
             assert (INL : forall b0, In b0 [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b0 (LA ++ LBL)).
             { intros b0 Hb. apply in_or_app. left. rewrite ELA. apply in_or_app. right. right. exact Hb. }
             split; [eapply rw_cells_transport; [exact SCC| exact MU| exact WM| unfold PDSL_STATICS; img WG]|].
             split. { apply (TBLK (p1, A1, 8208)); [apply INL; cbn; tauto| cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 8192 j1])) with 8192; cbn [blk_addr blk_size fst snd]; lia| exact J1]. }
             split. { apply (TBLK (p2, A2, 16400)); [apply INL; cbn; tauto| cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 16384 j2])) with 16384; cbn [blk_addr blk_size fst snd]; lia| exact J2]. }
             apply (TBLK (p3, A3, 32784)); [apply INL; cbn; tauto| cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 32768 j3])) with 32768; cbn [blk_addr blk_size fst snd]; lia| exact J3]. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP1| exact MU| exact WM|].
             eapply Forall_impl; [| exact WG]. intros [l h] X. unfold rclient_write_ok. cbn [fst snd] in X |- *.
             destruct X as [X|[X|X]]; [left; lia| left; lia| right; right]. exists (p, A, n + 16). split; [apply in_or_app; right; apply in_or_app; left; left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]. }
    split. { unfold pws. rewrite EHV. fold (pws c).
             apply (LR_ARENA m2 d2 (pws c) LA LBL dB p A (n + 16)); [rewrite EA; exact DA| rewrite EH; exact DH| rewrite ET; exact DT| rewrite EB; exact DBL|].
             apply (LR_FRAME m m2 dB (pws c) LA LBL LR1); [| exact ABO].
             intros a Ha. apply MU. unfold PLIB_W_LO, PLIB_W_HI in Ha.
             assert (R : 0 <= a < 2^64 /\ ((exists b0, In b0 (LA ++ LBL) /\ blk_addr b0 <= a < blk_addr b0 + blk_size b0) \/ PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [(b0 & Hb & Hr)|[(b0 & Hb & Hr)|Ha]].
               - assert (HbL : In b0 (ac_lb F ++ ((p, A, n + 16) :: LA) ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
                 split; [lia|]. left. exists b0. split; [apply in_or_app; right; exact Hb| exact Hr].
               - apply in_lib_arena in Hb. assert (HbL : In b0 (ac_lb F ++ ((p, A, n + 16) :: LA) ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; right; exact Hb).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
                 split; [lia|]. left. exists b0. split; [apply in_or_app; left; exact Hb| exact Hr].
               - split; [lia|]. right. exact Ha. }
             destruct R as [Ra R]. rewrite wa_unsigned by lia.
             destruct R as [(b0 & Hb & Hr)|R].
             + assert (HbL : In b0 (ac_lb F ++ ((p, A, n + 16) :: LA) ++ LBL)).
               { apply in_or_app; right. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; right; exact Hb| apply in_or_app; right; exact Hb]. }
               pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 HbL) as (Q1 & _ & _ & Q4 & _).
               pose proof (fresh_disjoint F st LA LBL m p A (n + 16) b0 HP1 (or_introl Hb)) as DJ.
               eapply wgrowP_outside; [exact WG| lia| lia| lia].
             + unfold PLIB_W_LO, PLIB_W_HI in R. eapply wgrowP_outside; [exact WG| lia| lia| lia]. }
    split. { unfold aef_cells in AEF1 |- *. rewrite EC, ES, EN. destruct AEF1 as (Q1 & Q2 & Q3 & rest & LRr & Q4). unfold PAEF_BLOCK, PAEF_EXT in *.
             split; [eapply rw_cells_transport; [exact Q1| exact MU| exact WM| img WG]|].
             split; [eapply rw_cells_transport; [exact Q2| exact MU| exact WM| img WG]|].
             split; [eapply rw_cells_transport; [exact Q3| exact MU| exact WM| img WG]|].
             exists rest. split; [exact LRr|]. eapply rw_cells_transport; [exact Q4| exact MU| exact WM|].
             change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096. img WG. }
    split. { destruct SO1 as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6). exists flags, mode, tail, bufbytes.
             split; [eapply rw_cells_transport; [exact F1| exact MU| exact WM| img WG]|]. split; [exact F2|].
             split; [eapply rw_cells_transport; [exact F3| exact MU| exact WM| change (Z.of_nat (cells_size [CB 1024 bufbytes])) with 1024; img WG]| auto]. }
    assert (TB : forall A0 bs, bytes_at psegs m A0 bs -> blk_addr (ac_buf F) <= A0 -> A0 + Z.of_nat (length bs) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
                 bytes_at psegs m2 A0 bs).
    { intros A0 bs H B1 B2.
      pose proof (fresh_disjoint F st LA LBL m p A (n + 16) (ac_buf F) HP1 (or_intror INB)) as DJ.
      eapply bytes_at_transport; [exact H| exact MU|]. eapply wgrowP_disjoint; [exact WG| lia| lia| lia]. }
    split. { rewrite EP. apply (TB _ _ PAY1); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    split. { rewrite EC. apply (TB _ _ CFG1); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    rewrite EP, EC. split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO in *. eapply rw_cells_transport; [exact ERR1| exact MU| exact WM| img WG]. }
    split. { destruct UP1 as [U1 U2]. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *.
             split; [eapply rw_cells_transport; [exact U1| exact MU| exact WM| img WG]| eapply rw_cells_transport; [exact U2| exact MU| exact WM| img WG]]. }
    split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. rewrite <- (UR1 a Ha). apply MU. unfold wz. rewrite unsigned_lit by lia.
             eapply wgrowP_outside; [exact WG| lia| lia| lia]. }
    split; [exact MI2|]. split; [exact ST2|].
    eapply rauxv_ok_frame; [exact AUX1| exact MU| exact WM|].
    eapply Forall_impl; [| exact WG]. intros [l h] X. unfold VSIZE in X. cbn [fst snd] in X |- *. unfold RAUXV_CELL. lia.
  Qed.

  (** the client's view survives edits confined to the stack below SPF, V and the fresh block's payload (P_fr_mut3.presP_of_grow) *)
  Lemma presP_of_grow : forall F st LA LBL m m' W p A n,
    pactx_ok F -> RHEAP st (ac_lb F ++ ((p, A, n + 16) :: LA) ++ LBL) m ->
    munch W m m' -> wmono psegs m m' -> wgrowP W (ac_lo F) (ac_sp F) (ac_sp F + P_V_OFF) A n ->
    presP F (winArmP F) m m'.
  Proof.
    intros F st LA LBL m m' W p A n AOK HP MU WM WG a Ha HC. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, VSIZE in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; left; reflexivity)) as (BA1 & BA2 & BA3 & BA4 & BA5).
    cbn [blk_addr blk_size fst snd] in BA1, BA2, BA3, BA4, BA5.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold pclient, winArmP, PRELRO_LO, GLOBALS_TOP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - eapply wgrowP_outside; [exact WG| lia| unfold VSIZE; lia| lia].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
      pose proof (fresh_disjoint F st LA LBL m p A (n + 16) b HP (or_intror Hb)) as DJ.
      eapply wgrowP_outside; [exact WG| lia| unfold VSIZE; lia| lia].
    - eapply wgrowP_outside; [exact WG| lia| unfold VSIZE; lia| lia].
  Qed.
End ArmG2.
