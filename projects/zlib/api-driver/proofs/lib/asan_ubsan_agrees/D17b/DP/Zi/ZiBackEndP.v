(** *                  (unit-d           , ARM24_P): the P twin of       's                  (        ). The proof of
    ZiBackStmtDP.inflateBackEnd_stmtP from the raw free hook HookRawP.zfree_hook_raw (a Section hypothesis;
    HookRawPProof.zfree_hook_raw_ok discharges it).
    inflateBackEnd (graded plain build, 18 instructions): U's code without UBSan's alignment trap. strm = NULL -> -2;
    state = NULL -> -2; zfree = NULL -> -2; zfree(opaque, state) through the z_stream's hook; state = NULL; a0 = 0.
    Model side: [zliftD .. (fun hk => inflateBackEnd_m hk ist z)] logs the same ONE [ZF b] as [zfree hk b], so the hook's
    contract carries over ([implM_zliftD_then]).
    Table form: addresses are AddrP names and [addr! (..)] for inner pcs. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InfBack.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* image-free tactics, as HookRawPProof uses them *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import HookP.   (*      HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require HookPProof HookRawP HookRawPProof ZiBackStmtDP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmtDP.   (*      ZiStmtDP -> Tr2 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
(*                          speed (         step 1, proof-only): lia without zify_cheap_cleanup, as the 11-15 plain arms *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Open Scope Z_scope.
(*               speed: the     extension's CB 4096 size as a numeral before any cbn (cbn over the unary 4096: 11.5 s) *)
Local Ltac sz4096 := match goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096%Z end.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** MonadX.impl_bind_cong with the postcondition changed along *)
Lemma impl_bind_cong2 : forall segs {A B1 B2} (t : itree node A) (k1 : A -> itree node B1) (k2 : A -> itree node B2)
    (Q1 : B1 -> machine_state -> Prop) (Q2 : B2 -> machine_state -> Prop) ms,
  (forall r ms', impl segs (at_node segs) (k1 r) Q1 ms' -> impl segs (at_node segs) (k2 r) Q2 ms') ->
  impl segs (at_node segs) (ITree.bind node t k1) Q1 ms -> impl segs (at_node segs) (ITree.bind node t k2) Q2 ms.
Proof.
  intros segs A B1 B2 t. induction t as [r|n k IH]; intros k1 k2 Q1 Q2 ms HK H; cbn [ITree.bind] in *.
  - apply HK. exact H.
  - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp. eapply IH; [exact HK| apply Hk].
Qed.

Section ZLiftThen.
  Context {rc : runConstT}.
  (** two zmodel computations that end in the SAME hook ghost (the same tick, the same log) replay alike: the machine
      contract of the first carries over to the second, its result swapped, with machine steps allowed after *)
  Lemma implM_zliftD_then : forall {A B} (req garb : Z -> Z -> Z) (m1 : zhooks zghost -> SM zghost A) (m2 : zhooks zghost -> SM zghost B)
      (a1 : A) (a2 : B) (g : zghost) (d : DS) (s : PState) (Q1 : A * DS -> PState -> machine_state -> Prop)
      (Q2 : B * DS -> PState -> machine_state -> Prop) ms,
    m1 (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a1, g) ->
    m2 (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a2, g) ->
    implM psegs (zliftD raw_malloc raw_free req garb m1 d) s Q1 ms ->
    (forall d' s' ms', Q1 (a1, d') s' ms' -> evt psegs (Q2 (a2, d') s') ms') ->
    implM psegs (zliftD raw_malloc raw_free req garb m2 d) s Q2 ms.
  Proof.
    intros A B req garb m1 m2 a1 a2 g d s Q1 Q2 ms E1 E2 H HQ.
    unfold zliftD, bindD, getD in *. unfold implM in *. cbn [Monad.mbind Monad.mret ebind ITree.bind fst snd] in *.
    rewrite E1 in H. rewrite E2.
    unfold Monad.mbind, ebind in *.
    eapply impl_bind_cong2; [| exact H].
    intros [|[[u d1] s1]] ms' K; cbn [fst snd] in *.
    - cbn in K |- *. apply evt_done. exact I.
    - unfold DslPrimD.modify, modifyD, DslPrimD.ret, retD, Monad.mbind, Monad.mret, ebind in *.
      cbn [ITree.bind impl fst snd epost] in K |- *.
      eapply evt_cut; [exact K|]. intros ms1 K1. apply HQ. exact K1.
  Qed.
End ZLiftThen.

Section End.
  Context {rc : runConstT}.
  (** the hook's free as ONE raw step of the replay (pc-inflate's HookRawU): the precise new heap list *)
  Hypothesis ZFREE : HookRawP.zfree_hook_raw.

  Theorem inflateBackEnd_proof : ZiBackStmtDP.inflateBackEnd_stmtP.
  Proof.
    unfold ZiBackStmtDP.inflateBackEnd_stmtP. intros until blk.
    intros HP LBL0 AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM BM ES ZS P8 PP PHI SPV PAB.
    unfold ZiStmtDP.ZSTRM_SIZE' in PHI, PAB. unfold ZiStmtDP.ZI_STACK_P in LOSP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold RERRNO in ERR.
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)). unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
    (* the state's block: a library block of the table; its id is no client block's *)
    destruct (HookPProof.bmap_facts _ _ _ _ LBL0 BM) as [LK INB].
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP ltac:(apply in_or_app; right; exact INB)) as (BR1 & BR2 & BR3 & BR4 & BR5).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
    apply HookPProof.nodup_app_split in ND. destruct ND as [ND2 DJ].
    pose proof (HookPProof.lbl_rel_remove _ _ _ _ LBL0 ND2 BM) as LR'.
    destruct blk as [[p A] n]. cbn [blk_id blk_size blk_addr fst snd] in LK, LR', BR1, BR2, BR3, BR4, BR5, ES |- *.
    assert (NIL : ~ In p (map blk_id LB)).
    { intros H0. apply (DJ p H0). apply in_map_iff. exists (p, A, n). split; [reflexivity| exact INB]. }
    unfold HOOK_HDR in ES. subst S.
    apply HookPProof.implM_prefix'.
    unfold ZiBackStmtDP.zstrm_back_cells, ZiStmtDP.P_FA_ZALLOC_HOOK'', ZiStmtDP.P_FA_ZFREE_HOOK'' in ZS.
    pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 16%nat ST. zstep. zstep. zstep. zstep.
    zstep. br_f B1. clear B1.
    zstep. zstep. br_f B3. clear B3.
    zstep. zstep. br_f B4. clear B4.
    zstep. zstep.   (* ld a0,80(s0) ; jalr a2 *)
    apply evt_done.
    name_mem m1.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (rewrite unsigned_lit by lia; lia).
    assert (HP1 : RHEAP st (LB ++ LBL) m1).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      constructor; [left; cbn [fst snd]; lia| constructor]. }
    assert (AUX1 : rauxv_ok m1 ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL. constructor; [cbn [fst snd]; lia| constructor]. }
    (* the model: the replay of the one [ZF b], then the tick written back *)
    unfold zliftD. apply HookPProof.implM_getD'.
    unfold InfBack.inflateBackEnd_m, sbind. cbn [zfree hooksD zg_tick zg_sched32 zg_cfg zg_log rev app replayD].
    (* the raw free's contract at the call (its post named QRAW) *)
    match goal with |- implM _ _ _ _ ?msH => eassert (ZF : implM psegs (raw_free p) st _ msH) end.
    { eapply ZFREE with (LB := LB ++ LBL) (A := A) (n := n) (lo := lo) (ab := ab) (errv := errv);
        [ exact HP1 | apply in_or_app; right; exact INB | unfold RERRNO; exact ERR | exact AUX1 | exact MI
        | rewrite USP; exact ST | exact ATL | rewrite USP; unfold HOOK_STACK_P; lia | rewrite USP; lia | exact AB | exact TP ]. }
    match type of ZF with implM _ _ _ ?QR _ => set (QRAW := QR) in ZF end.
    eapply implMD_bind with (Q1 := fun pr s' ms' => QRAW tt s' ms' /\ snd pr = sd_blocks d (blk_remove (is_self_blk ist) (d_blocks d))).
    { apply HookPProof.implM_getD'. rewrite LK. cbn beta iota.
      eapply implMD_bind with (Q1 := fun pr s' ms' => QRAW tt s' ms' /\ snd pr = d).
      { eapply implMD_liftP; [exact ZF|]. intros [] s' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
      cbv beta. intros [] d' s' ms' [PO E]. cbn [snd] in E. subst d'.
      apply HookPProof.implM_modify_ret'. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros u d' s' ms' (PO & E). cbn [snd] in E. subst d'. subst QRAW. cbv beta in PO.
    destruct PO as (t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                    & EMS & HEAP2 & SOE & MI2 & ST2 & ERR2 & AUX2 & RP2).
    subst ms'.
    apply HookPProof.implM_modify_ret'.
    rewrite USP in ST2, RP2.
    rewrite HookPProof.lb_remove_app, (HookPProof.lb_remove_notin' p LB NIL) in HEAP2, RP2.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_inflateBackEnd + 0x30)))) with (Z_to_bv 64 (addr! (AddrP.f_inflateBackEnd + 0x30))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    (* the z_stream, the frame,    's cells and errno across the free (client addresses: free writes none) *)
    assert (RH2 : rheap_pres (LB ++ lb_remove p LBL) (bv_unsigned sp + -16) m1 m2).
    { intros a Ha HC. apply RP2; [exact Ha| exact HC| intros []]. }
    assert (ZS2 := rheap_pres_rw_cells _ _ _ _ _ _ RH2 ZS ltac:(left; lia)).
    assert (FR2 := rheap_pres_rw_cells _ _ _ _ _ _ RH2 FR0 ltac:(left; lia)).
    assert (AR2 := rheap_pres_rw_cells _ _ _ _ _ _ RH2 AR ltac:(right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia)).
    assert (NC2 := rheap_pres_rw_cells _ _ _ _ _ _ RH2 NC ltac:(right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia)).
    assert (EL2 := rheap_pres_rw_cells _ _ _ _ _ _ RH2 EL ltac:(right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia)).
    assert (EXT2 := rheap_pres_rw_cells _ _ _ _ _ _ RH2 EXT ltac:(sz4096; right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia)).
    unfold RERRNO in ERR2.
    clear ZS FR0 AR NC EL EXT ERR.
    pose proof (munch_refl [(pv, pv + 112)] m2) as MU3.
    pose proof (wmono_refl psegs m2) as WM3.
    (* li a0,0 ; sd zero,56(s0) ; ld ra ; ld s0 ; addi sp,16 ; ret *)
    zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 (bv_unsigned sp). zstep.
    apply evt_done. cbv beta.
    do 16 eexists.
    split; [reflexivity|].
    split; [exact FRM|]. split; [reflexivity|]. split; [rewrite HookPProof.sd_alloc_n_self; reflexivity|]. split; [exact LR'|].
    split.
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU3| exact WM3|].
      constructor; [left; cbn [fst snd]; lia| constructor]. }
    split; [exact SOE|].
    split.
    { unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_blocks sd_alloc_n].
      split; [exact AR2|]; split; [exact NC2|]; split; [exact EL2|]; exists rest; split; [exact RL| exact EXT2]. }
    split; [exact MI2|]. split; [exact ST2|]. split; [unfold RERRNO; exact ERR2|].
    split.
    { eapply rauxv_ok_frame; [exact AUX2| exact MU3| exact WM3|]. unfold RAUXV_CELL. constructor; [cbn [fst snd]; lia| constructor]. }
    split.
    { unfold ZiBackStmtDP.zstrm_back_cells, ZiStmtDP.P_FA_ZALLOC_HOOK'', ZiStmtDP.P_FA_ZFREE_HOOK''. exact ZS2. }
    (* rpres: the frame (not a client address), the free (nothing), the state cell *)
    eapply rpres_trans.
    { eapply HookPProof.rpres_of_munch; [exact MU| exact WM|].
      intros a Ha HC HX. cbn [outside]. split; [| exact I].
      destruct HC as [HSP|[[HIM HRS]|(b & Hb & Hr)]]; [lia| unfold ATOP in *; lia|].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HEAP2 Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
    eapply rpres_trans.
    { intros a Ha HC HX. apply RP2; [exact Ha| | intros []].
      destruct HC as [HSP|[HIM|HB]]; [left; lia| right; left; exact HIM| right; right; exact HB]. }
    eapply HookPProof.rpres_of_munch; [exact MU3| exact WM3|].
    intros a Ha HC HX. cbn [outside]. split; [| exact I]. unfold fp_strm in HX. change (Z.of_N SIZEOF_z_stream) with 112 in HX. lia.
  Qed.
End End.

(** ** The contract, from free's (assembly discharges FREE by RF_free_spec, as for HookRawPProof.zfree_hook_raw_ok) *)
Section Discharge.
  Context {rc : runConstT}.
  Hypothesis FREE : rfree_stmt.
  Theorem inflateBackEnd_ok : ZiBackStmtDP.inflateBackEnd_stmtP.
  Proof. apply inflateBackEnd_proof. apply HookRawPProof.zfree_hook_raw_ok. exact FREE. Qed.
End Discharge.
