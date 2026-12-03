(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdEndWalk1ZUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdModelU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import HookP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import HookRawP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiEndWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require HookPProof ZiListP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import ZdEndRawP ZdEndWalkZP.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import ZdEndWalk1ZP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdEndWalkZU ZdEndWalk1ZU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
 
 
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma rclient_range_inclL : forall L1 L2 SP A n, (forall b, In b L1 -> In b L2) -> rclient_range L1 SP A n -> rclient_range L2 SP A n.
Proof.
  intros L1 L2 SP A n HI [H|[H|(b & Hb & H1 & H2)]]; [left; exact H| right; left; exact H|].
  right; right. exists b. split; [apply HI; exact Hb| split; assumption].
Qed.

 
Lemma In_lb_remove_neqL : forall p b LBL, In b (lb_remove p LBL) -> blk_id b <> p.
Proof.
  intros p b LBL. induction LBL as [|b0 LBL IH]; intros Hb; [destruct Hb|].
  destruct (bptr_eqb (blk_id b0) p) eqn:E0.
  - apply ZiListP.bptr_eqb_trueC in E0. subst p. rewrite ZiListP.lb_remove_hitC in Hb. apply IH. exact Hb.
  - rewrite ZiListP.lb_remove_missC in Hb by (intros E'; rewrite E', ZiListP.bptr_eqb_reflC in E0; discriminate).
    destruct Hb as [<-|Hb]; [intros E'; rewrite E', ZiListP.bptr_eqb_reflC in E0; discriminate| apply IH; exact Hb].
Qed.

Section DEWL.
  Context {rc : runConstT}.
  Hypothesis ZFR : ZcHookP.zc_zfree_raw.

  Definition dend_walkZPL (req : Z -> Z -> Z) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word)
           (ds : deflate_state) (z : zstrm) (pv S opq PB HD PR WN : Z),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) ->
      rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + DE_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      tp = Z_to_bv 64 RATP ->
       
      rw_cells psegsS m (pv + 56) (zs4_cells S AddrPS.f_zcalloc AddrPS.f_zcfree opq) ->
      0 < pv -> pv + 112 <= 2^47 -> pv mod 8 = 0 -> rclient_range (LB ++ lrems (de_frees ds) (d_blocks d) LBL) (bv_unsigned sp) pv 112 -> pv + 112 <= ab ->
      (pv + 112 <= lo \/ bv_unsigned sp <= pv) ->
       
      rw_cells psegsS m S [C8 (Z_to_bv 64 pv)] -> rw_cells psegsS m (S + 8) [C4 (Z_to_bv 64 (ds_status ds))] ->
      rw_cells psegsS m (S + 16) [C8 (Z_to_bv 64 PB)] -> rw_cells psegsS m (S + 96) [C8 (Z_to_bv 64 WN)] ->
      rw_cells psegsS m (S + 112) [C8 (Z_to_bv 64 PR)] -> rw_cells psegsS m (S + 120) [C8 (Z_to_bv 64 HD)] ->
      0 < S -> S + 5968 <= 2^47 -> S mod 8 = 0 ->
      Deflate.deflateStateCheck ds = false -> -2^31 <= ds_status ds < 2^31 ->
       
      (exists bS, bmap (d_blocks d) LBL (ds_self_blk ds) = Some bS /\ S = blk_addr bS
                  /\ S + 5968 <= blk_addr bS + blk_size bS) ->
      dptr (d_blocks d) LBL (ds_pending_buf_blk ds) PB -> dptr (d_blocks d) LBL (ds_head_blk ds) HD ->
      dptr (d_blocks d) LBL (ds_prev_blk ds) PR -> dptr (d_blocks d) LBL (ds_window_blk ds) WN ->
      List.NoDup (de_frees ds) ->
      implM psegsS (zliftD raw_malloc raw_free req G0 (fun hk => Deflate.deflateEnd_m hk ds (mkZCall [] 0 z)) d) st
        (fun r st' ms' => let '(zr, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1' a2' a3' a4' a5' a6' a7'
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc None m' (seg_rom psegsS)
             /\ zr = zret0 z (if ds_status ds =? BUSY_STATE then Z_DATA_ERROR else Z_OK)
             /\ d' = sd_alloc_n (sd_blocks d (brems (de_frees ds) (d_blocks d))) (d_alloc_n d)
             /\ RHEAP st' (LB ++ lrems (de_frees ds) (d_blocks d) LBL) m' /\ ps_so st' = ps_so st
             /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rw_cells psegsS m' (pv + 56) (zs4_cells 0 AddrPS.f_zcalloc AddrPS.f_zcfree opq)
             /\ rpres (LB ++ lrems (de_frees ds) (d_blocks d) LBL) (bv_unsigned sp)
                  (fun a => pv + 56 <= a < pv + 64) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrPS.f_deflateEnd) fc None m (seg_rom psegsS)).

  Theorem dend_walkZPL_proof : forall req, dend_walkZPL req.
  Proof.
    intros req. unfold dend_walkZPL. intros until WN.
    intros HP LBL0 NDB ERR AUX MI ST ATL LOSP SPAB AB TP ZS PV0 PVH PV8 PVR PVA PVS
           CSTRM CSTAT C16 C96 C112 C120 S0 SH S8 CHK STR BS DPB DHD DPR DWN NDF.
    set (FV := lrems (de_frees ds) (d_blocks d) LBL) in PVR.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold DE_STACK_P in LOSP.
    pose proof (proj1 ST) as LO0.
    destruct BS as ([[pS AS] nS] & BMS & ES & ESZ). cbn [blk_addr blk_size fst snd] in ES, ESZ.
    assert (INS : In (pS, AS, nS) LBL) by (eapply bmap_In; exact BMS).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (pS, AS, nS) HP ltac:(apply in_or_app; right; exact INS))
      as (RS1 & RS2 & RS3 & RS4 & _).
    cbn [blk_addr blk_size fst snd] in RS1, RS2, RS3, RS4.
   
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (rewrite unsigned_lit by lia; lia).
     
    unfold zliftD. apply implM_getD'. rewrite (deflateEnd_run _ _ _ _ _ CHK). cbn [zg_log zg_tick zg_sched32 zg_cfg].
    rewrite app_nil_r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalk1ZU.rev_dend_frees. unfold de_frees at 1. rewrite !map_app, !map_ZF_oblk. cbn [map].
    apply implMD_bind_cps.
    apply implM_prefix'.
    set (FS := ds_self_blk ds) in *. set (OP := ds_pending_buf_blk ds) in *. set (OH := ds_head_blk ds) in *.
    set (OR := ds_prev_blk ds) in *. set (OW := ds_window_blk ds) in *.
    unfold de_frees in NDF. fold OP OH OR OW FS in NDF.
     
    assert (EFV : FV = lrems [FS] (brems (oblk OW) (brems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d)))))
                     (lrems (oblk OW) (brems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d))))
                       (lrems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d)))
                         (lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL))))).
    { unfold FV, de_frees. fold OP OH OR OW FS. rewrite !lrems_app. reflexivity. }
    assert (FV1 : forall x, In x FV -> In x (lrems (oblk OP) (d_blocks d) LBL))
      by (intros x Hx; rewrite EFV in Hx; do 4 apply lrems_sub in Hx; exact Hx).
    assert (FV2 : forall x, In x FV -> In x (lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL)))
      by (intros x Hx; rewrite EFV in Hx; do 3 apply lrems_sub in Hx; exact Hx).
    assert (FV3 : forall x, In x FV -> In x (lrems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d)))
                                            (lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL))))
      by (intros x Hx; rewrite EFV in Hx; do 2 apply lrems_sub in Hx; exact Hx).
    assert (FV4 : forall x, In x FV -> In x (lrems (oblk OW) (brems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d))))
                                            (lrems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d)))
                                               (lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL)))))
      by (intros x Hx; rewrite EFV in Hx; apply lrems_sub in Hx; exact Hx).
    assert (FVLB : forall b, In b (LB ++ FV) -> In b (LB ++ LBL)).
    { intros b Hb. apply in_app_or in Hb. apply in_or_app. destruct Hb as [Hb|Hb]; [left; exact Hb|].
      right. rewrite EFV in Hb. do 5 apply lrems_sub in Hb. exact Hb. }
     
    assert (RZK : forall SP, SP <= bv_unsigned sp -> rclient_range (LB ++ FV) SP (pv + 56) 32).
    { intros SP HSP. destruct PVR as [H|[H|(b & Hb & H1 & H2)]]; [left; lia| right; left| right; right].
      - unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
      - exists b. split; [exact Hb| lia]. }
    assert (INCL : forall L, rclient_range (LB ++ FV) (bv_unsigned sp + -32) (pv + 56) 32 -> rclient_range ((LB ++ FV) ++ L) (bv_unsigned sp + -32) (pv + 56) 32).
    { intros L [H|[H|(b & Hb & H1 & H2)]]; [left; exact H| right; left; exact H| right; right].
      exists b. split; [apply in_or_app; left; exact Hb| lia]. }
    assert (RSK : rclient_range ((LB ++ FV) ++ [(pS, AS, nS)]) (bv_unsigned sp + -32) S 128).
    { right; right. exists (pS, AS, nS). split; [apply in_or_app; right; left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]. }
    pose proof (dep_zs4_split _ _ _ _ _ _ ZS) as (ZST & ZZA & ZZF & ZOP).
    pose proof (rclient_range_statics _ _ _ _ _ _ HP (rclient_range_inclL _ _ _ _ _ FVLB PVR) ltac:(lia) ltac:(lia)) as (DE & DA).
     
    eapply (dep_entry _ m FR fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              lo pv S (ds_status ds) (Z_to_bv 64 AddrPS.f_zcalloc) (Z_to_bv 64 AddrPS.f_zcfree));
      [exact MI| exact ST| lia| lia| lia| exact PV8| lia| lia| exact S8| lia| lia
      | exact (proj1 ZZA)| rewrite unsigned_lit by lia; lia| exact (proj1 ZZF)| rewrite unsigned_lit by lia; lia
      | exact (proj1 ZST)| rewrite Z.add_0_r; exact (proj1 CSTRM)| exact (proj1 CSTAT)
      | apply ZdModelU.deflateStateCheck_false; exact CHK| ].
    intros m0 j a4' a5' MI0 ST0 FR0 MU0 WM0.
    apply evt_done.
     
    assert (HP0 : RHEAP st (LB ++ LBL) m0)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU0| exact WM0| constructor; [left; cbn [fst snd]; lia| constructor]]).
    assert (ERR0 : rw_cells psegsS m0 RERRNO [C4 errv])
      by (eapply rw_cells_transport; [exact ERR| exact MU0| exact WM0| cbn [disjoint_from]; simpl_sizes; unfold RERRNO in *; lia]).
    assert (AUX0 : rauxv_ok m0 ab)
      by (eapply rauxv_ok_frame; [exact AUX| exact MU0| exact WM0| unfold RAUXV_CELL in *; constructor; [cbn [fst snd]; lia| constructor]]).
    assert (XP : forall A cs, rw_cells psegsS m A cs -> (A + Z.of_nat (cells_size cs) <= lo \/ bv_unsigned sp <= A) ->
                   rw_cells psegsS m0 A cs).
    { intros A cs H HA. eapply rw_cells_transport; [exact H| exact MU0| exact WM0|]. cbn [disjoint_from]. lia. }
    assert (CAR0 : dep_carry m0 pv S opq PB HD PR WN (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32))) [CB 8 j; C8 s1; C8 s0; C8 ra]).
    { rewrite USP. unfold dep_carry.
      refine (conj (XP _ _ ZS ltac:(unfold zs4_cells; simpl_sizes; lia)) (conj (XP _ _ C16 ltac:(simpl_sizes; lia)) (conj (XP _ _ C96 ltac:(simpl_sizes; lia))
               (conj (XP _ _ C112 ltac:(simpl_sizes; lia)) (conj (XP _ _ C120 ltac:(simpl_sizes; lia)) FR0))))). }
     
    assert (R00 : rpres (LB ++ LBL) (bv_unsigned sp) (fun a => pv + 56 <= a < pv + 64) m m0)
      by (eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
          [exact HP| exact MU0| exact WM0| constructor; [right; cbn [fst snd]; split; lia| constructor]| exact ATL| lia]).
     
    assert (NE1 : forall x, In x (oblk OH ++ oblk OR ++ oblk OW ++ [FS]) -> OP <> Some x) by (intros x Hx; exact (oblk_disj OP _ x NDF Hx)).
    pose proof (nodup_drop_oblk _ _ NDF) as NDF1.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalk1ZUS.de_stage d LB LBL OP PB pS LBL0 NDB NDH DPB) as (pP & AP & nP & SL1 & ELB1 & ED1 & _).
    assert (BMS1 : bmap (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL) FS = Some (pS, AS, nS))
      by (apply bmap_next; [exact NDB| exact LBL0| apply NE1; repeat (apply in_or_app; right); left; reflexivity| exact BMS]).
    eapply (dep_pend ZFR _ _ d st (LB ++ LBL) ((LB ++ FV) ++ [(pS, AS, nS)]) m0 FR fc ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
              (Z_to_bv 64 (ds_status ds)) s1 (Z_to_bv 64 (-2)) a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              lo ab pv S opq PB HD PR WN errv [CB 8 j; C8 s1; C8 s0; C8 ra] OP pP AP nP);
      [exact HP0| exact ERR0| exact AUX0| exact MI0| rewrite USP; exact ST0| exact ATL| rewrite USP; unfold HOOK_STACK_P; lia
      | rewrite USP; lia| exact AB| exact TP| exact CAR0| reflexivity| exact S0| exact S8| lia| exact PV0| lia
      | intros b Hb; rewrite ELB1; apply in_app_or in Hb; destruct Hb as [Hb|[<-|[]]];
          [apply in_app_or in Hb; apply in_or_app; destruct Hb as [Hb|Hb]; [left; exact Hb| right; apply FV1; exact Hb]
          | apply in_or_app; right; eapply bmap_In; exact BMS1]
      | rewrite USP; apply INCL; apply RZK; lia
      | rewrite USP; exact RSK
      | exact SL1| ].
    intros st1 m1 ra1 t0a t1a t2a a2a a4a a5a a6a a7a t3a t4a t5a t6a HP1 SO1 MI1 ST1 ERR1 AUX1 CAR1 RP1.
    rewrite ELB1 in HP1, RP1. rewrite ED1.
     
    pose proof (lbl_next _ _ OP LBL0) as LR1. pose proof (nodup_next _ OP NDB) as ND1.
    pose proof (dptr_next _ _ OP OH HD NDB LBL0 (fun b Eb => NE1 b (in_oblk_app _ _ _ Eb)) DHD) as DHD1.
    pose proof (dptr_next _ _ OP OR PR NDB LBL0 (fun b Eb => NE1 b (in_or_app _ _ _ (or_intror (in_oblk_app _ _ _ Eb))))
                  DPR) as DPR1.
    pose proof (dptr_next _ _ OP OW WN NDB LBL0
                  (fun b Eb => NE1 b (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (in_oblk_app _ _ _ Eb)))))) DWN) as DWN1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP1) as NDH1.
    assert (NE2 : forall x, In x (oblk OR ++ oblk OW ++ [FS]) -> OH <> Some x) by (intros x Hx; exact (oblk_disj OH _ x NDF1 Hx)).
    pose proof (nodup_drop_oblk _ _ NDF1) as NDF2.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalk1ZUS.de_stage (sd_blocks d (brems (oblk OP) (d_blocks d))) LB (lrems (oblk OP) (d_blocks d) LBL) OH HD pS
                ltac:(rewrite d_blocks_sd; exact LR1) ltac:(rewrite d_blocks_sd; exact ND1) NDH1 ltac:(rewrite d_blocks_sd; exact DHD1))
      as (pH & AHd & nH & SL2 & ELB2 & ED2 & _).
    rewrite d_blocks_sd in ELB2, ED2. rewrite sd_blocks_sd_blocks in ED2.
    assert (BMS2 : bmap (brems (oblk OH) (brems (oblk OP) (d_blocks d)))
                        (lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL)) FS = Some (pS, AS, nS))
      by (apply bmap_next; [exact ND1| exact LR1| apply NE2; repeat (apply in_or_app; right); left; reflexivity| exact BMS1]).
    eapply (dep_head ZFR _ _ (sd_blocks d (brems (oblk OP) (d_blocks d))) st1 (LB ++ lrems (oblk OP) (d_blocks d) LBL)
              ((LB ++ FV) ++ [(pS, AS, nS)]) m1 FR fc ra1 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0a t1a t2a
              (Z_to_bv 64 (ds_status ds)) a2a a4a a5a a6a a7a s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3a t4a t5a t6a
              lo ab pv S opq PB HD PR WN errv [CB 8 j; C8 s1; C8 s0; C8 ra] OH pH AHd nH);
      [exact HP1| exact ERR1| exact AUX1| exact MI1| exact ST1| exact ATL| rewrite USP; unfold HOOK_STACK_P; lia
      | rewrite USP; lia| exact AB| exact TP| exact CAR1| reflexivity| exact S0| exact S8| lia| exact PV0| lia
      | intros b Hb; rewrite ELB2; apply in_app_or in Hb; destruct Hb as [Hb|[<-|[]]];
          [apply in_app_or in Hb; apply in_or_app; destruct Hb as [Hb|Hb]; [left; exact Hb| right; apply FV2; exact Hb]
          | apply in_or_app; right; eapply bmap_In; exact BMS2]
      | rewrite USP; apply INCL; apply RZK; lia
      | rewrite USP; exact RSK
      | exact SL2| ].
    intros st2 m2 ra2 t0b t1b t2b a2b a4b a5b a6b a7b t3b t4b t5b t6b HP2 SO2 MI2 ST2 ERR2 AUX2 CAR2 RP2.
    rewrite ELB2 in HP2, RP2. rewrite ED2.
     
    pose proof (lbl_next _ _ OH LR1) as LR2. pose proof (nodup_next _ OH ND1) as ND2.
    pose proof (dptr_next _ _ OH OR PR ND1 LR1 (fun b Eb => NE2 b (in_oblk_app _ _ _ Eb)) DPR1) as DPR2.
    pose proof (dptr_next _ _ OH OW WN ND1 LR1 (fun b Eb => NE2 b (in_or_app _ _ _ (or_intror (in_oblk_app _ _ _ Eb))))
                  DWN1) as DWN2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as NDH2.
    assert (NE3 : forall x, In x (oblk OW ++ [FS]) -> OR <> Some x) by (intros x Hx; exact (oblk_disj OR _ x NDF2 Hx)).
    pose proof (nodup_drop_oblk _ _ NDF2) as NDF3.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalk1ZUS.de_stage (sd_blocks d (brems (oblk OH) (brems (oblk OP) (d_blocks d)))) LB
                (lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL)) OR PR pS
                ltac:(rewrite d_blocks_sd; exact LR2) ltac:(rewrite d_blocks_sd; exact ND2) NDH2 ltac:(rewrite d_blocks_sd; exact DPR2))
      as (pR & AR & nR & SL3 & ELB3 & ED3 & _).
    rewrite d_blocks_sd in ELB3, ED3. rewrite sd_blocks_sd_blocks in ED3.
    assert (BMS3 : bmap (brems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d))))
                        (lrems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d)))
                           (lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL))) FS = Some (pS, AS, nS))
      by (apply bmap_next; [exact ND2| exact LR2| apply NE3; repeat (apply in_or_app; right); left; reflexivity| exact BMS2]).
    eapply (dep_prev ZFR _ _ (sd_blocks d (brems (oblk OH) (brems (oblk OP) (d_blocks d)))) st2
              (LB ++ lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL))
              ((LB ++ FV) ++ [(pS, AS, nS)]) m2 FR fc ra2 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0b t1b t2b
              (Z_to_bv 64 (ds_status ds)) a2b a4b a5b a6b a7b s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b
              lo ab pv S opq PB HD PR WN errv [CB 8 j; C8 s1; C8 s0; C8 ra] OR pR AR nR);
      [exact HP2| exact ERR2| exact AUX2| exact MI2| exact ST2| exact ATL| rewrite USP; unfold HOOK_STACK_P; lia
      | rewrite USP; lia| exact AB| exact TP| exact CAR2| reflexivity| exact S0| exact S8| lia| exact PV0| lia
      | intros b Hb; rewrite ELB3; apply in_app_or in Hb; destruct Hb as [Hb|[<-|[]]];
          [apply in_app_or in Hb; apply in_or_app; destruct Hb as [Hb|Hb]; [left; exact Hb| right; apply FV3; exact Hb]
          | apply in_or_app; right; eapply bmap_In; exact BMS3]
      | rewrite USP; apply INCL; apply RZK; lia
      | rewrite USP; exact RSK
      | exact SL3| ].
    intros st3 m3 ra3 t0c t1c t2c a2c a4c a5c a6c a7c t3c t4c t5c t6c HP3 SO3 MI3 ST3 ERR3 AUX3 CAR3 RP3.
    rewrite ELB3 in HP3, RP3. rewrite ED3.
     
    pose proof (lbl_next _ _ OR LR2) as LR3. pose proof (nodup_next _ OR ND2) as ND3.
    pose proof (dptr_next _ _ OR OW WN ND2 LR2 (fun b Eb => NE3 b (in_oblk_app _ _ _ Eb)) DWN2) as DWN3.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as NDH3.
    assert (NE4 : forall x, In x [FS] -> OW <> Some x) by (intros x Hx; exact (oblk_disj OW _ x NDF3 Hx)).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd.ZdEndWalk1ZUS.de_stage (sd_blocks d (brems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d))))) LB
                (lrems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d)))
                   (lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL))) OW WN pS
                ltac:(rewrite d_blocks_sd; exact LR3) ltac:(rewrite d_blocks_sd; exact ND3) NDH3 ltac:(rewrite d_blocks_sd; exact DWN3))
      as (pW & AW & nW & SL4 & ELB4 & ED4 & _).
    rewrite d_blocks_sd in ELB4, ED4. rewrite sd_blocks_sd_blocks in ED4.
    set (B3 := brems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d)))) in *.
    set (L3 := lrems (oblk OR) (brems (oblk OH) (brems (oblk OP) (d_blocks d)))
                 (lrems (oblk OH) (brems (oblk OP) (d_blocks d)) (lrems (oblk OP) (d_blocks d) LBL))) in *.
    assert (BMS4 : bmap (brems (oblk OW) B3) (lrems (oblk OW) B3 L3) FS = Some (pS, AS, nS))
      by (apply bmap_next; [exact ND3| exact LR3| apply NE4; left; reflexivity| exact BMS3]).
    eapply (dep_win ZFR _ _ (sd_blocks d B3) st3 (LB ++ L3) ((LB ++ FV) ++ [(pS, AS, nS)]) m3 FR fc ra3 (Z_to_bv 64 (bv_unsigned sp + -32))
              gp tp t0c t1c t2c (Z_to_bv 64 (ds_status ds)) a2c a4c a5c a6c a7c s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c
              lo ab pv S opq PB HD PR WN errv [CB 8 j; C8 s1; C8 s0; C8 ra] OW pW AW nW);
      [exact HP3| exact ERR3| exact AUX3| exact MI3| exact ST3| exact ATL| rewrite USP; unfold HOOK_STACK_P; lia
      | rewrite USP; lia| exact AB| exact TP| exact CAR3| reflexivity| exact S0| exact S8| lia| exact PV0| lia
      | intros b Hb; rewrite ELB4; apply in_app_or in Hb; destruct Hb as [Hb|[<-|[]]];
          [apply in_app_or in Hb; apply in_or_app; destruct Hb as [Hb|Hb]; [left; exact Hb| right; apply FV4; exact Hb]
          | apply in_or_app; right; eapply bmap_In; exact BMS4]
      | rewrite USP; apply INCL; apply RZK; lia
      | rewrite USP; exact RSK
      | exact SL4| ].
    intros st4 m4 ra4 t0d t1d t2d a2d a4d a5d a6d a7d t3d t4d t5d t6d HP4 SO4 MI4 ST4 ERR4 AUX4 CAR4 RP4.
    rewrite ELB4 in HP4, RP4. rewrite ED4.
     
    set (B4 := brems (oblk OW) B3) in *. set (L4 := lrems (oblk OW) B3 L3) in *.
    pose proof (lbl_next _ _ OW LR3) as LR4. fold B4 L4 in LR4.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as NDH4.
    rewrite map_app in NDH4. apply HookPProof.nodup_app_split in NDH4. destruct NDH4 as [NDL4 DJ4].
    destruct (HookPProof.bmap_facts _ _ _ _ LR4 BMS4) as [LKS4 INS4]. cbn [blk_id blk_size fst snd] in LKS4.
    assert (NIS4 : ~ In pS (map blk_id LB)).
    { intros H0. apply (DJ4 pS H0). apply in_map_iff. exists (pS, AS, nS). split; [reflexivity| exact INS4]. }
     
    assert (FVNS : forall b, In b FV -> blk_id b <> pS).
    { intros b Hb. rewrite EFV in Hb. change (In b (lrem FS B4 L4)) in Hb.
      rewrite (ZiListP.lrem_lb_remove FS B4 L4 (pS, AS, nS) LR4 BMS4 NDL4) in Hb. exact (In_lb_remove_neqL _ _ _ Hb). }
    unfold HOOK_STACK_P in *.
    eapply (dep_state ZFR _ _ (sd_blocks d B4) st4 (LB ++ L4) (LB ++ FV) m4 FR fc ra4 sp gp tp t0d t1d t2d a2d a4d a5d a6d a7d
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3d t4d t5d t6d ra s0 s1 lo ab pv S opq PB HD PR WN (ds_status ds) errv j FS pS AS nS);
      [exact HP4| exact ERR4| exact AUX4| exact MI4| rewrite USP in ST4; exact ST4| exact ATL| unfold HOOK_STACK_P; lia
      | exact SPAB| exact AB| exact TP| rewrite USP in CAR4; exact CAR4| rewrite d_blocks_sd; exact LKS4
      | apply in_or_app; right; exact INS4| lia| exact PV0| lia| exact PV8
      | intros b Hb; apply In_lb_remove_keep;
          [apply in_app_or in Hb; apply in_or_app; destruct Hb as [Hb|Hb]; [left; exact Hb| right; apply FV4; exact Hb]
          | apply in_app_or in Hb; destruct Hb as [Hb|Hb];
              [intros E; apply NIS4; rewrite <- E; apply in_map; exact Hb| exact (FVNS b Hb)]]
      | apply RZK; lia| lia| lia| lia| lia| exact STR| ].
    intros st5 m5 t0e t1e t2e a1e a2e a3e a4e a5e a6e a7e t3e t4e t5e t6e HP5 SO5 MI5 ST5 ERR5 AUX5 ZS5 RP5.
    rewrite HookPProof.lb_remove_app, (HookPProof.lb_remove_notin' pS LB NIS4) in HP5, RP5.
     
    cbn [replayD]. apply implMD_ret. apply evt_done. apply implM_modify_ret'. apply evt_done.
     
    assert (EBR : brems (de_frees ds) (d_blocks d) = blk_remove FS B4).
    { unfold de_frees. fold OP OH OR OW FS. rewrite !brems_app. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.brems].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.brem_remove. reflexivity. }
    assert (ELR : lrems (de_frees ds) (d_blocks d) LBL = lb_remove pS L4).
    { unfold de_frees. fold OP OH OR OW FS. rewrite !lrems_app. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.lrems].
      exact (ZiListP.lrem_lb_remove FS B4 L4 (pS, AS, nS) LR4 BMS4 NDL4). }
    rewrite EBR, ELR.
    assert (TL : forall Lk : list block, (forall x, In x (lb_remove pS L4) -> In x Lk) ->
                   forall b, In b (LB ++ lb_remove pS L4) -> In b (LB ++ Lk)).
    { intros Lk HS b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right; apply HS; exact Hb]. }
    exists t0e, t1e, t2e, a1e, a2e, a3e, a4e, a5e, a6e, a7e, t3e, t4e, t5e, t6e, m5.
    split; [reflexivity|]. split; [reflexivity|].
    split; [cbn [snd]; rewrite d_blocks_sd, sd_blocks_sd_blocks; reflexivity|].
    split; [exact HP5|]. split; [rewrite SO5, SO4, SO3, SO2, SO1; reflexivity|].
    split; [exact MI5|]. split; [exact ST5|]. split; [exact ERR5|]. split; [exact AUX5|]. split; [exact ZS5|].
     
    eapply rpres_trans.
    { eapply rpres_weaken; [exact R00| lia| | intros a Ha; exact Ha].
      apply TL. intros x Hx. apply ZiListP.lb_remove_subC in Hx. unfold L4, L3 in Hx. do 4 apply lrems_sub in Hx. exact Hx. }
    eapply rpres_trans.
    { eapply rpres_weaken; [exact RP1| rewrite USP; lia| | intros a []].
      apply TL. intros x Hx. apply ZiListP.lb_remove_subC in Hx. unfold L4, L3 in Hx. do 3 apply lrems_sub in Hx. exact Hx. }
    eapply rpres_trans.
    { eapply rpres_weaken; [exact RP2| rewrite USP; lia| | intros a []].
      apply TL. intros x Hx. apply ZiListP.lb_remove_subC in Hx. unfold L4, L3 in Hx. do 2 apply lrems_sub in Hx. exact Hx. }
    eapply rpres_trans.
    { eapply rpres_weaken; [exact RP3| rewrite USP; lia| | intros a []].
      apply TL. intros x Hx. apply ZiListP.lb_remove_subC in Hx. unfold L4 in Hx. apply lrems_sub in Hx. exact Hx. }
    eapply rpres_trans.
    { eapply rpres_weaken; [exact RP4| rewrite USP; lia| | intros a []].
      apply TL. intros x Hx. apply ZiListP.lb_remove_subC in Hx. exact Hx. }
    eapply rpres_weaken; [exact RP5| lia| intros b Hb; exact Hb| intros a Ha; exact Ha].
  Qed.
End DEWL.
