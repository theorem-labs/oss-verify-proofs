(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HgetModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres P_aflag PA_fr_lib PA_lib PA_model PA_minv PA_hnO PA_sites H_wantdefP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_zsite ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2 zalloc_siteAS LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import tr_hget_S tr_hget_S_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP ExitKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import want_def_site_stmtOS want_def_tail_stmtOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma upd_pr_updW : forall (d : DS) p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_pcW : forall (d : DS) p r, d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rngW : forall (d : DS) p r, d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_feW : forall (d : DS) p r, d_fe (upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_transW : forall d1 d2 d3 : DS, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_updW.
  rewrite upd_pr_pcW, upd_pr_feW in B2. rewrite upd_pr_rngW in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.

Lemma zgrant_fieldsW : forall (d : DS) p t,
  d_arena (zgrant d p t) = (p, t) :: d_arena d /\ d_h (zgrant d p t) = d_h d /\ d_t (zgrant d p t) = d_t d /\ d_blocks (zgrant d p t) = d_blocks d
  /\ d_prog (zgrant d p t) = d_prog d /\ d_cfg (zgrant d p t) = d_cfg d /\ d_sched32 (zgrant d p t) = d_sched32 d /\ d_alloc_n (zgrant d p t) = d_alloc_n d
  /\ d_live (zgrant d p t) = d_live d + t /\ d_pc (zgrant d p t) = d_pc d /\ d_fe (zgrant d p t) = d_fe d /\ d_out_bytes (zgrant d p t) = d_out_bytes d
  /\ d_rng (zgrant d p t) = d_rng d.
Proof. intros d p t. unfold zgrant. destruct d; cbn. repeat split; reflexivity. Qed.

Lemma zgrant_mfW : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

Lemma zgrant_dinvW : forall (d : DS) p t, dinv d -> vm_wf (zgrant d p t) -> 16 <= t <= 16 + 65536 -> dinv (zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] W' T.
  constructor; [exact W'| | | exact H0| exact HB| exact HI].
  - change (d_live (zgrant d p t)) with (d_live d + t). change (d_arena (zgrant d p t)) with ((p, t) :: d_arena d). rewrite L.
    change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - change (d_arena (zgrant d p t)) with ((p, t) :: d_arena d). constructor; [cbn; lia| exact A].
Qed.

 
Lemma stk_presW : forall (m m' : mem) lo hi, stk psegsS m lo hi ->
  (forall a, lo <= a < hi -> m' (wa a) = m (wa a) /\ (wview psegsS m (wa a) <> None -> wview psegsS m' (wa a) <> None)) ->
  stk psegsS m' lo hi.
Proof.
  intros m m' lo hi (H1 & H2 & H) P. split; [lia|]. split; [lia|].
  intros a Ha. destruct (H a Ha) as [Hw (b & Hb)]. destruct (P a Ha) as [E W]. split; [apply W; exact Hw|].
  exists b. unfold mrd in *. rewrite E. exact Hb.
Qed.

 
Definition pwordW (slot : N) (hs : list (Z * Z * Z)) : Z := snd (fst (nth (N.to_nat slot) hs (0, 0, 0))).
Lemma pws_pwordW : forall c slot, nthN slot (pws c) 0 = pwordW slot (mv_h c).
Proof.
  intros c slot. unfold pws, pwordW. rewrite nthN_nth.
  rewrite <- (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)). cbn [fst snd]. reflexivity.
Qed.

 
Section ScanS.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Lemma hs_rel_kindS : forall (dh : list (handle DslZlibS.zobj)) mh i, hs_rel hp dh mh -> (i < length dh)%nat ->
    hkd (nth i mh hzero) = h_kind (nth i dh h_empty).
  Proof using.
    intros dh mh i R L. pose proof (hs_rel_nth hp dh mh i h_empty hzero R L) as HR.
    destruct (nth i mh hzero) as [[k p] n]. cbn in HR |- *. unfold hkd. cbn. destruct HR as (E & _). exact E.
  Qed.
  Lemma hscan_mscanS : forall k i b kind (dh : list (handle DslZlibS.zobj)) mh,
    hs_rel hp dh mh -> length dh = 16%nat -> 0 <= b < 256 -> 0 <= i ->
    hscan DslZlib.Lz k (Z.to_N i) (Z.to_N b mod 16)%N kind dh
    = match mscan k i b kind mh with None => None | Some s => Some (Z.to_N s) end.
  Proof using.
    induction k as [|k IH]; intros i b kind dh mh R L B I0; cbn [hscan mscan]; [reflexivity|].
    change (DSL_HANDLES DslZlib.Lz) with 16%N.
    assert (ES : ((Z.to_N b mod 16 + Z.to_N i) mod 16)%N = Z.to_N ((b + i) mod 16)).
    { pose proof (Z.mod_pos_bound b 16 ltac:(lia)). pose proof (Z.mod_pos_bound (b + i) 16 ltac:(lia)).
      apply N2Z.inj. rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_mod, !Z2N.id by lia. change (Z.of_N 16) with 16.
      rewrite Z.add_mod_idemp_l by lia. reflexivity. }
    rewrite ES. rewrite nthN_nth. replace (N.to_nat (Z.to_N ((b + i) mod 16))) with (Z.to_nat ((b + i) mod 16)) by lia.
    rewrite <- (hs_rel_kindS dh mh) by (try exact R; rewrite L; pose proof (Z.mod_pos_bound (b + i) 16); lia).
    destruct (Z.eqb_spec (hkd (nth (Z.to_nat ((b + i) mod 16)) mh hzero)) kind) as [E|NE]; [reflexivity|].
    replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia. apply IH; auto. lia.
  Qed.

  Lemma hgetD_mscanS : forall (PAY CFG : Z) (d : DS) (c : vmc) (kind : Z), vm_rel hp PAY CFG d c -> vm_wf d ->
    hgetD kind d = (match mscan 16 0 (u8_val c (to_bytes (d_prog d))) kind (mv_h c) with
                    | None => None
                    | Some s => Some (Z.to_N s, nthN (Z.to_N s) (d_h (snd (u8D d))) h_empty)
                    end, snd (u8D d)).
  Proof using.
    intros PAY CFG d c kind REL WF.
    pose proof (u8_sim hp PAY CFG d c REL WF) as (U8 & _ & _ & K1).
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    unfold hgetD, choiceD. destruct (u8D d) as [b0 d1] eqn:EU. cbn [fst snd] in U8, K1 |- *. subst b0.
    change (DSL_HANDLES DslZlib.Lz) with 16%N. cbn [N.eqb].
    assert (EH1 : d_h d1 = d_h d) by (destruct K1 as (_ & _ & _ & X & _); exact X).
    rewrite EH1. change (N.to_nat 16) with 16%nat. change 0%N with (Z.to_N 0).
    rewrite (hscan_mscanS 16 0 (u8_val c (to_bytes (d_prog d))) kind (d_h d) (mv_h c) HSR (vw_h_len _ WF) BR ltac:(lia)).
    destruct (mscan 16 0 (u8_val c (to_bytes (d_prog d))) kind (mv_h c)); reflexivity.
  Qed.

   
  Lemma choices5_simS : forall (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hp PAY CFG d c -> vm_wf d ->
    let P := to_bytes (d_prog d) in
    vm_rel hp PAY CFG (snd (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d)))))))))) (wc_v5 c)
    /\ vm_wf (snd (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d))))))))))
    /\ dkeep d (snd (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d))))))))))
    /\ prstep d (snd (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d))))))))))
    /\ -1 + Z.of_N (fst (choiceD 11 d)) = wc_level c P
    /\ ZArmsGen.wb_of (if ((8 + Z.of_N (fst (choiceD 8 (snd (choiceD 11 d)))) =? 8) && negb (fst (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d))))) =? 0)%N)%bool
                       then 9 else 8 + Z.of_N (fst (choiceD 8 (snd (choiceD 11 d)))))
                      (fst (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d)))))) = wc_wb c P
    /\ 1 + Z.of_N (fst (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d)))))))) = wc_ml c P
    /\ Z.of_N (fst (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d)))))))))) = wc_st c P
    /\ -1 <= wc_level c P <= 9 /\ -16 < wc_wb c P < 32 /\ 1 <= wc_ml c P <= 9 /\ 0 <= wc_st c P <= 4.
  Proof using.
    intros PAY CFG d c REL WF P.
    assert (STEP : forall (n : N) (dd : DS) cc, vm_rel hp PAY CFG dd cc -> vm_wf dd -> d_prog dd = d_prog d -> (n =? 0)%N = false ->
              fst (choiceD n dd) = (Z.to_N (u8_val cc P) mod n)%N /\ vm_rel hp PAY CFG (snd (choiceD n dd)) (set_pc cc (u8_pc cc))
              /\ vm_wf (snd (choiceD n dd)) /\ dkeep dd (snd (choiceD n dd)) /\ prstep dd (snd (choiceD n dd)) /\ d_prog (snd (choiceD n dd)) = d_prog d).
    { intros n dd cc R W EP Hn. pose proof (u8_sim hp PAY CFG dd cc R W) as (A & R1 & W1 & K1). pose proof (u8D_prstep dd) as PS.
      unfold choiceD. destruct (u8D dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite <- EP, A.
      split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact K1|]. split; [exact PS|]. destruct K1 as [X _]. congruence. }
    destruct (STEP 11%N d c REL WF eq_refl eq_refl) as (F1 & R1 & W1 & K1 & S1 & E1).
    destruct (STEP 8%N _ _ R1 W1 E1 eq_refl) as (F2 & R2 & W2 & K2 & S2 & E2).
    destruct (STEP 3%N _ _ R2 W2 E2 eq_refl) as (F3 & R3 & W3 & K3 & S3 & E3).
    destruct (STEP 9%N _ _ R3 W3 E3 eq_refl) as (F4 & R4 & W4 & K4 & S4 & E4).
    destruct (STEP 5%N _ _ R4 W4 E4 eq_refl) as (F5 & R5 & W5 & K5 & S5 & E5).
    rewrite F1, F2, F3, F4, F5.
    pose proof (u8_val_range c P) as B1. pose proof (u8_val_range (wc_v1 c) P) as B2. pose proof (u8_val_range (wc_v2 c) P) as B3.
    pose proof (u8_val_range (wc_v3 c) P) as B4. pose proof (u8_val_range (wc_v4 c) P) as B5.
    unfold wc_level, wc_wb, wc_ml, wc_st, wc_base, wc_bs, wc_wrap, wc_b1, wc_b2, wc_b3, wc_b4, wc_b5, wc_v5, wc_v4, wc_v3, wc_v2, wc_v1 in *.
    split; [exact R5|]. split; [exact W5|].
    split; [eapply dkeep_trans; [exact K1| eapply dkeep_trans; [exact K2| eapply dkeep_trans; [exact K3| eapply dkeep_trans; [exact K4| exact K5]]]]|].
    split; [eapply prstep_transW; [exact S1| eapply prstep_transW; [exact S2| eapply prstep_transW; [exact S3| eapply prstep_transW; [exact S4| exact S5]]]]|].
    rewrite !N2Z.inj_mod, !Z2N.id by lia. cbn [Z.of_N].
    set (b1 := u8_val c P) in *. set (b2 := u8_val (set_pc c (u8_pc c)) P) in *.
    set (b3 := u8_val (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) P) in *.
    set (b4 := u8_val (set_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) (u8_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))))) P) in *.
    set (c3 := (set_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) (u8_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))))) in *.
    set (b5 := u8_val (set_pc c3 (u8_pc c3)) P) in *.
    pose proof (Z.mod_pos_bound b1 11 eq_refl) as M1. pose proof (Z.mod_pos_bound b2 8 eq_refl) as M2. pose proof (Z.mod_pos_bound b3 3 eq_refl) as M3.
    pose proof (Z.mod_pos_bound b4 9 eq_refl) as M4. pose proof (Z.mod_pos_bound b5 5 eq_refl) as M5.
    split; [clear - M1; lia|].
    split. { unfold ZArmsGen.wb_of, wbZ.
             replace (Z.to_N b3 mod 3)%N with (Z.to_N (b3 mod 3)) by (rewrite Z2N.inj_mod by (clear - B3; lia); reflexivity).
             destruct (N.eqb_spec (Z.to_N (b3 mod 3)) 0) as [E0|E0]; destruct (Z.eqb_spec (b3 mod 3) 0) as [F0|F0]; try (exfalso; clear - E0 F0 M3; lia);
             destruct (N.eqb_spec (Z.to_N (b3 mod 3)) 1) as [H1|H1]; destruct (Z.eqb_spec (b3 mod 3) 1) as [G1|G1]; try (exfalso; clear - E0 F0 H1 G1 M3; lia);
             destruct (Z.eqb_spec (8 + b2 mod 8) 8) as [E8|E8]; destruct (Z.eqb_spec (b2 mod 8) 0) as [F8|F8]; try (exfalso; clear - E8 F8 M2; lia);
             cbn [andb negb]; clear - M2 M3; lia. }
    split; [reflexivity|]. split; [reflexivity|].
    split; [clear - M1; lia|].
    split. { unfold wbZ. destruct (Z.eqb_spec (b3 mod 3) 0); [| destruct (Z.eqb_spec (b3 mod 3) 1)];
             (destruct ((b2 mod 8 =? 0) && negb _)%bool || destruct ((b2 mod 8 =? 0) && _)%bool); clear - M2 M3; lia. }
    split; [clear - M4; lia| clear - M5; lia].
  Qed.
End ScanS.

 
Lemma want_def_mPS_unfold : want_def_mPS =
  (g <- DslPrimD.dsl_hget DslZlib.Lz K_DEF ;;
   match g with
   | Some (slot, e) => match h_p e with
                       | Some (DslZlibS.ZO_def z ds) => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret (Some (slot, h_n e, z, ds))
                       | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret None end
   | None =>
       ok <- DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream ;;
       if negb ok then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret None
       else
         lv <- DslPrimD.dsl_choice 11 ;; bs <- DslPrimD.dsl_choice 8 ;; wrap <- DslPrimD.dsl_choice 3 ;;
         mlc <- DslPrimD.dsl_choice 9 ;; stc <- DslPrimD.dsl_choice 5 ;;
         wd_create_kS (-1 + Z.of_N lv)
           (ZArmsGen.wb_of (if ((8 + Z.of_N bs =? 8) && negb (wrap =? 0)%N)%bool then 9 else 8 + Z.of_N bs) wrap)
           (1 + Z.of_N mlc) (Z.of_N stc)
   end).
Proof. reflexivity. Qed.

Section WantDefBS.
  Context {rc : runConstT}.

   
  Lemma fresh_apartW : forall st (LB LA LBL : list block) (b b' : block) m,
    RHEAP st (LB ++ (b :: LA) ++ LBL) m -> In b' (LB ++ LA ++ LBL) ->
    blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
  Proof using.
    intros st LB LA LBL b b' m HP Hb'.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (ND' : List.NoDup (map blk_id (b :: (LB ++ LA ++ LBL)))).
    { eapply Permutation_NoDup; [| exact ND]. apply Permutation_map. apply Permutation_sym. apply Permutation_middle. }
    cbn [map] in ND'. inversion ND' as [|x l NI ND'']; subst.
    assert (NE : blk_id b <> blk_id b') by (intros E; apply NI; rewrite E; apply in_map; exact Hb').
    eapply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [apply in_or_app; right; left; reflexivity| | exact NE].
    apply in_app_or in Hb'. destruct Hb' as [H|H]; [apply in_or_app; left; exact H|]. apply in_or_app; right; right; exact H.
  Qed.

   
  Lemma wd_presS : forall F st LA LBL (m m' : mem) lo hi l h,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> sactx_ok F -> munch [(lo, hi); (l, h)] m m' -> wmono psegsS m m' ->
    ac_lo F <= lo -> hi <= ac_sp F - S_DS_FRAME -> ac_sp F + S_V_OFF <= l -> h <= ac_sp F + S_V_OFF + 648 ->
    presS F (winVS F) m m'.
  Proof using.
    intros F st LA LBL m m' lo hi l h HP AOK MU WM LO HI L1 H1 a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold S_TR_FRAME, ARM_STACK_S in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold pclientS, winVS, plib_wS, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI, S_V_OFF, S_DS_FRAME in *.
    cbn [outside].
    destruct HC as [[H1' H2]|[HC|[HC NU]]].
    - split; [lia| split; [lia| exact I]].
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      split; [lia| split; [lia| exact I]].
    - split; [lia| split; [lia| exact I]].
  Qed.

   
  Lemma wd_presS_hV : forall F st (LB L2 : list block) (b : block) (m m' : mem) (q n l h : Z),
    sactx_ok F -> RHEAP st (ac_lb F ++ (b :: LB) ++ L2) m ->
    blk_addr b <= q -> q + n <= blk_addr b + blk_size b ->
    ac_sp F + S_V_OFF <= l -> h <= ac_sp F + S_V_OFF + 648 ->
    munch [(l, h); (q, q + n)] m m' -> wmono psegsS m m' -> presS F (winVS F) m m'.
  Proof using.
    intros F st LB L2 b m m' q n l h AOK HP B1 B2 L1 H1 MU WM a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold S_TR_FRAME, ARM_STACK_S in *.
    assert (INbL : In b (ac_lb F ++ (b :: LB) ++ L2)) by (apply in_or_app; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INbL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia. cbn [outside].
    unfold pclientS, winVS, plib_wS, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI, S_V_OFF, S_DS_FRAME in *.
    destruct HC as [[H1' H2]|[HC|[HC NU]]].
    - split; [lia| split; [lia| exact I]].
    - destruct HC as (b' & Hb' & Hr'). pose proof (fresh_apartW st (ac_lb F) LB L2 b b' m HP ltac:(apply in_or_app; left; exact Hb')) as D.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb')) as (P1 & _ & _ & P4 & _).
      split; [lia| split; [lia| exact I]].
    - split; [lia| split; [lia| exact I]].
  Qed.
End WantDefBS.

Section WantDefSiteProof.
  Context {rc : runConstT}.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Hypothesis ZB : zalloc_siteAS_body librep hp.
   
  Hypothesis WD_TAIL : want_def_tail_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.

  Theorem want_def_site_stmtOS_proof_body : want_def_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Proof using ZB WD_TAIL.
    intros LR_FRAME LR_VM LR_KINDS HPNZ FAR KILL HPUT F sp frame d st m c hn
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MC FRM FSZ SP16 SPV3 SPLO DI PCFE TKR OBR HN FRM0 HLOC HTK.
    destruct MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                    & SYS & SB & MEMI & ST & AUX & G23).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
     
    assert (UPS : forall (x : DS) pq rq, d_steps (upd_pr x pq rq) = d_steps x) by (intros x pq rq; destruct x; reflexivity).
    assert (ZGS : forall (x : DS) p0 t0, d_steps (zgrant x p0 t0) = d_steps x) by (intros x p0 t0; unfold zgrant; destruct x; reflexivity).
    assert (PZ0 : 0 <= P_ZALLOC_STACK) by (unfold P_ZALLOC_STACK, RMALLOC_STACK; lia).
    assert (RZ : ac_lo F + P_ZALLOC_STACK <= sp + -80) by (unfold WD_DEPTH_S, WD_FRAME_S in SPLO; lia).
    assert (LO96 : ac_lo F + 96 <= sp) by (unfold WD_DEPTH_S, WD_FRAME_S in SPLO; lia).
    unfold S_TR_FRAME, ARM_STACK_S, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF in *. unfold wz in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    pose proof (rw_cells_bound _ _ _ _ FRM) as FRB.
    set (P := to_bytes (d_prog d)) in *.
     
    rewrite want_def_mPS_unfold. change K_DEF with 3.
    eapply (implMD_run_bind (DslPrimD.dsl_hget DslZlib.Lz 3) (hgetD 3)); [intros st0; apply dsl_hget_run|]. cbv beta.
    pose proof (u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (U8 & REL1 & WF1 & K1).
    pose proof (u8D_prstep d) as PR1.
    rewrite (hgetD_mscanS hp (ac_pay F) (ac_cfg F) d c 3 REL WF). fold P. cbn [fst snd].
    set (d1 := snd (u8D d)) in *.
    set (c1 := set_pc c (u8_pc c)) in *.
    assert (DI1 : dinv d1) by (eapply prstep_dinv; [exact PR1| exact PCFE| exact DI]).
    assert (MF1 : mf 0 d d1) by (apply prstep_mf; [exact PR1| exact PCFE]).
    assert (PC1 : d_pc d <= d_pc d1 <= Z.max (d_pc d) (d_fe d) /\ d_fe d1 = d_fe d).
    { destruct PR1 as (pc1 & r1 & E1' & B1 & _). rewrite E1'. unfold upd_pr. destruct d; cbn in *. lia. }
    assert (PCFE1 : d_pc d1 <= d_fe d1) by lia.
    assert (HNR : 0 <= hn < 2^64) by (destruct HN as [->|(H1 & H2 & _)]; lia).
    assert (Hhn : zu64 hn) by (unfold zu64; lia).
    assert (HvA : zu64 (ac_sp F + 480)) by (unfold zu64; clear - ALO AAB AB47 AL CE; lia).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (KST : d_steps d1 = d_steps d) by (destruct PR1 as (pc1 & r1 & E1' & _); rewrite E1', UPS; reflexivity).
    pose proof G23 as G231. rewrite <- KH, <- KST in G231.    
    destruct (stk_split _ _ _ sp _ ST ltac:(lia)) as [STlo SThi].
     
    assert (HNB : hn <> 0 -> sp + Z.of_nat (cells_size frame) <= hn /\ hn + 8 <= ac_sp F /\ hn mod 8 = 0 /\ ac_sp F - 336 <= hn).
    { intros NZ. destruct HN as [E|(H1 & H2 & H3 & H4 & _)]; [contradiction| lia]. }
    assert (HC0 : hn <> 0 -> exists w0, rw_cells psegsS m hn [C8 w0]).
    { intros NZ. destruct HN as [E|(_ & _ & _ & _ & HC)]; [contradiction| exact HC]. }
     
    apply implM_prefix'.
    eapply (wdp_enter FR fc sp (ac_sp F + 480) hn (ac_lo F) LO96 _ m); [exact STlo| exact MEMI|].
    intros m1 MU1 WM1 MI1 ST1 WFR1.
    assert (V1 : VAT psegsS m1 (ac_sp F + 480) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold VSIZE; cbn; lia]. }
    assert (PB1 : u8ro psegsS m1 (mv_prog c) P).
    { rewrite E1. unfold u8ro. eapply bytes_at_transport; [exact PAY| exact MU1|]. subst P. rewrite to_bytes_length. unfold zlength in *. cbn. lia. }
     
    unfold want_def_tail_stmtOS.wd_frameS in WFR1.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) WFR1) as [N1 WFr1]. cbn [cells_size csize Nat.add] in WFr1. change (Z.of_nat 8) with 8 in WFr1.
    pose proof PRE as (WFc & ALv & VPv & VBv & PLv & PCFEv & FEPLv & PPv & SEPv). unfold VSIZE in VBv.
    assert (WDFof : forall (m2 : mem) (nv : word),
              munch [(ac_sp F + 480 + 16, ac_sp F + 480 + 24); (sp + -80, sp + -80 + 8)] m1 m2 -> wmono psegsS m1 m2 ->
              rw_cells psegsS m2 (sp + -80) [C8 nv] ->
              want_def_tail_stmtOS.wd_frameS sp m2 nv x23 x22 x21 x20 x19 x18 x9 x8 x1).
    { intros m2 nv MU2 WM2 HN'. unfold want_def_tail_stmtOS.wd_frameS. apply (proj2 (rw_cells_app psegsS _ _ [_] _)).
      cbn [cells_size csize Nat.add app]. change (Z.of_nat 8) with 8.
      split; [exact HN'|]. eapply rw_cells_transport; [exact WFr1| exact MU2| exact WM2| cbn; lia]. }
    eapply (tr_hget_S_proof _ (ac_sp F + 480) (sp + -80) 3 c P (Z_to_bv 64 0) m1 FR fc);
      [ exact V1| exact WFC| exact MI1| clear - AL CE ALO; lia| clear - AAB AB47; lia| exact PB1| exact PLv
      | rewrite E1, E2; clear - PTOP CE LO96; unfold zlength in *; lia| exact PCFEv| exact FEPLv
      | exact N1| clear - SPV3; lia| clear - AL CE LO96; lia| lia | | ].
    -  
      intros m2 y13 y14 y15 y16 NF V2 N2 MU2 WM2 MI2. change (chb c P) with (u8_val c P) in NF.
      change (set_pc c (chpc c)) with c1 in V2.
      apply evt_done. rewrite NF. cbv beta iota.
      rewrite (ret_pc_even P_WD_RET_HGET) by (unfold P_WD_RET_HGET; clear; lia).
      pose proof (WDFof m2 _ MU2 WM2 N2) as WDF2.
      assert (ST2 : stk psegsS m2 (ac_lo F) (sp + -80)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
      assert (WM02 : wmono psegsS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
      assert (MU02 : munch [(ac_lo F, sp); (ac_sp F + 480 + 16, ac_sp F + 480 + 24)] m m2).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
          clear - LO96; unfold sub_fp; cbn [outside]; intros; lia. }
      assert (WB02 : wbelow [(ac_lo F, sp); (ac_sp F + 480 + 16, ac_sp F + 480 + 24)] (ac_lo F) (ac_sp F + 480 + 648)).
      { unfold wbelow. constructor; [cbn; lia|]. constructor; [cbn; lia| constructor]. }
      assert (SH2 : stk psegsS m2 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SThi| exact MU02| exact WM02| cbn; lia]).
      assert (STF2 : stk psegsS m2 (ac_lo F) (ac_sp F)).
      { unfold want_def_tail_stmtOS.wd_frameS in WDF2.
        pose proof (stk_release psegsS m2 (ac_lo F) (sp + -80) _ ST2 WDF2 ltac:(lia)) as X.
        cbn [cells_size csize Nat.add] in X. replace (sp + -80 + Z.of_nat 80) with sp in X by lia.
        exact (stk_merge _ _ _ _ _ X SH2 ltac:(lia)). }
      assert (SO2 : stdout_file m2 (ps_so st)) by (eapply stdout_file_frame; [exact SO| exact MU02| exact WM02| exact WB02| lia]).
      assert (SCR2 : scratch_ok m2 d1 LA).
      { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact KT| exact HP| | exact MU02| exact WM02| eapply wbelow_scratchW; [exact WB02| exact CE]].
        intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
      assert (SI : scr_ivs LA []) by (intros iv []).
      assert (MC2 : MemInvSc librep hp F d1 st m2 c1).
      { exact (minvc_close_arm librep hp LR_FRAME LR_VM F d d1 st st m m2 _ [] c c1 LA LBL V REL WF CH HP CBK LR AEF PAY CFG IB1 IB2 IB3 ERR UP UR
                 SYS SB AUX G23 AOK MU02 WM02 (warm_of_wbelow _ _ _ _ WB02) SI MI2 STF2 SO2 eq_refl SCR2 V2 REL1 WF1 eq_refl eq_refl KA KH KT KB KP KC KS KN KST). }
      assert (FRM2 : rw_cells psegsS m2 sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU02| exact WM02| cbn; lia]).
      assert (HC2 : hn <> 0 -> exists w0, rw_cells psegsS m2 hn [C8 w0]).
      { intros NZ. destruct (HC0 NZ) as (w0 & HC). destruct (HNB NZ) as (B1 & B2 & B3 & B4). exists w0.
        eapply rw_cells_transport; [exact HC| exact MU02| exact WM02| cbn; lia]. }
      assert (PR02 : presS F (winVS F) m m2).
      { eapply (wd_presS F st LA LBL m m2 (ac_lo F) sp (ac_sp F + 480 + 16) (ac_sp F + 480 + 24)); [exact HP| exact AOK| exact MU02| exact WM02| ..].
        all: unfold S_V_OFF, S_DS_FRAME in *; lia. }
       
      apply implM_prefix'. eapply (wdp_miss FR fc sp (ac_sp F + 480)). apply evt_done.
      change SIZEOF_z_stream with (Z.to_N 112).
      apply implMD_bind_cps.
      destruct MC2 as (LA2 & LBL2 & V2' & REL2 & WF2 & CH2 & SCR2' & HP2 & CB2 & LR2 & AEF2 & SO2' & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MI2' & STF2' & AUX2 & G232).
      eapply implMD_mono.
      { eapply (ZB F d1 st m2 c1 LA2 LBL2 (sp + -80) 112 FR fc);
          first [ exact AOK| exact V2'| exact REL2| exact WF2| exact CH2| exact SCR2'| exact HP2| exact CB2| exact LR2| exact AEF2| exact SO2'
                | exact PAY2| exact CFG2| exact IB12| exact IB22| exact IB32| exact ERR2| exact UP2| exact UR2| exact SYS2| exact SB2| exact MI2'
                | exact AUX2| exact FRM0| exact ST2 | idtac ].
        all: try (clear - RZ SPV3; unfold S_DS_FRAME in *; lia).
        all: try (clear - SP16; Z.div_mod_to_equations; lia).
        all: fail "zalloc side". }
      cbv beta. intros [ok d2] st4 ms4 PO.
      destruct PO as (q0 & q1 & q2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & m4 & -> & ZC & CB4 & SYS4 & SB4 & CASE).
      cbn [fst snd].
      rewrite (ret_pc_even P_WD_RET_ZALLOC) by (unfold P_WD_RET_ZALLOC; clear; lia).
      pose proof ZC as (MI4 & ST4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & UR4 & FRK4 & PR24 & ZP4).
      assert (WDF4 : want_def_tail_stmtOS.wd_frameS sp m4 (Z_to_bv 64 0) x23 x22 x21 x20 x19 x18 x9 x8 x1).
      { unfold want_def_tail_stmtOS.wd_frameS in WDF2 |- *. apply (FRK4 _ _ WDF2); [lia| unfold S_V_OFF; cbn; lia]. }
      assert (FRM4 : rw_cells psegsS m4 sp frame) by (apply (FRK4 _ _ FRM2); [lia| unfold S_V_OFF; lia]).
      assert (HC4 : hn <> 0 -> exists w0, rw_cells psegsS m4 hn [C8 w0]).
      { intros NZ. destruct (HC2 NZ) as (w0 & HC). destruct (HNB NZ) as (B1 & B2 & B3 & B4). exists w0.
        apply (FRK4 _ _ HC); [lia| unfold S_V_OFF; cbn; lia]. }
      assert (SH4 : stk psegsS m4 sp (ac_sp F)).
      { pose proof SThi as (SQ0 & SQ1 & _). eapply stk_presW; [exact SH2|]. intros a Ha. apply ZP4; clear - Ha SQ0 SQ1 ALO AAB AB47 CE AL AH SPV3 LO96; [lia| left; lia| unfold vwin_al, S_V_OFF; lia]. }
      destruct ok.
      2:{  
        destruct CASE as (Ed2 & Ea0 & V4 & CH4 & SCR4 & HP4 & LR4). subst d2 ra0. cbn [negb]. apply implMD_ret.
        eapply (wdp_znull FR fc sp (ac_sp F + 480) (ac_lo F) LO96 _ m4); [exact ST4| exact MI4| exact WDF4|].
        intros ST5. unfold wdA_postOS. cbv beta iota.
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m4, c1, 0.
        split; [reflexivity|]. split; [exact FRM0|].
        split. { exists LA2, LBL2.
          split; [exact V4|]. split; [exact REL2|]. split; [exact WF2|]. split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|].
          split; [exact CB4|]. split; [exact LR4|]. split; [exact AEF4|]. split; [exact SO4|]. split; [exact PAY4|]. split; [exact CFG4|].
          split; [exact IB12|]. split; [exact IB22|]. split; [exact IB32|]. split; [exact ERR4|]. split; [exact UP4|]. split; [exact UR4|].
          split; [exact SYS4|]. split; [exact SB4|]. split; [exact MI4|]. split; [exact (stk_merge _ _ _ _ _ ST5 SH4 ltac:(lia))|].
          split; [exact AUX4|].
          first [ exact G231
                | split; [ exact (proj1 G231)
                         | destruct (proj2 G232) as (saR1 & CKR1 & AOR1); exists saR1; split; [| exact AOR1]; unfold S_SC_ASTR in CKR1 |- *;
                           eapply rpres_rw_cells;
                             [ exact ZP4 | exact CKR1
                             | match goal with |- context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 by (vm_compute; reflexivity) end; unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; cbn; lia
                             | intros aR1 HaR1; match type of HaR1 with context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 in HaR1 by (vm_compute; reflexivity) end; unfold vwin_al, S_V_OFF in *; cbn in HaR1; lia ] ] ]. }    
        split; [exact FRM4|].
        split; [eapply presS_weakenO; [| eapply presS_trans; [exact PR02| exact PR24]]; intros a X; unfold hnWinOS; left; exact X|].
        split; [exact DI1|]. split; [eapply mf_mono; [exact MF1| unfold ArmSpec.GZCLOSE_TICKS_S, GzCloseM.GZCLOSE_TICKS_S; lia]|].
        split; [intros NZ; destruct (HC4 NZ) as (w & HC); exists w; split; [exact HC| exact I]|].
        reflexivity. }
       
      destruct CASE as (p & A & Ed2 & Ea0 & RBR & LIVE & V4 & REL4 & WFd4 & CH4 & SCR4 & HP4 & LR4 & QC4). subst d2 ra0. cbn [negb].
      pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
      set (c4 := zgrow_c c1 A (16 + 112)) in *.
      pose proof (zgrant_fieldsW d1 p (16 + 112)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob & G_rg).
      assert (EAR4 : mv_arena c4 = A) by (unfold c4, zgrow_c; reflexivity).
      assert (FAR4 : rw_cells psegsS m4 P_FA_READY [CB 1 [Z_to_bv 8 1]]) by (exact (FAR _ _ _ _ _ LR4)).
       
      eapply (implMD_run_bind (DslPrimD.dsl_choice 11) (choiceD 11)); [intros st0; apply dsl_choice_run|]. cbv beta.
      eapply (implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|]. cbv beta.
      eapply (implMD_run_bind (DslPrimD.dsl_choice 3) (choiceD 3)); [intros st0; apply dsl_choice_run|]. cbv beta.
      eapply (implMD_run_bind (DslPrimD.dsl_choice 9) (choiceD 9)); [intros st0; apply dsl_choice_run|]. cbv beta.
      eapply (implMD_run_bind (DslPrimD.dsl_choice 5) (choiceD 5)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
      pose proof (choices5_simS hp (ac_pay F) (ac_cfg F) (zgrant d1 p (16 + 112)) c4 REL4 WFd4) as CS. cbv zeta in CS.
      assert (EPg : to_bytes (d_prog (zgrant d1 p (16 + 112))) = P) by (unfold P; rewrite G_pg, KP; reflexivity).
      rewrite EPg in CS.
      destruct CS as (REL7 & WF7 & K47 & PS47 & EQL & EQW & EQM & EQS & RL & RW & RM & RS).
      remember (snd (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 (zgrant d1 p (16 + 112)))))))))))) as d7 eqn:ED7.
      assert (JST : d_steps d7 = d_steps d1) by (destruct PS47 as (pc7 & r7 & E7 & _); rewrite E7, UPS, ZGS; reflexivity).
      rewrite EQL, EQW, EQM, EQS.
      pose proof K47 as (JP & JC & JFE & JH & JT & JA & JB & JS & JN & JOB & JOW & JDG & JTE).
      rewrite G_pg in JP. rewrite G_cf in JC. rewrite G_fe in JFE. rewrite G_h in JH. rewrite G_t in JT. rewrite G_ar in JA.
      rewrite G_bl in JB. rewrite G_sc in JS. rewrite G_an in JN. rewrite G_ob in JOB.
      assert (IB2g : ac_cfg F + zlength (d_cfg (zgrant d1 p (16 + 112))) <= ac_pay F) by (rewrite G_cf; exact IB22).
      assert (IB3g : ac_pay F + zlength (d_prog (zgrant d1 p (16 + 112))) <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite G_pg; exact IB32).
      pose proof (u8_pre_ofA hp F (zgrant d1 p (16 + 112)) st4 m4 c4 ((p, A, 16 + 112) :: LA2) LBL2 AOK V4 REL4 WFd4 CH4 HP4 IB12 IB2g IB3g)
        as (WFC4 & PRE4 & _ & _).
      rewrite EPg in PRE4.
      assert (E1c4 : mv_prog c4 = ac_pay F) by (unfold c4, c1, zgrow_c; cbn; exact E1).
      assert (E2c4 : mv_prog_len c4 = zlength (d_prog d)) by (unfold c4, c1, zgrow_c; cbn; exact E2).
      pose proof (fresh_apartW st4 (ac_lb F) LA2 LBL2 (p, A, 16 + 112) (ac_buf F) m4 HP4 ltac:(apply in_or_app; left; exact INB)) as APB.
      cbn [blk_addr blk_size fst snd] in APB.
       
      apply implM_prefix'.
      eapply (wdp_fill FR fc sp (ac_sp F + 480) hn (ac_lo F) LO96 _ m4 _ (A + 16) c4);
        [ clear - BA1; lia| clear - BA4 AH; lia| clear - BA2; Z.div_mod_to_equations; lia| left; clear - BA4 CE; lia
        | unfold P_FA_READY; clear - BA5 BA4 AL; lia| left; clear - BA4 CE ALO; unfold VSIZE; lia
        | exact ST4| exact MI4| exact WDF4| exact V4| exact WFC4| exact QC4| exact FAR4|].
      intros m5 z12 z13 z14 MU5 WM5 MI5 ST5 WDF5 V5 QC5.
      assert (PB5 : u8ro psegsS m5 (mv_prog c4) P).
      { rewrite E1c4. unfold u8ro. eapply bytes_at_transport; [unfold P; rewrite <- KP; exact PAY4| exact MU5|].
        cbn. unfold P. rewrite to_bytes_length. clear - APB IB12 IB22 IB32 Q1 Q4 KP. rewrite <- KP. unfold zlength in *. lia. }
       
      eapply (wdp_chA FR fc sp (ac_sp F + 480) (A + 16) c4 P PRE4 HvA _ m5); [exact V5| exact PB5| exact MI5|].
      intros m6 w13 w14 MU6 WM6 MI6 V6 PB6.
      pose proof (Z.mod_pos_bound (wc_b2 c4 P) 8 ltac:(lia)) as BSR. pose proof (Z.mod_pos_bound (wc_b3 c4 P) 3 ltac:(lia)) as WRR.
      eapply (wdp_wb FR fc _ m6 (wc_bs c4 P) (wc_wrap c4 P)); [exact BSR| exact WRR|].
      intros w13' w14' ewb EWB.
      assert (EWB' : ewb = wc_wb c4 P) by (rewrite EWB; reflexivity).
      subst ewb.
      eapply (wdp_chB FR fc sp (ac_sp F + 480) (A + 16) c4 P PRE4 HvA _ m6 (wc_wb c4 P) (wc_level c4 P));
        [unfold wc_v3, wc_v2, wc_v1; apply u8_pre_next; apply u8_pre_next; apply u8_pre_next; exact PRE4| exact V6| exact PB6| exact MI6|].
      intros m7 MU7 WM7 MI7 V7 PB7. apply evt_done.
       
      assert (WM47 : wmono psegsS m4 m7) by (eapply wmono_trans; [exact WM5| eapply wmono_trans; [exact WM6| exact WM7]]).
      assert (MU47 : munch [(A + 16 + 64, A + 16 + 88); (ac_sp F + 480 + 16, ac_sp F + 480 + 24)] m4 m7).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU5]| eapply munch_trans; [eapply munch_weaken; [| exact MU6]| eapply munch_weaken; [| exact MU7]]];
          unfold sub_fp; cbn [outside]; clear; intros; lia. }
      assert (MU57 : munch [(ac_sp F + 480 + 16, ac_sp F + 480 + 24)] m5 m7) by (eapply munch_trans; [exact MU6| exact MU7]).
      assert (WM57 : wmono psegsS m5 m7) by (eapply wmono_trans; [exact WM6| exact WM7]).
      assert (ST7 : stk psegsS m7 (ac_lo F) (sp + -80)).
      { eapply stk_transport_disjoint; [exact ST5| exact MU57| exact WM57| cbn; clear - ALO AAB AB47 SPV3 LO96; lia]. }
      assert (WDF7 : want_def_tail_stmtOS.wd_frameS sp m7 (Z_to_bv 64 0) x23 x22 x21 x20 x19 x18 x9 x8 x1).
      { unfold want_def_tail_stmtOS.wd_frameS in WDF5 |- *. eapply rw_cells_transport; [exact WDF5| exact MU57| exact WM57| cbn; clear - SPV3; lia]. }
      assert (QC7 : rw_cells psegsS m7 (A + 16) ZdStmtDP.fresh_zstream_cells).
      { eapply rw_cells_transport; [exact QC5| exact MU57| exact WM57| cbn; clear - BA4 CE ALO; lia]. }
      assert (SH7 : stk psegsS m7 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SH4| exact MU47| exact WM47| cbn; clear - BA4 CE ALO LO96; lia]).
      assert (STF7 : stk psegsS m7 (ac_lo F) (ac_sp F)).
      { unfold want_def_tail_stmtOS.wd_frameS in WDF7.
        pose proof (stk_release psegsS m7 (ac_lo F) (sp + -80) _ ST7 WDF7 ltac:(lia)) as X.
        cbn [cells_size csize Nat.add] in X. replace (sp + -80 + Z.of_nat 80) with sp in X by lia.
        exact (stk_merge _ _ _ _ _ X SH7 ltac:(lia)). }
      assert (FRM7 : rw_cells psegsS m7 sp frame)
        by (eapply rw_cells_transport; [exact FRM4| exact MU47| exact WM47| cbn; clear - BA4 CE ALO LO96 FSZ SPV3; lia]).
      assert (HC7 : hn <> 0 -> exists w0, rw_cells psegsS m7 hn [C8 w0]).
      { intros NZ. destruct (HC4 NZ) as (w0 & HC). destruct (HNB NZ) as (B1 & B2 & B3 & B4). exists w0.
        eapply rw_cells_transport; [exact HC| exact MU47| exact WM47| cbn; clear - B1 B2 BA4 CE ALO LO96; lia]. }
       
      set (v2 := wc_v5 c4) in *.
      assert (EAR7 : mv_arena v2 = A) by (unfold v2, c4, wc_v5, wc_v4, wc_v3, wc_v2, wc_v1, zgrow_c; reflexivity).
      assert (EHV7 : mv_h v2 = mv_h c1) by (unfold v2, c4, wc_v5, wc_v4, wc_v3, wc_v2, wc_v1, zgrow_c; reflexivity).
      assert (NL7 : MemInvScNL hp F d7 st4 m7 v2 ((p, A, 16 + 112) :: LA2) LBL2 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d7)))).
      { eapply (PA_zsite.minvc_close_growP_NL hp F d1 d7 st st4 m2 m4 m7 [(ac_sp F + 480 + 16, ac_sp F + 480 + 24); (A + 16 + 64, A + 16 + 88)]
                  c1 v2 LA2 LBL2 p A 112 (sp + -80));
          [ exact AOK
          | exact IB12
          | exact IB22
          | exact IB32
          | exact ZC
          | idtac
          | exact CH4
          | exact SCR4
          | exact HP4
          | exact CB4
          | exact RBR
          | idtac
          | exact SYS4
          | exact SB4
          | (split; [ exact (proj1 G231)
                          | destruct (proj2 G232) as (saR1 & CKR1 & AOR1); exists saR1; split; [| exact AOR1]; unfold S_SC_ASTR in CKR1 |- *;
                            eapply rpres_rw_cells;
                             [ exact ZP4 | exact CKR1
                             | match goal with |- context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 by (vm_compute; reflexivity) end; unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; right; left; cbn; lia
                             | intros aR1 HaR1; match type of HaR1 with context [Z.of_nat (cells_size ?L)] => replace (Z.of_nat (cells_size L)) with 40001 in HaR1 by (vm_compute; reflexivity) end; unfold vwin_al, S_V_OFF in *; cbn in HaR1; clear - HaR1 BA4 CE ALO LO96 SPV3; lia ] ])
          | idtac
          | exact WM47
          | idtac
          | exact MI7
          | exact STF7
          | exact V7
          | exact REL7
          | exact WF7
          | exact EAR7
          | exact EHV7
          | exact JA
          | exact JH
          | exact JT
          | exact JB
          | exact JP
          | exact JC
          | exact JS
          | exact JN
          | exact JST ].
        all: try (clear - LO96 SPV3; lia).
        all: try (eapply munch_weaken; [| exact MU47]; unfold sub_fp; cbn [outside]; clear; intros; lia).
        all: try (unfold PA_zsite.wgrow, VSIZE, S_V_OFF; constructor; [right; left; cbn; lia|]; constructor; [right; right; cbn; lia| constructor]).
        all: fail "grow side". }
      assert (LR7 : librep m7 d1 (pws c1) LA2 LBL2).
      { apply (LR_FRAME m4 m7 d1 (pws c1) LA2 LBL2 LR4); [| eapply arena_chain_blocks_of; exact CH2].
        intros a Ha. apply MU47.
        assert (RR : 0 <= a < 2^64 /\ (a < A + 16 + 64 \/ A + 16 + 88 <= a) /\ a < ac_sp F).
        { destruct Ha as [Ha|[Ha|Ha]].
          - destruct Ha as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
            pose proof (fresh_apartW st4 (ac_lb F) LA2 LBL2 (p, A, 16 + 112) b m4 HP4 HbL) as D. cbn [blk_addr blk_size fst snd] in D.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 HbL) as (Q1' & _ & _ & Q4' & _).
            clear - D Hr Q1' Q4' CE ALO AL AH. lia.
          - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
            assert (HbL : In b (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
            pose proof (fresh_apartW st4 (ac_lb F) LA2 LBL2 (p, A, 16 + 112) b m4 HP4 HbL) as D. cbn [blk_addr blk_size fst snd] in D.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 HbL) as (Q1' & _ & _ & Q4' & _).
            clear - D Hr Q1' Q4' CE ALO AL AH. lia.
          - unfold PLIB_W_LO, PLIB_W_HI in Ha. clear - Ha BA1 BA4 BA5 CE ALO AL AH. lia. }
        rewrite wa_unsigned by (clear - RR; lia). cbn [outside]. clear - RR. split; [lia| split; [lia| exact I]]. }
      assert (MC7 : MemInvSc (librepG librep) hp F d7 st4 m7 v2).
      { apply (proj2 (MemInvSc_NL (librepG librep) hp F d7 st4 m7 v2)).
        exists ((p, A, 16 + 112) :: LA2), LBL2. split; [exact NL7|].
        exists p, A, (16 + 112), LA2, d1. split; [reflexivity|]. split; [exact JA|]. split; [exact JH|]. split; [exact JT|]. split; [exact JB|].
        replace (pws v2) with (pws c1) by (unfold pws; rewrite EHV7; reflexivity). exact LR7. }
       
      assert (DIg : dinv (zgrant d1 p (16 + 112))) by (apply zgrant_dinvW; [exact DI1| exact WFd4| lia]).
      assert (PCg : d_pc (zgrant d1 p (16 + 112)) <= d_fe (zgrant d1 p (16 + 112))) by (rewrite G_pc, G_fe; exact PCFE1).
      assert (DI7 : dinv d7) by (eapply prstep_dinv; [exact PS47| exact PCg| exact DIg]).
      assert (PC7 : d_pc d7 <= d_fe d7).
      { destruct PS47 as (pc7 & r7 & E7 & B7 & _). rewrite E7, upd_pr_pcW, upd_pr_feW, G_fe. rewrite G_pc, G_fe in B7. clear - B7 PCFE1. lia. }
      assert (MF7 : mf 0 d d7).
      { replace 0 with (0 + (0 + 0)) by reflexivity.
        eapply mf_trans; [exact MF1| eapply mf_trans; [apply zgrant_mfW; exact PCFE1| apply prstep_mf; [exact PS47| exact PCg]| lia| lia]| lia| lia]. }
      assert (TK7 : d_alloc_n d7 + ZD_TICKS_S < 2^31) by (rewrite JN, KN; exact TKR).
      assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (rewrite JOB, KOB; exact OBR).
      assert (PR47 : presS F (winVS F) m4 m7).
      { eapply (wd_presS_hV F st4 LA2 LBL2 (p, A, 16 + 112) m4 m7 (A + 16 + 64) 24 (ac_sp F + 480 + 16) (ac_sp F + 480 + 24));
          [exact AOK| exact HP4| cbn; lia| cbn; lia| unfold S_V_OFF; lia| unfold S_V_OFF; lia| | exact WM47].
        eapply munch_weaken; [| exact MU47]. unfold sub_fp; cbn [outside]; clear; intros; lia. }
      assert (PR07 : presS F (hnWinOS F hn) m m7).
      { eapply presS_weakenO; [| eapply presS_trans; [eapply presS_trans; [exact PR02| exact PR24]| exact PR47]]. intros a X; unfold hnWinOS; left; exact X. }
       
      assert (QC7' : rw_cells psegsS m7 (mv_arena v2 + 16) ZdStmtDP.fresh_zstream_cells) by (rewrite EAR7; exact QC7).
      assert (HN7 : hn = 0 \/ (ac_sp F - S_DS_FRAME <= hn /\ hn + 8 <= ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF
                  /\ sp + Z.of_nat (cells_size frame) <= hn /\ hn mod 8 = 0 /\ exists w0, rw_cells psegsS m7 hn [C8 w0])).
      { destruct HN as [E|(H1 & H2 & H3 & H4 & _)]; [left; exact E| right].
        unfold S_DS_FRAME, S_DS_SAVES_OFF. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. apply HC7. clear - H1 ALO CE AL. lia. }
       
      assert (LOCW : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.locale_tlsP a -> pclientS F (hnWinOS F hn) a).
      { intros a Ha. right. right.
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.exit_kit_cells_imgP a (or_intror (or_intror Ha))) as (I1 & I2 & I3 & I4 & I5).
        split; [exact I1|]. intros [X|[X|[X|X]]]; [exact (I2 X)| exact (I3 X)| exact (I4 X)| exact (I5 X)]. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ExitKitP.LOCALE_OK_magreeP (pclientS F (hnWinOS F hn)) m m7 PR07 LOCW HLOC) as HLOC7.
      assert (HTK7 : d_alloc_n d7 + (6 + GzCloseM.GZCLOSE_TICKS_S) < 2^31) by (rewrite JN, KN; exact HTK).
      rewrite <- EAR7.
      unfold P_WD_RET_INIT', P_DEFLATEINIT2'.
      eapply (WD_TAIL LR_FRAME LR_VM LR_KINDS KILL HPUT F sp frame d d7 st4 m m7 v2 (d_arena d1) p hn
                (wc_level c4 P) (wc_wb c4 P) (wc_ml c4 P) (wc_st c4 P)
                x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 _ _ _ _ _ _ _ FR fc);
        first [exact AOK| exact MC7| exact DI7| exact PC7| exact TK7| exact OB7| exact PR07| exact MF7| exact FRM7| exact FSZ| exact SP16
              | exact SPV3| exact SPLO| exact ST7| exact WDF7| exact HN7| exact JA| exact QC7'| exact RL| exact RW| exact RM| exact RS
              | exact FRM0| exact HLOC7| exact HTK7| idtac].
      all: fail "tail side".
    -  
      intros slotz m2 y13 y14 y15 y16 FD. cbv zeta. intros V2 N2 MU2 WM2 MI2. change (chb c P) with (u8_val c P) in FD.
      change (set_pc c (chpc c)) with c1 in V2.
      apply evt_done. rewrite FD. cbv beta iota.
      set (ev := nth (Z.to_nat slotz) (mv_h c) hzero) in *.
      destruct (mscan_range 16 0 (u8_val c P) 3 (mv_h c) slotz FD) as (SLR & HKD).
      set (slot := Z.to_N slotz) in *.
      assert (SLT : (slot < 16)%N) by (unfold slot; lia).
      set (e := nthN slot (d_h d1) h_empty) in *.
      assert (Ee : e = nthN slot (d_h d) h_empty) by (unfold e; rewrite KH; reflexivity).
      assert (LDH : length (d_h d) = 16%nat) by exact (vw_h_len _ WF).
      assert (HRe : h_rel hp (nth (N.to_nat slot) (d_h d) h_empty) ev).
      { unfold ev, slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by lia. apply hs_rel_nth; [exact HSR| rewrite LDH; lia]. }
      rewrite <- nthN_nth, <- Ee in HRe.
      assert (HK : h_kind e = K_DEF).
      { rewrite Ee, nthN_nth. unfold slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by lia.
        rewrite <- (hs_rel_kindS hp (d_h d) (mv_h c)) by (try exact HSR; rewrite LDH; lia). exact HKD. }
      assert (INe : In e (d_h d)). { rewrite Ee, nthN_nth. apply nth_In. rewrite LDH. unfold slot in SLT. clear - SLT. lia. }
      destruct (LR_KINDS m d (pws c) LA LBL LR) as (KINDS & _ & _).
      destruct (KINDS e INe) as (KDf & _ & _).
      destruct (proj1 KDf HK) as (z & ds & EO).
      rewrite EO. cbv beta iota. apply implMD_ret.
      destruct ev as [[ek ep] en] eqn:EEV. unfold h_rel in HRe. rewrite EO in HRe. cbn [hpp hnn fst snd] in *.
      destruct HRe as (EK & Hp & EPR & EN).
      assert (Hp1 : 1 <= ep < 2^64) by (pose proof (HPNZ _ _ Hp); lia).
      rewrite (ret_pc_even P_WD_RET_HGET) by (unfold P_WD_RET_HGET; clear; lia).
      assert (HE : nthN slot (d_h d1) h_empty = {| h_kind := K_DEF; h_p := Some (DslZlibS.ZO_def z ds); h_n := h_n e |}).
      { fold e. destruct e as [ek' ep' en']; cbn in HK, EO |- *. subst ek' ep'. reflexivity. }
      assert (PWE : nthN slot (pws c1) 0 = ep).
      { rewrite pws_pwordW. unfold pwordW, slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by lia.
        unfold c1. cbn [mv_h set_pc]. change (nth (Z.to_nat slotz) (mv_h c) (0, 0, 0)) with ev. rewrite EEV. reflexivity. }
      pose proof (wf_h c WFC) as HWF. pose proof (wf_h_len c WFC) as HLc.
      assert (HNV : 0 <= en < 2^64).
      { assert (INv : In (ek, ep, en) (mv_h c)) by (rewrite <- EEV; apply nth_In; rewrite HLc; unfold NHANDLES; lia).
        pose proof (proj1 (Forall_forall _ _) HWF _ INv) as X. cbn in X. destruct X as (_ & _ & X). exact X. }
      assert (ENe : h_n e = en) by (symmetry; exact EN).
       
      pose proof (WDFof m2 _ MU2 WM2 N2) as WDF2.
      assert (ST2 : stk psegsS m2 (ac_lo F) (sp + -80)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
      assert (SI : scr_ivs LA []) by (intros iv []).
      assert (WM02 : wmono psegsS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
      assert (MU02 : munch [(ac_lo F, sp); (ac_sp F + 480 + 16, ac_sp F + 480 + 24)] m m2).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]]; clear - LO96; unfold sub_fp; cbn [outside]; intros; lia. }
      assert (SH2 : stk psegsS m2 sp (ac_sp F)) by (eapply stk_transport_disjoint; [exact SThi| exact MU02| exact WM02| cbn; lia]).
      assert (FRM2 : rw_cells psegsS m2 sp frame) by (eapply rw_cells_transport; [exact FRM| exact MU02| exact WM02| cbn; lia]).
      assert (PR02 : presS F (hnWinOS F hn) m m2).
      { eapply presS_weakenO; [intros a X; unfold hnWinOS; left; exact X|].
        eapply (wd_presS F st LA LBL m m2 (ac_lo F) sp (ac_sp F + 480 + 16) (ac_sp F + 480 + 24)); [exact HP| exact AOK| exact MU02| exact WM02| ..].
        all: unfold S_V_OFF, S_DS_FRAME in *; lia. }
       
      assert (POST : forall (W : list (Z * Z)) (m3 : mem),
        munch W m m3 -> wmono psegsS m m3 -> wbelow W (ac_lo F) (ac_sp F + 480 + 648) ->
        mem_inv psegsS m3 -> stk psegsS m3 (ac_lo F) (ac_sp F) -> VAT psegsS m3 (ac_sp F + 480) c1 -> rw_cells psegsS m3 sp frame ->
        presS F (hnWinOS F hn) m m3 -> (hn <> 0 -> rw_cells psegsS m3 hn [C8 (Z_to_bv 64 en)]) ->
        wdA_postOS librep hp F sp frame d m hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (Some (slot, h_n e, z, ds), d1) st
          (MS (mkR x1 (Z_to_bv 64 sp) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 ep) (Z_to_bv 64 3)
                   (Z_to_bv 64 (sp + -80)) y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               FR (ret_pc x1) fc None m3 (seg_rom psegsS))).
      { intros W m3 MU' WM' WB MI3 STF V3 FRM3 PR3 HC3. unfold wdA_postOS. cbv beta iota.
        assert (SO3 : stdout_file m3 (ps_so st)) by (eapply stdout_file_frame; [exact SO| exact MU'| exact WM'| exact WB| clear - CE ALO AL AH AAB AB47; lia]).
        assert (SCR3 : scratch_ok m3 d1 LA).
        { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact KT| exact HP| | exact MU'| exact WM'| eapply wbelow_scratchW; [exact WB| exact CE]].
          intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m3, c1, ep.
        split; [reflexivity|]. split; [exact FRM0|].
        split; [exact (minvc_close_arm librep hp LR_FRAME LR_VM F d d1 st st m m3 W [] c c1 LA LBL V REL WF CH HP CBK LR AEF PAY CFG IB1 IB2 IB3
                          ERR UP UR SYS SB AUX G23 AOK MU' WM' (warm_of_wbelow _ _ _ _ WB) SI MI3 STF SO3 eq_refl SCR3 V3 REL1 WF1 eq_refl eq_refl
                          KA KH KT KB KP KC KS KN KST)|].
        split; [exact FRM3|]. split; [exact PR3|].
        split; [exact DI1|]. split; [eapply mf_mono; [exact MF1| unfold ArmSpec.GZCLOSE_TICKS_S, GzCloseM.GZCLOSE_TICKS_S; lia]|].
        split; [intros HNZ; exists (Z_to_bv 64 en); split; [exact (HC3 HNZ)| cbv beta iota; unfold wz; rewrite ENe; reflexivity]|].
        split; [lia|]. split; [exact SLT|]. split; [rewrite ENe; exact HNV|]. split; [exact HE| exact PWE]. }
      destruct (Z.eq_dec hn 0) as [HN0|HNZ].
      +  
        eapply (wdp_hit0 FR fc sp (ac_sp F + 480) hn (ac_lo F) Hhn LO96 _ m2 _ ep); [exact HN0| exact Hp1| exact ST2| exact MI2| exact WDF2|].
        intros ST3. apply (POST _ m2 MU02 WM02).
        * unfold wbelow. constructor; [cbn; lia|]. constructor; [cbn; lia| constructor].
        * exact MI2.
        * exact (stk_merge _ _ _ _ _ ST3 SH2 ltac:(lia)).
        * exact V2.
        * exact FRM2.
        * exact PR02.
        * intros X. exfalso. exact (X HN0).
      +  
        destruct (HNB HNZ) as (B1 & B2 & B3 & B4). destruct (HC0 HNZ) as (w0 & HC00).
        assert (HC2 : rw_cells psegsS m2 hn [C8 w0]) by (eapply rw_cells_transport; [exact HC00| exact MU02| exact WM02| cbn; lia]).
        assert (HP2 : RHEAP st (ac_lb F ++ LA ++ LBL) m2).
        { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU02| exact WM02|].
          constructor; [left; cbn; lia|]. constructor; [left; cbn; lia| constructor]. }
        eapply (wdp_hitN FR fc sp (ac_sp F + 480) hn (ac_lo F) Hhn LO96 _ m2 _ ep en w0);
          [clear - B4 ALO CE AL; lia| exact B3| exact Hp1| exact HNV| right; clear - B1; lia| right; clear - B1; lia| exact ST2| exact MI2| exact WDF2| exact HC2|].
        intros m3 MU3 WM3 MI3 ST3 HC3.
        destruct (stk_split _ _ _ hn _ SH2 ltac:(lia)) as [SHa SHb].
        destruct (stk_split _ _ _ (hn + 8) _ SHb ltac:(lia)) as [_ SHc].
        assert (SHa3 : stk psegsS m3 sp hn) by (eapply stk_transport_disjoint; [exact SHa| exact MU3| exact WM3| cbn; lia]).
        assert (SHc3 : stk psegsS m3 (hn + 8) (ac_sp F)) by (eapply stk_transport_disjoint; [exact SHc| exact MU3| exact WM3| cbn; lia]).
        pose proof (stk_release psegsS m3 sp hn _ SHa3 HC3 ltac:(lia)) as X. cbn [cells_size csize Nat.add] in X. change (Z.of_nat 8) with 8 in X.
        pose proof (stk_merge _ _ _ _ _ X SHc3 ltac:(lia)) as SH3.
        apply (POST [(ac_lo F, sp); (ac_sp F + 480 + 16, ac_sp F + 480 + 24); (hn, hn + 8)] m3).
        * eapply munch_trans; [eapply munch_weaken; [| exact MU02]| eapply munch_weaken; [| exact MU3]]; unfold sub_fp; cbn [outside]; intros; lia.
        * eapply wmono_trans; [exact WM02| exact WM3].
        * unfold wbelow. constructor; [cbn; lia|]. constructor; [cbn; lia|]. constructor; [cbn; lia| constructor].
        * exact MI3.
        * exact (stk_merge _ _ _ _ _ ST3 SH3 ltac:(lia)).
        * unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3| rewrite vcells_size; unfold VSIZE; cbn; lia].
        * eapply rw_cells_transport; [exact FRM2| exact MU3| exact WM3| cbn; lia].
        * eapply presS_trans; [exact PR02|]. eapply (presS_storeO F st (LA ++ LBL) m2 m3 _ hn (hn + 8)); [exact HP2| exact AOK| unfold S_DS_FRAME; lia| exact MU3| exact WM3|].
          intros a Ha. unfold hnWinOS. right. split; [exact HNZ| exact Ha].
        * intros _. exact HC3.
  Qed.
End WantDefSiteProof.



Theorem want_def_site_stmtOS_proof {rc : runConstT}
    (gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop)
    (gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop)
    (gz_rhinv gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop)
    (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlibS.zobj -> Z -> Prop) :
  zalloc_siteAS_stmt librep hp -> LR_ARENA_lawS librep -> rmalloc_stmt_e -> towrite_stmt ->
  want_def_tail_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp ->
  want_def_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
Proof.
  intros ZS LRA MAL TW TAIL LRF LRV LRK HPNZ FAR KILL HPUT.
  exact (want_def_site_stmtOS_proof_body gz_defrep gz_infrep gz_rhinv gz_whinv librep hp (ZS LRF LRV LRA MAL TW) TAIL
           LRF LRV LRK HPNZ FAR KILL HPUT).
Qed.
