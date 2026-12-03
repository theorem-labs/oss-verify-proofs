(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSRefileP SysCellsP GzStateP GzCallP GzReadP GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS GzLocaleP GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRdOpsSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzRdOpsNrSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_lib PA_model PA_minv H_u16 H_bounded U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunFacts ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_kit GzqStmtSU GzReadFrameHU GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzqLeafPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdArmsS GzRdDinvS GzRdRunW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError GzReadM GzReadFuel GzRdOpsM GzReadRun GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk GzCloseRunS GzRdStepS GzRdStepPf GzArmRdF2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzEAKeepLoad GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC U_u16_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A42_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU hget0_siteSU_proof note_siteGSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSUf GzRefileMachSU SU_A37_proof SU_A04_H GzPutArmSitesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A42_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A42.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

Lemma S42_ENTRY_arm : SU_ARM_ENTRY 42 = S42_ENTRY.
Proof. vm_compute. reflexivity. Qed.

Lemma mf_sd_pc42 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma vm_wf_sd_pc42 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc42 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. destruct DI as [W L A H0 B I]. constructor.
  - apply vm_wf_sd_pc42; [exact W| exact R].
  - destruct d; exact L.
  - destruct d; exact A.
  - destruct d; exact H0.
  - destruct d; exact B.
  - destruct d; exact I.
Qed.
Lemma sd_pc_h42 : forall (d : DS) x, d_h (sd_pc d x) = d_h d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma cells_size_map_C8_42 : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.

 
Lemma zliftS_ext42 : forall {A} (garb : Z -> Z -> Z) (m1 m2 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d : DS),
  m1 (ZHooksS.hooksS garb) (ZHooksS.gs0 d) = m2 (ZHooksS.hooksS garb) (ZHooksS.gs0 d) ->
  @ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m1 d = @ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m2 d.
Proof.
  intros A garb m1 m2 d E. unfold ZHooksS.zliftS.
  match goal with |- bindD _ ?K1 d = bindD _ ?K2 d => change (K1 d d = K2 d d) end.
  cbv beta. rewrite E. reflexivity.
Qed.

 
Lemma sbind_ret42 : forall {St A B : Type} (m : ZIface.SM St A) (k : A -> ZIface.SM St B) (s : St) x,
  ZIface.sbind m k s = Prog.MRet x -> exists a s1, m s = Prog.MRet (a, s1) /\ k a s1 = Prog.MRet x.
Proof.
  intros St A B m k s x H. unfold ZIface.sbind in H.
  destruct (m s) as [[a s1]| | |]; cbn in H; [exists a, s1; split; [reflexivity| exact H]| discriminate..].
Qed.

 
Lemma gzungetc_m_rc42 : forall strerror_m gz_error_h gz_look_m gz_decomp_m (G : Type) (hk : ZHooksS.gzhooks G)
    (sf ff : nat) (c : Z) (g : GzStateS.gzst) (gh : G) (r : Z) (g' : GzStateS.gzst) (gh' : G),
  @GzRdOpsM.gzungetc_m strerror_m gz_error_h gz_look_m gz_decomp_m G hk sf ff c g gh = Prog.MRet ((r, g'), gh') ->
  r = -1 \/ r = c.
Proof.
  intros strerror_m gz_error_h gz_look_m gz_decomp_m G hk sf ff c g gh r g' gh' H. unfold GzRdOpsM.gzungetc_m in H.
  repeat (cbv zeta beta in H; first
    [ match type of H with (if ?b then _ else _) _ = _ => destruct b end
    | apply sbind_ret42 in H; destruct H as (? & ? & _ & H)
    | match type of H with ZIface.sret _ _ = _ => unfold ZIface.sret in H end ]).
  all: injection H; intros; subst; auto.
Qed.



Lemma gzungetc_sz42 : forall garb (f : nat) sfuel ffuel c g, GzReadSzPf.SZ0 g -> 0 < GzStateS.gz_want g ->
  GzReadSzPf.pk (fun r => GzReadSzPf.SZ0 (snd r))
    (GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
       (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS garb) sfuel ffuel c g).
Proof.
  intros garb f sfuel ffuel c g Z0 W. unfold GzRdOpsM.gzungetc_m.
  match goal with |- GzReadSzPf.pk _ (if ?b then _ else _) => destruct b end;
    [apply GzReadSzPf.pk_ret; exact Z0|].
  apply (GzReadSzPf.pk_bind (fun g1 => GzReadSzPf.SZ0 g1 /\ 0 < GzStateS.gz_want g1)).
  - match goal with |- GzReadSzPf.pk _ (if ?b then _ else _) => destruct b end.
    + apply (GzReadSzPf.pk_bind (fun r => GzReadSzPf.szr g (snd r) /\
               (GzStateS.gz_size (snd r) = 0 -> GzReadM.gz_serious (snd r) = true))).
      * exact (GzReadSzPf.look_sz garb g Z0 W).
      * intros r ((Zr & Wr & _) & _). apply GzReadSzPf.pk_ret. split; [exact Zr | exact Wr].
    + apply GzReadSzPf.pk_ret. split; [exact Z0 | exact W].
  - intros g1 (Z1 & W1).
    match goal with |- GzReadSzPf.pk _ (if ?b then _ else _) => destruct b end;
      [apply GzReadSzPf.pk_ret; exact Z1|].
    apply (GzReadSzPf.pk_bind (fun g2 => GzReadSzPf.SZ0 g2 /\ 0 < GzStateS.gz_want g2)).
    + unfold GzRdOpsM.gz_again_clear.
      match goal with |- GzReadSzPf.pk _ (if ?b then _ else _) => destruct b end.
      * eapply GzReadSzPf.pk_mono; [apply GzReadSzPf.er_fr4 |].
        intros g2 ((S2 & W2) & H2 & A2). unfold GzReadSzPf.SZ0 in *.
        split; [rewrite S2, H2, A2; exact Z1 | rewrite W2; exact W1].
      * apply GzReadSzPf.pk_ret. split; [exact Z1 | exact W1].
    + intros g2 (Z2 & W2).
      apply (GzReadSzPf.pk_bind (fun r => GzReadSzPf.SZ0 (snd r))).
      * match goal with |- GzReadSzPf.pk _ (if ?b then _ else _) => destruct b end.
        -- eapply GzReadSzPf.pk_mono; [exact (GzReadSzPf.skip_sz garb f sfuel ffuel g2 Z2 W2) |].
           intros r (Zr & _). exact Zr.
        -- apply GzReadSzPf.pk_ret. exact Z2.
      * intros r Zr. cbv zeta.
        repeat match goal with |- context [if ?b then _ else _] => destruct b end.
        all: try (apply GzReadSzPf.pk_ret; exact Zr).
        all: eapply GzReadSzPf.pk_bind; [apply GzReadSzPf.er_fr4 |].
        all: intros g4 ((S4 & _) & H4 & A4); apply GzReadSzPf.pk_ret; unfold GzReadSzPf.SZ0 in *; cbn [snd];
             rewrite S4, H4, A4; exact Zr.
Qed.

 
Lemma zliftS_exit_errno42 : forall (segs : list Segment) {A} (garb : Z -> Z -> Z)
    (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (d0 : DS) (a : A) (g : ZHooksS.zgS) (s0 : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  m (ZHooksS.hooksS garb) (ZHooksS.gs0 d0) = Prog.MRet (a, g) ->
  implM segs (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m d0) s0 Q ms ->
  implM segs (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m d0) s0
    (fun r s' ms' => Q r s' ms' /\ DslZlibS.zt_errno (d_t (snd r)) = ZHooksS.gs_errno g) ms.
Proof.
  intros segs A garb m d0 a g s0 Q ms E H.
  pose proof (ZliftSExitP.implMD_tallP segs _ (@ZHooksS.zliftS PState bptr raw_malloc raw_free A garb m) d0 s0 _ Q ms H
                (ZliftSExitP.zliftS_exit A garb m d0 a g s0 E)) as H2.
  eapply implM_mono; [exact H2|]. intros [a' d'] s' ms' [HQ (_ & (ps & _ & Ed) & _)]. cbn [fst snd] in *.
  split; [exact HQ|]. rewrite Ed. destruct d0. reflexivity.
Qed.

Section Post42.
  Context {rc : runConstT}.
  

  Lemma gz_call_post_nobuf42 : forall sp tp LB LBL (X : Z -> Prop) lo m st' d' m' LBL' fc' B,
    GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP USpPres.rpres LibBlkMap.lbl_rel
      (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj) SchedRepSU.sched_fpSU rauxv_ok sp tp LB LBL
      (fun a => X a \/ GzReadP.no_buf a) lo m st' d' m' LBL' fc' B ->
    GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP USpPres.rpres LibBlkMap.lbl_rel
      (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj) SchedRepSU.sched_fpSU rauxv_ok sp tp LB LBL X lo m st' d' m' LBL' fc' B.
  Proof.
    intros sp tp LB LBL X lo m st' d' m' LBL' fc' B ((MI & STK & AUX & HP & LBR & RP & SYSC & ERR & SCH & KL) & XP & ND & IDS).
    refine (conj (conj MI (conj STK (conj AUX (conj HP (conj LBR (conj _ (conj SYSC (conj ERR (conj SCH _)))))))))
                 (conj XP (conj ND IDS))).
    - eapply USpPres.rpres_weaken; [exact RP| lia| intros b Hb; exact Hb|].
      intros a [[Xa|[]]|Ya]; [left; exact Xa| right; exact Ya].
    - intros k Hk. destruct (KL k Hk) as [K|K]; [left; exact K|].
      right. intros a Ha. destruct (K a Ha) as [Xa|[]]. exact Xa.
  Qed.
End Post42.

Section Nr42.
  Context {rc : runConstT}.
  

  Lemma gzungetc_nrK42 : forall (D p : Z) (g : GzStateS.gzst) (c : Z), 32 <= D -> -2147483648 <= c < 2147483648 ->
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      a0 = Z_to_bv 64 c -> bv_unsigned a1 = p ->
      @GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_lbl_relU
        GzCallConcU.gzc_sched_repU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U D 0
        m st d LB LBL ra sp tp fc lo B ->
      GzReadP.rep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m (LibBlkMap.bmap (d_blocks d) LBL) p g ->
      GzStateP.gz_in_heap (LibBlkMap.bmap (d_blocks d) LBL) g (LB ++ LBL) ->
      GzHandleSU.gz_ptrU p -> GzStateS.gz_mode g <> GzStateS.GZ_READ ->
      Monad.implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
          (fun hk => GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
                       (@GzReadFuel.rd_decomp StrError.strerror_m 0) hk 0 0 c g) d) st
        (fun r st' ms' => let '(res, d') := r in
           res = (-1, g) /\ d' = d /\
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (fst res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8
                           s9 s10 s11 t3' t4' t5' t6') F' (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ GzCallP.gz_call_post psegsUS AddrUS.d_fabsent GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU
                  GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU
                  sp tp LB LBL (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d) LBL) p g) lo m st' d' m' LBL fc' B
             /\ GzReadP.rep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m' (LibBlkMap.bmap (d_blocks d') LBL) p g
             /\ (GzCallP.gz_whinv psegsUS m (LibBlkMap.bmap (d_blocks d) LBL) p g ->
                 GzCallP.gz_whinv psegsUS m' (LibBlkMap.bmap (d_blocks d') LBL) p g))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzungetc) fc None m (seg_rom psegsUS)).
  Proof.
    intros D p g c HD Hc32 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc lo B Ha0 Ha1 Hpre Hrep HIH HPU Hm.
    pose proof (bv_unsigned_in_range _ a1) as A1R. unfold bv_modulus in A1R. cbn in A1R. rewrite Ha1 in A1R.
    set (L := LibBlkMap.bmap (d_blocks d) LBL) in *.
    pose proof (GzRdOpsNrSU.nr_modeU _ _ _ _ _ _ Hrep Hm) as HW.
    apply GzRdOpsNrSU.nr_implMU with (r := (-1, g)).
    { unfold GzRdOpsM.gzungetc_m. destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ) eqn:E.
      - apply Z.eqb_eq in E. contradiction.
      - reflexivity. }
    pose proof Hrep as Hrep0. unfold GzReadP.rep, GzStateP.gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & _).
    destruct Hdpre as (HR & _ & _ & _ & _ & HSYSP & _ & _ & HATOP & _).
    destruct HSYSP as (_ & HSTK & HLOD & HMI & _ & _).
    pose proof (GzRdOpsNrSU.nr_belowU _ _ _ GzCallConcU.gzc_rheap_belowU _ _ _ _ _ _ Hrep HR HIH) as HPB.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    set (q := bv_unsigned sp) in *.
    assert (Esp : sp = Z_to_bv 64 q) by (subst q; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Esp.
    apply (GzRdOpsNrSU.gzungetc_nr_machineU ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Ha1 HPU HW Hc L1 L2 L3 L4
             HSTK ltac:(lia) ltac:(lia) ltac:(lia) HMI).
    intros m' a0' a1' MU WM MI' ST' Hc' Ha0'. subst a0'. cbv beta iota.
    rewrite <- Esp.
    assert (Uq : forall x : word, (bv_unsigned x < q - 32 \/ q <= bv_unsigned x) -> m' x = m x)
      by (intros x Hx; exact (GzRdOpsNrSU.munch1_wordU m m' (q - 32) q x MU Hx)).
    pose proof (GzRdOpsNrSU.magree_of_munch1U m m' (q - 32) q MU WM) as MA.
    split; [reflexivity|]. split; [reflexivity|].
    exists t0, t1, t2, a1', a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m'.
    split; [reflexivity|].
    split.
    - exact (GzRdOpsNrSU.nr_callpost _ _ _ _ _ _ _ _ GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rheap_belowU
               GzCallConcU.gzc_rpres_stkU GzCallConcU.gzc_rauxv_frameU GzCallConcU.gzc_sched_frameU
               GzCallConcU.gzc_sched_belowU D 0 32 m m' st d LB LBL ra sp tp fc lo B q _ eq_refl ltac:(lia) Hpre Uq MA WM MI' ST').
    - exact (GzRdOpsNrSU.nr_reppost _ _ _ GzCallConcU.gzc_rheap_belowU GzReadFrameHU.gz_defrepC_heap_frame
               GzReadFrameHU.gz_infrepC_heap_frame m m' L p g st (LB ++ LBL) lo q 32 ltac:(lia) ltac:(lia) HATOP ltac:(lia)
               ltac:(lia) HR HIH Hrep Uq MA WM).
  Qed.
End Nr42.

Section SU42.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Variable GZUNGETC_DEPTH_SU : Z.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawSU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
   
  Hypothesis Z42S : zstepS 42%N = @GzRdArmsS.op_gz_ungetc PState bptr raw_malloc raw_free ps_so set_so_ps StrError.strerror_m
                      (@GzErrorS.gz_error_h) (fun G => @GzReadFuel.rd_look StrError.strerror_m G)
                      (fun G => @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G).
  Hypothesis BK42S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 42%N.
  Hypothesis BKK42S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 42%N.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
   
  Hypothesis GZUD_LE : 32 <= GZUNGETC_DEPTH_SU <= ARM_STACK_SU.
  Hypothesis GZU : @GzRdOpsSU.gzungetc_stmtW2_U rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
                     GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
                     GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC GZUNGETC_DEPTH_SU.
   
  Hypothesis GZOK : forall m L p g,
    GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L p g ->
    List.NoDup (GzStateS.gz_blks g) -> GzCloseRunS.gzclose_ok g.
  Hypothesis GZEA : forall m L p g,
    GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ ->
    (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0).
  Hypothesis GZSZ0 : forall m L p g,
    GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m L p g ->
    GzStateS.gz_mode g = GzStateS.GZ_READ ->
    (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0).
  Hypothesis ZTERR42 : forall (d : DS), ZtInvU.ztinv d -> - 2^31 <= DslZlibS.zt_errno (d_t d) < 2^31.
  Hypothesis RUNK : GzRdRunW.gzungetc_runK_stmt.

   
  Lemma presSU_of_munchG42 : forall F (Wp : Z -> Prop) (Wl : list (Z * Z)) (m m' : mem),
    (forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME) ->
    GLOBALS_TOP <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> Wp a /\ ac_sp F - SU_DS_FRAME <= a) Wl ->
    presSU F Wp m m'.
  Proof.
    intros F Wp Wl m m' KB GT MU WM FW a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (~ Wp x \/ x < ac_sp F - SU_DS_FRAME) -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] Wr IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. destruct (F1 x R) as [F1a F1b]. destruct Hx as [Hx|Hx]; [apply Hx; exact F1a| lia]. }
    apply OUT. unfold pclientSU in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; exact H2| right| right].
    - destruct HC as (b & Hb & Hr). exact (KB b a Hb Hr).
    - unfold PRELRO_LO in HC. lia.
  Qed.

  Lemma presSU_monoG42 : forall F (W W' : Z -> Prop) (m m' : mem), presSU F W m m' -> (forall a, W a -> W' a) -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

  

  Lemma su42_mode_read :
    forall
      (F : actxSU)
      (d : DS)
      (st : PState)
      (ra : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (a0 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (sv : list word)
      (loc : list byte)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (AOK : @suactx_ok rc F)
      (c : vmc)
      (MC : @MemInvSUc rc librep hp F d st m c)
      (DI : dinv d)
      (ROOM : arm_room d)
      (NB0 : @d_nbits bptr zt zobj d = 0)
      (LSV : @length word sv = 13%nat)
      (SV : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (@map word cell C8 sv))
      (LOC : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) [CB 248 loc])
      (FRM : frm0 fc)
      (GR1 : 1 <= @d_steps bptr zt zobj d)
      (GR2 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzBoundS.gz_runU (@d_steps bptr zt zobj d - 1) g)
      (XK : ExitKitUS.exit_kitSU m)
      (FSZ : (28 <= 42)%N → SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d)) <= SysState.FILE_MAX)
      (SAO : (28 <= 42)%N → SysAbsentOk.sys_absent_ok (zt_sys (@d_t bptr zt zobj d)))
      (A16 : ac_sp F mod 16 = 0)
      (ALO : @ATOP rc <= ac_lo F)
      (ARS : ac_lo F + ARM_STACK_SU <= ac_sp F - SU_DS_FRAME)
      (ATR : ac_sp F + SU_TR_FRAME <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (INB : @In block (ac_buf F) (ac_lb F))
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (slot : N)
      (e : handle zobj)
      (y1 : word)
      (y11 : word)
      (y12 : word)
      (y13 : word)
      (y14 : word)
      (y15 : word)
      (m2 : mem)
      (d2 : DS := @sd_pc bptr zt zobj d (if @d_pc bptr zt zobj d <? @d_fe bptr zt zobj d then @d_pc bptr zt zobj d + 1 else @d_pc bptr zt zobj d))
      (c2 : vmc := set_pc c (if @d_pc bptr zt zobj d <? @d_fe bptr zt zobj d then @d_pc bptr zt zobj d + 1 else @d_pc bptr zt zobj d))
      (MC2 : @MemInvSUc rc librep hp F d2 st m2 c2)
      (pv : Z := @nthN Z slot (pws c) 0)
      (A0R : 0 <= pv < 2 ^ 64)
      (SL : (slot < 16)%N)
      (EE : e = @nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj))
      (HK : @h_kind zobj e = K_GZ)
      (HPN : @h_p zobj e ≠ @None zobj)
      (HPA : hp (@h_p zobj e) pv)
      (P0 : 0 < pv)
      (MU2 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m m2)
      (WM2 : wmono psegsUS m m2)
      (PR2 : presSU F (winVSU F) m m2)
      (MF2 : mf 0 d d2)
      (DI2 : dinv d2)
      (LA2 : list block)
      (LBL2 : list block)
      (V2 : VAT psegsUS m2 (ac_sp F + SU_V_OFF) c2)
      (REL2 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d2 c2)
      (WF2 : @vm_wf zt zobj d2)
      (CH2 : arena_chain psegsUS m2 (mv_arena c2) (@d_arena bptr zt zobj d2) LA2)
      (SCR2 : scratch_ok m2 d2 LA2)
      (HP2 : @RHEAP rc st (ac_lb F ++ LA2 ++ LBL2) m2)
      (CB2 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)
      (LR2 : librep m2 d2 (pws c2) LA2 LBL2)
      (AEF2 : @aef_cells zt zobj psegsUS PAEF_BLOCK PAEF_EXT m2 d2)
      (SO2 : stdout_file m2 (ps_so st))
      (P2 : list byte := to_bytes (@d_prog bptr zt zobj d2))
      (PAY2 : bytes_at psegsUS m2 (ac_pay F) P2)
      (CFG2 : bytes_at psegsUS m2 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d2)))
      (IB12 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d2) <= ac_pay F)
      (IB32 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR2 : rw_cells psegsUS m2 RERRNO [C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d2)))])
      (UP2 : stdout_ptr_cells m2)
      (UR2 : prelro_cells0 m2)
      (SYS2 : TrampSysStmtSU.sys_cells m2 (zt_sys (@d_t bptr zt zobj d2)))
      (SB2 : sbufs_cellsSU m2)
      (MEMI2 : mem_inv psegsUS m2)
      (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F))
      (AUX2 : @rauxv_ok rc m2 (ac_ab F))
      (G232 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d2) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzBoundS.gz_runU (@d_steps bptr zt zobj d2) g)
      (WFC2 : vmc_wf c2)
      (PRE2 : u8_pre (ac_sp F + SU_V_OFF) c2 P2)
      (PPOS2 : 0 < ac_pay F)
      (PTOP2 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d2) <= @ATOP rc)
      (E21 : mv_prog c2 = ac_pay F)
      (E22 : mv_prog_len c2 = @zlength Z (@d_prog bptr zt zobj d2))
      (E23 : mv_pc c2 = @d_pc bptr zt zobj d2)
      (E24 : mv_op_off c2 = @d_op_off bptr zt zobj d2)
      (E25 : mv_frame_end c2 = @d_fe bptr zt zobj d2)
      (PB2 : u8ro psegsUS m2 (mv_prog c2) P2)
      (STL2 : stk psegsUS m2 (ac_lo F) (ac_sp F - SU_DS_FRAME))
      (STH2 : stk psegsUS m2 (ac_sp F - SU_DS_FRAME) (ac_sp F))
      (PLO : mv_prog c2 + mv_prog_len c2 <= ac_lo F)
      (UV3 : (A26D.u16D d2).1 = H_u16.u16_val c2 P2)
      (d3 : DS := (A26D.u16D d2).2)
      (c3 : vmc := set_pc c2 (H_u16.u16_pc c2 P2))
      (REL3 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3 : @vm_wf zt zobj d3)
      (K3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d2 d3)
      (PS3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d2 d3)
      (z1 : word)
      (z11 : word)
      (z12 : word)
      (z13 : word)
      (z14 : word)
      (z15 : word)
      (m3 : mem)
      (MU3 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m2 m3)
      (WM3 : wmono psegsUS m2 m3)
      (MI3 : mem_inv psegsUS m3)
      (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3)
      (PB3 : u8ro psegsUS m3 (mv_prog c2) P2)
      (STL3 : stk psegsUS m3 (ac_lo F) (ac_sp F - SU_DS_FRAME))
      (PCFE2 : mv_pc c2 <= mv_frame_end c2)
      (UVB : 0 <= H_u16.u16_val c2 P2 < 2 ^ 16)
      (v : Z := H_u16.u16_val c2 P2 mod (257 + 1))
      (EV : Z.of_N (Z.to_N (A26D.u16D d2).1 mod (257 + 1)) = v)
      (VR : 0 <= v <= 257)
      (PC2 : @d_pc bptr zt zobj d2 <= @d_fe bptr zt zobj d2)
      (MF3 : mf 0 d2 d3)
      (DI3 : dinv d3)
      (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F))
      (DST3 : @d_steps bptr zt zobj d3 = @d_steps bptr zt zobj d2)
      (KP : @d_prog bptr zt zobj d3 = @d_prog bptr zt zobj d2)
      (KC : @d_cfg bptr zt zobj d3 = @d_cfg bptr zt zobj d2)
      (KFE : @d_fe bptr zt zobj d3 = @d_fe bptr zt zobj d2)
      (KH : @d_h bptr zt zobj d3 = @d_h bptr zt zobj d2)
      (KT : @d_t bptr zt zobj d3 = @d_t bptr zt zobj d2)
      (KA : @d_arena bptr zt zobj d3 = @d_arena bptr zt zobj d2)
      (KB : @d_blocks bptr zt zobj d3 = @d_blocks bptr zt zobj d2)
      (KS : @d_sched32 bptr zt zobj d3 = @d_sched32 bptr zt zobj d2)
      (KN : @d_alloc_n bptr zt zobj d3 = @d_alloc_n bptr zt zobj d2)
      (KOB : @d_out_bytes bptr zt zobj d3 = @d_out_bytes bptr zt zobj d2)
      (KOW : @d_out_written bptr zt zobj d3 = @d_out_written bptr zt zobj d2)
      (KDG : @d_digest bptr zt zobj d3 = @d_digest bptr zt zobj d2)
      (KTE : @d_terse bptr zt zobj d3 = @d_terse bptr zt zobj d2)
      (MC3 : @MemInvSUc rc librep hp F d3 st m3 c3)
      (SV3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (@map word cell C8 sv))
      (LOC3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME) [CB 248 loc])
      (PRA23 : presSU F (winArmSU F) m2 m3)
      (MFA : arm_frame d d3)
      (PNZ : pv ≠ 0)
      (PVE : pv = @nthN Z slot (pws c) 0)
      (KH3 : @d_h bptr zt zobj d3 = @d_h bptr zt zobj d2)
      (DH3 : @d_h bptr zt zobj d3 = @d_h bptr zt zobj d)
      (PWS3 : pws c3 = pws c)
      (LA3 : list block)
      (LBL3 : list block)
      (WF3' : @vm_wf zt zobj d3)
      (HP3 : @RHEAP rc st (ac_lb F ++ LA3 ++ LBL3) m3)
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (KE : ∀ e : handle zobj, @In (handle zobj) e (@d_h bptr zt zobj d3) → (@h_kind zobj e = K_DEF ↔ ∃ (z : zstrm) (ds : deflate_state), @h_p zobj e = @Some zobj (ZO_def z ds)) ∧ (@h_kind zobj e = K_INF ↔ ∃ (z : zstrm) (st : inflate_state), @h_p zobj e = @Some zobj (ZO_inf z st)) ∧ (@h_kind zobj e = 0 → @h_p zobj e = @None zobj) ∧ (∃ pv : Z, hp (@h_p zobj e) pv ∧ 0 <= pv < 2 ^ 64) ∧ (@h_kind zobj e = K_RAW ↔ ∃ bs : list Z, @h_p zobj e = @Some zobj (ZO_raw bs)) ∧ (@h_kind zobj e = K_ZBUF ↔ ∃ bs : list Z, @h_p zobj e = @Some zobj (ZO_zbuf bs)) ∧ (@h_kind zobj e = K_GZ ↔ ∃ g : GzStateS.gzst, @h_p zobj e = @Some zobj (ZO_gz g)) ∧ (@h_kind zobj e = K_FD ↔ ∃ fd : Z, @h_p zobj e = @Some zobj (ZO_fd fd)))
      (KG : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d3) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL3) (@nthN Z i (pws c3) 0) g)
      (EIN : @In (handle zobj) e (@d_h bptr zt zobj d3))
      (KGZ : @h_kind zobj e = K_GZ ↔ ∃ g : GzStateS.gzst, @h_p zobj e = @Some zobj (ZO_gz g))
      (g : GzStateS.gzst)
      (HPG : @h_p zobj e = @Some zobj (ZO_gz g))
      (HPG3 : @h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d3) (@h_empty zobj)) = @Some zobj (ZO_gz g))
      (LA4 : list block)
      (LBL4 : list block)
      (MNL4 : @MemInvSUcNL rc hp F d3 st m3 c3 LA4 LBL4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d3))))
      (LR4 : librep m3 d3 (pws c3) LA4 LBL4)
      (V4 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3)
      (REL4 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF4 : @vm_wf zt zobj d3)
      (CH4 : arena_chain psegsUS m3 (mv_arena c3) (@d_arena bptr zt zobj d3) LA4)
      (SCR4 : scratch_ok m3 d3 LA4)
      (HP4 : @RHEAP rc st (ac_lb F ++ LA4 ++ LBL4) m3)
      (BRK4 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)
      (AEF4 : @aef_cells zt zobj psegsUS PAEF_BLOCK PAEF_EXT m3 d3)
      (SO4 : stdout_file m3 (ps_so st))
      (PAY4 : bytes_at psegsUS m3 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d3)))
      (CFG4 : bytes_at psegsUS m3 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d3)))
      (B14 : blk_addr (ac_buf F) <= ac_cfg F)
      (B24 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d3) <= ac_pay F)
      (B34 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR4 : rw_cells psegsUS m3 RERRNO [C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d3)))])
      (SOP4 : stdout_ptr_cells m3)
      (PRE4 : prelro_cells0 m3)
      (SYS4 : TrampSysStmtSU.sys_cells m3 (zt_sys (@d_t bptr zt zobj d3)))
      (SB4 : sbufs_cellsSU m3)
      (MEMI4 : mem_inv psegsUS m3)
      (ST4 : stk psegsUS m3 (ac_lo F) (ac_sp F))
      (AUX4 : @rauxv_ok rc m3 (ac_ab F))
      (GZB4 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d3) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzBoundS.gz_runU (@d_steps bptr zt zobj d3) g)
      (KG4 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d3) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL4) (@nthN Z i (pws c3) 0) g)
      (HINV4 : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL4) pv g)
      (HPGd : @h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj)) = @Some zobj (ZO_gz g))
      (KT3 : @d_t bptr zt zobj d3 = @d_t bptr zt zobj d2)
      (KA3 : @d_arena bptr zt zobj d3 = @d_arena bptr zt zobj d2)
      (KB3 : @d_blocks bptr zt zobj d3 = @d_blocks bptr zt zobj d2)
      (KS3 : @d_sched32 bptr zt zobj d3 = @d_sched32 bptr zt zobj d2)
      (KN3 : @d_alloc_n bptr zt zobj d3 = @d_alloc_n bptr zt zobj d2)
      (KOB3 : @d_out_bytes bptr zt zobj d3 = @d_out_bytes bptr zt zobj d2)
      (DT2 : @d_t bptr zt zobj d2 = @d_t bptr zt zobj d)
      (DB2 : @d_blocks bptr zt zobj d2 = @d_blocks bptr zt zobj d)
      (DN2 : @d_alloc_n bptr zt zobj d2 = @d_alloc_n bptr zt zobj d)
      (DO2 : @d_out_bytes bptr zt zobj d2 = @d_out_bytes bptr zt zobj d)
      (DS2 : @d_steps bptr zt zobj d2 = @d_steps bptr zt zobj d)
      (DL2 : @d_live bptr zt zobj d2 = @d_live bptr zt zobj d)
      (DA2 : @d_arena bptr zt zobj d2 = @d_arena bptr zt zobj d)
      (DT3 : @d_t bptr zt zobj d3 = @d_t bptr zt zobj d)
      (DB3 : @d_blocks bptr zt zobj d3 = @d_blocks bptr zt zobj d)
      (DN3 : @d_alloc_n bptr zt zobj d3 = @d_alloc_n bptr zt zobj d)
      (DO3 : @d_out_bytes bptr zt zobj d3 = @d_out_bytes bptr zt zobj d)
      (DS3 : @d_steps bptr zt zobj d3 = @d_steps bptr zt zobj d)
      (PTR : 0 < pv ∧ pv mod 8 = 0)
      (ROOM4 : arm_room d3)
      (PERM4 : @Permutation N (@map (N * (bptr * Z)) N (@fst N (bptr * Z)) (@d_blocks bptr zt zobj d3)) (LibInvD.slots_blks (@d_h bptr zt zobj d3)))
      (LBLR4 : LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d3) LBL4)
      (NDL4 : @List.NoDup bptr (@map block bptr blk_id LBL4))
      (ND4 : @List.NoDup N (@map (N * (bptr * Z)) N (@fst N (bptr * Z)) (@d_blocks bptr zt zobj d3)))
      (GIH : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL4) g ((ac_lb F ++ LA4) ++ LBL4))
      (DLE : 0 <= GZUNGETC_DEPTH_SU <= ARM_STACK_SU)
      (SPR : ac_lo F + GZUNGETC_DEPTH_SU <= ac_sp F - SU_DS_FRAME)
      (SP16 : (ac_sp F - SU_DS_FRAME) mod 16 = 0)
      (RUNg : GzBoundS.gz_runU (@d_steps bptr zt zobj d - 1) g)
      (STP4 : 0 <= @d_steps bptr zt zobj d3 <= @d_budget bptr zt zobj d3)
      (BUD4 : 0 <= @d_budget bptr zt zobj d3 <= @d_step_max bptr zt zobj d3)
      (SMX4 : @d_step_max bptr zt zobj d3 = 1024 ∨ @d_step_max bptr zt zobj d3 = 4096 ∨ @d_step_max bptr zt zobj d3 = 16384 ∨ @d_step_max bptr zt zobj d3 = 65536)
      (cz : Z := v - 1)
      (CR : -2147483648 <= cz < 2147483648)
      (GND : @List.NoDup N (GzStateS.gz_blks g))
      (SWF4 : SysState.sys_wf (zt_sys (@d_t bptr zt zobj d3)))
      (ENT : GzRdDinvS.rd_entry g)
      (j : Z)
      (RUN : @GzRunFacts.gz_runL (Z * GzStateS.gzst) GzRdDinvS.GZUNGETC_RUN_TICKS j ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, @GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (λ G : Type, @GzReadFuel.rd_look StrError.strerror_m G) (λ G : Type, @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS hk (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL cz g) (GzStateS.gz_blks g) (λ (r : Z * GzStateS.gzst) (kept : list N), @Permutation N (GzStateS.gz_blks r.2) kept))
      (ga1 : Z * GzStateS.gzst)
      (gs1 : ZHooksS.zgS)
      (es1 : list ZHooksD.zev)
      (RR1 : @GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (λ G : Type, @GzReadFuel.rd_look StrError.strerror_m G) (λ G : Type, @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL cz g (@ZHooksS.gs0 bptr d3) = @Prog.MRet (Z * GzStateS.gzst * ZHooksS.zgS) (ga1, gs1))
      (LG1 : ZHooksS.gs_log gs1 = @rev ZHooksD.zev es1 ++ ZHooksS.gs_log (@ZHooksS.gs0 bptr d3))
      (SC1 : ZHooksS.gs_sched32 gs1 = ZHooksS.gs_sched32 (@ZHooksS.gs0 bptr d3))
      (CF1 : ZHooksS.gs_cfg gs1 = ZHooksS.gs_cfg (@ZHooksS.gs0 bptr d3))
      (EV1 : GzRunS.gz_events_ok (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d3)) (GzStateS.gz_blks g) [] es1)
      (TK1 : ZHooksS.gs_tick gs1 = GzRunFacts.gz_tick_end (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d3)) es1)
      (NT1 : Z.of_nat (GzRunS.gz_ntick es1) <= GzRdDinvS.GZUNGETC_RUN_TICKS)
      (RQ1 : @Forall ZHooksD.zev ZLiftFacts.req_okT es1)
      (PK1 : GzRunS.gz_peak 0 es1 <= j)
      (SW1 : SysState.sys_wf (ZHooksS.gs_sys gs1))
      (REL1 : @Permutation N (GzStateS.gz_blks ga1.2) (GzRunS.gz_kept (GzStateS.gz_blks g) es1))
      (AN4 : 0 <= @d_alloc_n bptr zt zobj d3 < 2 ^ 31)
      (MR : GzStateS.gz_mode g = GzStateS.GZ_READ),
    @implM PState psegsUS (Z * DS) ((' (r, g') <- @ZHooksS.zliftS PState bptr raw_malloc raw_free (Z * GzStateS.gzst) ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, @GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (λ G : Type, @GzReadFuel.rd_look StrError.strerror_m G) (λ G : Type, @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS hk (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL cz g);; @ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g') (@h_n zobj e);;; @znote PState bptr ps_so set_so_ps (s (String.String (Ascii.Ascii true true true false false true true false) (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true true true false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ sdecZ cz ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ r ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (GzRdArmsS.gz_errS g') ++ [10]);;; @ret PState bptr zt zobj Z (if r <? 0 then DSL_LIBERR else DSL_OK)) d3) st (@arm_postSU rc librep hp F 42 d m sv (wz (ac_gp F)) (wz RATP)) (MS (mkR (Z_to_bv 64 S42_RET_UNG) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 cz) (Z_to_bv 64 cz) (Z_to_bv 64 pv) z12 z13 z14 z15 a6 a7 (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrUS.f_gzungetc) fc (@None word) m3 (seg_rom psegsUS)).
  Proof.
    intros.
    destruct (proj1 (proj2 HINV4) MR) as (RH & RWQ & RUI & RWB & RCP0).
    lazymatch type of RCP0 with _ /\ _ => destruct RCP0 as [RCP0 _] | _ => idtac end.
    assert (BND : GzBoundS.gz_bndU g).
    { assert (STP : 0 <= d_steps d - 1 <= GzBoundS.GZ_STEPS_MAX).
      { rewrite DS3 in STP4. unfold GzBoundS.GZ_STEPS_MAX.
        destruct SMX4 as [SX|[SX|[SX|SX]]]; rewrite SX in BUD4; clear - GR1 STP4 BUD4; lia. }
      exact (GzBoundS_proof.gz_runU_bnd _ g STP RUNg). }
    assert (RDF3 : SysState.desc_of (zt_sys (d_t d3)) (GzStateS.gz_fd g) <> None ->
                   SysState.s_size (zt_sys (d_t d3)) <= GzReadM.GZ_RD_FILE_MAX).
    { intros D. rewrite DT3 in D |- *.
      exact (GzArmRdF2.rd_f2_of_guard _ (GzStateS.gz_fd g) (FSZ ltac:(lia)) (SAO ltac:(lia)) D). }
    assert (RDW : GzReadRun.gz_rdW g) by exact (conj RWB (conj RWQ RUI)).
    assert (MSGOK : GzReadRun.gz_msgok g).
    { intros EM. destruct HINV4 as (HREP & _).
      destruct HREP as (pa & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                        _ & _ & _ & _ & _ & _ & _ & (_ & _ & MOK & _) & _).
      unfold GzStateP.msg_ok in MOK. destruct (GzStateS.gz_msg g) as [|b s]; [reflexivity|].
      destruct MOK as (NE & _). contradiction (NE EM). }
    assert (RBUF : GzHandleSU.gz_rbufU g) by (intros S0; exact (proj2 (GZSZ0 _ _ _ _ HINV4 MR S0))).
     
    pose proof (GZU pv g cz GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) CR (le_n _) (le_n _)) as CT.
    unfold GzRdOpsP.rdo_contractKD, GzRdOpsP.rdo_contractXD in CT.
    assert (RMT : d_alloc_n d3 + GzRdOpsP.GZUNGETC_TICKS_W < 2^31).
    { unfold GzRdOpsP.GZUNGETC_TICKS_W. destruct ROOM4 as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42. lia. }
    assert (PRA3 : presSU F (winArmSU F) m m3).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply presSU_monoG42; [exact PR2| intros q X; left; exact X]| exact PRA23]. }
    pose proof (@GzArmCallSU.minv_gz_call_pre_roomU rc librep hp F d3 st m3 c3 LA4 LBL4 (ac_sp F - SU_DS_FRAME)
                  GZUNGETC_DEPTH_SU GzRdOpsP.GZUNGETC_TICKS_W (Z_to_bv 64 S42_RET_UNG) fc
                  AOK MNL4 LR4 LR_BLKS DI3 RMT) as PRE0.
    assert (RAE : bv_unsigned (Z_to_bv 64 S42_RET_UNG) mod 2 = 0) by (unfold S42_RET_UNG; vm_compute; reflexivity).
    eapply implMD_bind.
    { eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free psegsUS _ ZHooksD.G0 _ snd
                (fun r kept => Permutation (GzStateS.gz_blks (snd r)) kept) GzRdDinvS.GZUNGETC_RUN_TICKS j d3 slot g st).
      - exact RUN.
      - intros a kept PK. exact PK.
      - exact SWF4.
      - exact HPG3.
      - exact PERM4.
      - exact ND4.
      - exact (proj1 (di_ids _ DI3)).
      - unfold GzRdDinvS.GZUNGETC_RUN_TICKS. lia.
      - unfold GzRdDinvS.GZUNGETC_RUN_TICKS. destruct ROOM4 as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42. lia.
      - refine (zliftS_exit_errno42 psegsUS ZHooksD.G0 _ d3 ga1 gs1 st _ _ RR1 _).
        eapply (ZliftSExitP.zliftS_exit_implM psegsUS _ ZHooksD.G0 _ d3 ga1 gs1 st); [exact RR1|].
         
        lazymatch goal with
        | |- Monad.implM _ _ _ _ (MS (mkR ?w1 ?w2 ?w3 ?w4 ?w5 ?w6 ?w7 ?w8 ?w9 ?w10 ?w11 ?w12 ?w13 ?w14 ?w15 ?w16 ?w17 ?w18
                                        ?w19 ?w20 ?w21 ?w22 ?w23 ?w24 ?w25 ?w26 ?w27 ?w28 ?w29 ?w30 ?w31) _ _ _ _ _ _) =>
            eapply (CT d3 st (ac_lb F ++ LA4) LBL4 m3 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20
                      w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 FR fc (ac_lo F) (ac_ab F))
        end.
        + split; [reflexivity| rewrite unsigned_lit; [reflexivity| lia]].
        + refine (PRE0 (proj1 DLE) SPR (Z.le_refl _) SP16 _ RAE FRM (GzPutArmSitesU.loc_presSU F m m3 XK PRA3)).
          split; apply Z.leb_le; vm_compute; reflexivity.
        + exact (proj1 HINV4).
        + exact GIH.
        + refine (conj _ (conj RH (conj RDW (conj MSGOK (conj RBUF (conj RCP0 (conj (GZEA _ _ _ _ HINV4 MR)
                    (conj (GZSZ0 _ _ _ _ HINV4 MR) BND)))))))).
          unfold GzHandleSU.gz_ptrU. exact PTR.
        + exact (conj RDF3 (conj SWF4 (ZTERR42 d3 (LR_ZTINV _ _ _ _ _ LR4)))).
        + first [ reflexivity | (vm_compute; reflexivity) | (unfold errno_addr; cbn; reflexivity)
                | (match goal with |- ?G => idtac "SU42_XPRE_LEFT" G end; fail 1) ].
        + intros ? []. }
    cbv beta. intros [r1 g1] d5 st5 ms5 (((POST & ER1 & ZX5 & AN5 & SO5) & ERD5) & RF5).
     
    clear CT PRE0 RUN.
    destruct POST as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & F5 & fc5 & m5 & LBL5 & -> &
                      GPOST & LK5 & (GREP5 & GRH5 & GRW5 & GCP5) & SZ5).
    cbn [fst snd] in ER1, ZX5, AN5, SO5, RF5, GREP5, GRH5, GRW5, GCP5, SZ5, ERD5. subst ga1.
    cbv beta in RR1.
    pose proof (gzungetc_m_rc42 _ _ _ _ _ _ _ _ _ _ _ _ _ _ RR1) as RC1.
    assert (R1R : -2^31 <= r1 < 2^31) by (destruct RC1 as [->| ->]; [lia| exact CR]).
    pose proof (gz_call_post_nobuf42 _ _ _ _ _ _ _ _ _ _ _ _ _ GPOST) as GPOSTX.
     
    assert (RSP : GzRdStepS.rd_spre g (ZHooksS.gs0 d3)).
    { refine (conj (conj RH MSGOK) (conj RDW (conj RCP0 (conj BND (conj _ _))))); cbn [ZHooksS.gs_sys ZHooksS.gs0].
      - exact SWF4.
      - exact RDF3. }
    destruct (GzRdStepPf.gzungetc_rstep g (ZHooksS.gs0 d3) cz GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g) (r1, g1) gs1 RSP
                (le_n _) (le_n _) RR1) as (LOWg' & SUMg').
    assert (GM1 : GzStateS.gz_mode g1 = GzStateS.gz_mode g) by (destruct GRH5 as (M1 & _); rewrite M1, MR; reflexivity).
     
    pose proof (gzungetc_sz42 _ _ _ _ _ g (GZSZ0 _ _ _ _ HINV4 MR) (GzReadSzPf.rhinv_want g RH) _ _ _ RR1) as SZ1.
    cbv beta in SZ1. cbn [snd] in SZ1.
    pose proof (@GzEAKeepLoad.gzungetc_m_ear GzStateS.GZ_READ _ _ _ _ _ _ _ _ _ _ _ (fun _ => GZEA _ _ _ _ HINV4 MR) RR1)
      as EA1.
    cbn [snd] in EA1. specialize (EA1 ltac:(rewrite GM1; exact MR)).
     
    assert (NTB : 0 <= Z.of_nat (GzRunS.gz_ntick es1) <= 12) by (unfold GzRdDinvS.GZUNGETC_RUN_TICKS in NT1; lia).
    assert (AN59 : d_alloc_n d3 <= d_alloc_n d5 <= d_alloc_n d3 + 16 /\ d_alloc_n d5 < 2^31).
    { rewrite AN5, TK1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq
        by (destruct ROOM4 as (_ & RM42 & _); unfold ARM_TICKS_MAX in RM42; clear - AN4 NTB RM42; lia).
      destruct ROOM4 as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42. clear - AN4 NTB RM42; lia. }
    assert (AN5R : 0 <= d_alloc_n d5 < 2^31) by (clear - AN59 AN4; lia).
     
    assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d3) LBL4) pv g a -> in_block LBL4 a).
    { intros a [Ha|(b & k & Hb & _ & Lk & Hr)].
      - destruct HINV4 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                            & BI & _) & _).
        destruct BI as (k & Lk & Ak & Sk). exists k.
        split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| clear - Ha Ak Sk; lia].
      - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| exact Hr]. }
     
    destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d3 d5 st st5 m3 m5 c3 LA4 LBL4 LBL5
                (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d3) LBL4) pv g) (ac_sp F - SU_DS_FRAME) fc5 AOK
                ltac:(unfold GzArmCallSU.gzarm_spU; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) MNL4 GPOSTX XIN ZX5 AN5R SO5)
      as (MNL5 & PRS5 & MAG5 & FRM5 & NDB5 & IDS5).
    pose proof MNL5 as (V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & BRK5 & AEF5 & SO5' & PAY5 & CFG5 & B15 & B25 & B35 & ERR5
                        & SOP5 & PRE5 & SYS5 & SB5 & MEMI5 & ST5 & AUX5 & GZB5).
    lazymatch type of GZB5 with _ /\ _ => destruct GZB5 as [GZB5 ASTR5] | _ => idtac end.
    rewrite (ret_pc_even S42_RET_UNG) by (unfold S42_RET_UNG; cbn; lia).
     
    unfold ZArmsGen.hstore.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbv beta.
    set (d6 := sd_h d5 (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |})) in *.
     
    assert (LOC5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (DrvAgree.rw_cells_magree psegsUS _ m3 m5); [exact MAG5| exact LOC3|].
      cbn [cells_size csize]. intros a Ha. lia. }
    destruct (SU_A37_proof.locals_C4 psegsUS m5 _ loc LOC5) as (lx & ly & lw & Llx & Lly & SPL5).
    assert (CW5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + 128) [C4 lw]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 1 1 SPL5) as X. cbn in X. exact X. }
     
    assert (HINV5 : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
                      m5 (LibBlkMap.bmap (d_blocks d5) LBL5) pv g1).
    { split; [exact GREP5|]. split.
      - intros _. split; [exact GRH5|].
        lazymatch goal with
        | |- _ /\ _ /\ _ /\ _ /\ _ /\ _ =>
            exact (conj (proj1 (proj2 GRW5)) (conj (proj2 (proj2 GRW5)) (conj (proj1 GRW5) (conj GCP5 (conj SZ1 EA1)))))
        | |- _ => exact (conj (proj1 (proj2 GRW5)) (conj (proj2 (proj2 GRW5)) (conj (proj1 GRW5) GCP5)))
        end.
      - intros MW. exfalso. rewrite GM1, MR in MW. unfold GzStateS.GZ_READ, GzStateS.GZ_WRITE in MW. lia. }
    destruct (SU_A37_proof.gzrep_gzerror_cells psegsUS _ _ m5 _ pv g1 GREP5 ltac:(lia)) as (msg & GEC5).
    assert (MODE5 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1) = true) by (rewrite GM1, MR; reflexivity).
     
    assert (PHI : pv + 248 <= ac_sp F - SU_DS_FRAME + 128).
    { destruct GREP5 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & BI & _). destruct BI as (k & Lk & Ak & Sk).
      pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5
                    (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & R3 & R4 & _).
      pose proof ATOP_lo as ATL.
      first [ (clear - R1 R2 R3 R4 Ak Sk ATL A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
            | (idtac "SU42_SLOW_PHI"; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (ss42_s3 _ (ac_sp F - SU_DS_FRAME) _ _ _ lw m5 F5 fc5); [exact MEMI5| exact CW5|].
    intros m6 CW6 MU6 WM6 MI6.
    assert (GEC6 : GzqLeaf.gzerror_cells psegsUS m6 pv (GzStateS.gz_mode g1) (GzStateS.gz_err g1) msg).
    { destruct GEC5 as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
      split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
      split; [eapply (rw_cells_transport psegsUS); [exact C1| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]|].
      split; [eapply (rw_cells_transport psegsUS); [exact C2| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]|].
      eapply (rw_cells_transport psegsUS); [exact C3| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]. }
    eapply (GzqLeafPfU.gzerror_stmtSU_proof _ pv (ac_sp F - SU_DS_FRAME + 128) (GzStateS.gz_mode g1) (GzStateS.gz_err g1) msg
              m6 F5 fc5).
    { exact MI6. }
    { right. split; [exact GEC6| unfold GzHandleSU.gz_ptrU; exact PTR]. }
    { right. pose proof ATOP_lo as ATL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
      split; [clear - ATL AR A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia|].
      split; [clear - ATL AR A16 ALO ARS ATR AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      split; [clear - A16; unfold SU_DS_FRAME; Z.div_mod_to_equations; lia|].
      split; [exists (Z_to_bv 64 0); exact CW6| right; first [ (clear - PHI; lia) | (idtac "SU42_SLOW_GE"; lia) ]]. }
    { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE5 in NS.
      rewrite (proj2 (Z.eqb_neq pv 0)) in NS by (clear - P0; lia).
      rewrite (proj2 (Z.eqb_neq (ac_sp F - SU_DS_FRAME + 128) 0)) in NS
        by (pose proof ATOP_lo as ATL; clear - ATL A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia).
      cbn in NS. discriminate NS. }
    intros m7 e11 e12 e13 STO CE7 MU7 WM7 MI7.
     
    rewrite (ret_pc_even S42_RET_GZERR) by (unfold S42_RET_GZERR; cbn; lia).
    pose proof GEC6 as (_ & _ & _ & ER6 & _). unfold GzStateS.gz_s32 in ER6.
    eapply (ss42_s4 _ (ac_sp F - SU_DS_FRAME) (GzStateS.gz_err g1)); [exact ER6| exact MI7| exact CE7|].
    apply evt_done.
     
    pose proof HINV4 as ((pa7 & ma7 & ia7 & oa7 & nx7 & st7 & jk7 & hw7 & ef7 & rs7 & fn7 & ni7 & no7 & ao7 & pd17 & pd27
                          & zr17 & zr27 & BI4 & _) & _).
    assert (MCI7 : MemInvSUc librep hp F d6 st5 m7 c3).
    { destruct (SU_A37_proof.zlift_exit_fields38 d3 d5 ZX5) as (XH5 & XA5 & XS5 & XT5).
      pose proof RF5 as RF5c. destruct RF5 as (FR6 & nb & FINC & DB5 & DH5r & PERM6 & NDB5r & NBF).
      pose proof GPOSTX as ((_ & _ & _ & _ & LBR5 & _) & _).
      assert (NDL5 : List.NoDup (map blk_id LBL5)).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP5) as ND. rewrite !map_app in ND.
        apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
      assert (LKEEP : ZliftSRefileP.gz_lkeep d3 d5 LBL4 LBL5) by exact LK5.
      destruct (ZliftSRefileP.refile_lbl d3 d5 FR6 nb LBL4 LBL5 DB5 LBLR4 LBR5 ND4 NDB5r NDL5 LKEEP) as (NL & ELBL & LRNL).
      destruct (GzRefileMachSU.refile_machU hp F d3 d5 st st5 m3 m5 c3 LA4 LBL4 LBL5 (ac_sp F - SU_DS_FRAME) fc5 slot g g1
                  GzRdDinvS.GZUNGETC_RUN_TICKS
                  AOK ltac:(unfold GzArmCallSU.gzarm_spU; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) MNL4 GPOSTX SL HPG3
                  BI4 PERM4 ND4 LBLR4 RF5c) as (M2 & M3).
      assert (DH6 : d_h d6 = set_nthN slot (d_h d3)
                      {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n (nthN slot (d_h d3) h_empty) |}).
      { change (d_h d6) with (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |}).
        rewrite XH5, DH3, <- EE. reflexivity. }
      assert (LR6 : librep m5 d6 (pws c3) LA4 LBL5).
      { pose proof (LR_ZTINV _ _ _ _ _ LR4) as ZTI4.
        pose proof ZTI4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSM4).
        lazymatch type of GSM4 with _ /\ _ => destruct GSM4 as [GSM4 _] | _ => idtac end.
        eapply (LR_REFILE_GZ m3 m5 d3 d6 (pws c3) LA4 LBL4 LBL5 slot g g1 (DslZlibS.zt_sys (d_t d5))
                  (DslZlibS.zt_errno (d_t d5)) FR6 nb NL);
          [ exact LR4 | exact SL | exact HPG3 | exact DH6 | exact XT5 | exact XA5 | exact FINC | exact DB5 | exact ELBL
          | exact LRNL | exact ND4 | exact NDB5r | (rewrite DH6; exact PERM6) | idtac | exact HINV5 | exact M2
          | exact M3 ].
        eapply (SU_A37_proof.ztinv_refileU d3 d6 slot _ (DslZlibS.zt_sys (d_t d5)) (DslZlibS.zt_errno (d_t d5)) ZTI4 XT5 DH6).
        1: intros z ds E; cbn in E; discriminate E.
        1: intros z s0 E; cbn in E; discriminate E.
        1: intros g0 E; cbn in E; injection E as <-; cbn [h_n]; rewrite GM1, DH3, <- EE; exact (GSM4 e g EIN HPG).
         
        all: rewrite ERD5; exact (GzRdErrno.gzungetc_errno ZHooksD.G0 _ _ _ _ g (ZHooksS.gs0 d3) _ gs1
                                   (ZTERR42 d3 (LR_ZTINV _ _ _ _ _ LR4)) RR1). }
      assert (E5x : nth (N.to_nat slot) (d_h d5) h_empty = e).
      { rewrite XH5, DH3, <- nthN_nth. symmetry. exact EE. }
      assert (HS6 : hs_rel hp (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |})
                      (mv_h c3)).
      { assert (HS5 : hs_rel hp (d_h d5) (mv_h c3)) by (clear - REL5; unfold vm_rel in REL5; tauto).
        rewrite set_nthN_set_nth. apply (SU_A37_proof.hs_rel_set_nth38 hp _ _ _ _ h_empty HS5).
        rewrite E5x. intros [[k p] n] (Hk & Hp & Hr & Hn). unfold h_rel. cbn [h_kind h_p h_n].
        rewrite HPG in Hp. pose proof (LR_HP_NZ _ _ Hp) as PNZ7.
        split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; lia|]. split; [exact Hr | exact Hn]. }
      assert (WF6 : vm_wf d6).
      { apply SU_A37_proof.vm_wf_sd_h38;
          [exact WF5 | rewrite set_nthN_set_nth, SU_A37_proof.set_nth_length38; exact (vw_h_len _ WF5) |].
        pose proof (vw_h _ WF5) as FH5. rewrite set_nthN_set_nth. apply Forall_forall. intros x Hx.
        destruct (SU_A37_proof.In_set_nth38 _ _ _ _ Hx) as [->|Hx'].
        - assert (EIN5 : In e (d_h d5)) by (rewrite XH5; exact EIN).
          pose proof (proj1 (Forall_forall _ _) FH5 e EIN5) as (K1 & N1). cbn [h_kind h_n]. rewrite <- HK.
          split; [exact K1 | exact N1].
        - exact (proj1 (Forall_forall _ _) FH5 x Hx'). }
      assert (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c3) by (apply SU_A37_proof.vm_rel_sd_h38; [exact REL5 | exact HS6]).
       
      assert (GZB6 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h d6) h_empty) = Some (ZO_gz g0) ->
                       GzBoundS.gz_runU (d_steps d6) g0).
      { intros i g0 Hi Hg. change (d_steps d6) with (d_steps d5).
        change (d_h d6) with (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |}) in Hg.
        rewrite nthN_nth, set_nthN_set_nth in Hg.
        destruct (N.eq_dec i slot) as [->|NEi].
        - rewrite nth_set_nth_same in Hg by (rewrite (vw_h_len _ WF5); clear - SL; lia).
          cbn in Hg. injection Hg as <-. rewrite XS5, DS3.
          replace (d_steps d) with (d_steps d - 1 + 1) by (clear; lia).
          apply (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g1); [clear - GR1; lia| exact RUNg| exact LOWg'| exact SUMg'].
        - rewrite nth_set_nth_other in Hg by (clear - NEi; lia).
          rewrite <- nthN_nth in Hg. exact (GZB5 i g0 Hi Hg). }
      assert (MNL6 : MemInvSUcNL hp F d6 st5 m5 c3 LA4 LBL5 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d6)))).
      { split; [exact V5|]. split; [exact REL6|]. split; [exact WF6|]. split; [exact CH5|]. split; [exact SCR5|].
        split; [exact HP5|]. split; [exact BRK5|]. split; [exact AEF5|]. split; [exact SO5'|]. split; [exact PAY5|].
        split; [exact CFG5|]. split; [exact B15|]. split; [exact B25|]. split; [exact B35|]. split; [exact ERR5|].
        split; [exact SOP5|]. split; [exact PRE5|]. split; [exact SYS5|]. split; [exact SB5|]. split; [exact MEMI5|].
        split; [exact ST5|]. split; [exact AUX5 | (lazymatch goal with |- _ /\ _ => split; [exact GZB6 | exact ASTR5] | |- _ => exact GZB6 end)]. }
      assert (MCI5 : MemInvSUc librep hp F d6 st5 m5 c3).
      { apply (proj2 (MemInvSUc_NL librep hp F d6 st5 m5 c3)). exists LA4, LBL5. split; [exact MNL6 | exact LR6]. }
      replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in MU7 by lia.
      assert (MU57 : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] m5 m7)
        by (eapply munch_trans; [exact MU6 | exact MU7]).
      assert (WM57 : wmono psegsUS m5 m7) by (eapply wmono_trans; [exact WM6 | exact WM7]).
      assert (ST7 : stk psegsUS m7 (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegsUS m5 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F) ST5
                    ltac:(clear - A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [SA7 SB7].
        destruct (stk_split psegsUS m5 (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 132) (ac_sp F) SB7
                    ltac:(clear - A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [_ SC7].
        pose proof (stk_of_rw_cells psegsUS m7 _ _ CE7) as SM7. rewrite SU_A37_proof.cells_size_C4_38 in SM7.
        replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in SM7 by lia.
        eapply (stk_merge psegsUS m7 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F));
          [ eapply (stk_transport_disjoint psegsUS); [exact SA7 | exact MU57 | exact WM57 | cbn [disjoint_from]; lia]
          | eapply (stk_merge psegsUS m7 _ (ac_sp F - SU_DS_FRAME + 132) (ac_sp F));
              [ exact SM7
              | eapply (stk_transport_disjoint psegsUS); [exact SC7 | exact MU57 | exact WM57 | cbn [disjoint_from]; lia]
              | clear - A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia ]
          | clear - A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia ]. }
      assert (V7 : VAT psegsUS m7 (ac_sp F + SU_V_OFF) c3).
      { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V5 | exact MU57 | exact WM57 |].
        rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME in *; lia. }
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d6 d6 st5 m5 m7
                [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] c3 c3);
        first [ exact AOK | exact MCI5 | exact MU57 | exact WM57 | exact MI7 | exact ST7 | exact V7 | exact REL6
              | exact WF6 | reflexivity | apply Z.le_refl
              | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia)
              | (match goal with |- ?G => idtac "MCI7_LEFT" G end; fail 1) ]. }
     
    assert (LX7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME) [CB 128 lx]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 0 1 SPL5) as X. cbn in X. rewrite ?Z.add_0_r in X.
      eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia].
      eapply (rw_cells_transport psegsUS); [exact X| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]; lia]. }
    assert (LY7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME + 132) [CB 116 ly]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 2 1 SPL5) as X. cbn in X.
      eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia].
      eapply (rw_cells_transport psegsUS); [exact X| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]; lia]. }
    assert (LOC7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME) [CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g1)) ++ ly)]).
    { apply SU_A37_proof.locals_merge; [exact Llx| exact Lly|].
      apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ [CB 128 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 ly])).
      split; [exact LX7|].
      apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g1))] [CB 116 ly])).
      split.
      - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 128) by (cbn; lia) end. exact CE7.
      - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 132) by (cbn; lia) end. exact LY7. }
    assert (SV7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_42 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia].
      eapply (rw_cells_transport psegsUS); [| exact MU6| exact WM6| cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia].
      eapply (DrvAgree.rw_cells_magree psegsUS _ m3 m5); [exact MAG5| exact SV3|].
      intros a Ha. unfold SU_DS_SAVES_OFF in *. lia. }
    assert (FR7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME)
                    ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g1)) ++ ly)] ++ map C8 sv)).
    { apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ _ _)). split; [exact LOC7|].
      match goal with |- rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
      exact SV7. }
     
    assert (OB6 : d_out_bytes d6 + 239 < 2^63).
    { assert (E : d_out_bytes d6 = d_out_bytes d3) by (subst d6; rewrite ZX5; reflexivity).
      destruct ROOM4 as (_ & _ & RM43). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM43. clear - E RM43; lia. }
     
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d6 st5 m7 c3
                SU_A42_note.ZF_gz_ungetc42
                (SU_A42_note.ug42_line cz r1 (GzStateS.gz_err g1))
                (SU_A42_note.ug42_args cz r1 (GzStateS.gz_err g1))
                S42_FMT [] ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g1)) ++ ly)] ++ map C8 sv));
        [ exact AOK
        | exact MCI7
        | exact FR7
        | pose proof (cells_size_map_C8_42 sv) as CS; rewrite LSV in CS; cbn [cells_size app csize];
          first [ (clear - CS; unfold SU_DS_FRAME in *; lia) | (idtac "SU42_SLOW_N1"; unfold SU_DS_FRAME in *; lia) ]
        | unfold SU_DS_FRAME; clear - A16; lia
        | first [ (clear - A16 ALO ARS ATR AB47; lia) | (idtac "SU42_SLOW_N3"; lia) ]
        | first [ (clear - A16 ALO ARS ATR AB47; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia)
                | (idtac "SU42_SLOW_N4"; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia) ]
        | cbn [u64s map app concat]; apply bytes_at_nil;
          pose proof ATOP_lo as ATL; pose proof (@ATOP_range rc) as AR; unfold ATOP_MIN, ATOP_MAX in AR;
          first [ (clear - ATL AR A16 ALO ARS ATR AB47; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia)
                | (idtac "SU42_SLOW_N5"; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia) ]
        | exact SU_A42_note.ug42_fmt_static
        | apply SU_A42_note.ug42_args_static; [exact CR| exact R1R| exact ER6]
        | apply SU_A42_note.ug42_renders_args; [exact CR| exact R1R| exact ER6]
        | apply SU_A42_note.ug42_fp_calls_args
        | apply SU_A42_note.ug42_line_len
        | apply SU_A42_note.ug42_line_bytes
        | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME;
          first [ (clear - A16 ALO ARS ATR AB47; lia) | (idtac "SU42_SLOW_N6"; lia) ]
        | exact OB6
        | exact FRM5 ]. }
    cbv beta. intros [] d8 st8 ms8 PO8.
    destruct PO8 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                     & MC8 & FRM8 & PR78 & MU8 & WM8).
    cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
     
    assert (PC3 : d_pc d3 <= d_fe d3) by (destruct ROOM4 as (RP & _); exact RP).
    assert (PC5 : d_pc d5 <= d_fe d5) by (rewrite ZX5; cbn; exact PC3).
    assert (MF35 : mf 16 d3 d5).
    { clear - ZX5 AN59 PC3. rewrite ZX5. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
    assert (MF56 : mf 0 d5 d6).
    { clear - PC5. subst d6. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
    assert (PC6 : d_pc d6 <= d_fe d6) by (subst d6; cbn; exact PC5).
    pose proof (SU_A42_note.ug42_line_len cz r1 (GzStateS.gz_err g1)) as LL1.
    assert (MF68 : mf 1 d6 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A42_note.ug42_line cz r1 (GzStateS.gz_err g1)) d6))
      by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [clear - LL1; lia| exact PC6]).
    assert (MF08 : mf (0 + 0 + 16 + 0 + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A42_note.ug42_line cz r1 (GzStateS.gz_err g1)) d6)).
    { eapply mf_trans; [| exact MF68| lia| lia].
      eapply mf_trans; [| exact MF56| lia| lia].
      eapply mf_trans; [| exact MF35| lia| lia].
      eapply mf_trans; [exact MF2| exact MF3| lia| lia]. }
    assert (AF8 : arm_frame d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A42_note.ug42_line cz r1 (GzStateS.gz_err g1)) d6))
      by (eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
     
    assert (KB8 : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME).
    { intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 (in_or_app _ _ _ (or_introl Hb)))
        as (_ & _ & _ & R4 & _). pose proof ATOP_lo as ATL.
      first [ (clear - R4 Hr ATL A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
            | (idtac "SU42_SLOW_KB8"; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
    assert (GT8 : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME).
    { pose proof ATOP_lo as ATL.
      first [ (clear - ATL A16 ALO ARS ATR AB47; unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia)
            | (idtac "SU42_SLOW_GT8"; unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
    assert (PR56 : presSU F (winArmSU F) m5 m6).
    { eapply presSU_of_munchG42; [exact KB8| exact GT8| exact MU6| exact WM6|].
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
      split; [right; unfold winDSU, SU_DS_SAVES_OFF; lia| lia]. }
    assert (PR67 : presSU F (winArmSU F) m6 m7).
    { eapply presSU_of_munchG42; [exact KB8| exact GT8| exact MU7| exact WM7|].
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
      split; [right; unfold winDSU, SU_DS_SAVES_OFF; lia| lia]. }
    assert (PR08 : presSU F (winArmSU F) m m8).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply presSU_monoG42; [exact PR78| intros q X; left; exact X]].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact PR67].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact PR56].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA3| exact PRS5]. }
     
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM8) as [LO8 SV8].
    match type of SV8 with rw_cells _ _ ?A _ =>
      replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV8 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
     
    rewrite (ret_pc_even S42_RET_NOTE) by (unfold S42_RET_NOTE; cbn; lia).
    apply implMD_ret.
    eapply (ss42_s5 _ (ac_sp F - SU_DS_FRAME) r1 m8 FR8 fc8); [exact R1R|].
    apply evt_done.
    unfold arm_postSU. cbv beta iota.
    do 31 eexists.
    split; [reflexivity|].
    split; [exact FC8|].
    split; [destruct (r1 <? 0); cbv [DSL_OK DSL_LIBERR]; lia|].
    split; [eexists; exact MC8|].
    split; [exact SV8|].
    split; [exact LO8|].
    split; [exact PR08| exact AF8].
  Qed.

  Lemma su42_mode_nr :
    forall
      (F : actxSU)
      (d : DS)
      (st : PState)
      (ra : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (a0 : word)
      (a1 : word)
      (a2 : word)
      (a3 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (sv : list word)
      (loc : list byte)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (AOK : @suactx_ok rc F)
      (c : vmc)
      (MC : @MemInvSUc rc librep hp F d st m c)
      (DI : dinv d)
      (ROOM : arm_room d)
      (NB0 : @d_nbits bptr zt zobj d = 0)
      (LSV : @length word sv = 13%nat)
      (SV : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (@map word cell C8 sv))
      (LOC : rw_cells psegsUS m (ac_sp F - SU_DS_FRAME) [CB 248 loc])
      (FRM : frm0 fc)
      (GR1 : 1 <= @d_steps bptr zt zobj d)
      (GR2 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzBoundS.gz_runU (@d_steps bptr zt zobj d - 1) g)
      (XK : ExitKitUS.exit_kitSU m)
      (FSZ : (28 <= 42)%N → SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d)) <= SysState.FILE_MAX)
      (A16 : ac_sp F mod 16 = 0)
      (ALO : @ATOP rc <= ac_lo F)
      (ARS : ac_lo F + ARM_STACK_SU <= ac_sp F - SU_DS_FRAME)
      (ATR : ac_sp F + SU_TR_FRAME <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (INB : @In block (ac_buf F) (ac_lb F))
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (slot : N)
      (e : handle zobj)
      (y1 : word)
      (y11 : word)
      (y12 : word)
      (y13 : word)
      (y14 : word)
      (y15 : word)
      (m2 : mem)
      (d2 : DS := @sd_pc bptr zt zobj d (if @d_pc bptr zt zobj d <? @d_fe bptr zt zobj d then @d_pc bptr zt zobj d + 1 else @d_pc bptr zt zobj d))
      (c2 : vmc := set_pc c (if @d_pc bptr zt zobj d <? @d_fe bptr zt zobj d then @d_pc bptr zt zobj d + 1 else @d_pc bptr zt zobj d))
      (MC2 : @MemInvSUc rc librep hp F d2 st m2 c2)
      (pv : Z := @nthN Z slot (pws c) 0)
      (A0R : 0 <= pv < 2 ^ 64)
      (SL : (slot < 16)%N)
      (EE : e = @nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj))
      (HK : @h_kind zobj e = K_GZ)
      (HPN : @h_p zobj e ≠ @None zobj)
      (HPA : hp (@h_p zobj e) pv)
      (P0 : 0 < pv)
      (MU2 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m m2)
      (WM2 : wmono psegsUS m m2)
      (PR2 : presSU F (winVSU F) m m2)
      (MF2 : mf 0 d d2)
      (DI2 : dinv d2)
      (LA2 : list block)
      (LBL2 : list block)
      (V2 : VAT psegsUS m2 (ac_sp F + SU_V_OFF) c2)
      (REL2 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d2 c2)
      (WF2 : @vm_wf zt zobj d2)
      (CH2 : arena_chain psegsUS m2 (mv_arena c2) (@d_arena bptr zt zobj d2) LA2)
      (SCR2 : scratch_ok m2 d2 LA2)
      (HP2 : @RHEAP rc st (ac_lb F ++ LA2 ++ LBL2) m2)
      (CB2 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)
      (LR2 : librep m2 d2 (pws c2) LA2 LBL2)
      (AEF2 : @aef_cells zt zobj psegsUS PAEF_BLOCK PAEF_EXT m2 d2)
      (SO2 : stdout_file m2 (ps_so st))
      (P2 : list byte := to_bytes (@d_prog bptr zt zobj d2))
      (PAY2 : bytes_at psegsUS m2 (ac_pay F) P2)
      (CFG2 : bytes_at psegsUS m2 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d2)))
      (IB12 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d2) <= ac_pay F)
      (IB32 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR2 : rw_cells psegsUS m2 RERRNO [C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d2)))])
      (UP2 : stdout_ptr_cells m2)
      (UR2 : prelro_cells0 m2)
      (SYS2 : TrampSysStmtSU.sys_cells m2 (zt_sys (@d_t bptr zt zobj d2)))
      (SB2 : sbufs_cellsSU m2)
      (MEMI2 : mem_inv psegsUS m2)
      (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F))
      (AUX2 : @rauxv_ok rc m2 (ac_ab F))
      (G232 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d2) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzBoundS.gz_runU (@d_steps bptr zt zobj d2) g)
      (WFC2 : vmc_wf c2)
      (PRE2 : u8_pre (ac_sp F + SU_V_OFF) c2 P2)
      (PPOS2 : 0 < ac_pay F)
      (PTOP2 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d2) <= @ATOP rc)
      (E21 : mv_prog c2 = ac_pay F)
      (E22 : mv_prog_len c2 = @zlength Z (@d_prog bptr zt zobj d2))
      (E23 : mv_pc c2 = @d_pc bptr zt zobj d2)
      (E24 : mv_op_off c2 = @d_op_off bptr zt zobj d2)
      (E25 : mv_frame_end c2 = @d_fe bptr zt zobj d2)
      (PB2 : u8ro psegsUS m2 (mv_prog c2) P2)
      (STL2 : stk psegsUS m2 (ac_lo F) (ac_sp F - SU_DS_FRAME))
      (STH2 : stk psegsUS m2 (ac_sp F - SU_DS_FRAME) (ac_sp F))
      (PLO : mv_prog c2 + mv_prog_len c2 <= ac_lo F)
      (UV3 : (A26D.u16D d2).1 = H_u16.u16_val c2 P2)
      (d3 : DS := (A26D.u16D d2).2)
      (c3 : vmc := set_pc c2 (H_u16.u16_pc c2 P2))
      (REL3 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF3 : @vm_wf zt zobj d3)
      (K3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d2 d3)
      (PS3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d2 d3)
      (z1 : word)
      (z11 : word)
      (z12 : word)
      (z13 : word)
      (z14 : word)
      (z15 : word)
      (m3 : mem)
      (MU3 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] m2 m3)
      (WM3 : wmono psegsUS m2 m3)
      (MI3 : mem_inv psegsUS m3)
      (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3)
      (PB3 : u8ro psegsUS m3 (mv_prog c2) P2)
      (STL3 : stk psegsUS m3 (ac_lo F) (ac_sp F - SU_DS_FRAME))
      (PCFE2 : mv_pc c2 <= mv_frame_end c2)
      (UVB : 0 <= H_u16.u16_val c2 P2 < 2 ^ 16)
      (v : Z := H_u16.u16_val c2 P2 mod (257 + 1))
      (EV : Z.of_N (Z.to_N (A26D.u16D d2).1 mod (257 + 1)) = v)
      (VR : 0 <= v <= 257)
      (PC2 : @d_pc bptr zt zobj d2 <= @d_fe bptr zt zobj d2)
      (MF3 : mf 0 d2 d3)
      (DI3 : dinv d3)
      (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F))
      (DST3 : @d_steps bptr zt zobj d3 = @d_steps bptr zt zobj d2)
      (KP : @d_prog bptr zt zobj d3 = @d_prog bptr zt zobj d2)
      (KC : @d_cfg bptr zt zobj d3 = @d_cfg bptr zt zobj d2)
      (KFE : @d_fe bptr zt zobj d3 = @d_fe bptr zt zobj d2)
      (KH : @d_h bptr zt zobj d3 = @d_h bptr zt zobj d2)
      (KT : @d_t bptr zt zobj d3 = @d_t bptr zt zobj d2)
      (KA : @d_arena bptr zt zobj d3 = @d_arena bptr zt zobj d2)
      (KB : @d_blocks bptr zt zobj d3 = @d_blocks bptr zt zobj d2)
      (KS : @d_sched32 bptr zt zobj d3 = @d_sched32 bptr zt zobj d2)
      (KN : @d_alloc_n bptr zt zobj d3 = @d_alloc_n bptr zt zobj d2)
      (KOB : @d_out_bytes bptr zt zobj d3 = @d_out_bytes bptr zt zobj d2)
      (KOW : @d_out_written bptr zt zobj d3 = @d_out_written bptr zt zobj d2)
      (KDG : @d_digest bptr zt zobj d3 = @d_digest bptr zt zobj d2)
      (KTE : @d_terse bptr zt zobj d3 = @d_terse bptr zt zobj d2)
      (MC3 : @MemInvSUc rc librep hp F d3 st m3 c3)
      (SV3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (@map word cell C8 sv))
      (LOC3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME) [CB 248 loc])
      (PRA23 : presSU F (winArmSU F) m2 m3)
      (MFA : arm_frame d d3)
      (PNZ : pv ≠ 0)
      (PVE : pv = @nthN Z slot (pws c) 0)
      (KH3 : @d_h bptr zt zobj d3 = @d_h bptr zt zobj d2)
      (DH3 : @d_h bptr zt zobj d3 = @d_h bptr zt zobj d)
      (PWS3 : pws c3 = pws c)
      (LA3 : list block)
      (LBL3 : list block)
      (WF3' : @vm_wf zt zobj d3)
      (HP3 : @RHEAP rc st (ac_lb F ++ LA3 ++ LBL3) m3)
      (LR3 : librep m3 d3 (pws c3) LA3 LBL3)
      (KE : ∀ e : handle zobj, @In (handle zobj) e (@d_h bptr zt zobj d3) → (@h_kind zobj e = K_DEF ↔ ∃ (z : zstrm) (ds : deflate_state), @h_p zobj e = @Some zobj (ZO_def z ds)) ∧ (@h_kind zobj e = K_INF ↔ ∃ (z : zstrm) (st : inflate_state), @h_p zobj e = @Some zobj (ZO_inf z st)) ∧ (@h_kind zobj e = 0 → @h_p zobj e = @None zobj) ∧ (∃ pv : Z, hp (@h_p zobj e) pv ∧ 0 <= pv < 2 ^ 64) ∧ (@h_kind zobj e = K_RAW ↔ ∃ bs : list Z, @h_p zobj e = @Some zobj (ZO_raw bs)) ∧ (@h_kind zobj e = K_ZBUF ↔ ∃ bs : list Z, @h_p zobj e = @Some zobj (ZO_zbuf bs)) ∧ (@h_kind zobj e = K_GZ ↔ ∃ g : GzStateS.gzst, @h_p zobj e = @Some zobj (ZO_gz g)) ∧ (@h_kind zobj e = K_FD ↔ ∃ fd : Z, @h_p zobj e = @Some zobj (ZO_fd fd)))
      (KG : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d3) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL3) (@nthN Z i (pws c3) 0) g)
      (EIN : @In (handle zobj) e (@d_h bptr zt zobj d3))
      (KGZ : @h_kind zobj e = K_GZ ↔ ∃ g : GzStateS.gzst, @h_p zobj e = @Some zobj (ZO_gz g))
      (g : GzStateS.gzst)
      (HPG : @h_p zobj e = @Some zobj (ZO_gz g))
      (HPG3 : @h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d3) (@h_empty zobj)) = @Some zobj (ZO_gz g))
      (LA4 : list block)
      (LBL4 : list block)
      (MNL4 : @MemInvSUcNL rc hp F d3 st m3 c3 LA4 LBL4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d3))))
      (LR4 : librep m3 d3 (pws c3) LA4 LBL4)
      (V4 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3)
      (REL4 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 c3)
      (WF4 : @vm_wf zt zobj d3)
      (CH4 : arena_chain psegsUS m3 (mv_arena c3) (@d_arena bptr zt zobj d3) LA4)
      (SCR4 : scratch_ok m3 d3 LA4)
      (HP4 : @RHEAP rc st (ac_lb F ++ LA4 ++ LBL4) m3)
      (BRK4 : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried)
      (AEF4 : @aef_cells zt zobj psegsUS PAEF_BLOCK PAEF_EXT m3 d3)
      (SO4 : stdout_file m3 (ps_so st))
      (PAY4 : bytes_at psegsUS m3 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d3)))
      (CFG4 : bytes_at psegsUS m3 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d3)))
      (B14 : blk_addr (ac_buf F) <= ac_cfg F)
      (B24 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d3) <= ac_pay F)
      (B34 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (ERR4 : rw_cells psegsUS m3 RERRNO [C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d3)))])
      (SOP4 : stdout_ptr_cells m3)
      (PRE4 : prelro_cells0 m3)
      (SYS4 : TrampSysStmtSU.sys_cells m3 (zt_sys (@d_t bptr zt zobj d3)))
      (SB4 : sbufs_cellsSU m3)
      (MEMI4 : mem_inv psegsUS m3)
      (ST4 : stk psegsUS m3 (ac_lo F) (ac_sp F))
      (AUX4 : @rauxv_ok rc m3 (ac_ab F))
      (GZB4 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d3) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzBoundS.gz_runU (@d_steps bptr zt zobj d3) g)
      (KG4 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d3) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL4) (@nthN Z i (pws c3) 0) g)
      (HINV4 : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC m3 (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL4) pv g)
      (HPGd : @h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj)) = @Some zobj (ZO_gz g))
      (KT3 : @d_t bptr zt zobj d3 = @d_t bptr zt zobj d2)
      (KA3 : @d_arena bptr zt zobj d3 = @d_arena bptr zt zobj d2)
      (KB3 : @d_blocks bptr zt zobj d3 = @d_blocks bptr zt zobj d2)
      (KS3 : @d_sched32 bptr zt zobj d3 = @d_sched32 bptr zt zobj d2)
      (KN3 : @d_alloc_n bptr zt zobj d3 = @d_alloc_n bptr zt zobj d2)
      (KOB3 : @d_out_bytes bptr zt zobj d3 = @d_out_bytes bptr zt zobj d2)
      (DT2 : @d_t bptr zt zobj d2 = @d_t bptr zt zobj d)
      (DB2 : @d_blocks bptr zt zobj d2 = @d_blocks bptr zt zobj d)
      (DN2 : @d_alloc_n bptr zt zobj d2 = @d_alloc_n bptr zt zobj d)
      (DO2 : @d_out_bytes bptr zt zobj d2 = @d_out_bytes bptr zt zobj d)
      (DS2 : @d_steps bptr zt zobj d2 = @d_steps bptr zt zobj d)
      (DL2 : @d_live bptr zt zobj d2 = @d_live bptr zt zobj d)
      (DA2 : @d_arena bptr zt zobj d2 = @d_arena bptr zt zobj d)
      (DT3 : @d_t bptr zt zobj d3 = @d_t bptr zt zobj d)
      (DB3 : @d_blocks bptr zt zobj d3 = @d_blocks bptr zt zobj d)
      (DN3 : @d_alloc_n bptr zt zobj d3 = @d_alloc_n bptr zt zobj d)
      (DO3 : @d_out_bytes bptr zt zobj d3 = @d_out_bytes bptr zt zobj d)
      (DS3 : @d_steps bptr zt zobj d3 = @d_steps bptr zt zobj d)
      (PTR : 0 < pv ∧ pv mod 8 = 0)
      (ROOM4 : arm_room d3)
      (PERM4 : @Permutation N (@map (N * (bptr * Z)) N (@fst N (bptr * Z)) (@d_blocks bptr zt zobj d3)) (LibInvD.slots_blks (@d_h bptr zt zobj d3)))
      (LBLR4 : LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d3) LBL4)
      (NDL4 : @List.NoDup bptr (@map block bptr blk_id LBL4))
      (ND4 : @List.NoDup N (@map (N * (bptr * Z)) N (@fst N (bptr * Z)) (@d_blocks bptr zt zobj d3)))
      (GIH : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d3) LBL4) g ((ac_lb F ++ LA4) ++ LBL4))
      (DLE : 0 <= GZUNGETC_DEPTH_SU <= ARM_STACK_SU)
      (SPR : ac_lo F + GZUNGETC_DEPTH_SU <= ac_sp F - SU_DS_FRAME)
      (SP16 : (ac_sp F - SU_DS_FRAME) mod 16 = 0)
      (RUNg : GzBoundS.gz_runU (@d_steps bptr zt zobj d - 1) g)
      (STP4 : 0 <= @d_steps bptr zt zobj d3 <= @d_budget bptr zt zobj d3)
      (BUD4 : 0 <= @d_budget bptr zt zobj d3 <= @d_step_max bptr zt zobj d3)
      (SMX4 : @d_step_max bptr zt zobj d3 = 1024 ∨ @d_step_max bptr zt zobj d3 = 4096 ∨ @d_step_max bptr zt zobj d3 = 16384 ∨ @d_step_max bptr zt zobj d3 = 65536)
      (cz : Z := v - 1)
      (CR : -2147483648 <= cz < 2147483648)
      (GND : @List.NoDup N (GzStateS.gz_blks g))
      (SWF4 : SysState.sys_wf (zt_sys (@d_t bptr zt zobj d3)))
      (ENT : GzRdDinvS.rd_entry g)
      (j : Z)
      (RUN : @GzRunFacts.gz_runL (Z * GzStateS.gzst) GzRdDinvS.GZUNGETC_RUN_TICKS j ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, @GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (λ G : Type, @GzReadFuel.rd_look StrError.strerror_m G) (λ G : Type, @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS hk (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL cz g) (GzStateS.gz_blks g) (λ (r : Z * GzStateS.gzst) (kept : list N), @Permutation N (GzStateS.gz_blks r.2) kept))
      (ga1 : Z * GzStateS.gzst)
      (gs1 : ZHooksS.zgS)
      (es1 : list ZHooksD.zev)
      (RR1 : @GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (λ G : Type, @GzReadFuel.rd_look StrError.strerror_m G) (λ G : Type, @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS (ZHooksS.hooksS ZHooksD.G0) (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL cz g (@ZHooksS.gs0 bptr d3) = @Prog.MRet (Z * GzStateS.gzst * ZHooksS.zgS) (ga1, gs1))
      (LG1 : ZHooksS.gs_log gs1 = @rev ZHooksD.zev es1 ++ ZHooksS.gs_log (@ZHooksS.gs0 bptr d3))
      (SC1 : ZHooksS.gs_sched32 gs1 = ZHooksS.gs_sched32 (@ZHooksS.gs0 bptr d3))
      (CF1 : ZHooksS.gs_cfg gs1 = ZHooksS.gs_cfg (@ZHooksS.gs0 bptr d3))
      (EV1 : GzRunS.gz_events_ok (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d3)) (GzStateS.gz_blks g) [] es1)
      (TK1 : ZHooksS.gs_tick gs1 = GzRunFacts.gz_tick_end (ZHooksS.gs_tick (@ZHooksS.gs0 bptr d3)) es1)
      (NT1 : Z.of_nat (GzRunS.gz_ntick es1) <= GzRdDinvS.GZUNGETC_RUN_TICKS)
      (RQ1 : @Forall ZHooksD.zev ZLiftFacts.req_okT es1)
      (PK1 : GzRunS.gz_peak 0 es1 <= j)
      (SW1 : SysState.sys_wf (ZHooksS.gs_sys gs1))
      (REL1 : @Permutation N (GzStateS.gz_blks ga1.2) (GzRunS.gz_kept (GzStateS.gz_blks g) es1))
      (AN4 : 0 <= @d_alloc_n bptr zt zobj d3 < 2 ^ 31)
      (MNR : GzStateS.gz_mode g <> GzStateS.GZ_READ),
    @implM PState psegsUS (Z * DS) ((' (r, g') <- @ZHooksS.zliftS PState bptr raw_malloc raw_free (Z * GzStateS.gzst) ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, @GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h) (λ G : Type, @GzReadFuel.rd_look StrError.strerror_m G) (λ G : Type, @GzReadFuel.rd_decomp StrError.strerror_m GzReadM.GZ_RD_FUEL G) ZHooksS.zgS hk (GzRdSFuel.GZ_RD_SFUEL g) GzReadM.GZ_RD_FUEL cz g);; @ZArmsGen.hstore PState bptr slot K_GZ (ZO_gz g') (@h_n zobj e);;; @znote PState bptr ps_so set_so_ps (s (String.String (Ascii.Ascii true true true false false true true false) (String.String (Ascii.Ascii false true false true true true true false) (String.String (Ascii.Ascii true true true true true false true false) (String.String (Ascii.Ascii true false true false true true true false) (String.String (Ascii.Ascii false true true true false true true false) (String.String (Ascii.Ascii true true true false false true true false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false false true false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))))))))))) ++ sdecZ cz ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true true false false false true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString)))) ++ sdecZ r ++ s (String.String (Ascii.Ascii false false false false false true false false) (String.String (Ascii.Ascii true false true false false true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii false true false false true true true false) (String.String (Ascii.Ascii true false true true true true false false) String.EmptyString))))) ++ sdecZ (GzRdArmsS.gz_errS g') ++ [10]);;; @ret PState bptr zt zobj Z (if r <? 0 then DSL_LIBERR else DSL_OK)) d3) st (@arm_postSU rc librep hp F 42 d m sv (wz (ac_gp F)) (wz RATP)) (MS (mkR (Z_to_bv 64 S42_RET_UNG) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 cz) (Z_to_bv 64 cz) (Z_to_bv 64 pv) z12 z13 z14 z15 a6 a7 (Z_to_bv 64 pv) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrUS.f_gzungetc) fc (@None word) m3 (seg_rom psegsUS)).
  Proof.
    intros.
    assert (MNRb : (GzStateS.gz_mode g =? GzStateS.GZ_READ) = false) by (apply Z.eqb_neq; exact MNR).
    pose proof (GzRdOpsNrSU.nr_modeU _ _ _ _ _ _ (proj1 HINV4) MNR) as MW0.
    assert (RMT0 : d_alloc_n d3 + 0 < 2^31).
    { destruct ROOM4 as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42. clear - RM42 AN4. lia. }
    assert (PRA3 : presSU F (winArmSU F) m m3).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply presSU_monoG42; [exact PR2| intros q X; left; exact X]| exact PRA23]. }
    pose proof (@GzArmCallSU.minv_gz_call_pre_roomU rc librep hp F d3 st m3 c3 LA4 LBL4 (ac_sp F - SU_DS_FRAME)
                  GZUNGETC_DEPTH_SU 0 (Z_to_bv 64 S42_RET_UNG) fc AOK MNL4 LR4 LR_BLKS DI3 RMT0) as PRE0.
    assert (RAE : bv_unsigned (Z_to_bv 64 S42_RET_UNG) mod 2 = 0) by (unfold S42_RET_UNG; vm_compute; reflexivity).
    eapply implMD_bind.
    { eapply (ZliftSRefileP.zliftS_refile raw_malloc raw_free psegsUS _ ZHooksD.G0 _ snd
                (fun r kept => Permutation (GzStateS.gz_blks (snd r)) kept) GzRdDinvS.GZUNGETC_RUN_TICKS j d3 slot g st).
      - exact RUN.
      - intros a kept PK. exact PK.
      - exact SWF4.
      - exact HPG3.
      - exact PERM4.
      - exact ND4.
      - exact (proj1 (di_ids _ DI3)).
      - unfold GzRdDinvS.GZUNGETC_RUN_TICKS. lia.
      - unfold GzRdDinvS.GZUNGETC_RUN_TICKS. destruct ROOM4 as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42. lia.
      - refine (zliftS_exit_errno42 psegsUS ZHooksD.G0 _ d3 ga1 gs1 st _ _ RR1 _).
        eapply (ZliftSExitP.zliftS_exit_implM psegsUS _ ZHooksD.G0 _ d3 ga1 gs1 st); [exact RR1|].
         
        match goal with |- Monad.implM _ (ZHooksS.zliftS _ _ _ ?M _) _ _ _ =>
          rewrite (zliftS_ext42 ZHooksD.G0 M (fun hk => GzRdOpsM.gzungetc_m StrError.strerror_m (@GzErrorS.gz_error_h)
                     (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m 0) hk 0 0 cz g) d3)
        end.
        2: { cbv beta. unfold GzRdOpsM.gzungetc_m. rewrite MNRb. reflexivity. }
        lazymatch goal with
        | |- Monad.implM _ _ _ _ (MS (mkR ?w1 ?w2 ?w3 ?w4 ?w5 ?w6 ?w7 ?w8 ?w9 ?w10 ?w11 ?w12 ?w13 ?w14 ?w15 ?w16 ?w17 ?w18
                                        ?w19 ?w20 ?w21 ?w22 ?w23 ?w24 ?w25 ?w26 ?w27 ?w28 ?w29 ?w30 ?w31) _ _ _ _ _ _) =>
            eapply (@gzungetc_nrK42 rc GZUNGETC_DEPTH_SU pv g cz (proj1 GZUD_LE) CR d3 st (ac_lb F ++ LA4) LBL4 m3
                      w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20
                      w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 FR fc (ac_lo F) (ac_ab F))
        end.
        + reflexivity.
        + rewrite unsigned_lit; [reflexivity| lia].
        + refine (PRE0 (proj1 DLE) SPR (Z.le_refl _) SP16 _ RAE FRM (GzPutArmSitesU.loc_presSU F m m3 XK PRA3)).
          split; apply Z.leb_le; vm_compute; reflexivity.
        + exact (proj1 HINV4).
        + exact GIH.
        + unfold GzHandleSU.gz_ptrU. exact PTR.
        + exact MNR. }
    cbv beta. intros [r1 g1] d5 st5 ms5 ((((ERr & ED5 & POST) & ER1 & ZX5 & AN5 & SO5) & ERD5) & RF5).
    clear PRE0 RUN.
    destruct POST as (u0 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & u12 & u13 & F5 & fc5 & m5 & -> &
                      GPOST & GREP5 & WK5).
    injection ERr as ER1a EG1.
    cbn [fst snd] in ER1, ZX5, AN5, SO5, RF5, ERD5. subst ga1.
    assert (R1R : -2^31 <= r1 < 2^31) by (rewrite ER1a; lia).
    pose proof GPOST as GPOSTX.
    rewrite <- EG1 in GREP5.
    assert (GM1 : GzStateS.gz_mode g1 = GzStateS.gz_mode g) by (rewrite EG1; reflexivity).
     
    assert (NTB : 0 <= Z.of_nat (GzRunS.gz_ntick es1) <= 12) by (unfold GzRdDinvS.GZUNGETC_RUN_TICKS in NT1; lia).
    assert (AN59 : d_alloc_n d3 <= d_alloc_n d5 <= d_alloc_n d3 + 16 /\ d_alloc_n d5 < 2^31).
    { rewrite AN5, TK1. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq
        by (destruct ROOM4 as (_ & RM42 & _); unfold ARM_TICKS_MAX in RM42; clear - AN4 NTB RM42; lia).
      destruct ROOM4 as (_ & RM42 & _). unfold ARM_TICKS_MAX in RM42. clear - AN4 NTB RM42; lia. }
    assert (AN5R : 0 <= d_alloc_n d5 < 2^31) by (clear - AN59 AN4; lia).
     
    assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d3) LBL4) pv g a -> in_block LBL4 a).
    { intros a [Ha|(b & k & Hb & _ & Lk & Hr)].
      - destruct HINV4 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                            & BI & _) & _).
        destruct BI as (k & Lk & Ak & Sk). exists k.
        split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| clear - Ha Ak Sk; lia].
      - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| exact Hr]. }
     
    destruct (GzArmCallSUf.minv_of_gz_call_postU hp F d3 d5 st st5 m3 m5 c3 LA4 LBL4 LBL4
                (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d3) LBL4) pv g) (ac_sp F - SU_DS_FRAME) fc5 AOK
                ltac:(unfold GzArmCallSU.gzarm_spU; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) MNL4 GPOSTX XIN ZX5 AN5R SO5)
      as (MNL5 & PRS5 & MAG5 & FRM5 & NDB5 & IDS5).
    pose proof MNL5 as (V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & BRK5 & AEF5 & SO5' & PAY5 & CFG5 & B15 & B25 & B35 & ERR5
                        & SOP5 & PRE5 & SYS5 & SB5 & MEMI5 & ST5 & AUX5 & GZB5).
    lazymatch type of GZB5 with _ /\ _ => destruct GZB5 as [GZB5 ASTR5] | _ => idtac end.
    rewrite (ret_pc_even S42_RET_UNG) by (unfold S42_RET_UNG; cbn; lia).
     
    unfold ZArmsGen.hstore.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbv beta.
    set (d6 := sd_h d5 (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |})) in *.
     
    assert (LOC5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (DrvAgree.rw_cells_magree psegsUS _ m3 m5); [exact MAG5| exact LOC3|].
      cbn [cells_size csize]. intros a Ha. lia. }
    destruct (SU_A37_proof.locals_C4 psegsUS m5 _ loc LOC5) as (lx & ly & lw & Llx & Lly & SPL5).
    assert (CW5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + 128) [C4 lw]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 1 1 SPL5) as X. cbn in X. exact X. }
     
    assert (HINV5 : GzStateP.gz_handle_inv psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
                      m5 (LibBlkMap.bmap (d_blocks d5) LBL4) pv g1).
    { split; [exact GREP5|]. split.
      - intros MR'. exfalso. rewrite GM1 in MR'. exact (MNR MR').
      - intros MW. rewrite EG1. rewrite GM1 in MW. destruct (proj2 (proj2 HINV4) MW) as (HV0 & WH4).
        split; [exact HV0| exact (WK5 WH4)]. }
    destruct (SU_A37_proof.gzrep_gzerror_cells psegsUS _ _ m5 _ pv g1 GREP5 ltac:(lia)) as (msg & GEC5).
    assert (MODE5 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g1) = true) by (rewrite GM1, MW0; reflexivity).
     
    assert (PHI : pv + 248 <= ac_sp F - SU_DS_FRAME + 128).
    { destruct GREP5 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & BI & _). destruct BI as (k & Lk & Ak & Sk).
      pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP5
                    (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & R3 & R4 & _).
      pose proof ATOP_lo as ATL.
      first [ (clear - R1 R2 R3 R4 Ak Sk ATL A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
            | (idtac "SU42_SLOW_PHI_NR"; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (ss42_s3 _ (ac_sp F - SU_DS_FRAME) _ _ _ lw m5 F5 fc5); [exact MEMI5| exact CW5|].
    intros m6 CW6 MU6 WM6 MI6.
    assert (GEC6 : GzqLeaf.gzerror_cells psegsUS m6 pv (GzStateS.gz_mode g1) (GzStateS.gz_err g1) msg).
    { destruct GEC5 as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
      split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
      split; [eapply (rw_cells_transport psegsUS); [exact C1| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]|].
      split; [eapply (rw_cells_transport psegsUS); [exact C2| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]|].
      eapply (rw_cells_transport psegsUS); [exact C3| exact MU6| exact WM6| cbn [disjoint_from cells_size csize]; lia]. }
    eapply (GzqLeafPfU.gzerror_stmtSU_proof _ pv (ac_sp F - SU_DS_FRAME + 128) (GzStateS.gz_mode g1) (GzStateS.gz_err g1) msg
              m6 F5 fc5).
    { exact MI6. }
    { right. split; [exact GEC6| unfold GzHandleSU.gz_ptrU; exact PTR]. }
    { right. pose proof ATOP_lo as ATL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
      split; [clear - ATL AR A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia|].
      split; [clear - ATL AR A16 ALO ARS ATR AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      split; [clear - A16; unfold SU_DS_FRAME; Z.div_mod_to_equations; lia|].
      split; [exists (Z_to_bv 64 0); exact CW6| right; first [ (clear - PHI; lia) | (idtac "SU42_SLOW_GE_NR"; lia) ]]. }
    { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE5 in NS.
      rewrite (proj2 (Z.eqb_neq pv 0)) in NS by (clear - P0; lia).
      rewrite (proj2 (Z.eqb_neq (ac_sp F - SU_DS_FRAME + 128) 0)) in NS
        by (pose proof ATOP_lo as ATL; clear - ATL A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia).
      cbn in NS. discriminate NS. }
    intros m7 e11 e12 e13 STO CE7 MU7 WM7 MI7.
     
    rewrite (ret_pc_even S42_RET_GZERR) by (unfold S42_RET_GZERR; cbn; lia).
    pose proof GEC6 as (_ & _ & _ & ER6 & _). unfold GzStateS.gz_s32 in ER6.
    eapply (ss42_s4 _ (ac_sp F - SU_DS_FRAME) (GzStateS.gz_err g1)); [exact ER6| exact MI7| exact CE7|].
    apply evt_done.
     
    pose proof HINV4 as ((pa7 & ma7 & ia7 & oa7 & nx7 & st7 & jk7 & hw7 & ef7 & rs7 & fn7 & ni7 & no7 & ao7 & pd17 & pd27
                          & zr17 & zr27 & BI4 & _) & _).
    assert (MCI7 : MemInvSUc librep hp F d6 st5 m7 c3).
    { destruct (SU_A37_proof.zlift_exit_fields38 d3 d5 ZX5) as (XH5 & XA5 & XS5 & XT5).
      pose proof RF5 as RF5c. destruct RF5 as (FR6 & nb & FINC & DB5 & DH5r & PERM6 & NDB5r & NBF).
      pose proof GPOSTX as ((_ & _ & _ & _ & LBR5 & _) & _).
       
      assert (LKEEP : ZliftSRefileP.gz_lkeep d3 d5 LBL4 LBL4)
        by (intros x0 e0 k0 _ _ Hk0; exact (LibBlkMap.bmap_In _ _ _ _ Hk0)).
      destruct (ZliftSRefileP.refile_lbl d3 d5 FR6 nb LBL4 LBL4 DB5 LBLR4 LBR5 ND4 NDB5r NDL4 LKEEP) as (NL & ELBL & LRNL).
      destruct (GzRefileMachSU.refile_machU hp F d3 d5 st st5 m3 m5 c3 LA4 LBL4 LBL4 (ac_sp F - SU_DS_FRAME) fc5 slot g g1
                  GzRdDinvS.GZUNGETC_RUN_TICKS
                  AOK ltac:(unfold GzArmCallSU.gzarm_spU; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) MNL4 GPOSTX SL HPG3
                  BI4 PERM4 ND4 LBLR4 RF5c) as (M2 & M3).
      assert (DH6 : d_h d6 = set_nthN slot (d_h d3)
                      {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n (nthN slot (d_h d3) h_empty) |}).
      { change (d_h d6) with (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |}).
        rewrite XH5, DH3, <- EE. reflexivity. }
      assert (LR6 : librep m5 d6 (pws c3) LA4 LBL4).
      { pose proof (LR_ZTINV _ _ _ _ _ LR4) as ZTI4.
        pose proof ZTI4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSM4).
        lazymatch type of GSM4 with _ /\ _ => destruct GSM4 as [GSM4 _] | _ => idtac end.
        eapply (LR_REFILE_GZ m3 m5 d3 d6 (pws c3) LA4 LBL4 LBL4 slot g g1 (DslZlibS.zt_sys (d_t d5))
                  (DslZlibS.zt_errno (d_t d5)) FR6 nb NL);
          [ exact LR4 | exact SL | exact HPG3 | exact DH6 | exact XT5 | exact XA5 | exact FINC | exact DB5 | exact ELBL
          | exact LRNL | exact ND4 | exact NDB5r | (rewrite DH6; exact PERM6) | idtac | exact HINV5 | exact M2
          | exact M3 ].
        eapply (SU_A37_proof.ztinv_refileU d3 d6 slot _ (DslZlibS.zt_sys (d_t d5)) (DslZlibS.zt_errno (d_t d5)) ZTI4 XT5 DH6).
        1: intros z ds E; cbn in E; discriminate E.
        1: intros z s0 E; cbn in E; discriminate E.
        1: intros g0 E; cbn in E; injection E as <-; cbn [h_n]; rewrite GM1, DH3, <- EE; exact (GSM4 e g EIN HPG).
         
        all: rewrite ERD5; exact (GzRdErrno.gzungetc_errno ZHooksD.G0 _ _ _ _ g (ZHooksS.gs0 d3) _ gs1
                                   (ZTERR42 d3 (LR_ZTINV _ _ _ _ _ LR4)) RR1). }
      assert (E5x : nth (N.to_nat slot) (d_h d5) h_empty = e).
      { rewrite XH5, DH3, <- nthN_nth. symmetry. exact EE. }
      assert (HS6 : hs_rel hp (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |})
                      (mv_h c3)).
      { assert (HS5 : hs_rel hp (d_h d5) (mv_h c3)) by (clear - REL5; unfold vm_rel in REL5; tauto).
        rewrite set_nthN_set_nth. apply (SU_A37_proof.hs_rel_set_nth38 hp _ _ _ _ h_empty HS5).
        rewrite E5x. intros [[k p] n] (Hk & Hp & Hr & Hn). unfold h_rel. cbn [h_kind h_p h_n].
        rewrite HPG in Hp. pose proof (LR_HP_NZ _ _ Hp) as PNZ7.
        split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; lia|]. split; [exact Hr | exact Hn]. }
      assert (WF6 : vm_wf d6).
      { apply SU_A37_proof.vm_wf_sd_h38;
          [exact WF5 | rewrite set_nthN_set_nth, SU_A37_proof.set_nth_length38; exact (vw_h_len _ WF5) |].
        pose proof (vw_h _ WF5) as FH5. rewrite set_nthN_set_nth. apply Forall_forall. intros x Hx.
        destruct (SU_A37_proof.In_set_nth38 _ _ _ _ Hx) as [->|Hx'].
        - assert (EIN5 : In e (d_h d5)) by (rewrite XH5; exact EIN).
          pose proof (proj1 (Forall_forall _ _) FH5 e EIN5) as (K1 & N1). cbn [h_kind h_n]. rewrite <- HK.
          split; [exact K1 | exact N1].
        - exact (proj1 (Forall_forall _ _) FH5 x Hx'). }
      assert (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c3) by (apply SU_A37_proof.vm_rel_sd_h38; [exact REL5 | exact HS6]).
       
      assert (GZB6 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h d6) h_empty) = Some (ZO_gz g0) ->
                       GzBoundS.gz_runU (d_steps d6) g0).
      { intros i g0 Hi Hg. change (d_steps d6) with (d_steps d5).
        change (d_h d6) with (set_nthN slot (d_h d5) {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := h_n e |}) in Hg.
        rewrite nthN_nth, set_nthN_set_nth in Hg.
        destruct (N.eq_dec i slot) as [->|NEi].
        - rewrite nth_set_nth_same in Hg by (rewrite (vw_h_len _ WF5); clear - SL; lia).
          cbn in Hg. injection Hg as <-. rewrite XS5, EG1. exact (GZB4 slot g SL HPG3).
        - rewrite nth_set_nth_other in Hg by (clear - NEi; lia).
          rewrite <- nthN_nth in Hg. exact (GZB5 i g0 Hi Hg). }
      assert (MNL6 : MemInvSUcNL hp F d6 st5 m5 c3 LA4 LBL4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d6)))).
      { split; [exact V5|]. split; [exact REL6|]. split; [exact WF6|]. split; [exact CH5|]. split; [exact SCR5|].
        split; [exact HP5|]. split; [exact BRK5|]. split; [exact AEF5|]. split; [exact SO5'|]. split; [exact PAY5|].
        split; [exact CFG5|]. split; [exact B15|]. split; [exact B25|]. split; [exact B35|]. split; [exact ERR5|].
        split; [exact SOP5|]. split; [exact PRE5|]. split; [exact SYS5|]. split; [exact SB5|]. split; [exact MEMI5|].
        split; [exact ST5|]. split; [exact AUX5 | (lazymatch goal with |- _ /\ _ => split; [exact GZB6 | exact ASTR5] | |- _ => exact GZB6 end)]. }
      assert (MCI5 : MemInvSUc librep hp F d6 st5 m5 c3).
      { apply (proj2 (MemInvSUc_NL librep hp F d6 st5 m5 c3)). exists LA4, LBL4. split; [exact MNL6 | exact LR6]. }
      replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in MU7 by lia.
      assert (MU57 : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] m5 m7)
        by (eapply munch_trans; [exact MU6 | exact MU7]).
      assert (WM57 : wmono psegsUS m5 m7) by (eapply wmono_trans; [exact WM6 | exact WM7]).
      assert (ST7 : stk psegsUS m7 (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegsUS m5 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F) ST5
                    ltac:(clear - A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [SA7 SB7].
        destruct (stk_split psegsUS m5 (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 132) (ac_sp F) SB7
                    ltac:(clear - A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [_ SC7].
        pose proof (stk_of_rw_cells psegsUS m7 _ _ CE7) as SM7. rewrite SU_A37_proof.cells_size_C4_38 in SM7.
        replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in SM7 by lia.
        eapply (stk_merge psegsUS m7 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F));
          [ eapply (stk_transport_disjoint psegsUS); [exact SA7 | exact MU57 | exact WM57 | cbn [disjoint_from]; lia]
          | eapply (stk_merge psegsUS m7 _ (ac_sp F - SU_DS_FRAME + 132) (ac_sp F));
              [ exact SM7
              | eapply (stk_transport_disjoint psegsUS); [exact SC7 | exact MU57 | exact WM57 | cbn [disjoint_from]; lia]
              | clear - A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia ]
          | clear - A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia ]. }
      assert (V7 : VAT psegsUS m7 (ac_sp F + SU_V_OFF) c3).
      { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V5 | exact MU57 | exact WM57 |].
        rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME in *; lia. }
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d6 d6 st5 m5 m7
                [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] c3 c3);
        first [ exact AOK | exact MCI5 | exact MU57 | exact WM57 | exact MI7 | exact ST7 | exact V7 | exact REL6
              | exact WF6 | reflexivity | apply Z.le_refl
              | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow; repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia)
              | (match goal with |- ?G => idtac "MCI7_NR_LEFT" G end; fail 1) ]. }
     
    assert (LX7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME) [CB 128 lx]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 0 1 SPL5) as X. cbn in X. rewrite ?Z.add_0_r in X.
      eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia].
      eapply (rw_cells_transport psegsUS); [exact X| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]; lia]. }
    assert (LY7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME + 132) [CB 116 ly]).
    { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m5 _ _ 2 1 SPL5) as X. cbn in X.
      eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia].
      eapply (rw_cells_transport psegsUS); [exact X| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]; lia]. }
    assert (LOC7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME) [CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g1)) ++ ly)]).
    { apply SU_A37_proof.locals_merge; [exact Llx| exact Lly|].
      apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ [CB 128 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g1)); CB 116 ly])).
      split; [exact LX7|].
      apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g1))] [CB 116 ly])).
      split.
      - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 128) by (cbn; lia) end. exact CE7.
      - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 132) by (cbn; lia) end. exact LY7. }
    assert (SV7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_42 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [| exact MU7| exact WM7| cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia].
      eapply (rw_cells_transport psegsUS); [| exact MU6| exact WM6| cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia].
      eapply (DrvAgree.rw_cells_magree psegsUS _ m3 m5); [exact MAG5| exact SV3|].
      intros a Ha. unfold SU_DS_SAVES_OFF in *. lia. }
    assert (FR7 : rw_cells psegsUS m7 (ac_sp F - SU_DS_FRAME)
                    ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g1)) ++ ly)] ++ map C8 sv)).
    { apply (proj2 (Startup_kit.rw_cells_app psegsUS m7 _ _ _)). split; [exact LOC7|].
      match goal with |- rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
      exact SV7. }
     
    assert (OB6 : d_out_bytes d6 + 239 < 2^63).
    { assert (E : d_out_bytes d6 = d_out_bytes d3) by (subst d6; rewrite ZX5; reflexivity).
      destruct ROOM4 as (_ & _ & RM43). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM43. clear - E RM43; lia. }
     
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d6 st5 m7 c3
                SU_A42_note.ZF_gz_ungetc42
                (SU_A42_note.ug42_line cz r1 (GzStateS.gz_err g1))
                (SU_A42_note.ug42_args cz r1 (GzStateS.gz_err g1))
                S42_FMT [] ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g1)) ++ ly)] ++ map C8 sv));
        [ exact AOK
        | exact MCI7
        | exact FR7
        | pose proof (cells_size_map_C8_42 sv) as CS; rewrite LSV in CS; cbn [cells_size app csize];
          first [ (clear - CS; unfold SU_DS_FRAME in *; lia) | (idtac "SU42_SLOW_N1_NR"; unfold SU_DS_FRAME in *; lia) ]
        | unfold SU_DS_FRAME; clear - A16; lia
        | first [ (clear - A16 ALO ARS ATR AB47; lia) | (idtac "SU42_SLOW_N3_NR"; lia) ]
        | first [ (clear - A16 ALO ARS ATR AB47; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia)
                | (idtac "SU42_SLOW_N4_NR"; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia) ]
        | cbn [u64s map app concat]; apply bytes_at_nil;
          pose proof ATOP_lo as ATL; pose proof (@ATOP_range rc) as AR; unfold ATOP_MIN, ATOP_MAX in AR;
          first [ (clear - ATL AR A16 ALO ARS ATR AB47; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia)
                | (idtac "SU42_SLOW_N5_NR"; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia) ]
        | exact SU_A42_note.ug42_fmt_static
        | apply SU_A42_note.ug42_args_static; [exact CR| exact R1R| exact ER6]
        | apply SU_A42_note.ug42_renders_args; [exact CR| exact R1R| exact ER6]
        | apply SU_A42_note.ug42_fp_calls_args
        | apply SU_A42_note.ug42_line_len
        | apply SU_A42_note.ug42_line_bytes
        | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME;
          first [ (clear - A16 ALO ARS ATR AB47; lia) | (idtac "SU42_SLOW_N6_NR"; lia) ]
        | exact OB6
        | exact FRM5 ]. }
    cbv beta. intros [] d8 st8 ms8 PO8.
    destruct PO8 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                     & MC8 & FRM8 & PR78 & MU8 & WM8).
    cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
     
    assert (PC3 : d_pc d3 <= d_fe d3) by (destruct ROOM4 as (RP & _); exact RP).
    assert (PC5 : d_pc d5 <= d_fe d5) by (rewrite ZX5; cbn; exact PC3).
    assert (MF35 : mf 16 d3 d5).
    { clear - ZX5 AN59 PC3. rewrite ZX5. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
    assert (MF56 : mf 0 d5 d6).
    { clear - PC5. subst d6. constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity). }
    assert (PC6 : d_pc d6 <= d_fe d6) by (subst d6; cbn; exact PC5).
    pose proof (SU_A42_note.ug42_line_len cz r1 (GzStateS.gz_err g1)) as LL1.
    assert (MF68 : mf 1 d6 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A42_note.ug42_line cz r1 (GzStateS.gz_err g1)) d6))
      by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [clear - LL1; lia| exact PC6]).
    assert (MF08 : mf (0 + 0 + 16 + 0 + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A42_note.ug42_line cz r1 (GzStateS.gz_err g1)) d6)).
    { eapply mf_trans; [| exact MF68| lia| lia].
      eapply mf_trans; [| exact MF56| lia| lia].
      eapply mf_trans; [| exact MF35| lia| lia].
      eapply mf_trans; [exact MF2| exact MF3| lia| lia]. }
    assert (AF8 : arm_frame d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (SU_A42_note.ug42_line cz r1 (GzStateS.gz_err g1)) d6))
      by (eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
     
    assert (KB8 : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME).
    { intros b a Hb Hr. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 (in_or_app _ _ _ (or_introl Hb)))
        as (_ & _ & _ & R4 & _). pose proof ATOP_lo as ATL.
      first [ (clear - R4 Hr ATL A16 ALO ARS ATR AB47; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
            | (idtac "SU42_SLOW_KB8_NR"; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
    assert (GT8 : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME).
    { pose proof ATOP_lo as ATL.
      first [ (clear - ATL A16 ALO ARS ATR AB47; unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia)
            | (idtac "SU42_SLOW_GT8_NR"; unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
    assert (PR56 : presSU F (winArmSU F) m5 m6).
    { eapply presSU_of_munchG42; [exact KB8| exact GT8| exact MU6| exact WM6|].
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
      split; [right; unfold winDSU, SU_DS_SAVES_OFF; lia| lia]. }
    assert (PR67 : presSU F (winArmSU F) m6 m7).
    { eapply presSU_of_munchG42; [exact KB8| exact GT8| exact MU7| exact WM7|].
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
      split; [right; unfold winDSU, SU_DS_SAVES_OFF; lia| lia]. }
    assert (PR08 : presSU F (winArmSU F) m m8).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply presSU_monoG42; [exact PR78| intros q X; left; exact X]].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact PR67].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact PR56].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRA3| exact PRS5]. }
     
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM8) as [LO8 SV8].
    match type of SV8 with rw_cells _ _ ?A _ =>
      replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV8 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
     
    rewrite (ret_pc_even S42_RET_NOTE) by (unfold S42_RET_NOTE; cbn; lia).
    apply implMD_ret.
    eapply (ss42_s5 _ (ac_sp F - SU_DS_FRAME) r1 m8 FR8 fc8); [exact R1R|].
    apply evt_done.
    unfold arm_postSU. cbv beta iota.
    do 31 eexists.
    split; [reflexivity|].
    split; [exact FC8|].
    split; [destruct (r1 <? 0); cbv [DSL_OK DSL_LIBERR]; lia|].
    split; [eexists; exact MC8|].
    split; [exact SV8|].
    split; [exact LO8|].
    split; [exact PR08| exact AF8].
  Qed.

  Theorem su42_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 42%N.
  Proof.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
     
     
    assert (SAO : (28 <= 42)%N -> SysAbsentOk.sys_absent_ok (zt_sys (d_t d))).
    { intros H. exact (proj2 (FSZ H)). }
    assert (FSZ0 : (28 <= 42)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX).
    { intros H. first [ exact (FSZ H) | exact (proj1 (FSZ H)) ]. }
    clear FSZ. rename FSZ0 into FSZ.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((42 =? 27)%N) with false. change ((28 <=? 42)%N) with true. cbv iota.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))).
    rewrite Z42S. unfold GzRdArmsS.op_gz_ungetc.
    rewrite S42_ENTRY_arm.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'. apply ss42_s0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (hget0_siteSU_proof.hget0_siteSU_proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
                librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ F d st m c K_GZ (ac_sp F - SU_DS_FRAME));
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU42_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2. cbn [fst snd].
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    assert (MF2 : mf 0 d d2).
    { apply mf_sd_pc42. pose proof (vw_cur _ (di_wf _ DI)) as CUR. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    assert (DI2 : dinv d2).
    { apply dinv_sd_pc42; [exact DI|]. pose proof (vw_cur _ (di_wf _ DI)) as CUR.
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    rewrite (ret_pc_even S42_RET_HGET) by (unfold S42_RET_HGET; cbn; lia).
     
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22
                       & IB32 & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & G232).
    lazymatch type of G232 with _ /\ _ => destruct G232 as [G232 ASTR2] | _ => idtac end.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.u8_pre_ofA hp F d2 st m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof REL2 as (E21 & E22 & E23 & E24 & E25 & _).
    set (P2 := to_bytes (d_prog d2)) in *.
    assert (PB2 : u8ro psegsUS m2 (mv_prog c2) P2) by (rewrite E21; exact PAY2).
    destruct (stk_split _ _ _ (ac_sp F - SU_DS_FRAME) _ ST2 ltac:(unfold SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STL2 STH2].
    assert (PLO : mv_prog c2 + mv_prog_len c2 <= ac_lo F) by (clear - E21 E22 PTOP2 ALO; unfold zlength in *; lia).
    pose proof (SU_A04_H.u16_simU4 hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (UV3 & REL3 & WF3 & K3 & PS3).
    change (to_bytes (d_prog d2)) with P2 in UV3, REL3.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.implMD_run_bind _ (A26D.boundedD 257)); [intros st0; apply A26D.dsl_bounded_run|].
    rewrite (SU_A04_H.bounded_val4U 257 d2) by (vm_compute; discriminate). cbn [fst snd].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    apply ss42_s1.
    eapply evt_cut.
    { eapply (U_u16_SU_proof.U_dsl_bounded_SU_proof (ac_sp F - SU_DS_FRAME) (ac_sp F + SU_V_OFF) c2 P2 257 (ac_lo F) m2);
        [exact V2| exact PB2| exact MEMI2| exact PRE2| lia| exact STL2| unfold SU_DS_FRAME, ARM_STACK_SU in *; lia
        | unfold SU_DS_FRAME, SU_V_OFF in *; lia| exact PLO]. }
    cbv beta. intros ms3 (z1 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & STL3).
    rewrite (ret_pc_even S42_RET_BND) by (unfold S42_RET_BND; cbn; lia).
    unfold H_bounded.bounded_val. rewrite (SU_A04_H.cap_clamp4U 257) by lia.
    pose proof PRE2 as (_ & _ & _ & _ & _ & PCFE2 & _).
    pose proof (H_u16.u16_bounds (mv_frame_end c2) P2 (mv_pc c2) PCFE2) as [UVB _]. fold (H_u16.u16_val c2 P2) in UVB.
    set (v := H_u16.u16_val c2 P2 mod (257 + 1)) in *.
    assert (EV : Z.of_N ((Z.to_N (fst (A26D.u16D d2)) mod (257 + 1))%N) = v).
    { rewrite UV3. subst v. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. }
    rewrite EV.
    assert (VR : 0 <= v <= 257) by (subst v; pose proof (Z.mod_pos_bound (H_u16.u16_val c2 P2) (257 + 1) ltac:(lia)); lia).
    set (d3 := snd (A26D.u16D d2)) in *.
    set (c3 := set_pc c2 (H_u16.u16_pc c2 P2)) in *.
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS3 PC2) as MF3.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F))
      by (eapply stk_merge; [exact STL3| eapply stk_transport_disjoint; [exact STH2| exact MU3| exact WM3| cbn; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]
          | unfold SU_DS_FRAME, ARM_STACK_SU in *; lia]).
    assert (DST3 : d_steps d3 = d_steps d2)
      by exact (af_steps _ _ (mf_arm_frame 0 d2 d3 MF3 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof K3 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (MC3 : MemInvSUc librep hp F d3 st m3 c3).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d3 st m2 m3 _ c2 c3 AOK MC2 MU3 WM3);
        try first [exact MI3| exact ST3| exact V3| exact REL3| exact WF3| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC
                  | exact KS| exact KN| exact DST3| exact (Z.eq_le_incl _ _ (eq_sym DST3))| reflexivity].
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow.
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_nil. }
     
    assert (SV3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_42 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2
        | rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia]. }
    assert (LOC3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2
        | cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]. }
    assert (PRA23 : presSU F (winArmSU F) m2 m3).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.presSU_arm F st LA2 LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| | intros iv []].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_cons_stk; [unfold SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_minv.wpres_nil. }
    assert (MFA : arm_frame d d3).
    { assert (M3 : mf (0 + 0) d d3) by (apply (mf_trans 0 0 d d2 d3); [exact MF2| exact MF3| lia| lia]).
      apply (mf_arm_frame (0 + 0) d d3 M3). unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia. }
     
    eapply (ss42_s2 _ (ac_sp F - SU_DS_FRAME) pv v m3 FR fc); [exact A0R| lia | |].
    -  
      intros PZ. apply evt_done.
      destruct w as [[slot e]|].
      + exfalso. destruct FOUND as (_ & _ & _ & _ & _ & P0). unfold pv in PZ. lia.
      + cbn [GzRdArmsS.gz_of]. cbv iota. apply implMD_ret. apply evt_done.
        unfold arm_postSU.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
        split; [exists c3; exact MC3|].
        split; [exact SV3|]. split; [exact LOC3|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [eapply presSU_monoG42; [exact PR2| intros q X; left; exact X]| exact PRA23]
               | exact MFA].
    -  
      intros PNZ.
      destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
      assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0). rewrite <- PVE in HPA, P0.
      pose proof K3 as (_ & _ & _ & KH3 & _).
      assert (DH3 : d_h d3 = d_h d) by (rewrite KH3; unfold d2; apply sd_pc_h42).
      assert (PWS3 : pws c3 = pws c) by (unfold pws; reflexivity).
      pose proof MC3 as (LA3 & LBL3 & _ & _ & WF3' & _ & _ & HP3 & _ & LR3 & _).
      destruct (LR_KINDS m3 d3 (pws c3) LA3 LBL3 LR3) as (KE & KG & _).
      assert (EIN : In e (d_h d3)).
      { rewrite DH3, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF3') as HL. rewrite DH3 in HL. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      assert (HPG3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite DH3, <- EE; exact HPG).
      cbn [GzRdArmsS.gz_of]. rewrite HPG. cbv iota.
      apply evt_done.
       
      destruct (proj1 (MemInvSUc_NL librep hp F d3 st m3 c3) MC3) as (LA4 & LBL4 & MNL4 & LR4).
      pose proof MNL4 as (V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & BRK4 & AEF4 & SO4 & PAY4 & CFG4 & B14 & B24 & B34 & ERR4
                          & SOP4 & PRE4 & SYS4 & SB4 & MEMI4 & ST4 & AUX4 & GZB4).
      lazymatch type of GZB4 with _ /\ _ => destruct GZB4 as [GZB4 ASTR4] | _ => idtac end.
      destruct (LR_KINDS m3 d3 (pws c3) LA4 LBL4 LR4) as (_ & KG4 & _).
      pose proof (KG4 slot g SL HPG3) as HINV4. rewrite PWS3, <- PVE in HINV4.
      assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- EE; exact HPG).
      pose proof K3 as (_ & _ & _ & _ & KT3 & KA3 & KB3 & KS3 & KN3 & KOB3 & _).
      assert (DF2 : d_t d2 = d_t d /\ d_blocks d2 = d_blocks d /\ d_alloc_n d2 = d_alloc_n d /\ d_out_bytes d2 = d_out_bytes d
                    /\ d_steps d2 = d_steps d /\ d_live d2 = d_live d /\ d_arena d2 = d_arena d).
      { unfold d2. destruct d; cbn; repeat split. }
      destruct DF2 as (DT2 & DB2 & DN2 & DO2 & DS2 & DL2 & DA2).
      assert (DT3 : d_t d3 = d_t d) by (rewrite KT3; exact DT2).
      assert (DB3 : d_blocks d3 = d_blocks d) by (rewrite KB3; exact DB2).
      assert (DN3 : d_alloc_n d3 = d_alloc_n d) by (rewrite KN3; exact DN2).
      assert (DO3 : d_out_bytes d3 = d_out_bytes d) by (rewrite KOB3; exact DO2).
      assert (DS3 : d_steps d3 = d_steps d) by (rewrite DST3; exact DS2).
      assert (PTR : 0 < pv /\ pv mod 8 = 0).
      { split; [lia|].
        destruct HINV4 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                            & BI & _) & _).
        destruct BI as (k & Lk & Ak & Sk).
        pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & _).
        rewrite <- Ak. Z.div_mod_to_equations. lia. }
      assert (ROOM4 : arm_room d3).
      { pose proof (vw_cur _ WF4) as CUR4. destruct ROOM as (_ & RM2 & RM3). split; [lia|]. rewrite DN3, DO3. split; assumption. }
      destruct (LR_BLKS _ _ _ _ _ LR4) as [PERM4 LBLR4].
      assert (NDL4 : List.NoDup (map blk_id LBL4)).
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND. rewrite !map_app in ND.
        apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
      assert (ND4 : List.NoDup (map fst (d_blocks d3))) by exact (proj2 (di_ids _ DI3)).
      pose proof (GzInHeapS.gz_in_heap_slotS d3 (ac_lb F ++ LA4) LBL4 slot g HPG3 ND4 PERM4 LBLR4 NDL4) as GIH.
      assert (DLE : 0 <= GZUNGETC_DEPTH_SU <= ARM_STACK_SU)
        by (clear - GZUD_LE; lia).
      pose proof (GzArmCallSU.gzarm_sp_roomU F GZUNGETC_DEPTH_SU AOK DLE) as (SPR & SP16).
      unfold GzArmCallSU.gzarm_spU in SPR, SP16.
       
      destruct GR as (GR1 & GR2).
      pose proof (GR2 slot g SL HPGd) as RUNg.
      pose proof (vw_steps _ WF4) as STP4. pose proof (vw_budget _ WF4) as BUD4. pose proof (vw_step_max _ WF4) as SMX4.
       
      set (cz := v - 1) in *.
      assert (CR : -2147483648 <= cz < 2147483648) by (unfold cz; clear - VR; lia).
      assert (GND : List.NoDup (GzStateS.gz_blks g)) by (destruct GIH as [X _]; exact (proj1 (stdpp.base.NoDup_ListNoDup _) X)).
      pose proof (SysCellsP.sys_cells_wf _ _ _ _ SYS4) as SWF4.
      assert (ENT : GzRdDinvS.rd_entry g).
      { split; [exact (GZOK _ _ _ _ HINV4 GND)|]. intros MR.
        destruct (proj1 (proj2 HINV4) MR) as (_ & RWQ & RUI0 & RWB0 & _). exact (conj RWQ (conj RUI0 RWB0)). }
      destruct (RUNK g cz ENT) as [j RUN].
      destruct (RUN (ZHooksS.gs0 d3) SWF4) as (ga1 & gs1 & es1 & RR1 & LG1 & SC1 & CF1 & EV1 & TK1 & NT1 & RQ1 & PK1 & SW1 & REL1).
      pose proof (vw_alloc_n _ WF4) as AN4.
      destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_READ) as [MR|MNR].
      + exact (su42_mode_read F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM GR1 GR2 XK FSZ SAO A16 ALO ARS ATR AB47 INB PKC slot e y1 y11 y12 y13 y14 y15 m2 MC2 A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 MF2 DI2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 G232 WFC2 PRE2 PPOS2 PTOP2 E21 E22 E23 E24 E25 PB2 STL2 STH2 PLO UV3 REL3 WF3 K3 PS3 z1 z11 z12 z13 z14 z15 m3 MU3 WM3 MI3 V3 PB3 STL3 PCFE2 UVB EV VR PC2 MF3 DI3 ST3 DST3 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE MC3 SV3 LOC3 PRA23 MFA PNZ PVE KH3 DH3 PWS3 LA3 LBL3 WF3' HP3 LR3 KE KG EIN KGZ g HPG HPG3 LA4 LBL4 MNL4 LR4 V4 REL4 WF4 CH4 SCR4 HP4 BRK4 AEF4 SO4 PAY4 CFG4 B14 B24 B34 ERR4 SOP4 PRE4 SYS4 SB4 MEMI4 ST4 AUX4 GZB4 KG4 HINV4 HPGd KT3 KA3 KB3 KS3 KN3 KOB3 DT2 DB2 DN2 DO2 DS2 DL2 DA2 DT3 DB3 DN3 DO3 DS3 PTR ROOM4 PERM4 LBLR4 NDL4 ND4 GIH DLE SPR SP16 RUNg STP4 BUD4 SMX4 CR GND SWF4 ENT j RUN ga1 gs1 es1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 SW1 REL1 AN4 MR).
      + exact (su42_mode_nr F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MC DI ROOM NB0 LSV SV LOC FRM GR1 GR2 XK FSZ A16 ALO ARS ATR AB47 INB PKC slot e y1 y11 y12 y13 y14 y15 m2 MC2 A0R SL EE HK HPN HPA P0 MU2 WM2 PR2 MF2 DI2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 G232 WFC2 PRE2 PPOS2 PTOP2 E21 E22 E23 E24 E25 PB2 STL2 STH2 PLO UV3 REL3 WF3 K3 PS3 z1 z11 z12 z13 z14 z15 m3 MU3 WM3 MI3 V3 PB3 STL3 PCFE2 UVB EV VR PC2 MF3 DI3 ST3 DST3 KP KC KFE KH KT KA KB KS KN KOB KOW KDG KTE MC3 SV3 LOC3 PRA23 MFA PNZ PVE KH3 DH3 PWS3 LA3 LBL3 WF3' HP3 LR3 KE KG EIN KGZ g HPG HPG3 LA4 LBL4 MNL4 LR4 V4 REL4 WF4 CH4 SCR4 HP4 BRK4 AEF4 SO4 PAY4 CFG4 B14 B24 B34 ERR4 SOP4 PRE4 SYS4 SB4 MEMI4 ST4 AUX4 GZB4 KG4 HINV4 HPGd KT3 KA3 KB3 KS3 KN3 KOB3 DT2 DB2 DN2 DO2 DS2 DL2 DA2 DT3 DB3 DN3 DO3 DS3 PTR ROOM4 PERM4 LBLR4 NDL4 ND4 GIH DLE SPR SP16 RUNg STP4 BUD4 SMX4 CR GND SWF4 ENT j RUN ga1 gs1 es1 RR1 LG1 SC1 CF1 EV1 TK1 NT1 RQ1 PK1 SW1 REL1 AN4 MNR).
  Qed.

  Theorem SU_A42_proof : SU_A42.SU_A42_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold SU_A42.SU_A42_stmt. eapply arm_stmtSUxB_of0; [exact su42_core | exact BK42S | exact BKK42S].
  Qed.
End SU42.
