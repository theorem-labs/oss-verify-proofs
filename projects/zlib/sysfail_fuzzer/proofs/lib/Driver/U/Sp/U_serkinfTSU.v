(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader InflateState ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr Frame InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres USpVm H_serbytes H_seru32 H_serstr U_serkitSU U_serkdTSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma ser_i64_longSU : forall v, DslState.ser_i64 v = DslState.ser_u32 v ++ DslState.ser_u32 ((v mod 2^64) / 2^32).
Proof.
  intros v. unfold DslState.ser_i64. change (le_bytes 8 (m64 v)) with (DslState.ser_u64 (m64 v)). rewrite ser_u64_splitSU.
  unfold m64, ones64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  f_equal. apply ser_u32_mod. apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.

 
Definition kinf_XSU (SPF lo A : Z) (a : Z) : Prop := (lo <= a < SPF) \/ (A <= a < A + 20) \/ (SERWU <= a < SERWU + 32768).

Section KIT.
  Context {rc : runConstT}.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis GDI : inflateGetDictionary_stmtU srep_inf.
  Hypothesis MARK : ZiStmt2DUE.inflateMark_stmtU_e srep_inf.

  

  Definition kinf_postSU (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (ra : word)
      (SPF lo ab A : Z) (LB : list block) (st : PState) (s out : list Z) (m0 : mem) (errv : word) : machine_state -> Prop :=
    fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                   x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc ra) fc' None m' (seg_rom psegsUS)
      /\ frm0 fc'
      /\ rpres LB SPF (kinf_XSU SPF lo A) m0 m'
      /\ mem_inv psegsUS m' /\ stk psegsUS m' lo SPF /\ RHEAP st LB m' /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
      /\ (exists jw : list byte, rw_cells psegsUS m' SERWU [CB (Z.to_nat 32768) jw])
      /\ scells m' A (s ++ out).

   
  Ltac xkiT mo mn MU WM :=
    repeat match goal with
    | H : mem_inv psegsUS mo |- _ => clear H
    | H : scells mo _ _ |- _ => clear H
    | H : rw_cells psegsUS mo _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => clear H
    | H : stk psegsUS mo ?l ?hh |- _ =>
        first [ let T := fresh "STx" in
                assert (T : stk psegsUS mn l hh) by (eapply stk_transport_disjoint; [exact H| exact MU| exact WM| cbn; unfold SERWU in *; lia]); clear H
              | clear H ]
    | H : rw_cells psegsUS mo ?X ?cs |- _ =>
        first [ let T := fresh "RC" in
                assert (T : rw_cells psegsUS mn X cs)
                  by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; unfold SERWU in *; lia]); clear H
              | clear H ]
    | H : srep_inf mo ?L ?HA ?pv ?z ?st |- _ =>
        first [ let T := fresh "SR" in
                assert (T : srep_inf mn L HA pv z st)
                  by (eapply srep_inf_frame; [exact H|]; intros a Ha; apply MU;
                      match goal with FP : forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> 0 <= a < ?l0 |- _ =>
                        pose proof (FP a Ha) as Hal; rewrite wa_unsigned by lia; cbn; unfold SERWU in *; lia end); clear H
              | clear H ]
    | H : RHEAP ?s0 ?LB mo |- _ =>
        first [ let T := fresh "HPx" in
                assert (T : RHEAP s0 LB mn)
                  by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof; [exact H| exact MU| exact WM|];
                      apply Forall_forall; intros iv Hiv;
                      repeat (destruct Hiv as [<-|Hiv];
                              [first [left; cbn; lia| right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, SERWU in *; cbn; lia]|]);
                      destruct Hiv); clear H
              | clear H ]
    | H : rauxv_ok mo ?B |- _ =>
        first [ let T := fresh "AUx" in
                assert (T : rauxv_ok mn B)
                  by (eapply rauxv_ok_frame; [exact H| exact MU| exact WM|];
                      apply Forall_forall; intros iv Hiv;
                      repeat (destruct Hiv as [<-|Hiv]; [cbn; unfold RAUXV_CELL, SERWU in *; lia|]); destruct Hiv); clear H
              | clear H ]
    end.

   
  Ltac maccI MU WM :=
    match type of MU with munch _ ?mo ?mn =>
    match goal with
    | MUA : munch [(?a, ?b); (?c, ?d); (?e, ?f)] ?m0 mo, WMA : wmono psegsUS ?m0 mo |- _ =>
        let T1 := fresh "MUA" in let T2 := fresh "WMA" in
        assert (T1 : munch [(a, b); (c, d); (e, f)] m0 mn)
          by (eapply munch_trans; [exact MUA| eapply munch_weaken; [| exact MU]]; unfold sub_fp; cbn [outside app];
              intros ? HX; decompose [and] HX; repeat split; try exact I; unfold SERWU in *; lia);
        assert (T2 : wmono psegsUS m0 mn) by (eapply wmono_trans; [exact WMA| exact WM]);
        clear MUA WMA MU WM
    end end.

   
  Ltac u32kT SP off :=
    eapply evt_cut;
    [ eapply (dsl_ser_u32_spec SP);
        [assumption| eassumption| lia| assumption| first [vm_compute; reflexivity| reflexivity]| assumption| assumption| assumption
        | first [right; lia| left; lia]| sc_exactdSU] |];
    let ms := fresh "ms" in let PO := fresh "PO" in let mN := fresh "mk" in let MUn := fresh "MU" in let WMn := fresh "WM" in
    let MIn := fresh "MI" in let STn := fresh "ST" in let SCn := fresh "SC" in
    intros ms PO; destruct PO as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & STn & SCn);
    unfold scells in SCn;
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + off))) by (cbn; lia);
    match type of MUn with munch _ ?mo _ => xkiT mo mN MUn WMn end;
    maccI MUn WMn.

   
  Ltac i64ldSU v := let H := fresh "SCx" in schdSU H;
    match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
      rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
      replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_i64 v) in H
        by (rewrite ser_i64_longSU; f_equal; m32dSU) end.

   
  Ltac ki_epi SPF :=
    zstep; zstep; zstep; zstep; zstep; zstep; zstep;
    match goal with D : rw_cells psegsUS ?mm (SPF + -64) [C4 _], S0 : stk psegsUS ?mm ?lo (SPF + -64) |- _ => release_frame D S0 (SPF + -60) end;
    match goal with D : rw_cells psegsUS ?mm (SPF + -60) _, S0 : stk psegsUS ?mm ?lo (SPF + -60) |- _ => release_frame D S0 SPF end;
    zstep; apply evt_done.

   
  Ltac ki_fin :=
    unfold kinf_postSU; do 16 eexists; split; [reflexivity|];
    split; [eassumption|];
    split; [match goal with H : rpres _ _ (kinf_XSU _ _ _) _ _ |- _ => exact H end|];
    split; [match goal with H : mem_inv psegsUS _ |- _ => exact H end|];
    split; [match goal with H : stk psegsUS _ _ _ |- _ => exact H end|];
    split; [match goal with H : RHEAP _ _ _ |- _ => exact H end|];
    split; [match goal with H : rw_cells psegsUS _ RERRNO [C4 _] |- _ => exact H end|];
    split; [match goal with H : rauxv_ok _ _ |- _ => exact H end|];
    split; [match goal with H : rw_cells psegsUS _ SERWU [CB _ ?jw] |- _ => exists jw; exact H end|];
    unfold scells.

   
  Ltac ki_pra SPF lo A :=
    match goal with
    | PRA : rpres ?LB SPF (kinf_XSU SPF lo A) ?m0 ?m1, KEEP : True /\ RHEAP ?s ?LB ?m1,
      MUA : munch ?W ?m1 ?mn, WMA : wmono psegsUS ?m1 ?mn |- _ =>
        let T := fresh "PRAf" in
        assert (T : rpres LB SPF (kinf_XSU SPF lo A) m0 mn)
          by (eapply rpres_trans; [exact PRA|];
              eapply (rpres_of_munch s LB SPF lo (kinf_XSU SPF lo A) W m1 mn (proj2 KEEP) MUA WMA);
              [ apply Forall_forall; intros iv Hiv; left; intros a Ha;
                repeat (destruct Hiv as [<-|Hiv]; [cbn [fst snd] in Ha; unfold kinf_XSU; lia|]); destruct Hiv
              | assumption | assumption ]);
        clear PRA KEEP
    end.

  Lemma ki_tailSU : forall (SPF lo ab A pv : Z) (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z)
      (z : zstrm) (ist : inflate_state) (s : list Z) (m0 m : mem) (errv : word) (junk : list byte) (F : bvmap 5 word) (fc : bv 32)
      (j1 j2 : list byte) (r1 r8 r9 r18 r19 : word)
      (x1 x3 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo (SPF + -64) -> ATOP <= lo -> AddrUS.img_hi <= lo -> lo + ZI_STACK_U + 128 <= SPF ->
    SPF mod 16 = 0 -> A + 20 <= ab -> ab <= 2^47 -> frm0 fc -> bv_unsigned r1 mod 2 = 0 ->
    A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> SPF <= A ->
    rw_cells psegsUS m (SPF + -64) [C4 (Z_to_bv 64 0); CB 12 j1; C1 (Z_to_bv 8 73); CB 7 j2; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
    scells m A s ->
    srep_inf m L HA pv z ist -> RHEAP st LB m -> rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab ->
    0 < pv -> pv mod 8 = 0 -> rclient_range LB (SPF + -64) pv ZSTRM_SIZE' -> (forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LB) ->
    (forall a, fp_strm pv a \/ fp_blks L (inf_blks ist) a -> 0 <= a < lo) ->
    rw_cells psegsUS m SERWU [CB (Z.to_nat 32768) junk] -> 0 < SERWU -> SERWU + 32768 <= lo ->
    (pv + 112 <= SERWU \/ SERWU + 32768 <= pv) -> (forall a, fp_blks L (inf_blks ist) a -> ~ (SERWU <= a < SERWU + 32768)) ->
    is_whave ist <= 32768 ->
    rpres LB SPF (kinf_XSU SPF lo A) m0 m ->
    evt psegsUS (kinf_postSU x3 (Z_to_bv 64 RATP) r8 r9 r18 r19 x20 x21 x22 x23 x24 x25 x26 x27 F r1 SPF lo ab A LB st s
                   (DslState.ser_i64 (InflateApi2.inflateMark_m ist) ++ DslZlib.ser_window (InflateApi2.inflateGetDictionary_m ist)) m0 errv)
      (MS (mkR x1 (Z_to_bv 64 (SPF + -64)) x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
               x18 r19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrUS.f_dsl_serialize + 0x10c))) fc None m (seg_rom psegsUS)).
  Proof using srep_inf_frame GDI MARK.
    intros until x31. intros MI ST CE ROLO LOSP A16 AAB ABB FRM R1E A8 A0 AB64 ASP FR SC SREP HP ERR AUX P0 P8 PCR PBL FPLO
           SW SW0 SWLO PSW STW WH32 PRA.
    unfold scells in SC. unfold ZI_STACK_U in LOSP. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL64 : (SPF + -64) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (ERRLO : RERRNO + 4 <= lo) by (unfold RERRNO in *; lia).
     
    pose proof (proj1 (rw_cells_app psegsUS m (SPF + -64) [C4 (Z_to_bv 64 0)] _) FR) as [FD FRr]; clear FR.
    cbn [cells_size csize Nat.add] in FRr. replace (SPF + -64 + Z.of_nat 4) with (SPF + -60) in FRr by lia.

     
    zstep. zstep.
    eapply evt_cut.
    { eapply (MARK st LB L HA m F fc errv) with (lo := lo) (ab := ab) (z := z) (ist := ist).
      unfold zi_pure_pre; rewrite !unsigned_lit by lia.
      split; [exact SREP|]. split; [exact HP|]. split; [exact ERR|]. split; [exact AUX|]. split; [exact MI|].
      split; [exact ST|]. split; [exact CE|]. split; [unfold ZI_STACK_U; lia|]. split; [lia|]. split; [exact ABB|].
      split; [exact AL64|]. split; [reflexivity|]. split; [first [reflexivity| vm_compute; reflexivity]|]. split; [exact FRM|].
      split; [exact P0|]. split; [exact P8|]. split; [exact PCR| exact PBL]. }
    cbv beta. intros ms1 [MK1 (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc1 & m1 & -> & FRM1 & HP1 & ERR1 & AUX1 & MI1 & ST1 & PR1 & SREP1)].
    rewrite unsigned_lit in ST1, PR1 by lia.
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x114))) by (cbn; lia).
     
    assert (FD1 : rw_cells psegsUS m1 (SPF + -64) [C4 (Z_to_bv 64 0)])
      by (eapply rpres_rw_cells; [exact PR1| exact FD| left; lia| intros ? ? []]).
    assert (FRr1 : rw_cells psegsUS m1 (SPF + -60) [CB 12 j1; C1 (Z_to_bv 8 73); CB 7 j2; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1])
      by (eapply rpres_rw_cells; [exact PR1| exact FRr| left; lia| intros ? ? []]).
    match type of SC with rw_cells psegsUS m A ?cs =>
      assert (SC1 : rw_cells psegsUS m1 A cs) by (eapply rpres_rw_cells; [exact PR1| exact SC| left; lia| intros ? ? []]) end.
    assert (SW1 : rw_cells psegsUS m1 SERWU [CB (Z.to_nat 32768) junk])
      by (eapply rpres_rw_cells; [exact PR1| exact SW| right; left; unfold SERWU, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia| intros ? ? []]).
    assert (PRA1 : rpres LB SPF (kinf_XSU SPF lo A) m0 m1)
      by (eapply rpres_trans; [exact PRA| eapply rpres_weaken; [exact PR1| lia| intros ? X; exact X| intros ? []]]).
    clear PRA PR1 FD FRr SC SW MI ST SREP HP ERR AUX.
    assert (KEEP : True /\ RHEAP st LB m1) by (split; [exact I| exact HP1]).
    pose proof (munch_refl [(lo, SPF); (A, A + 20); (SERWU, SERWU + 32768)] m1) as MUA. pose proof (wmono_refl psegsUS m1) as WMA.

     
    zstep. zstep. zstep. zstep. u32kT (SPF + -64) 0x124. zstep. zstep. zstep. u32kT (SPF + -64) 0x130.
    i64ldSU (InflateApi2.inflateMark_m ist).

     
    destruct (InflateApi2.inflateGetDictionary_m ist) as [rcv dd] eqn:EGD.
    zstep. zstep. zstep. zstep. zstep.
    match goal with MIc : mem_inv psegsUS ?mc, FRc : frm0 ?fcc |- _ =>
      eapply evt_cut;
      [ eapply (GDI st LB L HA mc F fcc errv) with (lo := lo) (ab := ab) (pv := pv) (dict := SERWU) (dlp := SPF + -64) (z := z) (ist := ist)
                                               (junk := junk) (jl := Z_to_bv 64 0) | ] end.
     
    1: unfold zi_pure_pre; rewrite !unsigned_lit by lia;
       split; [match goal with H : srep_inf _ _ _ _ _ _ |- _ => exact H end|];
       split; [match goal with H : RHEAP st LB _ |- _ => exact H end|];
       split; [match goal with H : rw_cells psegsUS _ RERRNO [C4 errv] |- _ => exact H end|];
       split; [match goal with H : rauxv_ok _ ab |- _ => exact H end|];
       split; [match goal with H : mem_inv psegsUS _ |- _ => exact H end|];
       split; [match goal with H : stk psegsUS _ lo (SPF + -64) |- _ => exact H end|];
       split; [exact CE|]; split; [unfold ZI_STACK_U; lia|]; split; [lia|]; split; [exact ABB|];
       split; [exact AL64|]; split; [reflexivity|]; split; [first [reflexivity| vm_compute; reflexivity]|];
       split; [match goal with H : frm0 _ |- _ => exact H end|];
       split; [exact P0|]; split; [exact P8|]; split; [exact PCR| exact PBL].
    1: match goal with H : rw_cells psegsUS _ SERWU [CB _ junk] |- _ => exact H end.
    1: exact SW0.
    1: unfold SERWU, RERRNO in *; lia.
    1: unfold SERWU, RAUXV_CELL in *; lia.
    1: exact SWLO.
    1: match goal with H : rw_cells psegsUS _ (SPF + -64) [C4 _] |- _ => exact H end.
    1: clear - A16; Z.div_mod_to_equations; lia.
    1: lia.
    1: rewrite unsigned_lit by lia; lia.
    1: right; unfold SERWU in *; lia.
    1: destruct PSW; [right| left]; unfold ZSTRM_SIZE'; lia.
    1: right; pose proof (FPLO (pv + 111) ltac:(left; unfold fp_strm; change (Z.of_N DslZlib.SIZEOF_z_stream) with 112; lia));
       unfold ZSTRM_SIZE'; lia.
    1: exact STW.
    1: exact WH32.
    cbv beta. intros ms3 PO3. rewrite EGD in PO3.
    destruct PO3 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc3 & m3 & -> & FRM3 & RCR & DB3 & DL3 & MU3 & WM3 & MI3 & ST3
                     & ERR3 & AUX3 & DW3 & LP3 & SR3).
    rewrite !unsigned_lit in MU3, ST3 by lia.
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x144))) by (cbn; lia).
     
    match goal with H : rw_cells psegsUS ?mo A [C8 (Z_to_bv 64 (fnv64 ?l)); ?c2; ?c3] |- _ =>
      assert (SC3 : rw_cells psegsUS m3 A [C8 (Z_to_bv 64 (fnv64 l)); c2; c3])
        by (eapply rw_cells_transport; [exact H| exact MU3| exact WM3| cbn; unfold SERWU in *; lia]); clear H end.
    match type of MU3 with munch _ ?mo _ => xkiT mo m3 MU3 WM3 end. maccI MU3 WM3.
    change Z_OK with 0 in LP3.
     
    zstep.
    destruct (Z.eqb_spec rcv 0) as [R0|RN].
    - subst rcv. br_f B0. try clear B0. cbn [Z.eqb] in LP3.
       
      zstep. zstep. zstep.
      assert (ZL0 : 0 <= zlength dd) by exact (Zle_0_nat _).
      try rewrite (sx32_small (zlength dd)) by lia. br_f B0. try clear B0.
       
      zstep. zstep. u32kT (SPF + -64) 0x15c. u32gdSU (zlength dd).
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      match goal with H : rw_cells psegsUS ?mm SERWU [CB _ (to_bytes dd ++ ?jr)] |- _ =>
        pose proof H as [[_ BYW] _]; cbn [cells_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes] in BYW; rewrite app_nil_r in BYW;
        apply bytes_at_app in BYW; destruct BYW as [DWB _] end.
      rewrite (zx32_smallSU (zlength dd)) by lia.
      match goal with MIc : mem_inv psegsUS ?mc |- _ =>
        eapply evt_cut;
        [ eapply (dsl_ser_bytes_spec A SERWU (zlength dd) _ (to_bytes dd) mc F);
            [ exact A8| exact A0| exact AB64| exact DWB
            | unfold SERWU in *; lia| unfold to_bytes, zlength; rewrite length_map; reflexivity| unfold SERWU in *; lia
            | exact MIc| sc_exactdSU] | ] end.
      intros ms5 PO5. destruct PO5 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & m5 & -> & MU5 & WM5 & MI5 & SC5).
      unfold scells in SC5. rewrite (map_unsigned_bytesSU dd DB3) in SC5.
      rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x384))) by (cbn; lia).
      clear DWB.
      match type of MU5 with munch _ ?mo _ => xkiT mo m5 MU5 WM5 end. maccI MU5 WM5.
       
      zstep. ki_pra SPF lo A. ki_epi SPF. ki_fin.
      rewrite (ser_window_okSU dd DL3). rewrite <- ?app_assoc.
      rewrite <- ?app_assoc in SC5. exact SC5.
    -  
      assert (KE : bv_eqb (Z_to_bv 64 rcv) z64 = false).
      { unfold bv_eqb. apply Z.eqb_neq. replace (bv_unsigned z64) with 0 by reflexivity.
        rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
        Z.div_mod_to_equations; lia. }
      rewrite KE. cbn [negb].
       
      zstep. zstep. zstep. u32kT (SPF + -64) 0x448. u32gdSU 4294967295.
      ki_pra SPF lo A. ki_epi SPF. ki_fin.
      rewrite (ser_window_errSU rcv dd RN). rewrite <- ?app_assoc.
      match goal with H : rw_cells psegsUS _ A [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => rewrite <- ?app_assoc in H; exact H end.
  Qed.
End KIT.
