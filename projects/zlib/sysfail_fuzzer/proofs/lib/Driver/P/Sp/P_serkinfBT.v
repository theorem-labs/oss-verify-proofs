(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZtRepP ZtHrepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmt2DPE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres P_zmisc P_seru32 P_serwin.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ser_rawz_raw_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_serkKT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

 

Section PKInfB.
  Context {rc : runConstT}.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis ZI : zi_libDP srep_inf.
  

  Hypothesis MARK : ZiStmt2DPE.inflateMark_stmtP_e srep_inf.

   
  Ltac pxk mo mn MU WM :=
    repeat match goal with
    | H : mem_inv psegsS mo |- _ => clear H
    | H : pscellsS mo _ _ |- _ => clear H
    | H : rw_cells psegsS mo _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => clear H
    | H : stk psegsS mo ?l ?hh |- _ =>
        first [ let T := fresh "STx" in
                assert (T : stk psegsS mn l hh) by (eapply stk_transport_disjoint; [exact H| exact MU| exact WM| cbn; lia]); clear H
              | clear H ]
    | H : rw_cells psegsS mo ?X ?cs |- _ =>
        first [ let T := fresh "RC" in
                assert (T : rw_cells psegsS mn X cs) by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; lia]); clear H
              | clear H ]
    | H : ro_cells psegsS mo ?X ?cs |- _ =>
        first [ let T := fresh "RO" in
                assert (T : ro_cells psegsS mn X cs) by (eapply pro_cells_xport; [exact H| exact MU| cbn; lia]); clear H
              | clear H ]
    | H : srep_inf mo ?L ?HA ?pv ?z ?st |- _ =>
        first [ let T := fresh "SR" in
                assert (T : srep_inf mn L HA pv z st)
                  by (eapply srep_inf_frame; [exact H|]; intros a Ha; apply MU;
                      match goal with FP : forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> 0 <= a < ?l0 |- _ =>
                        pose proof (FP a Ha) as Hal; rewrite wa_unsigned by lia; cbn; lia end); clear H
              | clear H ]
    | H : RHEAP ?s0 ?LB mo |- _ =>
        first [ let T := fresh "HPx" in
                assert (T : RHEAP s0 LB mn)
                  by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_frame_proof; [exact H| exact MU| exact WM| apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [left; cbn; lia|]); destruct Hiv]); clear H
              | clear H ]
    | H : rauxv_ok mo ?B |- _ =>
        first [ let T := fresh "AUx" in
                assert (T : rauxv_ok mn B)
                  by (eapply rauxv_ok_frame; [exact H| exact MU| exact WM| apply Forall_forall; intros iv Hiv; repeat (destruct Hiv as [<-|Hiv]; [cbn; unfold RAUXV_CELL in *; lia|]); destruct Hiv]); clear H
              | clear H ]
    end.

   
  Ltac ppra MU WM :=
    match type of MU with munch _ ?mo ?mn =>
    match goal with PRA : rpres ?LB ?SP ?X ?m0 mo |- _ =>
      let T := fresh "PRA" in
      assert (T : rpres LB SP X m0 mn)
        by (eapply rpres_trans; [exact PRA| eapply prpres_of_munch_k; [exact MU| exact WM|]];
            intros a Ha NX; cbv beta in NX; cbn [outside]; repeat split; try exact I; intros HH; apply NX; lia);
      clear PRA MU WM
    end end.

  Ltac pu32r SP off :=
    eapply evt_cut;
    [ eapply (p_dsl_ser_u32_spec SP); [assumption| eassumption| lia| assumption| reflexivity| assumption| assumption| assumption| lia| psc_exactd] |];
    let ms := fresh "ms" in let PO := fresh "PO" in let mN := fresh "mk" in let MUn := fresh "MU" in let WMn := fresh "WM" in
    let MIn := fresh "MI" in let STn := fresh "ST" in let SCn := fresh "SC" in
    intros ms PO; destruct PO as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & STn & SCn);
    unfold pscellsS in SCn;
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + off))) by (cbn; lia);
    match type of MUn with munch _ ?mo _ => pxk mo mN MUn WMn end;
    ppra MUn WMn.

   
  Ltac pxr mo mn PR :=
    repeat match goal with
    | H : mem_inv psegsS mo |- _ => clear H
    | H : stk psegsS mo _ _ |- _ => clear H
    | H : RHEAP _ _ mo |- _ => clear H
    | H : rauxv_ok mo _ |- _ => clear H
    | H : srep_inf mo _ _ _ _ _ |- _ => clear H
    | H : rw_cells psegsS mo ?X ?cs |- _ =>
        first [ let T := fresh "RC" in
                assert (T : rw_cells psegsS mn X cs)
                  by (eapply rpres_rw_cells; [exact PR| exact H| cbn [cells_size csize Nat.add];
                        first [left; lia| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, SERWINP in *; cbn; lia] |
                        intros ? ? [] ]); clear H
              | clear H ]
    end.

   
  Ltac pi64long v := let H := fresh "SCx" in pschd H;
    match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
      rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
      replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_i64 v) in H
        by (rewrite P_serkKT.ser_i64_long; f_equal; pm32d) end.

   
  Definition pkinf_X (SPF lo A : Z) (a : Z) : Prop := (lo <= a < SPF) \/ (A <= a < A + 20) \/ (SERWINP <= a < SERWINP + 32768).

   
  Definition pkinf_post (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (ra : word)
      (SPF lo ab A : Z) (LB : list block) (st : PState) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm)
      (ist : inflate_state) (s out : list Z) (m : mem) (errv : word) : machine_state -> Prop :=
    fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (fc' : bv 32) (m' : mem) (junk' : list byte),
      ms' = MS (mkR ra (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                   x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ frm0 fc'
      /\ rpres LB SPF (pkinf_X SPF lo A) m m'
      /\ mem_inv psegsS m' /\ stk psegsS m' lo SPF /\ RHEAP st LB m' /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
      /\ srep_inf m' L HA pv z ist
      /\ rw_cells psegsS m' SERWINP [CB (Z.to_nat 32768) junk']
      /\ pscellsS m' A (s ++ out).

   
  Ltac pzpre_k SREP HP ERR AUX MI ST CE LOSP AB ABB A16 FRM P0 P8 PCR PBL :=
    unfold zi_pure_pre; rewrite !unsigned_lit by lia;
    split; [exact SREP|]; split; [exact HP|]; split; [exact ERR|]; split; [exact AUX|]; split; [exact MI|];
    split; [exact ST|]; split; [exact CE|]; split; [unfold ZI_STACK_P; lia|]; split; [lia|]; split; [exact ABB|];
    split; [exact A16|]; split; [reflexivity|]; split; [reflexivity|]; split; [exact FRM|];
    split; [exact P0|]; split; [exact P8|]; split; [exact PCR| exact PBL].

  Ltac pzpre_g := unfold zi_pure_pre; rewrite !unsigned_lit by lia;
    do 17 (split; [first [eassumption| reflexivity| unfold ZI_STACK_P; lia| lia]|]); first [eassumption| reflexivity| lia].

   
  Ltac pkepi SPF :=
    zstep; zstep; zstep; zstep; zstep; zstep; zstep;
    match goal with D : rw_cells psegsS ?mm (SPF + -64) [C4 _], ST : stk psegsS ?mm ?lo (SPF + -64) |- _ =>
      release_frame D ST (SPF + -60) end;
    match goal with D : rw_cells psegsS ?mm (SPF + -60) _, ST : stk psegsS ?mm ?lo (SPF + -60) |- _ =>
      release_frame D ST SPF end;
    zstep; zstep; apply evt_done.

   
  

  Ltac pkfin :=
    unfold pkinf_post; do 17 eexists; split; [reflexivity|];
    split; [eassumption|]; split; [unfold pkinf_X; eassumption|];
    split; [match goal with H : mem_inv psegsS _ |- _ => exact H end|];
    split; [match goal with H : stk psegsS _ _ _ |- _ => exact H end|];
    split; [match goal with H : RHEAP _ _ _ |- _ => exact H end|];
    split; [match goal with H : rw_cells psegsS _ RERRNO [C4 _] |- _ => exact H end|];
    split; [match goal with H : rauxv_ok _ _ |- _ => exact H end|];
    split; [match goal with H : srep_inf _ _ _ _ _ _ |- _ => exact H end|];
    split; [match goal with H : rw_cells psegsS _ SERWINP [CB _ _] |- _ => exact H end|];
    unfold pscellsS.

   
  Lemma pkinf_tail : forall (SPF lo ab A pv : Z) (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z)
      (z : zstrm) (ist : inflate_state) (s : list Z) (m0 m : mem) (errv : word) (junk : list byte) (F : bvmap 5 word) (fc : bv 32)
      (w0 : word) (j12 : list byte) (r1 r8 r9 r18 r19 r20 : word)
      (x1 x3 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo (SPF + -64) -> ATOP <= lo -> lo + 16384 + 80 <= SPF -> SPF mod 16 = 0 -> SPF + 1232 <= ab ->
    ab <= 2^47 -> frm0 fc -> bv_unsigned r1 mod 2 = 0 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 480 ->
    rw_cells psegsS m (SPF + -64) [C4 w0; CB 12 j12; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
    pscellsS m A s ->
    srep_inf m L HA pv z ist -> RHEAP st LB m -> rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab ->
    0 < pv -> pv mod 8 = 0 -> rclient_range LB (SPF + -64) pv ZSTRM_SIZE' -> (forall b blk, In b (inf_blks ist) -> L b = Some blk -> In blk LB) ->
    (forall a, fp_strm pv a \/ fp_blks L (inf_blks ist) a -> 0 <= a < lo) ->
    rw_cells psegsS m SERWINP [CB (Z.to_nat 32768) junk] ->
    (pv + 112 <= SERWINP \/ SERWINP + 32768 <= pv) -> (forall a, fp_blks L (inf_blks ist) a -> ~ (SERWINP <= a < SERWINP + 32768)) ->
    is_whave ist <= 32768 ->    
    rpres LB SPF (pkinf_X SPF lo A) m0 m ->
    evt psegsS (pkinf_post x3 (Z_to_bv 64 RATP) r8 r9 r18 r19 r20 x21 x22 x23 x24 x25 x26 x27 F r1 SPF lo ab A LB st L HA pv z ist s
                 (DslState.ser_i64 (InflateApi2.inflateMark_m ist) ++ DslZlib.ser_window (InflateApi2.inflateGetDictionary_m ist)) m0 errv)
      (MS (mkR x1 (Z_to_bv 64 (SPF + -64)) x3 (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x22c))) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 AB ABB FRM R1E A8 ASP AV FR SC SREP HP ERR AUX P0 P8 PCR PBL FPLO SW PSW STW WH32 PRA.
    unfold pscellsS in SC. unfold pkinf_X in PRA. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL64 : (SPF + -64) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    assert (ERRLO : RERRNO + 4 <= lo) by (unfold RERRNO in *; lia).
    assert (SWLO : SERWINP + 32768 <= lo) by (unfold SERWINP; lia).
     
    zstep. zstep.
    eapply evt_cut.
    { eapply (MARK st LB L HA m F fc errv) with (lo := lo) (ab := ab) (z := z) (ist := ist).
      pzpre_k SREP HP ERR AUX MI ST CE LOSP AB ABB AL64 FRM P0 P8 PCR PBL. }
    cbv beta. intros ms1 [MK1 (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc1 & m1 & -> & FRM1 & HP1 & ERR1 & AUX1 & MI1 & ST1 & PR1 & SREP1)].
    rewrite unsigned_lit in ST1, PR1 by lia.
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x234))) by (cbn; lia).
    pxr m m1 PR1.
    assert (PRA1 : rpres LB SPF (fun a => (lo <= a < SPF) \/ (A <= a < A + 20) \/ (SERWINP <= a < SERWINP + 32768)) m0 m1)
      by (eapply rpres_trans; [exact PRA| eapply rpres_weaken; [exact PR1| lia| intros ? X; exact X| intros ? []]]).
    clear PRA PR1.
     
    zstep. zstep. zstep. zstep. pu32r (SPF + -64) 0x244. zstep. zstep. zstep. pu32r (SPF + -64) 0x250.
    pi64long (InflateApi2.inflateMark_m ist).
     
    destruct (InflateApi2.inflateGetDictionary_m ist) as [rcv dd] eqn:EGD.
    zstep. zstep. zstep. zstep. zstep. zstep.
    match goal with H : rw_cells psegsS ?mc (SPF + -64) (C4 ?w :: ?rest) |- _ =>
      pose proof (proj1 (rw_cells_app psegsS mc (SPF + -64) [C4 w] rest) H) as [FD FRr]; clear H end.
    cbn [cells_size csize Nat.add] in FRr. replace (SPF + -64 + Z.of_nat 4) with (SPF + -60) in FRr by lia.
    assert (DL4 : (SPF + -64) mod 4 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    match goal with MIc : mem_inv psegsS ?mc, SWc : rw_cells psegsS ?mc SERWINP [CB _ ?jk] |- _ =>
      eapply evt_cut; [ eapply ((zi_getdict _ ZI) st LB L HA mc F fc1) with (lo := lo) (ab := ab) (z := z) (ist := ist) (dict := SERWINP) (dlp := SPF + -64) (junk := jk) |] end.
    1: pzpre_g. 1: match goal with H : rw_cells psegsS _ SERWINP [CB _ _] |- _ => exact H end. 1: unfold SERWINP; lia. 1: unfold SERWINP, RERRNO; lia. 1: unfold SERWINP, RAUXV_CELL; lia. 1: exact SWLO.
    1: exact FD. 1: exact DL4. 1: lia. 1: rewrite unsigned_lit by lia; lia. 1: right; unfold SERWINP; lia.
    1: destruct PSW; [right| left]; unfold ZSTRM_SIZE'; lia.
    1: right; pose proof (FPLO (pv + 111) ltac:(left; unfold fp_strm; change (Z.of_N DslZlib.SIZEOF_z_stream) with 112; lia)); unfold ZSTRM_SIZE'; lia.
    1: exact STW.
    1: exact WH32.
    cbv beta. intros ms4 PO4. rewrite EGD in PO4.
    destruct PO4 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc4 & m4 & -> & FRM4 & RCR & DDB & DDL & MU4 & WM4 & MI4 & ST4
                     & ERR4 & AUX4 & DC4 & DLc4 & SREP4).
    rewrite unsigned_lit in MU4, ST4 by lia.
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x268))) by (cbn; lia).
    match goal with HPc : RHEAP st LB ?mc |- _ =>
      assert (HP4 : RHEAP st LB m4)
        by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_frame_proof; [exact HPc| exact MU4| exact WM4|];
            constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, SERWINP; cbn; lia|];
            constructor; [left; cbn; lia|]; constructor; [left; cbn; lia| constructor]); clear HPc end.
     
    match goal with H : rw_cells psegsS ?mo A [C8 (Z_to_bv 64 (fnv64 ?l)); ?c2; ?c3] |- _ =>
      assert (SC4 : rw_cells psegsS m4 A [C8 (Z_to_bv 64 (fnv64 l)); c2; c3])
        by (eapply rw_cells_transport; [exact H| exact MU4| exact WM4| cbn; lia]); clear H end.
    match type of MU4 with munch _ ?mo _ => pxk mo m4 MU4 WM4 end.
    ppra MU4 WM4.
    change Z_OK with 0 in DLc4.
     
    zstep.
    destruct (Z.eqb_spec rcv 0) as [R0|R0].
    - subst rcv. br_f K0. clear K0. cbn [Z.eqb] in DLc4.
       
      zstep. zstep. zstep.
      assert (ZL0 : 0 <= zlength dd) by exact (Zle_0_nat _).
      rewrite (sx32_small (zlength dd)) by lia. br_f K1. clear K1.
       
      zstep. zstep. zstep. pu32r (SPF + -64) 0x284. pu32gd (zlength dd).
       
      zstep.
      destruct (Z.eq_dec (zlength dd) 0) as [DZ|DN].
      +  
        br_t K2. clear K2.
        assert (DD0 : dd = []) by (destruct dd; [reflexivity| unfold Prelim.zlength, ZIface.zlength in DZ; cbn [length] in DZ; lia]).
        subst dd.
        pkepi SPF. pkfin.
        cbn [DslZlib.ser_window]. change Z_OK with 0. cbn [Z.eqb andb].
        rewrite (proj2 (Z.leb_le _ 32768)) by (first [lia| unfold Prelim.zlength, ZIface.zlength in *; cbn; lia]).
        rewrite app_nil_r. rewrite <- !app_assoc in *. psc_exactd.
      + br_f K2. clear K2.
         
        match goal with H : rw_cells psegsS ?mm SERWINP [CB _ (to_bytes dd ++ ?jr)] |- _ =>
          pose proof H as [[_ BYW] _]; cbn [cells_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes] in BYW; rewrite app_nil_r in BYW;
          apply bytes_at_app in BYW; destruct BYW as [BYW _] end.
        assert (LTB : Z.of_nat (length (to_bytes dd)) = zlength dd) by (unfold to_bytes; rewrite length_map; reflexivity).
        rewrite <- LTB.
        eapply evt_cut; [ eapply (pwin_I A SERWINP _ (to_bytes dd) _ F _ lo) |].
        1: exact A8.
        1: exact A0.
        1: exact AB64.
        1: lia.
        1: unfold SERWINP; lia.
        1: rewrite LTB; unfold SERWINP in *; unfold Prelim.zlength, ZIface.zlength in *; lia.
        1: rewrite LTB; unfold Prelim.zlength, ZIface.zlength in *; lia.
        1: eassumption.
        1: unfold pscellsS; psc_exactd.
        1: exact BYW.
        intros ms6 PO6. destruct PO6 as (? & ? & ? & ? & ? & ? & ? & mk6 & -> & MU6 & WM6 & MI6 & SC6). unfold pscellsS in SC6.
        match type of MU6 with munch _ ?mo _ => pxk mo mk6 MU6 WM6 end. ppra MU6 WM6.
        rewrite (pto_bytes_unsigned dd DDB) in SC6.
        pkepi SPF. pkfin.
        cbn [DslZlib.ser_window]. change Z_OK with 0. cbn [Z.eqb andb].
        rewrite (proj2 (Z.leb_le _ 32768)) by (first [lia| unfold Prelim.zlength, ZIface.zlength in *; lia]).
        rewrite <- !app_assoc in SC6. exact SC6.
    - assert (KE : bv_eqb (Z_to_bv 64 rcv) z64 = false).
      { unfold bv_eqb. apply Z.eqb_neq. replace (bv_unsigned z64) with 0 by reflexivity.
        rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
        Z.div_mod_to_equations; lia. }
      rewrite KE. cbn [negb].
      replace (rcv =? 0) with false in DLc4 by (symmetry; apply Z.eqb_neq; exact R0).
       
      zstep. zstep. zstep.
       
      eapply evt_cut;
      [ eapply (p_dsl_ser_u32_spec (SPF + -64)); [assumption| eassumption| lia| assumption| reflexivity| assumption| assumption| assumption| lia| psc_exactd] |].
      intros msW POW; destruct POW as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mkW & -> & MUW & WMW & MIW & STW2 & SCW);
      unfold pscellsS in SCW;
      rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x4b4))) by (cbn; lia).
      match type of MUW with munch _ ?mo _ => pxk mo mkW MUW WMW end.
      ppra MUW WMW.
      pu32gd 4294967295.
      zstep.
      pkepi SPF. pkfin.
      cbn [DslZlib.ser_window]. change Z_OK with 0. replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact R0).
      cbn [andb].
      match goal with H : rw_cells psegsS _ A [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => rewrite <- !app_assoc in H; exact H end.
  Qed.
End PKInfB.
