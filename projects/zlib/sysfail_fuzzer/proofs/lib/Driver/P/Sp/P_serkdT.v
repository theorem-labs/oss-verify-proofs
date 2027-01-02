(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZApiMisc DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZtRepP ZtHrepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZdStmtDP ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres P_zmisc P_seru32 P_serwin.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ser_rawz_raw_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_serkKT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZSerPub.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import LibRepP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma pblk_ivls_below_kd : forall L ids lo, (forall b blk, L b = Some blk -> blk_addr blk + blk_size blk <= lo) ->
  Forall (fun iv : Z * Z => snd iv <= lo) (blk_ivls L ids).
Proof.
  intros L ids lo H. induction ids as [|b ids IH]; cbn [blk_ivls flat_map]; [constructor|].
  destruct (L b) as [blk|] eqn:E; cbn [app]; [constructor; [cbn; exact (H b blk E)| exact IH]| exact IH].
Qed.

Lemma prw_cells_CB2_cat : forall m X n1 n2 bs1 bs2 N, rw_cells psegsS m X [CB n1 bs1; CB n2 bs2] -> (n1 + n2)%nat = N ->
  rw_cells psegsS m X [CB N (bs1 ++ bs2)].
Proof.
  intros m X n1 n2 bs1 bs2 N H E. pose proof H as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as (W1 & W2 & _).
  eapply rw_cells_recast; [exact H| | |].
  - cbn [cells_wf cell_wf]. split; [rewrite length_app; lia| exact I].
  - cbn [cells_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma pdpend_err : forall ds rc p b, deflatePending14_m ds = (rc, p, b) -> rc = Z_STREAM_ERROR -> p = 0 /\ b = 0.
Proof.
  intros ds rc p b E R. unfold deflatePending14_m in E.
  destruct (Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  destruct (negb _); injection E as <- <- <-; subst; cbv in R; discriminate R.
Qed.

Definition pkd_X (SPF lo A : Z) (a : Z) : Prop := (lo <= a < SPF) \/ (A <= a < A + 20) \/ (SERWINP <= a < SERWINP + 32768).

Section PKDT.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.

  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis GDP : deflateGetDictionary_stmtP srep_def.

  Hypothesis PND : deflatePending_stmtP srep_def.
  Hypothesis BND : deflateBound_stmtP srep_def trep.

  Definition pkd_post (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (ra : word)
      (SPF lo ab A : Z) (LB : list block) (st : PState) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm)
      (ds : deflate_state) (s out : list Z) (m : mem) (errv : word) : machine_state -> Prop :=
    fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                   x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ frm0 fc'
      /\ rpres LB SPF (pkd_X SPF lo A) m m'
      /\ mem_inv psegsS m' /\ stk psegsS m' lo SPF /\ RHEAP st LB m' /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
      /\ srep_def m' L HA pv z ds
      /\ (exists jw : list byte, rw_cells psegsS m' SERWINP [CB (Z.to_nat 32768) jw])
      /\ pscellsS m' A (s ++ out).

  Ltac pxd mo mn MU WM :=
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
                assert (T : rw_cells psegsS mn X cs)
                  by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; unfold RERRNO, SERWINP in *; lia]); clear H
              | clear H ]
    | H : srep_def mo ?L ?HA ?pv ?z ?ds |- _ =>
        first [ let T := fresh "SR" in
                assert (T : srep_def mn L HA pv z ds)
                  by (eapply srep_def_frame; [exact H|]; intros a Ha; apply MU;
                      match goal with FP : forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> 0 <= a < ?l0 |- _ =>
                        pose proof (FP a Ha) as Hal; rewrite wa_unsigned by lia; cbn; lia end); clear H
              | clear H ]
    | H : trep mo ?t ?LA ?HA |- _ =>
        first [ let T := fresh "TRx" in
                assert (T : trep mn t LA HA)
                  by (eapply trep_frame; [exact H|]; intros a Ha; apply MU;
                      match goal with TF : forall a, tfp t LA HA a -> 0 <= a < ?l0 |- _ =>
                        pose proof (TF a Ha) as Hal; rewrite wa_unsigned by lia; cbn; lia end); clear H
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

  Ltac pprd MU WM :=
    match type of MU with munch _ ?mo ?mn =>
    match goal with PRA : rpres ?LB ?SP ?X ?m0 mo |- _ =>
      let T := fresh "PRA" in
      assert (T : rpres LB SP X m0 mn)
        by (eapply rpres_trans; [exact PRA| eapply prpres_of_munch_k; [exact MU| exact WM|]];
            intros a Ha NX; unfold pkd_X in NX; cbv beta in NX; cbn [outside]; repeat split; try exact I; intros HH; apply NX; lia);
      clear PRA MU WM
    end end.

  Ltac pu32t SP off :=
    eapply evt_cut;
    [ eapply (p_dsl_ser_u32_spec SP); [assumption| eassumption| lia| assumption| reflexivity| assumption| assumption| assumption| lia| psc_exactd] |];
    let ms := fresh "ms" in let PO := fresh "PO" in let mN := fresh "mk" in let MUn := fresh "MU" in let WMn := fresh "WM" in
    let MIn := fresh "MI" in let STn := fresh "ST" in let SCn := fresh "SC" in
    intros ms PO; destruct PO as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & STn & SCn);
    unfold pscellsS in SCn;
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + off))) by (cbn; lia);
    match type of MUn with munch _ ?mo _ => pxd mo mN MUn WMn end;
    pprd MUn WMn.

  Ltac pkepi_d SPF :=
    zstep; zstep; zstep; zstep; zstep; zstep; zstep;
    match goal with D : rw_cells psegsS ?mm (SPF + -64) [C4 _], ST : stk psegsS ?mm ?lo (SPF + -64) |- _ =>
      release_frame D ST (SPF + -60) end;
    match goal with D : rw_cells psegsS ?mm (SPF + -60) [CB 4 _], ST : stk psegsS ?mm ?lo (SPF + -60) |- _ =>
      release_frame D ST (SPF + -56) end;
    match goal with D : rw_cells psegsS ?mm (SPF + -56) [C4 _], ST : stk psegsS ?mm ?lo (SPF + -56) |- _ =>
      release_frame D ST (SPF + -52) end;
    match goal with D : rw_cells psegsS ?mm (SPF + -52) [C4 _], ST : stk psegsS ?mm ?lo (SPF + -52) |- _ =>
      release_frame D ST (SPF + -48) end;
    match goal with D : rw_cells psegsS ?mm (SPF + -48) _, ST : stk psegsS ?mm ?lo (SPF + -48) |- _ =>
      release_frame D ST SPF end;
    zstep; zstep; apply evt_done.

  Ltac pkd_fin :=
    unfold pkd_post; do 16 eexists; split; [reflexivity|];
    split; [eassumption|]; split; [unfold pkd_X; eassumption|];
    do 6 (split; [eassumption|]);
    split; [eexists; match goal with H : rw_cells psegsS _ SERWINP [CB _ _] |- _ => exact H end|]; unfold pscellsS.

  Lemma pkd_win : forall (SPF lo ab A pv : Z) (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z)
      (z : zstrm) (ds : deflate_state) (s pre : list Z) (m0 m : mem) (errv : word) (junk : list byte) (F : bvmap 5 word) (fc : bv 32)
      (j4 : list byte) (wb wp r1 r8 r9 r18 r19 r20 : word)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo (SPF + -64) -> ATOP <= lo -> lo + 16384 + 80 <= SPF -> SPF mod 16 = 0 -> SPF + 1232 <= ab ->
    ab <= 2^47 -> frm0 fc -> bv_unsigned r1 mod 2 = 0 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 480 ->
    rw_cells psegsS m (SPF + -60) [CB 4 j4] -> rw_cells psegsS m (SPF + -56) [C4 z64] -> rw_cells psegsS m (SPF + -52) [C4 wb] ->
    rw_cells psegsS m (SPF + -64) [C4 wp] -> rw_cells psegsS m (SPF + -48) [C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
    pscellsS m A (s ++ pre) ->
    srep_def m L HA pv z ds -> RHEAP st LB m -> rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab ->
    pv + 112 <= lo -> (forall b blk, L b = Some blk -> blk_addr blk + blk_size blk <= lo) ->
    (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> 0 <= a < lo) ->
    rw_cells psegsS m SERWINP [CB (Z.to_nat 32768) junk] ->
    (pv + 112 <= SERWINP \/ SERWINP + 32768 <= pv) -> (forall a, fp_blks L (def_blks ds) a -> ~ (SERWINP <= a < SERWINP + 32768)) ->
    rpres LB SPF (pkd_X SPF lo A) m0 m ->
    ds_strstart ds + ds_lookahead ds <= ds_high_water ds ->
    evt psegsS (pkd_post x3 x4 r8 r9 r18 r19 r20 x21 x22 x23 x24 x25 x26 x27 F r1 SPF lo ab A LB st L HA pv z ds s
                 (pre ++ DslZlib.ser_window (deflateGetDictionary_m ds)) m0 errv)
      (MS (mkR x1 (Z_to_bv 64 (SPF + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x410))) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 AB ABB FRM R1E A8 ASP AV F0 FD FB FP FRr SC SREP HP ERR AUX PVLO BLKLO FPLO SW PSW STW PRA W13F.
    unfold pscellsS in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL48 : (SPF + -64) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    assert (ERRLO : RERRNO + 4 <= lo) by (unfold RERRNO in *; lia).
    assert (SWLO : SERWINP + 32768 <= lo) by (unfold SERWINP; lia).

    destruct (deflateGetDictionary_m ds) as [rcv dd] eqn:EGD.
    zstep. zstep. zstep. zstep. zstep. zstep.
    match goal with MIc : mem_inv psegsS ?mc, SRc : srep_def ?mc _ _ _ _ _, STc : stk psegsS ?mc lo (SPF + -64),
                    SWc : rw_cells psegsS ?mc SERWINP [CB _ ?jk], FDc : rw_cells psegsS ?mc (SPF + -56) [C4 _] |- _ =>
      eapply evt_cut;
      [ eapply (GDP L HA mc F) with (lo := lo) (pv := pv) (z := z) (ds := ds) (dp := SERWINP) (dcap := 32768) (lp := SPF + -56)
          (jl := z64) (junk := jk);
        [ exact SRc
        | unfold zd_pre, ZD_STACK_P; rewrite !unsigned_lit by lia; split; [exact MIc|]; split; [exact STc|]; split; [lia|];
          split; [exact AL48|]; split; [vm_compute; reflexivity| eassumption]
        | unfold stk_apart, strm_ivls; rewrite unsigned_lit by lia; constructor; [right; cbn [fst snd]; unfold ZSTRM_SIZE; lia|];
          eapply Forall_impl; [| apply (pblk_ivls_below_kd _ _ lo); exact BLKLO]; intros iv X; right; exact X
        | exact SWc
        | lia
        | unfold SERWINP; lia
        | exact FDc
        | clear - A16; Z.div_mod_to_equations; lia
        | right; lia
        | rewrite unsigned_lit by lia; lia
        | intros a [Ha|Ha]; split; intros X;
            [ destruct PSW; unfold fp_strm in X; change (Z.of_N DslZlib.SIZEOF_z_stream) with 112 in X; lia
            | exact (STW a X Ha)
            | pose proof (FPLO a (or_introl X)); lia
            | pose proof (FPLO a (or_intror X)); lia ]
        | right; lia
        | clear - W13F; lia ] | ] end.
    cbv beta. intros ms4 PO4. rewrite EGD in PO4.
    destruct PO4 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc4 & m4 & -> & FRM4 & RCR & MU4 & WM4 & MI4 & ST4
                     & SREP4 & LP4 & DLEN & DBYTES & junk' & DP4).
    rewrite !unsigned_lit in MU4, ST4 by lia. cbn [app] in MU4.
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x428))) by (cbn; lia).

    match goal with HPc : RHEAP st LB ?mc |- _ =>
      assert (HP4 : RHEAP st LB m4)
        by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_frame_proof; [exact HPc| exact MU4| exact WM4|];
            constructor; [right; left; unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, SERWINP; cbn; lia|];
            constructor; [left; cbn; lia|]; constructor; [left; cbn; lia| constructor]); clear HPc end.
    match goal with ERc : rw_cells psegsS ?mc RERRNO [C4 errv] |- _ =>
      assert (ERR4 : rw_cells psegsS m4 RERRNO [C4 errv])
        by (eapply rw_cells_transport; [exact ERc| exact MU4| exact WM4| cbn; unfold RERRNO, SERWINP in *; lia]); clear ERc end.
    match goal with AUc : rauxv_ok ?mc ab |- _ =>
      assert (AUX4 : rauxv_ok m4 ab)
        by (eapply rauxv_ok_frame; [exact AUc| exact MU4| exact WM4|];
            constructor; [cbn; unfold RAUXV_CELL, SERWINP in *; lia|]; constructor; [cbn; unfold RAUXV_CELL in *; lia|];
            constructor; [cbn; unfold RAUXV_CELL in *; lia| constructor]); clear AUc end.

    assert (DP4m : rw_cells psegsS m4 SERWINP [CB (Z.to_nat 32768) (to_bytes dd ++ junk')])
      by (eapply prw_cells_CB2_cat; [exact DP4| unfold Prelim.zlength, ZIface.zlength in *; lia]).
    clear DP4.

    match goal with H : rw_cells psegsS ?mo A [C8 (Z_to_bv 64 (fnv64 ?l)); ?c2; ?c3] |- _ =>
      assert (SC4 : rw_cells psegsS m4 A [C8 (Z_to_bv 64 (fnv64 l)); c2; c3])
        by (eapply rw_cells_transport; [exact H| exact MU4| exact WM4| cbn; unfold SERWINP; lia]); clear H end.
    match type of MU4 with munch _ ?mo _ => pxd mo m4 MU4 WM4 end.
    pprd MU4 WM4.
    change Z_OK with 0 in LP4.

    zstep.
    destruct (Z.eqb_spec rcv 0) as [R0|R0].
    - subst rcv. br_f K0. clear K0. cbn [Z.eqb] in LP4.

      zstep. zstep. zstep.
      assert (ZL0 : 0 <= zlength dd) by exact (Zle_0_nat _).
      rewrite (sx32_small (zlength dd)) by lia. br_f K1. clear K1.

      zstep. zstep. zstep. pu32t (SPF + -64) 0x444. pu32gd (zlength dd).

      zstep.
      destruct (Z.eq_dec (zlength dd) 0) as [DZ|DN].
      +
        br_t K2. clear K2.
        assert (DD0 : dd = []) by (destruct dd; [reflexivity| unfold Prelim.zlength, ZIface.zlength in DZ; cbn [length] in DZ; lia]).
        subst dd.
        pkepi_d SPF. pkd_fin.
        cbn [DslZlib.ser_window ZSerPub.ser_pending]. change Z_OK with 0. cbn [Z.eqb andb].
        rewrite (proj2 (Z.leb_le _ 32768)) by (first [lia| unfold Prelim.zlength, ZIface.zlength in *; cbn; lia]).
        rewrite app_nil_r. rewrite <- ?app_assoc in *. psc_exactd.
      + br_f K2. clear K2.

        match goal with H : rw_cells psegsS ?mm SERWINP [CB _ (to_bytes dd ++ ?jr)] |- _ =>
          pose proof H as [[_ BYW] _]; cbn [cells_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cbytes] in BYW; rewrite app_nil_r in BYW;
          apply bytes_at_app in BYW; destruct BYW as [BYW _] end.
        assert (LTB : Z.of_nat (length (to_bytes dd)) = zlength dd) by (unfold to_bytes; rewrite length_map; reflexivity).
        rewrite <- LTB.
        eapply evt_cut; [ eapply (pwin_D A SERWINP _ (to_bytes dd) _ F _ lo) |].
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

        intros ms6 PO6. destruct PO6 as (? & ? & ? & ? & ? & ? & ? & mwin & -> & MU6 & WM6 & MI6 & SC6). unfold pscellsS in SC6.
        match type of MU6 with munch _ ?mo _ => pxd mo mwin MU6 WM6 end. pprd MU6 WM6.
        rewrite (pto_bytes_unsigned dd DBYTES) in SC6.
        pkepi_d SPF. pkd_fin.
        cbn [DslZlib.ser_window ZSerPub.ser_pending]. change Z_OK with 0. cbn [Z.eqb andb].
        rewrite (proj2 (Z.leb_le _ 32768)) by (first [lia| unfold Prelim.zlength, ZIface.zlength in *; lia]).
        rewrite <- !app_assoc in SC6. exact SC6.
    - assert (KE : bv_eqb (Z_to_bv 64 rcv) z64 = false).
      { unfold bv_eqb. apply Z.eqb_neq. replace (bv_unsigned z64) with 0 by reflexivity.
        rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
        Z.div_mod_to_equations; lia. }
      rewrite KE. cbn [negb].

      zstep. zstep. zstep. pu32t (SPF + -64) 0x4b4. pu32gd 4294967295.
      zstep.
      pkepi_d SPF. pkd_fin.
      cbn [DslZlib.ser_window ZSerPub.ser_pending]. change Z_OK with 0. replace (rcv =? 0) with false by (symmetry; apply Z.eqb_neq; exact R0).
      cbn [andb].
      match goal with H : rw_cells psegsS _ A [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => rewrite <- ?app_assoc in H; exact H end.
  Qed.

  Lemma pkd_tail : forall (d : DS) (SPF lo ab A pv : Z) (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z)
      (t : DslZlibS.zt) (LA : list block)
      (z : zstrm) (ds : deflate_state) (s : list Z) (m0 m : mem) (errv : word) (junk : list byte) (F : bvmap 5 word) (fc : bv 32)
      (j4 : list byte) (r1 r8 r9 r18 r19 r20 : word)
      (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo (SPF + -64) -> ATOP <= lo -> lo + 16384 + 80 <= SPF -> SPF mod 16 = 0 -> SPF + 1232 <= ab ->
    ab <= 2^47 -> frm0 fc -> bv_unsigned r1 mod 2 = 0 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 480 ->
    rw_cells psegsS m (SPF + -64) [C4 z64; CB 4 j4; C4 z64; C4 z64; C8 r20; C8 r19; C8 r18; C8 r9; C8 r8; C8 r1] ->
    pscellsS m A s ->
    srep_def m L HA pv z ds -> RHEAP st LB m -> rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab ->

    trep m t LA HA -> (forall a, tfp t LA HA a -> 0 <= a < lo) ->
    (ds_gzhead ds <> 0 -> (forall l, gzh_name (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
                          /\ (forall l, gzh_comment (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)) ->
    pv + 112 <= lo -> (forall b blk, L b = Some blk -> blk_addr blk + blk_size blk <= lo) ->
    (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> 0 <= a < lo) ->
    rw_cells psegsS m SERWINP [CB (Z.to_nat 32768) junk] ->
    (pv + 112 <= SERWINP \/ SERWINP + 32768 <= pv) -> (forall a, fp_blks L (def_blks ds) a -> ~ (SERWINP <= a < SERWINP + 32768)) ->
    rpres LB SPF (pkd_X SPF lo A) m0 m ->
    ds_strstart ds + ds_lookahead ds <= ds_high_water ds ->
    evt psegsS (pkd_post x3 x4 r8 r9 r18 r19 r20 x21 x22 x23 x24 x25 x26 x27 F r1 SPF lo ab A LB st L HA pv z ds s
                 (ZSerPub.ser_pending (deflatePending14_m ds)
                  ++ DslState.ser_u64 (deflateBound_gm (hd_lookup (zt_heads t) (ds_gzhead ds)) ds 0)
                  ++ DslZlib.ser_window (deflateGetDictionary_m ds)) m0 errv)
      (MS (mkR x1 (Z_to_bv 64 (SPF + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 pv) x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x394))) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 AB ABB FRM R1E A8 ASP AV FR SC SREP HP ERR AUX TR TRL GZN PVLO BLKLO FPLO SW PSW STW PRA W13F.
    unfold pscellsS in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL48 : (SPF + -64) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    assert (ERRLO : RERRNO + 4 <= lo) by (unfold RERRNO in *; lia).
    assert (SWLO : SERWINP + 32768 <= lo) by (unfold SERWINP; lia).

    pose proof (proj1 (rw_cells_app psegsS m (SPF + -64) [C4 z64] _) FR) as [FP FRa]; clear FR.
    cbn [cells_size csize Nat.add] in FRa. replace (SPF + -64 + Z.of_nat 4) with (SPF + -60) in FRa by lia.
    pose proof (proj1 (rw_cells_app psegsS m (SPF + -60) [CB 4 j4] _) FRa) as [F0 FRb]; clear FRa.
    cbn [cells_size csize Nat.add] in FRb. replace (SPF + -60 + Z.of_nat 4) with (SPF + -56) in FRb by lia.
    pose proof (proj1 (rw_cells_app psegsS m (SPF + -56) [C4 z64] _) FRb) as [FD FRc]; clear FRb.
    cbn [cells_size csize Nat.add] in FRc. replace (SPF + -56 + Z.of_nat 4) with (SPF + -52) in FRc by lia.
    pose proof (proj1 (rw_cells_app psegsS m (SPF + -52) [C4 z64] _) FRc) as [FB FRr]; clear FRc.
    cbn [cells_size csize Nat.add] in FRr. replace (SPF + -52 + Z.of_nat 4) with (SPF + -48) in FRr by lia.

    destruct (deflatePending14_m ds) as [[prc pend] bits] eqn:EPD.
    zstep. zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (PND d L HA m F fc) with (lo := lo) (pv := pv) (pendc := SPF + -64) (bitsc := SPF + -52) (z := z) (ds := ds) (jp := z64) (jb := z64);
        [ exact SREP | exact MI | rewrite unsigned_lit by lia; exact ST | rewrite unsigned_lit by lia; unfold ZD_STACK_P; lia
        | rewrite unsigned_lit by lia; exact AL48 | vm_compute; reflexivity | exact FRM | exact FP | exact FB
        | clear - A16; Z.div_mod_to_equations; lia | clear - A16; Z.div_mod_to_equations; lia
        | rewrite unsigned_lit by lia; lia | rewrite unsigned_lit by lia; lia | lia
        | intros a Ha; split; intros X;
            [ unfold fp_strm in X; change (Z.of_N DslZlib.SIZEOF_z_stream) with 112 in X; lia
            | pose proof (FPLO a (or_intror X)); lia ] ]. }
    cbv beta. intros ms1 PO1. rewrite EPD in PO1.
    destruct PO1 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc1 & m1 & -> & FRM1 & PR1 & PB1 & BR1 & MU1 & WM1 & MI1 & ST1 & PC1 & BC1).
    rewrite !unsigned_lit in MU1, ST1 by lia.
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x3a4))) by (cbn; lia).

    assert (PC1' : rw_cells psegsS m1 (SPF + -64) [C4 (Z_to_bv 64 pend)]).
    { destruct (Z.eqb_spec prc Z_STREAM_ERROR) as [E|E]; [| exact PC1].
      destruct (pdpend_err ds prc pend bits EPD E) as [-> _]. exact PC1. }
    assert (BC1' : rw_cells psegsS m1 (SPF + -52) [C4 (Z_to_bv 64 bits)]).
    { destruct (Z.eqb_spec prc Z_STREAM_ERROR) as [E|E]; [| exact BC1].
      destruct (pdpend_err ds prc pend bits EPD E) as [_ ->]. exact BC1. }
    clear PC1 BC1 FP FB.
    match goal with H : rw_cells psegsS ?mo A [C8 (Z_to_bv 64 (fnv64 ?l)); ?c2; ?c3] |- _ =>
      assert (SC1 : rw_cells psegsS m1 A [C8 (Z_to_bv 64 (fnv64 l)); c2; c3])
        by (eapply rw_cells_transport; [exact H| exact MU1| exact WM1| cbn; lia]); clear H end.
    pxd m m1 MU1 WM1. pprd MU1 WM1.

    zstep. zstep. zstep. zstep. pu32t (SPF + -64) 0x3b4. zstep. zstep. zstep. pu32t (SPF + -64) 0x3c0.
    pi64d prc.

    zstep. zstep. zstep. pu32t (SPF + -64) 0x3cc. pu32gd pend.

    zstep. zstep. zstep. zstep. pu32t (SPF + -64) 0x3dc. zstep. zstep. zstep. pu32t (SPF + -64) 0x3e8.
    pi64d bits.

    zstep. zstep. zstep.
    match goal with MIc : mem_inv psegsS ?mc, SRc : srep_def ?mc _ _ _ _ _, TRc : trep ?mc _ _ _, STc : stk psegsS ?mc lo (SPF + -64) |- _ =>
      eapply evt_cut;
      [ eapply (BND d L HA LA t mc F) with (lo := lo) (pv := pv) (slen := 0) (z := z) (ds := ds);
          [ exact SRc | exact TRc | exact GZN | exact MIc | rewrite unsigned_lit by lia; exact STc
          | rewrite unsigned_lit by lia; unfold ZD_STACK_P; lia | rewrite unsigned_lit by lia; exact AL48 | vm_compute; reflexivity
          | eassumption | lia ] | ] end.
    cbv beta. intros ms2 PO2.
    destruct PO2 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & fc2 & m2 & -> & FRM2 & BRG2 & MU2 & WM2 & MI2 & ST2).
    rewrite !unsigned_lit in MU2, ST2 by lia.
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x3f4))) by (cbn; lia).
    match goal with H : rw_cells psegsS ?mo A [C8 (Z_to_bv 64 (fnv64 ?l)); ?c2; ?c3] |- _ =>
      assert (SC2 : rw_cells psegsS m2 A [C8 (Z_to_bv 64 (fnv64 l)); c2; c3])
        by (eapply rw_cells_transport; [exact H| exact MU2| exact WM2| cbn; lia]); clear H end.
    match type of MU2 with munch _ ?mo _ => pxd mo m2 MU2 WM2 end. pprd MU2 WM2.

    zstep. zstep. zstep. zstep. pu32t (SPF + -64) 0x404. zstep. zstep. zstep. pu32t (SPF + -64) 0x410.
    pu64d (deflateBound_gm (hd_lookup (zt_heads t) (ds_gzhead ds)) ds 0).

    rewrite (app_assoc (ZSerPub.ser_pending (prc, pend, bits))).

    eapply pkd_win;
      first [ (lazymatch goal with
               | |- pscellsS _ _ _ => fail
               | |- rw_cells psegsS _ ?X _ => match goal with H : rw_cells psegsS _ X _ |- _ => exact H end
               | _ => eassumption end)
            | (unfold pscellsS;
               change (ZSerPub.ser_pending (prc, pend, bits)) with (DslState.ser_i64 prc ++ DslState.ser_u32 pend ++ DslState.ser_i64 bits);
               rewrite <- ?app_assoc;
               match goal with H : rw_cells psegsS _ A [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => rewrite <- ?app_assoc in H; exact H end) ].
  Qed.
End PKDT.
