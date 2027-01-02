(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZdStmtDP ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import deflateGetDictionary_siteOS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
 
Ltac zlen7 := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

 
 
 
 
Lemma CB2_merge7 : forall m A n1 n2 bs1 bs2 N, rw_cells psegsS m A [CB n1 bs1; CB n2 bs2] -> (n1 + n2)%nat = N -> exists bs, rw_cells psegsS m A [CB N bs].
Proof.
  intros m A n1 n2 bs1 bs2 N H E. pose proof (rw_cells_merge psegsS m A [] [CB n1 bs1; CB n2 bs2] [] H) as X.
  cbn [app cells_size csize] in X. rewrite Nat.add_0_r in X. rewrite E in X. eexists; exact X.
Qed.

Lemma rw_cells_CB_bytes7 : forall m A n bs, rw_cells psegsS m A [CB n bs] -> bytes_at psegsS m A bs.
Proof. intros m A n bs [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. Qed.

 
Lemma blk_ivls_forall7 : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (blk_addr blk, blk_addr blk + blk_size blk)) -> Forall P (blk_ivls L ids).
Proof.
  intros L ids P. unfold blk_ivls. induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [eapply H; [left; reflexivity| exact E]| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. eapply H; [right; exact Hb'| exact E'].
Qed.

 
Lemma rw_cells_C8_eqO : forall m A (x y : word), rw_cells psegsS m A [C8 x] -> rw_cells psegsS m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite !(proj2 (nth_error_None _ _)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.

Section DgdSiteProofS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawS librep.
  Hypothesis LR_SLOT_DEF : LR_SLOT_DEF_lawS librep srep_def.
   
  Hypothesis ZD2 : zd_lib2DP srep_def trep.

  

  Lemma def_slot_lowS : forall F (d : DS) st m c LA LBL slot z ds hn,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    (exists HA, srep_def m (bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z ds)
    /\ (forall a, fp_strm (nthN slot (pws c) 0) a \/ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) a ->
          0 <= a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a))
    /\ Forall (fun iv : Z * Z => 0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrPS.img_lo \/ AddrPS.img_hi <= fst iv))
              (strm_ivls (bmap (d_blocks d) LBL) (nthN slot (pws c) 0) ds)
    /\ (exists sblk, In sblk (lib_arena LA) /\ blk_addr sblk + 16 <= nthN slot (pws c) 0
                     /\ nthN slot (pws c) 0 + 112 <= blk_addr sblk + blk_size sblk).
  Proof.
    intros F d st m c LA LBL slot z ds hn HP LRX SLT NTH.
    assert (HPS : h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTH; reflexivity).
     
    destruct (LR_SLOT_DEF m d (pws c) LA LBL slot z ds LRX SLT HPS (ex_intro _ st (ex_intro _ (ac_lb F) HP))) as (HA & SREP & _).
    destruct (LR_ZSTRM m d (pws c) LA LBL slot (ZO_def z ds) LRX SLT HPS ltac:(left; exists z, ds; reflexivity))
      as (p & A & t & INs & PV1 & PV2).
    assert (INsL : In (p, A, t) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INs).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsL) as (SB1 & SB2 & SB3 & SB4 & SB5).
    cbn [blk_addr blk_size fst snd] in SB1, SB2, SB3, SB4, SB5.
    split; [exists HA; exact SREP|]. split; [| split].
    - intros a [Ha|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + unfold fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha. clear -Ha PV1 PV2 SB1 SB3 SB4 SB5. lia.
      + assert (IN0 : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Hblk0).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & R3 & R4 & R5). clear -R0 R1 R3 R4 R5. lia.
    - unfold strm_ivls. constructor.
      + cbn [fst snd]. unfold ZSTRM_SIZE. clear -PV1 PV2 SB1 SB3 SB4 SB5. lia.
      + apply blk_ivls_forall7. intros b blk Hb E.
        assert (IN0 : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact E).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & R3 & R4 & R5). cbn [fst snd]. clear -R1 R3 R4 R5. lia.
    - exists (p, A, t). split; [exact INs|]. cbn [blk_addr blk_size fst snd]. clear -PV1 PV2. lia.
  Qed.

   
  Lemma presS_dgd : forall F st LA LBL m m' W S sp pdl,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> sactx_ok F -> munch W m m' -> wmono psegsS m m' ->
    ac_lo F <= sp -> sp <= pdl -> sp <= ac_sp F - S_DS_FRAME ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= sp) \/ (pdl <= fst iv /\ snd iv <= pdl + 4) \/ In iv S) W ->
    scr_ivs LA S -> presS F (fun a => pdl <= a < pdl + 4) m m'.
  Proof.
    intros F st LA LBL m m' W S sp pdl HP AOK MU WM SLO SPL SPD FW SI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (sp <= x /\ ~ (pdl <= x < pdl + 4))) -> (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x).
    { intros x H1 H4. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. destruct F1 as [F1|[F1|F1]]; try lia. pose proof (H4 _ F1). cbn in *. lia. }
    unfold pclientS, plib_wS, GLOBALS_TOP, PRELRO_LO, PRELRO_HI, PLIB_W_LO, PLIB_W_HI, S_DS_FRAME in *. cbv beta in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; [lia|]. intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply OUT; [lia|]. intros iv Hiv.
      destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); lia.
    - apply OUT; [lia|]. intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
  Qed.

   
  Theorem deflateGetDictionary_siteOS_proof : deflateGetDictionary_siteOS_stmt librep hp.
  Proof.
    unfold deflateGetDictionary_siteOS_stmt.
    intros F d st m c slot z ds hnv sdict sp pdl frame jl
      x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
      AOK MIc SLT NTH W13 SDC SDR FRC FRB SP16 SPD SPLO DLW PDLF PDL4 PDLT X1E FRM.
    pose proof MIc as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LRX & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                       & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME, DGD_DEPTH_S in *.
    assert (FRS : 0 <= Z.of_nat (cells_size frame)) by lia.
    assert (SPU : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; lia).
     
    assert (GE : ds_strstart ds + ds_lookahead ds <= ds_high_water ds)
      by (pose proof W13 as X; unfold dslp_win13 in X; apply Z.ltb_ge in X; exact X).
     
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsS _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN3L) as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
    assert (A3E : sdict = A3 + 16).
    { pose proof (rw_cells_C8_eqO _ _ _ _ SDC SD24) as EA3. apply (f_equal bv_unsigned) in EA3.
      rewrite !unsigned_lit in EA3 by (clear - SDR Z1 Z4 AH; lia). exact EA3. }
    subst sdict. clear SD24.
     
    destruct (def_slot_lowS F d st m c LA LBL slot z ds hnv HP LRX SLT NTH)
      as ((HA & SREP) & FPA & SIV & (sblk & INsblk & EPV1 & EPV2)).
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INsblk).
     
    set (S := [(A3 + 16, A3 + 16 + 32768)]).
    assert (TL3 : In (p3, A3, 32784) (scr_tail LA)).
    { (unfold scr_tail; rewrite ELA, length_app; cbn [length]; replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia;
      rewrite skipn_app, skipn_all2 by lia; replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia; cbn; tauto). }
    assert (SI3 : scr_ivs LA S).
    { intros iv [<-|[]]. exists (p3, A3, 32784). (split; [exact TL3| cbn; lia]). }
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI3) as SF3.
    assert (DSB : A3 + 16 + 32768 <= blk_addr sblk \/ blk_addr sblk + blk_size sblk <= A3 + 16).
    { exact (sf_blk _ _ _ SF3 (A3 + 16, A3 + 16 + 32768) sblk (or_introl eq_refl) INsblkL
               (lib_arena_not_tail st (ac_lb F) LA LBL m sblk HP INsblk)). }
    unfold wz, S_DEFLATEGETDICTIONARY in *.
     
    pose proof ZD2 as [_ _ _ _ GD _ _ _ _ _].
    eapply evt_cut.
    { eapply (GD (bmap (d_blocks d) LBL) HA m FR fc) with (lo := ac_lo F) (dcap := 32768) (jl := jl) (junk := j3);
        [ exact SREP
        | unfold zd_pre, ZD_STACK_P; rewrite SPU; split; [exact MEMI|];
          split; [exact (proj1 (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)))|];
          split; [lia|]; split; [exact SP16|]; split; [exact X1E| exact FRM]
        | unfold stk_apart; rewrite SPU;
          eapply Forall_impl; [| exact SIV]; intros [l h] (H1 & H2 & _); cbn [fst snd] in *; right; clear - H2 CE; lia
        | exact J3
        | lia
        | clear - Z1; lia
        | exact DLW
        | exact PDL4
        | right; clear - Z4 CE; lia
        | rewrite SPU; lia
        | intros a Ha; split; intros X;
            [ destruct Ha as [Ha|Ha];
              [ unfold fp_strm in X; change (Z.of_N SIZEOF_z_stream) with 112 in X; clear - X Ha DSB EPV1 EPV2; lia
              | destruct (FPA a (or_introl X)) as [R _]; clear - R Ha CE SPLO PDLF FRS; lia ]
            | destruct Ha as [Ha|Ha];
              [ destruct X as (b0 & blk0 & Hb0 & Hblk0 & R0);
                pose proof (bmap_In _ _ _ _ Hblk0) as IB;
                assert (IBL : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact IB);
                destruct (sf_blk _ _ _ SF3 (A3 + 16, A3 + 16 + 32768) blk0 (or_introl eq_refl) IBL
                            (lbl_not_tail st (ac_lb F) LA LBL m blk0 HP IB)) as [Y|Y];
                  cbn [fst snd] in Y; clear - Y R0 Ha; lia
              | destruct (FPA a (or_intror X)) as [R _]; clear - R Ha CE SPLO PDLF FRS; lia ] ]
        | right; clear - Z4 CE SPLO PDLF FRS; lia
        | exact GE ]. }
    cbv beta. intros ms5 PO5.
    destruct (deflateGetDictionary_m ds) as [rcv dd] eqn:EGD.
    destruct PO5 as (u0 & u1 & u2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & u3 & u4 & u5 & u6 & fc5 & m5 & -> & FRM5 & RCR & MU5 & WM5 & MEMI5
                     & ST5 & SREP5 & DLC5 & DDL & DDB & junk' & DP5).
    apply evt_done.
    rewrite SPU in ST5, MU5. cbn [app] in MU5.
    assert (DLR : 0 <= zlength dd <= 32768) by (clear - DDL; zlen7; lia).
    set (W5 := [(A3 + 16, A3 + 16 + 32768); (pdl, pdl + 4); (ac_lo F, sp)]) in MU5.
     
    assert (DICTB5 : bytes_at psegsS m5 (A3 + 16) (to_bytes dd)).
    { apply (rw_cells_CB_bytes7 m5 (A3 + 16) (length dd)). exact (proj1 (proj1 (rw_cells_app psegsS m5 _ [_] [_]) DP5)). }
    destruct (CB2_merge7 m5 (A3 + 16) _ _ _ _ 32768 DP5) as (j3n & DICT5').
    { apply Nat2Z.inj. rewrite Nat2Z.inj_add, Z2Nat.id by (unfold zlength in *; lia).
      assert (E32 : Z.of_nat 32768 = 32768) by (vm_compute; reflexivity). rewrite E32. unfold zlength in *. lia. }
    clear DP5.
     
    assert (V5 : VAT psegsS m5 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU5| exact WM5|].
      rewrite vcells_size; subst W5; unfold S_V_OFF; try unfold VSIZE; cbn; clear - Z4 CE SPLO SPD PDLT FRS; lia. }
     
    assert (ST5' : stk psegsS m5 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [_ STH].
      destruct (stk_split psegsS m sp pdl (ac_sp F) STH ltac:(lia)) as [STa STbc].
      destruct (stk_split psegsS m pdl (pdl + 4) (ac_sp F) STbc ltac:(lia)) as [_ STc].
      pose proof (stk_of_rw_cells psegsS m5 pdl _ DLC5) as STb. cbn [cells_size csize Nat.add] in STb.
      change (Z.of_nat 4) with 4 in STb.
      apply (stk_merge psegsS m5 (ac_lo F) sp (ac_sp F)); [exact ST5| | lia].
      apply (stk_merge psegsS m5 sp pdl (ac_sp F)); [| | lia].
      { eapply stk_transport_disjoint; [exact STa| exact MU5| exact WM5|]. subst W5. cbn [disjoint_from].
        clear - Z4 CE SPLO PDLF FRS. lia. }
      apply (stk_merge psegsS m5 pdl (pdl + 4) (ac_sp F)); [exact STb| | lia].
      eapply stk_transport_disjoint; [exact STc| exact MU5| exact WM5|]. subst W5. cbn [disjoint_from].
      clear - Z4 CE SPLO PDLF FRS PDLT. lia. }
     
    assert (WA5 : warm W5 (ac_lo F) (ac_sp F + S_V_OFF + 648) S).
    { subst W5. unfold S_V_OFF. apply warm_cons_scr; [left; reflexivity|].
      apply warm_cons_stk; [lia| lia|]. apply warm_cons_stk; [lia| lia|]. apply warm_nil. }
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (G1 & G2 & G3 & G4 & G5). cbn in G1, G2, G3, G4, G5.
    pose proof (scr_last_sep st (ac_lb F) LA LBL LA0 m _ _ _ _ _ HP ELA ltac:(apply in_or_app; right; right; left; reflexivity)) as D13.
    cbn in D13.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (NE32 : blk_id (p3, A3, 32784) <> blk_id (p2, A2, 16400)).
    { rewrite ELA in ND.
      replace (LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)])
        with ((LA0 ++ [(p4, A4, 32784); (p3, A3, 32784)]) ++ [(p2, A2, 16400); (p1, A1, 8208)]) in ND
        by (rewrite <- app_assoc; reflexivity).
      rewrite !map_app in ND. pose proof (nodup_mid _ _ _ _ ND) as ND2. rewrite <- !map_app in ND2.
      exact (nodup_map_split blk_id _ _ _ _ ND2 ltac:(apply in_or_app; right; right; left; reflexivity) (or_introl eq_refl)). }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP IN3L IN2L NE32) as D23. cbn in D23.
    clear ND.
    assert (J15 : rw_cells psegsS m5 (A1 + 16) [CB 8192 j1]).
    { eapply rw_cells_transport; [exact J1| exact MU5| exact WM5|]. change (Z.of_nat (cells_size [CB 8192 j1])) with 8192.
      subst W5. cbn [disjoint_from]. clear - D13 B4 Z4 CE SPLO PDLF FRS. lia. }
    assert (J25 : rw_cells psegsS m5 (A2 + 16) [CB 16384 j2]).
    { eapply rw_cells_transport; [exact J2| exact MU5| exact WM5|]. change (Z.of_nat (cells_size [CB 16384 j2])) with 16384.
      subst W5. cbn [disjoint_from]. clear - D23 G4 Z4 CE SPLO PDLF FRS. lia. }
    assert (SCC5 : rw_cells psegsS m5 (PDSL_STATICS + 8)
                     [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]).
    { eapply rw_cells_transport; [exact SCC| exact MU5| exact WM5|]. subst W5. unfold PDSL_STATICS. cbn.
      clear - Z4 Z5 CE SPLO PDLF FRS AL. lia. }
    assert (SCR5 : scratch_ok m5 d LA).
    { split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3n.
      split; [exact ELA|]. split; [exact SCC5|]. split; [exact J15|]. split; [exact J25|]. exact DICT5'. }
     
    assert (SO5 : stdout_file m5 (ps_so st)).
    { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply rw_cells_transport; [exact F1| exact MU5| exact WM5|]. unfold file_cells. subst W5. cbn.
        clear - Z4 Z5 CE SPLO PDLF FRS AL. lia.
      - eapply rw_cells_transport; [exact F3| exact MU5| exact WM5|]. subst W5. cbn.
        clear - Z4 Z5 CE SPLO PDLF FRS AL. lia. }
    assert (MC5 : MemInvSc librep hp F d st m5 c).
    { eapply (minvc_close_arm librep hp LR_FRAME LR_VM F d d st st m m5 W5 S c c LA LBL);
        [ exact V | exact REL | exact WF | exact CH | exact HP | exact BRK | exact LRX | exact AEF | exact PAY | exact CFG
        | exact IB1 | exact IB2 | exact IB3 | exact ERR | exact UP | exact UR | exact SYS | exact SB | exact AUX | exact GZ
        | exact AOK
        | exact MU5 | exact WM5 | exact WA5 | exact SI3 | exact MEMI5 | exact ST5' | exact SO5 | reflexivity
        | exact SCR5 | exact V5 | exact REL | exact WF | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ]. }
    assert (SD24m5 : rw_cells psegsS m5 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
    { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SDC| exact MU5| exact WM5|].
      subst W5; cbn; clear - Z4 Z5 CE SPLO PDLF FRS AL; lia. }
    assert (FRC5 : rw_cells psegsS m5 sp frame).
    { eapply rw_cells_transport; [exact FRC| exact MU5| exact WM5|]. subst W5. cbn [disjoint_from].
      clear - Z4 CE SPLO PDLF FRS. lia. }
    assert (PR5 : presS F (fun a => pdl <= a < pdl + 4) m m5).
    {  
      eapply (presS_dgd F st LA LBL m m5 W5 S sp pdl);
        [exact HP| exact AOK| exact MU5| exact WM5| clear - SPLO; lia| clear - PDLF FRS; lia| clear - SPD; unfold S_DS_FRAME; lia| | exact SI3].
      subst W5. constructor; [right; right; left; reflexivity|]. constructor; [cbn; right; left; lia|].
      constructor; [cbn; left; lia| constructor]. }
     
    unfold dgd_postOS. rewrite EGD.
    exists u0, u1, u2, r1, r2, r3, r4, r5, r6, r7, u3, u4, u5, u6, fc5, m5.
    split; [reflexivity|]. split; [exact FRM5|]. split; [exact RCR|].
    split; [exact MC5|]. split; [exact DLC5|]. split; [exact DDL|]. split; [exact DDB|].
    split; [exact SD24m5|]. split; [exact DICTB5|]. split; [exact FRC5| exact PR5].
  Qed.
End DgdSiteProofS.

Check deflateGetDictionary_siteOS_proof.
