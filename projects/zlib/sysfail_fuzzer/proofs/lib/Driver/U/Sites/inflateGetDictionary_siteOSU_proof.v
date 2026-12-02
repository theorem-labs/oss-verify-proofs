(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateCarrier.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import inflateGetDictionary_siteOSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
Ltac zlen17 := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

 
Lemma rw_cells_C8_eqIU17 : forall m A (x y : word), rw_cells psegsUS m A [C8 x] -> rw_cells psegsUS m A [C8 y] -> x = y.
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
Lemma n32768IU17 : Z.to_nat 32768 = 32768%nat.
Proof. reflexivity. Qed.

Section IgdSiteProofSU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawSU librep.
  Hypothesis LR_SLOT_INF : LR_SLOT_INF_lawSU librep srep_inf trep tfp hfp.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
   
  Hypothesis ZI : zi_libDU srep_inf.

  

  Lemma inf_slot_lowSU : forall F (d : DS) st m c LA LBL slot z ist hn,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} ->
    (exists HA, srep_inf m (bmap (d_blocks d) LBL) HA (nthN slot (pws c) 0) z ist)
    /\ (forall a, fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a -> 0 <= a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a))
    /\ (exists sblk, In sblk (lib_arena LA) /\ blk_addr sblk + 16 = nthN slot (pws c) 0
                     /\ nthN slot (pws c) 0 + 112 <= blk_addr sblk + blk_size sblk /\ blk_addr sblk mod 16 = 0).
  Proof using LR_SLOT_INF LR_ZSTRM.
    intros F d st m c LA LBL slot z ist hn HP LRX SLT NTH.
    assert (HPS : h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist)) by (rewrite NTH; reflexivity).
    destruct (LR_SLOT_INF m d (pws c) LA LBL slot z ist LRX SLT HPS (ex_intro _ st (ex_intro _ (ac_lb F) HP))) as (HA & SREP & _).
    destruct (LR_ZSTRM m d (pws c) LA LBL slot (ZO_inf z ist) LRX SLT HPS ltac:(right; exists z, ist; reflexivity))
      as (p & A & t & INs & PV1 & PV2).
    assert (INsL : In (p, A, t) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INs).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsL) as (SB1 & SB2 & SB3 & SB4 & SB5).
    cbn [blk_addr blk_size fst snd] in SB1, SB2, SB3, SB4, SB5.
    split; [exists HA; exact SREP|]. split.
    - intros a (b0 & blk0 & Hb0 & Hblk0 & R0).
      assert (IN0 : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Hblk0).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & R3 & R4 & R5). clear -R0 R1 R3 R4 R5. lia.
    - exists (p, A, t). split; [exact INs|]. cbn [blk_addr blk_size fst snd]. clear -PV1 PV2 SB2. lia.
  Qed.

   
  Lemma inf_slot_whaveSU : forall m (d : DS) ps LA LBL slot z ist hn,
    librep m d ps LA LBL ->
    nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} -> is_whave ist <= 32768.
  Proof using LR_ZTINV.
    intros m d ps LA LBL slot z ist hn LRX NTH.
    pose proof (LR_ZTINV m d ps LA LBL LRX) as ZTI. unfold ZtInvU.ztinv in ZTI.
    destruct ZTI as (_ & _ & _ & _ & _ & _ & _ & _ & ICAR & _).
    assert (HPS : h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist)) by (rewrite NTH; reflexivity).
    assert (Hi : (N.to_nat slot < length (d_h d))%nat).
    { destruct (Nat.lt_ge_cases (N.to_nat slot) (length (d_h d))) as [Hi|Hi]; [exact Hi|].
      rewrite KitFacts.nthN_nth, nth_oob in HPS by exact Hi. discriminate HPS. }
    assert (INE : In (nthN slot (d_h d) h_empty) (d_h d)) by (rewrite KitFacts.nthN_nth; apply nth_In; exact Hi).
    destruct (ICAR _ z ist INE HPS) as (CAR & _ & _).
    pose proof (InflateCarrier.car_whave _ CAR) as W. lia.
  Qed.

   
  Lemma presSU_igd : forall F st LA LBL m m' W S sp pdl,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F -> munch W m m' -> wmono psegsUS m m' ->
    ac_lo F <= sp -> sp <= pdl -> sp <= ac_sp F - SU_DS_FRAME ->
    Forall (fun iv : Z * Z => (ac_lo F <= fst iv /\ snd iv <= sp) \/ (pdl <= fst iv /\ snd iv <= pdl + 4) \/ In iv S) W ->
    scr_ivs LA S -> presSU F (fun a => pdl <= a < pdl + 4) m m'.
  Proof using.
    intros F st LA LBL m m' W S sp pdl HP AOK MU WM SLO SPL SPD FW SI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in *.
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, (x < ac_lo F \/ (sp <= x /\ ~ (pdl <= x < pdl + 4))) -> (forall iv, In iv S -> ~ (fst iv <= x < snd iv)) -> outside W x).
    { intros x H1 H4. clear MU. induction W as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. destruct F1 as [F1|[F1|F1]]; try lia. pose proof (H4 _ F1). cbn in *. lia. }
    unfold pclientSU, plib_wSU in *. try unfold GLOBALS_TOP in *. try unfold PRELRO_LO in *. try unfold PRELRO_HI in *.
    try unfold PLIB_W_LO in *. try unfold PLIB_W_HI in *. try unfold SU_DS_FRAME in *. cbv beta in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply OUT; [lia|]. intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply OUT; [lia|]. intros iv Hiv.
      destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); lia.
    - apply OUT; [lia|]. intros iv Hiv. destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). lia.
  Qed.

   
  Theorem inflateGetDictionary_siteOSU_proof : inflateGetDictionary_siteOSU_stmt librep hp.
  Proof using LR_FRAME LR_SLOT_INF LR_VM LR_ZSTRM LR_ZTINV ZI.
    unfold inflateGetDictionary_siteOSU_stmt.
    intros F d st m c slot z ist hnv sdict sp pdl frame jl
      x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
      AOK MIc SLT NTH SDC SDR FRC FRB SP16 SPD SPLO DLW PDLF PDL4 PDLT PDLA X1E FRM.
    pose proof MIc as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LRX & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                       & SYS & SB & MEMI & ST & AUX & GZB).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME, IGD_DEPTH_SU in *.
    assert (FRS : 0 <= Z.of_nat (cells_size frame)) by lia.
    assert (SPU : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; lia).
    assert (WH32 : is_whave ist <= 32768) by exact (inf_slot_whaveSU m d (pws c) LA LBL slot z ist hnv LRX NTH).
     
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_; _] _) SCC) as [_ SCC34]. cbn [cells_size csize Nat.add] in SCC34.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC34) as [SD24 _]. cbn [cells_size csize Nat.add] in SD24.
    replace (PDSL_STATICS + 8 + Z.of_nat 16) with (PDSL_STATICS + 24) in SD24 by lia.
    clear SCC34.
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN3L) as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
    assert (A3E : sdict = A3 + 16).
    { pose proof (rw_cells_C8_eqIU17 _ _ _ _ SDC SD24) as EA3. apply (f_equal bv_unsigned) in EA3.
      rewrite !unsigned_lit in EA3 by (clear - SDR Z1 Z4 AH; lia). exact EA3. }
    subst sdict. clear SD24.
     
    destruct (inf_slot_lowSU F d st m c LA LBL slot z ist hnv HP LRX SLT NTH)
      as ((HA & SREP) & FPA & (sblk & INsblk & EPV1 & EPV2 & SBA)).
    set (pv := nthN slot (pws c) 0) in *.
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INsblk).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (QB1 & QB2 & QB3 & QB4 & QB5).
     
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
    unfold wz, SU_INFLATEGETDICTIONARY in *.
     
    eapply evt_cut.
    { pose proof (zi_getdict _ ZI) as IGD. unfold inflateGetDictionary_stmtU, U_INFLATEGETDICTIONARY in IGD.
      eapply (IGD st (ac_lb F ++ LA ++ LBL) (bmap (d_blocks d) LBL) HA m FR fc (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))))
        with (lo := ac_lo F) (ab := ac_ab F) (z := z) (ist := ist) (pv := pv) (dict := A3 + 16) (dlp := pdl) (junk := j3) (jl := jl).
      - unfold zi_pure_pre. rewrite SPU.
        split; [exact SREP|]. split; [exact HP|]. split; [exact ERR|]. split; [exact AUX|]. split; [exact MEMI|].
        split; [exact (proj1 (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)))|].
        split; [exact CE|]. split; [unfold ZI_STACK_U; clear - SPLO; lia|]. split; [clear - SPD AAB; lia|]. split; [exact AB47|].
        split; [exact SP16|]. split; [reflexivity|]. split; [exact X1E|]. split; [exact FRM|].
        split; [clear - EPV1 QB1; lia|]. split; [rewrite <- EPV1; clear - SBA; Z.div_mod_to_equations; lia|].
        split; [right; right; exists sblk; split; [exact INsblkL| change ZSTRM_SIZE' with 112; clear - EPV1 EPV2; lia]|].
        intros b0 blk Hb0 Hblk. apply in_or_app. right. apply in_or_app. right. eapply bmap_In. exact Hblk.
      - exact J3.
      - clear - Z1. lia.
      - clear - Z5. unfold RERRNO. lia.
      - clear - Z5. unfold RAUXV_CELL. lia.
      - clear - Z4 CE. lia.
      - exact DLW.
      - exact PDLA.
      - clear - PDL4 AAB. unfold SU_DS_SAVES_OFF in *. lia.
      - rewrite SPU. clear - PDLT FRS. lia.
      - right. clear - Z4 CE SPLO PDLT FRS. lia.
      - change ZSTRM_SIZE' with 112. clear - DSB EPV1 EPV2. lia.
      - right. change ZSTRM_SIZE' with 112. clear - QB4 EPV1 EPV2 CE SPLO PDLT FRS. lia.
      - intros a (b0 & blk0 & Hb0 & Hblk0 & R0) Ha.
        pose proof (bmap_In _ _ _ _ Hblk0) as IB.
        assert (IBL : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact IB).
        destruct (sf_blk _ _ _ SF3 (A3 + 16, A3 + 16 + 32768) blk0 (or_introl eq_refl) IBL (lbl_not_tail st (ac_lb F) LA LBL m blk0 HP IB)) as [X|X];
          cbn [fst snd] in X; clear - X R0 Ha; lia.
      - exact WH32. }
    cbv beta. intros ms5 PO5.
    destruct (InflateApi2.inflateGetDictionary_m ist) as [rcv dd] eqn:EGD.
    destruct PO5 as (u0 & u1 & u2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & u3 & u4 & u5 & u6 & fc5 & m5 & -> & FRM5 & RCR & DDB & DDL
                     & MU5 & WM5 & MEMI5 & ST5 & ERR5 & AUX5 & DICT5 & DLC5 & SREP5).
    apply evt_done.
    rewrite SPU in ST5, MU5.
    assert (DLR : 0 <= zlength dd <= 32768) by (clear - DDL; zlen17; lia).
    set (W5 := [(A3 + 16, A3 + 16 + 32768); (pdl, pdl + 4); (ac_lo F, sp)]) in MU5.
     
    assert (DICT5' : rw_cells psegsUS m5 (A3 + 16) [CB 32768 (to_bytes dd ++ skipn (length dd) j3)]) by (rewrite <- n32768IU17; exact DICT5).
    assert (DICTB5 : bytes_at psegsUS m5 (A3 + 16) (to_bytes dd)).
    { pose proof (rw_cells_bytes_at _ _ _ _ DICT5') as X. cbn [cells_bytes cbytes] in X. rewrite app_nil_r in X.
      apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [X _]. exact X. }
     
    assert (V5 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU5| exact WM5|].
      rewrite vcells_size; subst W5; unfold SU_V_OFF; try unfold VSIZE; cbn; clear - Z4 CE SPLO SPD PDLT PDL4 FRS; unfold SU_DS_SAVES_OFF in *; lia. }
     
    assert (ST5' : stk psegsUS m5 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [_ STH].
      destruct (stk_split psegsUS m sp pdl (ac_sp F) STH ltac:(unfold SU_DS_SAVES_OFF in *; lia)) as [STa STbc].
      destruct (stk_split psegsUS m pdl (pdl + 4) (ac_sp F) STbc ltac:(unfold SU_DS_SAVES_OFF in *; lia)) as [_ STc].
      pose proof (stk_of_rw_cells psegsUS m5 pdl _ DLC5) as STb. cbn [cells_size csize Nat.add] in STb.
      change (Z.of_nat 4) with 4 in STb.
      apply (stk_merge psegsUS m5 (ac_lo F) sp (ac_sp F)); [exact ST5| | lia].
      apply (stk_merge psegsUS m5 sp pdl (ac_sp F)); [| | unfold SU_DS_SAVES_OFF in *; lia].
      { eapply stk_transport_disjoint; [exact STa| exact MU5| exact WM5|]. subst W5. cbn [disjoint_from].
        clear - Z4 CE SPLO PDLT FRS. lia. }
      apply (stk_merge psegsUS m5 pdl (pdl + 4) (ac_sp F)); [exact STb| | unfold SU_DS_SAVES_OFF in *; lia].
      eapply stk_transport_disjoint; [exact STc| exact MU5| exact WM5|]. subst W5. cbn [disjoint_from].
      clear - Z4 CE SPLO PDLT FRS. lia. }
     
    assert (WA5 : warm W5 (ac_lo F) (ac_sp F + SU_V_OFF + 648) S).
    { subst W5. unfold SU_V_OFF. apply warm_cons_scr; [left; reflexivity|].
      apply warm_cons_stk; [lia| unfold SU_DS_SAVES_OFF in *; lia|]. apply warm_cons_stk; [lia| lia|]. apply warm_nil. }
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
    assert (J15 : rw_cells psegsUS m5 (A1 + 16) [CB 8192 j1]).
    { eapply rw_cells_transport; [exact J1| exact MU5| exact WM5|]. change (Z.of_nat (cells_size [CB 8192 j1])) with 8192.
      subst W5. cbn [disjoint_from]. clear - D13 B4 Z4 CE SPLO PDLT FRS. lia. }
    assert (J25 : rw_cells psegsUS m5 (A2 + 16) [CB 16384 j2]).
    { eapply rw_cells_transport; [exact J2| exact MU5| exact WM5|]. change (Z.of_nat (cells_size [CB 16384 j2])) with 16384.
      subst W5. cbn [disjoint_from]. clear - D23 G4 Z4 CE SPLO PDLT FRS. lia. }
    assert (SCC5 : rw_cells psegsUS m5 (PDSL_STATICS + 8)
                     [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]).
    { eapply rw_cells_transport; [exact SCC| exact MU5| exact WM5|]. subst W5. unfold PDSL_STATICS. cbn.
      clear - Z4 Z5 CE SPLO PDLT FRS AL. lia. }
    assert (SCR5 : scratch_ok m5 d LA).
    { split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, (to_bytes dd ++ skipn (length dd) j3).
      split; [exact ELA|]. split; [exact SCC5|]. split; [exact J15|]. split; [exact J25|]. exact DICT5'. }
     
    assert (SO5 : stdout_file m5 (ps_so st)).
    { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply rw_cells_transport; [exact F1| exact MU5| exact WM5|]. unfold file_cells. subst W5. cbn.
        clear - Z4 Z5 CE SPLO PDLT FRS AL. lia.
      - eapply rw_cells_transport; [exact F3| exact MU5| exact WM5|]. subst W5. cbn.
        clear - Z4 Z5 CE SPLO PDLT FRS AL. lia. }
    assert (MC5 : MemInvSUc librep hp F d st m5 c).
    { eapply (minvc_close_arm librep hp LR_FRAME LR_VM F d d st st m m5 W5 S c c LA LBL);
        [ exact V | exact REL | exact WF | exact CH | exact HP | exact BRK | exact LRX | exact AEF | exact PAY | exact CFG
        | exact IB1 | exact IB2 | exact IB3 | exact ERR | exact UP | exact UR | exact SYS | exact SB | exact AUX | exact GZB | exact AOK
        | exact MU5 | exact WM5 | exact WA5 | exact SI3 | exact MEMI5 | exact ST5' | exact SO5 | reflexivity
        | exact SCR5 | exact V5 | exact REL | exact WF | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ]. }
    assert (SD24m5 : rw_cells psegsUS m5 (PDSL_STATICS + 24) [C8 (Z_to_bv 64 (A3 + 16))]).
    { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SDC| exact MU5| exact WM5|].
      subst W5; cbn; clear - Z4 Z5 CE SPLO PDLT FRS AL; lia. }
    assert (FRC5 : rw_cells psegsUS m5 sp frame).
    { eapply rw_cells_transport; [exact FRC| exact MU5| exact WM5|]. subst W5. cbn [disjoint_from].
      clear - Z4 CE SPLO PDLT FRS. lia. }
    assert (PR5 : presSU F (fun a => pdl <= a < pdl + 4) m m5).
    { eapply (presSU_igd F st LA LBL m m5 W5 S sp pdl);
        [exact HP| exact AOK| exact MU5| exact WM5| clear - SPLO; lia| clear - PDLT FRS; lia| clear - SPD; unfold SU_DS_FRAME; lia| | exact SI3].
      subst W5. constructor; [right; right; left; reflexivity|]. constructor; [cbn; right; left; lia|].
      constructor; [cbn; left; lia| constructor]. }
     
    unfold igd_postOSU. rewrite EGD.
    exists u0, u1, u2, r1, r2, r3, r4, r5, r6, r7, u3, u4, u5, u6, fc5, m5.
    split; [reflexivity|]. split; [exact FRM5|]. split; [exact RCR|].
    split; [exact MC5|]. split; [exact DLC5|]. split; [exact DDL|]. split; [exact DDB|].
    split; [exact SD24m5|]. split; [exact DICTB5|]. split; [exact FRC5| exact PR5].
  Qed.
End IgdSiteProofSU.
