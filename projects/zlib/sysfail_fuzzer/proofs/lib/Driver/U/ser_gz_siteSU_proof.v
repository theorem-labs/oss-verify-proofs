(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS ZSerS GzqS GzqLeaf GzBoundS LibBlkMap GzBytesS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles SUSpFrame ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU RDriver_iface GzRepsC GzHandleSU GzqStmtSU GzRheapLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzStateP GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres PA_fr_lib PA_minv PA_minvT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ser_kindsSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ser_gz_raw_SU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).



Lemma gz_oom_at : forall m, mem_inv psegsUS m ->
  bytes_at psegsUS m AddrUS.a_gzerror_1 (GzStateP.zbytes (GzqS.gz_oom_bytes ++ [0])).
Proof.
  intros m MI. apply Mem.ro_bytes_at; [exact MI| lia| cbn; lia|].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

Lemma gz_empty_at : forall m, mem_inv psegsUS m ->
  bytes_at psegsUS m AddrUS.a_gzerror_2 (GzStateP.zbytes [0; 100; 101; 102; 95; 104]).
Proof.
  intros m MI. apply Mem.ro_bytes_at; [exact MI| lia| cbn; lia|].
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.

 
Lemma gzrep_gzerror_cellsU : forall gz_defrep gz_infrep m L p g,
  GzStateP.gzrep psegsUS gz_defrep gz_infrep m L p g -> 0 < p ->
  exists ma, GzStateP.msg_ok psegsUS m L g ma
    /\ (0 <= ma < 2 ^ 64 -> GzqLeaf.gzerror_cells psegsUS m p (GzStateS.gz_mode g) (GzStateS.gz_err g) ma).
Proof.
  intros gz_defrep gz_infrep m L p g HR P0.
  pose proof (GzqRepCellsP.gzrep_bounds psegsUS gz_defrep gz_infrep m L p g HR) as (B0 & B1 & Hr).
  destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  Hs & Hc & L1 & L2 & L3 & L4 & _ & (Hpb & Hpc & Hmsg & _) & _).
  exists ma. split; [exact Hmsg|]. intros MR.
  unfold GzStateS.gz_ranges, GzStateS.gz_s32, GzStateS.gz_s64 in Hr. unfold GzqLeaf.gzerror_cells, GzStateS.gz_s32.
  split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|]. split; [exact MR|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice psegsUS m p _ 4 1 Hc) as X; cbn in X; exact X|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice psegsUS m p _ 23 1 Hc) as X; cbn in X; exact X|].
  pose proof (GzqRepCellsP.rw_cells_slice psegsUS m p _ 25 1 Hc) as X; cbn in X; exact X.
Qed.

 
Lemma zbytes_nonul : forall s, Forall (fun c => 0 < c < 256) s -> ~ In (Z_to_bv 8 0) (GzStateP.zbytes s).
Proof.
  intros s F H. unfold GzStateP.zbytes in H. apply in_map_iff in H as (c & E & I).
  rewrite Forall_forall in F. specialize (F c I).
  apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E.
  change (2 ^ Z.of_N 8) with 256 in E. rewrite (Z.mod_small c 256) in E by lia. cbn in E. lia.
Qed.

Lemma zbytes_unsigned : forall s, Forall (fun c => 0 <= c < 256) s -> map bv_unsigned (GzStateP.zbytes s) = s.
Proof.
  induction s as [|c s IH]; intros F; [reflexivity|]. inversion F as [|? ? F1 F2]; subst.
  unfold GzStateP.zbytes in *. cbn [map]. rewrite (IH F2). f_equal.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. lia.
Qed.

Lemma gz_oom_ok : Forall (fun c => 0 < c < 256) GzqS.gz_oom_bytes.
Proof. unfold GzqS.gz_oom_bytes. repeat (constructor; [lia|]). constructor. Qed.

Section SiteFacts.
  Context {rc : runConstT}.

   
  Lemma gz_str_site : forall (st : PState) (LB : list block) (L : N -> option block) (m : mem) (p : Z) (g : GzStateS.gzst) (ma lo : Z),
    mem_inv psegsUS m -> RHEAP st LB m -> (forall b k, L b = Some k -> In k LB) ->
    GzStateP.msg_ok psegsUS m L g ma ->
    (forall b s, GzStateS.gz_msg g = GzStateS.GzMsg b s -> Forall (fun c => 0 < c < 256) s) ->
    GzqS.gz_valid g = true -> 0 < p -> ATOP <= lo ->
    0 <= ma < 2 ^ 64 /\
    exists (str slack : list byte),
      (let r := GzqLeaf.gzerror_ret AddrUS.a_gzerror_1 AddrUS.a_gzerror_2 p (GzStateS.gz_mode g) (GzStateS.gz_err g) ma in
       r <> 0 -> bytes_at psegsUS m r (str ++ Z_to_bv 8 0 :: slack) /\ ~ In (Z_to_bv 8 0) str
                 /\ ((- (r + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))
                 /\ r + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo)
      /\ ser_gz_raw_SU.gz_msgS p (GzStateS.gz_mode g) (GzStateS.gz_err g) ma str = GzqS.gz_msgstr g.
  Proof.
    intros st LB L m p g ma lo MI HP HL MSG BY VAL P0 CE.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. pose proof ATOP_al16 as A16.
    assert (GM : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g) = true) by exact VAL.
    assert (ZM : ZIface.Z_MEM_ERROR = -4) by reflexivity.
    assert (P0' : (p =? 0) = false) by (apply Z.eqb_neq; lia).
    unfold GzStateP.msg_ok in MSG. cbv zeta.
    unfold GzqLeaf.gzerror_ret, ser_gz_raw_SU.gz_msgS, GzqLeaf.gzerror_ret, GzqS.gz_msgstr.
    rewrite P0', GM, VAL, ZM. cbn [negb].
    destruct (GzStateS.gz_msg g) as [|b s] eqn:EM.
    -  
      subst ma. split; [lia|].
      destruct (GzStateS.gz_err g =? -4) eqn:EE.
      +  
        exists (GzStateP.zbytes GzqS.gz_oom_bytes), []. split.
        * intros _. split; [| split; [| split]].
          -- pose proof (gz_oom_at m MI) as X. unfold GzStateP.zbytes in X |- *. rewrite map_app in X. exact X.
          -- apply zbytes_nonul. exact gz_oom_ok.
          -- vm_compute. intros H; discriminate H.
          -- unfold GzStateP.zbytes. rewrite length_map. cbn [length GzqS.gz_oom_bytes Z.of_nat]. lia.
        * change (AddrUS.a_gzerror_1 =? 0) with false. cbv iota.
          rewrite zbytes_unsigned; [reflexivity|]. eapply Forall_impl; [| exact gz_oom_ok]. cbn. intros c Hc. lia.
      +  
        exists [], (GzStateP.zbytes [100; 101; 102; 95; 104]). split.
        * intros _. split; [| split; [| split]].
          -- exact (gz_empty_at m MI).
          -- intros [].
          -- vm_compute. intros H; discriminate H.
          -- cbn [length GzStateP.zbytes map Z.of_nat Z.eqb]. lia.
        * change (AddrUS.a_gzerror_2 =? 0) with false. reflexivity.
    -  
      destruct MSG as (NE & (k & Lk & Ak & Sk) & RW).
      pose proof (HL b k Lk) as INK.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INK) as (R1 & R2 & R3 & R4 & R5).
      assert (EE : (GzStateS.gz_err g =? -4) = false) by (apply Z.eqb_neq; rewrite <- ZM; exact NE).
      rewrite EE. assert (M0 : (ma =? 0) = false) by (apply Z.eqb_neq; lia). rewrite M0.
      split; [lia|].
      pose proof (BY b s eq_refl) as BYs.
      destruct RW as [[WFc Bc] _]. cbn in Bc.
      rewrite app_nil_r in Bc. unfold GzStateP.zbytes in Bc. rewrite map_app in Bc. cbn [map] in Bc.
      assert (LZ : length (GzStateP.zbytes s) = length s) by (unfold GzStateP.zbytes; apply length_map).
      pose proof (GzRheapLawsU.gz_rheap_slack_U st LB m k ma (GzStateP.zbytes s) HP INK Bc ltac:(lia) ltac:(rewrite LZ; lia)) as SK.
      unfold GzLocaleP.STRSLACK_OK in SK. destruct SK as (slack0 & BSL & SL).
      set (nsl := (- (ma + Z.of_nat (length (GzStateP.zbytes s)) + 1)) mod 8) in *.
      assert (NB : 0 <= nsl < 8) by (subst nsl; apply Z.mod_pos_bound; lia).
      assert (FL : length (firstn (Z.to_nat nsl) slack0) = Z.to_nat nsl) by (apply firstn_length_le; lia).
      exists (GzStateP.zbytes s), (firstn (Z.to_nat nsl) slack0). split.
      + intros _. split; [| split; [| split]].
        * replace (GzStateP.zbytes s ++ Z_to_bv 8 0 :: slack0)
            with ((GzStateP.zbytes s ++ Z_to_bv 8 0 :: firstn (Z.to_nat nsl) slack0) ++ skipn (Z.to_nat nsl) slack0) in BSL
            by (rewrite <- app_assoc; cbn [app]; rewrite firstn_skipn; reflexivity).
          apply Mem.bytes_at_app in BSL as [X _]. exact X.
        * apply zbytes_nonul. exact BYs.
        * rewrite FL, Z2Nat.id by lia. lia.
        * rewrite FL, Z2Nat.id by lia. subst nsl. rewrite LZ in *. clear - Ak Sk R4 A16 CE. Z.div_mod_to_equations. lia.
      + rewrite M0. rewrite zbytes_unsigned; [reflexivity|]. eapply Forall_impl; [| exact BYs]. cbn. intros c Hc. lia.
  Qed.
End SiteFacts.

 
Lemma gz_s64_id : forall x, - 2 ^ 63 <= x < 2 ^ 63 -> SysState.s64 x = x.
Proof.
  intros x R. unfold SysState.s64, SysState.m64. change (2 ^ 63) with 9223372036854775808 in *. change (2 ^ 64) with 18446744073709551616.
  destruct (Z.ltb_spec (x mod 18446744073709551616) 9223372036854775808); Z.div_mod_to_equations; lia.
Qed.

 
Lemma gzrep_msg_bytesU : forall segs dr ir m L p g, GzStateP.gzrep segs dr ir m L p g ->
  forall b s, GzStateS.gz_msg g = GzStateS.GzMsg b s -> Forall (fun c => 0 < c < 256) s.
Proof.
  intros segs dr ir m L p g HR b s E.
  destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  _ & _ & _ & _ & _ & _ & HRG & _).
  pose proof (GzBytesS.gz_bytes_ok_msg g (GzBytesS.gz_ranges_bytes g HRG)) as X.
  unfold GzBytesS.msg_bytes_ok in X. rewrite E in X. exact X.
Qed.

Lemma gzrep_posboundU : forall segs dr ir m L p g, GzStateP.gzrep segs dr ir m L p g -> GzStateS.gz_posbound g.
Proof.
  intros segs dr ir m L p g HR.
  destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  _ & _ & _ & _ & _ & _ & HRG & _).
  unfold GzStateS.gz_ranges in HRG. tauto.
Qed.

Section SerGzSU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis GZEOF : GzqStmtSU.gzeof_stmtSU.
  Hypothesis GZTELL : GzqStmtSU.gztell_stmtSU.
  Hypothesis GZERR : GzqStmtSU.gzerror_stmtSU.

  Theorem ser_gz_siteSU_gen : ser_gz_stmtSU ZSerS.ser_gzS librep hp.
  Proof using LR_FRAME_S LR_VM LR_KINDS GZEOF GZTELL GZERR.
    unfold ser_gz_stmtSU, ser_stmtSU.
    intros F d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m
           AOK MC DI S0 Hi NTH SF -> -> -> RA -> -> -> -> FRM.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZB).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME in AAB, ALO.
    assert (RAE : bv_unsigned ra mod 2 = 0) by (destruct RA as [-> | ->]; reflexivity).
     
    assert (OG : exists g, o = ZO_gz g) by (destruct o; cbn in SF; try discriminate SF; eexists; reflexivity).
    destruct OG as [g ->].
    assert (SE : stream = ZSerS.ser_gzS (d_t d) n g) by (cbn in SF; injection SF as <-; reflexivity).
    subst stream.
     
    assert (HPS : h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite NTH; reflexivity).
    destruct (LR_KINDS m d (pws c) LA LBL LR) as (_ & KG & _).
    destruct (KG i g Hi HPS) as [GR _].
    set (p := nthN i (pws c) 0) in *.
    set (L := LibBlkMap.bmap (d_blocks d) LBL) in *.
    assert (HL : forall b k, L b = Some k -> In k (ac_lb F ++ LA ++ LBL))
      by (intros b k E; apply in_or_app; right; apply in_or_app; right; eapply LibBlkMap.bmap_In; exact E).
    pose proof GR as (pa & ma0 & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      HS & _ & _ & _ & _ & _ & HRG & _ & _ & HMODE & _).
    destruct HS as (k & Lk & Ak & Sk).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (HL _ _ Lk)) as (R1 & R2 & R3 & R4 & R5).
    assert (P0 : 0 < p) by lia.
    assert (GP : GzHandleSU.gz_ptrU p) by (unfold GzHandleSU.gz_ptrU; split; [lia| rewrite <- Ak; Z.div_mod_to_equations; lia]).
    assert (VAL : GzqS.gz_valid g = true) by (unfold GzqS.gz_valid; destruct HMODE as [-> | ->]; reflexivity).
    pose proof (GzqRepCellsP.gzrep_gztell_cells psegsUS _ _ m L p g GR P0) as TC.
    destruct (gzrep_gzerror_cellsU _ _ m L p g GR P0) as (ma & MSG & ECf).
    destruct (gz_str_site s (ac_lb F ++ LA ++ LBL) L m p g ma (ac_lo F) MEMI HP HL MSG (gzrep_msg_bytesU _ _ _ m L p g GR) VAL P0 ltac:(lia))
      as (MR & str & slack & STRP & MSGEQ).
    pose proof (ECf MR) as EC.
    pose proof (gzrep_posboundU _ _ _ m L p g GR) as ((SK0 & PH0) & PB). unfold GzStateS.GZ_OFF_MAX in PB.
    unfold GzStateS.gz_ranges, GzStateS.gz_u32 in HRG. destruct HRG as (HV & _).
     
    assert (P0' : (p =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (E1 : GzqLeaf.gzeof_val p (GzStateS.gz_mode g) (GzStateS.gz_past g) = GzqS.gzeof_m g)
      by (unfold GzqLeaf.gzeof_val, GzqS.gzeof_m; rewrite P0'; reflexivity).
    assert (E2 : GzqLeaf.gztell_val p (GzStateS.gz_mode g) (GzStateS.gz_past g) (GzStateS.gz_pos g) (GzStateS.gz_skip g) = GzqS.gztell_m g).
    { unfold GzqLeaf.gztell_val, GzqS.gztell_m. rewrite P0'.
      change (GzqLeaf.gz_mode_ok (GzStateS.gz_mode g)) with (GzqS.gz_valid g). rewrite VAL. cbn [negb].
      rewrite gz_s64_id; [reflexivity|]. unfold GzBoundS.GZ_OFF_MAX in PB.
      destruct (GzStateS.gz_past g =? 0); lia. }
    assert (E3 : ser_gz_raw_SU.gz_errS (GzStateS.gz_mode g) (GzStateS.gz_err g) = GzqS.gz_errnum g) by reflexivity.
    epose proof (ser_gz_raw_SU.dsl_ser_gz_specSU GZEOF GZTELL GZERR (ac_sp F) (ac_lo F) (ac_sp F + SU_S_OFF) n p
                   (GzStateS.gz_mode g) (GzStateS.gz_past g) (GzStateS.gz_pos g) (GzStateS.gz_skip g) (GzStateS.gz_err g) ma []
                   str slack m FR fc) as SPEC.
    unfold wz in *. unfold PS_cells0SU in S0. unfold K_GZ.
    eapply evt_mono.
    { eapply SPEC;
        [ exact MEMI | exact ST | clear - ALO; lia | exact A16 | exact RAE
        | clear - A16; unfold SU_S_OFF; Z.div_mod_to_equations; lia | clear - CE ALO AL; unfold SU_S_OFF; lia
        | clear - AAB AB47; unfold SU_S_OFF; lia | clear; unfold SU_S_OFF; lia
        | exact S0 | exact TC | exact EC | exact GP
        | unfold GzBoundS.GZ_OFF_MAX in *; lia | lia | lia | exact STRP ]. }
    intros ms' PO.
    destruct PO as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & m' & -> & MU & WM & MI' & ST' & SC').
    rewrite E1, E2, E3, MSGEQ in SC'. cbn [app] in SC'.
    set (W := [(ac_sp F - 112, ac_sp F); (ac_sp F + SU_S_OFF, ac_sp F + SU_S_OFF + 20)]) in *.
    assert (WB : wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648)) by (subst W; unfold SU_S_OFF, SU_V_OFF; repeat constructor; cbn; lia).
    assert (MUT : munch (TSYS_IV :: W) m m').
    { eapply munch_weaken; [| exact MU]. unfold sub_fp. intros x H. cbn [outside] in H. exact (proj2 H). }
    assert (SYS' : TrampSysStmtSU.sys_cells m' (DslZlibS.zt_sys (d_t d))).
    { eapply (sys_cells_frame_arm W (ac_lo F) (ac_sp F + SU_V_OFF + 648) [] s (ac_lb F) LA LBL m m').
      all: first [exact MU| exact WM| exact (warm_of_wbelow _ _ _ _ WB)| exact HP| exact CE| exact SYS| solve [intros iv []]]. }
    assert (V' : VAT psegsUS m' (ac_sp F + SU_V_OFF) c).
    { assert (WBV : wbelow W (ac_lo F) (ac_sp F + SU_V_OFF)) by (subst W; unfold SU_S_OFF, SU_V_OFF; repeat constructor; cbn; lia).
      unfold VAT in *. eapply rw_cells_transport; [exact V| exact MUT| exact WM|].
      eapply disjT_tsys; [exact WBV| right; lia| right; unfold TrampSysStmt.SYS_END, SU_V_OFF; lia]. }
    assert (MC' : MemInvSUc librep hp F d s m' c).
    { eapply (minvc_step_tsys librep hp LR_FRAME_S LR_VM F d d s m m' W c c); try reflexivity;
        first [exact AOK| exact MC| exact MUT| exact WM| exact WB| exact MI'| exact ST'| exact SYS'| exact V'| exact REL| exact WF]. }
    unfold ser_postSU. exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|]. split; [exists c; exact MC'|].
    split; [unfold PS_cellsNSU, wz; cbv zeta; exact SC'|].
    

    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn [outside].
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; unfold winVSU, winTRSU in *.
    - refine (conj _ (conj _ I)); unfold SU_S_OFF in *; lia.
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4' & R5').
      refine (conj _ (conj _ I)); unfold SU_S_OFF; lia.
    - unfold GLOBALS_TOP in HC. refine (conj _ (conj _ I)); unfold SU_S_OFF; lia.
  Qed.
End SerGzSU.
