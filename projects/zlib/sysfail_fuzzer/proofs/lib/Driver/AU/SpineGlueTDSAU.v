(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DispatchSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require TeardownBodiesAU.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ExitKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require UnregAS EkitPresAS AFpZoneSAU ASpPresSAU KillKeepSA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_S08_TD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Record tkeepSA (k : Z) (d0 d : DS) : Prop := mkTkeepSA {
  tkA_alloc_n : d_alloc_n d0 <= d_alloc_n d <= d_alloc_n d0 + k;  tkA_arena : d_arena d = d_arena d0;
  tkA_prog : d_prog d = d_prog d0;  tkA_cfg : d_cfg d = d_cfg d0;  tkA_repeats : d_repeats d = d_repeats d0;
  tkA_terse : d_terse d = d_terse d0;  tkA_step_max : d_step_max d = d_step_max d0;  tkA_sched32 : d_sched32 d = d_sched32 d0 }.
Lemma tkeepSA_refl : forall k d, 0 <= k -> tkeepSA k d d.
Proof. intros k d Hk; constructor; reflexivity || lia. Qed.
Lemma tkeepSA_trans : forall k1 k2 d0 d1 d2, tkeepSA k1 d0 d1 -> tkeepSA k2 d1 d2 -> tkeepSA (k1 + k2) d0 d2.
Proof. intros k1 k2 d0 d1 d2 [A1 A2 A3 A4 A5 A6 A7 A8] [B1 B2 B3 B4 B5 B6 B7 B8]; constructor; congruence || lia. Qed.
Lemma tkeepSA_mono : forall k k' d0 d, tkeepSA k d0 d -> k <= k' -> tkeepSA k' d0 d.
Proof. intros k k' d0 d [A1 A2 A3 A4 A5 A6 A7 A8] H; constructor; assumption || lia. Qed.
Lemma tkeepSA_dconst : forall k K d0 d, tkeepSA k d0 d -> dconstSAU K d0 -> dconstSAU K d.
Proof.
  intros k K d0 d [A1 A2 A3 A4 A5 A6 A7 A8] (P1 & P2 & P3 & P4 & P5). unfold dconstSAU.
  rewrite A3, A4, A5, A6, A7. tauto.
Qed.

 
Lemma hclear_rel_tkeepSA : forall i (d d' : DS), SpinePureSA.hclear_rel i d d' ->
  tkeepSA GZCLOSE_TICKS_S d d' /\ length (d_h d') = length (d_h d)
  /\ nthN i (d_h d') h_empty = h_empty /\ (forall j, j <> i -> nthN j (d_h d') h_empty = nthN j (d_h d) h_empty).
Proof.
  intros i d d' HR. pose proof (SpinePureSA.hclear_rel_slots i d d' HR) as (S1 & S2 & S3).
  split; [| auto]. unfold GZCLOSE_TICKS_S.
  destruct HR as [[_ ->]|[_ [[E _]|[E _ T]]]].
  - apply tkeepSA_refl. lia.
  - rewrite E. destruct d; constructor; cbn; reflexivity || lia.
  - unfold GZCLOSE_TICKS_S in T. assert (HA : d_alloc_n (hclr i d) = d_alloc_n d) by (destruct d; reflexivity).
    rewrite HA in T. rewrite E. destruct d; constructor; cbn in *; reflexivity || lia.
Qed.
Lemma td1_rel_tkeepSA : forall k i (d d' : DS), SpinePureSA.td1_rel k i d d' ->
  tkeepSA GZCLOSE_TICKS_S d d' /\ length (d_h d') = length (d_h d).
Proof.
  intros k i d d' HR. unfold SpinePureSA.td1_rel in HR. destruct (h_kind (nthN i (d_h d) h_empty) =? k).
  - pose proof (hclear_rel_tkeepSA i d d' HR) as (A & B & _). auto.
  - subst d'. split; [apply tkeepSA_refl; unfold GZCLOSE_TICKS_S; lia| reflexivity].
Qed.

Section TeardownGlueSA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable kit : mem -> Prop.
  #[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  #[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
  #[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).
  #[local] Abbreviation MINV := (MemInvA librep hp AI).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFSAU F SPE)).
  #[local] Abbreviation KILL :=
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS PStateA aptrA zkill_def zkill_inf zkill_gz).
  #[local] Abbreviation TD1BODY k := (fun i : N => bindD (handle_at i) (fun e => if h_kind e =? k then dsl_hclear KILL i else ret tt)).
  #[local] Abbreviation GZT := GZCLOSE_TICKS_S.


   
  Hypothesis FTDh  : SAU_S08_TD.frag_TD_head_stmtSAU.
  Hypothesis FTDoh : SAU_S08_TD.frag_TD_ohead_stmtSAU.
  Hypothesis FTDit : SAU_S08_TD.frag_TD_itail_stmtSAU.
  Hypothesis FTDot : SAU_S08_TD.frag_TD_otail_stmtSAU.
  Hypothesis FTD2t : SAU_S08_TD.frag_TD2_tail_stmtSAU.
  Hypothesis FTD1  : TeardownBodiesAU.frag_TD1_body_stmtSAU RESV zkill_def zkill_inf zkill_gz librep hp AI kit.
  Hypothesis FTD2  : TeardownBodiesAU.frag_TD2_body_stmtSAU RESV zkill_def zkill_inf zkill_gz librep hp AI kit.
  Hypothesis keep : DispatchSAU.EXIT_KIT_KEEP_lawA AI kit.

   
  #[local] Ltac kit_at HM HP EK0 :=
    let c := fresh "c" in let LA := fresh "LA" in let LBL := fresh "LBL" in let ev := fresh "ev" in let HC := fresh "HC" in
    pose proof HM as (c & LA & LBL & ev & HC); do 23 (destruct HC as [_ HC]);
    exact (keep _ _ _ _ EK0 HP (proj1 HC)).

   
  Definition at_tdSA (F : actxA) (K : spconstSAU) (SPE : Z) (sv : svregsSAU) (af : bool) (rep : Z) (m0 : mem)
      (RNG : footprint) (d : DS) (st : PStateA) (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem)
           (s : trslotsSAU),
      ms = MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) FR (wz SAU_TD_HEAD) fc None m
              (seg_rom psegsAUS)
      /\ frm0 fc /\ fpA F RNG /\ MINV F RNG d st m /\ sprivSAU F SPE  s sv m /\ slots_invSAU F K s /\ flags_slotsSAU s af
      /\ ta_rep s = rep /\ PRES F SPE m0 m /\ dinv d /\ dconstSAU K d.

  

  Lemma td1_loopSA : forall cnt F K SPE  sv (rep : Z) m0 RNG (k i : Z) acc d st
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) FR fc m s,
    spctx_okSAU F K SPE -> (1 <= cnt)%nat -> Z.of_nat cnt + i = 16 -> 0 <= i -> 1 <= k <= 64 ->
    frm0 fc -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE  s sv m -> PRES F SPE m0 m -> dinv d -> dconstSAU K d ->
    kit m0 -> d_alloc_n d + Z.of_nat cnt * GZT < 2^31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    implMDA RNG (mrep_aux cnt (Z.to_N i) (TD1BODY k) acc d) st
      (fun r st' RNG' ms' => fpk (ac_L F) RNG RNG'
         /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = MS (lregsSAU F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz 16) (wz k) (wz (V_A F + 192 + 24 * 16))
                             y28 y29 y30 y31)
                    FR' (wz SAU_TD_OTAIL) fc' None m' (seg_rom psegsAUS)
           /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivSAU F SPE  s sv m' /\ PRES F SPE m0 m' /\ dinv (snd r)
           /\ tkeepSA (Z.of_nat cnt * GZT) d (snd r))
      (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) (wz k) (wz (V_A F + 192 + 24 * i)) x28 x29 x30 x31)
          FR (wz SAU_TD_ISTEP) fc None m (seg_rom psegsAUS)).
  Proof using keep FTD1 FTDit.
    induction cnt as [|cnt IH]; intros F K SPE  sv rep m0 RNG k i acc d st x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
      FR fc m s HC Hcnt Hsum Hi Hk Hfc HFP HM HS HP Hd HK EK0 HB ARESV; [lia|].
    pose proof (proj1 HC) as AOK.
    pose proof AOK as (_ & _ & _ & _ & A5 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A16 & A17 & _ & _ & _).
    cbn [mrep_aux]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKeepSA.implMDA_bindDS.
    - eapply (FTD1 F K SPE RNG d st m  s sv k i); try eassumption; try lia.
      + kit_at HM HP EK0.
      + unfold GzCloseM.GZCLOSE_TICKS_S, GZCLOSE_TICKS_S in *. lia.
    - intros e d1 st1 RNG1 ms1 (FK1 & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & FR'
                                & fc' & m' & -> & Hfc' & HM1 & HS1 & HP1 & Hd1 & TR1 & _ & _).
      cbn [fst snd] in *.
      pose proof (td1_rel_tkeepSA _ _ _ _ TR1) as [TK1 L1].
      pose proof (tkA_alloc_n _ _ _ TK1) as TA1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minv AI librep hp F RNG RNG1 RNG1 d1 st1 m'
                    AOK HM1 FK1 HFP) as HFP1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans AI F (winFSAU F SPE) m0 m m' HP HP1) as HP01.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono;
        [apply (FTDit F SPE RNG1 k i m' y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 FR' fc');
         unfold SAU_V_SIZE in *; lia|].
      intros ms2 ->.
      replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia.
      destruct cnt as [|cnt'].
      +  
        replace (i + 1 <? 16) with false by (symmetry; apply Z.ltb_ge; lia). cbn [mrep_aux].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKeepSA.implMDA_retDS.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbn [fst snd].
        replace (i + 1) with 16 by lia.
        split; [exact FK1|].
        eexists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m'.
        split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM1|]. split; [exact HS1|].
        split; [exact HP01|]. split; [exact Hd1|].
        eapply tkeepSA_mono; [exact TK1| lia].
      + replace (i + 1 <? 16) with true by (symmetry; apply Z.ltb_lt; lia).
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;
          [eapply (IH F K SPE  sv rep m0 RNG1 k (i + 1)); try eassumption; try lia|].
        { eapply tkeepSA_dconst; [exact TK1| exact HK]. }
        intros [l d2] st2 RNG2 ms3 (FK2 & z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31
                                     & FR2 & fc2 & m2 & -> & Hfc2 & HM2 & HS2 & HP2 & Hd2 & TK2).
        cbn [fst snd] in *.
        split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK1 FK2)|].
        eexists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z28, z29, z30, z31, FR2, fc2, m2.
        repeat (split; [first [reflexivity| eassumption]|]).
        eapply tkeepSA_mono; [eapply tkeepSA_trans; [exact TK1| exact TK2]| unfold GZCLOSE_TICKS_S; lia].
  Qed.

   
  Lemma td_desc_loopSA : forall k F K SPE  sv (rep : Z) m0 RNG d st
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) FR fc m s,
    spctx_okSAU F K SPE -> (1 <= k <= 64)%nat ->
    frm0 fc -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE  s sv m -> PRES F SPE m0 m -> dinv d -> dconstSAU K d ->
    kit m0 -> d_alloc_n d + Z.of_nat k * (16 * GZT) < 2^31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    implMDA RNG (clear_kinds_descD TGT k d) st
      (fun r st' RNG' ms' => fpk (ac_L F) RNG RNG'
         /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y24 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = MS (lregsSAU F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz 0) y22 y24 y28 y29 y30 y31)
                    FR' (wz SAU_TD2_STEP) fc' None m' (seg_rom psegsAUS)
           /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivSAU F SPE  s sv m' /\ PRES F SPE m0 m' /\ dinv (snd r)
           /\ tkeepSA (Z.of_nat k * (16 * GZT)) d (snd r))
      (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz 0) (wz (Z.of_nat k)) (wz (V_A F + 192)) x28 x29 x30 x31)
          FR (wz SAU_TD_ISTEP) fc None m (seg_rom psegsAUS)).
  Proof using keep FTD1 FTDit FTDoh FTDot.
    induction k as [|k IH]; intros F K SPE  sv rep m0 RNG d st x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31
      FR fc m s HC Hk Hfc HFP HM HS HP Hd HK EK0 HB ARESV; [lia|].
    pose proof (proj1 HC) as AOK.
    cbn [clear_kinds_descD].
    set (PI := fun (d1 : DS) st' RNG' ms' => fpk (ac_L F) RNG RNG'
           /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = MS (lregsSAU F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz 16) (wz (Z.of_nat (S k)))
                             (wz (V_A F + 192 + 24 * 16)) y28 y29 y30 y31)
                    FR' (wz SAU_TD_OTAIL) fc' None m' (seg_rom psegsAUS)
           /\ frm0 fc' /\ MINV F RNG' d1 st' m' /\ sprivSAU F SPE  s sv m' /\ PRES F SPE m0 m' /\ dinv d1
           /\ tkeepSA (16 * GZT) d d1).
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKeepSA.implMDA_bindDS RNG _ _ d st
              (fun r st' RNG' ms' => PI (snd r) st' RNG' ms')).
    -  
      unfold clear_kindD.
      cbn [dtD_limits dtD_kill OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e].
      unfold mrep.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKeepSA.implMDA_bindDS RNG _ _ d st
                (fun r st' RNG' ms' => PI (snd r) st' RNG' ms')).
      + replace (V_A F + 192) with (V_A F + 192 + 24 * 0) by lia. change 0%N with (Z.to_N 0). subst PI.
        exact (td1_loopSA (N.to_nat (DSL_HANDLES Lz)) F K SPE  sv rep m0 RNG (Z.of_nat (S k)) 0 [] d st
                 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 FR fc m s
                 HC ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia) Hfc HFP HM HS HP Hd HK
                 EK0 ltac:(cbn; unfold GZCLOSE_TICKS_S in HB |- *; lia) ARESV).
      + intros l d1 st1 RNG1 ms1 H1. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKeepSA.implMDA_retDS.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. exact H1.
    - subst PI. intros [] d1 st1 RNG1 ms1 (FK1 & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30
                                            & y31 & FR' & fc' & m' & -> & Hfc' & HM1 & HS1 & HP1 & Hd1 & TK1).
      cbn [fst snd] in *.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minv AI librep hp F RNG RNG1 RNG1 d1 st1 m'
                    AOK HM1 FK1 HFP) as HFP1.
      pose proof (tkA_alloc_n _ _ _ TK1) as TA1.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono; [apply (FTDot F SPE RNG1 (Z.of_nat (S k))); lia|].
      intros ms2 ->.
      destruct k as [|k'].
      +  
        cbn [clear_kinds_descD]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKeepSA.implMDA_retDS.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
        cbn [fst snd Z.of_nat Pos.of_succ_nat Z.ltb Z.compare Pos.compare].
        split; [exact FK1|].
        eexists y1, y5, y6, y7, (wz (1 - 1)), y11, y12, y13, y14, y15, y16, y17, (wz 1), (wz (V_A F + 192 + 24 * 16)), y28, y29, y30, y31,
          FR', fc', m'.
        repeat (split; [first [reflexivity| eassumption]|]). eapply tkeepSA_mono; [exact TK1| lia].
      + replace (1 <? Z.of_nat (S (S k'))) with true by (symmetry; apply Z.ltb_lt; lia).
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono; [apply (FTDoh F SPE RNG1 (Z.of_nat (S (S k')) - 1))|].
        intros ms3 ->.
        replace (Z.of_nat (S (S k')) - 1) with (Z.of_nat (S k')) by lia.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;
          [eapply (IH F K SPE  sv rep m0 RNG1 d1 st1); try eassumption;
           first [lia| (eapply tkeepSA_dconst; [exact TK1| exact HK])| (unfold GZCLOSE_TICKS_S in HB, TA1 |- *; lia)]|].
        intros [u d2] st2 RNG2 ms4 (FK2 & z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z22 & z24 & z28 & z29 & z30
                                    & z31 & FR2 & fc2 & m2 & -> & Hfc2 & HM2 & HS2 & HP2 & Hd2 & TK2).
        cbn [fst snd] in *.
        split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK1 FK2)|].
        eexists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z22, z24, z28, z29, z30, z31, FR2, fc2, m2.
        repeat (split; [first [reflexivity| eassumption]|]).
        eapply tkeepSA_mono; [eapply tkeepSA_trans; [exact TK1| exact TK2]| unfold GZCLOSE_TICKS_S; lia].
  Qed.

   
  Lemma td2_loopSA : forall cnt F K SPE  sv (rep : Z) m0 RNG (i : Z) acc d st
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x24 x28 x29 x30 x31 : word) FR fc m s,
    spctx_okSAU F K SPE -> (1 <= cnt)%nat -> Z.of_nat cnt + i = 16 -> 0 <= i ->
    frm0 fc -> fpA F RNG -> MINV F RNG d st m -> sprivSAU F SPE  s sv m -> PRES F SPE m0 m -> dinv d -> dconstSAU K d ->
    length (d_h d) = 16%nat -> (forall j, (j < Z.to_N i)%N -> nthN j (d_h d) h_empty = h_empty) ->
    kit m0 -> d_alloc_n d + Z.of_nat cnt * GZT < 2^31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    implMDA RNG (mrep_aux cnt (Z.to_N i) (fun j => dsl_hclear KILL j) acc d) st
      (fun r st' RNG' ms' => fpk (ac_L F) RNG RNG'
         /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) FR' fc' m',
           ms' = MS (lregsSAU F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 (wz 16) x22 x24 y28 y29 y30 y31)
                    FR' (wz SAU_E0) fc' None m' (seg_rom psegsAUS)
           /\ frm0 fc' /\ MINV F RNG' (snd r) st' m' /\ sprivSAU F SPE  s sv m' /\ PRES F SPE m0 m' /\ dinv (snd r)
           /\ tkeepSA (Z.of_nat cnt * GZT) d (snd r) /\ SpinePureSA.slots_empty (snd r))
      (MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz i) x22 x24 x28 x29 x30 x31) FR (wz SAU_TD2_STEP) fc None m
          (seg_rom psegsAUS)).
  Proof using keep FTD2 FTD2t.
    induction cnt as [|cnt IH]; intros F K SPE  sv rep m0 RNG i acc d st x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x24 x28 x29 x30
      x31 FR fc m s HC Hcnt Hsum Hi Hfc HFP HM HS HP Hd HK Hlen Hbelow EK0 HB ARESV; [lia|].
    pose proof (proj1 HC) as AOK.
    cbn [mrep_aux]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKeepSA.implMDA_bindDS.
    - eapply (FTD2 F K SPE RNG d st m  s sv i); try eassumption; try lia.
      + kit_at HM HP EK0.
      + unfold GzCloseM.GZCLOSE_TICKS_S, GZCLOSE_TICKS_S in *. lia.
    - intros e d1 st1 RNG1 ms1 (FK1 & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & FR'
                                & fc' & m' & -> & Hfc' & HM1 & HS1 & HP1 & Hd1 & HR1 & _ & _).
      cbn [fst snd] in *.
      pose proof (hclear_rel_tkeepSA _ _ _ HR1) as (TK1 & L1 & S1 & S2).
      pose proof (tkA_alloc_n _ _ _ TK1) as TA1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minv AI librep hp F RNG RNG1 RNG1 d1 st1 m'
                    AOK HM1 FK1 HFP) as HFP1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans AI F (winFSAU F SPE) m0 m m' HP HP1) as HP01.
      assert (Hbelow1 : forall j, (j < Z.to_N (i + 1))%N -> nthN j (d_h d1) h_empty = h_empty).
      { intros j Hj. destruct (N.eq_dec j (Z.to_N i)) as [->|NE]; [exact S1|]. rewrite (S2 _ NE). apply Hbelow. lia. }
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono; [apply (FTD2t F SPE RNG1 i); lia|].
      intros ms2 ->.
      replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia.
      destruct cnt as [|cnt'].
      + replace (i + 1 <? 16) with false by (symmetry; apply Z.ltb_ge; lia). cbn [mrep_aux].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKeepSA.implMDA_retDS.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbn [fst snd].
        replace (i + 1) with 16 in * by lia.
        split; [exact FK1|].
        eexists y1, y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m'.
        split; [reflexivity|]. split; [exact Hfc'|]. split; [exact HM1|]. split; [exact HS1|].
        split; [exact HP01|]. split; [exact Hd1|]. split; [eapply tkeepSA_mono; [exact TK1| lia]|].
        apply SpinePureSA.slots_empty_of; [rewrite L1; exact Hlen|]. intros j Hj. apply Hbelow1. lia.
      + replace (i + 1 <? 16) with true by (symmetry; apply Z.ltb_lt; lia).
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;
          [eapply (IH F K SPE  sv rep m0 RNG1 (i + 1)); try eassumption; try lia;
           first [ (eapply tkeepSA_dconst; [exact TK1| exact HK]) | (rewrite L1; exact Hlen)
                 | (unfold GZCLOSE_TICKS_S in HB, TA1 |- *; lia)]|].
        intros [l d2] st2 RNG2 ms3 (FK2 & z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31
                                     & FR2 & fc2 & m2 & -> & Hfc2 & HM2 & HS2 & HP2 & Hd2 & TK2 & SE2).
        cbn [fst snd] in *.
        split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK1 FK2)|].
        eexists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, z28, z29, z30, z31, FR2, fc2, m2.
        repeat (split; [first [reflexivity| eassumption]|]).
        split; [eapply tkeepSA_mono; [eapply tkeepSA_trans; [exact TK1| exact TK2]| unfold GZCLOSE_TICKS_S; lia]| exact SE2].
  Qed.

   
  Definition at_endSA (F : actxA) (K : spconstSAU) (SPE : Z) (sv : svregsSAU) (af : bool) (rep : Z) (m0 : mem)
      (RNG : footprint) (d : DS) (st : PStateA) (ms : machine_state) : Prop :=
    exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32) (m : mem)
           (s : trslotsSAU),
      ms = MS (lregsSAU F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31) FR (wz SAU_E0) fc None m
              (seg_rom psegsAUS)
      /\ frm0 fc /\ fpA F RNG /\ MINV F RNG d st m /\ sprivSAU F SPE  s sv m /\ slots_invSAU F K s /\ flags_slotsSAU s af
      /\ ta_rep s = rep /\ PRES F SPE m0 m /\ dinv d /\ dconstSAU K d /\ SpinePureSA.slots_empty d.

   
  Lemma teardown_glueSA : forall F K SPE  sv af rep m0 RNG d st ms,
    spctx_okSAU F K SPE -> at_tdSA F K SPE  sv af rep m0 RNG d st ms ->
    kit m0 -> d_alloc_n d + (64 * (16 * GZT) + 16 * GZT) < 2^31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    implMDA RNG (teardownD TGT d) st
          (fun r st' RNG' ms' => fpk (ac_L F) RNG RNG'
             /\ at_endSA F K SPE  sv af rep m0 RNG' (snd r) st' ms' /\ tkeepSA (64 * (16 * GZT) + 16 * GZT) d (snd r)) ms.
  Proof using keep FTD1 FTD2 FTD2t FTDh FTDit FTDoh FTDot.
    intros F K SPE  sv af rep m0 RNG d st ms HC (x1 & x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x20 & x22 & x24
        & x28 & x29 & x30 & x31 & FR & fc & m & s & -> & Hfc & HFP & HM & HS & HSI & HF & HRP & HP & Hd & HK) EK0 HB ARESV.
    pose proof (proj1 HC) as AOK.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono; [apply (FTDh F SPE RNG m)|]. intros ms1 ->.
    unfold teardownD.
    cbn [dtD_limits dtD_kill OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zlib_targetS_e].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKeepSA.implMDA_bindDS.
    - change (Z.to_nat (DSL_KIND_MAX Lz)) with 64%nat. replace (wz 64) with (wz (Z.of_nat 64)) by reflexivity.
      eapply (td_desc_loopSA 64 F K SPE  sv rep m0 RNG d st); try eassumption.
      all: first [lia | (unfold GZCLOSE_TICKS_S in HB |- *; lia)].
    - intros [] d1 st1 RNG1 ms2 (FK1 & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y22 & y24 & y28 & y29 & y30
                                 & y31 & FR' & fc' & m' & -> & Hfc' & HM1 & HS1 & HP1 & Hd1 & TK1).
      cbn [fst snd] in *.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minv AI librep hp F RNG RNG1 RNG1 d1 st1 m'
                    AOK HM1 FK1 HFP) as HFP1.
      set (PI := fun (d2 : DS) st' RNG' ms' => fpk (ac_L F) RNG1 RNG'
           /\ exists (z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word) FR2 fc2 m2,
           ms' = MS (lregsSAU F SPE z1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 (wz 16) y22 y24 z28 z29 z30 z31) FR2 (wz SAU_E0) fc2
                    None m2 (seg_rom psegsAUS)
           /\ frm0 fc2 /\ MINV F RNG' d2 st' m2 /\ sprivSAU F SPE  s sv m2 /\ PRES F SPE m0 m2 /\ dinv d2
           /\ tkeepSA (Z.of_nat 16 * GZT) d1 d2 /\ SpinePureSA.slots_empty d2).
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKeepSA.implMDA_bindDS RNG1 _ _ d1 st1
                (fun r st' RNG' ms' => PI (snd r) st' RNG' ms')); subst PI.
      + unfold mrep. change 0%N with (Z.to_N 0).
        eapply (td2_loopSA (N.to_nat (DSL_HANDLES Lz)) F K SPE  sv rep m0 RNG1 0 []); try eassumption; try (cbn; lia).
        all: try exact (vw_h_len _ (di_wf _ Hd1)). all: try (intros j Hj; lia).
        all: try (eapply tkeepSA_dconst; [exact TK1| exact HK]).
        all: try (pose proof (tkA_alloc_n _ _ _ TK1) as TA1; cbn; unfold GZCLOSE_TICKS_S in HB, TA1 |- *; lia).
      + intros l d2 st2 RNG2 ms3 (FK2 & z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31
                                  & FR2 & fc2 & m2 & -> & Hfc2 & HM2 & HS2 & HP2 & Hd2 & TK2 & SE2).
        cbn [fst snd] in *.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minv AI librep hp F RNG1 RNG2 RNG2 d2 st2 m2
                      AOK HM2 FK2 HFP1) as HFP2.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KillKeepSA.implMDA_retDS.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbn [fst snd].
        assert (TK : tkeepSA (64 * (16 * GZT) + 16 * GZT) d d2).
        { eapply tkeepSA_mono; [eapply tkeepSA_trans; [exact TK1| exact TK2]| unfold GZCLOSE_TICKS_S; cbn; lia]. }
        split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK1 FK2)|].
        split; [| exact TK].
        eexists z1, z5, z6, z7, z10, z11, z12, z13, z14, z15, z16, z17, (wz 16), y22, y24, z28, z29, z30, z31, FR2, fc2, m2, s.
        repeat (split; [first [reflexivity| eassumption]|]). split; [eapply tkeepSA_dconst; [exact TK| exact HK]| exact SE2].
  Qed.

   
  Lemma teardown_glue_tdticksSA : forall F K SPE  sv af rep m0 RNG d st ms,
    spctx_okSAU F K SPE -> at_tdSA F K SPE  sv af rep m0 RNG d st ms ->
    kit m0 -> d_alloc_n d + SpinePureSA.TD_TICKS_S < 2^31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    implMDA RNG (teardownD TGT d) st
          (fun r st' RNG' ms' => fpk (ac_L F) RNG RNG'
             /\ at_endSA F K SPE  sv af rep m0 RNG' (snd r) st' ms' /\ tkeepSA SpinePureSA.TD_TICKS_S d (snd r)) ms.
  Proof using keep FTD1 FTD2 FTD2t FTDh FTDit FTDoh FTDot.
    intros F K SPE  sv af rep m0 RNG d st ms HC HT EK0 HB ARESV.
    pose proof SpinePureSA.TD_TICKS_ok as TT.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;
      [eapply (teardown_glueSA F K SPE  sv af rep m0 RNG d st ms HC HT EK0); first [lia| exact ARESV]|].
    intros r st' RNG' ms' (FK & AE & TK). split; [exact FK|]. split; [exact AE|].
    eapply tkeepSA_mono; [exact TK| lia].
  Qed.
End TeardownGlueSA.
