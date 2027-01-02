(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS TrampSysStmt SysCellsP GzDpostSeqP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseCalleeAt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzRpresLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzFreeCalleeSU.
Import ListNotations.
Open Scope Z_scope.

Local Ltac to_evtU :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.


Lemma word_of_unsigned : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.
Lemma word_range : forall (a : word) p, bv_unsigned a = p -> 0 <= p < 2 ^ 64.
Proof. intros a p H. rewrite <- H. pose proof (bv_unsigned_in_range _ a) as R. unfold bv_modulus in R. exact R. Qed.

 
Lemma mod64_s : forall x, -2^63 <= x < 2^63 -> x mod 2^64 = if x <? 0 then x + 2^64 else x.
Proof.
  intros x Hx. destruct (Z.ltb_spec x 0) as [Hn|Hn].
  - rewrite <- (Z.mod_add x 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma bv_eqb_s32_neq : forall e c, -2^31 <= e < 2^31 -> -2^31 <= c < 2^31 -> e <> c ->
  bv_eqb (Z_to_bv 64 e) (Z_to_bv 64 c) = false.
Proof.
  intros e c He Hc Hne. unfold bv_eqb. apply Z.eqb_neq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite (mod64_s e) by lia. rewrite (mod64_s c) by lia.
  destruct (Z.ltb_spec e 0), (Z.ltb_spec c 0); lia.
Qed.

 
Lemma munch1w : forall (m m' : word -> option byte) l h (x : word), Frame.munch [(l, h)] m m' ->
  (bv_unsigned x < l \/ h <= bv_unsigned x) -> m' x = m x.
Proof. intros m m' l h x MU Hx. apply MU. cbn [Frame.outside]. split; [lia | exact I]. Qed.
Lemma magree1 : forall (m m' : word -> option byte) l h,
  Frame.munch [(l, h)] m m' -> Frame.wmono psegsUS m m' ->
  DrvAgree.magree psegsUS (fun a => a < l \/ h <= a) m m'.
Proof.
  intros m m' l h MU WM a Ha Hp. split.
  - apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | exact I].
  - apply WM.
Qed.
 
Lemma munch2w : forall (m m' : word -> option byte) l1 h1 l2 h2 (x : word), Frame.munch [(l1, h1); (l2, h2)] m m' ->
  ~ (l1 <= bv_unsigned x < h1) -> ~ (l2 <= bv_unsigned x < h2) -> m' x = m x.
Proof. intros m m' l1 h1 l2 h2 x MU H1 H2. apply MU. cbn [Frame.outside]. split; [lia| split; [lia| exact I]]. Qed.

 
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).
Lemma zliftS_run_eq : forall {A} (m m' : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st : PState) Q ms,
  m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = m' (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m' d) st Q ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st Q ms.
Proof.
  intros A m m' d st Q ms E H. unfold ZHooksS.zliftS in *.
  apply ZcLift.implMD_get_l. apply ZcLift.implMD_get_r in H. cbv beta in *. rewrite E. exact H.
Qed.
 
Lemma zseq_cps : forall {A B} (m1 : GH -> ZIface.SM ZHooksS.zgS A) (m2 : A -> GH -> ZIface.SM ZHooksS.zgS B)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (a1 : A) (t1 : Z) (s1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev)
    (a2 : B) (t2 : Z) (s2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev) (st : PState) Q ms,
  m1 HK0 (ZHooksS.gs0 d) = Prog.MRet (a1, ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) ->
  (forall l, m2 a1 HK0 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
             = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st
    (fun r s' ms' => implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 (fst r)) (snd r)) s' Q ms') ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) st Q ms.
Proof.
  intros A B m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q ms H1 H2 H3.
  apply (ZliftSKitP.zliftS_seq raw_malloc raw_free psegsUS A B ZHooksD.G0 m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st
           (fun r s' ms' => implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 (fst r)) (snd r)) s' Q ms')
           Q ms H1 H2 H3).
  intros d1 s1' ms1 H. exact H.
Qed.

Section GzErrorNull.
  Context {rc : runConstT}.
   
  Variable RHEAP : PState -> list block -> (word -> option byte) -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> (word -> option byte) -> (word -> option byte) -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : (word -> option byte) -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : (word -> option byte) -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : (word -> option byte) -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable rclientS : list block -> Z -> Z -> Prop.

  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc psegsUS prelro0S.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RHEAP_HSTORE : @GzCallP.GZ_RHEAP_HSTORE rc psegsUS RHEAP.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc psegsUS rpresS.
  Hypothesis GZ_RAUXV_HSTORE : @GzCallP.GZ_RAUXV_HSTORE rc psegsUS RHEAP rauxv_okS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_BLK : GzCallP.GZ_RPRES_BLK psegsUS rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_RHEAP_POS : GzCallP.GZ_RHEAP_POS RHEAP.
   
  Hypothesis HFREE : @GzCloseCalleeS.free_spec_zS_stmt rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S bmapS RMalloc_iface.RFREE_SYM RMalloc_iface.RFREE_STACK.

  Lemma TLSB : forall i, 0 <= i < 8 -> bv_unsigned (Z_to_bv 64 RATPS) - 48 + i < ATOP.
  Proof using TLSB0. intros i Hi. unfold GzCallP.GZ_TLS_BELOW in TLSB0. lia. Qed.

   
  Lemma cpre_lower : forall (D TICKS k D' TICKS' : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra2 sp tp : word) (fc : bv 32) (lo B : Z),
    0 <= k -> 0 <= D' -> D' + k <= D -> TICKS' <= TICKS ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    (forall x : word, (bv_unsigned x < bv_unsigned sp - k \/ bv_unsigned sp <= bv_unsigned x) -> m1 x = m x) ->
    DrvAgree.magree psegsUS (fun a => a < bv_unsigned sp - k \/ bv_unsigned sp <= a) m m1 ->
    Frame.wmono psegsUS m m1 -> mem_inv psegsUS m1 -> stk psegsUS m1 lo (bv_unsigned sp - k) ->
    (bv_unsigned sp - k) mod 16 = 0 -> bv_unsigned ra2 mod 2 = 0 ->
    cpre D' TICKS' m1 st d LB LBL ra2 (Z_to_bv 64 (bv_unsigned sp - k)) tp fc lo B.
  Proof using GZ_PRELRO_FRAME GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_SCHED_BELOW GZ_SCHED_FRAME TLSB0.
    intros D TICKS k D' TICKS' m m1 st d LB LBL ra ra2 sp tp fc lo B Hk HD' HDk HT Hpre Uq MA WM MI1 ST1 S16 RA2.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct HERRP as (HERR & HEAP1 & HEAP2).
    destruct Hxpre as (HTPe & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (HA0 : 0 <= ATOP) by (pose proof (@ATOP_lo rc); lia).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - k)) = bv_unsigned sp - k) by (rewrite unsigned_lit by lia; reflexivity).
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre. rewrite USP.
    split; [split|].
    - apply (GZ_RHEAP_FRAME st (LB ++ LBL) m m1 HR WM). intros x Hx. apply Uq. lia.
    - split; [exact HL|]. split; [exact HND|].
      split; [apply (GZ_RAUXV_FRAME m m1 B HAUX WM); intros x Hx; apply Uq; lia|].
      split; [lia|].
      split.
      { unfold TrampSysStmt.sys_pre. rewrite USP.
        split; [apply (SysCellsP.sys_cells_magree psegsUS AddrUS.d_fabsent _ m m1 _ MA); [| exact HSYS];
                intros a Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; lia|].
        split; [exact ST1|]. split; [lia|]. split; [exact MI1|]. split; [lia| exact HTP]. }
      split.
      { unfold TrampSysStmt.errno_pre. rewrite USP.
        split; [apply (DrvAgree.rw_cells_magree psegsUS _ m m1 _ _ MA HERR); cbn [cells_size csize]; intros a Ha; lia|].
        split; lia. }
      split; [apply (GZ_SCHED_FRAME m m1 d HSCH WM); intros x Hx; apply Uq; pose proof (GZ_SCHED_BELOW _ Hx); lia|].
      split; [exact HATOP| exact HBRK].
    - split; [exact HTPe|]. split; [exact S16|]. split; [exact RA2|]. split; [exact HFRM|]. split; [exact HB47|].
      split; [apply (GZ_PRELRO_FRAME m m1 HPRL WM); intros x Hx; apply Uq; lia|].
      split.
      { destruct HLOC as (H48 & L & c & RL & RC & ROM). split; [exact H48|].
        destruct RC as (RCw & RC0 & RC8 & _).
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length [C8 c] RCw) in RC8.
        cbn [cells_size csize] in RC8.
        destruct (GzDpostSeqP.gzpn_ro_c8_rom psegsUS m1 (bv_unsigned L + 40) ltac:(lia) ltac:(lia) ROM) as [c' RC'].
        exists L, c'. split; [| split; [exact RC'| exact ROM]].
        apply (GzDpostSeqP.gzpn_ro_cells_agree psegsUS m m1 (bv_unsigned tp - 48) [C8 L] RL).
        intros i Hi. cbn [cells_size csize] in Hi. apply Uq.
        pose proof (TLSB (Z.of_nat i) ltac:(lia)) as TB. rewrite <- HTPe in TB.
        rewrite Mem.wa_unsigned by lia. lia. }
      split; [exact HS32|]. split; [exact HAN|]. split; [lia|]. split; [exact HCFG| exact HIDS].
  Qed.

   
  Lemma magree_of_rpres : forall LB sp X m m', rpresS LB sp X m m' ->
    DrvAgree.magree psegsUS (fun a => rclientS LB sp a /\ ~ X a) m m'.
  Proof using GZ_RPRES_CLIENT. intros LB sp X m m' RP a Ha [Hc Hx]. exact (GZ_RPRES_CLIENT LB sp X m m' a RP Ha Hc Hx). Qed.

   
  Lemma keep_frame : forall (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem) (st2 : PState)
      (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B S : Z) (cs : list cell),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> bv_unsigned sp' = S ->
    (forall a, S <= a < S + Z.of_nat (cells_size cs) -> ~ X a /\ ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a) ->
    rw_cells psegsUS m1 S cs -> rw_cells psegsUS m2 S cs.
  Proof using GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT.
    intros LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B S cs ((_ & _ & _ & _ & _ & RP & _) & _) HS HX C.
    apply (DrvAgree.rw_cells_magree psegsUS _ m1 m2 S cs (magree_of_rpres _ _ _ _ _ RP) C).
    intros a Ha. rewrite HS. split; [apply GZ_RCLIENT_ABOVE; lia|].
    intros [H|H]; [exact (proj1 (HX a Ha) H)| exact (proj2 (HX a Ha) H)].
  Qed.

   
  Lemma keep_blk : forall (st : PState) (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B A : Z) (cs : list cell),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> RHEAP st (LB ++ LBL) m1 -> tp = Z_to_bv 64 RATPS ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GzCallP.gz_in_blks (LB ++ LBL) a /\ ~ X a) ->
    rw_cells psegsUS m1 A cs -> rw_cells psegsUS m2 A cs.
  Proof using GZ_HEAP_APART_XSYS GZ_RPRES_BLK.
    intros st LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B A cs ((_ & _ & _ & _ & _ & RP & _) & _) RH HTP HX C.
    apply (DrvAgree.rw_cells_magree psegsUS (fun a => GzCallP.gz_in_blks (LB ++ LBL) a /\ ~ X a) m1 m2 A cs); [| exact C| exact HX].
    intros a Ha [Hb Hx]. apply (GZ_RPRES_BLK _ _ _ m1 m2 a RP Ha Hb).
    intros [H|H]; [exact (Hx H)|]. subst tp. exact (GZ_HEAP_APART_XSYS st _ m1 a RH Hb H).
  Qed.

   
  Lemma frame_not_xsys48 : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z), 48 <= D ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    forall a, bv_unsigned sp - 48 <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a.
  Proof using GZ_SCHED_BELOW.
    intros D TICKS m st d LB LBL ra sp tp fc lo B HD ((_ & _ & _ & _ & _ & (_ & _ & LOD & _ & SAP & _) & (_ & EAP & _) & _ & HATOP & _) & _) a Ha.
    pose proof (@ATOP_lo rc) as HA0. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *.
    intros [H|[H|H]]; [lia| lia|]. pose proof (GZ_SCHED_BELOW _ H). lia.
  Qed.

   
  Theorem gz_error_null_walkU_at : forall DE T : Z, 48 + RMalloc_iface.RFREE_STACK <= DE -> 0 <= T ->
    @GzCloseCalleeAt.gz_error_null_spec_zS_stmt_at rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
      rauxv_okS RATPS prelro0S bmapS AddrUS.f_gz_error DE (fun p => 0 < p /\ p mod 8 = 0) T.
  Proof using GZ_HEAP_APART_XSYS GZ_PRELRO_FRAME GZ_RAUXV_FRAME GZ_RAUXV_HSTORE GZ_RCLIENT_ABOVE GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RHEAP_HSTORE GZ_RHEAP_POS GZ_RPRES_BLK GZ_RPRES_CLIENT GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_X GZ_SCHED_BELOW GZ_SCHED_FRAME HFREE TLSB0.
    intros DE T HDE HT0. unfold GzCloseCalleeAt.gz_error_null_spec_zS_stmt_at.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p ma g lo B Ha0 [Hp Hal] Ha1 Ha2 C120 ERR C128 MSG P1 P2 MFL PRE.
    pose proof (word_range a0 p Ha0) as PR. pose proof (word_of_unsigned a0 p Ha0) as A0. subst a0.
    pose proof (word_of_unsigned a1 0 Ha1) as A1. subst a1.
    pose proof (word_of_unsigned a2 0 Ha2) as A2. subst a2.
    destruct ERR as (ER0 & ER1). destruct P1 as (kS & IkS & AkS & SkS).
    pose proof PRE as PRE'.
    destruct PRE' as ((HRH & LREL & _ & _ & _ & (_ & ST & LOD & MI & _) & _ & _ & HATOP & _) & (HTP & SP16 & HRA & _)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    assert (DST : 8240 <= DE) by (unfold RMalloc_iface.RFREE_STACK in HDE; lia).
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m kS HRH (in_or_app _ _ _ (or_intror IkS))) as (BS0 & BS1 & BS2).
    assert (SB : p + 248 <= ATOP) by lia.
    unfold c4 in C120. unfold c8 in C128.
    assert (SPM : bv_unsigned sp + -48 = bv_unsigned sp - 48) by lia.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48) by (rewrite unsigned_lit by lia; reflexivity).
    assert (SELFIN : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Ha. exists kS. split; [apply in_or_app; right; exact IkS| lia]. }
     
    assert (C48 : lo <= bv_unsigned sp - Z.of_nat 48) by (change (Z.of_nat 48) with 48; lia).
    destruct (stk_carve psegsUS m lo (bv_unsigned sp) 48 ST C48) as [ST48 (junk & FRJ)].
    change (Z.of_nat 48) with 48 in ST48, FRJ.
    replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) in ST48, FRJ by lia.
    pose proof (rw_cells_split_CB psegsUS m (bv_unsigned sp + -48) [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat FRJ ltac:(reflexivity)) as FR.
    cbn [mk_CB_cells app] in FR. clear FRJ.
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MUN.
    pose proof (wmono_refl psegsUS m) as WM.
    to_evtU.
    zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. br_f Bp.
    zstep. zstep. rewrite (land7_mod8 p ltac:(lia) Hal). zstep. br_f Bal.
     
    zstep. zstep. zstep.
     
    assert (S16 : (bv_unsigned sp - 48) mod 16 = 0).
    { rewrite <- (Z.mod_add (bv_unsigned sp - 48) 3 16) by lia.
      replace (bv_unsigned sp - 48 + 3 * 16) with (bv_unsigned sp) by lia. exact SP16. }
    assert (D48 : 48 <= DE) by lia.
    assert (RH0 : RHEAP st (LB ++ LBL) m0).
    { apply (GZ_RHEAP_FRAME st (LB ++ LBL) m m0 HRH WM). intros x Hx. apply (munch1w m m0 _ _ x MUN). lia. }
    assert (MU1 : forall x : word, ~ (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) <= bv_unsigned x < bv_unsigned sp) ->
                  ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g (bv_unsigned x) -> m0 x = m x).
    { intros x H1 _. apply (munch1w m m0 (bv_unsigned sp - 48) (bv_unsigned sp) x MUN). rewrite USP in H1. lia. }
    assert (CPK : cpre RMalloc_iface.RFREE_STACK 0 m0 st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B).
    { eapply (cpre_lower DE T 48 RMalloc_iface.RFREE_STACK 0 m m0);
        [lia| unfold RMalloc_iface.RFREE_STACK; lia| lia|
         lia| exact PRE| exact (fun x H => munch1w m m0 _ _ x MUN H)|
         exact (magree1 _ _ _ _ MUN WM)| exact WM| exact MI| rewrite <- SPM; exact ST48| exact S16| exact HRA]. }
    unfold msg_ok in MSG. destruct (gz_msg g) as [|bm sm] eqn:EMSG.
    -  
      subst ma. br_t B0.
       
      pose proof (GzDpostSeqP.gz_call_post_frame psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                    rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
                    GZ_SCHED_BELOW RMalloc_iface.RFREE_STACK 0 m0 st d LB LBL ra (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B
                    (bv_unsigned sp - 48) m0 (fun _ => False) CPK
                    ltac:(rewrite USP; unfold RMalloc_iface.RFREE_STACK; lia) (munch_refl _ _) (wmono_refl _ _) MI
                    ltac:(rewrite USP, <- SPM; exact ST48)) as CPF.
      assert (WM1 : True /\ Frame.wmono psegsUS m m0) by (split; [exact I| exact WM]).
      clear MUN WM.
      pose proof (munch_refl [(p + 120, p + 124); (p + 128, p + 136)] m0) as MUN2.
      pose proof (wmono_refl psegsUS m0) as WM2.
       
      zstep. zstep. zstep. br_f Bq. zstep. br_t Bs.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      apply evt_done.
      apply (zliftS_run_eq _ (fun _ => ZIface.sret tt)).
      { unfold GzErrorS.gz_msg_free_h, gz_msg_freed. rewrite EMSG. reflexivity. }
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS unit ZHooksD.G0 tt d st _ _)).
      apply evt_done.
      unfold GzCloseCalleeS.callee_post. cbv beta iota.
      do 18 eexists. exists LBL. split; [reflexivity|].
      split.
      { refine (GzDpostSeqP.gz_call_post_seq_w psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
                  GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN DE T m st d LB LBL
                  ra sp (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc fc lo B m0 m0 _ (fun _ => False) _ st d LBL
                  PRE ltac:(rewrite USP; lia) MU1 (proj2 WM1) CPF _ WM2 MI _ (fun a H => False_ind _ H)).
        - intros x _ Hn. apply (munch2w _ _ _ _ _ _ x MUN2); intros Hx; apply Hn;
            (split; [| apply SELFIN; lia]); [left; lia| right; left; lia].
        - rewrite USP. pose proof (Frame.stk_of_rw_cells psegsUS _ _ _ FR) as SK. cbn [cells_size csize] in SK.
          replace (bv_unsigned sp + -48 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + 0))))))) with (bv_unsigned sp) in SK by lia.
          replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) by lia. exact SK. }
      split.
      { unfold GzCloseCalleeS.freed_post, GzCloseCalleeS.msg_frees, gz_msg_freed. rewrite EMSG.
        split; [destruct d; reflexivity|]. split; [intros x; reflexivity|].
        split; [intros k Hk _; exact Hk| intros x k _ Hk; exact Hk]. }
      split; [unfold c4; exact C120| unfold c8; exact C128].
    -  
      destruct MSG as (HE & (km & Lkm & Akm & Skm) & CM).
      assert (HE4 : gz_err g <> -4) by exact HE.
      assert (EF : gz_msg_freed g = Some bm).
      { unfold gz_msg_freed. rewrite EMSG. replace (gz_err g =? Z_MEM_ERROR) with false; [reflexivity|].
        symmetry. apply Z.eqb_neq. exact HE. }
      assert (MF : GzCloseCalleeS.msg_frees g = [bm]) by (unfold GzCloseCalleeS.msg_frees; rewrite EF; reflexivity).
      pose proof MFL as MFL'. rewrite MF in MFL'.
      destruct (proj2 MFL' bm (or_introl eq_refl)) as (LKm & (km' & Lkm' & Ikm)).
      rewrite Lkm in Lkm'. injection Lkm' as <-.
      pose proof (GZ_RHEAP_POS st (LB ++ LBL) m km HRH (in_or_app _ _ _ (or_intror Ikm))) as POSm.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m km HRH (in_or_app _ _ _ (or_intror Ikm))) as (BM0 & BM1 & BM2).
      pose proof (P2 bm sm km eq_refl Lkm) as APm.
      br_f Bm.
       
      zstep. rewrite (sx32_small (gz_err g) ltac:(lia)). zstep. zstep.
      rewrite (bv_eqb_s32_neq (gz_err g) (-4) ltac:(lia) ltac:(lia) HE4).
       
      zstep. zstep. apply evt_done.
      apply (zliftS_run_eq _ (fun hk => ZIface.sbind (ZHooksS.gh_free hk bm) (fun _ => ZIface.sret tt))).
      { unfold GzErrorS.gz_msg_free_h. rewrite EF. reflexivity. }
      eapply zseq_cps with (l2 := []).
      { reflexivity. }
      { intros l. reflexivity. }
      eapply implM_mono.
      { eapply HFREE with (LB := LB) (LBL := LBL) (lo := lo) (B := B) (b := bm) (k := km).
        - exact MFL'.
        - exact Lkm.
        - rewrite unsigned_lit by lia. symmetry. exact Akm.
        - rewrite SPM.
          eapply (cpre_lower DE T 48 RMalloc_iface.RFREE_STACK 0 m m0);
            [lia| unfold RMalloc_iface.RFREE_STACK; lia| lia|
             lia| exact PRE| exact (fun x H => munch1w m m0 _ _ x MUN H)|
             exact (magree1 _ _ _ _ MUN WM)| exact WM| exact MI| rewrite <- SPM; exact ST48| exact S16|
             rewrite unsigned_lit by lia; reflexivity]. }
       
      intros [u d1] st1 ms1 (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a
                             & F1 & fc1 & m2 & LBL1 & E1 & CP1 & FP1 & _).
      subst ms1. cbn [snd].
      match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
        replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      rewrite SPM in CP1.
      pose proof FP1 as FP1'. destruct FP1' as (DE1 & LK1 & LS1 & BK1).
      assert (FWIN : forall a, gz_blks_fp (bmapS (DState.d_blocks d) LBL) [bm] a -> blk_addr km <= a < blk_addr km + blk_size km).
      { intros a (b & k & [<-|[]] & Lk & Hk). rewrite Lkm in Lk. injection Lk as <-. exact Hk. }
      assert (IkS1 : In kS LBL1).
      { apply (LS1 kS IkS). intros b' [<-|[]] Lb'. rewrite Lkm in Lb'. injection Lb' as <-. lia. }
      assert (SELFIN1 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL1) a).
      { intros a Ha. exists kS. split; [apply in_or_app; right; exact IkS1| lia]. }
      apply (keep_blk st LB LBL _ tp _ lo m0 st1 d1 m2 LBL1 fc1 B (p + 120) _ CP1 RH0 HTP) in C120;
        [| intros a Ha; cbn [cells_size csize] in Ha; split; [apply SELFIN; lia| intros Hx; apply FWIN in Hx; lia]].
      apply (keep_blk st LB LBL _ tp _ lo m0 st1 d1 m2 LBL1 fc1 B (p + 128) _ CP1 RH0 HTP) in C128;
        [| intros a Ha; cbn [cells_size csize] in Ha; split; [apply SELFIN; lia| intros Hx; apply FWIN in Hx; lia]].
      rewrite SPM in FR.
      apply (keep_frame LB LBL _ tp _ lo m0 st1 d1 m2 LBL1 fc1 B _ _ CP1 USP) in FR;
        [| intros a Ha; cbn [cells_size csize] in Ha; split;
           [intros Hx; apply FWIN in Hx; lia| exact (frame_not_xsys48 _ _ _ _ _ _ _ _ _ _ _ _ _ D48 PRE a ltac:(lia))]].
      replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) in FR by lia.
      pose proof CP1 as CP1'. destruct CP1' as ((MI2 & _) & _).
      pose proof (munch_refl [(p + 120, p + 124); (p + 128, p + 136)] m2) as MUN2.
      pose proof (wmono_refl psegsUS m2) as WM2.
       
      to_evtU. zstep. zstep. zstep. zstep. zstep. br_f Bq. zstep. br_t Bs.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      apply evt_done.
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS unit ZHooksD.G0 tt d1 st1 _ _)).
      apply evt_done.
      unfold GzCloseCalleeS.callee_post. cbv beta iota.
      do 18 eexists. exists LBL1. split; [reflexivity|].
      split.
      { refine (GzDpostSeqP.gz_call_post_seq_w psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
                  GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN DE T m st d LB LBL
                  ra sp (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc fc1 lo B m0 m2 _ _ _ st1 d1 LBL1
                  PRE ltac:(rewrite USP; lia) MU1 WM CP1 _ WM2 MI2 _ _).
        - intros x _ Hn. apply (munch2w _ _ _ _ _ _ x MUN2); intros Hx; apply Hn;
            (split; [| apply SELFIN1; lia]); [left; lia| right; left; lia].
        - rewrite USP. pose proof (Frame.stk_of_rw_cells psegsUS _ _ _ FR) as SK. cbn [cells_size csize] in SK.
          replace (bv_unsigned sp + -48 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + 0))))))) with (bv_unsigned sp) in SK by lia.
          replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) by lia. exact SK.
        - intros a H. right; right. exists bm. split; [exact EF| exact H]. }
      split; [rewrite MF; exact FP1|].
      split; [unfold c4; exact C120| unfold c8; exact C128].
  Qed.
End GzErrorNull.



Section GzErrorNullInst.
  Context {rc : runConstT}.

  Theorem gz_error_null_spec_zSU_at : forall D T : Z, 48 + RMalloc_iface.RFREE_STACK <= D -> 0 <= T ->
    @GzCloseCalleeAt.gz_error_null_spec_zS_stmt_at rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
      AddrUS.f_gz_error D (fun p => 0 < p /\ p mod 8 = 0) T.
  Proof using.
    intros D T HD HT0.
    exact (@gz_error_null_walkU_at rc GzCallConcU.gzc_RHEAPU GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU
             GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU
             GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU GzCallConcU.gzc_rclientU
             GzCallConcU.gzc_rheap_frameU GzCallConcU.gzc_rheap_belowU GzCallConcU.gzc_rauxv_frameU
             GzCallConcU.gzc_sched_frameU GzCallConcU.gzc_sched_belowU GzCallConcU.gzc_prelro_frameU
             GzRpresLawsU.gz_tls_belowU GzCallConcU.gzc_rpres_stkU GzCallConcU.gzc_rheap_hstoreU GzCallConcU.gzc_rpres_xU
             GzCallConcU.gzc_rauxv_hstoreU GzCallConcU.gzc_heap_apart_xsysU GzCallConcU.gzc_rpres_transU
             GzCallConcU.gzc_rpres_weakenU GzCallConcU.gzc_rpres_blkU GzCallConcU.gzc_rpres_clientU
             GzCallConcU.gzc_rclient_aboveU GzCallConcU.gzc_rheap_posU GzFreeCalleeSU.free_spec_zSU D T HD HT0).
  Qed.

   
  Theorem gz_error_null_spec_zSU_at0 : forall D : Z, 48 + RMalloc_iface.RFREE_STACK <= D ->
    @GzCloseCalleeAt.gz_error_null_spec_zS_stmt_at rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U GzCallConcU.gzc_bmapU
      AddrUS.f_gz_error D (fun p => 0 < p /\ p mod 8 = 0) 0.
  Proof using.
    intros D HD. exact (gz_error_null_spec_zSU_at D 0 HD (Z.le_refl 0)).
  Qed.
End GzErrorNullInst.
