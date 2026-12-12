(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Exec RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzErrorWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap LibBlkMapKeep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU GzRepsC GzRepsCFrame GzReadFrameU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP SysCellsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocTree RMallocE SchedRepSU ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampMallocSiteSU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStrKeptRoP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRheapLawsU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require strlen_spec_r2 snprintf_c_proof_r2 SnprintfDynSU SnprintfDynSUL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzErrorCaseSU GzErrorCaseCSU GzErrorCaseDSU GzErrorOkKitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation EA := (errno_addr (Z_to_bv 64 RMallocRep.RATP)) (only parsing).

Ltac znat_in2 H := repeat match type of H with context [Z.of_nat ?k] =>
  let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v in H end.

Lemma ge_bytes_agree_pw : forall (m m' : mem) A bs, bytes_at psegsUS m A bs ->
  (forall a, A <= a < A + Z.of_nat (length bs) -> m' (wa a) = m (wa a)) -> bytes_at psegsUS m' A bs.
Proof.
  intros m m' A bs (B0 & B1 & B) HO. split; [exact B0|]. split; [exact B1|].
  intros i Hi. rewrite <- (B i Hi). unfold Mem.mrd. rewrite (HO (A + Z.of_nat i)) by lia. reflexivity.
Qed.

Lemma ge_cells_patchM : forall (m m' : mem) p g v M ma' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  length pad2 = 4%nat ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  (forall a, (p <= a < p + 120 \/ p + 124 <= a < p + 128 \/ p + 136 <= a < p + 248) -> m' (wa a) = m (wa a)) ->
  rw_cells psegsUS m' (p + 120) [C4 (wz v)] -> rw_cells psegsUS m' (p + 128) [C8 (wz ma')] ->
  rw_cells psegsUS m' p (gz_cells (gz_set_msg M (gz_set_err v g)) pa ma' ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
Proof.
  intros m m' p g v M ma' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L2 Hc AG Hv Hm.
  set (cs := gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in *.
  assert (E : cs = firstn 23 cs ++ [c4 (gz_err g)] ++ [CB 4 pad2] ++ [c8 ma] ++ skipn 26 cs) by reflexivity.
  assert (E' : gz_cells (gz_set_msg M (gz_set_err v g)) pa ma' ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
               = firstn 23 cs ++ [C4 (wz v)] ++ [CB 4 pad2] ++ [C8 (wz ma')] ++ skipn 26 cs) by reflexivity.
  assert (S1 : cells_size (firstn 23 cs) = 120%nat) by reflexivity.
  assert (S5 : cells_size (skipn 26 cs) = 112%nat) by reflexivity.
  rewrite E in Hc.
  apply rw_cells_app in Hc. destruct Hc as [H1 Hc]. rewrite S1 in Hc. znat_in2 Hc.
  apply rw_cells_app in Hc. destruct Hc as [_ Hc]. cbn [cells_size csize c4 Nat.add] in Hc. znat_in2 Hc.
  apply rw_cells_app in Hc. destruct Hc as [H3 Hc]. cbn [cells_size csize Nat.add] in Hc. znat_in2 Hc.
  apply rw_cells_app in Hc. destruct Hc as [_ H5]. cbn [cells_size csize c8 Nat.add] in H5. znat_in2 H5.
  rewrite E'. apply rw_cells_app. split.
  { apply (GzRepsCFrame.rw_cells_agree_pw m m' p _ H1). rewrite S1. znat. intros a Ha. apply AG. lia. }
  rewrite S1. znat. apply rw_cells_app. split; [exact Hv|]. cbn [cells_size csize Nat.add]. znat.
  apply rw_cells_app. split.
  { replace (p + 120 + 4) with (p + 124) by lia. replace (p + 120 + 4) with (p + 124) in H3 by lia.
    apply (GzRepsCFrame.rw_cells_agree_pw m m' (p + 124) _ H3). cbn [cells_size csize Nat.add]. znat.
    intros a Ha. apply AG. lia. }
  cbn [cells_size csize Nat.add]. znat. apply rw_cells_app. split.
  { replace (p + 120 + 4 + 4) with (p + 128) by lia. exact Hm. }
  cbn [cells_size csize Nat.add]. znat.
  replace (p + 120 + 4 + 4 + 8) with (p + 136) by lia. replace (p + 120 + 4 + 4 + 8) with (p + 136) in H5 by lia.
  apply (GzRepsCFrame.rw_cells_agree_pw m m' (p + 136) _ H5). rewrite S5. znat. intros a Ha. apply AG. lia.
Qed.

Lemma ge_lookup_lt : forall (bl : list (N * (bptr * Z))) x e t, ZHooksD.blk_lookup x bl = Some e ->
  Forall (fun y => Z.of_N (fst y) < t) bl -> Z.of_N x < t.
Proof.
  induction bl as [|[b0 e0] bl IH]; intros x e t Hx HF; cbn [ZHooksD.blk_lookup] in Hx; [discriminate|].
  inversion HF as [|? ? H0 HF']; subst. cbn [fst] in H0.
  destruct (N.eqb_spec b0 x) as [E|_]; [subst; exact H0| exact (IH x e t Hx HF')].
Qed.

Lemma ge_pad_le : forall x E, x <= E -> E mod 8 = 0 -> x + (- x) mod 8 <= E.
Proof. intros x E H1 H2. Z.div_mod_to_equations. lia. Qed.

Section CaseOk.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.
  #[local] Abbreviation L0 d LBL := (LibBlkMap.bmap (DState.d_blocks d) LBL).
  Hypothesis STRLEN : strlen_spec_r2.strlen_spec_r2_stmt.
  Hypothesis HMALLOC : @RMallocE.rmalloc_stmt_e rc.
  Hypothesis SNP : SnprintfDynSUL.SNPRINTF_DYNUL.

  Lemma gzerr_caseD_ok :
    forall (D : Z), 8240 <= D ->
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (err : Z) (s : list Z) (lo B : Z) (str_out : Z -> Z -> Prop),
      gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
      DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d) = false ->
      bv_unsigned a0 = p -> (0 < p /\ p mod 8 = 0) -> bv_signed a1 = err -> gz_s32 err ->
      (GzCallP.cstr_at psegsUS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ Z.of_nat (length s) <= 40
       /\ exists slack : list byte, GzOpenS.msg_slack psegsUS m (bv_unsigned a2) s slack
            /\ GzStrKeptRoP.gz_str_kept_ro psegsUS AddrUS.d_fabsent SchedRepSU.sched_fpSU RMalloc_iface.rclient_addr
                 (LB ++ LBL) sp tp (bv_unsigned a2) (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
            /\ GzOpenS.msg_avoids_x (L0 d LBL) p g (bv_unsigned a2)
                 (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
            /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47) ->
      GzPathS.gz_path_ok g ->
      gzrep psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (L0 d LBL) p g ->
      gz_in_heap (L0 d LBL) g LBL ->
      @GzOpenS.cpre rc psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel
        (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj) RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtSU.prelro_cells0
        D GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (GzOpenS.gz_error_z g err (Some s) d) st
        (GzOpenS.gz_error_postD psegsUS AddrUS.d_fabsent RMalloc_iface.RHEAP USpPres.rpres LibBlkMap.lbl_rel
           (@SchedRepSU.sched_repSU DslZlibS.zt DslZlibS.zobj) SchedRepSU.sched_fpSU RMallocTree.rauxv_ok LibBlkMap.bmap
           GzRepsC.gz_defrepC GzRepsC.gz_infrepC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g
           (L0 d LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom psegsUS)).
  Proof.
    intros D HD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g err s lo B str_out Em Hne AB Ha0 Hal Ha1 Herr
           (HCS & HQ0 & HS40 & slack & HMS & HKR & HAV & H47) HPO Hrep Hheap Hpre.

    apply (gzerr_Cok_implM g err s d st _ _ Em Hne AB).
    rewrite (gzerr_m_Cok g err s (Z.to_N (DState.d_alloc_n d)) Hne).
    set (nb := Z.to_N (DState.d_alloc_n d)).
    set (n := gz_msg_size g s).
    set (msg' := gz_path g ++ [58; 32] ++ s).
    assert (HMX : forall x, bv_unsigned a2 <= x < bv_unsigned a2 + (Z.of_nat (length s) + 1 + Z.of_nat (length slack)) ->
              ~ (p + 120 <= x < p + 124)).
    { intros x Hx Hw. apply (HAV x Hx). unfold GzOpenS.gz_error_x. left. exact Hw. }

    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hcl & L1 & L2 & L3 & L4 & HRG & Hrest & Hbf & Hmd & Hap).
    pose proof Hrest as (Hpb & Hpc & Hmsgok & Hbuf & Hstok).
    unfold msg_ok in Hmsgok. rewrite Em in Hmsgok. subst ma.
    clear Hbuf Hstok.
    assert (HPB : Forall (fun c => 0 < c < 256) (gz_path g)) by (clear - HRG; unfold gz_ranges, gz_bytes_ok in HRG; tauto).
    assert (PK : ge_pack ((gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
                          /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)
                          /\ length pad1 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat))
      by exact (conj Hbf (conj Hmd (conj L1 (conj L3 L4)))).
    clear Hbf Hmd L1 L3 L4.
    pose proof Hheap as (HNDB & HIN & HINJ).
    destruct HS as (k0 & HL1 & HA1 & HN1).
    destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
    rewrite HL1 in HL2. injection HL2 as <-.
    destruct Hpb as (kp & HLp & HAp & HNp).
    destruct (HIN (gz_path_blk g) ltac:(cbn [gz_blks app]; right; left; reflexivity)) as (kp1 & HLp1 & HIp).
    rewrite HLp in HLp1. injection HLp1 as <-.
    pose proof (Hap (gz_path_blk g) kp ltac:(unfold gz_owned; cbn [gz_blks app tl]; left; reflexivity) HLp) as HPA.
    destruct (gz_cells_parts m p g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L2 Hcl)
      as (_ & CE & _ & CM & _).
    pose proof (ge_cells_pa m p g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hcl) as CP.
    assert (HSB : Forall (fun c => 0 < c < 256) s) by (destruct HCS as (_ & HSB & _); exact HSB).
    pose proof (rw_cells_bytes_at psegsUS m pa _ Hpc) as BP0. cbn [cells_bytes cbytes] in BP0. rewrite app_nil_r in BP0.
    assert (BP0' : bytes_at psegsUS m pa (zbytes (gz_path g) ++ [Z_to_bv 8 0])).
    { unfold zbytes in BP0 |- *. rewrite map_app in BP0. exact BP0. }
    clear BP0.
    ge_hide Hrep. ge_hide Hheap. ge_hide Hrest. ge_hide Hcl. ge_hide HIN. ge_hide HINJ. ge_hide HNDB. ge_hide Hap.
    ge_hide L2. ge_hide HRG. ge_hide HKR. ge_hide HCS. ge_hide HMS. ge_hide HMX. ge_hide HAV.

    unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in Hpre.
    destruct Hpre as ((HR & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK) & (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG
                       & HIDS)).
    subst tp.
    unfold GzOpenS.GZERROR_TICKS in HANT.
    clear HPRE HLOC HRA HSP16 HTP.
    assert (HK0 : In k0 (LB ++ LBL)) by (apply in_or_app; right; exact HI2).
    assert (HKp : In kp (LB ++ LBL)) by (apply in_or_app; right; exact HIp).
    destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k0 HR HK0) as (B0 & B1 & B2).
    destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m kp HR HKp) as (Bp0 & Bp1 & Bp2).
    pose proof (GzCallConcU.gzc_rheap_posU st (LB ++ LBL) m k0 HR HK0) as BP.
    pose proof (GzCallConcU.gzc_rheap_posU st (LB ++ LBL) m kp HR HKp) as BPp.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_al16 rc) as A16.
    assert (P0 : 0 < p) by (clear - BP HA1; lia).
    assert (PB : p + 248 <= ATOP) by (clear - B2 HA1 HN1; lia).
    assert (PB64 : p + 248 <= 2^64) by (clear - PB AH; lia).
    assert (HBLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HR Hk)))).
    assert (HPX : forall x, p <= x < p + 248 ->
              ~ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (wz RMallocRep.RATP) x).
    { intros x Hx. apply (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m x HR). exists k0.
      split; [exact HK0| clear - Hx HA1 HN1; lia]. }
    assert (HPPX : forall x, blk_addr kp <= x < blk_addr kp + blk_size kp ->
              ~ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (wz RMallocRep.RATP) x).
    { intros x Hx. apply (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m x HR). exists kp. split; [exact HKp| exact Hx]. }
    pose proof (bv_unsigned_in_range 64 a2) as Rq. unfold bv_modulus in Rq. change (2 ^ Z.of_N 64) with (2^64) in Rq.
    set (q := bv_unsigned a2) in *.
    set (SPw := bv_unsigned sp) in *.
    assert (LO64 : lo <= SPw - 8240) by (clear - HLOD HD; lia).
    assert (SPHI : SPw <= 2^47) by (clear - HSPB HB47; lia).
    assert (USP : bv_unsigned (wz (SPw + -48)) = SPw - 48)
      by (rewrite unsigned_lit by (clear - SPHI LO64 HATL AL; lia); clear; lia).
    assert (Esp : wz SPw = sp) by (unfold SPw; apply Z_to_bv_bv_unsigned).
    assert (USP0 : bv_unsigned (wz SPw) = SPw) by (rewrite Esp; reflexivity).
    assert (Ea0 : wz p = a0) by (rewrite <- Ha0; apply Z_to_bv_bv_unsigned).
    assert (Ea1 : wz err = a1) by (rewrite <- Ha1; apply ge_wz_signed).
    assert (Ea2 : wz q = a2) by (unfold q; apply Z_to_bv_bv_unsigned).
    assert (ER : -2^31 <= err < 2^31) by (unfold gz_s32 in Herr; lia).
    assert (Hne' : err <> -4) by exact Hne.
    assert (HPL : Z.of_nat (length (gz_path g)) <= 65535)
      by (clear - HPO; unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in HPO; lia).
    assert (En : n = Z.of_nat (length (gz_path g)) + Z.of_nat (length s) + 3) by reflexivity.
    rewrite <- Ea0, <- Ea1, <- Ea2.
    refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    match goal with |- evt _ ?P _ => set (PP := P) end.
    rewrite <- Esp at 1.

    apply (ge_pro_nomsg PP p err q SPw lo m F fc ra gp (wz RMallocRep.RATP) t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
             s7 s8 s9 s10 s11 t3 t4 t5 t6 P0 PB64 (proj2 Hal) HMI HSTK ltac:(clear - LO64; lia)
             ltac:(left; clear - PB HATL LO64; lia) CM).
    intros m1 j MU1 WM1 MI1 ST1 FR1.

    assert (CE1 : rw_cells psegsUS m1 (p + 120) [c4 (gz_err g)]).
    { eapply rw_cells_transport; [exact CE| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize c4 Nat.add]. znat.
      split; [clear - PB HATL LO64; lia| exact I]. }
    assert (CP1 : rw_cells psegsUS m1 (p + 32) [c8 pa]).
    { eapply rw_cells_transport; [exact CP| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize c8 Nat.add]. znat.
      split; [clear - PB HATL LO64; lia| exact I]. }
    apply (ge_set_go PP p err q pa (wz (gz_err g)) m1); [exact P0| exact PB64| exact ER| exact Hne'|
       clear - HQ0 Rq; lia| clear - Bp0 Bp1 Bp2 HAp AH; lia| exact MI1| exact CE1| exact CP1|].
    intros m2 MU2 WM2 MI2 CE2.
    pose proof (ge_munch_cat _ _ _ _ _ MU1 MU2) as MU02. cbn [app] in MU02.
    pose proof (wmono_trans psegsUS _ _ _ WM1 WM2) as WM02.
    assert (RH2 : RMalloc_iface.RHEAP st (LB ++ LBL) m2).
    { apply (GzCallConcU.gzc_rheap_hstoreU st (LB ++ LBL) m m2 HR WM02). intros x Hx Hn. apply MU02.
      apply ge_o02; [clear - Hx HATL LO64; lia|]. intros Hw. apply Hn. exists k0.
      split; [exact HK0| clear - Hw HA1 HN1; lia]. }
    assert (AUX2 : RMallocTree.rauxv_ok m2 B).
    { apply (GzCallConcU.gzc_rauxv_hstoreU st (LB ++ LBL) m m2 B HAUX HR WM02).
      intros x [(Hx & Hn)|Hx]; apply MU02; apply ge_o02.
      - clear - Hx HATL LO64; lia.
      - intros Hw. apply Hn. exists k0. split; [exact HK0| clear - Hw HA1 HN1; lia].
      - clear - Hx HSPB; lia.
      - clear - Hx HSPB PB HATL LO64; lia. }

    assert (Hpc2 : rw_cells psegsUS m2 pa [CB (length (gz_path g) + 1) (zbytes (gz_path g ++ [0]))]).
    { apply (ge_rw_agree_munch _ m m2 pa _ Hpc MU02 WM02). intros a Ha. cbn [cells_size csize] in Ha.
      apply ge_o02; [clear - Ha Bp0 Bp1 Bp2 HAp HNp HATL LO64; lia|].
      clear - Ha HAp HNp HPA. intros Hw. lia. }
    pose proof (rw_cells_bytes_at psegsUS m2 pa _ Hpc2) as BP2. cbn [cells_bytes cbytes] in BP2. rewrite app_nil_r in BP2.
    assert (BP2' : bytes_at psegsUS m2 pa (zbytes (gz_path g) ++ [Z_to_bv 8 0])).
    { unfold zbytes in BP2 |- *. rewrite map_app in BP2. exact BP2. }
    assert (STRP : GzLocaleP.STRSLACK_OK psegsUS m2 pa (zbytes (gz_path g))).
    { first [ exact (@GzRheapLawsU.gz_rheap_slack_U rc st (LB ++ LBL) m2 kp pa (zbytes (gz_path g)) RH2 HKp BP2'
                       ltac:(clear - HAp; lia) ltac:(unfold zbytes; rewrite length_map; clear - HAp HNp; lia))
            | exact (GzRheapLawsU.gz_rheap_slack_U st (LB ++ LBL) m2 kp pa (zbytes (gz_path g)) RH2 HKp BP2'
                       ltac:(clear - HAp; lia) ltac:(unfold zbytes; rewrite length_map; clear - HAp HNp; lia)) ]. }
    destruct STRP as (slp & BSP & SLP).
    apply ge_jal58.
    eapply evt_cut.
    { refine (STRLEN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m2 (zbytes (gz_path g)) slp
                _ _ _ MI2).
      - rewrite unsigned_lit by (clear - Bp0 Bp1 Bp2 HAp AH; lia). exact BSP.
      - exact (ge_zbytes_nonul _ HPB).
      - rewrite unsigned_lit by (clear - Bp0 Bp1 Bp2 HAp AH; lia). exact SLP. }
    intros ms1 (u0 & u1 & u2 & ub1 & ub2 & ub3 & ub4 & ub5 & ub6 & ub7 & u3 & u4 & u5 & u6 & m3 & E3 & MU3 & WM3 & MI3 & _).
    subst ms1. rewrite ge_ret_5c.

    apply ge_s1. apply ge_jal64.
    assert (BSM : bytes_at psegsUS m q (zbytes s ++ Z_to_bv 8 0 :: slack)).
    { destruct HCS as (BS0 & _ & _). destruct HMS as (BS1 & _).
      replace (zbytes s ++ Z_to_bv 8 0 :: slack) with ((zbytes s ++ [Z_to_bv 8 0]) ++ slack)
        by (rewrite <- app_assoc; reflexivity).
      apply bytes_at_app. split.
      - replace (zbytes s ++ [Z_to_bv 8 0]) with (zbytes (s ++ [0])) by (unfold zbytes; rewrite map_app; reflexivity).
        exact BS0.
      - rewrite length_app. unfold zbytes. rewrite length_map. cbn [length].
        replace (q + Z.of_nat (length s + 1)) with (q + Z.of_nat (length s) + 1) by (clear; lia). exact BS1. }
    assert (PR02 : USpPres.rpres (LB ++ LBL) SPw
                     (fun x => (p + 120 <= x < p + 124)
                               \/ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (wz RMallocRep.RATP) x) m m2).
    { apply (GzCallConcU.gzc_rpres_xU (LB ++ LBL) lo SPw _ m m2 HATL HBLW WM02).
      intros x Hlo HX. apply MU02. apply ge_o02.
      - intros Hw. apply Hlo. clear - Hw LO64; lia.
      - intros Hw. apply HX. cbv beta. left. exact Hw. }
    assert (BSM2 : bytes_at psegsUS m2 q (zbytes s ++ Z_to_bv 8 0 :: slack)).
    { refine (GzStrKeptRoP.gz_str_kept_ro_bytes psegsUS AddrUS.d_fabsent USpPres.rpres SchedRepSU.sched_fpSU
                RMalloc_iface.rclient_addr GzCallConcU.gzc_rpres_clientU (LB ++ LBL) sp (wz RMallocRep.RATP) q
                (Z.of_nat (length s) + 1 + Z.of_nat (length slack)) (fun x => p + 120 <= x < p + 124) m m2 _ HKR _ HMX PR02
                HMI MI2 BSM).
      unfold zbytes. rewrite length_app, length_map. cbn [length]. clear; lia. }
    assert (BSM3 : bytes_at psegsUS m3 q (zbytes s ++ Z_to_bv 8 0 :: slack)).
    { apply (ge_bytes_agree_munch _ m2 m3 q _ BSM2 MU3). intros a _. exact I. }
    eapply evt_cut.
    { refine (STRLEN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m3 (zbytes s) slack _ _ _ MI3).
      - rewrite unsigned_lit by (clear - Rq; lia). exact BSM3.
      - exact (ge_zbytes_nonul _ HSB).
      - rewrite unsigned_lit by (clear - Rq; lia). unfold zbytes. rewrite length_map. exact (proj2 HMS). }
    intros ms2 (v0 & v1 & v2 & vb1 & vb2 & vb3 & vb4 & vb5 & vb6 & vb7 & v3 & v4 & v5 & v6 & m4 & E4 & MU4 & WM4 & MI4 & _).
    subst ms2. rewrite ge_ret_68.

    apply (ge_s2 PP (Z.of_nat (length (zbytes (gz_path g)))) (Z.of_nat (length (zbytes s))));
      [clear; lia| clear; lia| unfold zbytes; rewrite !length_map; clear - HPL HS40; lia|].
    apply ge_jal70.
    apply evt_done. unfold PP. cbv beta.
    pose proof (ge_munch_cat _ _ _ _ _ MU3 MU4) as MU24. cbn [app] in MU24.
    pose proof (wmono_trans psegsUS _ _ _ WM3 WM4) as WM24.
    pose proof (ge_munch_cat _ _ _ _ _ MU02 MU24) as MU04. cbn [app] in MU04.
    pose proof (wmono_trans psegsUS _ _ _ WM02 WM24) as WM04.
    assert (ST2 : stk psegsUS m2 lo (SPw + -48)).
    { eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2|]. cbn [disjoint_from].
      split; [clear - PB HATL LO64; lia| exact I]. }
    assert (ST4 : stk psegsUS m4 lo (SPw + -48)).
    { eapply stk_transport_disjoint; [exact ST2| exact MU24| exact WM24|]. cbn [disjoint_from]. exact I. }
    assert (RH4 : RMalloc_iface.RHEAP st (LB ++ LBL) m4)
      by exact (RMalloc_ifaceP.RHEAP_frame_proof st (LB ++ LBL) m2 m4 [] RH2 MU24 WM24 (Forall_nil _)).
    assert (AUX4 : RMallocTree.rauxv_ok m4 B)
      by exact (RMallocTree.rauxv_ok_frame m2 m4 B [] AUX2 MU24 WM24 (Forall_nil _)).
    assert (ER4 : rw_cells psegsUS m4 EA [C4 (wz (DslZlibS.zt_errno (DState.d_t d)))]).
    { apply (ge_rw_agree_munch _ m m4 _ _ HERR MU04 WM04). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      apply ge_o02; [clear - Ha HSEP1 HD; lia|].
      intros Hw. apply (HPX a ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. right. left. clear - Ha; lia. }
    assert (SCH4 : SchedRepSU.sched_repSU m4 d).
    { apply (GzCallConcU.gzc_sched_frameU m m4 d HSCH WM04). intros x Hx. apply MU04.
      pose proof (GzCallConcU.gzc_sched_belowU _ Hx) as SB.
      apply ge_o02; [clear - SB HATL LO64; lia|].
      intros Hw. apply (HPX (bv_unsigned x) ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. right. right. exact Hx. }
    pose proof SCH4 as (SC1 & SC2 & SC3 & (rest & LR & SC4)).
    assert (TS : TrampMallocSiteSU.tm_schedU m4 (DState.d_sched32 d) (DState.d_alloc_n d)
                   (DslState.sched_ext (DState.d_cfg d))).
    { unfold TrampMallocSiteSU.tm_schedU. split; [exact SC1|]. split; [exact SC2|]. split; [exact SC3|].
      split; [exists rest; exact SC4|]. split; [exact HS32|]. split; [clear - HAN0 HANT; lia|].
      exact (ge_sched_ext_ok _ HCFG). }

    pose proof (TrampMallocSiteSU.tramp_malloc_grant_siteU HMALLOC) as TMG.
    unfold TrampMallocSiteSU.tramp_malloc_grant_site_stmtU in TMG.
    refine (TMG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m4
              (DState.d_sched32 d) (DState.d_alloc_n d) (DslState.sched_ext (DState.d_cfg d)) n lo B
              (wz (DslZlibS.zt_errno (DState.d_t d))) st (LB ++ LBL) _ _ _ nb [] _ d _ TS AB RH4 AUX4 _ _ HATL _ _ eq_refl
              ER4 MI4 _ _ _).
    { rewrite USP. clear - HSPB; lia. }
    { rewrite USP. replace (SPw - 48) with (SPw + -48) by (clear; lia). exact ST4. }
    { rewrite USP. unfold RMalloc_iface.RMALLOC_STACK. clear - LO64; lia. }
    { clear - AL HATL; lia. }
    { rewrite En. unfold zbytes. rewrite !length_map. reflexivity. }
    { rewrite En. clear - HPL HS40; lia. }
    intros mG pp s' ms' MUG WMG TKG HPOST.
    unfold TrampMallocSiteSU.tm_windowU in MUG. rewrite USP in MUG.
    apply ge_replay_nil_exit.
    destruct HPOST as (w0 & w1 & w2 & wa0 & wa1 & wa2 & wa3 & wa4 & wa5 & wa6 & wa7 & w3 & w4 & w5 & w6 & mM & errv' & EM
                       & MIM & STM & ERM & AUXM & HPM & _ & _ & RM & ERRM & BRKM).
    destruct RM as (A & junk & EA0 & RBR & RHM & CBM & _).
    subst ms'. subst wa0. rewrite USP in STM, HPM.
    rewrite ge_ret_74.
    match goal with |- evt _ ?P _ => set (QQ := P) end.
    destruct RBR as (RA0 & RA16 & RAn & RAT & RAI).
    destruct ERRM as [EEV|(UNT & _)]; [| exfalso; exact (HBRK UNT)].
    subst errv'.
    set (KN := (pp, A, n) : block).
    assert (HNDN : List.NoDup (map blk_id (KN :: LB ++ LBL))) by exact (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RHM).
    assert (HNEW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= A \/ A + n <= blk_addr k).
    { intros k Hk. assert (Hid : blk_id KN <> blk_id k).
      { intros E. cbn [map] in HNDN. apply NoDup_cons_iff in HNDN. destruct HNDN as [NI _]. apply NI. rewrite E.
        apply in_map. exact Hk. }
      destruct (GzCallConcU.gzc_rheap_disjU s' (KN :: LB ++ LBL) mM KN k RHM (or_introl eq_refl) (or_intror Hk) Hid)
        as [Hd|Hd]; cbn [blk_addr blk_size KN fst snd] in Hd; [right; lia| left; lia]. }
    pose proof (HNEW k0 HK0) as HN0. pose proof (HNEW kp HKp) as HNp'.

    assert (OLDAG : forall a, 0 <= a < 2^64 -> RMalloc_iface.rclient_addr (LB ++ LBL) SPw a -> ~ (p + 120 <= a < p + 124) ->
              ~ (DUSImg.PAEF_BLOCK + 8 <= a < DUSImg.PAEF_BLOCK + 12) -> ~ (EA <= a < EA + 4) ->
              mM (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS mM (wa a) <> None)).
    { intros a Ha Hc H1 H2 H3.
      assert (NF : ~ (SPw - 48 - 16 <= a < SPw)).
      { intros Hw. destruct Hc as [Hc|[(Hc & _)|(kc & Hkc & Hrc)]]; [clear - Hc Hw; lia| clear - Hc Hw LO64 HATL AL; lia|].
        pose proof (HBLW kc Hkc) as HBc. clear - Hrc Hw HBc LO64 HATL; lia. }
      assert (EW : bv_unsigned (wa a) = a) by (apply wa_unsigned; exact Ha).
      assert (E04 : m4 (wa a) = m (wa a)) by (apply MU04; rewrite EW; apply ge_o02; [clear - NF; lia| exact H1]).
      assert (E4G : mG (wa a) = m4 (wa a)) by (apply MUG; rewrite EW; apply ge_o5; [clear - NF; lia| exact H2| exact H3]).
      assert (HcM : RMalloc_iface.rclient_addr (LB ++ LBL) (SPw - 48) a).
      { destruct Hc as [Hc|[Hc|Hc]]; [left; clear - Hc; lia| right; left; exact Hc| right; right; exact Hc]. }
      destruct (HPM a Ha HcM) as [EGM WGM].
      split; [rewrite EGM, E4G, E04; reflexivity|].
      intros Hv. apply WGM. apply WMG. apply WM04. exact Hv. }

    assert (AGP : forall a, p <= a < p + 248 -> ~ (p + 120 <= a < p + 124) -> mM (wa a) = m (wa a)).
    { intros a Ha Hn. pose proof (HPX a Ha) as NX. unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU in NX.
      apply (OLDAG a ltac:(clear - Ha P0 PB AH; lia)); [| exact Hn| intros Hw; apply NX; right; right; left; clear - Hw; lia|
                                                         intros Hw; apply NX; right; left; exact Hw].
      right. right. exists k0. split; [exact HK0| clear - Ha HA1 HN1; lia]. }
    assert (CMM : rw_cells psegsUS mM (p + 128) [C8 (wz 0)]).
    { apply (GzRepsCFrame.rw_cells_agree_pw m mM _ _ CM). intros a Ha. cbn [cells_size csize c8 Nat.add] in Ha.
      apply AGP; clear - Ha; lia. }
    assert (CPM : rw_cells psegsUS mM (p + 32) [C8 (wz pa)]).
    { apply (GzRepsCFrame.rw_cells_agree_pw m mM _ _ CP). intros a Ha. cbn [cells_size csize c8 Nat.add] in Ha.
      apply AGP; clear - Ha; lia. }

    apply (ge_m_ok QQ p A pa (wz 0) mM); [exact P0| exact PB64| clear - RA0 RAT RAn AH; lia| clear - Bp0 Bp1 Bp2 HAp AH; lia|
                                          exact MIM| exact CMM| exact CPM|].
    intros mN MUN WMN MIN CMN.
    assert (RHN : RMalloc_iface.RHEAP s' (KN :: LB ++ LBL) mN).
    { apply (GzCallConcU.gzc_rheap_hstoreU s' (KN :: LB ++ LBL) mM mN RHM WMN). intros x Hx Hn. apply MUN.
      cbn [outside]. split; [| exact I]. intros Hw. apply Hn. exists k0.
      split; [right; exact HK0| clear - Hw HA1 HN1; lia]. }

    assert (BPN : bytes_at psegsUS mN pa (zbytes (gz_path g) ++ [Z_to_bv 8 0])).
    { apply (ge_bytes_agree_pw m mN pa _ BP0').
      intros a Ha. rewrite length_app, length_map in Ha. cbn [length] in Ha.
      assert (Hin : blk_addr kp <= a < blk_addr kp + blk_size kp) by (clear - Ha HAp HNp; lia).
      pose proof (HPPX a Hin) as NX. unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU in NX.
      rewrite (MUN (wa a)) by (rewrite wa_unsigned by (clear - Hin Bp0 Bp1 Bp2 AH; lia); cbn [outside];
                               split; [clear - Hin HPA; lia| exact I]).
      apply (OLDAG a ltac:(clear - Hin Bp0 Bp1 Bp2 AH; lia)).
      - right. right. exists kp. split; [exact HKp| exact Hin].
      - clear - Hin HPA; lia.
      - intros Hw. apply NX. right. right. left. clear - Hw; lia.
      - intros Hw. apply NX. right. left. exact Hw. }
    assert (STRPN : GzLocaleP.STRSLACK_OK psegsUS mN pa (zbytes (gz_path g))).
    { first [ exact (@GzRheapLawsU.gz_rheap_slack_U rc s' (KN :: LB ++ LBL) mN kp pa (zbytes (gz_path g)) RHN
                       (or_intror HKp) BPN ltac:(clear - HAp; lia) ltac:(unfold zbytes; rewrite length_map; clear - HAp HNp; lia))
            | exact (GzRheapLawsU.gz_rheap_slack_U s' (KN :: LB ++ LBL) mN kp pa (zbytes (gz_path g)) RHN
                       (or_intror HKp) BPN ltac:(clear - HAp; lia) ltac:(unfold zbytes; rewrite length_map; clear - HAp HNp; lia)) ]. }
    destruct STRPN as (slpN & BSPN & SLPN).

    apply ge_jal88.
    eapply evt_cut.
    { refine (STRLEN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mN (zbytes (gz_path g)) slpN
                _ _ _ MIN).
      - rewrite unsigned_lit by (clear - Bp0 Bp1 Bp2 HAp AH; lia). exact BSPN.
      - exact (ge_zbytes_nonul _ HPB).
      - rewrite unsigned_lit by (clear - Bp0 Bp1 Bp2 HAp AH; lia). exact SLPN. }
    intros ms3 (x0 & x1 & x2 & xb1 & xb2 & xb3 & xb4 & xb5 & xb6 & xb7 & x3 & x4 & x5 & x6 & mO1 & E5 & MUO1 & WMO1 & MIO1 & _).
    subst ms3. rewrite ge_ret_8c.

    apply ge_s3. apply ge_jal94.
    assert (PRO1 : USpPres.rpres (LB ++ LBL) SPw
                     (fun x => GzOpenS.gz_error_x (L0 d LBL) p g x
                               \/ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (wz RMallocRep.RATP) x) m mO1).
    { unfold USpPres.rpres. intros a Ha Hc HX.
      assert (H1 : ~ (p + 120 <= a < p + 124))
        by (intros Hw; apply HX; cbv beta; left; unfold GzOpenS.gz_error_x; left; exact Hw).
      assert (H2 : ~ (p + 128 <= a < p + 136))
        by (intros Hw; apply HX; cbv beta; left; unfold GzOpenS.gz_error_x; right; left; exact Hw).
      assert (H3 : ~ (DUSImg.PAEF_BLOCK + 8 <= a < DUSImg.PAEF_BLOCK + 12))
        by (intros Hw; apply HX; cbv beta; right; unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU; right; right; left;
            clear - Hw; lia).
      assert (H4 : ~ (EA <= a < EA + 4))
        by (intros Hw; apply HX; cbv beta; right; unfold GzCallP.gz_xsys; right; left; exact Hw).
      destruct (OLDAG a Ha Hc H1 H3 H4) as [E0M W0M].
      assert (EW : bv_unsigned (wa a) = a) by (apply wa_unsigned; exact Ha).
      split.
      - rewrite (MUO1 (wa a) I). rewrite (MUN (wa a)) by (rewrite EW; cbn [outside]; split; [exact H2| exact I]). exact E0M.
      - intros Hv. apply WMO1. apply WMN. exact (W0M Hv). }
    assert (BSMO1 : bytes_at psegsUS mO1 q (zbytes s ++ Z_to_bv 8 0 :: slack)).
    { refine (GzStrKeptRoP.gz_str_kept_ro_bytes psegsUS AddrUS.d_fabsent USpPres.rpres SchedRepSU.sched_fpSU
                RMalloc_iface.rclient_addr GzCallConcU.gzc_rpres_clientU (LB ++ LBL) sp (wz RMallocRep.RATP) q
                (Z.of_nat (length s) + 1 + Z.of_nat (length slack)) (GzOpenS.gz_error_x (L0 d LBL) p g) m mO1 _ HKR _ HAV
                PRO1 HMI MIO1 BSM).
      unfold zbytes. rewrite length_app, length_map. cbn [length]. clear; lia. }
    eapply evt_cut.
    { refine (STRLEN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mO1 (zbytes s) slack _ _ _ MIO1).
      - rewrite unsigned_lit by (clear - Rq; lia). exact BSMO1.
      - exact (ge_zbytes_nonul _ HSB).
      - rewrite unsigned_lit by (clear - Rq; lia). unfold zbytes. rewrite length_map. exact (proj2 HMS). }
    intros ms4 (y0 & y1 & y2 & yb1 & yb2 & yb3 & yb4 & yb5 & yb6 & yb7 & y3 & y4 & y5 & y6 & mO & E6 & MUO & WMO & MIO & _).
    subst ms4. rewrite ge_ret_98.

    assert (STO : stk psegsUS mO lo (SPw + -48)).
    { eapply stk_transport_disjoint; [| exact MUO| exact WMO| exact I].
      eapply stk_transport_disjoint; [| exact MUO1| exact WMO1| exact I].
      eapply stk_transport_disjoint; [| exact MUN| exact WMN|].
      - replace (SPw + -48) with (SPw - 48) by (clear; lia). exact STM.
      - cbn [disjoint_from]. split; [clear - PB HATL LO64; lia| exact I]. }
    assert (FRO : rw_cells psegsUS mO (SPw + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (GzRepsCFrame.rw_cells_agree_pw m1 mO _ _ FR1). intros a Ha. cbn [cells_size csize Nat.add] in Ha. znat_in2 Ha.
      assert (Ha' : 0 <= a < 2^64) by (clear - Ha SPHI LO64 HATL AL; lia).
      assert (EW : bv_unsigned (wa a) = a) by (apply wa_unsigned; exact Ha').
      rewrite (MUO (wa a) I), (MUO1 (wa a) I).
      rewrite (MUN (wa a)) by (rewrite EW; cbn [outside]; split; [clear - Ha PB HATL LO64; lia| exact I]).
      destruct (HPM a Ha' ltac:(left; clear - Ha; lia)) as [EGM _]. rewrite EGM.
      rewrite (MUG (wa a)) by (rewrite EW; apply ge_o5; [clear - Ha; lia| unfold DUSImg.PAEF_BLOCK; clear - Ha AL HATL LO64; lia|
                                                     clear - Ha HSEP1 HD; lia]).
      rewrite (MU24 (wa a) I).
      apply MU2. rewrite EW. cbn [outside]. split; [clear - Ha PB HATL LO64; lia| exact I]. }
    apply (ge_tail QQ (Z.of_nat (length (zbytes (gz_path g)))) (Z.of_nat (length (zbytes s))) A pa q SPw lo j ra s0 s1 s2
             s3 mO); [clear; lia| clear; lia| unfold zbytes; rewrite !length_map; clear - HPL HS40; lia| exact MIO| exact STO|
                      clear - LO64; lia| exact FRO|].
    intros STT.

    assert (RHO : RMalloc_iface.RHEAP s' (KN :: LB ++ LBL) mO).
    { exact (RMalloc_ifaceP.RHEAP_frame_proof s' _ mO1 mO []
               (RMalloc_ifaceP.RHEAP_frame_proof s' _ mN mO1 [] RHN MUO1 WMO1 (Forall_nil _)) MUO WMO (Forall_nil _)). }
    pose proof RHO as (stx & LBx & _ & _ & (_ & _ & (_ & _ & _ & G4 & G5) & _) & _).
    assert (AGNO : forall a, mO (wa a) = mN (wa a)) by (intros a; rewrite (MUO (wa a) I), (MUO1 (wa a) I); reflexivity).
    assert (CBO : rw_cells psegsUS mO A [CB (Z.to_nat n) junk]).
    { apply (GzRepsCFrame.rw_cells_agree_pw mM mO _ _ CBM). intros a Ha. rewrite AGNO.
      cbn [cells_size csize Nat.add] in Ha. rewrite Nat.add_0_r, Z2Nat.id in Ha by (clear - RAn; lia).
      apply MUN. rewrite wa_unsigned by (clear - Ha RA0 RAT AH; lia). cbn [outside]. split; [| exact I].
      clear - Ha HN0 HA1 HN1. intros Hw. lia. }
    assert (BPO : bytes_at psegsUS mO pa (zbytes (gz_path g) ++ [Z_to_bv 8 0]))
      by (apply (ge_bytes_agree_pw mN mO pa _ BPN); intros a _; apply AGNO).
    assert (STRPO : GzLocaleP.STRSLACK_OK psegsUS mO pa (zbytes (gz_path g))).
    { first [ exact (@GzRheapLawsU.gz_rheap_slack_U rc s' (KN :: LB ++ LBL) mO kp pa (zbytes (gz_path g)) RHO
                       (or_intror HKp) BPO ltac:(clear - HAp; lia) ltac:(unfold zbytes; rewrite length_map; clear - HAp HNp; lia))
            | exact (GzRheapLawsU.gz_rheap_slack_U s' (KN :: LB ++ LBL) mO kp pa (zbytes (gz_path g)) RHO
                       (or_intror HKp) BPO ltac:(clear - HAp; lia) ltac:(unfold zbytes; rewrite length_map; clear - HAp HNp; lia)) ]. }
    assert (BSMO : bytes_at psegsUS mO q (zbytes s ++ Z_to_bv 8 0 :: slack))
      by (apply (ge_bytes_agree_pw mO1 mO q _ BSMO1); intros a _; apply (MUO (wa a) I)).
    assert (HNO1 : Z.of_nat (length (gz_path g)) + 1 <= blk_size kp) by (clear - HNp; lia).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ kp HR HKp) as (Kp0 & Kp16 & _ & Kp2 & _).
    destruct (ge_pieces3 (gz_path g) [58; 32] s
                ltac:(unfold ge_pieces_max, Prelim.zlength; cbn [length]; clear - HPL HS40; lia))
      as (r & HPC & Er).
    eapply evt_cut.
    { refine (SNP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mO A GZE_FMT n junk
                [37; 115; 37; 115; 37; 115; 0] [] [Printf_model.PA_s (gz_path g); Printf_model.PA_s [58; 32];
                Printf_model.PA_s s] _ r lo _ eq_refl _ _ eq_refl CBO _ _ _ HPC _ _ _ _ (conj G4 G5) MIO HFRM _ _ _ _).
      - rewrite En. unfold zbytes. rewrite !length_map. reflexivity.
      - rewrite En. clear - HPL HS40; lia.
      - vm_compute. reflexivity.
      - rewrite USP0. cbn [u64s]. apply bytes_at_nil. clear - SPHI LO64 HATL AL; lia.
      - rewrite USP0. cbn [SnprintfDynSU.args_dyn SnprintfDynSU.arg_dyn app].
        split; [| split; [| split; [| exact I]]].
        +
          rewrite unsigned_lit by (clear - Bp0 Bp1 Bp2 HAp AH; lia).
          split.
          * unfold SnprintfDynSU.str_dyn, snprintf_c_proof_r2.str_pad, Prelim.zlength.
            split; [clear - BPp HAp; lia|]. split.
            { pose proof (Z.mod_pos_bound (- (pa + Z.of_nat (length (gz_path g)) + 1)) 8 ltac:(lia)) as MB.
              clear - MB HAp HNO1 Bp2 AH; lia. }
            split; [exact HPB| exact STRPO].
          * intros x Hx. unfold SnprintfDynSU.str_dyn_fp, snprintf_c_proof_r2.str_pad, Prelim.zlength in Hx.
            assert (PE : pa + Z.of_nat (length (gz_path g)) + 1 <= ATOP).
            { clear - HAp HNO1 Bp2 Bp1 Bp0. lia. }
            assert (A8 : ATOP mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
            pose proof (ge_pad_le (pa + Z.of_nat (length (gz_path g)) + 1) ATOP PE A8) as PA1.
            split.
            { destruct HNp' as [Hd|Hd].
              - pose proof (ge_pad_le (pa + Z.of_nat (length (gz_path g)) + 1) A ltac:(clear - HAp HNO1 Hd; lia)
                              ltac:(clear - RA16; Z.div_mod_to_equations; lia)) as PA2.
                clear - Hx PA2. intros Hw. lia.
              - clear - Hx Hd HAp. intros Hw. lia. }
            { clear - Hx PA1 HATL. intros Hw. lia. }
        +
          rewrite unsigned_lit by (unfold GZE_SEP; lia).
          split.
          * unfold SnprintfDynSU.str_dyn. split; [unfold GZE_SEP; lia|]. split; [vm_compute; discriminate|].
            split; [repeat constructor; lia| exact (ge_sep_slack mO MIO)].
          * intros x Hx. unfold SnprintfDynSU.str_dyn_fp in Hx.
            unfold snprintf_c_proof_r2.str_pad, Prelim.zlength in Hx. cbn [length] in Hx.
            assert (Hx' : GZE_SEP <= x < GZE_SEP + 16).
            { pose proof (Z.mod_pos_bound (- (GZE_SEP + Z.of_nat 2 + 1)) 8 ltac:(lia)) as MB. clear - Hx MB; lia. }
            unfold GZE_SEP in Hx'. split; [clear - Hx' RAI RAn; intros Hw; lia| clear - Hx' HATL AL; intros Hw; lia].
        +
          rewrite unsigned_lit by (clear - Rq; lia).
          destruct HMS as (_ & HPD).
          split.
          * unfold SnprintfDynSU.str_dyn, snprintf_c_proof_r2.str_pad, Prelim.zlength.
            split; [exact HQ0|]. split; [clear - H47 HPD; lia|]. split; [exact HSB|].
            exists slack. split; [exact BSMO| unfold F_fmt_fp_lib.zb; rewrite length_map; exact HPD].
          * intros x Hx. unfold SnprintfDynSU.str_dyn_fp, snprintf_c_proof_r2.str_pad, Prelim.zlength in Hx.
            assert (Hxr : q <= x < q + (Z.of_nat (length s) + 1 + Z.of_nat (length slack))) by (clear - Hx HPD; lia).
            destruct (HKR x Hxr) as [(Hc & _)|Hro].
            { destruct Hc as [Hc|[(Hc & _)|(kc & Hkc & Hrc)]].
              - split; [clear - Hc RAT HATL LO64 AL; intros Hw; lia| clear - Hc; intros Hw; lia].
              - split; [clear - Hc RAI RAn; intros Hw; lia| clear - Hc HATL AL; intros Hw; lia].
              - pose proof (HNEW kc Hkc) as Hd. pose proof (HBLW kc Hkc) as Hb.
                split; [clear - Hd Hrc; intros Hw; lia| clear - Hrc Hb HATL; intros Hw; lia]. }
            { rewrite DUSImg.p_ro_addr in Hro. rewrite unsigned_lit in Hro by (clear - Hxr H47 Rq; lia).
              apply andb_true_iff in Hro. destruct Hro as [Hr1 Hr2]. apply Z.leb_le in Hr1. apply Z.ltb_lt in Hr2.
              split; [clear - Hr1 Hr2 RAI RAn; intros Hw; lia| clear - Hr2 HATL AL; intros Hw; lia]. }
      - vm_compute. reflexivity.
      - rewrite USP0. exact STT.
      - rewrite USP0. unfold snprintf_c_proof_r2.SNP_DEPTH. clear - LO64; lia.
      - unfold StdioFiles.GLOBALS_TOP. clear - AL HATL; lia.
      - right. clear - RAT HATL; lia.
      - clear - RAT AH; lia.
      - unfold StdioFiles.GLOBALS_TOP. destruct RAI as [Hi|Hi]; [right; split; [exact RA0| exact Hi]| left; exact Hi].
      - rewrite USP0. exact SPHI. }
    intros msF (z0 & z1 & z2 & za1 & za2 & za3 & za4 & za5 & za6 & za7 & z3 & z4 & z5 & z6 & Ft & fc' & junk' & mF & EF
                & MUF & WMF & MIF & FRMF & FTF & STF & _ & CBF).
    subst msF. rewrite USP0 in MUF, STF.

    assert (AGMF : forall a, 0 <= a < 2^64 -> ~ (p + 128 <= a < p + 136) -> ~ (lo <= a < SPw) -> ~ (A <= a < A + n) ->
              mF (wa a) = mM (wa a)).
    { intros a Ha H1 H2 H3. assert (EW : bv_unsigned (wa a) = a) by (apply wa_unsigned; exact Ha).
      rewrite (MUF (wa a)) by (rewrite EW; cbn [outside]; split; [exact H2| split; [exact H3| exact I]]).
      rewrite (MUO (wa a) I), (MUO1 (wa a) I). apply MUN. rewrite EW. cbn [outside]. split; [exact H1| exact I]. }
    assert (WMMF : forall x, wview psegsUS mM x <> None -> wview psegsUS mF x <> None)
      by (intros x Hv; apply WMF, WMO, WMO1, WMN; exact Hv).
    assert (F_ARM : forall a, 0 <= a < 2^64 -> RMalloc_iface.rclient_addr (LB ++ LBL) SPw a ->
              ~ (p + 120 <= a < p + 124) -> ~ (p + 128 <= a < p + 136) ->
              ~ (DUSImg.PAEF_BLOCK + 8 <= a < DUSImg.PAEF_BLOCK + 12) -> ~ (EA <= a < EA + 4) ->
              mF (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS mF (wa a) <> None)).
    { intros a Ha Hc H1 H2 H3 H4. destruct (OLDAG a Ha Hc H1 H3 H4) as [E0 W0].
      assert (NS : ~ (lo <= a < SPw) /\ ~ (A <= a < A + n)).
      { destruct Hc as [Hc|[(Hc & _)|(kc & Hkc & Hrc)]].
        - split; [clear - Hc; lia| clear - Hc RAT HATL LO64 AL RAn; lia].
        - split; [clear - Hc HATL AL; lia| clear - Hc RAI RAn; lia].
        - pose proof (HNEW kc Hkc) as Hd. pose proof (HBLW kc Hkc) as Hb.
          split; [clear - Hrc Hb HATL; lia| clear - Hrc Hd; lia]. }
      destruct NS as [NS1 NS2].
      split; [rewrite (AGMF a Ha H2 NS1 NS2); exact E0| intros Hv; apply WMMF; exact (W0 Hv)]. }

    assert (AGB : forall a k, In k (LB ++ LBL) -> blk_addr k <= a < blk_addr k + blk_size k ->
              ~ (p + 120 <= a < p + 124) -> ~ (p + 128 <= a < p + 136) -> mF (wa a) = m (wa a)).
    { intros a k Hk Hr H1 H2. pose proof (GzCallConcU.gzc_heap_apart_xsysU st (LB ++ LBL) m a HR
                                          (ex_intro _ k (conj Hk Hr))) as NX.
      unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU in NX.
      destruct (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HR Hk) as (C0 & C1 & C2).
      apply (F_ARM a ltac:(clear - Hr C0 C1 C2 AH; lia)); [| exact H1| exact H2|
        intros Hw; apply NX; right; right; left; clear - Hw; lia| intros Hw; apply NX; right; left; exact Hw].
      right. right. exists k. split; [exact Hk| exact Hr]. }
    set (L' := LibBlkMap.bmap ((nb, (pp, n)) :: DState.d_blocks d) (KN :: LBL)).
    assert (HL'b : L' nb = Some KN) by (unfold L'; cbn [LibBlkMap.bmap]; rewrite N.eqb_refl; reflexivity).
    assert (HL'o : forall x, x <> nb -> L' x = L0 d LBL x).
    { intros x Hx. unfold L'. cbn [LibBlkMap.bmap].
      destruct (N.eqb_spec nb x) as [E|_]; [exfalso; apply Hx; symmetry; exact E| reflexivity]. }
    assert (HT0 : 0 <= DState.d_alloc_n d) by exact HAN0.
    assert (HNBv : Z.of_N nb = DState.d_alloc_n d) by (unfold nb; rewrite Z2N.id by exact HT0; reflexivity).
    assert (FRESHb : forall x e, ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> x <> nb).
    { intros x e Hx E. rewrite E in Hx. pose proof (ge_lookup_lt _ _ _ _ Hx (proj1 HIDS)) as Hlt.
      clear - Hlt HNBv. lia. }
    assert (FRESH : forall x k, L0 d LBL x = Some k -> x <> nb)
      by (intros x k Hk; exact (FRESHb x _ (LibBlkMapKeep.bmap_lookup _ _ _ _ HL0 Hk))).
    assert (NIB : ~ In nb (gz_blks g)).
    { intros Hin. destruct (HIN nb Hin) as (k' & Hk' & _). exact (FRESH nb k' Hk' eq_refl). }
    assert (HNO1' : Z.of_nat (length msg') + 1 = n)
      by (unfold msg'; rewrite En; rewrite !length_app; cbn [length]; clear; lia).

    assert (CBN : rw_cells psegsUS mF A [CB (length msg' + 1) (zbytes (msg' ++ [0]))]).
    { assert (Ecc : concat [[]; []; gz_path g; []; []; [58; 32]; []; []; s] = msg')
        by (unfold msg'; cbn [concat app]; rewrite app_nil_r; reflexivity).
      rewrite Ecc in CBF.
      assert (Ezl : Prelim.zlength msg' = n - 1) by (unfold Prelim.zlength; clear - HNO1'; lia).
      rewrite Ezl in CBF. rewrite Z.min_id in CBF.
      replace (n - 1 - (n - 1)) with 0 in CBF by (clear; lia).
      pose proof CBF as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as (WF1 & _ & WF3 & _). cbn [Z.to_nat] in WF3.
      destruct junk'; [| discriminate WF3].
      apply (ge_rw_cells_recast mF A _ _ CBF).
      - cbn [cells_wf cell_wf]. unfold zbytes. rewrite length_map, length_app. cbn [length]. split; [clear; lia| exact I].
      - cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite firstn_all2 by (clear - HNO1'; lia).
        unfold zbytes, F_fmt_fp_lib.zb. rewrite map_app. reflexivity.
      - cbn [cells_size csize]. clear - HNO1'. lia. }

    assert (CEF : rw_cells psegsUS mF (p + 120) [C4 (wz err)]).
    { apply (GzRepsCFrame.rw_cells_agree_pw m2 mF _ _ CE2). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      assert (Ha' : 0 <= a < 2^64) by (clear - Ha P0 PB AH; lia).
      assert (EW : bv_unsigned (wa a) = a) by (apply wa_unsigned; exact Ha').
      rewrite (AGMF a Ha' ltac:(clear - Ha; lia) ltac:(clear - Ha PB HATL; lia) ltac:(clear - Ha HN0 HA1 HN1; lia)).
      destruct (HPM a Ha' ltac:(right; right; exists k0; split; [exact HK0| clear - Ha HA1 HN1; lia])) as [EGM _].
      rewrite EGM. pose proof (HPX a ltac:(clear - Ha; lia)) as NX. unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU in NX.
      rewrite (MUG (wa a)) by (rewrite EW; apply ge_o5; [clear - Ha PB HATL LO64; lia|
                                                     intros Hw; apply NX; right; right; left; clear - Hw; lia|
                                                     intros Hw; apply NX; right; left; exact Hw]).
      exact (MU24 (wa a) I). }
    assert (CMF : rw_cells psegsUS mF (p + 128) [C8 (wz A)]).
    { apply (GzRepsCFrame.rw_cells_agree_pw mN mF _ _ CMN). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      assert (Ha' : 0 <= a < 2^64) by (clear - Ha P0 PB AH; lia).
      rewrite (MUF (wa a)) by (rewrite wa_unsigned by exact Ha'; cbn [outside];
                               split; [clear - Ha PB HATL LO64; lia| split; [clear - Ha HN0 HA1 HN1; lia| exact I]]).
      rewrite (MUO (wa a) I). exact (MUO1 (wa a) I). }

    apply evt_done. unfold QQ, GzOpenS.gz_error_postD. exists Ft, fc'. split; [exact FTF|].
    unfold GzOpenS.gz_error_postC. cbv beta.
    split.
    2: { cbn [snd]. unfold GzOpenS.gz_error_lookup_keep. rewrite ge_d2_blocks. intros x e Hx _.
         cbn [ZHooksD.blk_lookup]. destruct (N.eqb_spec nb x) as [E|_]; [exfalso; exact (FRESHb x e Hx (eq_sym E))| exact Hx]. }
    unfold GzOpenS.gz_error_post. cbv beta iota.
    exists z0, z1, z2, (wz r), za1, za2, za3, za4, za5, za6, za7, z3, z4, z5, z6, mF, (KN :: LBL).
    split; [rewrite Esp; reflexivity|].
    rewrite !ge_d2_blocks.
    split.
    {
      unfold GzOpenS.cpost, GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      split; [| split; [exact (conj FRMF (BRKM HBRK))| split]].
      - split; [exact MIF|]. split; [exact STF|].
        assert (RHF : RMalloc_iface.RHEAP s' (KN :: LB ++ LBL) mF).
        { apply (GzCallConcU.gzc_rheap_hstoreU s' _ mO mF RHO WMF). intros x Hx Hn. apply MUF. cbn [outside].
          split; [clear - Hx HATL LO64; lia| split; [| exact I]]. intros Hw. apply Hn. exists KN.
          split; [left; reflexivity| unfold KN; cbn [blk_addr blk_size fst snd]; clear - Hw; lia]. }
        split.
        { assert (AUXN : RMallocTree.rauxv_ok mN B).
          { apply (GzCallConcU.gzc_rauxv_hstoreU s' _ mM mN B AUXM RHM WMN). intros x [(Hx & Hn)|Hx]; apply MUN;
              cbn [outside]; (split; [| exact I]); intros Hw.
            - apply Hn. exists k0. split; [right; exact HK0| clear - Hw HA1 HN1; lia].
            - clear - Hx Hw HSPB PB HATL LO64; lia. }
          assert (AUXO : RMallocTree.rauxv_ok mO B)
            by exact (RMallocTree.rauxv_ok_frame mO1 mO B [] (RMallocTree.rauxv_ok_frame mN mO1 B [] AUXN MUO1 WMO1
                        (Forall_nil _)) MUO WMO (Forall_nil _)).
          apply (GzCallConcU.gzc_rauxv_hstoreU s' _ mO mF B AUXO RHO WMF). intros x [(Hx & Hn)|Hx]; apply MUF;
            cbn [outside]; (split; [| split; [| exact I]]); intros Hw.
          - clear - Hx Hw HATL LO64; lia.
          - apply Hn. exists KN. split; [left; reflexivity| unfold KN; cbn [blk_addr blk_size fst snd]; clear - Hw; lia].
          - clear - Hx Hw HSPB; lia.
          - clear - Hx Hw RAT HATL LO64 HSPB; lia. }
        split.
        { apply (RMalloc_iface.RHEAP_perm s' _ _ mF RHF). apply Permutation_middle. }
        split; [cbn [LibBlkMap.lbl_rel]; split; [reflexivity| split; [reflexivity| exact HL0]]|].
        split.
        { unfold USpPres.rpres. intros a Ha Hc HX.
          apply (F_ARM a Ha Hc).
          - intros Hw. apply HX. cbv beta. left. unfold GzOpenS.gz_error_x. left. exact Hw.
          - intros Hw. apply HX. cbv beta. left. unfold GzOpenS.gz_error_x. right. left. exact Hw.
          - intros Hw. apply HX. cbv beta. right. unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU. right. right. left.
            clear - Hw; lia.
          - intros Hw. apply HX. cbv beta. right. unfold GzCallP.gz_xsys. right. left. exact Hw. }
        split.
        { rewrite ge_d2_sys.
          eapply SysCellsP.sys_cells_magree; [| | exact HSYS].
          2: { intros a Ha. exact Ha. }
          unfold DrvAgree.magree. intros a Ha Hs.
          apply (F_ARM a Ha).
          - right. left. split; [unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Hs; clear - Hs; lia|].
            unfold RMalloc_iface.ralloc_static.
            try unfold RMallocRep.RLIBC; try unfold RMallocRep.RCTX; try unfold RMallocRep.RERRNO;
            try unfold RMallocRep.RSSP_GUARD; try unfold RMallocRep.RGOT_SSP.
            clear - Hs; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Hs; lia.
          - intros Hw. apply (HPX a ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. left. exact Hs.
          - intros Hw. apply (HPX a ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. left. exact Hs.
          - intros Hw. apply (GzCallConcU.gzc_sched_apart_tsysU a);
              [unfold SchedRepSU.sched_fpSU; left; clear - Hw; lia| unfold GzCallP.gz_tsys; left; exact Hs].
          - clear - Hs HSEP3; intros Hw; lia. }
        split.
        { rewrite ge_d2_errno. apply (GzRepsCFrame.rw_cells_agree_pw mM mF _ _ ERM). intros a Ha.
          cbn [cells_size csize Nat.add] in Ha.
          assert (Ha' : 0 <= a < 2^64) by (unfold RMallocRep.RATP in Ha; rewrite unsigned_lit in Ha by lia; clear - Ha; lia).
          apply (AGMF a Ha').
          - intros Hw. apply (HPX a ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. right. left. clear - Ha; lia.
          - unfold RMallocRep.RATP in Ha. rewrite unsigned_lit in Ha by lia. clear - Ha HATL AL; lia.
          - unfold RMallocRep.RATP in Ha. rewrite unsigned_lit in Ha by lia. clear - Ha RAI RAn; lia. }
        split.
        { unfold SchedRepSU.sched_repSU, VmRep.aef_cells.
          destruct (ge_d2_sched d n ((nb, (pp, n)) :: DState.d_blocks d)) as [ES EC]. rewrite ES, EC, ge_d2_alloc.
          pose proof HSCH as (HC1 & HC2 & HC3 & (rest0 & LR0 & HC4)).
          assert (HSO : forall a, SchedRepSU.sched_fpSU a -> ~ (DUSImg.PAEF_BLOCK + 8 <= a < DUSImg.PAEF_BLOCK + 12) ->
                          mF (wa a) = m (wa a)).
          { intros a Hs Ht. pose proof (GzCallConcU.gzc_sched_apart_tsysU a Hs) as NT. unfold GzCallP.gz_tsys in NT.
            pose proof (GzCallConcU.gzc_sched_belowU _ Hs) as SB.
            apply (F_ARM a ltac:(clear - SB AH; lia)).
            - right. left. unfold SchedRepSU.sched_fpSU, DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT in Hs. split; [clear - Hs; lia|].
              unfold RMalloc_iface.ralloc_static.
              try unfold RMallocRep.RLIBC; try unfold RMallocRep.RCTX; try unfold RMallocRep.RERRNO;
              try unfold RMallocRep.RSSP_GUARD; try unfold RMallocRep.RGOT_SSP.
              clear - Hs; lia.
            - intros Hw. apply (HPX a ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. right. right. exact Hs.
            - intros Hw. apply (HPX a ltac:(clear - Hw; lia)). unfold GzCallP.gz_xsys. right. right. exact Hs.
            - exact Ht.
            - intros Hw. apply NT. right. exact Hw. }
          split.
          { apply (GzRepsCFrame.rw_cells_agree_pw m mF _ _ HC1). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
            apply HSO; [unfold SchedRepSU.sched_fpSU; left; clear - Ha; lia| clear - Ha; lia]. }
          split.
          { apply (GzRepsCFrame.rw_cells_agree_pw mG mF _ _ TKG). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
            assert (Ha' : 0 <= a < 2^64) by (unfold DUSImg.PAEF_BLOCK in Ha; clear - Ha; lia).
            assert (NX : ~ GzCallP.gz_xsys AddrUS.d_fabsent SchedRepSU.sched_fpSU (wz RMallocRep.RATP) a -> False).
            { intros NX. apply NX. unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU. right. right. left. clear - Ha; lia. }
            rewrite (AGMF a Ha').
            - destruct (HPM a Ha') as [EGM _]; [| exact EGM].
              right. left. unfold DUSImg.PAEF_BLOCK in Ha. split; [clear - Ha; lia|].
              unfold RMalloc_iface.ralloc_static.
              try unfold RMallocRep.RLIBC; try unfold RMallocRep.RCTX; try unfold RMallocRep.RERRNO;
              try unfold RMallocRep.RSSP_GUARD; try unfold RMallocRep.RGOT_SSP.
              clear - Ha; lia.
            - intros Hw. exact (NX (HPX a ltac:(clear - Hw; lia))).
            - unfold DUSImg.PAEF_BLOCK in Ha. clear - Ha HATL AL; lia.
            - unfold DUSImg.PAEF_BLOCK in Ha. clear - Ha RAI RAn; lia. }
          split.
          { apply (GzRepsCFrame.rw_cells_agree_pw m mF _ _ HC3). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
            apply HSO; [unfold SchedRepSU.sched_fpSU; left; clear - Ha; lia| clear - Ha; lia]. }
          exists rest0. split; [exact LR0|].
          apply (GzRepsCFrame.rw_cells_agree_pw m mF _ _ HC4). intros a Ha. cbn [cells_size csize] in Ha. znat_in2 Ha.
          apply HSO; [unfold SchedRepSU.sched_fpSU; right; clear - Ha; lia|].
          clear - Ha. unfold DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT in *. lia. }
        intros k Hk. left. right. exact Hk.
      -
        cbn [map fst]. constructor; [| exact HND].
        intros Hin. apply in_map_iff in Hin. destruct Hin as ([x e] & Ex & Hx). cbn [fst] in Ex. subst x.
        destruct HIDS as (HF & _). rewrite Forall_forall in HF. specialize (HF _ Hx). cbn [fst] in HF. clear - HF HNBv. lia.
      - rewrite ge_d2_alloc. destruct HIDS as (HF & HN). unfold GzCallP.gz_ids_ok.
        rewrite DslBytes.m32_mod. try unfold DslBytes.two32. rewrite Z.mod_small by (clear - HAN0 HANT; lia).
        split.
        + constructor; [cbn [fst]; clear - HNBv; lia|]. eapply Forall_impl; [|exact HF]. intros x Hx. cbv beta in *.
          clear - Hx. lia.
        + cbn [map fst]. constructor; [| exact HN].
          intros Hin. apply in_map_iff in Hin. destruct Hin as ([x e] & Ex & Hx). cbn [fst] in Ex. subst x.
          rewrite Forall_forall in HF. specialize (HF _ Hx). cbn [fst] in HF. clear - HF HNBv. lia. }
    split.
    { unfold GzCallP.gz_bkeep. rewrite ge_d2_blocks. intros x e Hx. left. cbn [ZHooksD.blk_lookup].
      destruct (N.eqb_spec nb x) as [E|_]; [exfalso; exact (FRESHb x e Hx (eq_sym E))| exact Hx]. }
    split; [intros x e k _ _ Hk; right; exact (LibBlkMap.bmap_In _ _ _ _ Hk)|].
    split.
    {
      fold L'.
      assert (AGP0 : forall a, p <= a < p + 248 -> ~ (p + 120 <= a < p + 124) -> ~ (p + 128 <= a < p + 136) ->
                       mF (wa a) = m (wa a))
        by (intros a Ha H1 H2; exact (AGB a k0 HK0 ltac:(clear - Ha HA1 HN1; lia) H1 H2)).
      assert (AWO : forall b0 k a, In b0 (gz_owned g) -> L0 d LBL b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
                      mF (wa a) = m (wa a)).
      { intros b0 k a Hb Hk Hr.
        assert (Hbg : In b0 (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact Hb).
        destruct (HIN b0 Hbg) as (k' & Hk' & Hk'L). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (Hap b0 k Hb Hk) as Hpk.
        apply (AGB a k (in_or_app _ _ _ (or_intror Hk'L)) Hr); clear - Hr Hpk HA1; lia. }
      assert (HLo : forall b0, In b0 (gz_blks g) -> L' b0 = L0 d LBL b0).
      { intros b0 Hb0. apply HL'o. intros E. subst b0. exact (NIB Hb0). }
      pose proof Hrest as (Hpb0 & Hpc0 & _ & Hbuf0 & Hst0).
      exists pa, A, ia, oa, nx, st0, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
      split.
      { exists k0. cbn [gz_self gz_set_msg gz_set_err]. rewrite (HLo _ ltac:(cbn [gz_blks app]; left; reflexivity)).
        split; [exact HL1| split; [exact HA1| exact HN1]]. }
      split.
      { apply (ge_cells_patchM m mF p g err (GzMsg nb msg') A pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                 L2 Hcl); [| exact CEF| exact CMF].
        intros a Ha. apply AGP0; clear - Ha; lia. }
      split; [exact (proj1 (proj2 (proj2 PK)))|]. split; [exact L2|].
      split; [exact (proj1 (proj2 (proj2 (proj2 PK))))|]. split; [exact (proj2 (proj2 (proj2 (proj2 PK))))|].
      split.
      { assert (HMB : Forall (fun c => 0 < c < 256) msg').
        { unfold msg'. apply Forall_app. split; [exact HPB|]. apply Forall_app. split; [repeat constructor; lia| exact HSB]. }
        clear - HRG Herr HMB. revert HRG Herr HMB. unfold ge_pack, gz_ranges, gz_bytes_ok.
        cbn -[gz_u32 gz_s32 gz_s64 gz_posbound]. tauto. }
      split.
      { unfold gzrest. split.
        { destruct Hpb0 as (kq & Hkq & HAq & HNq). exists kq. cbn [gz_path_blk gz_path gz_set_msg gz_set_err].
          rewrite (HLo _ ltac:(cbn [gz_blks app]; right; left; reflexivity)). split; [exact Hkq| split; [exact HAq| exact HNq]]. }
        split.
        { cbn [gz_path gz_set_msg gz_set_err]. apply (GzRepsCFrame.rw_cells_agree_pw m mF pa _ Hpc0). intros a Hr.
          cbn [cells_size csize] in Hr.
          apply (AWO _ kp a (in_owned_path g) HLp). clear - Hr HAp HNp; lia. }
        split.
        { unfold msg_ok. cbn [gz_msg gz_err gz_set_msg gz_set_err]. split; [exact Hne|]. split; [| exact CBN].
          exists KN. split; [exact HL'b| unfold KN; cbn [blk_addr blk_size fst snd]; split; [reflexivity| clear - HNO1'; lia]]. }
        split.
        { intros Hb. destruct (Hbuf0 Hb) as [Hi Ho]. split.
          - apply (GzRepsCFrame.buf_ok_agree_pw m mF _ L' _ _ _ _ Hi).
            + intros b0 s0' E. apply HLo. change (gz_blks g) with (gz_self g :: gz_owned g). right.
              exact (in_owned_in g b0 s0' E).
            + intros b0 s0' k a E Hk Hr. exact (AWO b0 k a (in_owned_in g b0 s0' E) Hk Hr).
          - apply (GzRepsCFrame.buf_ok_agree_pw m mF _ L' _ _ _ _ Ho).
            + intros b0 s0' E. apply HLo. change (gz_blks g) with (gz_self g :: gz_owned g). right.
              exact (in_owned_out g b0 s0' E).
            + intros b0 s0' k a E Hk Hr. exact (AWO b0 k a (in_owned_out g b0 s0' E) Hk Hr). }
        { unfold gz_strm_ok in *. cbn [gz_strm gz_set_msg gz_set_err]. destruct (gz_strm g) as [|z ds|z st1] eqn:Es;
            [exact I| |].
          - destruct Hst0 as [Hd Hk0]. split; [|exact Hk0].
            apply (GzReadFrameU.gz_defrepC_agree m mF _ L' (p + 136) z ds Hd).
            + intros b0 Hb0. apply HLo. change (gz_blks g) with (gz_self g :: gz_owned g). right.
              apply in_owned_strm. rewrite Es. exact Hb0.
            + intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
              * apply AGP0; clear - Hz; lia.
              * assert (Ho : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0).
                exact (AWO b0 k a Ho Hk2 Hr2).
          - apply (GzReadFrameU.gz_infrepC_agree m mF _ L' (p + 136) z st1 Hst0).
            + intros b0 Hb0. apply HLo. change (gz_blks g) with (gz_self g :: gz_owned g). right.
              apply in_owned_strm. rewrite Es. exact Hb0.
            + intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr2)].
              * apply AGP0; clear - Hz; lia.
              * assert (Ho : In b0 (gz_owned g)) by (apply in_owned_strm; rewrite Es; exact Hb0).
                exact (AWO b0 k a Ho Hk2 Hr2). } }
      split; [exact (proj1 PK)|]. split; [exact (proj1 (proj2 PK))|].
      intros b0 k Hb Hk.
      assert (Hb' : nb = b0 \/ In b0 (gz_owned g)).
      { revert Hb. unfold gz_owned, gz_blks. rewrite Em.
        cbn [gz_set_msg gz_set_err gz_self gz_path_blk gz_in gz_out gz_msg gz_strm tl app In].
        rewrite !in_app_iff. cbn [In]. clear. tauto. }
      destruct Hb' as [<-|Hb'].
      - rewrite HL'b in Hk. injection Hk as <-. unfold KN. cbn [blk_addr blk_size fst snd].
        clear - HN0 HA1 HN1. lia.
      - rewrite HLo in Hk by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact Hb').
        exact (Hap b0 k Hb' Hk). }

    fold L'.
    assert (HBS : forall b0, In b0 (gz_blks (gz_set_msg (GzMsg nb msg') (gz_set_err err g))) -> nb = b0 \/ In b0 (gz_blks g)).
    { intros b0. unfold gz_blks. rewrite Em.
      cbn [gz_set_msg gz_set_err gz_self gz_path_blk gz_in gz_out gz_msg gz_strm app In].
      rewrite !in_app_iff. cbn [In]. clear. tauto. }
    unfold gz_in_heap. split; [| split].
    - apply NoDup_ListNoDup. pose proof HNDB as ND. apply NoDup_ListNoDup in ND.
      assert (NIB' : ~ In nb (gz_blks g)) by exact NIB.
      unfold gz_blks in ND, NIB' |- *. rewrite Em in ND, NIB'.
      cbn [gz_set_msg gz_set_err gz_self gz_path_blk gz_in gz_out gz_msg gz_strm app] in ND, NIB' |- *.
      match goal with |- List.NoDup (?a :: ?b :: ?l1 ++ ?l2 ++ nb :: ?l3) =>
        apply (Permutation_NoDup (l := nb :: a :: b :: l1 ++ l2 ++ l3));
        [ rewrite !app_assoc; exact (Permutation_middle (a :: b :: l1 ++ l2) l3 nb)
        | constructor; [exact NIB'| exact ND] ] end.
    - intros b0 Hb0. destruct (HBS b0 Hb0) as [<-|Hb'].
      + exists KN. split; [exact HL'b| left; reflexivity].
      + destruct (HIN b0 Hb') as (k3 & Hk3 & Hk3L). exists k3.
        rewrite HL'o by (intros E; subst b0; exact (NIB Hb')). split; [exact Hk3| right; exact Hk3L].
    - intros b1 b2 k1' k2' Hb1 Hb2 Hk1' Hk2' E.
      assert (NOTL : forall b0 k, In b0 (gz_blks g) -> L0 d LBL b0 = Some k -> blk_id k <> blk_id KN).
      { intros b0 k Hb Hk Eid. destruct (HIN b0 Hb) as (k' & Hk' & Hk'L). rewrite Hk in Hk'. injection Hk' as <-.
        cbn [map] in HNDN. apply NoDup_cons_iff in HNDN. destruct HNDN as [NI _]. apply NI. rewrite <- Eid.
        apply in_map. apply in_or_app. right. exact Hk'L. }
      destruct (HBS b1 Hb1) as [<-|Hb1']; destruct (HBS b2 Hb2) as [<-|Hb2']; [reflexivity| | |].
      + rewrite HL'b in Hk1'. injection Hk1' as <-. rewrite HL'o in Hk2' by (intros E'; subst b2; exact (NIB Hb2')).
        exfalso. exact (NOTL b2 k2' Hb2' Hk2' (eq_sym E)).
      + rewrite HL'b in Hk2'. injection Hk2' as <-. rewrite HL'o in Hk1' by (intros E'; subst b1; exact (NIB Hb1')).
        exfalso. exact (NOTL b1 k1' Hb1' Hk1' E).
      + rewrite HL'o in Hk1' by (intros E'; subst b1; exact (NIB Hb1')).
        rewrite HL'o in Hk2' by (intros E'; subst b2; exact (NIB Hb2')).
        exact (HINJ b1 b2 k1' k2' Hb1' Hb2' Hk1' Hk2' E).
  Qed.
End CaseOk.
