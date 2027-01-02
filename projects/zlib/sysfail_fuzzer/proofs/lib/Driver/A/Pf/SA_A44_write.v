(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPublic Require Spec Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDriverInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA LibRepA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Export SA_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A44_io.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA LocPin0SA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintShadowA WriterDirectA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma write_sext44 : forall (sent : bool) n, 0 <= n <= 32768 ->
  bv_unsigned (w44 (if Z.b2z sent =? 0 then n else -2^31)) = GzWriteSA.sext32uA (write_len44 sent n).
Proof.
  intros [] n N; unfold write_len44, GzWriteSA.sext32uA; [vm_compute; reflexivity|].
  cbn [Z.b2z Z.eqb]. rewrite unsigned_lit by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed.
Section Call.
  Context {rc : runConstT}.
  Variable RESV : list (Z*Z).
  #[local] Abbreviation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
  #[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation gd := GzRepsCA.gz_defrepCA.
  #[local] Abbreviation gi := GzRepsCA.gz_infrepCA.
  #[local] Abbreviation gr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzRhinvCA.gz_rhinvCA.
  Hypothesis GZWRITE44 : GzipPublic.Spec.contract (GzipPublic.Asan.image RESV).
  Hypothesis LR_GZ44 : SA_A53_slot.slot_rep53_law librep gr gd gi.
  Hypothesis LR_BLKS44 : write_blocks44 librep.
  Hypothesis ACI_DSLC : write_aci44 AI.
  Hypothesis READ_WANT44 : write_rwant44 gr.

  Lemma scio_hull44 n : 0 <= n <= 32768 ->
    WriterDirectA.gwdA_hull GzCallInstSA.gzc_glob_shzA (GzCallInstSA.gzc_aclientA AI) AddrAS.d_sc_io n.
  Proof.
    intros N _; split.
    - assert (AddrAS.d_sc_io+32768 <= AddrAS.img_hi) by (apply Z.leb_le;vm_compute;reflexivity). lia.
    - intros a R. right;intros mm (_ & _ & SH). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowWrA.shw in SH.
      eapply (InitMem.wr_at_sub _ _ _ _ _ _ SH);
        unfold shadow_of, nshz, A_DSLC_LO, A_DSLC_HI;
        rewrite ?Z2Nat.id by (vm_compute;discriminate);rewrite !Z.shiftr_div_pow2 by lia;
        Z.div_mod_to_equations;lia.
  Qed.
  Theorem sa44_write_call : forall F FB RNG d0 d s m c LA LBL errv sv slot g pv bs sent
      (t0 t1 t2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 : word) FR fc,
    SA_A53_state.ctx53 RESV F FB sv -> fpA F RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo librep hp AI (arm_ctxA F FB) RNG d s m c LA LBL errv ->
    SA_A53_state.room53 d0 0 d -> SA_A53_state.gzslot53 d c slot g pv -> GzBoundS.gz_runU (d_steps d - 1) g ->
    SA_A44_io.IO44 F RNG m bs -> GzipPrintShadowA.prefix_clean m -> LocPin0SA.gz_locale_pin0A psegsAS AciLocaleSA.LOCP_SA m (w44 RATP_A) -> GzCallInstSA.gzc_rt_cellsA m -> frm0 fc ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG (write_model44 RESV g bs sent d) s
      (write_exit44 AI gd gi gr F FB RNG d s m LA LBL slot g pv (Z.of_nat (length bs)) sent s9 s10 s11)
      (MS (arm_regsSA F FB (w44 (FB+192)) (w44 SA_A44_pc.SA44_RET_GZW) (w44 (ac_gp F)) (w44 RATP_A)
        t0 t1 t2 (w44 pv) (w44 SA_A44_pc.SA44_SCIO) (w44 (if Z.b2z sent =? 0 then Z.of_nat (length bs) else -2^31))
        a3 a4 a5 a6 a7 (w44 (Z.of_nat (length bs))) (w44 pv) (w44 (Z.b2z sent)) s9 s10 s11 t3 t4 t5 t6)
        FR (w44 AddrAS.f_gzwrite) fc None m (seg_rom psegsAS)).
  Proof using GZWRITE44 LR_GZ44 LR_BLKS44 ACI_DSLC READ_WANT44.
    intros until fc. intros CTX FP MO ROOM SLOT GR (IO & BY & NMAX) PREFIX PIN RT4 FC.
    pose proof ROOM as (AR & _ & MF & DI). pose proof (di_wf d DI) as WF. pose proof SLOT as (PV & SL & HP & PW).
    pose proof MO as (_ & _ & _ & _ & _ & HE & LR & _).
    pose proof (LibLawsStateA.LR_ZTINV_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.srep_infA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA gd gi gr _ _ _ _ _ LR) as ZT.
    assert (ER : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE d) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv in ZT;tauto).
    assert (GS : glob_shzSA m) by (clear - MO; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in MO; tauto).
    assert (SC : GzCallInstSA.gzc_sys_cellsA m (zt_sys (d_t d))) by (clear - MO; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in MO; tauto).
    pose proof (SysCellsP.sys_cells_wf _ _ _ _ SC) as SW.
    assert (BUD : d_alloc_n d + 32 < 2^31).
    { destruct AR as ((_ & AR & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ MF) as B. unfold ARM_TICKS_MAX in AR; lia. }
    pose proof (write_pre44 librep hp AI RESV F FB RNG d s m c LA LBL errv sv fc CTX FP MO LR_BLKS44 DI BUD RT4 (proj1 PIN) FC) as PRE.
    pose proof (write_handle44 librep gd gi gr hp AI F FB RNG d s m c LA LBL errv slot g pv LR_GZ44 MO DI SLOT) as HND.
    pose proof HND as ((REP & _ & W) & _). pose proof (GzSlotLeafSA.gzrepA_boundsA gd gi _ _ _ _ REP) as (_ & _ & RG).
    set (n := Z.of_nat (length bs)) in *. assert (NZ : 0 <= n <= 32768) by (unfold n in *; lia).
    set (len := write_len44 sent n).
    assert (LEN : 0 <= len < 2^32) by (unfold len, write_len44; destruct sent; [unfold GzWriteArmS.GZW_SENT_LEN|]; lia).
    assert (LGOOD : 0 < len < 2^31 -> len = n) by (unfold len, write_len44; destruct sent; [unfold GzWriteArmS.GZW_SENT_LEN; lia|reflexivity]).
    pose proof write_scio_range44 as (BP & BE & BH).
    assert (READY := GzipPublic.Asan.lower RESV GZWRITE44 (w44 SA_A44_pc.SA44_RET_GZW) (w44 (ac_s1 F)) (w44 (ac_gp F)) (w44 RATP_A)
      t0 t1 t2 (w44 (ac_sp F)) (w44 (ac_s1 F)) (w44 pv) (w44 SA_A44_pc.SA44_SCIO)
      (w44 (if Z.b2z sent =? 0 then n else -2^31)) a3 a4 a5 a6 a7 (w44 FB) (w44 (shadow_of FB)) (w44 (V_A F))
      (w44 (FB+192)) (w44 n) (w44 pv) (w44 (Z.b2z sent)) s9 s10 s11 t3 t4 t5 t6 FR fc m (ac_L F) RNG s d
      (ac_lb F ++ LA) LBL (ac_fk (arm_ctxA F FB)) pv g AddrAS.d_sc_io len bs (ac_lo F) (ac_ab F)
      ltac:(apply unsigned_lit; lia) (proj1 PV) ltac:(apply unsigned_lit; lia) LEN (write_sext44 sent n NZ) HND).
    assert (BUF : forall (_ : GzStateS.gz_mode g = GzStateS.GZ_WRITE) (P : 0 < len < 2^31),
      0 < AddrAS.d_sc_io /\ bytes_at psegsAS m AddrAS.d_sc_io (GzStateP.zbytes bs) /\ Z.of_nat (length bs) = len
      /\ Forall (fun b => 0 <= b < 256) bs /\ GzCallA.gz_str_keptA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA
        GzCallInstSA.gzc_sys_fpA (GzCallInstSA.gzc_aclientA AI) (GzCallA.gz_blocksA (ac_lb F ++ LA) LBL (ac_fk (arm_ctxA F FB)))
        (w44 (ac_s1 F)) (w44 RATP_A) AddrAS.d_sc_io len /\ WriterDirectA.gwdA_hull GzCallInstSA.gzc_glob_shzA (GzCallInstSA.gzc_aclientA AI) AddrAS.d_sc_io len /\ TrampSysStmt2SA.buf_asanA m RNG AddrAS.d_sc_io len
      /\ (forall x, AddrAS.d_sc_io <= x < AddrAS.d_sc_io + len -> ~GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) pv g x)).
    { intros _ P. pose proof (LGOOD P) as NL. rewrite NL. split; [exact BP|]. split; [exact IO|]. split; [reflexivity|]. split; [exact BY|].
      split; [apply write_scio_kept44; assumption|]. split; [apply scio_hull44; lia|]. split; [eapply write_scio_asan44; [exact FP|exact GS|lia]|].
      intros x X. exact (write_scio_apart44 AI F FB RNG (psa_m s) m LA LBL d pv g gd gi HE REP x ltac:(lia)). }
    assert (OFF : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> 0 < len < 2^31 ->
      GzStateS.gz_pos g + GzStateS.gz_skip g + GzStateS.gz_have g + len <= GzStateS.GZ_OFF_MAX).
    { intros _ P. pose proof (write_sum44 d g WF GR). unfold GzBoundS.gz_sum, GzStateS.GZ_OFF_MAX in *. lia. }
    specialize (READY BUF ltac:(intro small; rewrite (LGOOD small); replace AddrAS.d_sc_io with (AddrAS.d_sc_io+0) by lia; eapply GzipDriverInputA.staged; [exact HE|lia|lia]) OFF (write_want44 gd gi gr _ _ _ _ _ READ_WANT44 HND) PREFIX PIN PRE).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    - eapply (write_lift44 RESV g bs sent d slot s RNG); [exact NZ|exact BY| |exact (proj1 RG)|exact GR|exact DI|exact ER|exact SW|exact HP|
        exact (proj1 (LR_BLKS44 _ _ _ _ _ LR))|exact BUD|exact READY].
      intro WM; exact (proj1 (proj2 (W WM))).
    - intros [[r g'] d5] s5 R5 ms5 (POST & RF & ZX & SO & AN & RC & MODE & LOW & SUM).
      destruct POST as (q0 & q1 & q2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & F5 & fc5 & m5 & LBL5 & EQ & PC & BK & LK & HA).
      subst ms5. exists m5,fc5,LBL5. split.
      { exists (w44 SA_A44_pc.SA44_RET_GZW),q0,q1,q2,b1,b2,b3,b4,b5,b6,b7,q3,q4,q5,q6,F5.
        assert (RA : ret_pc (w44 SA_A44_pc.SA44_RET_GZW) = w44 SA_A44_pc.SA44_RET_GZW) by (apply bv_eq; vm_compute; reflexivity).
        rewrite RA; reflexivity. }
      exact (conj (proj1 (proj2 PC)) (conj PC (conj BK (conj LK (conj HA (conj RF (conj ZX (conj SO
        (conj AN (conj RC (conj MODE (conj LOW SUM)))))))))))).
  Qed.
End Call.
