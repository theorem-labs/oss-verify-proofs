(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDriverInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRestoreA GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA DriverCloseDepthA PinnedGzipCloseA LibRepAP SA_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA PenvA ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A49_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof.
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

Module FlushModules.
  Module LibRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.
  Module ImplAKit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.
  Module A_minvA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
  Module LibLawsStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.
  Module ZdRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.
  Module ZiRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.
  Module ZtRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.
  Module ZtInvU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.
  Module PenvA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.
  Module LibRepAP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.
  Module SA_s0kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_s0kit.
End FlushModules.
Import FlushModules.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require ItemDriverModelA ItemWriteCallA ItemEntryA ItemRecoveryA ItemSlotA SA_A45_proof SA_A45_walk SA_A45_sites GzipErrorResultA SA_A44_write.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
Section Call.
  Context {rc : runConstT}.
  Variable RESV : list (Z*Z).
  #[local] Abbreviation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
  #[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation gd := GzRepsCA.gz_defrepCA.
  #[local] Abbreviation gi := GzRepsCA.gz_infrepCA.
  #[local] Abbreviation gr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzRhinvCA.gz_rhinvCA.
  Local Notation Kit := DriverRuntimeKitA.kit.
  Local Notation depth := ItemEntryA.depth.
  Variable compress : PinnedGzipCloseA.compress RESV.
  Variable initialize : PinnedGzipCloseA.initialize RESV.
  Local Notation block_law := (LibLawsStateA.LR_BLKS_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA gd gi gr).
  Local Notation slot_law := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.LR_GZ_REP_LAW_A_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA gd gi gr).
  Variable errors : GzipErrorResultA.either_allocation RESV.
  Theorem run : SA_A45_proof.GZFW45_stmt RESV librep hp AI Kit SA_A45_sites.io45 (ItemSlotA.PS45c librep hp AI) 8.
  Proof.
    intros F FB R d0 d s m c sv zw bs slot e g pv size ni sz na ov t0 t1 t2 a4 a5 a6 a7 s6 s8 s9 s10 t3 t4 t5 t6 FR fc
      CTX (FP & MC & (DF & CELL) & DK & MI & GLOB) (BYTES & BY & NMAX) (AR & GR & MF & DI & CAP)
      ((PV & SI & HK & NN & EE & PW) & HP & HN) GB SR NEQ SE AE K FC.
    pose proof CTX as (OK & ESP & BK & NS & RSV).
    assert (CTX0:SA_A53_state.ctx53 RESV F FB sv) by exact CTX.
    set (n:=Z.of_nat(length bs)) in *.
    assert (NZ:0<=n<=32768) by (change (n<=32768) in NMAX;unfold n in *;lia).
    assert (NR:0<=ni<=32768 /\ size*ni<=n).
    { rewrite NEQ. fold n. destruct (Z.eqb_spec size 0) as [->|S0];[lia|].
      pose proof (Z.div_pos n size ltac:(lia) ltac:(lia)).
      pose proof (Z.mul_div_le n size ltac:(lia)).
      assert (n/size<=32768) by (apply Z.div_le_upper_bound;nia). lia. }
    assert (SR0:0<=sz<2^64 /\ 0<=na<2^64 /\ (2^64<=sz*na \/ sz*na<=n)).
    { rewrite SE,AE. destruct ov; [cbn;lia|]. split;[lia|];split;[lia|];right;lia. }
    destruct SR0 as (T0&T1&PROD).
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & err & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HEAP & LR & _).
    assert (ERR : err=w44 (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in MO;tauto). subst err.
    pose proof (LibLawsStateA.LR_ZTINV_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.tfpA gd gi gr _ _ _ _ _ LR) as ZT.
    assert (ER : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE d) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv in ZT;tauto).
    assert (SC : GzCallInstSA.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in MO;tauto).
    pose proof (SysCellsP.sys_cells_wf _ _ _ _ SC) as SW.
    assert (BUD:d_alloc_n d+32<2^31).
    { destruct AR as ((_ & AR & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ MF);unfold ARM_TICKS_MAX in AR;lia. }
    pose proof (proj2 (proj1 K)) as PIN.
    assert (RT:GzCallInstSA.gzc_rt_cellsA m).
    { eapply DriverRuntimeKitA.runtime;[exact (proj2 K)|exact HEAP|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in MO;tauto. }
    assert (PE:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA R m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in MO;tauto).
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_s0kit.pfx_of_penv R m (proj1 PE) (proj2 PE))) as PREFIX.
    pose proof (GzipRuntimePinA.make_pin _ _ _ _ PIN PREFIX) as RUNTIME.
    pose proof (ItemEntryA.pre librep hp AI RESV F FB R d s m c LA LBL _ sv fc CTX0 FP MO block_law DI BUD RT (proj1 PIN) FC) as PRE.
    assert (HG : h_p (nthN slot (d_h d) h_empty)=Some (ZO_gz g)) by now rewrite EE.
    pose proof (SA_A44_write_pre.write_handle44 librep gd gi gr hp AI F FB R d s m c LA LBL _ slot g pv slot_law MO DI (conj PV (conj SI (conj HG PW)))) as HND. pose proof HND as ((REP & RD & WR) & IH).
    pose proof (GzSlotLeafSA.gzrepA_boundsA gd gi _ _ _ _ REP) as (_ & _ & RG).
    set (ret := w44 SA_A45_walk.SA45_RET_GZFW).
    pose proof write_scio_range44 as (BP & BE & BH).
    pose proof (ItemWriteCallA.call RESV compress initialize errors ret (w44 (ac_s1 F)) (w44 (ac_gp F)) (w44 RATP_A) t0 t1 t2
      (w44 (ac_sp F)) (w44 (ac_s1 F)) (w44 AddrAS.d_sc_io) (w44 sz) (w44 na) (w44 pv) a4 a5 a6 a7
      (w44 FB) (w44 (shadow_of FB)) (w44 (V_A F)) (w44 (FB+176)) s6 (w44 pv) s8 s9 s10 (w44 SHB) t3 t4 t5 t6
      FR fc m (ac_L F) R s d (ac_lb F++LA) LBL (ac_fk(arm_ctxA F FB)) pv g AddrAS.d_sc_io sz na bs (ac_lo F) (ac_ab F)
      ltac:(apply unsigned_lit;lia) (proj1 PV) ltac:(apply unsigned_lit;lia) ltac:(apply unsigned_lit;lia) ltac:(apply unsigned_lit;lia)
      ltac:(intros H;lia) HND) as CALL.
    assert (AC:write_aci44 AI) by (unfold write_aci44;rewrite AInstanceFSA.AI_SA_aci;apply AciRowsSA.covb_ok;vm_compute;reflexivity).
    assert (W:write_rwant44 gr).
    { intros m0 L p gg [INV _] _ _. destruct (GzReadM.gz_rhinv_want gg INV) as [[_ HW] _]. change (2*GzStateS.gz_want gg<=536805376);lia. }
    specialize (CALL ltac:(intros MODE L;split;[exact BP|];split;[exact BYTES|];split;[change (sz*na<=n);lia|];split;[exact BY|];
      split;[apply write_scio_kept44;assumption|];split;[apply SA_A44_write.scio_hull44;lia|];split;[eapply write_scio_asan44;[exact FP|exact GLOB|lia]|];
      intros x XX;exact (write_scio_apart44 AI F FB R (psa_m s) m LA LBL d pv g gd gi HEAP REP x ltac:(unfold n in *;lia)))
      ltac:(intro small; replace AddrAS.d_sc_io with (AddrAS.d_sc_io+0) by lia; eapply GzipDriverInputA.staged; [exact HEAP|lia|change (0+sz*na<=32768);lia])
      ltac:(intros WM LEN;pose proof (write_sum44 d g (di_wf d DI) GB);unfold GzBoundS.gz_sum,GzStateS.GZ_OFF_MAX in *;lia)
      (write_want44 gd gi gr _ _ _ _ _ W HND) PREFIX PIN PRE).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    - unfold SA_A45_proof.mFW45. rewrite <-SE,<-AE.
      eapply (ItemDriverModelA.items RESV g bs sz na d slot s R);[exact T0|exact T1|exact PROD|exact NZ|exact BY|
      intro WM;exact (proj1 (proj2 (WR WM)))|exact (proj1 RG)|exact GB|exact DI|exact ER|exact SW|exact HG|exact (proj1 (block_law _ _ _ _ _ LR))|exact BUD|exact CALL].
    - intros [[r g'] dx] sx Rx msx (POST & RF & ZE & SO & TICK & RC & MODE & LOW & GROW & EN).
      destruct POST as (q0 & q1 & q2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & Fx & fcx & mx & Lx & EQ & PC & BLOCK & KEEP & HND').
      subst msx. pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & iv & ovv & ao & pd1 & pd2 & zr1 & zr2 & SELF & _).
      pose proof (proj1 HND') as HINV.
      assert (RUN:GzBoundS.gz_runU (d_steps dx) g').
      { assert (DS:d_steps dx=d_steps d) by (rewrite ZE;reflexivity). rewrite DS. replace (d_steps d) with (d_steps d-1+1) by lia.
        eapply GzBoundS_proof.gz_runU_step;eauto;pose proof (ArmKitPA.mf_stepsA _ _ _ MF);pose proof (proj1 GR);lia. }
      assert (BUD':0<=d_alloc_n dx<2^31) by (pose proof (vw_alloc_n _ (di_wf _ DI));lia).
      assert (DP:0<depth /\ depth<=ARM_STACK_A-SA_DS_FRAME) by (split;[apply Z.ltb_lt|apply Z.leb_le];vm_compute;reflexivity).
      assert (UA:exists junk,rw_cells psegsAS mx AddrAS.d_sc_io [CB 0 junk]).
      { exists []. assert (B:0<=AddrAS.d_sc_io<=2^64) by (split;apply Z.leb_le;vm_compute;reflexivity).
        split;[split;[repeat split|apply Mem.bytes_at_nil;exact B]|].
        change (Mem.wr_at psegsAS mx AddrAS.d_sc_io 0). unfold Mem.wr_at;split;[lia|];split;[lia|intros;lia]. }
      pose proof (GzipRestoreA.restore F FB R Rx d dx s sx m mx c LA LBL Lx slot g g' pv depth fcx
        (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) pv g) 8 0 sv OK ESP BK FP NS DF DK MO DI SI ltac:(now rewrite EE) HG PW SELF IH RF ZE BUD' SO EN MODE RUN HINV KEEP
        (fun a H=>or_introl H) ltac:(lia) UA (proj1 DP) ltac:(lia)) as REST.
      assert (CP:ltac:(let T:=type of REST in lazymatch T with ?P -> _ => exact P end)).
      { destruct PC as [BODY TAIL];split;[|exact TAIL];
        destruct BODY as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & [NRT EXTRA] & LAST);
        unfold GzCallA.gz_dpostA;repeat (first [assumption|split]). }
      specialize (REST CP).
      pose proof (ItemRecoveryA.held F FB R Rx d dx s sx m mx c LA LBL Lx slot g g' pv depth fcx
        (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) pv g) 8 0 sv zw OK ESP BK FP NS DF DK MO DI SI ltac:(now rewrite EE) HG PW SELF IH RF ZE BUD' SO EN MODE RUN HINV KEEP
        (fun a H=>or_introl H) ltac:(lia) UA (proj1 DP) ltac:(lia) CP CELL) as CELLX.
      destruct REST as (FPX & MCX & DFX & DKX & PRES & DIN & DIX).
      assert (DH:d_h dx=d_h d) by (rewrite ZE;reflexivity).
      assert (STORE:sd_h dx (set_nthN slot (d_h dx) {|h_kind:=K_GZ;h_p:=Some (ZO_gz g');h_n:=h_n e|})=GzSlotUpdatesA.store dx slot g').
      { unfold GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;now rewrite DH,EE. }
      split;[exact (proj1 (proj1 PC))|]. exists fcx,mx. split.
      { exists ret,q0,q1,q2,b1,b2,b3,b4,b5,b6,b7,q3,q4,q5,q6,Fx.
        assert (RA:ret_pc ret=ret) by (apply bv_eq; vm_compute;reflexivity). now rewrite RA. }
      split;[exact (proj1 (proj2 PC))|].
      split;[exact RC|].
      split;[exact PRES|]. split.
      { split;[exact AR|]. split;[exact GR|]. split;[|exact (conj DIX CAP)].
        apply (ArmKitPA.mf_transA 0 8 d0 d dx MF);try lia.
        pose proof (ArmKitPA.mf_pcA _ _ _ MF);constructor;try solve [exact TICK|rewrite ZE;reflexivity|rewrite ZE;cbn;lia|rewrite ZE;exists [];reflexivity]. rewrite ZE. change (d_pc d <= d_pc d <= d_fe d). split;[lia|]. pose proof (di_wf _ DI) as WF;destruct WF;lia. }
      unfold ItemSlotA.PS45c. split;[exact CELLX|]. rewrite STORE. split;[exact DIN|]. split;[exact SI|]. split;[exact PV|]. split.
      + rewrite (GzSlotUpdatesA.get_stored _ _ _ DIX SI); reflexivity.
      + exists c; exact (conj FPX (conj MCX (conj DFX (conj DKX PW)))).
  Qed.
End Call.
