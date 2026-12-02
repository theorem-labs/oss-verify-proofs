(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrGzipAU DriverAstrWriteLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FlushModelAU FlushCallAU FlushEntryAU FlushSlotAU SAU_A49_proof SAU_A49_walk GzipRestoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverCloseDepthA PinnedGzipCloseAU LibRepAP SAU_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A49_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU LibRepA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A44_io.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU LocPin0SAU ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PublicWriteCallAU GzipPrintShadowAU WriterDirectAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module FlushModules.
  Module LibRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
  Module ImplAKit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
  Module A_minvA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
  Module LibLawsStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
  Module ZdRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
  Module ZiRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
  Module ZtRepA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
  Module ZtInvU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.
  Module PenvA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.
  Module LibRepAP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
  Module SAU_s0kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SAU_s0kit.
End FlushModules.
Import FlushModules.

Section Call.
  Context {rc : runConstT}.
  Variable RESV : list (Z*Z).
  #[local] Abbreviation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
  #[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
  #[local] Abbreviation AI := (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation gd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA.
  #[local] Abbreviation gi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA.
  #[local] Abbreviation gr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzRhinvCAU.gz_rhinvCA.
  Local Notation Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit.
  Local Notation depth := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth.
  Variable compress : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PinnedGzipCloseAU.compress RESV.
  Variable initialize : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PinnedGzipCloseAU.initialize RESV.
  Local Notation block_law := DriverAstrWriteLawsAU.blocks.
  Local Notation slot_law := DriverAstrWriteLawsAU.slot.
  Theorem run : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A49_proof.FLUSH49_stmt RESV librep hp AI Kit (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FlushSlotAU.PS49c librep hp AI) 16.
  Proof.
    intros F FB R d0 d s m c sv slot e g pv fl t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 FR fc
      CTX (FP & MC & DF & DK & MI & GLOB) (AR & GR & MF & DI & CAP) (PV & SI & HN & HK & HE & EE & PW & GB) FL K FC.
    pose proof CTX as (OK & ESP & BK & F64 & NS & RSV).
    assert (CTX0:SAU_A53_state.ctx53 RESV F FB sv) by exact (conj OK (conj ESP (conj BK (conj NS RSV)))).
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & err & MO).
    pose proof MO as (_ & _ & _ & _ & _ & HEAP & LR & _).
    assert (ERR : err=w44 (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto). subst err.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.LR_ZTINV_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA gd gi gr _ _ _ _ _ (proj1 LR)) as ZT.
    assert (ER : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE d) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv in ZT;tauto).
    assert (SC : GzCallInstSAU.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto).
    pose proof (SysCellsP.sys_cells_wf _ _ _ _ SC) as SW.
    assert (BUD:d_alloc_n d+32<2^31).
    { destruct AR as ((_ & AR & _) & _). pose proof (ArmKitPA.mf_alloc_nA _ _ _ MF);unfold ARM_TICKS_MAX in AR;lia. }
    pose proof (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original _ K)) as PIN.
    assert (RT:GzCallInstSAU.gzc_rt_cellsA m).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto. }
    assert (PE:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA R m) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in MO;tauto).
    pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SAU_s0kit.pfx_of_penv R m (proj1 PE) (proj2 PE))) as PREFIX.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipRuntimePinAU.make_pin _ _ _ _ PIN PREFIX (proj2 K)) as RUNTIME.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FlushEntryAU.pre librep hp AI RESV F FB R d s m c LA LBL _ sv fc CTX0 FP MO block_law DI BUD RT (proj1 PIN) FC) as PRE.
    assert (HG : h_p (nthN slot (d_h d) h_empty)=Some (ZO_gz g)) by now rewrite EE.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A44_write_pre.write_handle44 librep gd gi gr hp AI F FB R d s m c LA LBL _ slot g pv slot_law MO DI (conj PV (conj SI (conj HG PW)))) as ((REP & RD & WR) & IH).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzSlotLeafSA.gzrepA_boundsA gd gi _ _ _ _ REP) as (_ & _ & RG).
    set (ret := w44 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A49_walk.SA49_RET_GZFL).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FlushCallAU.call RESV compress initialize (ac_L F) R ret (w44 (ac_s1 F)) (w44 (ac_gp F)) (w44 RATP_A) t0 t1 t2 (w44 (ac_sp F))
      (w44 (ac_s1 F)) (w44 pv) (w44 fl) a2 a3 a4 a5 a6 a7 (w44 FB) (w44 (shadow_of FB)) (w44 FB) (w44 (FB+112))
      (w44 pv) (w44 fl) s8 s9 s10 (w44 (V_A F)) t3 t4 t5 t6 FR fc m s d (ac_lb F++LA) LBL (ac_fk(arm_ctxA F FB)) pv g fl (ac_lo F) (ac_ab F)
      (SU_A49_proof.signed_lit49 fl ltac:(lia)) ltac:(unfold GzStateS.gz_s32;lia) RUNTIME) as CALL.
    assert (ARG:bv_unsigned (w44 pv)=pv) by (apply unsigned_lit;lia).
    specialize (CALL (conj ARG (conj (proj1 PV) (conj REP (conj IH (conj (fun H=>proj1 (RD H)) (conj WR PRE))))))).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FlushModelAU.flush_lift RESV g fl d slot s R);[intro WM;exact (proj1 (proj2 (WR WM)))|exact (proj1 RG)|exact GB|exact DI|exact ER|exact SW|exact HG|exact (proj1 (block_law _ _ _ _ _ LR))|exact BUD|exact CALL].
    - intros [[r g'] dx] sx Rx msx (POST & RF & ZE & SO & TICK & MODE & LOW & GROW & SAME & RC & EN).
      destruct POST as (q0 & q1 & q2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & Fx & fcx & mx & Lx & EQ & PC & BLOCK & KEEP & REP' & IH' & RD' & WR').
      subst msx. pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 & SELF & _).
      assert (HINV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzLeafStateAU.gz_handle_invA gd gi gr (GzCallAU.gz_whinvA psegsAUS) mx (LibBlkMapA.bmapA (d_blocks dx) Lx) pv g').
      { split;[exact REP'|]. split;[|exact WR']. intro MR. assert (MW:GzStateS.gz_mode g<>GzStateS.GZ_WRITE) by (rewrite <-MODE,MR;discriminate).
        rewrite (SAME MW) in MR |- *. exact (RD MR). }
      assert (RUN:GzBoundS.gz_runU (d_steps dx) g').
      { assert (DS:d_steps dx=d_steps d) by (rewrite ZE;reflexivity). rewrite DS. replace (d_steps d) with (d_steps d-1+1) by lia.
        eapply GzBoundS_proof.gz_runU_step;eauto;pose proof (ArmKitPA.mf_stepsA _ _ _ MF);pose proof (proj1 GR);lia. }
      assert (BUD':0<=d_alloc_n dx<2^31) by (pose proof (vw_alloc_n _ (di_wf _ DI));lia).
      assert (DP:0<depth /\ depth<=ARM_STACK_A-SAU_DS_FRAME) by (split;[apply Z.ltb_lt|apply Z.leb_le];vm_compute;reflexivity).
      assert (UA:exists junk,rw_cells psegsAUS mx AddrAUS.d_sc_io [CB 0 junk]).
      { exists []. assert (B:0<=AddrAUS.d_sc_io<=2^64) by (split;apply Z.leb_le;vm_compute;reflexivity).
        split;[split;[repeat split|apply Mem.bytes_at_nil;exact B]|].
        change (Mem.wr_at psegsAUS mx AddrAUS.d_sc_io 0). unfold Mem.wr_at;split;[lia|];split;[lia|intros;lia]. }
      pose proof (DriverAstrGzipAU.restore F FB R Rx d dx s sx m mx c LA LBL Lx slot g g' pv depth fcx
        (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) pv g) 16 0 sv OK ESP BK FP NS DF DK MO DI SI ltac:(now rewrite EE) HG PW SELF IH RF ZE BUD' SO EN MODE RUN HINV KEEP
        (fun a H=>or_introl H) ltac:(lia) UA (proj1 DP) ltac:(lia)) as REST.
      specialize (REST ltac:(destruct PC as [BODY TAIL];split;[|exact TAIL];
        destruct BODY as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & [NRT EXTRA] & LAST);
        unfold GzCallAU.gz_dpostA;repeat (first [assumption|split]))).
      destruct REST as (FPX & MCX & DFX & DKX & PRES & DIN & DIX).
      assert (DH:d_h dx=d_h d) by (rewrite ZE;reflexivity).
      assert (STORE:sd_h dx (set_nthN slot (d_h dx) {|h_kind:=K_GZ;h_p:=Some (ZO_gz g');h_n:=h_n e|})=GzSlotUpdatesA.store dx slot g').
      { unfold GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;now rewrite DH,EE. }
      split;[exact (proj1 (proj1 PC))|]. exists fcx,mx. split.
      { exists ret,q0,q1,q2,b1,b2,b3,b4,b5,b6,b7,q3,q4,q5,q6,Fx.
        assert (RA:ret_pc ret=ret) by (apply bv_eq; vm_compute;reflexivity). now rewrite RA. }
      split;[exact (proj1 (proj2 PC))|].
      split;[change (-2^31<=r<2^31);destruct RC as [-> | ->];[unfold GzWrite_m.ZW_STREAM_ERROR;lia|pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzSlotLeafSA.gzrepA_boundsA gd gi _ _ _ _ REP') as (_ & _ & RANGES);unfold GzStateS.gz_ranges,GzStateS.gz_s32 in RANGES;tauto]|].
      split;[exact PRES|]. split.
      { split;[exact AR|]. split;[exact GR|]. split;[|exact (conj DIX CAP)].
        apply (ArmKitPA.mf_transA 0 16 d0 d dx MF);try lia.
        pose proof (ArmKitPA.mf_pcA _ _ _ MF);constructor;try solve [exact TICK|rewrite ZE;reflexivity|rewrite ZE;cbn;lia|rewrite ZE;exists [];reflexivity]. rewrite ZE. change (d_pc d <= d_pc d <= d_fe d). split;[lia|]. pose proof (di_wf _ DI) as WF;destruct WF;lia. }
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FlushSlotAU.PS49c. rewrite STORE. split;[exact DIN|]. split;[exact SI|]. split;[exact PV|]. split.
      + rewrite (GzSlotUpdatesA.get_stored _ _ _ DIX SI); reflexivity.
      + exists c; exact (conj FPX (conj MCX (conj DFX (conj DKX PW)))).
  Qed.
End Call.
