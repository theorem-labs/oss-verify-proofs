(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPuts Require Spec Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Export SA_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRestoreA GzSlotUpdatesA GzipRuntimePinA MessageStringA WriterDirectA
  PutsDriverA PutsDriverWalkA PutsStringA PutsSlotA PutsAfterA PutsCallA PutsEntryA PutsDriverModelA PutsArenaA PutsReadA SlotStringCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA PinnedGzipCloseA LibRepAP SA_s0kit
  GzSlotLeafSA GzRhinvCA LibRepA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA ZliftSRefileA GzRepsCA LibRepFullA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A47_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
Import ListNotations.
Local Open Scope Z_scope.

Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.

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
  Local Notation depth := PutsEntryA.depth.
  Variable service : GzipPuts.Spec.contract (GzipPuts.Asan.image RESV).
  Local Notation block_law := (Laws.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi gr).
  Local Notation slot_law := (Lib.LR_GZ_REP_LAW_A_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi gr).
  Theorem run : PutsDriverA.GZPUTS47_stmt RESV librep hp AI Kit (PutsStringA.CS47c librep hp AI) PutsAfterA.slot 0 8.
  Proof.
    intros F FB R d0 d s m c sv slot e g pv a cs t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 FR fc
      (OK & ESP & BK & AL & NS & RSV) (FP & MC & DF & DK & MI & GLOB) (AR & GR & MF & DI & CAP & NB) handles_before
      (PV & SI & NN & HK & HP & EE & PW) ADDR (id & base & tail & LBL & err & A & MO & arena & cells & bytes & nul & width) K FC.
    set (first:=(id,base,16+zlength cs)). set (LA:=first::tail). fold first LA in MO.
    set (str:=GzPutArmsS.cstr_before_nul cs). set (n:=zlength str).
    assert (CTX0:SA_A53_state.ctx53 RESV F FB sv) by exact (conj OK (conj ESP (conj BK (conj NS RSV)))).
    assert (N:n+1<=zlength cs) by (unfold n,str,zlength;pose proof (S_A47_lib.cstr_len47 cs nul);lia).
    assert (NZ:0<=n<=32768) by (unfold n,zlength in *;lia).
    pose proof (S_A47_lib.cstr_bytes47 cs bytes) as ascii. fold str in ascii.
    assert (octets:Forall (fun x=>0<=x<256) str) by (eapply Forall_impl;[|exact ascii];cbn;intros;lia).
    pose proof (PutsArenaA.prefix_data m _ cs cells nul) as data. rewrite <-A in data. fold str in data.
    pose proof MO as (_ & _ & _ & _ & _ & HEAP & LR & _).
    assert (ERR : err=w44 (zt_errno (d_t d))) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAo in MO;tauto). subst err.
    pose proof (Laws.LR_ZTINV_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi gr _ _ _ _ _ LR) as ZT.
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
    pose proof (PutsEntryA.pre librep hp AI RESV F FB R d s m c LA LBL _ sv fc CTX0 FP MO block_law DI BUD RT (proj1 PIN) FC) as PRE.
    assert (HG : h_p (nthN slot (d_h d) h_empty)=Some (ZO_gz g)) by now rewrite EE.
    pose proof (SA_A44_write_pre.write_handle44 librep gd gi gr hp AI F FB R d s m c LA LBL _ slot g pv slot_law MO DI (conj PV (conj SI (conj HG PW)))) as HND. pose proof HND as ((REP & RD & WR) & IH).
    pose proof (GzSlotLeafSA.gzrepA_boundsA gd gi _ _ _ _ REP) as (_ & _ & RG).
    assert (GB:GzBoundS.gz_runU (d_steps d-1) g).
    { rewrite (ArmKitPA.mf_stepsA _ _ _ MF). apply (proj2 GR slot g SI). now rewrite <-handles_before. }
    set (ret:=w44 PutsDriverWalkA.SA47_RET_GZPS).
    set (fk:=ac_fk (arm_ctxA F FB)).
    set (blocks:=GzCallA.gz_blocksA (ac_lb F++LA) LBL fk).
    assert (heap:Heap.AHEAP AI (ac_L F) R (psa_m s) blocks m).
    { unfold blocks,GzCallA.gz_blocksA. rewrite <-app_assoc. exact HEAP. }
    assert (live:forall libs,In (GzCallA.to_ablockS first) (GzCallA.gz_blocksA (ac_lb F++LA) libs fk)).
    { intros libs. apply in_or_app;left;apply in_map. apply in_or_app;left;apply in_or_app;right;now left. }
    assert (range:forall x,a<=x<a+n+1 -> LibBlkMapA.ab3_addr first<=x<LibBlkMapA.ab3_addr first+LibBlkMapA.ab3_size first).
    { unfold first,LibBlkMapA.ab3_addr,LibBlkMapA.ab3_size;cbn [fst snd];intros;lia. }
    assert (kept:GzCallA.gz_str_keptA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
      (GzCallInstSA.gzc_aclientA AI) blocks (w44 (ac_s1 F)) (w44 RATP_A) a (n+1)).
    { intros x ix. split.
      - apply (GzCallInstSA.gzc_aclient_heapA AI _ _ _ first (live LBL)). apply range;lia.
      - apply (GzCallInstSA.gzc_aheap_off_xsysA AI _ _ _ _ _ _ _ heap (live LBL)). apply range;lia. }
    pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & iv & ovv & ao & pd1 & pd2 & zr1 & zr2 & SELF & _).
    assert (apart:forall x,a<=x<a+n+1 -> ~GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) LBL) pv g x).
    { intros x ix. apply (PutsArenaA.apart _ _ _ _ _ _ _ _ first d pv g heap SELF x). exact (range x ix). }
    assert (string_data:MessageStringA.string_data R m a str).
    { eapply (PutsReadA.arena_string _ _ _ _ _ id base (16+zlength cs));[exact heap|exact (live LBL)|lia|lia| |exact ascii].
      now rewrite map_app in data. }
    assert (hull:WriterDirectA.gwdA_hull GzCallInstSA.gzc_glob_shzA (GzCallInstSA.gzc_aclientA AI) a n).
    { intros img. pose proof (Heap.AI_block_bounds AI _ _ _ _ _ _ heap (live LBL)) as [above _].
      change (AddrAS.img_hi<=base) in above. lia. }
    assert (W:write_rwant44 gr).
    { intros m0 L p gg [INV _] _ _. destruct (GzReadM.gz_rhinv_want gg INV) as [[_ HW] _]. change (2*GzStateS.gz_want gg<=536805376);lia. }
    pose proof (GzipPuts.Asan.lower RESV service ret (w44 (ac_s1 F)) (w44 (ac_gp F)) (w44 RATP_A) t0 t1 t2
      (w44 (ac_sp F)) (w44 (ac_s1 F)) (w44 pv) (w44 a) a2 a3 a4 a5 a6 a7 (w44 FB) (w44 (shadow_of FB)) (w44 (V_A F))
      (w44 (FB+144)) (w44 pv) (w44 a) s8 s9 s10 (w44 SHB) t3 t4 t5 t6 FR fc m (ac_L F) R s d (ac_lb F++LA) LBL fk pv g a str (ac_lo F) (ac_ab F)
      ltac:(apply unsigned_lit;lia) ltac:(lia) ltac:(apply unsigned_lit;lia) ltac:(change (n<2^31);lia) HND ltac:(lia) data ascii
      ltac:(exists first;split;[apply in_or_app;right;now left|unfold first,LibBlkMapA.ab3_addr,LibBlkMapA.ab3_size;cbn [fst snd];change (base<=a /\ a+n+1<=base+(16+zlength cs));lia])
      kept hull (PutsArenaA.buffer R m a str string_data) apart
      ltac:(pose proof (write_sum44 d g (di_wf d DI) GB);change (GzStateS.gz_pos g+GzStateS.gz_skip g+GzStateS.gz_have g+n<=GzStateS.GZ_OFF_MAX);unfold GzBoundS.gz_sum,GzStateS.GZ_OFF_MAX in *;lia)
      (write_want44 gd gi gr _ _ _ _ _ W HND) RUNTIME PRE) as CALL.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
    - unfold PutsDriverA.mPS47.
      eapply (PutsDriverModelA.facts_from RESV g a GzPutArmsS.GZ_ADDR_ANY str d slot s R);[exact NZ|exact octets|
      intro WM;exact (proj1 (proj2 (WR WM)))|exact (proj1 RG)|exact GB|exact DI|exact ER|exact SW|exact HG|exact (proj1 (block_law _ _ _ _ _ LR))|exact BUD|].
      exact CALL.
    - intros [[r g'] dx] sx Rx msx (POST & RF & ZE & SO & TICK & RC & MODE & LOW & GROW & EN).
      destruct POST as (q0 & q1 & q2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & Fx & fcx & mx & Lx & EQ & PC & BLOCK & KEEP & HND').
      subst msx.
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

      destruct REST as (FPX & MCX & DFX & DKX & PRES & DIN & DIX).
      assert (DH:d_h dx=d_h d) by (rewrite ZE;reflexivity).
      assert (STORE:sd_h dx (set_nthN slot (d_h dx) {|h_kind:=K_GZ;h_p:=Some (ZO_gz g');h_n:=h_n e|})=GzSlotUpdatesA.store dx slot g').
      { unfold GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;now rewrite DH,EE. }
      assert (scan:PutsDriverA.scan_ready F Rx mx a cs).
      { split;[change (0<=n<2^64);lia|].
        apply (SlotStringCallA.ready F FB Rx (GzSlotUpdatesA.store dx slot g') sx mx c a str OK ESP FPX MCX).
        pose proof PC as ((_ & _ & _ & _ & hx & _ & same & _) & _).
        eapply (PutsReadA.arena_string _ _ _ _ _ id base (16+zlength cs));[exact hx|exact (live Lx)|lia|lia| |exact ascii].
        change (bytes_at psegsAS mx a (map (Z_to_bv 8) str ++ map (Z_to_bv 8) [0])). rewrite <-map_app. eapply Lib.bytes_at_agreeL;[exact data|].
        intros x inside. rewrite length_map,length_app,Nat2Z.inj_add in inside. change (a<=x<a+(n+1)) in inside.
        destruct (kept x ltac:(lia)) as [client sys].
        pose proof (Heap.AI_block_bounds AI _ _ _ _ _ _ heap (live LBL)) as (_ & _ & ceiling).
        change (base+(16+zlength cs)<=ATOP) in ceiling. pose proof (@ATOP_hi rc).
        exact (proj1 (same x ltac:(lia)
          client ltac:(intros [touch|hit];[exact (apart x ltac:(lia) touch)|exact (sys hit)]))). }
      split;[exact (proj1 (proj1 PC))|]. exists fcx,mx. split.
      { exists ret,q0,q1,q2,b1,b2,b3,b4,b5,b6,b7,q3,q4,q5,q6,Fx.
        assert (RA:ret_pc ret=ret) by (apply bv_eq; vm_compute;reflexivity). now rewrite RA. }
      split;[exact (proj1 (proj2 PC))|].
      split;[exact RC|].
      split;[exact PRES|]. split.
      { split;[exact AR|]. split;[exact GR|]. split;[|exact (conj DIX (conj CAP NB))].
        apply (ArmKitPA.mf_transA 0 8 d0 d dx MF);try lia.
        pose proof (ArmKitPA.mf_pcA _ _ _ MF);constructor;try solve [exact TICK|rewrite ZE;reflexivity|rewrite ZE;cbn;lia|rewrite ZE;exists [];reflexivity]. rewrite ZE. change (d_pc d <= d_pc d <= d_fe d). split;[lia|]. pose proof (di_wf _ DI) as WF;destruct WF;lia. }
      split;[exact scan|]. unfold PutsAfterA.slot,PutsSlotA.PS47c. rewrite STORE.
      split;[exact DIN|]. split;[exact SI|]. split;[exact PV|]. split.
      + rewrite (GzSlotUpdatesA.get_stored _ _ _ DIX SI);reflexivity.
      + split;[exists c;exact (conj FPX (conj MCX (conj DFX (conj DKX PW))))|exact I].
  Qed.
End Call.
