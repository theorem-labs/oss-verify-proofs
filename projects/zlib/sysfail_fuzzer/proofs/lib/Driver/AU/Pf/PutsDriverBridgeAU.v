(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPuts Require Spec Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrGzipAU GzHeapCloseAU PutsCallAU PutsArenaAU
  PutsReadAU PutsDriverModelAU MessageStringAU SlotStringCallAU GzipPrintfEntryAU WriterDirectAU GzipRuntimePinAU GzArmCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzSlotLeafSA GzRhinvCAU LibRepAP LibLawsStateA LibRepA A_strlenA PinnedGzipCloseAU DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzPutSAU GzWriteSAU LibRepFullA GzRepsCAU ZtRepA GzStateKeepAU StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A47_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation gr := GzRhinvCAU.gz_rhinvCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi gr).
Local Notation block_law := (Laws.LR_BLKS_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA gd gi gr).
Local Notation slot_law := (Lib.LR_GZ_REP_LAW_A_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA gd gi gr).
Local Notation prefix := GzPutArmsS.cstr_before_nul.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Definition depth := GzPutSAU.GZPUTS_DEPTH_AU GzStackDepthsSA.DEFL_STACK_SA GzStackDepthsSA.TMALLOC_STACK_SA
  GzStackDepthsSA.FREE_STACK_SA TrampSysStmt2SAU.WRITE_DEPTH_A GzStackDepthsSA.GZERROR_STACK_SA GzStackDepthsSA.MEMSET_STACK_SA
  GzStackDepthsSA.MEMCPY_STACK_SA StrErrorStmtSAU.STRERROR_DEPTH_AU GzStackDepthsSA.ERRNO_STACK_SA 4096.
Section Caller.
Context {rc : runConstT}.
Variables (resv : list (Z*Z)) (F : actxA) (FB : Z) (R : footprint44) (d : ds44) (s : PStateA) (m : mem) (c : vmc).
Variables (sv : list word) (slot : N) (e : DslState.handle zobj) (g : g44) (p a : Z) (cs : list Z).
Variables (id : AsanCtrl.aptr) (base : Z) (tail lib : list blk44).
Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Let first := (id,base,16+zlength cs).
Let arena := first::tail.
Let fk := ac_fk (arm_ctxA F FB).
Let err := w44 (zt_errno (d_t d)).
Let str := prefix cs.
Let n := zlength str.
Local Notation native_post := (@GzWriteSAU.gz_w_postAU rc (C.gzc_AHEAPA AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).
Let post := native_post depth handle ra (w44 (ac_s1 F)) (w44 (ac_gp F)) (w44 RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  (ac_L F) (ac_lb F++arena) lib fk (ac_lo F) (ac_ab F) p m R g d.
Definition returned (res : (Z*g44)*ds44) sx Rx ms :=
  let '((r,gx),dx) := res in let stored := GzSlotUpdatesA.store dx slot gx in let mx := ms_mem ms in
  post res sx Rx ms /\ GzStateS.gz_s32 r /\ d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+8 /\ GzArmCallSAU.zlift_exitA d dx /\
  dinv dx /\ dinv stored /\ h_p (nthN slot (d_h stored) h_empty)=Some(ZO_gz gx) /\ nthN slot (pws c) 0=p /\
  fpA F Rx /\ MemInvAc DriverAstrRepAU.rep HP AI (arm_ctxA F FB) Rx stored sx mx c /\
  (exists lo mid,dframeA F FB lo mid sv mx) /\ dfkA FB mx /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
  rw_cells psegsAUS mx a [CB (length cs) (to_bytes cs)] /\
  (0<=n<2^64 /\ exists slack,A_strlenA.strlen_okA Rx mx (ac_s1 F) a (map (Z_to_bv 8) str) slack).
Theorem run (service : GzipPuts.Spec.contract (GzipPuts.Combined.image resv))
  t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  SAU_A53_state.ctx53 resv F FB sv -> fpA F R -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  O.MemInvAo DriverAstrRepAU.rep HP AI (arm_ctxA F FB) R d s m c arena lib err ->
  ShadowGzipHandle.source d c slot e g p -> dinv d -> 1<=d_steps d -> GzBoundS.gz_runU (d_steps d-1) g -> d_alloc_n d+32<2^31 ->
  a=base+16 -> 0<a<2^64 -> rw_cells psegsAUS m a [CB (length cs) (to_bytes cs)] ->
  Forall (fun b=>0<=b<256) cs -> In 0 cs -> zlength cs<=32769 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> frm0 fc -> bv_unsigned ra mod 2=0 ->
  impl R (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0 (PutsDriverModelAU.model g GzPutArmsS.GZ_ADDR_ANY str) d) s returned
    (MS (mkR ra (w44 (ac_s1 F)) (w44 (ac_gp F)) (w44 RATP_A) t0 t1 t2 s0 s1 (w44 p) (w44 a) a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (w44 AddrAUS.f_gzputs) fc None m (seg_rom psegsAUS)).
Proof.
  intros (ok & stack & block & len & reserve) fp frame fake strong src inv steps prior space address positive cells bytes nul width kit flags aligned.
  pose proof src as (pv & sl & number & kind & payload & selected & ptr). rewrite <-selected in kind,payload.
  pose proof strong as (_ & _ & _ & _ & _ & heap0 & [library format] & _).
  pose proof (GzHeapCloseAU.change_rep DriverAstrRepAU.rep LR _ _ _ _ _ _ _ _ _ strong library) as opened.
  pose proof (GzipPrintfEntryAU.runtime_pin F FB R d s m c arena lib err opened kit) as pin.
  assert (rt:C.gzc_rt_cellsA m) by (unfold O.MemInvAo in opened;repeat first [exact (proj1 opened)|apply proj2 in opened]).
  pose proof (SAU_A44_write_pre.write_handle44 LR gd gi gr HP AI F FB R d s m c arena lib err slot g p slot_law opened inv
    (conj pv (conj sl (conj payload ptr)))) as hand. pose proof hand as ((rep & rd & wr) & ih).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzSlotLeafSA.gzrepA_boundsA gd gi _ _ _ _ rep) as (_ & _ & ranges).
  pose proof rep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & iv & ovv & ao & pd1 & pd2 & zr1 & zr2 & self & _).
  assert (bound:n+1<=zlength cs) by (unfold n,str,zlength;pose proof (S_A47_lib.cstr_len47 cs nul);lia).
  assert (size:0<=n<=32768) by (unfold n,zlength in *;lia).
  pose proof (S_A47_lib.cstr_bytes47 cs bytes) as ascii. fold str in ascii.
  assert (octets:Forall (fun b=>0<=b<256) str) by (eapply Forall_impl;[|exact ascii];cbn;intros;lia).
  pose proof (PutsArenaAU.prefix_data m a cs cells nul) as data.
  set (blocks:=GzCallAU.gz_blocksA (ac_lb F++arena) lib fk).
  assert (heap:Heap.AHEAP AI (ac_L F) R (psa_m s) blocks m) by (unfold blocks,GzCallAU.gz_blocksA;rewrite <-app_assoc;exact heap0).
  assert (live:forall libs,In (GzCallAU.to_ablockS first) (GzCallAU.gz_blocksA (ac_lb F++arena) libs fk))
    by (intros libs;apply in_or_app;left;apply in_map;apply in_or_app;left;apply in_or_app;right;now left).
  assert (range:forall x,a<=x<a+zlength cs -> LibBlkMapA.ab3_addr first<=x<LibBlkMapA.ab3_addr first+LibBlkMapA.ab3_size first)
    by (unfold first,LibBlkMapA.ab3_addr,LibBlkMapA.ab3_size;cbn [fst snd];intros;lia).
  assert (kept:GzCallAU.gz_str_keptA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA
    (C.gzc_aclientA AI) blocks (w44 (ac_s1 F)) (w44 RATP_A) a (zlength cs)).
  { intros x ix. split.
    - apply (C.gzc_aclient_heapA AI _ _ _ first (live lib)). apply range;lia.
    - apply (C.gzc_aheap_off_xsysA AI _ _ _ _ _ _ _ heap (live lib)). apply range;lia. }
  assert (apart:forall x,a<=x<a+zlength cs -> ~GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g x).
  { intros x ix. apply (PutsArenaAU.apart _ _ _ _ _ _ _ _ first d p g heap self x). exact (range x ix). }
  assert (string_data:MessageStringAU.string_data R m a str).
  { eapply (PutsReadAU.arena_string _ _ _ _ _ id base (16+zlength cs));[exact heap|exact (live lib)|lia|lia| |exact ascii]. now rewrite map_app in data. }
  assert (hull:WriterDirectAU.gwdA_hull C.gzc_glob_shzA (C.gzc_aclientA AI) a n).
  { intros img. pose proof (Heap.AI_block_bounds AI _ _ _ _ _ _ heap (live lib)) as [above _]. change (AddrAUS.img_hi<=base) in above. lia. }
  assert (want:write_rwant44 gr).
  { intros m0 L pp gg [I0 _] _ _. destruct (GzReadM.gz_rhinv_want gg I0) as [[_ H] _]. change (2*GzStateS.gz_want gg<=536805376);lia. }
  assert (D:0<depth /\ depth<=ARM_STACK_A-SAU_DS_FRAME) by (split;[apply Z.ltb_lt|apply Z.leb_le];vm_compute;reflexivity).
  assert (align:ac_s1 F mod 16=0) by (pose proof (proj1 ok);unfold SAU_DS_FRAME in stack;Z.div_mod_to_equations;lia).
  pose proof (GzArmCallSAU.minv_gz_call_preA resv LR HP AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA (fun _ H=>H)
    F FB R d s m c arena lib err (ac_s1 F) depth GzPutSAU.GZPUTS_TICKS_AU ra fc ok stack fp opened
    (fun m0 d0 ps la lb L=>proj2 (block_law m0 d0 ps la lb L)) inv ltac:(change (d_alloc_n d+26<2^31);lia)
    reserve (proj1 D) ltac:(lia) (Z.le_refl _) align aligned flags (GzCallAU.gz_locale_pin_okA _ _ _ _ (proj1 pin))) as pre.
  assert (pre':write_prekit44 AI resv depth GzPutSAU.GZPUTS_TICKS_AU (ac_L F) R m s d (ac_lb F++arena) lib fk ra
    (w44 (ac_s1 F)) (w44 RATP_A) fc (ac_lo F) (ac_ab F)).
  { unfold write_prekit44, GzCallAU.gz_call_preA, GzCallAU.gz_dpreA in *. destruct pre as [(he & lb & nd & aux & ab & sys & ep & sc & lo & mi & rt0 & glob & sz & sw & fp0 & er) xp]. split;[|exact xp]. repeat first [assumption|split]. }
  pose proof (GzipPuts.Combined.lower resv service ra (w44 (ac_s1 F)) (w44 (ac_gp F)) (w44 RATP_A) t0 t1 t2 s0 s1 (w44 p) (w44 a) a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m (ac_L F) R s d (ac_lb F++arena) lib fk p g a str (ac_lo F) (ac_ab F)
    ltac:(apply unsigned_lit;lia) ltac:(lia) ltac:(apply unsigned_lit;lia) ltac:(change (n<2^31);lia) hand ltac:(lia) data ascii
    ltac:(exists first;split;[apply in_or_app;right;now left|unfold first,LibBlkMapA.ab3_addr,LibBlkMapA.ab3_size;cbn [fst snd];change (base<=a /\ a+n+1<=base+(16+zlength cs));lia])
    ltac:(intros x h;change (a<=x<a+(n+1)) in h;apply kept;lia) hull (PutsArenaAU.buffer R m a str string_data) ltac:(intros x h;change (a<=x<a+n+1) in h;apply apart;lia)
    ltac:(pose proof (write_sum44 d g (di_wf d inv) prior);change (GzStateS.gz_pos g+GzStateS.gz_skip g+GzStateS.gz_have g+n<=GzStateS.GZ_OFF_MAX);unfold GzBoundS.gz_sum,GzStateS.GZ_OFF_MAX in *;lia)
    (write_want44 gd gi gr _ _ _ _ _ want hand) pin pre') as native.
  pose proof (Laws.LR_ZTINV_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA gd gi gr _ _ _ _ _ library) as target.
  assert (errno:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ZT_ERRNO_RANGE d) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv in target;tauto).
  assert (sys:C.gzc_sys_cellsA m (zt_sys (d_t d))) by (unfold O.MemInvAo in opened;tauto).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (PutsDriverModelAU.facts_from resv g a GzPutArmsS.GZ_ADDR_ANY str d slot s R);[exact size|exact octets|
    intro wm;exact (proj1 (proj2 (wr wm)))|exact (proj1 ranges)|exact prior|exact inv|exact errno|exact (SysCellsP.sys_cells_wf _ _ _ _ sys)|exact payload|
    exact (proj1 (block_law _ _ _ _ _ library))|exact space|exact native].
  - intros [[r gx] dx] sx Rx ms (public & filed & exit & stdout & ticks & signed & mode & low & grow & en).
    split;[exact public|]. destruct public as (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & frx & fx & mx & lib' & -> & pc & _ & keep & hnd).
    change (ms_mem (MS _ _ _ _ _ mx _)) with mx.
    assert (run:GzBoundS.gz_runU (d_steps dx) gx).
    { assert (ds:d_steps dx=d_steps d) by (rewrite exit;reflexivity). rewrite ds. replace (d_steps d) with (d_steps d-1+1) by lia. exact (GzBoundS_proof.gz_runU_step (d_steps d-1) g gx ltac:(lia) prior low grow). }
    assert (alloc:0<=d_alloc_n dx<2^31) by (pose proof (vw_alloc_n _ (di_wf _ inv));lia).
    assert (io:exists b,rw_cells psegsAUS mx AddrAUS.d_sc_io [CB 0 b]).
    { exists []. assert (base_io:0<=AddrAUS.d_sc_io<=2^64) by (split;apply Z.leb_le;vm_compute;reflexivity).
      split;[split;[repeat split|apply Mem.bytes_at_nil;exact base_io]|]. change (Mem.wr_at psegsAUS mx AddrAUS.d_sc_io 0). unfold Mem.wr_at;split;[lia|];split;[lia|intros;lia]. }
    pose proof (DriverAstrGzipAU.restore F FB R Rx d dx s sx m mx c arena lib lib' slot g gx p depth fx
      (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g) 8 0 sv ok stack block fp len frame fake strong inv sl kind payload ptr
      self ih filed exit alloc stdout en mode run (proj1 hnd) keep (fun x h=>or_introl h) ltac:(lia) io (proj1 D) ltac:(lia)) as restore.
    assert (basic:ltac:(let T:=type of restore in lazymatch T with ?P -> _ => exact P end)).
    { destruct pc as [body rest]. split;[|exact rest].
      destruct body as (f1 & f2 & f3 & f4 & f5 & f6 & f7 & f8 & f9 & f10 & f11 & [runtime extra] & last).
      unfold GzCallAU.gz_dpostA;repeat first [assumption|split]. }
    destruct (restore basic) as (fp' & mem' & frame' & fake' & saved & valid & inv').
    assert (same:forall x,a<=x<a+zlength cs -> mx (Mem.wa x)=m (Mem.wa x) /\ (wview psegsAUS m (Mem.wa x)<>None -> wview psegsAUS mx (Mem.wa x)<>None)).
    { intros x inside. pose proof pc as ((_ & _ & _ & _ & hx & _ & unchanged & _) & _). destruct (kept x inside) as [client sys_off].
      pose proof (Heap.AI_block_bounds AI _ _ _ _ _ _ heap (live lib)) as (_ & _ & ceiling).
      change (base+(16+zlength cs)<=ATOP) in ceiling. pose proof (@ATOP_hi rc).
      exact (unchanged x ltac:(lia) client ltac:(intros [touch|hit];[exact (apart x inside touch)|exact (sys_off hit)])). }
    assert (retained:rw_cells psegsAUS mx a [CB (length cs) (to_bytes cs)]).
    { eapply GzStateKeepAU.rw_cells_agree_wkA;[exact cells| |];intros x inside;cbn [cells_size csize] in inside;rewrite Nat.add_0_r in inside;change (a<=x<a+zlength cs) in inside;
      [apply (proj2 (same x ltac:(lia)))|apply (proj1 (same x ltac:(lia)))]. }
    assert (scan:exists slack,A_strlenA.strlen_okA Rx mx (ac_s1 F) a (map (Z_to_bv 8) str) slack).
    { apply (SlotStringCallAU.ready_with DriverAstrRepAU.rep F FB Rx (GzSlotUpdatesA.store dx slot gx) sx mx c a str ok stack fp' mem').
      pose proof pc as ((_ & _ & _ & _ & hx & _) & _).
      eapply (PutsReadAU.arena_string _ _ _ _ _ id base (16+zlength cs));[exact hx|exact (live lib')|lia|lia| |exact ascii].
      pose proof (PutsArenaAU.prefix_data mx a cs retained nul) as final. now rewrite map_app in final. }
    split;[exact signed|]. split;[exact ticks|]. split;[exact exit|]. split;[exact inv'|]. split;[exact valid|].
    split;[rewrite (GzSlotUpdatesA.get_stored _ _ _ inv' sl);reflexivity|]. split;[exact ptr|].
    split;[exact fp'|]. split;[exact mem'|]. split;[exact frame'|]. split;[exact fake'|].
    split;[exact saved|]. split;[exact retained|]. split;[change (0<=n<2^64);lia|exact scan].
Qed.
End Caller.
