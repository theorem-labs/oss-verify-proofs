(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Walk Cells SysStep RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA GzBoundS GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame ArmStmtSA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzRepsCA GzCallA GzCallInstSA GzReadSA GzReadSAW2 LibRepFullA ZtRepA ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA LibLawsStateA GzRhinvCA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcIdleA GzipGetcReadTraceA GzipFreadReplayA GzipRestoreA GzSlotUpdatesA
  GzipFreadDriverA GzipFreadInvokeA GzipFreadBufferedSiteA GzipGetcEffectSiteA GzipFreadSpillA GzipGetcCallerA WriterHandleA.
Import ListNotations. Local Open Scope Z_scope.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.

Module Opened := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module Laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rh := GzRhinvCA.gz_rhinvCA.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipFreadModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadStaticCallA GzipGetcInvokeA GzipFreadOperationA GzipFreadCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzDpostSeqA GzStateKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunCPf GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import FP ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadRequestsA GzipGetcRegistrationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFreadRetryInvokeA GzipFreadRejectInvokeA GzipRuntimePinA GzipLocaleA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFpZone AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AFpZoneSA SA_s0kit.
Module Buffered := GzipFreadBufferedSiteA.
Local Open Scope Z_scope.
Module Driver := GzipFreadDriverA.
Module Op := GzipFreadOperationA.
Module Call := GzipFreadCallA.
Module C := GzCallInstSA.
Local Notation image := psegsAS.
Local Notation io := AddrAS.d_sc_io.
Local Notation ret := (wz (AddrAS.f_dsl_step+0x4afc)).
Local Notation ticks := GzReadPW2.GZREAD_TICKS_W.
Local Notation X d lib p g len := (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.in_buf io len a).
Definition ordinary g size items := gz_mode g=GZ_READ /\ gz_again g=0 /\
  (GzReadM.gz_serious g=false \/ 0<gz_have g) /\ 0<size<=16 /\ 0<items<=4096.
Section Site.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition domain D F d m g size items := Op.read_runtime resv F d m g /\ ordinary g size items /\
  GzipGetcInvokeA.conditions g /\ GzipReadStaticCallA.at_handle resv (D-64) g (size*items).
Definition positive D F d m g size items := Op.read_runtime resv F d m g /\ gz_mode g=GZ_READ /\
  0<size<=16 /\ 0<items<=4096 /\ GzipGetcInvokeA.conditions g /\
  ((gz_again g=0 /\ (GzReadM.gz_serious g=false \/ 0<gz_have g) /\ GzipReadStaticCallA.at_handle resv (D-64) g (size*items)) \/
    (gz_again g<>0 /\ GzStackDepthsSA.GZERROR_STACK_SA<=D-64 /\ GzipReadStaticCallA.at_handle resv (D-64) (gz_error_m g 0 None None) (size*items))).
Definition bounded_for (child:Z->gzst->Z->Prop) D F d m g size items := Op.read_runtime resv F d m g /\ gz_mode g=GZ_READ /\
  0<=size<=16 /\ 0<=items<=4096 /\ GzipGetcInvokeA.conditions g /\
  ((0<size*items /\ gz_again g=0 /\ (GzReadM.gz_serious g=false \/ 0<gz_have g) /\ child (D-64) g (size*items)) \/
    (gz_again g<>0 /\ GzStackDepthsSA.GZERROR_STACK_SA<=D-64 /\ (0<size*items -> child (D-64) (gz_error_m g 0 None None) (size*items)))).
Definition bounded := bounded_for (GzipReadStaticCallA.at_handle resv).
Definition bounded_pinned := bounded_for (GzipReadStaticCallA.at_handle_pinned resv).
Definition rejected D F d m g size items := Op.read_runtime resv F d m g /\ gz_mode g=GZ_READ /\
  GzStackDepthsSA.GZERROR_STACK_SA<=D-64 /\ (gz_again g=0 -> GzReadM.gz_serious g=false \/ 0<gz_have g) /\ 2^64<=size*items.
Theorem read_selected D : 64<D<=ARM_STACK_A-SA_DS_FRAME ->
  Driver.callee_when resv (fun F d m g size items=>bounded_pinned D F d m g size items \/ rejected D F d m g size items).
Proof.
  intros depth F FB R d s m c sv idx e g p ov size items a4 a5 a6 a7 rr re t0 t1 t2 t3 t4 t5 t6 fr fc
    ok stack block fp length_sv mem frame fake inv src frm
    cases shape spills.
  assert (run:Op.read_runtime resv F d m g) by (destruct cases as [[? _]|[? _]];assumption).
  destruct run as ((reserved & cursor & slack & _ & kit) & steps & prior & cap & absent).
  assert (mode:gz_mode g=GZ_READ) by (destruct cases as [[_ [? _]]|[_ [? _]]];assumption).
  assert (sw:0<=size<2^64 /\ 0<=items<2^64) by (destruct ov;lia).
  assert (item_range:size*items<=32768 \/ 2^64<=size*items) by (destruct ov;[right;destruct shape as [-> ->];apply Z.leb_le;reflexivity|left;lia]).
  set (len:=if ov then 0 else size*items).
  assert (extent:0<=len<=32768) by (unfold len;destruct ov;nia).
  assert (ordinary_status:gz_again g=0 -> GzReadM.gz_serious g=false \/ 0<gz_have g).
  { destruct cases as [(_ & _ & _ & _ & _ & [(pos & idle & yes & child)|(retry & _)])|(_ & _ & _ & yes & _)];tauto. }
  pose proof src as (pv & slot & number & kind & payload & selected & ptr). rewrite <-selected in kind,payload.
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & hand).
  destruct (GzipGetcEffectSiteA.environment F FB R d s m c sv g 0 length_sv inv ltac:(lia) la lib opened steps prior cap absent)
    as [bound dpre].
  destruct (GzipGetcCallerA.ready resv F FB R d s m c la lib ret fc D ticks ok stack fp opened inv ltac:(lia)
    ltac:(unfold GzReadPW2.GZREAD_TICKS_W,ARM_TICKS_MAX in *;lia) frm eq_refl reserved
    ltac:(exists m;split;[exact kit|apply ASpPresSA.presFA_refl])) as [pre _].
  assert (sbuf:sbufs_cellsA m) by (unfold Opened.MemInvAo in opened;tauto).
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (Laws.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ library) as [perm _].
  destruct dpre as (file & wf & errno).
  set (returned:=fun (r:((Z*list Z)*gzst)*DS) sx Rx ms=>let '(((v,bs),gx),dx):=r in
    exists i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 frx fx mm lib',
    ms=MS (arm_regsSA F FB (wz (FB+256)) ret (wz (ac_gp F)) (wz RATP_A) i0 i1 i2 (wz v) y1 y2 y3 y4 y5 y6 y7
      (wz p) (wz (Z.b2z ov)) (wz (if ov then 0 else size)) rr re (wz items) i3 i4 i5 i6) frx (ret_pc ret) fx None mm (seg_rom image) /\
    GzipGetcIdleA.native_post D (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
      (X d lib p g len) (ac_lo F) m sx dx mm lib' fx (ac_ab F) Rx /\ GzCallA.gz_lkeepA d dx lib lib' /\
    GzStateBlkA.gz_in_heapA (table dx lib') gx lib' /\
    (gz_mode gx=GZ_READ -> GzReadSAW2.rd_hpostW2A gd gi snd p (bs,gx) mm (table dx lib')) /\
    GzReadSA.buf_bytesA io bs mm /\ (exists b,rw_cells image mm io [CB (Z.to_nat len) b]) /\
    v=Z.of_nat (length bs)/size /\ Z.of_nat (length bs)<=len).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  - assert (zero_retry:size*items=0 -> gz_again g<>0).
    { destruct cases as [(_ & _ & _ & _ & _ & [(pos & _)|(retry & _)])|(_ & _ & _ & _ & high)];intros z;lia. }
    eapply (GzipFreadReplayA.lift_selected resv R m d lib p g size items idx s _ returned);
      try solve [eassumption|lia|unfold ARM_TICKS_MAX in slack;lia].
    assert (pin:GzipRuntimePinA.pin image AciLocaleSA.LOCP_SA m (wz RATP_A)).
    { apply GzipRuntimePinA.make_pin.
      - exact (GzipLocaleA.pin0_after (arm_ctxA F FB) (winArmSA F FB) m m (ASpPresSA.presFA_refl AI _ _ m) (proj1 kit)).
      - assert (env:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA R m) by (unfold Opened.MemInvAo in opened;tauto).
        exact (proj1 (SA_s0kit.pfx_of_penv R m (proj1 env) (proj2 env))). }
    unfold arm_regsSA. destruct ov.
    + destruct cases as [(_ & _ & small & _)|(_ & _ & deep & ordinary & high)];[lia|]. cbn in len,returned |- *.
      eapply (GzipFreadRejectInvokeA.run resv D (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) (ac_lo F) (ac_ab F)
        p g size items);try solve [eassumption|lia|nia].
      intros gx dx sx Rx i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 frx fx mm lib' post keep hand'.
      unfold returned,arm_regsSA. exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,frx,fx,mm,lib'.
      split;[reflexivity|]. split;[exact post|]. split;[exact keep|]. split;[exact (proj2 hand')|].
      split.
      { intro mode'. destruct ((proj1 (proj2 (proj1 hand'))) mode') as (rh' & wq & ui & wb & copy).
        exact (conj (conj (proj1 (proj1 hand')) rh') (conj wq (conj ui copy))). }
      assert (empty:rw_cells image mm io [CB 0 []]).
      { split;[split;[cbn;tauto|apply bytes_at_nil;split;apply Z.leb_le || apply Z.ltb_lt;reflexivity]|].
        unfold wr_at. split;[change (0<=io);apply Z.leb_le;reflexivity|].
        split;[change (io+0<=2^64);apply Z.leb_le;reflexivity|]. intros j within;cbn in within;lia. }
      split;[exact empty|]. split;[now exists []|]. split;[destruct size;reflexivity|change (0<=0);lia].
    + destruct cases as [(_ & _ & small & nitems & cond & route)|(_ & _ & _ & _ & high)];[|lia].
      cbn in len,returned |- *. unfold len in *.
      destruct route as [(pos & idle & status & child)|(retry & deep & child)].
      * assert (sw':0<size<=16 /\ 0<items<=4096) by (unfold len in pos;nia). destruct sw' as [sw' iw'].
        eapply (GzipFreadInvokeA.public_pinned resv F D (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) (ac_lo F) (ac_ab F)
          p g size items);try solve [eassumption|lia|exact (conj file (conj wf errno))].
        intros bs gx dx sx Rx i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 frx fx mm lib' post keep own blocks rep data ids window upper.
        unfold returned,arm_regsSA. exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,frx,fx,mm,lib'.
        repeat first [reflexivity|eassumption|solve [intros _;assumption]|split].
      * eapply (GzipFreadRetryInvokeA.request_pinned resv F D (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) (ac_lo F) (ac_ab F)
          p g size items);try solve [eassumption|lia|exact (conj file (conj wf errno))].
        -- intros Rx grew. change (fpA (arm_ctxA F FB) Rx). eapply AFpZoneSA.fpA_fpk_minvc;
              [exact (actx_site_pushA F FB ok block)|exact mem|exact grew|exact fp].
        -- intros bs gx dx sx Rx i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 frx fx mm lib' post keep own rep data window upper.
           unfold returned,arm_regsSA. exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,frx,fx,mm,lib'.
           repeat first [reflexivity|eassumption|solve [intros _;assumption]|split].
  - intros [[[v bs] gx] dx] sx Rx ms (call & filed & exit & so & count & err & low & grow & mode' & wb & octets).
    destruct call as (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & frx & fx & mm & lib' &
      -> & post & keep & own & rep & data & window & val & upper).
    pose proof (GzipGetcReadTraceA.returned_handle dx lib' mm p bs gx (rep mode') own wb) as updated.
    pose proof (proj1 hand) as ((pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & self & _) & _).
    assert (run:GzBoundS.gz_runU (d_steps dx) gx).
    { assert (ds:d_steps dx=d_steps d) by (rewrite exit;reflexivity). rewrite ds. replace (d_steps d) with (d_steps d-1+1) by lia.
      exact (GzBoundS_proof.gz_runU_step (d_steps d-1) g gx ltac:(lia) prior low grow). }
    assert (alloc:0<=d_alloc_n dx<2^31) by (pose proof (vw_alloc_n _ (di_wf _ inv));unfold ARM_TICKS_MAX in slack;lia).
    destruct (GzipRestoreA.restore F FB R Rx d dx s sx m mm c la lib lib' idx g gx p D fx (X d lib p g len) 9 len sv
      ok stack block fp length_sv frame fake opened inv slot kind payload ptr self (proj2 hand) filed exit alloc so err ltac:(congruence)
      run (proj1 updated) keep (fun a h=>h) ltac:(lia) window ltac:(lia) ltac:(lia)
      (GzipGetcIdleA.basic_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ post)) as (fp' & mem' & frame' & fake' & saved & valid & inv').
    assert (dh:d_h dx=d_h d) by (rewrite exit;reflexivity).
    assert (same:ShadowGzipHandle.store idx (DslState.h_n e) gx dx=GzSlotUpdatesA.store dx idx gx)
      by (unfold ShadowGzipHandle.store,GzSlotUpdatesA.store,ZliftSRefileA.gz_refile_h;rewrite dh,selected;reflexivity).
    rewrite <-same in mem',valid.
    assert (spill:forall a off,0<=off<=80 -> rw_cells image m (ac_s1 F+off) [C8 a] -> rw_cells image mm (ac_s1 F+off) [C8 a]).
    { intros a off ofs old. destruct (GzipFreadSpillA.bounds F R off ok stack fp ofs) as (wordsp & _ & _ & hi).
      pose proof ok as (_ & above & room & _). pose proof (@ATOP_lo rc).
      assert (agree:forall x,ac_s1 F+off<=x<ac_s1 F+off+8 ->
        mm (wa x)=m (wa x) /\ (wview image m (wa x)<>None -> wview image mm (wa x)<>None)).
      { intros x inside. eapply (GzDpostSeqA.gz_call_post_stk_sameA image (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI) (C.gzc_apresA AI)
          C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA
          C.gzc_glob_shzA (C.gzc_aclientA AI) (C.gzc_apres_clientA AI) (C.gzc_aclient_aboveA AI) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x post).
        - rewrite wa_unsigned by lia;lia.
        - lia.
        - intros [touch|io'].
          + destruct (WriterHandleA.hnd_fp_blkA gd gi _ p g lib m x (proj1 (proj1 hand)) (proj2 hand) touch) as (b & member & range).
            pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ (proj1 (proj1 pre))
              ltac:(apply in_or_app;left;apply in_map,in_or_app;right;exact member)) as (_ & _ & below).
            change (LibBlkMapA.ab3_addr b+LibBlkMapA.ab3_size b<=ATOP) in below. unfold ARM_STACK_A,SA_DS_FRAME in *;lia.
          + unfold GzReadP.in_buf in io'. assert (base:io+32768<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
            unfold ARM_STACK_A,SA_DS_FRAME in *;lia.
        - intros hit. pose proof (C.gzc_xsys_belowA _ hit). unfold ARM_STACK_A,SA_DS_FRAME in *;lia. }
      eapply GzStateKeepA.rw_cells_agree_wkA;[exact old| |];intros x inside;change (ac_s1 F+off<=x<ac_s1 F+off+8) in inside.
      - exact (proj2 (agree _ inside)).
      - exact (proj1 (agree _ inside)). }
    assert (vnonneg:0<=v) by (rewrite val;destruct (Z.eq_dec size 0) as [->|neq];[rewrite Z.div_0_r;lia|apply Z.div_pos;lia]).
    assert (used:0<=v*size<=Z.of_nat (length bs)).
    { destruct (Z.eq_dec size 0) as [->|neq];[nia|]. pose proof (Z.div_mod (Z.of_nat (length bs)) size ltac:(lia)).
      pose proof (Z.mod_pos_bound (Z.of_nat (length bs)) size ltac:(lia)). nia. }
    unfold Call.returned. exists 9,c,mm,fx,frx,ret,y1,y2,y3,y4,y5,y6,y7,rr,re,i0,i1,i2,i3,i4,i5,i6.
    replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity).
    split;[reflexivity|]. split;[exact (proj1 (proj2 post))|]. split;[nia|]. split;[exact (proj1 (proj1 post))|].
    split;[exact fp'|]. split;[exact mem'|]. split;[exact frame'|]. split;[exact fake'|]. split;[exact saved|].
    split;[eapply GzipRestoreA.model_frame;[exact exit|exact count|exact cursor|lia]|].
    split;[lia|]. split;[exact valid|]. split;[rewrite same,GzSlotUpdatesA.get_stored by assumption;reflexivity|]. split;[exact ptr|]. split.
    + destruct spills as (it & sz & note). split;[intro normal;apply spill;[lia|apply it;exact normal]|].
      split;[intro normal;apply spill;[lia|apply sz;exact normal]|apply spill;[lia|exact note]].
    + intros _ _. cbv zeta. set (n:=Z.to_nat (v*size)).
      assert (amount:Z.of_nat (length (firstn n bs))=v*size) by (rewrite firstn_length_le;unfold n;lia).
      split;[exact amount|]. split;[unfold zlength;lia|]. split;[apply GzCompRunCPf.Forall_firstn_c;exact octets|].
      apply rw_cells_bytes_at in data. cbn [cells_bytes cbytes] in data;rewrite app_nil_r in data.
      rewrite <-(firstn_skipn n bs) in data. unfold to_bytes in data |- *. rewrite map_app in data. exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) data)).
Qed.
Theorem read_bounded_pinned D : 64<D<=ARM_STACK_A-SA_DS_FRAME -> Driver.callee_when resv (bounded_pinned D).
Proof.
  intros depth. unfold Driver.callee_when. intros until fc. intros ok sp block fp len mem frame fake inv src form domain shape spills.
  eapply (read_selected D depth);try eassumption;now left.
Qed.
Theorem read_bounded D : 64<D<=ARM_STACK_A-SA_DS_FRAME -> Driver.callee_when resv (bounded D).
Proof.
  intros depth. unfold Driver.callee_when. intros until fc.
  intros ok stack block fp len mem frame fake inv src frm (runtime & mode & sw & iw & cond & route) shape spills.
  eapply (read_bounded_pinned D depth);try eassumption.
  split;[exact runtime|]. split;[exact mode|]. split;[exact sw|]. split;[exact iw|]. split;[exact cond|].
  destruct route as [(pos & idle & status & child)|(retry & deep & child)].
  - left. split;[exact pos|]. split;[exact idle|]. split;[exact status|]. now apply GzipReadStaticCallA.add_runtime.
  - right. split;[exact retry|]. split;[exact deep|]. intro pos. now apply GzipReadStaticCallA.add_runtime,child.
Qed.
Theorem read_positive D : 64<D<=ARM_STACK_A-SA_DS_FRAME -> Driver.callee_when resv (positive D).
Proof.
  intros depth. unfold Driver.callee_when. intros until fc.
  intros ok sp block fp len mem frame fake inv src frm (run & mode & sw & iw & cond & cases) shape spills.
  eapply (read_bounded D depth);try eassumption. split;[exact run|]. split;[exact mode|]. split;[lia|]. split;[lia|]. split;[exact cond|].
  destruct cases as [idle|(retry & fits & ready)];[left;split;[nia|exact idle]|right;auto].
Qed.
Theorem read D : 64<D<=ARM_STACK_A-SA_DS_FRAME -> Driver.callee_when resv (domain D).
Proof.
  intros depth. unfold Driver.callee_when. intros until fc.
  intros ok sp block fp len mem frame fake inv src frm (run & (mode & again & status & sw & iw) & valid & child) shape spills.
  eapply (read_positive D depth);try eassumption.
  exact (conj run (conj mode (conj sw (conj iw (conj valid (or_introl (conj again (conj status child)))))))).
Qed.
Definition eligible g size items := ordinary g size items /\ GzipGetcInvokeA.conditions g.
Lemma eligible_cases g size items : eligible g size items \/ ~eligible g size items.
Proof.
  unfold eligible,ordinary.
  destruct (GzipGetcRegistrationA.conditions_cases g);[|right;tauto].
  destruct (Z.eq_dec (gz_mode g) GZ_READ);[|right;tauto].
  destruct (Z.eq_dec (gz_again g) 0);[|right;tauto].
  destruct (Z_lt_dec 0 size),(Z_le_dec size 16);try (right;intuition lia).
  destruct (Z_lt_dec 0 items),(Z_le_dec items 4096);try (right;intuition lia).
  destruct (GzReadM.gz_serious g),(Z_lt_dec 0 (gz_have g));intuition (try congruence;lia).
Qed.
Theorem remaining D (depth:64<D<=ARM_STACK_A-SA_DS_FRAME)
    (child:forall g size items, eligible g size items -> size*items<=32768 -> ~Buffered.available g size items ->
      GzipReadStaticCallA.at_handle resv (D-64) g (size*items))
    (other:Driver.callee_when resv (fun F d m g size items=>Op.read_runtime resv F d m g /\
      GzipFreadRequestsA.active g size items /\ ~Buffered.available g size items /\ ~eligible g size items)) :
  Driver.Driver.operation resv 40%N.
Proof.
  apply Buffered.remaining_read. unfold Driver.callee_when. intros until fc.
  intros ok stack block fp len mem frame fake inv src frm (run & active & outside) shape spills.
  destruct (eligible_cases g size items) as [yes|no].
  - destruct yes as [ord cond].
    eapply (read D depth);try eassumption. split;[exact run|]. split;[exact ord|]. split;[exact cond|].
    apply child;[exact (conj ord cond)|destruct overflow;unfold ordinary in ord;lia|exact outside].
  - eapply other;try eassumption. exact (conj run (conj active (conj outside no))).
Qed.
End Site.
