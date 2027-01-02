(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadFacts GzGrowS_proof GzErrorS DslZlibS ZHooksS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPathS GzReadRunPf GzRunS GzRunFacts GzErrorRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzZrC5d SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import AddrAUS DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzCallInstSAU GzOpenSAU GzRepsCAU GzLeafStateAU RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailDiagnosticFactsAU GzipAvailDiagnosticKeepAU
 GzipInflateMessagesAU GzipDecompDiagnosticFrameAU GzipErrorResultAU GzipLookReturnedAU GzipDecompRefillFrameAU
 GzipDecompRefillStepsAU GzipGetcReadTraceAU GzipGetcCallerAU GzipGetcIdleAU GzipRuntimePinAU GzipGetsNativeFetchAU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipFreadErrorLiteralAU.
Import ListNotations. Local Open Scope Z_scope.
Module Steps:=GzipDecompRefillStepsAU.
Module Walk:=Steps.W.
Module N:=Steps.N.
Module E:=GzipDecompDiagnosticFrameAU.
Module C:=GzCallInstSAU.
Local Notation img:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation pre:=GzipGetcCallerAU.pre.
Local Notation post:=GzipGetcIdleAU.native_post.
Local Notation gd:=GzRepsCAU.gz_defrepCA.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation rep:=(GzLeafStateAU.gzrepA gd gi).
Local Notation tab d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation errx d lib p g:=(GzOpenSAU.gz_error_xA (tab d lib) p g).
Local Notation fp d lib p g:=(GzStateBlkA.gzfpA (tab d lib) p g).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA.
Definition returns (keep:bool) site:=if keep then site=560 \/ site=624
                                    else site=412 \/ site=984.
Definition link site:=wz (AddrAUS.f_gz_decomp+site).
Local Notation program g err msg:=(fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzErrorS.gz_error_h hk g err (Some msg)).
Definition history (d dx:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) g h :=
  GzipGetsNativeFetchAU.fresh_blocks d dx /\ DState.d_alloc_n d<=DState.d_alloc_n dx /\
  (exists e message,h=gz_set_errmsg e message g) /\
  (forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b).
Section Diagnostic.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition returned (keep:bool) site D L R m d lb lib fk gp tp top lo B p g cap mid prev saved h gs:=
  let q:=top-160 in
    (fun '(v,dx) sx Rx last=>v=h /\ DState.d_sched32 dx=DState.d_sched32 d /\ DState.d_cfg dx=DState.d_cfg d /\
      DState.d_alloc_n dx=ZHooksS.gs_tick gs /\ DslZlibS.zt_sys (DState.d_t dx)=ZHooksS.gs_sys gs /\
      DslZlibS.zt_errno (DState.d_t dx)=ZHooksS.gs_errno gs /\ GzReadRun.gz_rhinvE h /\ GzReadRun.gz_rdW h /\ history d dx g h /\
      exists u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx libx,
       last=Walk.gdc_at_msAU (AddrAUS.f_gz_decomp+668) p cap (if keep then mid else prev) prev (link site) gp tp
         u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx top /\
       post D (wz q) tp L R lb lib fk (errx d lib p g) lo m sx dx mx libx fc' B Rx /\
       GzCallAU.gz_bkeepA d dx lib (errx d lib p g) /\ GzCallAU.gz_lkeepA d dx lib libx /\
       rep mx (tab dx libx) p h /\ GzStateBlkA.gz_in_heapA (tab dx libx) h libx /\ GzOpenSAU.gz_error_lookup_keepA g d dx /\
       rw_cells img mx q saved /\ N.nrl_fpA Rx 160 top /\
       (forall a,p+160<=a<p+172 -> mx (wa a)=m (wa a)) /\
       (forall bo oo k,gz_out g=Some (bo,oo) -> tab d lib bo=Some k -> forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> mx (wa a)=m (wa a))).


Lemma restrict_to_lib (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) lib g (lb:list (AsanCtrl.aptr*Z*Z)) :
  GzStateBlkA.gz_in_heapA (tab d lib) g (lb++lib) -> GzStateBlkA.gz_in_heapA (tab d lib) g lib.
Proof.
  intros (ids & members & distinct);split;[exact ids|]. split;[|exact distinct].
  intros id found;destruct (members id found) as (k & hit & _). exists k;split;[exact hit|eapply bmapA_In;exact hit].
Qed.

Theorem finish keep site err msg D L R m st d lb lib fk gp tp fr fc top lo B p g cap mid prev saved h gs initial :
  let q:=top-160 in
  returns keep site -> GzGrowS_proof.InE err -> (length msg<=128)%nat ->
  depth<=D -> pre resv D GzOpenS.GZERROR_TICKS L R m st d lb lib fk (link site) (wz q) tp fc lo B ->
  N.nrl_geoA 160 top lo -> top<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
  rw_cells img m q saved -> Z.of_nat (cells_size saved)=160 ->
  rep m (tab d lib) p g -> GzStateBlkA.gz_in_heapA (tab d lib) g (lb++lib) -> GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g ->
  (program g err msg) (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (h,gs) ->
  impl R (GzOpenSAU.gz_error_zA resv g err (Some msg) d) st
    (GzipErrorResultAU.result (link site) (wz q) gp tp (wz p) (wz (-2)) (wz (p+168)) mid (wz (p+144)) (wz (p+136))
      (wz (shadow_of p+18)) prev (wz (-3)) (wz SHB) (wz cap) (wz (shadow_of p+21)) fr fc L R m d lb lib fk p g err msg lo B) initial ->
  impl R (GzOpenSAU.gz_error_zA resv g err (Some msg) d) st
    (returned keep site D L R m d lb lib fk gp tp top lo B p g cap mid prev saved h gs) initial.
Proof.
  intros q allowed supported short fits entry place ceiling before size physical owned rh rdw model called.
  pose proof (restrict_to_lib d lib g lb owned) as libowns.
  set (lift:=ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (program g err msg)).
  pose proof (GzipGetcReadTraceAU.observe R lift d st _ _ _
      (GzLiftSeqP.gzl_lift_leaves (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 (program g err msg) d h gs model) called) as run.
  pose proof entry as [(_ & _ & unique & _ & _ & sys0 & _) (_ & _ & _ & _ & _ & _ & _ & nonnegative & capacity & _)].
  change (DState.d_alloc_n d+1<2^31) in capacity.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (system & _).
  pose proof (GzReadM.gz_rhinv_path _ rh) as path.
  destruct (GzErrorRun.gz_error_runL ZHooksD.G0 g err (Some msg) (gz_blks g)
     (GzipAvailDiagnosticFactsAU.msgok _ _ _ _ physical) (Permutation_refl _)
     ltac:(intros text same b;injection same as <-;apply GzReadRunPf.req_ok_le;
           unfold gz_msg_size,GzPathS.gz_path_ok,GzPathS.GZ_PATH_MAX in *;lia)
     (ZHooksS.gs0 d) (SysCellsP.sys_cells_wf _ _ _ _ system))
    as (result & gh & es & execution & log & _ & _ & events & counter & cost & _ & _ & _ & order & allocated & same).
  rewrite model in execution;injection execution as <- <-. rewrite app_nil_r in log.
  pose proof (GzLiftSeqP.gzl_fresh (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 (program g err msg) d h gs (gz_blks g) model
    ltac:(now rewrite log,rev_involutive) nonnegative ltac:(rewrite log,rev_involutive;lia) unique) as new.
  pose proof (GzipGetcReadTraceAU.observe R lift d st _ _ (fun _ dx=>GzipGetsNativeFetchAU.fresh_blocks d dx) new run) as traced.
  assert (members:forall b,In b (gz_blks h) -> In b (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N b).
  { intros b present;apply (Permutation_in b order) in present. eapply (GzZrC5d.kept_fresh es);
      [exact nonnegative|lia|exact events|exact present]. }
  destruct (GzErrorRun.gz_error_m_errmsg g err (Some msg) allocated) as (en & message & shape & _).
  assert (reading:GzReadRun.gz_rhinvE h /\ GzReadRun.gz_rdW h).
  { rewrite same. apply GzGrowS_proof.error_m_inv;[split;[exact rh|eapply GzipAvailDiagnosticFactsAU.msgok;exact physical]|exact rdw|exact supported]. }
  unfold impl in traced |- *. eapply SysStepF.implF_epost_evtF;[exact traced|].
  intros [[v dx] sx] Rx ms [[native (eq & sched & cfg & tick & sys & errno_)] fresh]. cbn [fst snd] in eq,sched,cfg,tick,sys,errno_,fresh;subst v.
  assert (growth:history d dx g h).
  { assert (total:DState.d_alloc_n dx=DState.d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)).
    { rewrite tick,counter;unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq;cbn [ZHooksS.gs0 ZHooksS.gs_tick];lia. }
    split;[exact fresh|]. split;[lia|].
    split;[exists en,message;congruence|exact members]. }
  destruct native as (fr' & fc' & floating & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & mx & libx &
    -> & effects & bkeep & lkeep & represented & live & lookup).
  pose proof (E.widen resv D GzOpenS.GZERROR_TICKS L R m st d lb lib fk (link site) (wz q) tp fc lo B p g sx dx mx libx fc' Rx
       fits entry physical libowns effects) as full.
  pose proof (GzipAvailDiagnosticKeepAU.output resv D GzOpenS.GZERROR_TICKS L R m st d lb lib fk (link site) (wz q) tp fc lo B p g sx dx mx libx fc' Rx
      entry physical libowns full) as [cursor output].
  assert (changed:post D (wz q) tp L R lb lib fk (fp d lib p g) lo m sx dx mx libx fc' B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact full|].
    intros a hit;exact (E.Frame.w0_errx_fpA _ p g a (proj1 libowns) hit). }
  destruct (GzipDecompRefillFrameAU.restore resv D GzOpenS.GZERROR_TICKS L R Rx m st d lb lib fk (link site) tp fc lo B
    p g top saved sx dx mx libx fc' place ceiling entry physical owned before size changed) as [saved' frame'].
  destruct (proj1 full) as (_ & _ & _ & _ & heap & _).
  destruct (GzipLookReturnedAU.fields L Rx mx (ModelA.psa_m sx) (DState.d_blocks dx) lb libx fk p h heap represented (proj1 (proj1 reading))) as (blk & hfp & _).
  assert (pc:ret_pc (link site)=link site).
  { destruct keep;destruct allowed as [->| ->];unfold link;apply ret_pc_even;split;vm_compute;congruence || reflexivity. }
  rewrite pc. set (finish:=fun b=>Walk.gdc_at_msAU (AddrAUS.f_gz_decomp+668) p cap (if keep then mid else prev) prev
     (link site) gp tp u0 u1 u2 b b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx top).
  eapply evtF_mono with (P:=fun x=>exists b,x=finish b).
  - destruct keep.
    + exact (Walk.gz_decomp_gzerr_ret_keep_walkAU site mid prev (link site) gp tp u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7
        u3 u4 u5 u6 fr' fc' mx p cap Rx top allowed blk frame' hfp).
    + exact (Walk.gz_decomp_gzerr_ret_res_walkAU site mid prev (link site) gp tp u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7
        u3 u4 u5 u6 fr' fc' mx p cap Rx top allowed blk frame' hfp).
  - intros ms [b ->]. cbn [returned fst snd]. split;[reflexivity|]. split;[exact sched|]. split;[exact cfg|]. split;[exact tick|].
    split;[exact sys|]. split;[exact errno_|]. split;[exact (proj1 reading)|]. split;[exact (proj2 reading)|].
    split;[exact growth|]. do 19 eexists;split;[reflexivity|]. exact (conj full (conj bkeep (conj lkeep (conj represented (conj live
        (conj lookup (conj saved' (conj frame' (conj cursor output))))))))).
Qed.

Theorem call_message keep site err addr msg :
  returns keep site -> In (addr,msg) GzipInflateMessagesAU.rows -> 0<=addr<=SHB ->
  gz_s32 err -> bv_signed (wz err)=err -> GzGrowS_proof.InE err ->
  forall D L R m st d lb lib fk gp tp t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc top lo B p g cap mid prev saved h gs,
  let q:=top-160 in
  depth<=D -> pre resv D GzOpenS.GZERROR_TICKS L R m st d lb lib fk (link site) (wz q) tp fc lo B ->
  pin m tp -> N.nrl_geoA 160 top lo -> top<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
  rw_cells img m q saved -> Z.of_nat (cells_size saved)=160 -> 0<p<2^64 ->
  rep m (tab d lib) p g -> GzStateBlkA.gz_in_heapA (tab d lib) g (lb++lib) -> GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g ->
  (program g err msg) (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (h,gs) ->
  impl R (GzOpenSAU.gz_error_zA resv g err (Some msg) d) st
    (returned keep site D L R m d lb lib fk gp tp top lo B p g cap mid prev saved h gs)
    (Walk.gdc_at_msAU AddrAUS.f_gz_error p cap mid prev (link site) gp tp t0 t1 t2 (wz p) (wz err) (wz addr)
       a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros allowed literal low signed value supported D L R m st d lb lib fk gp tp t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    fr fc top lo B p g cap mid prev saved h gs q fits entry pinned place ceiling before size pointer physical owned rh rdw model.
  pose proof (restrict_to_lib d lib g lb owned) as libowns.
  destruct (E.writes resv D GzOpenS.GZERROR_TICKS L R m st d lb lib fk (link site) (wz q) tp fc lo B p g entry physical libowns) as [above _].
  pose proof (GzipFreadErrorLiteralAU.report addr err msg resv R m L st d lb lib fk lo B p g (link site) (wz q) gp tp
      t0 t1 t2 (wz p) (wz (-2)) (wz p) (wz err) (wz addr) a3 a4 a5 a6 a7 (wz (p+168)) mid (wz (p+144)) (wz (p+136))
      (wz (shadow_of p+18)) prev (wz (-3)) (wz SHB) (wz cap) (wz (shadow_of p+21)) t3 t4 t5 t6 fr fc
      (wa_unsigned p ltac:(lia)) (proj1 pointer) value (wa_unsigned addr ltac:(unfold SHB in low;lia))
      signed (proj2 low) literal (GzReadM.gz_rhinv_path _ rh) physical libowns above pinned
      (E.narrow resv D GzOpenS.GZERROR_TICKS L R m st d lb lib fk (link site) (wz q) tp fc lo B fits entry)) as called.
  assert (short:(length msg<=128)%nat).
  { assert (all:forallb (fun r:Z*list Z=>Nat.leb (length (snd r)) 128) GzipInflateMessagesAU.rows=true) by (vm_compute;reflexivity).
    rewrite forallb_forall in all. exact (proj1 (Nat.leb_le _ _) (all _ literal)). }
  exact (finish keep site err msg D L R m st d lb lib fk gp tp fr fc top lo B p g cap mid prev saved h gs _
    allowed supported short fits entry place ceiling before size physical owned rh rdw model called).
Qed.

Theorem call keep site err addr msg :
  returns keep site -> In (addr,msg) RoLitSAU.gz_ro_lits -> 0<=addr<=SHB ->
  gz_s32 err -> bv_signed (wz err)=err -> GzGrowS_proof.InE err ->
  forall D L R m st d lb lib fk gp tp t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc top lo B p g cap mid prev saved h gs,
  let q:=top-160 in
  depth<=D -> pre resv D GzOpenS.GZERROR_TICKS L R m st d lb lib fk (link site) (wz q) tp fc lo B ->
  pin m tp -> N.nrl_geoA 160 top lo -> top<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
  rw_cells img m q saved -> Z.of_nat (cells_size saved)=160 -> 0<p<2^64 ->
  rep m (tab d lib) p g -> GzStateBlkA.gz_in_heapA (tab d lib) g (lb++lib) -> GzReadM.gz_rhinv g -> GzReadRun.gz_rdW g ->
  (program g err msg) (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (h,gs) ->
  impl R (GzOpenSAU.gz_error_zA resv g err (Some msg) d) st
    (returned keep site D L R m d lb lib fk gp tp top lo B p g cap mid prev saved h gs)
    (Walk.gdc_at_msAU AddrAUS.f_gz_error p cap mid prev (link site) gp tp t0 t1 t2 (wz p) (wz err) (wz addr)
       a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros allowed literal. apply call_message;[exact allowed|now apply GzipInflateMessagesAU.literal].
Qed.

Definition eof := call false 984 (-5) AddrAUS.d_gzread____str__3 GzReadM.msg_unexpected_eof
  (or_intror eq_refl) ltac:(unfold RoLitSAU.gz_ro_lits;repeat first [left;reflexivity|right])
  ltac:(split;apply Z.leb_le;reflexivity) ltac:(unfold gz_s32;lia) eq_refl (or_intror (or_introl eq_refl)).
End Diagnostic.
