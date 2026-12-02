(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Cells Frame Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFacts GzReadRunPf GzPathS GzErrorS GzErrorRun
  GzRunS GzRunFacts ZHooksS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostMonoAU GzCallAU GzCallInstSAU GzOpenSAU
  GzReadSAUW2 GzRepsCAU GzWriteSAU RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcCallerAU GzipGetcIdleAU GzipGetcInvokeAU
  GzipBulkFetchCallAU GzipReadRetryInputAU GzipAvailOuterAU GzipDecompDiagnosticFrameAU
  GzipGetcReadTraceAU GzipFreadErrorLiteralAU GzipRuntimePinAU PublicWriteFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU.
Module Call:=GzipBulkFetchCallAU.
Module W:=GzReadSAUW2.
Local Notation img:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation gd:=GzRepsCAU.gz_defrepCA.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib:=(LibBlkMapA.bmapA (d_blocks d) lib).
Local Notation fp d lib p g:=(GzStateBlkA.gzfpA (table d lib) p g).
Local Notation errx d lib p g:=(GzOpenSAU.gz_error_xA (table d lib) p g).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation pre:=GzipGetcCallerAU.pre.
Local Notation post:=GzipGetcIdleAU.native_post.
Local Notation child:=GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation ticks:=GzOpenS.GZERROR_TICKS.
Local Notation message:=GzReadM.msg_unexpected_eof.
Definition link:=wz (AddrAUS.f_gz_read+1064).
Local Notation q sp:=(bv_unsigned sp-Call.frame_size).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation program g:=(fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzErrorS.gz_error_h hk g (-5) (Some message)).
Section Eof.
Context {rc:runConstT} (resv:list (Z*Z)).

Theorem call D T L R m st d lb lib fk ra sp gp tp fc lo B p g saved t0 t1 t2 s0 s1 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr Q :
  child+Call.frame_size<=D -> ticks<=T -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  pin m tp -> hand m d lib p g -> 0<p<2^64 -> gz_mode g=GZ_READ -> W.rd_f2sA g d ->
  rw_cells img m (q sp) saved -> Z.of_nat (cells_size saved)=Call.frame_size ->
  (forall alloc h gh dx sx Rx mx libx fcx, (program g) (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet (h,gh) ->
    h=gz_error_m g (-5) (Some message) alloc -> d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+1 ->
    Call.fresh_blocks d dx -> d_sched32 dx=d_sched32 d -> d_cfg dx=d_cfg d ->
    ZHooksS.gs_sys (ZHooksS.gs0 dx)=ZHooksS.gs_sys gh -> ZHooksS.gs_errno (ZHooksS.gs0 dx)=ZHooksS.gs_errno gh ->
    hand mx dx libx p h -> GzCallAU.gz_lkeepA d dx lib libx -> GzCallAU.gz_bkeepA d dx lib (errx d lib p g) ->
    GzOpenSAU.gz_error_lookup_keepA g d dx ->
    post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx mx libx fcx B Rx ->
    rw_cells img mx (q sp) saved -> LazyCallRegion.agrees img Call.destination m mx ->
    pre resv D (T-1) L Rx mx sx dx lb libx fk ra sp tp fcx lo B -> pin mx tp ->
    forall u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fx,
    Q (h,dx) sx Rx (MS (mkR link (wz (q sp)) gp tp u0 u1 u2 s0 s1 b0 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         u3 u4 u5 u6) fx link fcx None mx (seg_rom img))) ->
  impl R (GzOpenSAU.gz_error_zA resv g (-5) (Some message) d) st Q
    (MS (mkR link (wz (q sp)) gp tp t0 t1 t2 s0 s1 (wz p) (wz (-5)) (wz AddrAUS.d_gzread____str__3)
      a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_error) fc None m (seg_rom img)).
Proof.
  intros depth time parent pinned held ptr mode file slots width next.
  pose proof parent as [(_ & _ & unique & _) (_ & _ & even & _ & _ & _ & _ & nonnegative & capacity & _)].
  change (d_alloc_n d+T<2^31) in capacity. change (1<=T) in time.
  pose proof (GzipReadRetryInputAU.restrict resv D T D ticks L R m st d lb lib fk ra ra sp tp fc lo B
     ltac:(unfold Call.frame_size,GzStackDepthsSA.GZERROR_STACK_SA in depth;lia) time even parent) as short.
  assert (entered:pre resv child ticks L R m st d lb lib fk link (wz (q sp)) tp fc lo B).
  { eapply GzipAvailOuterAU.push;[exact short|apply Z.ltb_lt;reflexivity|lia|unfold Call.frame_size;lia|
    replace (bv_unsigned sp-(q sp)) with Call.frame_size by ring;reflexivity|reflexivity]. }
  pose proof held as [[represented readers] owned]. destruct ((proj1 readers) mode) as (rh & wq & ui & wb & copy).
  pose proof (GzReadM.gz_rhinv_path _ rh) as path.
  pose proof (proj1 (GzipDecompDiagnosticFrameAU.writes resv child ticks L R m st d lb lib fk link (wz (q sp)) tp fc lo B p g
    entered represented owned)) as bounds.
  pose proof (GzipFreadErrorLiteralAU.report_literal AddrAUS.d_gzread____str__3 (-5) message resv R m L st d lb lib fk lo B p g
    link (wz (q sp)) gp tp t0 t1 t2 s0 s1 (wz p) (wz (-5)) (wz AddrAUS.d_gzread____str__3) a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc (wa_unsigned p ltac:(lia)) (proj1 ptr) eq_refl eq_refl
    ltac:(unfold gz_s32;lia) ltac:(apply Z.leb_le;reflexivity)
    ltac:(unfold RoLitSAU.gz_ro_lits;repeat first [left;reflexivity|right]) path represented owned bounds pinned entered) as native.
  destruct (GzErrorRun.gz_error_runL ZHooksD.G0 g (-5) (Some message) (gz_blks g)
    (GzipGetcInvokeAU.msgok m d lib p g held) (Permutation_refl _)
    ltac:(intros s eq b;injection eq as <-;apply GzReadRunPf.req_ok_le;
      unfold gz_msg_size,GzPathS.gz_path_ok,GzPathS.GZ_PATH_MAX in *;change (Z.of_nat (length message)) with 22;lia)
    (ZHooksS.gs0 d) (proj1 (proj2 file))) as (h & gh & es & model & log & _ & _ & events & counter & cost & _ & _ & _ & order & alloc & same).
  rewrite app_nil_r in log.
  pose (lift:=ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (program g)).
  pose proof (GzipGetcReadTraceAU.observe R lift d st _ _ _ (GzLiftSeqP.gzl_lift_leaves (ModelA.amallocD resv)
    ModelA.afreeD _ ZHooksD.G0 (program g) d h gh model) native) as traced.
  pose proof (GzLiftSeqP.gzl_fresh (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 (program g) d h gh (gz_blks g) model
    ltac:(now rewrite log,rev_involutive) nonnegative ltac:(rewrite log,rev_involutive;unfold GzOpenS.GZERROR_TICKS in time;lia) unique) as fresh.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;
    [exact (GzipGetcReadTraceAU.observe R lift d st _ _ (fun _ dx=>Call.fresh_blocks d dx) fresh traced)|].
  intros [v dx] sx Rx last [[returned (eq & sched & cfg & tick & sys & errno)] grown].
  cbn [fst snd] in eq,sched,cfg,tick,sys,errno,grown;subst v.
  assert (spent:d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+1).
  { assert (total:d_alloc_n dx=d_alloc_n d+Z.of_nat (GzRunS.gz_ntick es)).
    { rewrite tick,counter;unfold GzRunFacts.gz_tick_end;apply ZLiftFacts.ticks_eq;cbn [ZHooksS.gs0 ZHooksS.gs_tick];lia. } lia. }
  destruct returned as (fx & fcx & floating & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & mx & libx &
    -> & effects & bkeep & lkeep & repr & live & lookup).
  assert (updated:hand mx dx libx p h).
  { split;[|exact live]. split;[exact repr|]. rewrite same;split.
    - intros _. split;[apply GzReadFacts.rhinv_error_m;[exact rh|now right;left]|]. destruct alloc;exact (conj wq (conj ui (conj wb copy))).
    - intros write;destruct alloc;change (gz_mode g=GZ_WRITE) in write;rewrite mode in write;discriminate. }
  assert (wide:post child (wz (q sp)) tp L R lb lib fk (fun a=>fp d lib p g a \/ GzReadP.no_buf a) lo m sx dx mx libx fcx B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact effects|].
    intros a touched;left;exact (PublicWriteFrameAU.w0_errx_fpA _ p g a (proj1 owned) touched). }
  destruct (Call.frame resv D T child L R Rx m st d lb lib fk ra sp tp fc lo B p g sx dx mx libx fcx 0 saved
    ltac:(split;[apply Z.ltb_lt;reflexivity|lia]) eq_refl width ltac:(lia) parent pinned slots held wide sched cfg (proj1 spent))
    as (saved1 & whole & region & budget).
  destruct (budget (T-1) ltac:(lia)) as [pre1 pin1].
  replace (ret_pc link) with link by (apply bv_eq;reflexivity). eapply next;try eassumption.
  exact (region (MS (mkR link (wz (q sp)) gp tp u0 u1 u2 s0 s1 b0 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    u3 u4 u5 u6) fx link fcx None mx (seg_rom img)) whole).
Qed.
End Eof.
