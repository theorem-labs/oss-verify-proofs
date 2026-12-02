(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipBufferedGets GzGetsM SysState GzRdOpsMF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_runW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA SASpFrame GzHandleSA ShadowA RTlsA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzReadSA GzRepsCA LibRepFullA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA GzRhinvCA LibRepA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof SA_A43_walk GzipGetsOneInputsA GzipGetsBufferedScanA
  GzipGetsMemchrA GzipGetsMemchrWindowA GzipGetsContinueA GzipGetsRefillEntryA GzipGetsRefillWalkA GzipGetsRefillFrameA
  GzipGetsPublicEntryA GzipReadCallFrameA GzipFetchCallerFrameA GzipGetcIdleA GzipReadBufferLoopFrameA
  GzipReadFileStartFrameA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Module Op := SA_A43_proof.
Module Source := GzipGetsMemchrWindowA.
Module B := GzipBufferedGets.
Module W := GzipGetsRefillWalkA.
Module FC := GzipFetchCallerFrameA.
Module Frame := GzipReadBufferLoopFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ra := (wz SA_A43_walk.SA43_RET_GETS).
Local Notation thread := (wz RATP_A).
Local Notation pc off := (wz (AddrAS.f_gzgets+off)).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation lr := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation post := GzipGetcIdleA.native_post.
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation window d lib p g n := (fun a=>gzfpA (bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).

Definition at_fetch {rc:runConstT} resv D F FB R d s m c p g n fc ms :=
  let top:=ac_s1 F in let sp:=wz top in let lo:=ac_lo F in let fk:=ac_fk (arm_ctxA F FB) in
  let k:=gz_have g in let bytes:=B.chunk g (n-1) in let h:=GzGetsM.gz_x_consume k g in
  exists la lib er junk s9 s10 old cursor final t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
    ms=MS (W.loop_regs p top (pc 884) (wz (ac_gp F)) thread t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7
      (wz (io+k)) (wz 0) (wz k) (wz cursor) (wz 0) (n-k-1) t3 t4 t5 t6)
      fr (wz AddrAS.f_gz_fetch) fc None final (seg_rom psegsAS) /\
    A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er /\ handle m d lib p g /\
    pre resv D 0 (ac_L F) R m s d (ac_lb F++la) lib fk ra sp thread fc lo (ac_ab F) /\
    rw_cells psegsAS m io [CB 32769 old] /\ bv_unsigned sp=top /\
    handle final d lib p h /\ gz_have h=0 /\ count bytes=k /\ Forall (fun x=>0<=x<256) bytes /\
    gz_pos h=gz_pos g+k /\
    GzReadSA.buf_bytesA io bytes final /\ rw_cells psegsAS final io [CB 32769 (GzStateP.zbytes bytes++skipn (length bytes) old)] /\
    FC.saved FC.gzgets p final R top lo (GzipGetsRefillEntryA.outer F FB p n junk s9 s10) /\
    pre resv D 0 (ac_L F) R final s d (ac_lb F++la) lib fk ra sp thread fc lo (ac_ab F) /\ pin final thread /\
    post D sp thread (ac_L F) R (ac_lb F++la) lib fk (window d lib p g n) lo m s d final lib fc (ac_ab F) R.

Theorem run {rc:runConstT} resv D F FB R d0 d s m c sv i e g p n fc ms :
  4528<=D<=ARM_STACK_A-SA_DS_FRAME -> Op.ctx43 resv F FB sv -> Op.st43c lr hp AI F FB R d s m c sv ->
  Op.room43 d0 0 d -> Op.hslot43 d c i e p -> h_p e=Some (DslZlibS.ZO_gz g) ->
  B.accepted g -> 0<gz_have g<n-1 -> n<=32768 -> GzGetsM.eol_index (B.chunk g (n-1)) 0=None -> frm0 fc ->
  (exists m0,DriverRuntimeKitA.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  GzipGetsPublicEntryA.callsite F FB p n fc m ms -> evtF psegsAS R (at_fetch resv D F FB R d s m c p g n fc) ms.
Proof.
  intros depth ctx state room slot payload accepted short width miss form runtime
    (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s9 & s10 & t3 & t4 & t5 & t6 & fr & ->).
  pose proof ctx as (ok & upper & fb & slen & _). pose proof state as (fp & mc & driver & fake).
  pose proof room as (_ & _ & _ & inv). pose proof accepted as (mode & again & skip & _).
  destruct (GzipGetsOneInputsA.geometry F FB R d s m c sv i e g p 176 ltac:(lia) ok upper fb slen fp mc driver fake inv slot payload)
    as (la & lib & er & opened & hand & _ & _ & block & hfp & _ & geo & area & apart & valid & _ & topw).
  set (top:=ac_s1 F) in *. set (sp:=wz top) in *. set (lo:=ac_lo F) in *.
  rewrite topw in geo,area,apart.
  destruct (Source.source _ _ _ _ _ _ _ _ _ _ n (Source.opened_heap _ _ _ _ _ _ _ _ _ _ opened)
    hand mode (proj1 short) ltac:(lia)) as (cursor & region).
  pose proof region as (low & high & _ & size & octets & _).
  rewrite Z.min_l in high,size by lia.
  destruct (GzipGetsRefillFrameA.ready resv D F FB R d0 d s m c sv la lib er p g fc m depth ctx fp room opened hand
    form runtime (munch_refl _ _) (wmono_refl _ _) valid) as (original & pinned & _ & old & buffer & _).
  fold top lo sp in original.
  pose proof (Frame.bounds resv D 0 (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) ra sp thread fc lo (ac_ab F)
    p g ltac:(lia) original hand) as (_ & _ & above & stackroom & _). rewrite topw in stackroom.
  pose proof (GzipGetsBufferedScanA.run F FB R d s m c sv i e g p n la lib er cursor
    ra (wz (ac_gp F)) thread t0 t1 t2 (wz (ac_sp F)) sp (wz FB) (wz (shadow_of FB)) (wz (V_A F))
    (wz 2) (wz p) (wz (FB+208)) (wz n) s9 s10 (wz SHB) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    ok upper fb slen fp opened hand region driver fake inv slot payload accepted (proj1 short) ltac:(lia)) as scan.
  eapply evtF_cut;[exact scan|]. intros cut (junk & u0 & u1 & u2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 &
    u3 & u4 & u5 & u6 & mx & -> & slots & handx & ptr & searched & wm & good & free).
  fold top sp lo in slots,searched,free |- *.
  set (outer:=GzipGetsRefillEntryA.outer F FB p n junk s9 s10) in *.
  change (rw_cells psegsAS mx (top-176) outer) in slots.
  assert (nouter:Z.of_nat (cells_size outer)=176) by reflexivity.
  pose proof (stk_release psegsAS mx lo (top-176) outer free slots ltac:(lia)) as stack.
  rewrite nouter in stack;replace (top-176+176) with top in stack by ring.
  assert (blockx:gz_blkA mx p).
  { eapply gz_blkA_munch;[exact (Z.lt_le_incl _ _ (proj1 (proj1 slot)))| |exact block|exact searched].
    intros a band. pose proof (@ATOP_lo rc). unfold ATOP_MIN,HIGHMEM_LO in *;cbn [outside];intuition lia. }
  assert (saved:FC.saved FC.gzgets p mx R top lo outer)
    by exact (conj blockx (conj (conj slots (conj free (conj good (conj geo area)))) (conj (or_introl apart) hfp))).
  assert (post_scan:post D sp thread (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) (window d lib p g n)
    lo m s d mx lib fc (ac_ab F) R).
  { eapply Frame.caller;[lia|lia|exact original|exact hand| |exact wm|exact good|now rewrite topw].
    rewrite topw;eapply munch_weaken;[|exact searched]. intros a away;cbn [outside] in *;intuition lia. }
  destruct (Frame.reenter resv D 0 (ac_L F) R m mx s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) ra sp thread
    fc lo (ac_ab F) p g n ltac:(lia) ltac:(lia) original pinned hand post_scan) as (prex & pinx).
  assert (bufx:rw_cells psegsAS mx io [CB 32769 old]).
  { eapply rw_cells_transport;[exact buffer|exact searched|exact wm|].
    assert (io+32769<=ATOP_MIN) by (apply Z.leb_le;reflexivity). pose proof (@ATOP_lo rc).
    change (disjoint_from [(top-2384,top)] io 32769);cbn [disjoint_from];intuition lia. }
  assert (none:GzReadSA.buf_bytesA io [] mx) by exact (stage_siteSA_io_proof.rw_cells_CB_prefixA mx io 0 32769 old bufx).
  pose proof (GzipGetsContinueA.run resv D 0 (ac_L F) R mx s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) lo (ac_ab F)
    p g n [] old cursor outer ra sp (wz (ac_gp F)) thread (wz (p+112)) (wz (FB+208)) (pc 956)
    u0 u1 u2 x1 x2 x3 x4 x5 x6 x7 u3 u4 u5 u6 fr fc) as drain.
  cbv zeta in drain. change (count (@nil Z)) with 0 in drain. rewrite Z.add_0_r,Z.sub_0_r,topw in drain.
  unfold GzipGetsMemchrA.result;rewrite miss,Z.min_l by lia.
  eapply evtF_mono;[eapply drain;first [eassumption|lia]|].
  intros last (v0 & v1 & v2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & final &
    reached & drained & empty & text & full & held & pref & pinf & _ & writes & mono).
  cbn [length Z.of_nat app] in reached,text,full,writes.
  rewrite Z.sub_0_r in text,full.
  rewrite topw,Z.add_0_r,Z.sub_0_r in reached. replace (n-1-gz_have g) with (n-gz_have g-1) in reached by ring.
  assert (changed:munch [(io,io+n);(top-4368,top);(p,p+248)] m final).
  { eapply munch_trans;eapply munch_weaken;[|exact searched| |exact writes].
    all:intros a away;rewrite ?topw,?Z.add_0_r in *;cbn [outside] in *;intuition lia. }
  pose proof held as (_ & (sl & freef & goodf & _) & _). rewrite topw in sl,freef,held.
  pose proof (stk_release psegsAS final lo (top-176) outer freef sl ltac:(lia)) as restored.
  rewrite nouter in restored;replace (top-176+176) with top in restored by ring.
  assert (exact_pos:gz_pos (GzGetsM.gz_x_consume (gz_have g) g)=gz_pos g+gz_have g).
  { pose proof (proj1 (GzipReadCallFrameA.status_fields _ _ _ _ (proj1 (proj1 hand)))) as ranges.
    assert (bounds:gz_s64 (gz_pos g) /\ gz_posbound g) by (unfold gz_ranges in ranges;tauto).
    rewrite gzgets_siteP_runW.gzs43_consume_xfer. apply GzRdOpsMF.s64_id.
    unfold gz_s64,gz_posbound,GZ_OFF_MAX in bounds;lia. }
  exists la,lib,er,junk,s9,s10,old,cursor,final,v0,v1,v2,b1,b2,b3,b4,b5,b6,b7,v3,v4,v5,v6,fr.
  do 16 (split;[assumption|]).
  eapply Frame.caller;[lia|lia|exact original|exact hand|now rewrite topw|eapply wmono_trans;eassumption|exact goodf|now rewrite topw].
Qed.
