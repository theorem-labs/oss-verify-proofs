(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBulkBufferedModel GzipBufferedRead GzipReadTicks GzipReadTurnProgress GzBoundS GzStateBlkA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzReadSAU GzReadSAUW2 GzWriteSAU GzRepsCAU ZliftSKitA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadLoopAU GzipBulkReadComposeAU GzipBulkReadDestinationAU
 GzipBulkBufferedNativeAU GzipBulkBufferedOutputAU GzipGetcCallerAU GzipReadBufferLoopFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module Dst:=GzipBulkReadDestinationAU. Module Comp:=GzipBulkReadComposeAU.
Module M:=GzipBulkBufferedModel. Module Buf:=GzipBufferedRead. Module Move:=GzipBulkBufferedNativeAU. Module Output:=GzipBulkBufferedOutputAU.
Module W:=GzReadSAUW2. Module C:=GzCallAU.
Local Notation len xs:=(Z.of_nat (length xs)). Local Notation img:=psegsAUS.
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation fp d lib p g:=(GzStateBlkA.gzfpA (tab d lib) p g).
Local Notation win base n d lib p g:=(fun a=>fp d lib p g a \/ GzReadP.in_buf base n a).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pre:=GzipGetcCallerAU.pre.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBulkEofModel GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU D_DISPATCH_proofSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkShortEffectAU GzipBulkReadShortAU GzipBulkReadHistoryAU
  GzipGetcReadEofAU GzipBulkFetchBufferAU GzipReadRetryFactsAU GzipGetcRefillModelAU PublicWriteFrameAU.
Module Short:=GzipBulkReadShortAU. Module E:=GzipBulkShortEffectAU. Module End:=GzipBulkEofModel.
Module Call:=GzipGetcReadEofAU. Module Fetch:=GzipBulkFetchCallAU. Module Window:=GzipBulkFetchBufferAU.
Local Notation wz:=(Z_to_bv 64). Local Notation child:=GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Section Return.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (L:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (orig:footprint) (entry:word->option byte)
 (d0:dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (lb lib0:list (AsanCtrl.aptr*Z*Z)) (fk:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (lo B p base n:Z) (g0:gzst)
  (ra sp tp:word).

Theorem run f fuel st0 fc0 R m st d lib fc g acc gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 saved
      t0 t1 t2 u0 u1 a3 a4 a5 a6 a7 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6 fr :
  let q:=bv_unsigned sp-Fetch.frame_size in let T:=Loop.budget d0 d in let left:=n-len acc in
  4368<=D -> child+Fetch.frame_size<=D -> 0<n<=32768 -> 0<left -> Dst.placed entry fk B base n ->
  pre resv D GzReadPW2.GZREAD_TICKS_W L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> hand entry d0 lib0 p g0 ->
  Loop.contents resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp R m st d lib fc g acc ->
  gz_have g=0 -> gz_eof g<>0 -> gz_avail_in g=0 -> End.report g=true ->
  rw_cells img m q saved -> Z.of_nat (cells_size saved)=Fetch.frame_size ->
  (forall sx dx Rx mx libx fcx h,pre resv D (T-1) L Rx mx sx dx lb libx fk ra sp tp fcx lo B ->
    hand mx dx libx p h -> rw_cells img mx q saved ->
    forall v0 v1 v2 b0 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6 fx,
    Short.at_tail lo p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Rx mx fcx (len acc)
      (MS (mkR Call.link (wz q) gp tp v0 v1 v2 u0 u1 b0 b1 b2 b3 b4 b5 b6 b7 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 v3 v4 v5 v6)
        fx Call.link fcx None mx (seg_rom img))) ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (Loop.model (S fuel) f left acc g) d) st
    (Loop.exit D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    (MS (mkR Call.link (wz q) gp tp t0 t1 t2 u0 u1 (wz p) (wz (-5)) (wz AddrAUS.d_gzread____str__3) a3 a4 a5 a6 a7 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6)
       fr (wz AddrAUS.f_gz_error) fc None m (seg_rom img)).
Proof.
  intros q T left depth deep width pending placed0 original held0 contents empty endfile avail report slots length_saved frame.
  destruct contents as (parent & pinned & held & file & _ & mode & _ & _ & _ & data & suffix & previous & live & keep & map &
    clock & _ & self & ids & fresh).
  fold T in parent.
  pose proof (Dst.geometry resv D _ L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B p g0 base n placed0 width depth original held0)
     as (_ & _ & _ & apart).
  assert (zone:Window.destination base n fk).
  { destruct placed0 as [eq|(fb & tail & addr & single & current & _)];[left;exact eq|right;exists fb;subst fk;exact (conj addr (conj single (or_introl eq_refl)))]. }
  pose proof parent as [(_ & rel & _ & _ & _ & _ & _ & _ & _ & _) (_ & _ & _ & _ & _ & _ & _ & nonnegative & bound & _ & allids & _)].
  change (d_alloc_n d+T<2^31) in bound.
  assert (budget:GzOpenS.GZERROR_TICKS<=T) by (unfold T,Loop.budget,GzReadPW2.GZREAD_TICKS_W,GzOpenS.GZERROR_TICKS;
      unfold GzReadP.GZREAD_TICKS_S in clock;lia).
  destruct (GzipReadBufferLoopFrameAU.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth parent held)
    as (above & upper & _ & _ & _).
  assert (ptr:0<p<2^64) by (pose proof (@ATOP_hi rc);assert (0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity);lia).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftTblA.zliftS_eqrunA with
    (m1:=fun hk=>ZIface.sbind (End.diagnostic g hk) (fun h=>ZIface.sret (acc,h))).
  { unfold Loop.model;rewrite End.turn by assumption;now rewrite report. }
  eapply (GzipGetcRefillModelAU.map_result resv R _ _ (fun h=>(acc,h)) (fun h=>ZIface.sret (acc,h)));[reflexivity|].
  apply D_DISPATCH_proofSAU.implMDA_evtF_postSAU.
  eapply (Call.call resv D T L R m st d lb lib fk ra sp gp tp fc lo B p g saved t0 t1 t2 u0 u1 a3 a4 a5 a6 a7
      u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 t3 t4 t5 t6 fr _ deep budget parent pinned held ptr mode file slots length_saved).
  intros alloc h gh dx sx Rx mx libx fcx executed value spent grown sched cfg sys errno held1 live1 kept1 lookup step slots1 agreement parent1 pin1
    v0 v1 v2 b0 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6 fx.
  pose proof step as [(_ & _ & _ & _ & heap1 & rel1 & _) _].
  pose proof (GzipReadRetryFactsAU.map L Rx sx mx d dx lb lib libx fk g h heap1 rel rel1 allids (proj2 held) (proj2 held1) live1 grown) as mapped.
  assert (newids:forall b,In b (gz_blks h) -> In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b).
  { apply (End.ids d g h gh nonnegative ltac:(unfold GzOpenS.GZERROR_TICKS in budget;lia) (proj1 ((proj1 (proj2 (proj1 held))) mode))
      (GzipGetcInvokeAU.msgok m d lib p g held) (proj1 (proj2 file)) executed). }
  assert (same:gz_self h=gz_self g) by (rewrite value;destruct alloc;reflexivity).
  destruct (GzipBulkReadHistoryAU.join resv D GzReadPW2.GZREAD_TICKS_W L orig R Rx entry st0 d0 lb lib0 fk ra sp tp fc0 lo B p g0
     m st d lib fc g mx sx dx libx fcx h (GzReadP.in_buf base n) (fp d lib p g) (GzOpenSAU.gz_error_xA (tab d lib) p g)
     ltac:(lia) apart original (proj2 held0) previous keep live map self ids fresh (proj1 clock) ltac:(intros;now left)
     ltac:(intros a touched;exact (PublicWriteFrameAU.w0_errx_fpA _ p g a (proj1 (proj2 held)) touched)) step kept1 live1 mapped same newids grown)
     as (posted & bkeep & lkeep & mapped0 & self0 & born & grown0).
  destruct (Window.preserve base n acc m mx L Rx (ModelA.psa_m sx) lb libx fk zone pending (proj2 width) (conj data suffix) agreement heap1) as [bytes room].
  assert (read_h:gz_mode h=GZ_READ) by (rewrite value;destruct alloc;exact mode).
  eapply (Short.from_state resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st0 fc0 (T-1)
      Rx mx sx dx libx fcx h acc);try assumption.
  - exact (conj parent1 (conj held1 (conj read_h (conj bytes (conj room (conj posted (conj lkeep (conj bkeep (conj mapped0 (conj self0 born)))))))))).
  - eapply frame;eassumption.
Qed.
End Return.
