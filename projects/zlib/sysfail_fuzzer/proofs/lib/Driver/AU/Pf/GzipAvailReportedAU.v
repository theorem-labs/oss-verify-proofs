(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzErrorS ZHooksS StrError GzipReadFileErrorModel GzipAvailFailedModel DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzRepsCAU GzCallAU GzOpenSAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFailedEntryAU GzipAvailDiagnoseAU GzipAvailDiagnosticFactsAU
  GzipReadFileLiftAU GzipGetcRefillModelAU.
Import ListNotations. Local Open Scope Z_scope.
Module J:=GzipAvailFailedEntryAU. Module F:=GzipAvailFrameAU. Module K:=GzipAvailDiagnoseAU. Module H:=GzipAvailFailedModel.
Module I:=GzipAvailInputAU. Module P:=GzipAvailPrepareAU. Module Branch:=GzipAvailFailedBranchAU. Module C:=GzCallInstSAU.
Local Notation wz:=(Z_to_bv 64). Local Notation count b:=(Z.of_nat (length b)).
Local Notation ticks:=GzOpenS.GZERROR_TICKS. Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation IK:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
Local Notation model g:=(fun hk=>GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g).
Section Report.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0).
Definition outcome D L R m st d lb lib fk p g lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc got sy er
    (value:Z*gzst*_) sx Rx mx :=
  let table:=bmapA (DState.d_blocks d) lib in let top:=bv_unsigned sp in let staged:=F.state d sy er in
  let '(rh,dx):=value in let '(rc,h):=rh in rc= -1 /\
  exists mf bi ii obj self nin off bs j,let base:=ab3_addr obj in let prior:=H.before g bi ii got er in
    I.input m table p g bi ii obj nin off bs /\ P.blocks table lib p g bi obj self /\
    F.pre resv D ticks L R mf st staged lb lib fk ra sp tp fc lo B /\
    F.post D sp tp L R lb lib fk (fun a=>gzfpA table p g a \/ False) lo m st staged mf lib fc B R /\
    rep mf table p prior /\ gz_in_heapA table prior lib /\ GzReadM.gz_rhinv prior /\
    Branch.saved_frame top p j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (count got) mf /\
    munch (GzipAvailFailedRepresentationAU.writes (top-D) top p base (gz_size g) tp) m mf /\ wmono psegsAUS m mf /\
    K.result p (gz_avail_in g) base (gz_size g) (count got) top gp tp f fc mf staged lb lib fk prior L R lo B er (h,dx) sx Rx mx /\
    GzipReadRetryFactsAU.fresh staged dx /\ exists alloc,h=gz_error_m prior (-1) (Some (StrError.strerror_m er)) alloc.
Theorem call D L R m st d lb lib fk p g lo B ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc got sy er :
  let n:=gz_size g-gz_avail_in g in let table:=bmapA (DState.d_blocks d) lib in
  208+depth<=D -> bv_unsigned a0=p -> 0<gz_size g -> (gz_err g=0 \/ gz_err g= -5) -> gz_eof g=0 ->
  F.pre resv D ticks L R m st d lb lib fk ra sp tp fc lo B -> strong m tp -> rep m table p g ->
  gz_in_heapA table g (lb++lib) -> GzReadM.gz_rhinv g ->
  GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0=(-1,got,sy,er) ->
  GzipReadFileErrorModel.report er got ->
  impl R (lift (model g) d) st (outcome D L R m st d lb lib fk p g lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 f fc got sy er)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       f (wz AddrAUS.f_gz_avail) fc None m (seg_rom psegsAUS)).
Proof.
  intros n table deep addr size errors eof entry pin represented owned read ran reporting.
  destruct (GzReadM.gz_rhinv_bufs g read ltac:(lia)) as [[bi [ii input]] _]. set (prior:=H.before g bi ii got er).
  set (staged:=F.state d sy er). set (text:=Some (StrError.strerror_m er)).
  set (service:=fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzErrorS.gz_error_h hk prior (-1) text).
  eapply GzipReadFileLiftAU.transport with (sy:=sy)(err:=er)
    (after:=fun hk=>ZIface.sbind (service hk) (fun h=>ZIface.sret ((-1),h))).
  - exact (H.reported StrError.strerror_m ZHooksD.G0 g bi ii (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
       _ _ [] (-1) got sy er errors eof input ran ltac:(lia) reporting).
  - eapply (GzipGetcRefillModelAU.map_result resv R _ _ (fun h=>(-1,h)) (fun h=>ZIface.sret (-1,h)));[reflexivity|].
    eapply A_zallocA.implMDA_prefix. eapply evtF_mono.
    + eapply (J.call resv D ticks L R m st d lb lib fk p g lo B ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
        s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 f fc (-1) got sy er).
      all:first [exact addr|exact size|exact errors|exact eof|exact entry|exact (proj1 pin)|exact represented|exact owned|
        exact read|exact ran|exact reporting|reflexivity|change depth with 32768 in deep;change (208+4144<=D);lia].
    + intros ms (pre & prefix & _ & retain & erange & id & vals & obj & self & nin & off & bs & j & found & blocks & at_call & frame & rep0 & own & read0 & writes & mono).
      set (mf:=ms_mem ms) in *. fold table in found,blocks,rep0,own. pose proof found as [ident _ _ _ _ _ _ _ _ _ _ _ _ _ _].
      rewrite input in ident;injection ident as <- <-. fold prior in rep0,own,read0. fold staged in pre,prefix.
      assert (pp:0<p<2^64) by (destruct blocks;pose proof (@ATOP_hi rc);assert (0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity);lia).
      pose proof (K.call resv D L R mf st staged lb lib fk p prior lo B ra sp gp tp f fc (gz_avail_in g) (ab3_addr obj) (gz_size g)
          (count got) ms deep pre (retain pin) rep0 own read0 pp erange at_call) as native.
      pose proof (GzipAvailDiagnosticFactsAU.returned resv D L R mf st staged lb lib fk ra sp tp fc lo B p prior ms _ pre rep0 read0 native) as checked.
      eapply IK;[exact checked|]. intros [h dx] sx Rx mx (service_post & fresh & shape).
      unfold outcome;cbn [fst snd]. split;[reflexivity|]. exists mf,bi,ii,obj,self,nin,off,bs,j;cbv zeta;fold table prior staged.
      exact (conj found (conj blocks (conj pre (conj prefix (conj rep0 (conj own (conj read0
        (conj frame (conj writes (conj mono (conj service_post (conj fresh shape)))))))))))).
Qed.
End Report.
