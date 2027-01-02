(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Step Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzBoundS GzRdSFuel ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadSkipNx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzWriteSA GzRepsCA GzReadSAW2 D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkReadSeekReturnA GzipBulkReadSeekStartA
  GzipBulkFetchCallA GzipBulkReadSkipSiteA GzipSkipCallerA GzipGetsSkipInvokeA GzipReadEntryA GzipFetchLayoutA.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameA. Module Loop:=GzipBulkReadLoopA. Module Frame:=GzipBulkReadSeekFrameA.
Module Seek:=GzipBulkReadSeekModelA. Module Out:=GzipBulkReadSeekReturnA. Module Site:=GzipBulkReadSkipSiteA.
Module Start:=GzipBulkReadSeekStartA. Module Gr:=GzipReadFrameA. Module W:=GzReadSAW2.
Local Notation img:=psegsAS. Local Notation wz:=(Z_to_bv 64). Local Notation time:=GzReadPW2.GZREAD_TICKS_W.
Local Notation pin:=(GzipRuntimePinA.pin img AciLocaleSA.LOCP_SA).
Local Notation hand:=(GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation db:=GzStackDepthsSA.GZERROR_STACK_SA. Local Notation AI:=AInstanceFSA.AI_SA. Module C:=GzCallInstSA.
Local Notation sk:=gzgets_siteP_prefix.skl. Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation effect child := (@GzSkipWalkA.skip_postA rc (AMalloc_iface.AHEAP AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA GzipSkipGlobalsA.globals GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA child db AciLocaleSA.LOCP_SA).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Lemma restored D child f L R Rx m mid st d lb lib fk ra sp tp fc lo B p base n g code h sx dx libx last slots junk :
  4368<=D -> 0<child<=D-272 -> child mod 8=0 -> db<=child -> 0<n<=32768 ->
  GzipBulkReadComposeA.disjoint lib (GzReadP.in_buf base n) -> GzipBulkFetchBufferA.destination base n fk ->
  F.pre resv D time L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g ->
  F.pre resv D time L R mid st d lb lib fk ra sp tp fc lo B -> pin mid tp -> hand mid d lib p g ->
  rw_cells img mid base [CB (Z.to_nat n) junk] ->
  F.post D sp tp L R lb lib fk (fun a=>gzfpA (bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf base n a) lo m st d mid lib fc B R ->
  Gr.grd_st_preA p mid R (bv_unsigned sp) lo slots -> Z.of_nat (cells_size slots)=272 ->
  effect child 272 (bv_unsigned sp) tp L R lb lib fk lo B p slots mid d g sx dx (ms_mem last) libx (ms_fcsr last) Rx h ->
  Seek.facts f d n g code h dx ->
  Frame.current resv D L R m d lb lib fk lo B p base n g ra sp tp Rx (ms_mem last) sx dx libx (ms_fcsr last) h /\
  Gr.grd_st_preA p (ms_mem last) Rx (bv_unsigned sp) lo slots.
Proof.
  intros deep fits aligned depth width apart placed parent held pre1 pin1 held1 dst1 first
    (_ & (cells & _ & _ & _ & _) & separate & _) size
    ((inner & listing & maps & footprint & schedule & config & alloc) & rep & (ids & listed & unique) &
      inv & lower & upper & files & middle & block & hfp & locale & limit) facts.
  assert (hand2:hand (ms_mem last) dx libx p h).
  { destruct inv as (rh & (wb & wq & ui) & msg & copy & _).
    apply (GzipGetcReadTraceA.returned_handle dx libx (ms_mem last) p [] h);[exact (conj (conj rep rh) (conj wq (conj ui copy)))| |exact wb].
    split;[exact ids|];split;[|exact unique]. intros b hit. destruct (listed b hit) as (k & mapped & _).
    exists k;split;[exact mapped|now apply bmapA_In in mapped]. }
  assert (weak:F.post child (wz (bv_unsigned sp-272)) tp L R lb lib fk (fun a=>gzfpA (bmapA (d_blocks d) lib) p g a \/ GzReadP.no_buf a)
    lo mid sx dx (ms_mem last) libx (ms_fcsr last) B Rx).
  { rewrite Z.max_l in inner by exact depth.
    destruct inner as [(a & b & v & k & e & f0 & j & i & m0 & l & cap & rt & [glob newpin] & rest) meta].
    split;[|exact meta]. exact (conj a (conj b (conj v (conj k (conj e (conj f0 (conj j (conj i
      (conj m0 (conj l (conj cap (conj rt (conj glob rest))))))))))))). }
  destruct (GzipBulkFetchCallA.frame resv D time child L R Rx mid st d lb lib fk ra sp tp fc lo B p g sx dx
     (ms_mem last) libx (ms_fcsr last) 0 slots fits aligned size ltac:(lia) pre1 pin1 cells held1 weak schedule config alloc)
    as (stable & whole & unchanged & reenter).
  pose proof pre1 as [_ (_ & _ & _ & _ & _ & _ & _ & _ & room & _)].
  destruct (reenter (Loop.budget d dx) ltac:(unfold Loop.budget;lia)) as (pre2 & pin2).
  split;[|exact (conj block (conj middle (conj separate hfp)))].
  exact (Frame.record resv D L R Rx m mid (ms_mem last) st sx d dx lb lib libx fk ra sp tp fc (ms_fcsr last) lo B p g base n code h junk f
    ltac:(lia) width apart placed parent held pre1 held1 dst1 first whole pre2 pin2 hand2 files maps listing (unchanged last whole) facts).
Qed.

Theorem call D child L R m d st lb lib fk lo B p base n g
  ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc f sf junk :
  GzipFetchIndexedA.specification resv child -> 0<child<=D-272 -> child mod 8=0 -> db<=child -> 4368<=D -> GzipFetchLayoutA.required L fk ->
  0<n<=32768 -> 0<gz_skip g -> (GzReadM.GZ_RD_FUEL<=f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g<=sf)%nat ->
  F.pre resv D time L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g -> gz_mode g=GZ_READ ->
  GzipGetcInvokeA.conditions g -> GzBoundS.gz_bndU g -> W.rd_f2sA g d -> bv_unsigned a0=p ->
  (base+n<=lo \/ bv_unsigned sp<=base) -> GzipBulkReadComposeA.disjoint lib (GzReadP.in_buf base n) ->
  GzipBulkFetchBufferA.destination base n fk -> rw_cells img m base [CB (Z.to_nat n) junk] ->
  impl R (lift (sk f sf g) d) st (fun '((code,h),dx) sx Rx last=>
    Out.native resv D L R m d lb lib fk lo B p base n g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ((code,h),dx) sx Rx last /\
    Seek.facts f d n g code h dx)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz base) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAS.f_gz_read) fc None m (seg_rom img)).
Proof.
  intros refill fits align diagnostic deep layout width pending fuel many parent pinned held mode cond bounded file addr away apart placed dst.
  set (top:=bv_unsigned sp). set (save:=Gr.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
  set (goal:=fun '((code,h),dx) sx Rx last=>
    Out.native resv D L R m d lb lib fk lo B p base n g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ((code,h),dx) sx Rx last /\
    Seek.facts f d n g code h dx).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
  eapply (Start.enter resv D time L R m st d lb lib fk lo B p g base n);[exact deep|exact width|exact pending|exact addr|exact parent|exact pinned|exact held|exact away|exact dst|].
  intros mid pad b0 b1 b2 spill pre1 pin1 held1 dst1 first;apply evtF_done.
  pose proof pre1 as [(_ & _ & unique & _) (_ & _ & even & _ & _ & _ & _ & low & room & _ & (ids & _) & _)].
  change (d_alloc_n d+17<2^31) in room.
  set (accept:=fun '((code,h),dx) sx Rx last=>Seek.facts f d n g code h dx -> evtF img Rx (goal ((code,h),dx) sx Rx) last).
  apply D_DISPATCH_proofSA.implMDA_evtF_postSA.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplAKit.implMDA_mono.
  - eapply (Seek.observe resv f sf n R mid d lib p g st _ accept width pending bounded cond low ltac:(lia) ids unique held1 mode file).
    set (slots:=Gr.grd_spill1A pad p++save).
    assert (pre0:F.pre resv D 0 L R mid st d lb lib fk ra sp tp fc lo B).
    { destruct pre1 as [data (a & b & c & x & e & ff & j & i & cap & rest)].
      split;[exact data|]. do 8 (split;[assumption|]). split;[lia|exact rest]. }
    pose proof spill as (_ & (cells & stack & valid & _ & _) & sep & _).
    pose proof (GzipSkipCallerA.prepare resv 272 ra D child L R mid st d lb lib fk ra sp tp fc lo B
      ltac:(lia) eq_refl even fits diagnostic pre0 pin1 ltac:(lia) valid stack) as inner.
    destruct (GzipSkipCallerA.inputs mid d lib p g lb held1 mode cond file) as (_ & reader & owned).
    destruct ((proj1 (proj2 (proj1 held1))) mode) as (rh & wq & ui & wb & copy).
    pose proof (GzReadSkipNx.skip_nx_entry f sf g (ZHooksS.gs0 d) (conj rh (GzipGetcInvokeA.msgok mid d lib p g held1))
      (conj wb (conj wq ui)) (proj1 (proj2 file)) copy (proj1 cond) (proj1 file) fuel many) as nx.
    assert (pattern:Site.frame p slots) by (exists pad,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,ra;reflexivity).
    eapply (Site.run resv child (proj1 fits) align refill sf f p top lo B g d st L R lb lib fk mid layout (wz base) (wz n) ra gp tp
      t0 t1 t2 b0 b1 b2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ra fr fc slots accept fuel nx pending pattern (Z.le_refl 272) inner
      (proj1 (proj1 held1)) owned (conj reader (conj bounded file)) spill (proj1 pin1)).
    + intros rs sx dx mx libx fcx Rx h link u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 fx variants after clear.
      apply evtF_done. intro facts. assert (registers:rs=Site.registers p (wz base) (wz n)) by (destruct variants;assumption). subst rs.
      lazymatch goal with |- evtF _ _ _ ?last =>
        destruct (restored D child f L R Rx m mid st d lb lib fk ra sp tp fc lo B p base n g 0 h sx dx libx last slots junk
          deep fits align diagnostic width apart placed parent held pre1 pin1 held1 dst1 first spill eq_refl after facts) as (cur & framed)
      end.
      eapply evtF_mono;[eapply (Start.resume Rx mx lo p base n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad);
        [pose proof (Gr.word_rangeL a0 p addr);lia|exact framed]|].
      intros last (mf & head & edits & wm & valid2).
      unfold goal,Out.native;split;[|exact facts]. exists mf,libx,fcx;split.
      * exact (Frame.stack resv D L R m d lb lib fk lo B p base n g ra sp tp Rx mx mf sx dx libx fcx h deep width away cur edits wm valid2).
      * right;exact (conj eq_refl (conj clear head)).
    + intros sx dx mx libx fcx Rx h last after empty [ended formed]. apply evtF_done. intro facts.
      destruct ended as (link & u0 & u1 & u2 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & fx & fcy & ->).
      cbn [Gr.grd_ms0A ms_fcsr MS] in formed;subst fcy.
      lazymatch goal with |- evtF _ _ _ ?last =>
        destruct (restored D child f L R Rx m mid st d lb lib fk ra sp tp fc lo B p base n g (-1) h sx dx libx last slots junk
          deep fits align diagnostic width apart placed parent held pre1 pin1 held1 dst1 first spill eq_refl after facts) as (cur & framed)
      end.
      destruct framed as (_ & (kept & free & good & geo & cover) & _).
      destruct (Gr.grd_spill1_mergeA _ _ _ _ _ kept) as (bytes & merged).
      unfold Gr.grd_ms0A. eapply evtF_mono;[eapply GzipReadEntryA.gz_read_exit_walkA;
        exact (conj merged (conj free (conj good (conj geo cover))))|].
      intros last (-> & _). unfold goal,Out.native;split;[|exact facts]. exists mx,libx,fcx;split;[exact cur|].
      left;split;[reflexivity|]. unfold Out.abi. unfold top;rewrite Z_to_bv_bv_unsigned. do 15 eexists;reflexivity.
  - intros [[code h] dx] sx Rx last [next facts];exact (next facts).
Qed.
End Call.
