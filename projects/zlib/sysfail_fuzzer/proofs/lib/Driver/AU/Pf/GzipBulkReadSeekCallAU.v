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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzRepsCAU GzReadSAUW2 D_DISPATCH_proofSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadSeekReturnAU GzipBulkReadSeekSetupAU
  GzipBulkFetchCallAU GzipSkipLayoutEntryAU GzipFetchLayoutAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module Loop:=GzipBulkReadLoopAU. Module Frame:=GzipBulkReadSeekFrameAU.
Module Seek:=GzipBulkReadSeekModelAU. Module Out:=GzipBulkReadSeekReturnAU. Module Site:=GzipBulkReadSeekSiteAU.
Module Start:=GzipBulkReadStartAU. Module Gr:=GzipReadFrameAU. Module W:=GzReadSAUW2.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation time:=GzReadPW2.GZREAD_TICKS_W.
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation sk:=gzgets_siteP_prefix.skl. Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem call D child L R m d st lb lib fk lo B p base n g
  ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc f sf junk :
  GzipSkipLayoutEntryAU.indexed resv child -> 0<child<=D-240 -> child mod 8=0 -> 4368<=D -> GzipFetchLayoutAU.required L fk ->
  0<n<=32768 -> 0<gz_skip g -> (GzReadM.GZ_RD_FUEL<=f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g<=sf)%nat ->
  F.pre resv D time L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g -> gz_mode g=GZ_READ ->
  GzipGetcInvokeAU.conditions g -> GzBoundS.gz_bndU g -> W.rd_f2sA g d -> bv_unsigned a0=p ->
  (base+n<=lo \/ bv_unsigned sp<=base) -> GzipBulkReadComposeAU.disjoint lib (GzReadP.in_buf base n) ->
  GzipBulkFetchBufferAU.destination base n fk -> rw_cells img m base [CB (Z.to_nat n) junk] ->
  impl R (lift (sk f sf g) d) st (fun '((code,h),dx) sx Rx last=>
    Out.native resv D L R m d lb lib fk lo B p base n g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ((code,h),dx) sx Rx last /\
    Seek.facts f d n g code h dx)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz base) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_read) fc None m (seg_rom img)).
Proof.
  intros skip fits align deep layout width pending fuel many parent pinned held mode cond bounded file addr away apart placed dst.
  set (top:=bv_unsigned sp). set (q:=top-240). set (link:=wz (AddrAUS.f_gz_read+128)).
  set (goal:=fun '((code,h),dx) sx Rx last=>
    Out.native resv D L R m d lb lib fk lo B p base n g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ((code,h),dx) sx Rx last /\
    Seek.facts f d n g code h dx).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
  eapply (Start.branch resv D time L R m st d lb lib fk lo B p g base n);[exact deep|exact width|lia|exact addr|exact parent|exact pinned|exact held|].
  intros pad mid b1 slots edits mono pre1 pin1 held1. rewrite (proj2 (Z.eqb_neq (gz_skip g) 0) ltac:(lia)).
  unfold GzipBulkReadEntryAU.branch. rewrite (proj2 (Z.eqb_neq (gz_skip g) 0) ltac:(lia)).
  pose proof slots as (cells & stack & valid & geo & cover).
  eapply evtF_cut;[eapply Site.enter;exact cover|]. intros landing ->. apply evtF_done.
  pose proof pre1 as [(_ & _ & unique & _) (_ & _ & _ & _ & _ & _ & _ & low & room & _ & (ids & _) & _)].
  change (d_alloc_n d+17<2^31) in room.
  assert (dst1:rw_cells img mid base [CB (Z.to_nat n) junk]).
  { eapply rw_cells_transport;[exact dst|exact edits|exact mono|]. cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r,Z2Nat.id by lia. intuition lia. }
  destruct (GzipBulkReadStackAU.run resv D time L R m mid st d lb lib fk ra sp tp fc lo B p g deep parent pinned held edits mono valid)
    as (first & _).
  set (accept:=fun '((code,h),dx) sx Rx last=>Seek.facts f d n g code h dx -> evtF img Rx (goal ((code,h),dx) sx Rx) last).
  apply D_DISPATCH_proofSAU.implMDA_evtF_postSAU.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (Seek.observe resv f sf n R mid d lib p g st _ accept width pending bounded cond low ltac:(lia) ids unique held1 mode file).
    eapply (GzipSkipLayoutEntryAU.call_from resv 240 ltac:(lia) eq_refl link eq_refl D time child L R mid st d lb lib fk ra sp gp tp fc lo B p g f sf).
    + exact skip.
    + exact layout.
    + exact fits.
    + change (15<=17);lia.
    + exact pre1.
    + exact valid.
    + exact stack.
    + exact pin1.
    + exact held1.
    + destruct (Start.facts resv D time L R mid st d lb lib fk ra sp tp fc lo B p g deep pre1 held1) as (_ & _ & _ & _ & lowp & highp & _);lia.
    + exact mode.
    + exact pending.
    + exact cond.
    + exact (proj1 bounded).
    + unfold GzBoundS.GZ_STEP;pose proof (proj2 bounded);lia.
    + exact file.
    + exact fuel.
    + exact many.
    + intros code h gh es dx sx Rx u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fx fcx mx libx
        traced log inv events cost tick fresh live outcome spent schedule cfg count child_post listing maps files2 hand2 facts.
      set (saved:=Gr.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
      set (callee:=MS (mkR link (wz q) gp tp u0 u1 u2 (wz p) s1 (wz code) y1 y2 y3 y4 y5 y6 y7
        (wz 0) (wz n) s4 s5 s6 (wz SHB) s8 s9 s10 (wz base) u3 u4 u5 u6) fx link fcx None mx (seg_rom img)).
      destruct (GzipBulkFetchCallAU.frame resv D time child L R Rx mid st d lb lib fk ra sp tp fc lo B p g sx dx mx libx fcx 0 (CB 136 pad::saved)
        fits align eq_refl ltac:(lia) pre1 pin1 cells held1 child_post schedule cfg ltac:(lia)) as (kept & whole & preserves & reenter).
      destruct (reenter (Loop.budget d dx) ltac:(unfold Loop.budget,GzReadPW2.GZREAD_TICKS_W;lia)) as (pre2 & pin2).
      pose proof (Frame.record resv D L R Rx m mid mx st sx d dx lb lib libx fk ra sp tp fc fcx lo B p g base n code h junk f
        ltac:(lia) width apart placed parent held pre1 held1 dst1 (first _) whole pre2 pin2 hand2 files2 maps listing (preserves callee whole) facts) as now.
      pose proof child_post as [(_ & valid2 & stack2 & _) _].
      pose proof (Start.facts resv D (Loop.budget d dx) L Rx mx sx dx lb libx fk ra sp tp fcx lo B p h deep pre2 hand2)
        as [(_ & _ & geo2 & cover2) _].
      assert (word:bv_unsigned (wz (bv_unsigned sp-240))=bv_unsigned sp-240).
      { apply wa_unsigned. destruct geo2 as (floor & _ & _ & lower & _).
        pose proof (Gr.word_rangeL sp _ eq_refl);unfold HIGHMEM_LO in lower;lia. }
      rewrite word in stack2. destruct outcome as [->|[-> clear]].
      * eapply evtF_mono;[eapply Site.failure;[exact geo2|exact cover2|]|].
        { apply (proj1 (Startup_kit.rw_cells_app img mx q [CB 136 pad] saved)) in kept. exact (proj2 kept). }
        intros last ->. unfold goal,Out.native. split;[|exact facts]. exists mx,libx,fcx. split;[exact now|].
        left;split;[reflexivity|]. unfold Out.abi. rewrite Z_to_bv_bv_unsigned. do 15 eexists;reflexivity.
      * eapply evtF_mono;[eapply (GzipBulkReadSeekSetupAU.resume resv D (Loop.budget d dx) L Rx mx sx dx lb libx fk lo B p h base n ra sp gp tp);
          [exact deep|exact width|exact pre2|exact pin2|exact hand2|exact (conj kept (conj stack2 (conj valid2 (conj geo2 cover2))))]|].
        intros last (mf & head & writes & wm & good). unfold goal,Out.native;split;[|exact facts]. exists mf,libx,fcx;split.
        -- exact (Frame.stack resv D L R m d lb lib fk lo B p base n g ra sp tp Rx mx mf sx dx libx fcx h deep width away now writes wm good).
        -- right;exact (conj eq_refl (conj clear head)).
  - intros [[code h] dx] sx Rx last [next facts]. exact (next facts).
Qed.
End Call.
