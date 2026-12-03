(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchIndexedAU GzipFetchLayoutAU.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst Frame Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzReadM GzBoundS GzReadSzPf GzGetsM GzGrowS_proof GzGrowS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadSkipW ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_loop gzgets_siteP_prefix gzgets_siteP_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzReadSAUW2 GzWriteSAU GzRepsCAU stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsLayoutFetchLoopAU GzipGetsNativeFetchAU GzipGetsFetchFrameAU
  GzipGetcCallerAU GzipGetsBufferedEntryAU GzipRuntimePinAU GzipFetchCallerFrameAU GzipGetsRefillWalkAU GzipGetsMemchrWindowAU GzipGetsFileStepAU.
Module F := GzipGetsNativeFetchAU.
Module Frame := GzipGetsFetchFrameAU.
Module Loop := GzipGetsLayoutFetchLoopAU.
Module W := GzipGetsRefillWalkAU.
Module Saved := GzipFetchCallerFrameAU.
Local Open Scope Z_scope. Import ListNotations.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.
Local Notation image := psegsAUS.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation pin := (GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU).
Local Notation hand := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Opaque GzReadM.GZ_RD_FUEL.
Lemma model {rc:runConstT} resv n h dx : 1<n ->
  lift resv (gzgets_siteP_prefix.RESTm n fuel (0,h)) dx=lift resv (gzgets_siteP_loop.LM fuel n (Z.to_nat (n-1)) (n-1) [] h) dx.
Proof.
  intro width;rewrite !ZliftSKitP.zliftS_gs0. unfold gzgets_siteP_prefix.RESTm,gzgets_siteP_prefix.LTm.
  rewrite (proj2 (Z.eqb_neq (n-1) 0) ltac:(lia));reflexivity.
Qed.
Theorem run {rc:runConstT} resv D child T L lb fk lo B p n R m st d lib g f0 Rx mid sx dx libx h fcx junk old
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 link r6 r7 r8 r10 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  let top:=bv_unsigned sp in let tracked:=Frame.tracked D L lb fk lo B p n sp tp R m d lib g in
  GzipFetchIndexedAU.specification resv child -> GzipFetchLayoutAU.required L fk -> 0<child<=D-144 -> child mod 8=0 -> 4528<=D -> 0<p<2^64 -> 1<n<=32768 ->
  pre resv D T L R m st d lb lib fk ra sp tp f0 lo B -> tracked Rx mid sx dx libx h ->
  pre resv D 15 L Rx mid sx dx lb libx fk ra sp tp fcx lo B -> pin mid tp -> hand mid dx libx p h ->
  Saved.saved Saved.gzgets p mid Rx top lo (GzipGetsBufferedEntryAU.slots junk p n 3++
    GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  rw_cells image mid io [CB 32769 old] -> rw_cells image mid p [C4 (wz (gz_have h))] ->
  GzReadM.gz_rhinv h -> gz_skip h=0 -> GzReadSzPf.SZ0 h -> GzReadSAUW2.rd_f2sA h dx ->
  0<=gz_pos h+gz_have h -> gz_pos h+(n-1)<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP ->
  impl Rx (lift resv (gzgets_siteP_prefix.RESTm n fuel (0,h)) dx) sx
    (Loop.finished lo p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 tracked)
    (MS (W.loop_regs p top link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz io) r6 r7 r8 r10 (n-1) t3 t4 t5 t6)
      fr (wz (AddrAUS.f_gzgets+(404-24))) fcx None mid (seg_rom image)).
Proof.
  intros top tracked fetch layout fits align depth ptr width original active parent pinned rep saved data have rh cleared stationary files lower upper.
  pose proof saved as (blk & (_ & _ & _ & _ & [area _]) & _ & fp).
  rewrite model by lia. pose proof (proj1 rh) as mode.
  pose proof (GzGrowS_proof.rhinv_have h rh) as size;unfold GzGrowS.GZ_B2 in size.
  destruct (Z.eq_dec (gz_have h) 0) as [empty|filled].
  - rewrite empty in have,lower. eapply ITreeAU2.implF_evtF;[exact (W.call_empty Rx mid p top link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    (wz io) r6 r7 r8 r10 (n-1) t3 t4 t5 t6 fr fcx blk fp area have)|].
  intros target ->. pose proof (GzReadSkipW.psiL_range h) as range.
  pose proof (Loop.run resv D child L lb fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk fuel
    fetch layout fits align depth ptr (Nat.le_refl _) tracked (Frame.fetched D L lb fk lo B p n ra sp tp resv T R m st d lib g f0 original ltac:(lia))
    (Frame.stored D L lb fk lo B p n ra sp tp resv T R m st d lib g f0 original ltac:(lia))
    (Z.to_nat (n-1)) 15 Rx mid sx dx libx h fcx fr [] old r6 r7 r8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
    ltac:(cbn [length];lia) ltac:(cbn [length];replace (n-0-1) with (n-1) by ring;lia)
    ltac:(lia) ltac:(lia) ltac:(cbn [length];lia) active parent pinned rep saved mode empty cleared stationary files
    (Forall_nil _) (stage_siteSA_io_proof.rw_cells_CB_prefixA mid io 0 32769 old data) data) as entire.
  cbv zeta in entire. change (Z.of_nat (length (@nil Z))) with 0 in entire;rewrite Z.add_0_r,Z.sub_0_r in entire. exact entire.
  - assert (positive:0<gz_have h) by lia. set (passes:=Z.to_nat (n-2)).
    assert (turns:Z.to_nat (n-1)=S passes) by (unfold passes;lia).
    assert (round:lift resv (gzgets_siteP_loop.LM fuel n (Z.to_nat (n-1)) (n-1) [] h) dx=
      lift resv (gzgets_siteP_model.gm_kround fuel n passes (n-1) [] h (0,h)) dx).
    { rewrite !ZliftSKitP.zliftS_gs0,turns,gzgets_siteP_loop.LM_have by lia;reflexivity. }
    rewrite round.
    destruct (GzipGetsMemchrWindowAU.source L Rx (ModelA.psa_m sx) lb libx fk mid dx p h n
      (proj1 (proj1 parent)) rep mode positive width) as (cursor & _ & _ & pointer & _).
    pose proof (W.search_ready false a0 Rx mid p top link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz io)
      r6 r7 r8 r10 (n-1) t3 t4 t5 t6 fr fcx (gz_have h) cursor ltac:(lia) ltac:(lia) blk fp area have pointer) as select.
    eapply ITreeAU2.implF_evtF;[exact select|]. intros at_scan ->.
    pose proof (stage_siteSA_io_proof.rw_cells_CB_prefixA mid io 0 32769 old data) as prefix.
    pose proof (GzipGetsFileStepAU.present false a0 (Some cursor) resv D 15 L Rx mid sx dx lb libx fk lo B p h n [] old junk ra sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fcx pointer
      depth ltac:(cbn [length];lia) mode cleared positive parent pinned rep saved prefix data) as walk.
    cbv zeta in walk;change (Z.of_nat (length (@nil Z))) with 0 in walk;rewrite Z.add_0_r,Z.sub_0_r in walk.
    eapply ITreeAU2.implF_evtF;[exact walk|]. intros last scanned.
    pose proof (Frame.stored D L lb fk lo B p n ra sp tp resv T R m st d lib g f0 original ltac:(lia)) as store.
    pose proof (Loop.run resv D child L lb fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk fuel
      fetch layout fits align depth ptr (Nat.le_refl _) tracked (Frame.fetched D L lb fk lo B p n ra sp tp resv T R m st d lib g f0 original ltac:(lia))
      store passes) as next.
    pose proof (GzReadSkipW.psiL_range (GzGetsM.gz_x_consume (gz_have h) h)) as range.
    pose proof (Loop.consume resv D child L lb fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk fuel
      fits depth ptr (Nat.le_refl _) tracked store passes next 15 Rx mid sx dx libx h fr fcx last [] old false h
      ltac:(cbn [length];lia) ltac:(cbn [length];replace (n-0-1) with (n-1) by ring;lia) positive rh cleared ltac:(lia) lower
      ltac:(cbn [length];lia) files active parent rep (Forall_nil _) scanned) as completed.
    cbv zeta in completed;change (Z.of_nat (length (@nil Z))) with 0 in completed;rewrite Z.sub_0_r in completed;exact completed.
Qed.
