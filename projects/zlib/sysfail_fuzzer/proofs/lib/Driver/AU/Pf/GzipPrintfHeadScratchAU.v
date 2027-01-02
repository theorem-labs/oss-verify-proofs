(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfPhasesAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzLeafStateAU GzLeafKeepAU GzRepsCKeepAU GzRepsCAU GzDpostSeqAU
  GzEntryKitAU ArmStmtSAU AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SspCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfHeadFrameAU GzVprintfStepAU FwPf1U GzVprintfKitAU.
Import ListNotations.
Local Open Scope Z_scope.
Module E := GzipPrintfHeadFrameAU.
Module C := GzCallInstSAU.
Local Notation image := psegsAUS.
Local Notation map d bs := (LibBlkMapA.bmapA (DState.d_blocks d) bs).
Local Notation window d bs p g := (GzStateBlkA.gzfpA (map d bs) p g).
Local Notation spills ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Section Scratch.
Context {rc:runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation reserve resv := (fun L=>AMalloc_iface.aresv_ok L resv).
Local Notation GD := GzRepsCAU.gz_defrepCA.
Local Notation GI := GzRepsCAU.gz_infrepCA.
Lemma saved_avail m sp p w0 w8 :
  rw_cells image m (bv_unsigned sp-128) [C8 w0;C8 w8;C8 (Z_to_bv 64 (p+144))] ->
  GzVprintfPhasesAU.gzv_saved_avail m sp p.
Proof.
  intros cells. unfold GzVprintfPhasesAU.gzv_saved_avail.
  replace (bv_unsigned sp-112) with (bv_unsigned sp-128+16) by lia.
  exact (GzqRepCellsP.rw_cells_slice image m (bv_unsigned sp-128) _ 2 1 cells).
Qed.

Lemma frame m m' q w0 w8 w16 (dst:list cell) j :
  munch [(q,q+24)] m m' -> wmono image m m' ->
  rw_cells image m q (CB 24 j :: dst) -> rw_cells image m' q [C8 w0;C8 w8;C8 w16] ->
  exists j',rw_cells image m' q (CB 24 j'::dst).
Proof.
  intros edit mono both scratch.
  change (rw_cells image m q ([CB 24 j]++dst)) in both. apply Startup_kit.rw_cells_app in both as [_ remain].
  change (rw_cells image m (q+24) dst) in remain.
  apply (GzVprintfStepAU.gzv_scratch_joinA m' q w0 w8 w16 dst).
  change (rw_cells image m' q ([C8 w0;C8 w8;C8 w16]++dst)).
  apply Startup_kit.rw_cells_app;split;[exact scratch|].
  eapply DrvAgree.rw_cells_magree;[exact (DrvAgree.magree_of_munch image _ _ _ edit mono)|exact remain|].
  intros a in_spills. change (q+24<=a<q+24+Z.of_nat (cells_size dst)) in in_spills.
  cbn [outside fst snd];split;[lia|exact I].
Qed.

Theorem run resv FOK rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK
    p g lo B A VA fmt slots args ps r cn T mx sx dx bx gx fx Rx my w0 w8 w16 :
  E.pre resv FOK ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  E.state resv rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA fmt slots args r
    T mx sx dx bx gx fx Rx ->
  munch [(bv_unsigned sp-128,bv_unsigned sp-128+24)] mx my -> wmono image mx my -> mem_inv image my ->
  rw_cells image my (bv_unsigned sp-128) [C8 w0;C8 w8;C8 w16] ->
  E.state resv rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA fmt slots args r
    T my sx dx bx gx fx Rx.
Proof.
  intros input state mu wm inv scratch.
  pose proof input as (_ & _ & _ & _ & _ & _ & _ & _ & initial & _ & _ & _ & static & _ & _ & _ & _ & above & _).
  pose proof initial as [(heap0 & _) _].
  destruct state as ((j & old_frame) & stack & (md & rep & empty & strict & owns) & same & prior & kept & listed & sched & cfg
    & before & locale & bytes & area & arguments & _ & position & footprint & count & blk).
  pose proof before as [(heapx & _ & _ & _ & _ & sys & _ & _ & page & _) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). change (lo<=bv_unsigned sp-E.depth) in room.
  assert (wide:128<=E.depth) by (apply Z.leb_le;reflexivity). unfold GzCallAU.GZA_PAGE in page.
  assert (scratch_floor : ATOP<=bv_unsigned sp-128) by lia.
  assert (full_window:munch [(bv_unsigned sp-128,bv_unsigned sp)] mx my).
  { intros a outside_. apply mu. cbn [outside fst snd] in *;split;[lia|exact I]. }
  pose proof (GzEntryKitAU.gz_chg_of_munchA mx my lo (bv_unsigned sp) 128 ltac:(lia) ltac:(lia) full_window wm) as change_.
  pose proof (C.gzc_pre_frameA AI ArmStmtSAU.atraces_okA (reserve resv) E.depth T L Rx mx my sx dx LB bx FK ra sp tp fx lo B
    before room inv change_) as next.
  pose proof next as [(heap' & _ & _ & aux & _ & sys' & _ & schedule & _ & _ & runtime & glob & zero & shadow & _) _].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys') as (syscells & full & _).
  pose proof (A_dkitF.stk_wmonoA mx my lo (bv_unsigned sp-128) stack ltac:(pose proof (@ATOP_lo rc);unfold HIGHMEM_LO in *;lia) wm) as short.
  pose proof (frame mx my (bv_unsigned sp-128) w0 w8 w16 (spills ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
    j mu wm old_frame scratch) as frame'.
  assert (bounds:forall k,In k bx -> 0<=LibBlkMapA.ab3_addr k /\ 0<=LibBlkMapA.ab3_size k /\
      LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP).
  { intros k live. apply (C.gzc_aheap_below_lawA AI L Rx _ _ mx (GzCallAU.to_ablockS k) heapx).
    apply in_or_app;left;apply in_map;apply in_or_app;now right. }
  assert (newrep:GzLeafStateAU.gzrepA GD GI my (map dx bx) p gx).
  { eapply GzLeafStateAU.gzrepA_stk_chg with (lo:=lo)(sp:=bv_unsigned sp); [apply GzLeafKeepAU.gz_defrep_frame_of_keepA;exact GzRepsCKeepAU.gz_defrepCA_keepA
    |apply GzLeafKeepAU.gz_infrep_frame_of_keepA;exact GzRepsCKeepAU.gz_infrepCA_keepA|exact rep|exact owns|exact bounds|lia|exact wm|exact (proj2 change_)]. }
  pose proof (GzVprintfKitAU.gzv_blk_ofA GD GI my _ p gx newrep) as blk'.
  pose proof rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (k & found & addr & size) & _).
  pose proof (bounds k (LibBlkMapA.bmapA_In _ _ _ _ found)) as [kp [_ kh]].
  split;[exact frame'|]. split;[exact short|]. split.
  - split;[exact md|]. split;[exact newrep|]. split;[exact empty|]. split;[|exact owns].
    eapply FwPf1U.gzf_whinv_chgA with (lo:=lo)(sp:=bv_unsigned sp);first [exact strict|exact change_|lia].
  - split;[exact same|]. split.
    + pose proof prior as [(_ & _ & _ & _ & _ & _ & agreed & _ & _ & _ & survive & _) other].
      pose proof next as [(_ & rel & _ & _ & _ & _ & errno & _ & _) _].
      pose proof prior as [(fp0 & _) _].
      split;[|exact other]. refine (conj fp0 (conj inv (conj full (conj aux (conj heap' (conj rel
        (conj _ (conj syscells (conj _ (conj schedule (conj survive (conj runtime (conj glob (conj zero shadow)))))))))))))).
      * eapply (C.gzc_apres_transA AI);[exact agreed|]. eapply (C.gzc_apres_stk_lawA AI) with (lo:=lo).
        -- lia.
        -- intros h live. exact (proj2 (proj2 (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap0 live))).
        -- exact change_.
      * eapply C.gzc_errno_cell_lawA; exact errno.
    + split;[exact kept|]. split;[exact listed|]. split;[exact sched|]. split;[exact cfg|]. split;[exact next|]. split.
      * rewrite thread in locale |- *. eapply C.gzc_locpin_frameA with (lo:=lo)(sp:=bv_unsigned sp);
          first [exact locale|exact change_|lia|split;apply Z.leb_le;reflexivity].
      * split.
        -- eapply DrvAgree.bytes_at_magree; [exact (DrvAgree.magree_of_munch image _ _ _ full_window wm)|exact bytes|].
           intros byte_addr hh. rewrite length_app,F_fmt_fp_lib.zb_length in hh; cbn [length] in hh;rewrite Nat2Z.inj_add in hh.
           assert (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_iface.STATIC_SPLIT<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
           change (A+Z.of_nat (length fmt)+1<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_printf_iface.STATIC_SPLIT) in static.
           pose proof (proj1 (@ATOP_range rc));cbn [outside fst snd];split;[lia|exact I].
        -- split.
           ++ eapply DrvAgree.bytes_at_magree;[exact (DrvAgree.magree_of_munch image _ _ _ full_window wm)|exact area|].
              intros byte_addr hh;cbn [outside fst snd];split;[lia|exact I].
           ++ split;[exact (E.keep_arguments mx my _ p gx _ sp tp slots args scratch_floor full_window wm arguments)|].
              split;[eapply SspCellsA.ssp_cellsA;rewrite <-AInstanceFSAU.AI_SA_E;exact heap'|].
              exact (conj position (conj footprint (conj count blk'))).
Qed.
End Scratch.
