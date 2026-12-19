(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Cells MState FP Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzipUngetcTail GzipUngetcNoRoom GzipUngetcOperation GzBoundS GzBoundS_proof GzReadM GzRdWBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzLeafStateAU GzRdOpsKSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrUngetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A42_walk GzHeapCloseAU GzipFreadInertAU GzipGetcIdleAU GzipGetcCallerAU
  GzipGetcInvokeAU BufferContractAU DriverAstrRepAU DriverAstrUngetcRoomSiteAU GzipUngetcEmptyAU
  GzipUngetcInsertAU GzipUngetcHandleAU GzipUngetcInputsAU GzipUngetcBufferPostAU DriverAstrUngetcBufferFiledAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcBufferedEntryAU GzipUngetcRoomReturnAU GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import ListNotations. Local Open Scope Z_scope.
Module Site := DriverAstrUngetcSiteAU.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation image := psegsAUS.
Local Notation thread := (wz RATP_A).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Theorem push_in_space {rc:runConstT} resv D F FB R d s m la lib g p ch low link t0 t1 t2 z1 z2 z3 a4 a5 a6 a7 u3 u4 u5 s8 s9 s10 t3 t4 t5 t6 fr fc Q :
  0<=ch<2^31 -> 0<p<2^64 -> 0<=ac_s1 F<2^64 -> ATOP<=ac_s1 F-64 -> p+248<=ac_s1 F-64 ->
  GzipGetcCallerAU.pre resv D GzRdOpsP.GZUNGETC_TICKS_W (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ret (wz(ac_s1 F)) thread fc (ac_lo F) (ac_ab F) ->
  handle m d lib p g -> GzBoundS.gz_bndU g -> GzipUngetcTail.space g -> GzipGetcInvokeAU.conditions g -> (0<gz_have g -> 0<gz_next g) ->
  mem_inv image m -> stk image m (ac_lo F) (ac_s1 F + -64) -> GzRdOpsNrLeafPfAU.nrl_geoA 64 (ac_s1 F) (ac_lo F) ->
  GzRdOpsNrLeafPfAU.nrl_fpA R 64 (ac_s1 F) -> gz_fpA R p ->
  rw_cells image m (ac_s1 F + -64) (GzipUngetcRoomReturnAU.saves low ret (wz(ac_sp F)) (wz(ac_s1 F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz(FB+224))) ->
  (forall mm i0 i1 b1 b2 b3 b4 b5 b6 b7,
     GzRdOpsKSAU.rdo_hpostWRKA gd gi snd p (ch,GzipBufferedUngetc.pushed ch g) m (bmapA (d_blocks d) lib) mm (bmapA (d_blocks d) lib) ->
     GzipGetcIdleAU.native_post D (wz(ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (win F FB)
       (fun x=>gzfpA (bmapA (d_blocks d) lib) p g x \/ GzReadP.no_buf x) (ac_lo F) m s d mm lib fc (ac_ab F) R ->
     Q (MS (arm_regsSAU F FB (wz(FB+224)) ret (wz(ac_gp F)) thread i0 i1 t2 (wz ch) b1 b2 b3 b4 b5 b6 b7
       (wz p) (wz ch) s8 s9 s10 (wz(V_A F)) t3 t4 t5 t6) fr (ret_pc ret) fc None mm (seg_rom image))) ->
  ExecF.evtF image R Q (MS (mkR link (wz(ac_s1 F + -64)) (wz(ac_gp F)) thread t0 t1 t2 (wz p) (wz(p+120)) (wz ch)
    z1 z2 z3 a4 a5 a6 a7 (wz SHB) u3 u4 u5 (wz p) (wz ch) s8 s9 s10 (wz(V_A F)) t3 t4 t5 t6)
    fr (wz (addr! (AddrAUS.f_gzungetc+0x174))) fc None m (seg_rom image)).
Proof.
  intros crange ptr top heap_stack below native hand bounded space conditions next valid st geo foot hf saved exit.
  pose proof space as (mode & size & room).
  assert (spword:bv_unsigned (wz(ac_s1 F))=ac_s1 F) by (apply unsigned_lit;lia).
  pose proof hand as ((rep & read & _) & owned).
  destruct (read mode) as (rhinv & wide & ui & wb & copy).
  assert (hpre:GzRdOpsKSAU.rdo_hpreKA g).
  { split;[exact rhinv|]. split;[exact (GzRdWBridge.gz_rdW_of_oi g wide ui wb)|].
    split;[exact (GzipGetcInvokeAU.msgok m d lib p g hand)|]. split;[exact copy|].
    split;[exact (proj1 conditions)|]. split;[exact (proj2 conditions)|exact bounded]. }
  set (table:=bmapA (d_blocks d) lib) in *.
  assert (all_blocks:gz_in_heapA table g ((ac_lb F++la)++lib)).
  { destruct owned as (unique & all & apart). split;[exact unique|]. split;[|exact apart]. intros id member.
    destruct (all id member) as (b & at_b & in_lib). exists b;split;[exact at_b|apply in_or_app;now right]. }
  destruct rep as (pa & ma & ia & oa & nx & stream & junk & how & eof & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    self & cells & pd1 & pd2 & z1len & z2len & ranges & rest & _ & _ & apart & handle_block).
  pose proof rhinv as (_ & _ & storage & _ & extent & _ & _ & _ & _ & _ & _ & _ & _ & _ & size_bound & _).
  destruct storage as [(zero & _)|(positive & bi & buf & bid & data & _ & _ & out & width)];[lia|].
  assert (active:GzStateP.gz_bufs g=true) by (unfold GzStateP.gz_bufs;rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia));reflexivity).
  pose proof rest as (_ & _ & _ & _ & buffers & _). destruct (buffers active) as [_ out_buffer].
  pose proof (proj1 (proj1 native)) as heap.
  destruct (GzipUngetcInputsAU.output_slot_with_space (ac_L F) R (psa_m s) ((ac_lb F++la)++lib) (ac_fk (arm_ctxA F FB))
    m table p g oa bid data (ac_s1 F) heap all_blocks apart heap_stack space out width next out_buffer)
    as (oa0 & oa_max & output_away & dst_stack & other & bounds & client & dst_fp & shfp & old & k & cell & sh & allowed).
  set (dst:=oa+(if gz_have g =? 0 then 2*gz_size g else gz_next g)-1) in *.
  assert (dst_index:oa+((if gz_have g =? 0 then 2*gz_size g else gz_next g)-1)=dst) by (unfold dst;ring).
  assert (dst_range:oa<=dst<oa+2*gz_size g).
  { unfold dst. destruct (Z.eqb_spec (gz_have g) 0);[lia|]. specialize (extent ltac:(lia)). specialize (next ltac:(lia));lia. }
  assert (dst_handle:dst+1<=p \/ p+248<=dst) by lia.
  assert (pos_range: -2^63<gz_pos g<2^63).
  { pose proof ranges as (_ & pr & _). unfold gz_s64 in pr. destruct bounded as [(_ & positive_pos) _].
    change (0<=gz_pos g+gz_have g) in positive_pos;lia. }
  assert (count:rw_cells psegsAUS m p [C4 (wz (gz_have g))]).
  { replace p with (p+Z.of_nat 0) at 1 by lia. exact (DriverAstrUngetcRoomSiteAU.field m p _ 0%nat _ cells eq_refl). }
  pose proof (DriverAstrUngetcRoomSiteAU.field m p _ 40%nat _ cells eq_refl) as capacity.
  change (rw_cells psegsAUS m (p+40) [C4 (wz (gz_size g))]) in capacity.
  set (outcome:=GzipBufferedUngetc.pushed ch g).
  assert (finish:forall mm i0 i1 b1 b2 b3 b4 b5 b6 b7,
    munch [(p,p+4);(p+8,p+24);(dst,dst+1);(p+92,p+96)] m mm -> wmono psegsAUS m mm ->
    mem_inv psegsAUS mm -> stk psegsAUS mm (ac_lo F) (ac_s1 F) ->
    rw_cells psegsAUS mm p (GzStateP.gz_cells outcome pa ma ia oa nx stream junk how eof rs fn ni no ao pad1 pad2 zr1 zr2) ->
    rw_cells psegsAUS mm dst [C1 (Z_to_bv 8 ch)] ->
    Q
      (MS (arm_regsSAU F FB (wz (FB+224)) ret (wz (ac_gp F)) (wz RATP_A) i0 i1 t2 (wz ch)
        b1 b2 b3 b4 b5 b6 b7 (wz p) (wz ch) s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
        fr (ret_pc ret) fc None mm (seg_rom psegsAUS))).
  { intros mm i0 i1 b1 b2 b3 b4 b5 b6 b7 changes writes valid' released cs byte.
    assert (updated:GzRdOpsKSAU.rdo_hpostWRKA gd gi snd p (ch,outcome) m table mm table).
    {
    pose proof (GzipUngetcHandleAU.public_handle_with_space m mm p ch g pa ma ia oa nx stream junk how eof rs fn ni no ao pad1 pad2 zr1 zr2
      table rest apart handle_block writes) as frame_update.
    specialize (frame_update ltac:(rewrite dst_index;exact changes)).
    destruct (frame_update ltac:(rewrite dst_index;exact client)
      ltac:(rewrite dst_index;exact dst_handle) ltac:(rewrite dst_index;exact other)
      bounds bid data space ltac:(lia) next out width output_away self ranges hpre pd1 pd2 z1len z2len cs
      ltac:(rewrite dst_index;exact byte)) as [updated _].
    exact updated. }
  assert (exit0:GzipGetcIdleAU.native_post D (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib
    (ac_fk (arm_ctxA F FB)) (fun x=>gzfpA table p g x \/ GzReadP.no_buf x) (ac_lo F) m s d mm lib fc (ac_ab F) R).
  { eapply (GzipUngetcBufferPostAU.call_post resv D);[exact native|exact changes|exact writes| | |exact valid'|now rewrite spword].
    - destruct self as (h & at_h & hb & hsize). rewrite out in out_buffer.
      destruct out_buffer as ((ob & at_o & obase & osize) & _).
      assert (in_heap:forall b chunk,In b (gz_blks g) -> table b=Some chunk ->
        In (GzCallAU.to_ablockS chunk) (GzCallAU.gz_blocksA (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)))).
      { intros b chunk member at_block. destruct (proj1 (proj2 all_blocks) b member) as (b' & found & listed).
        rewrite found in at_block;injection at_block as <-. apply in_or_app;left;now apply in_map. }
      pose proof (in_heap _ _ (or_introl eq_refl) at_h) as listed_h.
      pose proof (in_heap _ _ (GzUngetcRepP.owned_blks g bid (GzStateP.in_owned_out _ _ _ out)) at_o) as listed_o.
      unfold GzCallAU.gz_wr_okA. repeat apply Forall_cons;try apply Forall_nil;cbn [fst snd];right.
      all: first [exists h;split;[exact listed_h|lia]|exists ob;split;[exact listed_o|lia]].
    - rewrite out in out_buffer. destruct out_buffer as ((ob & at_o & obase & osize) & _).
      pose proof (GzStateP.in_owned_out _ _ _ out) as owned_o.
      repeat apply Forall_cons;try apply Forall_nil;cbn [fst snd];right;intros x hx;left.
      all: first [left;lia|right;exists bid,ob;split;[exact (GzUngetcRepP.owned_blks _ _ owned_o)|];
        split;[exact (GzLeafStateAU.owned_not_selfA table g p bid apart self owned_o)|];split;[exact at_o|lia]]. }
  exact (exit mm i0 i1 b1 b2 b3 b4 b5 b6 b7 updated exit0). }
  unfold dst in *. destruct (Z.eqb_spec (gz_have g) 0) as [empty0|nonempty].
  - rewrite empty0 in count.
    eapply GzipUngetcBufferedEntryAU.empty;[exact (proj1 ptr)|lia|exact valid|exact (proj1 foot)|exact handle_block|exact hf|exact count|].
    eapply GzipUngetcEmptyAU.empty with (g:=g)(k:=k)(lo:=ac_lo F);
      first [exact mode|exact oa0|exact pos_range|exact top|exact valid|exact st|exact saved|exact geo|exact foot|exact handle_block|
        exact hf|exact cells|exact client|exact dst_handle|exact cell|exact dst_fp|exact sh|exact allowed|exact shfp|
        solve [left;lia]|solve [lia]|lia|idtac].
    intros mm b1 b2 b3 b4 changes writes valid' released newcells byte.
    apply ExecF.evtF_done. eapply finish;try eassumption.
    unfold outcome,GzipBufferedUngetc.pushed;rewrite empty0,Z.eqb_refl,GzUngetcRepP.ungetc_cells_push_empty by exact ranges;exact newcells.
  - assert (nextpos:0<gz_next g) by (apply next;lia).
    eapply GzipUngetcBufferedEntryAU.room with (have:=gz_have g)(size:=gz_size g);
      first [exact (proj1 ptr)|exact valid|exact (proj1 foot)|exact handle_block|exact hf|exact count|exact capacity|lia|idtac].
    intros y1 y2. eapply GzipUngetcInsertAU.insert with (g:=g)(k:=k)(lo:=ac_lo F);
      first [exact mode|exact oa0|exact nextpos|exact pos_range|exact top|exact valid|exact st|exact saved|exact geo|exact foot|
        exact handle_block|exact hf|exact cells|exact client|exact dst_handle|exact cell|exact dst_fp|exact sh|exact allowed|exact shfp|
        solve [left;lia]|solve [lia]|lia|idtac].
    intros mm i1 b1 b2 b3 b4 b5 b6 changes writes valid' released newcells byte.
    apply ExecF.evtF_done. eapply finish;try eassumption.
    unfold outcome,GzipBufferedUngetc.pushed;rewrite (proj2 (Z.eqb_neq _ _) nonempty),
      (proj2 (Z.eqb_neq (gz_next g) 0) ltac:(lia)),GzUngetcRepP.ungetc_cells_push by exact ranges;exact newcells.
Qed.

Theorem push {rc:runConstT} resv D F FB R d s m la lib g p ch low link t0 t1 t2 z1 z2 z3 a4 a5 a6 a7 u3 u4 u5 s8 s9 s10 t3 t4 t5 t6 fr fc Q :
  0<=ch<2^31 -> 0<p<2^64 -> 0<=ac_s1 F<2^64 -> ATOP<=ac_s1 F-64 -> p+248<=ac_s1 F-64 ->
  GzipGetcCallerAU.pre resv D GzRdOpsP.GZUNGETC_TICKS_W (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ret (wz(ac_s1 F)) thread fc (ac_lo F) (ac_ab F) ->
  handle m d lib p g -> GzBoundS.gz_bndU g -> GzipBufferedUngetc.initialized g -> (0<gz_have g -> 0<gz_next g) ->
  mem_inv image m -> stk image m (ac_lo F) (ac_s1 F + -64) -> GzRdOpsNrLeafPfAU.nrl_geoA 64 (ac_s1 F) (ac_lo F) ->
  GzRdOpsNrLeafPfAU.nrl_fpA R 64 (ac_s1 F) -> gz_fpA R p ->
  rw_cells image m (ac_s1 F + -64) (GzipUngetcRoomReturnAU.saves low ret (wz(ac_sp F)) (wz(ac_s1 F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz(FB+224))) ->
  (forall mm i0 i1 b1 b2 b3 b4 b5 b6 b7,
     GzRdOpsKSAU.rdo_hpostWRKA gd gi snd p (ch,GzipBufferedUngetc.pushed ch g) m (bmapA (d_blocks d) lib) mm (bmapA (d_blocks d) lib) ->
     GzipGetcIdleAU.native_post D (wz(ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (win F FB)
       (fun x=>gzfpA (bmapA (d_blocks d) lib) p g x \/ GzReadP.no_buf x) (ac_lo F) m s d mm lib fc (ac_ab F) R ->
     Q (MS (arm_regsSAU F FB (wz(FB+224)) ret (wz(ac_gp F)) thread i0 i1 t2 (wz ch) b1 b2 b3 b4 b5 b6 b7
       (wz p) (wz ch) s8 s9 s10 (wz(V_A F)) t3 t4 t5 t6) fr (ret_pc ret) fc None mm (seg_rom image))) ->
  ExecF.evtF image R Q (MS (mkR link (wz(ac_s1 F + -64)) (wz(ac_gp F)) thread t0 t1 t2 (wz p) (wz(p+120)) (wz ch)
    z1 z2 z3 a4 a5 a6 a7 (wz SHB) u3 u4 u5 (wz p) (wz ch) s8 s9 s10 (wz(V_A F)) t3 t4 t5 t6)
    fr (wz (addr! (AddrAUS.f_gzungetc+0x174))) fc None m (seg_rom image)).
Proof.
  intros crange ptr top heap_stack below native hand bounded ready next valid st geo foot hf saved exit.
  eapply push_in_space;try eassumption.
  - exact (GzipUngetcTail.space_at_entry g ready).
  - destruct ready as (_ & again & _ & size & _). apply GzipGetcInvokeAU.no_retry;[exact again|lia].
Qed.
