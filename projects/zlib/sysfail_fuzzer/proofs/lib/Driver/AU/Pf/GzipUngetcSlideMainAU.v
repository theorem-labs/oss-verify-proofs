(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Cells MState FP Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzipUngetcNoRoom GzipUngetcOperation GzBoundS GzBoundS_proof GzReadM GzRdWBridge.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcShadowA GzUngetcCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcSlideAU GzipUngetcSlideInputsAU GzipUngetcSlideHandleAU GzipUngetcRoomReturnAU.
Import ListNotations. Local Open Scope Z_scope.
Module Site := DriverAstrUngetcSiteAU.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcBufferedEntryAU GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation image := psegsAUS.
Local Notation thread := (wz RATP_A).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
Theorem push {rc:runConstT} resv D F FB R d s m la lib g p ch low link t0 t1 t2 z1 z2 z3 a4 a5 a6 a7 u3 u4 u5 s8 s9 s10 t3 t4 t5 t6 fr fc Q :
  0<=ch<2^31 -> 0<p<2^64 -> 0<=ac_s1 F<2^64 -> ATOP<=ac_s1 F-64 -> p+248<=ac_s1 F-64 ->
  GzipGetcCallerAU.pre resv D GzRdOpsP.GZUNGETC_TICKS_W (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ret (wz(ac_s1 F)) thread fc (ac_lo F) (ac_ab F) ->
  handle m d lib p g -> GzBoundS.gz_bndU g -> GzipUngetcTail.space g -> GzipGetcInvokeAU.conditions g -> 0<gz_have g -> gz_next g=0 ->
  mem_inv image m -> stk image m (ac_lo F) (ac_s1 F + -64) -> GzRdOpsNrLeafPfAU.nrl_geoA 64 (ac_s1 F) (ac_lo F) ->
  GzRdOpsNrLeafPfAU.nrl_fpA R 64 (ac_s1 F) -> gz_fpA R p ->
  rw_cells image m (ac_s1 F + -64) (GzipUngetcRoomReturnAU.saves low ret (wz(ac_sp F)) (wz(ac_s1 F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz(FB+224))) ->
  (forall mm i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6,
     GzRdOpsKSAU.rdo_hpostWRKA gd gi snd p (ch,GzipBufferedUngetc.pushed ch g) m (bmapA (d_blocks d) lib) mm (bmapA (d_blocks d) lib) ->
     GzipGetcIdleAU.native_post D (wz(ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (win F FB)
       (fun x=>gzfpA (bmapA (d_blocks d) lib) p g x \/ GzReadP.no_buf x) (ac_lo F) m s d mm lib fc (ac_ab F) R ->
     Q (MS (arm_regsSAU F FB (wz(FB+224)) ret (wz(ac_gp F)) thread i0 i1 i2 (wz ch) b1 b2 b3 b4 b5 b6 b7
       (wz p) (wz ch) s8 s9 s10 (wz(V_A F)) i3 i4 i5 i6) fr (ret_pc ret) fc None mm (seg_rom image))) ->
  ExecF.evtF image R Q (MS (mkR link (wz(ac_s1 F + -64)) (wz(ac_gp F)) thread t0 t1 t2 (wz p) (wz(p+120)) (wz ch)
    z1 z2 z3 a4 a5 a6 a7 (wz SHB) u3 u4 u5 (wz p) (wz ch) s8 s9 s10 (wz(V_A F)) t3 t4 t5 t6)
    fr (wz (addr! (AddrAUS.f_gzungetc+0x174))) fc None m (seg_rom image)).
Proof.
  intros crange ptr top heap_stack below native hand bounded space conditions positive_have next valid st geo foot hf saved commit.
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
  pose proof (GzipUngetcSlideInputsAU.source_with_space (ac_L F) R (psa_m s) ((ac_lb F++la)++lib) (ac_fk (arm_ctxA F FB)) m table p g oa bid data
    (ac_s1 F) heap all_blocks apart heap_stack space positive_have next out width out_buffer) as input.
  set (w:=length data) in *. set (n:=Z.to_nat (gz_have g)) in *.
  change (Z.of_nat w=2*gz_size g) in width.
  destruct input as (out_low & out_high & out_handle & out_stack & other & bounds & client & range & sh_range &
    r & bytes & last & shadow & byte_len & whole_bytes & live).
  assert (have:gz_have g=Z.of_nat n) by (unfold n;lia).
  assert (room_nat:(0<n<w)%nat) by lia.
  assert (pos_range: -2^63<gz_pos g<2^63).
  { pose proof ranges as (_ & pr & _). unfold gz_s64 in pr. destruct bounded as [(_ & positive_pos) _].
    change (0<=gz_pos g+gz_have g) in positive_pos;lia. }
  assert (count:rw_cells psegsAUS m p [C4 (wz (gz_have g))]).
  { replace p with (p+Z.of_nat 0) at 1 by lia. exact (DriverAstrUngetcRoomSiteAU.field m p _ 0%nat _ cells eq_refl). }
  pose proof (DriverAstrUngetcRoomSiteAU.field m p _ 40%nat _ cells eq_refl) as capacity.
  change (rw_cells psegsAUS m (p+40) [C4 (wz (gz_size g))]) in capacity.
  eapply GzipUngetcBufferedEntryAU.room with (have:=gz_have g)(size:=gz_size g);
    [exact (proj1 ptr)|lia|lia|lia|exact valid|exact (proj1 foot)|exact handle_block|exact hf|exact count|exact capacity|].
  intros y1 y2. eapply GzipUngetcSlideAU.shift with (g:=g)(lo:=ac_lo F)(w:=w)(n:=n)(oa:=oa);
    [exact mode|exact next|exact have|lia|exact room_nat|lia|exact byte_len|exact top|exact (proj1 ptr)|exact out_low|
     exact client|exact out_handle|left;exact out_stack|exact valid|exact st|exact (GzUngetcCellsA.gzua_cells_flat _ _ _ _ saved)|
     exact geo|exact foot|left;exact below|exact handle_block|exact hf|exact cells|exact whole_bytes|exact range|exact last|exact shadow|exact sh_range|].
  intros ms u1 u2 slide_u4 slide_u5 u6 moved wms mis sts frs blks cellss bufs shs.
    set (gs:=GzRdOpsM.gz_slide g) in *.
    destruct (GzipUngetcSlideHandleAU.represented_in_space m ms table p g pa ma ia oa bid data bytes space positive_have next out
      ltac:(lia) rest apart handle_block blks client out_handle other bounds wms moved byte_len live bufs shs hpre ranges)
      as (rest_s & apart_s & pre_s & ranges_s & ready_s & next_s & same).
    assert (hs:gz_have gs=gz_have g) by reflexivity. assert (ss:gz_size gs=gz_size g) by reflexivity.
    assert (ns:gz_next gs=Z.of_nat w-Z.of_nat n) by (unfold gs;rewrite GzUngetcRepP.slide_next;lia).
    set (ds:=GzUngetcInvP.slide_list (2*gz_size g) (gz_have g) data).
    assert (data_s:gz_out gs=Some (bid,ds)) by (unfold gs,ds;rewrite GzUngetcInvP.slide_out,out;reflexivity).
    assert (width_s:Z.of_nat (length ds)=2*gz_size gs) by (unfold ds;rewrite ss;apply GzUngetcInvP.slide_list_len;lia).
    set (dst:=(oa+gz_next gs-1)).
    assert (dest:dst=oa+Z.of_nat w-Z.of_nat n-1).
    { unfold dst;rewrite ns;lia. }
    assert (inside:oa<=dst<oa+Z.of_nat w) by lia.
    assert (dest_client:amem_rng dst 1) by (unfold amem_rng in *;destruct client;[left|right];lia).
    assert (dest_fp:ExecF.rng R dst 1) by (eapply ExecF.rng_sub;[exact range|lia|lia]).
    assert (dest_shfp:ExecF.rng R (shadow_of dst) 1).
    { eapply ExecF.rng_sub;[exact sh_range| |];unfold nshz,shadow_of;rewrite !Z.shiftr_div_pow2 by lia;
        change (2^3) with 8;Z.div_mod_to_equations;lia. }
    destruct (GzUngetcShadowA.gzua_shz_one psegsAUS ms oa (Z.of_nat w) dst ltac:(lia) ltac:(lia) ltac:(lia)
      (proj1 shs) inside) as (k & dest_shadow & dest_ok).
    destruct (GzUngetcCellsA.gzua_cells_three _ _ _ _ _ (Z.to_nat (dst-oa)) bufs ltac:(lia)) as (_ & dest_cell & _).
    replace (oa+Z.of_nat (Z.to_nat (dst-oa))) with dst in dest_cell by lia.
  assert (saves:rw_cells psegsAUS ms (ac_s1 F + -64) (GzipUngetcRoomReturnAU.saves low ret (wz (ac_sp F)) (wz (ac_s1 F))
    (wz FB) (wz (shadow_of FB)) (wz FB) (wz (FB+224)))).
  { eapply GzUngetcCellsA.gzua_cells_rebytes;[exact frs|exact (proj1 (proj1 saved))|]. cbn [cells_bytes cbytes];now rewrite app_nil_r. }
  assert (same_push:GzipBufferedUngetc.pushed ch g=GzipBufferedUngetc.pushed ch gs).
  { unfold GzipBufferedUngetc.pushed;rewrite hs,(proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)),next,Z.eqb_refl,
      (proj2 (Z.eqb_neq (gz_next gs) 0) ltac:(lia));reflexivity. }
  assert (dest_handle:dst+1<=p \/ p+248<=dst) by lia.
  rewrite <-ns.
  eapply GzipUngetcInsertAU.store with (g:=gs)(lo:=ac_lo F)(k:=k)(a1:=y1)(a4:=a4)(a5:=a5).
  all: try fold dst;try solve [eassumption|exact mode|exact pos_range|rewrite hs;lia|left;lia|pose proof (proj1 ptr);lia|rewrite ns;lia|lia].
  intros mm i1 b1 b2 b3 b4 b5 b6 changes writes valid' released cs byte.
  fold dst in changes,byte.
    assert (other_s:gz_wr_apartA table (gz_ownedA (gz_set_out None gs)) dst 1).
    { intros id chunk member at_chunk. change (In id (gz_ownedA (gz_set_out None g))) in member.
      destruct (Z_le_dec (ab3_addr chunk+ab3_size chunk) dst) as [left_of|after_end];[now right|left].
      destruct (Z_le_dec (dst+1) (ab3_addr chunk)) as [right_of|before_start];[assumption|].
      assert (within:ab3_addr chunk<=dst<ab3_addr chunk+ab3_size chunk) by (clear -after_end before_start;lia).
      exfalso. pose proof (other id chunk dst member at_chunk within) as external. clear -inside external;lia. }
    assert (bounds_s:forall b chunk,In b (gz_ownedA gs) -> table b=Some chunk ->
      0<=ab3_addr chunk<2^47 /\ 0<=ab3_size chunk /\ ab3_addr chunk+ab3_size chunk<=2^47).
    { unfold gz_ownedA;rewrite same;exact bounds. }
  assert (index:oa+((if gz_have gs =? 0 then 2*gz_size gs else gz_next gs)-1)=dst).
  { unfold dst;rewrite (proj2 (Z.eqb_neq (gz_have gs) 0) ltac:(lia));ring. }
  assert (outcome_cells:rw_cells psegsAUS mm p (GzStateP.gz_cells (GzipBufferedUngetc.pushed ch gs)
    pa ma ia oa nx stream junk how eof rs fn ni no ao pad1 pad2 zr1 zr2)).
  { unfold GzipBufferedUngetc.pushed;rewrite (proj2 (Z.eqb_neq (gz_have gs) 0) ltac:(lia)),
      (proj2 (Z.eqb_neq (gz_next gs) 0) ltac:(lia)),GzUngetcRepP.ungetc_cells_push by exact ranges_s;exact cs. }
  pose proof (GzipUngetcHandleAU.public_handle_with_space ms mm p ch gs pa ma ia oa nx stream junk how eof rs fn ni no ao pad1 pad2 zr1 zr2
      table rest_s apart_s blks writes) as frame_update.
  specialize (frame_update ltac:(rewrite index;exact changes)).
  destruct (frame_update ltac:(rewrite index;exact dest_client) ltac:(rewrite index;exact dest_handle) ltac:(rewrite index;exact other_s)
    bounds_s bid ds ready_s ltac:(lia) ltac:(intro;exact next_s) data_s width_s ltac:(rewrite ss,<-width;exact out_handle)
    self ranges_s pre_s pd1 pd2 z1len z2len outcome_cells ltac:(rewrite index;exact byte)) as (updated & _).
  assert (total:wmono psegsAUS m mm) by (eapply wmono_trans;eassumption).
  assert (changes_all:munch [(p,p+248);(oa,oa+Z.of_nat w)] m mm).
  { intros x outside. cbn [Frame.outside fst snd] in outside. destruct outside as (nohandle & nobuf & _).
    rewrite (changes x);[apply moved|];cbn [Frame.outside fst snd];repeat split;lia. }
  assert (exit:GzipGetcIdleAU.native_post D (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib
    (ac_fk (arm_ctxA F FB)) (fun x=>gzfpA table p g x \/ GzReadP.no_buf x) (ac_lo F) m s d mm lib fc (ac_ab F) R).
  { eapply (GzipUngetcBufferPostAU.call_post resv D);[exact native|exact changes_all|exact total| | |exact valid'|now rewrite spword].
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
  apply ExecF.evtF_done. rewrite <-same_push in updated. eapply commit; eassumption.
Qed.
