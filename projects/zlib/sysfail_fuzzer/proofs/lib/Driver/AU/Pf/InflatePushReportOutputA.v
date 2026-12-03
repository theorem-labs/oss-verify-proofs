(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushReportEntryA InflatePushReportFrameA
  InflatePushReportWalkA InflatePushGuardA InflateCopyBodyA DeflateParamsBufferA
  LiteralReportAU MessageHeapAU BufferSourceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_nsiteS AFpZoneSAU ArmFrameKitSA
  ArmFrameEntSA ASpKitSAU A_hinsPfA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes AFpZone AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflatePushResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A20_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import ListNotations.
Local Open Scope Z_scope.
Module Entry := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportEntryA.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportWalkA.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportFrameA.
Module Guard := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.
Module Source := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.
Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Base := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.
#[local] Abbreviation opened := (Heap.MemInvAo LR HP AI).
#[local] Abbreviation label := AddrAUS.d___str__145.
Definition report_return := wz (addr! (AddrAUS.f_dsl_step + 0x1aa0)).
Definition what := DslBytes.s "inf_push"%string.

 
Definition payload W m outp bytes :=
  Source.located (Source.Output outp) m /\ bytes_at psegsAUS m outp (Stdio.to_bytes bytes) /\
  Forall (fun b=>0<=b<256) bytes /\ zlength bytes<=16384 /\
  disjoint_from W outp (zlength bytes) /\ disjoint_from W AddrAUS.d_sc_out 8.

Lemma payload_keep W m mx outp bytes :
  payload W m outp bytes -> munch W m mx -> wmono psegsAUS m mx -> payload W mx outp bytes.
Proof.
  intros ((pos & ptr) & data & typed & size & away & global) changed mono.
  split;[split;[exact pos|eapply rw_cells_transport;[exact ptr|exact changed|exact mono|exact global]]|].
  split.
  - eapply bytes_at_transport;[exact data|exact changed|]. unfold Stdio.to_bytes;rewrite length_map;exact away.
  - exact (conj typed (conj size (conj away global))).
Qed.

 
Local Lemma same_pointer m mr d dr la outp :
  scratch_okA m d la -> scratch_okA mr dr la ->
  rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)] ->
  rw_cells psegsAUS mr AddrAUS.d_sc_out [C8 (wz outp)].
Proof.
  intros (_ & _ & _ & _ & before & p1 & p2 & p3 & p4 & a1 & a2 & a3 & a4 & j1 & j2 & j3
     & layout & _ & old & _) (_ & _ & _ & _ & after & q1 & q2 & q3 & q4 & b1 & b2 & b3 & b4 & k1 & k2 & k3
     & layout' & _ & fresh & _) source.
  assert (words:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_C8_eqHA _ _ _ _ source old).
  rewrite words. rewrite layout in layout'. apply (f_equal (@rev _)) in layout'.
  rewrite !rev_app_distr in layout'. cbn [rev app] in layout'. injection layout';intros;congruence.
Qed.

Section Output.
Context {rc:runConstT} (F:actxA) (FB:Z) (sv:list word) (resv:list (Z*Z))
  (d0 d:DS) (s:PStateA) (m:mem) (c:vmc) (la lbl:list (aptrA*Z*Z)) (ha:Z->option Z) (err:word)
  (slot:N) (hn:Z) (z:zstrm) (ist:inflate_state) (pv inp outp:Z) (input:list Z) (cap fl:N).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let vm:=V_A F.
Let flush:=ZArmsGen.inf_flushes fl. Let size:=zlength input. Let count:=Z.of_N cap.
Variables (s0 s2 s3 s4_other s9_other s11_other:word) (R:footprint)
  (st':inflate_state) (zr:ZRet) (hd':GzHeader.gz_header) (dr:DS) (sr:PStateA) (R':footprint) (ms:machine_state).
Let code:=zr_rc zr. Let bytes:=zr_output zr. Let used:=zlength bytes.
Let final:=InflatePushResult.file dr slot hn (zr_strm zr) st' (is_head ist) hd'.
Let line:=S_A20_proof.push_line20 (DslZlib.WB_OF hn) flush size count code (size-zr_consumed zr).
Let cn:=U_vnote.vnote_vmc 1 c line (U_vnote.vnote_emitted c (zlength line)).
Variables (dn:DS) (sn:PStateA) (Rn:footprint) (mn:machine_state).

Definition report_post (r:unit*DS) srpt Rrpt mrpt :=
  Zone.fpk (ac_L G) Rn Rrpt /\
  Note.note_postA LR HP AI G dn cn (firstn 239 (DslState.report_line what code bytes)) (ms_mem mn) sp
    report_return s0 (wz sp) s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) (wz used) (wz Guard.output_base) (wz vm) (wz code) r srpt Rrpt mrpt.

Theorem after_note_with_payload extra nl hp ra gp tp r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 :
  239<=extra<=ARM_OUT_MAX -> C.ctx23 resv F FB sv -> C.room23 d0 21 d -> fpA F R ->
  opened G R d s m c la lbl err -> 0<outp<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)] ->
  count<=16384 -> (slot<16)%N -> h_p (nthN slot (d_h d) h_empty)=Some (ZO_inf z ist) -> nthN slot (pws c) 0=pv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha m d (pws c) la lbl ->
  Native.infw_postA AI ra (wz sp) gp tp r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
    (ac_L G) R d s (ac_lb G++la) lbl (ac_fk G) ha (ac_lo G) pv inp outp count hp input ist
    (DslZlib.hd_lookup (zt_heads (d_t d)) (is_head ist)) m (((st',zr),hd'),dr) sr R' ms ->
  opened G R' final sr (ms_mem ms) c la (nl++lbl) err -> s9_other=wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushGuardA.output_base ->
  Entry.report_post F FB c slot hn ist pv input cap fl s0 s2 s3 s4_other s9_other
    st' zr hd' dr R' ms (tt,dn) sn Rn mn ->
  payload (Note.noteWA G sp) (ms_mem mn) outp bytes /\
  fpA F Rn /\ h_p (nthN slot (d_h dn) h_empty)=Some (ZO_inf (zr_strm zr) st') /\
  d_out_bytes dn+extra<2^63 /\
  implMDA Rn (DslZlibDS.zreport psa_so set_so_psa what code bytes dn) sn report_post mn.
Proof.
  intros reserve (ctx & top & fake & _ & _) ((room & _) & _ & progress & _) fp before pointer global capacity small selected word library
    native returned base (mx & spill & spill_writable & spill_mem &  spill_pres & growth & first).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx fake) as (site & free0 & free3 & _).
  pose proof ctx as (aligned & floor & depth & upper & ceiling & _ & _ & layout_top & fake_range & _).
  pose proof (@ATOP_lo rc) as low_top. pose proof (@ATOP_hi rc) as high_top. unfold ATOP_MIN in low_top. unfold ATOP_MAX in high_top.
  assert (stack:ATOP<=sp /\ 0<=sp /\ sp+120<=2^47) by (unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia).
  destruct (DeflateParamsBufferA.buffer G R d s m c la lbl err outp count before pointer global ltac:(unfold count in *;lia))
    as (out & junk & tail & listed & _ & _ & above & end_out & _).
  pose proof (Frame.cells G R d s m c la lbl err slot z ist pv inp outp count ha hp input st' zr hd' dr sr R' ms
    ra (wz sp) gp tp r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 before library small selected word
    ltac:(rewrite MState.unsigned_lit by lia;lia) ltac:(lia) native) as native_stack.
  destruct native as (grow & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
    fr & fc & mr & nb & blocks & machine & _ & state & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    status & _ & _ & _ & (rest & payload) & _ & produced & typed & _).
  assert (memory:ms_mem ms=mr) by now rewrite machine.
  rewrite memory in returned,spill,spill_writable. pose proof before as (_ & _ & _ & _ & old_scratch & _).
  pose proof returned as (_ & _ & _ & _ & scratch & heap & _).
  pose proof (same_pointer _ _ _ _ _ _ old_scratch scratch global) as global_r.
  change (used<=count) in produced. change (Forall (fun b=>0<=b<256) bytes) in typed.
  assert (bytes_bound:0<=used<=16384) by (unfold used,zlength in *;lia).
  apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.rw_cells_app _ _ _
    [CB (List.length bytes) (Stdio.to_bytes bytes)] [_])) in payload as [front _].
  pose proof (SysStep.rw_cells_bytes_at _ _ _ _ front) as buffer. cbn [cells_bytes cbytes] in buffer. rewrite app_nil_r in buffer.
  assert (frame_cell:rw_cells psegsAUS mx AddrAUS.d_sc_out [C8 (wz outp)]).
  { eapply rw_cells_transport;[exact global_r|exact spill|exact spill_writable|].
    unfold Walk.writes,sp,ARM_STACK_A,SAU_DS_FRAME in *;cbn [disjoint_from cells_size csize];intuition lia. }
  assert (frame_bytes:bytes_at psegsAUS mx outp (Stdio.to_bytes bytes)).
  { eapply bytes_at_transport;[exact buffer|exact spill|]. unfold Stdio.to_bytes;rewrite length_map.
    change (disjoint_from (Walk.writes ) outp used).
    unfold Walk.writes,sp,ARM_STACK_A,SAU_DS_FRAME in *;cbn [disjoint_from];intuition lia. }
  assert (present:In (out,outp-16,16400) (ac_lb G++la++(nl++lbl))) by
    (apply in_or_app;right;apply in_or_app;left;now apply Heap.In_scr_tailA).
  pose proof (MessageHeapAU.note_apart F FB R' (psa_m sr) la (nl++lbl) mr out (outp-16) 16400 top ctx heap
    (Heap.In_LBa_l _ _ _ _ present)) as disjoint.
  destruct first as (b5 & b6 & b7 & b10 & b11 & b12 & b13 & b14 & b15 & b16 & b17 & b28 & b29 & b30 & b31 &
      fn & fc_n & mnote & note_regs & round & noted & note_inv & preserve & note_changes & note_writable & keep_stack).
  assert (at_note:ms_mem mn=mnote) by now rewrite note_regs.
  assert (away:disjoint_from (Note.noteWA G sp) outp used).
  { eapply ASpKitSAU.disjoint_from_sub;[exact disjoint|lia|change (outp+used<=outp-16+16400);lia]. }
  assert (data:bytes_at psegsAUS mnote outp (Stdio.to_bytes bytes)).
  { eapply bytes_at_transport;[exact frame_bytes|exact note_changes|]. unfold Stdio.to_bytes;rewrite length_map;exact away. }
  assert (static:disjoint_from (Note.noteWA G sp) AddrAUS.d_sc_out 8).
  { pose proof (Base.ablk_lin _ _ fake_range) as (fake_low & fake_pos & fake_end & _).
    assert (vm_low:AddrAUS.img_hi<=vm) by (unfold vm,actx_okA in *;tauto).
    unfold Note.noteWA,sp,shadow_of,SHB,Base.AIMG_HI in *;cbn [disjoint_from];unfold G.
    change (ac_lo (arm_ctxA F FB)) with (ac_lo F). change (ac_L (arm_ctxA F FB)) with (ac_L F). change (V_A (arm_ctxA F FB)) with vm.
    repeat split; first [exact I|left;lia|right;lia|left;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia]. }
  assert (glo:rw_cells psegsAUS mnote AddrAUS.d_sc_out [C8 (wz outp)]).
  { eapply rw_cells_transport;[exact frame_cell|exact note_changes|exact note_writable|exact static]. }
  assert (fpr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.fpA_mono G R R' grow fp).
  assert (fpn:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc AI LR HP G R' Rn R' final sr mr c
    site (ex_intro _ la (ex_intro _ (nl++lbl) (ex_intro _ err returned))) growth fpr).
  pose proof note_inv as (lan & lbn & en & opened_n).
  pose proof opened_n as (_ & _ & _ & _ & scratch_n & heap_n & _).
  assert (clean:glob_shzSAU mnote) by (unfold Heap.MemInvAo in opened_n;tauto).
  set (source:=Source.Output outp).
  pose proof (Source.find G Rn sn mnote lan lbn source dn (conj pointer glo) scratch_n heap_n) as located.
  assert (regions:0<used -> shz psegsAUS mnote outp used /\ rng Rn outp used /\ rng Rn (shadow_of outp) (Z.of_nat (nshz outp used))).
  { intro pos. destruct (Source.regions G Rn sn mnote lan lbn source used located heap_n fpn clean (conj pos (proj2 bytes_bound)))
      as (sh & _ & access & shadow).
    split;[exact sh|]. split;[exact access|]. change (CalleeF6a.win_shad_rng Rn outp used) in shadow.
    unfold CalleeF6a.win_shad_rng in shadow. eapply ExecF.rng_sub';[exact shadow|].
    unfold AsanEmbed.shad,AsanEmbed.ASHOFF,shadow_of,nshz,SHB. rewrite !Z.shiftr_div_pow2 by lia.
    change (2^3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations;lia). Z.div_mod_to_equations;lia. }
  pose proof room as (_ & _ & out_room). pose proof (ArmKitPA.mf_out_bytesA _ _ _ progress) as used_room.
  pose proof (S_A20_proof.push_line20_len (DslZlib.WB_OF hn) flush size count code (size-zr_consumed zr)) as line_bound. fold line in line_bound.
  assert (final_bytes:d_out_bytes final=d_out_bytes d).
  { unfold final,InflatePushResult.file,InflatePushResult.synchronize;rewrite state;destruct (is_head ist=?0);reflexivity. }
  assert (space:d_out_bytes dn+extra<2^63).
  { change (dn=Note.vnote_dA true line final) in noted. rewrite noted. unfold Note.vnote_dA.
    destruct (d_terse final), (262144 <? d_out_written final+zlength line);
      change (d_out_bytes final+zlength line+extra<2^63);unfold ARM_OUT_MAX,ARM_NOTES_MAX in out_room, reserve;lia. }
  split.
  { rewrite at_note. exact (conj (conj pointer glo) (conj data (conj typed (conj (proj2 bytes_bound) (conj away static))))). }
  split;[exact fpn|]. split.
  { pose proof library as (_ & _ & _ & _ & _ & _ & count_h & _).
    assert (room_h:(N.to_nat slot<length (d_h dr))%nat) by (rewrite state;change (N.to_nat slot<length (d_h d))%nat;rewrite count_h;lia).
    pose proof (proj1 (InflatePushResult.filed_handles dr slot hn (zr_strm zr) st' (is_head ist) hd' room_h)) as filed.
    change (dn=Note.vnote_dA true line final) in noted. rewrite noted. unfold Note.vnote_dA.
    destruct (d_terse final), (262144 <? d_out_written final+zlength line);
      change (h_p (nthN slot (d_h final) h_empty)=Some (ZO_inf (zr_strm zr) st'));now rewrite filed. }
  split;[exact space|].
  assert (base_kept : forall w, rw_cells psegsAUS m (sp+72) [C8 w] ->
    rw_cells psegsAUS mnote (sp+72) [C8 w]).
  { intros w old. assert (saved:rw_cells psegsAUS (ms_mem ms) (sp+72) [C8 w]).
    { apply native_stack;[rewrite MState.unsigned_lit by lia;lia|change (sp+72+8<=2^47);lia|exact old]. }
    rewrite memory in saved. assert (spilled:rw_cells psegsAUS mx (sp+72) [C8 w]).
    { eapply rw_cells_transport;[exact saved|exact spill|exact spill_writable|].
      unfold Walk.writes;cbn [disjoint_from cells_size csize];intuition lia. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.rw_cells_keepA;[exact spilled|].
    intros a bounds hit. change (sp+72<=a<sp+72+8) in hit. apply keep_stack;unfold sp in hit;lia. }
  subst s9_other.
  rewrite note_regs. rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
  assert (stack_rng:rng Rn sp 120).
  { eapply ExecF.rng_sub;[exact (proj1 fpn)| |];unfold sp;change (ac_lo G) with (ac_lo F);
    change (ac_L G) with (ac_L F);unfold SAU_DS_FRAME in top;unfold ARM_STACK_A in depth;lia. }
  pose proof fpn as (_ & _ & image & _).
  pose proof (ExecF.rng_sub Rn _ _ AddrAUS.d_sc_out 8 image ltac:(lia) ltac:(lia)) as static_rng.
  apply C.implMDA_prefix23. unfold Walk.note_return,Guard.output_base,sp in *.
  do 7 zstep. apply ExecF.evtF_done. unfold report_post. rewrite at_note.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.LiteralReportAU.report_call G Rn dn sn mnote cn what bytes label outp code sp
    report_return b5 b6 b7 s0 (wz sp) b15 b16 b17 s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) (wz used) (wz Guard.output_base) (wz vm) (wz code) b28 b29 b30 b31 fn fc_n).
  - exact site.
  - exact fpn.
  - exact note_inv.
  - exact free0.
  - exact free3.
  - change (ac_sp F-131072+20480<=ac_s1 F). unfold SAU_DS_FRAME in top;lia.
  - change (ac_s1 F<=ac_sp F-32). unfold SAU_DS_FRAME in top;lia.
  - unfold SAU_DS_FRAME in top. Z.div_mod_to_equations;lia.
  - vm_compute;reflexivity.
  - change (8<=64)%nat;lia.
  - exact status.
  - exact typed.
  - exact data.
  - lia.
  - change (outp+used<2^64);lia.
  - change (outp+used+16<=2^47);lia.
  - left;change (outp+used<=ac_lo F);lia.
  - intros pos;exact (proj1 (proj2 (regions pos))).
  - intros pos;exact (proj2 (proj2 (regions pos))).
  - intros pos;exact (proj1 (regions pos)).
  - lia.
  - exact round.
Qed.
Definition after_note_budget extra nl hp ra gp tp r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
    allowance ctx room fp before pointer global capacity small selected word library native restored base first :=
  proj2 (after_note_with_payload extra nl hp ra gp tp r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
    allowance ctx room fp before pointer global capacity small selected word library native restored base first).
Definition after_note_ready nl hp ra gp tp r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 :=
  after_note_budget 478 nl hp ra gp tp r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
    ltac:(unfold ARM_OUT_MAX,ARM_NOTES_MAX;lia).
Definition after_note nl hp ra gp tp r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
    ctx room fp before pointer global capacity small selected word library native restored base first :=
  proj2 (proj2 (proj2 (after_note_ready nl hp ra gp tp r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
    ctx room fp before pointer global capacity small selected word library native restored base first))).
End Output.
