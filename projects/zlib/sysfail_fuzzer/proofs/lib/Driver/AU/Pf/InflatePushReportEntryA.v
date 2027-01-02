(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflatePushResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require InflatePushModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A20_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateCopyBodyA InflatePushReportWalkA
  InflatePushStatusA InflatePushReportFrameA DeflateParamsBufferA QueryAccessA CoreCallsAU SAU_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ArmFrameEntSA A_minvA A_nsiteS LocalCursorA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
Import ListNotations.
Local Open Scope Z_scope.
Module Walk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushReportWalkA.
Module Status := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushStatusA.
Module Native := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.
Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Cursor := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LocalCursorA.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflateCopyBodyA.
Module ArmFrame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.
Module FrameEntry := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.
Module LibFacts := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module ImplKit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Module Core := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CoreCallsAU.
Module Sites := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A16_sites.
Module Access := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.QueryAccessA.
#[local] Abbreviation opened := (Heap.MemInvAo LR HP AI).

 
Lemma shadow_read R m p :
  0<=p -> p+8<2^47 -> p mod 8=0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.slice_okIA R m p 8 ->
  rng R (shadow_of p) 1 /\ rw_cells psegsAUS m (shadow_of p) [C1 (Z_to_bv 8 0)].
Proof.
  intros low high aligned slice.
  destruct (slice p 8 ltac:(lia) ltac:(lia) ltac:(lia)) as ((last & ok & bytes) & window & _ & footprint).
  assert (last=0) by (unfold shz_last_ok in ok; Z.div_mod_to_equations; lia). subst last.
  rewrite shz_bytes_zero in bytes by lia.
  assert (nshz p 8=1%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia. }
  rewrite H in bytes.
  change (rng R (AsanEmbed.shad (64*(p/64))) (AsanEmbed.shad (64*((p+8+63)/64))-AsanEmbed.shad (64*(p/64)))) in footprint.
  split.
  - eapply ExecF.rng_sub;[exact footprint| |];unfold AsanEmbed.shad,AsanEmbed.ASHOFF;unfold shadow_of,SHB;rewrite !Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia.
  - destruct window as (_ & _ & lo & hi & lo_align & hi_align & below & above & writable).
    split;[split;[exact (conj I I)|exact bytes]|].
    change (wr_at psegsAUS m (shadow_of lo) (Z.of_nat (nshz lo (hi-lo)))) in writable.
    change (wr_at psegsAUS m (shadow_of p) 1).
    eapply InitMem.wr_at_sub;[exact writable| |];unfold shadow_of,SHB,nshz;
      rewrite ?Z.shiftr_div_pow2 by lia;change (2^3) with 8;rewrite ?Z2Nat.id by (Z.div_mod_to_equations;lia);Z.div_mod_to_equations;lia.
Qed.

Local Lemma handle_low_byte m a hn :
  rw_cells psegsAUS m a [C8 (wz hn)] -> rw_cells psegsAUS m a [C1 (Z_to_bv 8 (Z.land hn 255))].
Proof.
  intros [[_ (lo & hi & data)] writable].
  split.
  - split;[exact (conj I I)|]. split;[exact lo|]. split;[change (a+1<=2^64);change (a+8<=2^64) in hi;lia|].
    intros [|i] bound;[|cbn in bound;lia]. specialize (data O ltac:(change (0<8)%nat;lia)).
    change (mrd psegsAUS m (wa (a+0))=Some (Z_to_bv 8 (bv_unsigned (wz hn)))) in data.
    change (mrd psegsAUS m (wa (a+0))=Some (Z_to_bv 8 (Z.land hn 255))).
    rewrite data. f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap,bv_modulus.
    change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2^Z.of_N 8) with 256.
    change (2^Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations;lia.
  - eapply InitMem.wr_at_sub;[exact writable|lia|change (a+1<=a+8);lia].
Qed.

Section Entry.
Context {rc:runConstT}.
Variables (F:actxA) (FB:Z) (sv:list word) (resv:list (Z*Z)) (d0 dy d:DS) (s:PStateA)
  (m:mem) (c:vmc) (la lbl:list (aptrA*Z*Z)) (ha:Z->option Z) (err:word)
  (slot:N) (hn:Z) (z:zstrm) (ist:inflate_state) (pv inp outp:Z) (input:list Z) (cap fl:N).
Let G:=arm_ctxA F FB. Let sp:=ac_s1 F. Let vm:=V_A F.
Let flush:=ZArmsGen.inf_flushes fl. Let size:=zlength input.
Let count:=Z.of_N cap. Let sh_in:=shadow_of (pv+8). Let sh_out:=shadow_of (pv+32).
Variables (s0 s2 s3 s4_other s8_other s9_other s10_other s11_other:word).
Variable R:footprint.
Variables (st':inflate_state) (zr:ZRet) (hd':GzHeader.gz_header) (dr:DS) (sr:PStateA) (R':footprint) (ms:machine_state).
Let code:=zr_rc zr. Let left:=size-zr_consumed zr. Let used:=zlength (zr_output zr).
Let final:=InflatePushResult.file dr slot hn (zr_strm zr) st' (is_head ist) hd'.
Let line:=S_A20_proof.push_line20 (DslZlib.WB_OF hn) flush size count code left.

Definition report_post (r:unit*DS) s' Rn msn :=
  exists mx, munch (Walk.writes ) (ms_mem ms) mx /\
    wmono psegsAUS (ms_mem ms) mx /\ mem_inv psegsAUS mx /\ 
    presFA AI G (winVA G) (ms_mem ms) mx /\ Zone.fpk (ac_L G) R' Rn /\
    Note.note_postA LR HP AI G final c line mx sp Walk.note_return s0 (wz sp) s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) (wz used) s9_other (wz vm) (wz code) r s' Rn msn.

 
Definition saved mx :=
  rw_cells psegsAUS mx (sp+112) [C8 (wz hn)] /\
  rw_cells psegsAUS mx (sp+24) [C8 (wz size)] /\ 0<bv_unsigned s8_other /\ rw_cells psegsAUS mx (sp+64) [C8 (wz sh_out)] /\ rw_cells psegsAUS mx (sp+72) [C8 (wz sh_in)] /\ rw_cells psegsAUS mx (sp+80) [C8 (wz count)] /\ rw_cells psegsAUS mx (sp+88) [C8 (wz vm)].

Theorem from_public nl hp :
  C.ctx23 resv F FB sv -> C.room23 d0 21 d -> fpA F R ->
  InflatePushModel.operands dy=((cap,fl),d) -> zlength input<=8192 ->
  (slot<16)%N -> h_p (nthN slot (d_h d) h_empty)=Some (ZO_inf z ist) -> nthN slot (pws c) 0=pv ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH ha m d (pws c) la lbl -> pv mod 8=0 ->
  Native.infw_postA AI Walk.native_return (wz sp) (wz (ac_gp F)) (wz RATP_A) s0 (wz sp) s2 s3
    s4_other (wz flush) (wz pv) (wz (pv+32)) s8_other s9_other s10_other s11_other (ac_L G) R d s (ac_lb G++la) lbl (ac_fk G) ha (ac_lo G)
    pv inp outp count hp input ist (DslZlib.hd_lookup (zt_heads (d_t d)) (is_head ist)) m
    (((st',zr),hd'),dr) sr R' ms ->
  opened G R d s m c la lbl err -> 0<outp<2^64 -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz outp)] ->
  opened G R' final sr (ms_mem ms) c la (nl++lbl) err -> saved m ->
  implMDA R' (DslZlibDS.znote psa_so set_so_psa line final) sr report_post ms.
Proof.
  intros (context & top & block & _ & _) ((room & _ ) & _ & effect & _) fp draw length small handle word library aligned
    native before output_pointer out_cell restored initial_slots.
  pose proof (InflatePushModel.after_input_equation resv slot hn z ist input dy s) as operands.
  rewrite draw in operands. destruct operands as (_ & bounded & flag & _).
  destruct (DeflateParamsBufferA.buffer G R d s m c la lbl err outp count before output_pointer out_cell bounded)
    as (out & junk & tail & _ & _ & _ & _ & out_limit & _).
  pose proof context as (align & floor & depth & upper & ceiling & _ & _ & layout_top & _).
  pose proof (@ATOP_lo rc) as atop. unfold ATOP_MIN in atop.
  assert (stack_bounds:ATOP<=sp /\ 0<=sp /\ sp+120<=2^47).
  { unfold sp,SAU_DS_FRAME,ARM_STACK_A in *;lia. }
  pose proof (InflatePushReportFrameA.cells G R d s m c la lbl err slot z ist pv inp outp count ha hp input st' zr hd' dr sr R' ms
    Walk.native_return (wz sp) (wz (ac_gp F)) (wz RATP_A) s0 (wz sp) s2 s3 s4_other (wz flush) (wz pv) (wz (pv+32)) s8_other s9_other s10_other s11_other
    before library small handle word ltac:(rewrite MState.unsigned_lit by lia;lia) ltac:(unfold count in *;lia) native) as keep.
  assert (slots:saved (ms_mem ms)).
  { unfold saved in *. destruct initial_slots as (old_handle & old_length & table_nonzero & saved_out & saved_in & saved_cap & saved_vm).
    split;[|split;[|split;[|split;[|split;[|split]]]]].
    all: first [assumption | eapply keep;[rewrite MState.unsigned_lit by lia;lia|cbn [cells_size csize];lia|eassumption]]. }
  pose proof (ArmKitPA.mf_out_bytesA _ _ _ effect) as emitted.
  pose proof room as (_ & _ & out_room). clear room.
  destruct native as (grow & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 &
    fr & fc & mr & nb & blocks & machine & rounding & state & _ & _ & _ & _ & _ & _ & _ & valid_memory & _ & _ &
    _ & _ & status & _ & _ & cursors & _ & consumed & produced & _).
  assert (room_note:d_out_bytes final+239<2^63).
  { unfold final,InflatePushResult.file,InflatePushResult.synchronize. rewrite state. destruct (is_head ist=?0);
    change (d_out_bytes d+239<2^63); unfold ARM_OUT_MAX,ARM_NOTES_MAX in out_room; lia. }
  assert (mem_eq:ms_mem ms=mr) by now rewrite machine.
  rewrite mem_eq in restored, slots. unfold saved in slots.
  destruct slots as (handle_byte & input_size & table_nonzero & saved_out & saved_in & saved_cap & saved_vm).
  apply handle_low_byte in handle_byte.
  rewrite machine. rewrite MState.ret_pc_even by (vm_compute;intuition congruence).
  destruct cursors as (_ & avail_in & _ & avail_out).
  change (rw_cells psegsAUS mr (pv+8) [C4 (wz left)]) in avail_in.
  change (rw_cells psegsAUS mr (pv+32) [C4 (wz (count-used))]) in avail_out.
  pose proof restored as (vat & rel & wf & _ & _ & heap & _).
  pose proof library as (_ & [_ reps] & _). specialize (reps (N.to_nat slot) ltac:(lia)).
  unfold Lib.slot_repA in reps. rewrite <-!nthN_nth,handle,word in reps.
  destruct reps as (_ & positive & (blk & owned & low & high) & _).
  change (0<pv<2^64) in positive.
  assert (listed:In blk (ac_lb G++la++(nl++lbl))) by
    (apply in_or_app;right;apply in_or_app;left;apply Heap.In_lib_arenaA,LibFacts.pay_arenaA_sub;exact owned).
  pose proof (Access.slice G R' (psa_m sr) mr la (nl++lbl) heap blk (Heap.In_LBa_l _ _ _ _ listed)) as slice.
  pose proof (Heap.blkA_range AI _ _ _ _ _ _ _ _ heap listed) as (_ & _ & limit).
  destruct (ArmFrame.arm_site_ofSA F FB context block) as (site & free0 & free3 & _).
  assert (sp_range:0<=sp /\ sp+120<=2^64 /\ pv+112<=sp /\ 0<pv /\ pv+112<2^47).
  { unfold sp. unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top. pose proof (@ATOP_hi rc).
    unfold ATOP_MAX in *. lia. }
  assert (sh:forall k, (k=8 \/ k=32) ->
    rng R' (shadow_of (pv+k)) 1 /\ rw_cells psegsAUS mr (shadow_of (pv+k)) [C1 (Z_to_bv 8 0)]).
  { intros k choice. apply shadow_read;[lia|lia|Z.div_mod_to_equations;lia|].
    intros q n lower higher pos. apply slice;lia. }
  destruct (sh 8 (or_introl eq_refl)) as (ri & si). destruct (sh 32 (or_intror eq_refl)) as (ro & so).
  assert (shadow_bounds:0<=sh_in<sp /\ 0<=sh_out<sp).
  { unfold sh_in,sh_out,sp. unfold shadow_of,SHB,ARM_STACK_A in *. unfold SAU_DS_FRAME in top. rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations;lia. }
  pose proof (FrameEntry.fpA_mono G R R' grow fp) as new_fp.
  pose proof new_fp as (stack & _).
  assert (stack_rng:rng R' sp 120).
  { eapply ExecF.rng_sub;[exact stack| |];unfold sp;change (ac_lo G) with (ac_lo F);
    change (ac_L G) with (ac_L F);unfold SAU_DS_FRAME in top;unfold ARM_STACK_A in depth;lia. }
  pose proof (slice pv 112 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & stream_rng & _).
  assert (byte_range:0<=Z.land hn 255<256).
  { change 255 with (Z.ones 8). rewrite Z.land_ones by lia. exact (Z.mod_pos_bound hn 256 ltac:(lia)). }
  change (-4<=zr_consumed zr<=size) in consumed. change (size<=8192) in length.
  assert (remaining:0<=left<=8196) by (unfold left;lia).
  assert (output_size:0<=used<=count) by (unfold used;split;[unfold zlength;lia|exact produced]).
  apply C.implMDA_prefix23.
  eapply (Walk.to_note R' _ mr fr fc sp vm pv sh_in sh_out (Z.land hn 255) size count code flush used left
    (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4_other s8_other s9_other s10_other s11_other t3 t4 t5 t6).
  all: try first [eassumption | lia].
  intros mx changed writable valid . apply ExecF.evtF_done.
  assert (stored:opened G R' final sr mx c la (nl++lbl) err /\ presFA AI G (winVA G) mr mx).
  { assert (same_vm:VAT psegsAUS mx (V_A F) c).
    { eapply rw_cells_transport;[exact vat|exact changed|exact writable|].
      rewrite vcells_size. pose proof (Sites.v_below16 F (actx_okA_site F context)) as below.
      unfold Walk.writes,sp,ARM_STACK_A,SAU_DS_FRAME,VSIZE,SAU_V_SIZE in *;cbn [disjoint_from];intuition lia. }
    assert (larger:munch (Cursor.operand_writes_to F 0 (ac_s1 F+56)) mr mx).
    { eapply munch_weaken;[|exact changed]. intros address outside_frame. unfold Walk.writes,sp,Cursor.operand_writes_to in *;cbn [outside] in *;intuition lia. }
    destruct (Cursor.operand_region LR HP AI ltac:(Core.operation_frame) ltac:(Core.operation_frame)
      ltac:(Core.operation_frame) ltac:(first [Core.operation_frame|Core.operation_cell])
      ltac:(first [Core.operation_frame|Core.operation_cell]) F FB R' final final sr mr mx c c 0 (ac_s1 F+56) la (nl++lbl) err
      context top block restored ltac:(lia) ltac:(unfold SAU_DS_FRAME in top;lia) same_vm rel wf
      eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl larger writable valid) as (current & _ & _ & client). exact (conj current client). }
  destruct stored as [current client].
  unfold Walk.at_note.
  change (Z.land hn 255-64) with (DslZlib.WB_OF hn).
  eapply ImplKit.implMDA_mono.
  - eapply (Status.note hn fl cap input zr ltac:(lia) flag length status consumed G R' final sr mx c sp Walk.note_return).
    all: first [exact site|exact new_fp|exists la,(nl++lbl),err;exact current|exact free0|exact free3|exact room_note|exact rounding|
      solve [change (ac_sp G) with (ac_sp F);unfold sp,ARM_STACK_A,Note.NOTE_STACK_A,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia]|
      solve [unfold sp,SAU_DS_FRAME in *;Z.div_mod_to_equations;lia]].
  - intros result sn Rn msn [grew note]. exists mx;rewrite mem_eq.
    repeat first [assumption|split].
Qed.
End Entry.
