(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzWrite_m GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import WriterBufferModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterAppendAU WriterBufferCellsAU.
Import ListNotations.
Open Scope Z_scope.

Section Append.
  Local Notation mem := (word -> option byte).
  Local Notation block := (AsanCtrl.aptr * Z * Z)%type.
  Variables (defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop)
            (infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop).
  Hypothesis DF : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME defrep.
  Hypothesis IF_ : GzLeafStateAU.GZA_INFREP_HEAP_FRAME infrep.
  Local Notation handle := (GzWriteSAU.gz_whandleAU defrep infrep).
  Local Notation mapping d blocks := (bmapA (DState.d_blocks d) blocks).
  Definition next (g:gzst) := if gz_avail_in g =? 0 then GpBuf 0 else gz_next_in g.

  Lemma buffered_input g src len b s :
    GzWriteRun.gz_wokw g -> gz_size g <> 0 -> gz_in g = Some (b,s) ->
    0 < len -> len <= zlen src ->
    let k := gzw_copyA g len in
    gzw_haveA g = ptr_off (next g) + gz_avail_in g /\
    (gz_avail_in g <> 0 -> exists q, gz_next_in g = GpBuf q) /\
    0 < gz_avail_in g + k < 2^31 /\ gzw_haveA g + k <= zlen s.
  Proof.
    intros [W WX] NZ INP LN LS. cbv zeta.
    pose proof (bufA_copy g len W NZ ltac:(lia)) as (BOUND & EQ & EMPTY).
    pose proof W as (_ & W8 & Wlim & _ & _ & _ & _ & _ & _ & W10).
    destruct (W10 NZ) as (SIZE & (b' & s' & EN & LBS & BYTES) & NI & _).
    rewrite INP in EN; injection EN as <- <-.
    assert (HH : gzw_haveA g = ptr_off (next g) + gz_avail_in g).
    { unfold gzw_haveA,gzw_g1A,next;destruct (gz_avail_in g =? 0);reflexivity. }
    split;[exact HH|]. split.
    { intros NZI. destruct NI as [[E _]|(q & EN & _)];[contradiction|eauto]. }
    rewrite EQ. destruct NI as [[E _]|(q & EN & Q0 & A0 & QA)].
    - rewrite (EMPTY E), E. split;lia.
    - assert (EV:(gz_avail_in g =? 0)=false) by (apply Z.eqb_neq;lia).
      unfold next in HH. rewrite EV, EN in HH. cbn [ptr_off] in HH. split;lia.
  Qed.

  Theorem after_copy (m m':mem) d blocks p g ceiling b s blk src len :
    let k := gzw_copyA g len in
    let own := mapping d blocks in
    let inb := ab3_addr blk in
    handle m d blocks p g -> gz_size g <> 0 -> gz_in g = Some (b,s) -> own b = Some blk ->
    0 < len -> len <= zlen src -> byte_list src -> gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX ->
    (forall id other, In id (gz_owned g) -> id <> b -> own id = Some other ->
       ab3_addr other + ab3_size other <= inb \/ inb + zlen s <= ab3_addr other) ->
    (forall id object, In id (gz_blks g) -> own id = Some object ->
       0 <= ab3_addr object /\ ab3_addr object <= ceiling /\ ab3_addr object + ab3_size object <= ceiling) ->
    0 <= p -> p+248 <= ceiling -> ceiling < 2^47 ->
    (forall a, 0<=a<=ceiling -> m' (wa (shadow_of a))=m (wa (shadow_of a))) ->
    wmono psegsAUS m m' ->
    (forall a, 0<=a<ceiling -> ~ (p+16<=a<p+24) -> ~ (p+136<=a<p+148) ->
       ~ (inb + gzw_haveA g <= a < inb + gzw_haveA g + k) -> m' (wa a)=m (wa a)) ->
    rw_cells psegsAUS m' (p+16) [c8 (gz_pos g+k)] ->
    rw_cells psegsAUS m' (p+136) [c8 (gz_ptr_val inb (next g))] ->
    rw_cells psegsAUS m' (p+144) [c4 (gz_avail_in g+k)] ->
    rw_cells psegsAUS m' (inb+gzw_haveA g) [CB (Z.to_nat k) (zbytes (zfirst k src))] ->
    handle m' d blocks p (gzw_bstepA g src len).
  Proof.
    cbv zeta. intros (MODE & REP & HV & (W & C136) & HEAP) NZ INP BK L LS BY PBOUND DI PB P0 P1 CH SH WM AG C16 CN CA DATA.
    destruct (bufA_facts g src len W NZ L LS BY) as (W' & BLKS & SIZE & K).
    destruct (buffered_input g src len b s W NZ INP L LS) as (HAVE & NIB & AR & FIT).
    pose proof (bufA_zfirst_len (gzw_copyA g len) src ltac:(lia)) as SIZEK.
    assert (KLEN:length (zfirst (gzw_copyA g len) src)=Z.to_nat (gzw_copyA g len)).
    { unfold zlen in SIZEK. lia. }
    assert (BIG:GzLeafStateAU.gzrepA defrep infrep m' (mapping d blocks) p (gzw_bstepA g src len)).
    { rewrite bufA_bstep_append_eq by lia.
      eapply (WriterAppendAU.append_rep defrep infrep DF IF_ m m' ceiling (mapping d blocks) p g b s blk
                (zfirst (gzw_copyA g len) src) (next g) (gzw_haveA g));
        try solve [assumption|reflexivity|apply (proj1 HEAP)|rewrite SIZEK;lia|now apply bufA_byte_list_zfirst].
      all: try solve [intros id object INID OBJ; specialize (PB id object INID OBJ);tauto
             | rewrite SIZEK;exact AG | rewrite SIZEK;unfold c8;rewrite WriterBufferCellsAU.gwf_zbv_s64;exact C16
             | now rewrite SIZEK | now rewrite KLEN].
    }
    assert (MODE': gz_mode (gzw_bstepA g src len)=GZ_WRITE) by exact (proj1 (proj1 W')).
    split;[exact MODE'|]. split;[exact BIG|]. split.
    { unfold gzw_bstepA,gzw_g1A;destruct (gz_avail_in g =? 0);exact HV. }
    split.
    - split;[exact W'|]. intros _. exists b,(splice s (gzw_haveA g) (zfirst (gzw_copyA g len) src)),blk.
      split.
      + unfold gzw_bstepA,gzw_g1A. destruct (gz_avail_in g =? 0);cbn -[splice gzw_copyA gzw_haveA zfirst];rewrite INP; reflexivity.
      + split;[exact BK|]. unfold gzw_bstepA, gzw_g1A. unfold next in CN. destruct (gz_avail_in g =? 0);exact CN.
    - unfold gz_in_heapA. now rewrite BLKS.
  Qed.
End Append.
