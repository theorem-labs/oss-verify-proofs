(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Cells Mem Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzWrite_m GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import WriterBufferModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require WriterBufferCellsAU WriterAppendHandleAU.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation block := (AsanCtrl.aptr * Z * Z)%type.

Lemma slice_cells segs (m:mem) base cells off count :
  rw_cells segs m base cells -> 0 <= off -> 0 <= count -> off + count <= Z.of_nat (cells_size cells) ->
  exists bytes, rw_cells segs m (base + off) [CB (Z.to_nat count) bytes].
Proof.
  intros R O N END.
  pose proof (cells_bytes_length _ (proj1 (proj1 R))) as LEN.
  pose proof (InitMem.bytes_at_slice segs m base (cells_bytes cells) (Z.to_nat off) (Z.to_nat count)
              (proj2 (proj1 R)) ltac:(lia)) as S.
  exists (firstn (Z.to_nat count) (skipn (Z.to_nat off) (cells_bytes cells))).
  apply InitMem.rw_cells_of_parts.
  - cbn [cells_wf cell_wf]. split;[|exact I]. rewrite length_firstn, length_skipn;lia.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. now rewrite Z2Nat.id in S by lia.
  - cbn [cells_size csize]. eapply (InitMem.wr_at_sub segs m base (Z.of_nat (cells_size cells)));[exact (proj2 R)|lia|lia].
Qed.

Definition input_cells (m:mem) (own:N->option block) p g n b s obj : Prop :=
  let a := ab3_addr obj in
  let k := gzw_copyA g n in
  let h := gzw_haveA g in
  let bse := gz_ptr_val a (WriterAppendHandleAU.next g) in
  gz_in g = Some (b,s) /\ own b = Some obj /\ b <> gz_self g /\ zlen s <= ab3_size obj /\
  (ab3_addr obj + ab3_size obj <= p \/ p+248 <= ab3_addr obj) /\
  0 <= h /\ h+k <= zlen s /\ 0 < gz_avail_in g+k < 2^31 /\ 0 <= gz_size g < 2^31 /\
  (gz_avail_in g = 0 -> bse=a) /\ (gz_avail_in g <> 0 -> bse=gz_ptr_val a (gz_next_in g)) /\ h=bse+gz_avail_in g-a /\
  rw_cells psegsAUS m (p+136) [c8 (gz_ptr_val a (gz_next_in g))] /\
  rw_cells psegsAUS m (p+144) [c4 (gz_avail_in g)] /\ rw_cells psegsAUS m (p+48) [c8 a] /\
  rw_cells psegsAUS m (p+40) [c4 (gz_size g)] /\ rw_cells psegsAUS m (p+16) [c8 (gz_pos g)] /\
  (exists j,rw_cells psegsAUS m (a+h) [CB (Z.to_nat k) j]) /\ GzLeafStateAU.blk_shA m a (zlen s).

Section Input.
  Variables (defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop)
            (infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop).
  Lemma from_handle m d blocks p g n :
    GzWriteSAU.gz_whandleAU defrep infrep m d blocks p g -> gz_size g <> 0 -> 0 < n ->
    exists b s obj, input_cells m (bmapA (DState.d_blocks d) blocks) p g n b s obj.
  Proof.
    intros (M & REP & H & (W & NI) & HEAP) NZ N.
    destruct (NI NZ) as (b & s & obj & INP & B & NEXT).
    pose proof (proj1 W) as WK.
    pose proof WK as (_ & W8 & WMAX & _ & _ & _ & _ & _ & _ & W10).
    destruct (W10 NZ) as (EW & (b' & s' & IN' & Ls & BY) & NEXT0 & _).
    rewrite INP in IN'. injection IN' as <- <-.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
      SELF & CELLS & _ & _ & _ & _ & RANGES & (_ & _ & _ & _ & BUF & _) & _ & _ & SEP & BK).
    assert (BT:gz_bufs g=true) by (unfold gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) NZ);reflexivity).
    destruct (BUF BT) as [BI BO]. rewrite INP in BI. cbn [GzLeafStateAU.buf_okA] in BI.
    destruct BI as ((obj' & Eq & P & S) & (L0 & L1) & L2 & (j1 & j2 & WINDOW) & SH).
    rewrite B in Eq. injection Eq as <-. subst ia.
    destruct (WriterBufferCellsAU.gwf_cells_get _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CELLS)
      as (_ & _ & CAV & _ & CIN & CSZ & CPOS & _).
    pose proof (bufA_copy g n WK NZ ltac:(lia)) as (HAVE & COPY & EMPTY).
    assert (GE:0 <= gzw_copyA g n <= n) by (rewrite COPY;lia).
    assert (FIT:gzw_haveA g + gzw_copyA g n <= zlen s) by (rewrite COPY;lia).
    assert (ADR:gz_ptr_val (ab3_addr obj) (WriterAppendHandleAU.next g) =
      ab3_addr obj + ptr_off (WriterAppendHandleAU.next g)).
    { unfold WriterAppendHandleAU.next. destruct (Z.eqb_spec (gz_avail_in g) 0) as [A0|A0];[cbn;lia|].
      destruct NEXT0 as [[E _]|(q & EQ & _)]; [contradiction|now rewrite EQ]. }
    assert (OFF:gzw_haveA g = ptr_off (WriterAppendHandleAU.next g) + gz_avail_in g).
    { unfold gzw_haveA, gzw_g1A, WriterAppendHandleAU.next; destruct (gz_avail_in g =? 0);reflexivity. }
    assert (AV:0 < gz_avail_in g + gzw_copyA g n < 2^31).
    { destruct NEXT0 as [[E _]|(q & EQ & Q0 & A0 & QA)].
      - rewrite (EMPTY E) in COPY; rewrite E;lia.
      - unfold WriterAppendHandleAU.next in OFF. rewrite (proj2 (Z.eqb_neq (gz_avail_in g) 0) ltac:(lia)),EQ in OFF.
        cbn [ptr_off] in OFF. lia. }
    exists b,s,obj. cbv zeta;unfold input_cells;cbv zeta.
    split;[exact INP|]. split;[exact B|].
    split;[eapply GzLeafStateAU.owned_not_selfA;[exact SEP|exact SELF|exact (in_owned_in _ _ _ INP)]|].
    split;[exact S|]. split;[exact (SEP b obj (in_owned_in _ _ _ INP) B)|].
    split;[lia|]. split;[exact FIT|]. split;[exact AV|]. split;[lia|].
    split;[intro E;unfold WriterAppendHandleAU.next;rewrite E;cbn;lia|].
    split;[intro NE;unfold WriterAppendHandleAU.next;rewrite (proj2 (Z.eqb_neq _ _) NE);reflexivity|].
    split;[lia|]. split;[exact NEXT|]. split;[exact CAV|]. split;[exact CIN|]. split;[exact CSZ|]. split;[exact CPOS|].
    split;[|exact SH].
    eapply slice_cells; [exact WINDOW|lia|lia|].
    cbn [cells_size csize]. unfold zlen in FIT; lia.
  Qed.
End Input.
