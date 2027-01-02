(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk Mem Step InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzStateAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenResetAU.
Import ListNotations.
Local Open Scope Z_scope.
Module U := GzOpenWalkU.
Module Reset := GzipOpenResetAU.

Lemma keeps (d d' : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) lbl ks kp b self n :
  DState.d_blocks d'=(b,(fst (fst kp),n))::(self,(fst (fst ks),248))::DState.d_blocks d ->
  List.NoDup (map fst (DState.d_blocks d')) ->
  GzCallAU.gz_bkeepA d d' lbl (fun _=>False) /\ GzCallAU.gz_lkeepA d d' lbl (kp::ks::lbl) /\
  self<>b /\ bmapA (DState.d_blocks d') (kp::ks::lbl) self=Some ks /\ bmapA (DState.d_blocks d') (kp::ks::lbl) b=Some kp.
Proof.
  intros ids unique. rewrite ids in unique;cbn [map fst] in unique.
  apply NoDup_cons_iff in unique as [absb unique]. apply NoDup_cons_iff in unique as [abss _].
  assert (ne : self<>b) by (intros ->;apply absb;now left).
  split.
  - intros x e lookup. left. rewrite ids;cbn [ZHooksD.blk_lookup].
    assert (in_old : In x (map fst (DState.d_blocks d))).
    { clear -lookup. induction (DState.d_blocks d) as [|[k v] tail IH]; cbn [ZHooksD.blk_lookup map fst] in *.
      - discriminate.
      - destruct (N.eqb k x) eqn:E; [left;now apply N.eqb_eq|right;exact (IH lookup)]. }
    rewrite (proj2 (N.eqb_neq b x) ltac:(intros ->;apply absb;now right)),
      (proj2 (N.eqb_neq self x) ltac:(intros ->;contradiction)). exact lookup.
  - split; [intros x e k _ _ lk;right;right;eapply bmapA_In;exact lk|].
    split;[exact ne|]. rewrite ids;cbn [bmapA]. now rewrite (proj2 (N.eqb_neq b self) ltac:(congruence)),!N.eqb_refl.
Qed.

Lemma ranges self b path gm fd start : U.scan_ok gm -> -2^31<=fd<2^31 -> -2^63<=start<2^63 ->
  Forall (fun x=>0<x<256) path -> gz_ranges (gz_opened self b path gm fd start).
Proof.
  intros (_ & direct & level & strategy) descriptor offset chars.
  unfold gz_opened,gz_ranges,gz_posbound,gz_bytes_ok,gz_u32,gz_s32,gz_s64,GZ_OFF_MAX.
  destruct (gm_mode gm=?GZ_READ);
  cbn [gz_have gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past
    gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_path gz_msg gz_in gz_out];
  unfold GZ_READ,GZ_WRITE,GZBUFSIZE,LOOK;change Z_OK with 0;repeat split;first [lia|exact chars].
Qed.

Lemma handle m index lbl ks kp self b p dest path gm fd start J :
  let g:=gz_opened self b path gm fd start in let rd:=gm_mode gm=?GZ_READ in let n:=Z.of_nat (length path)+1 in
  length J=248%nat -> Forall (fun x=>0<x<256) path -> Z.of_nat (length path)<=GzPathS.GZ_PATH_MAX ->
  U.scan_ok gm -> -2^31<=fd<2^31 -> -2^63<=start<2^63 ->
  index self=Some ks -> index b=Some kp -> self<>b -> fst (fst ks)<>fst (fst kp) ->
  ab3_addr ks=p -> ab3_size ks=248 -> ab3_addr kp=dest -> ab3_size kp=n ->
  dest+n<=p \/ p+248<=dest ->
  gz_blkA m p -> GzStateAU.blk_shA m dest n ->
  rw_cells psegsAUS m p (Reset.cells rd true gm fd dest start J) ->
  rw_cells psegsAUS m dest [CB (length path+1) (zbytes (path++[0]))] ->
  GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m index p g /\
  gz_in_heapA index g (kp::ks::lbl) /\ GzPathS.gz_path_ok g.
Proof.
  intros g rd n len chars size scan descriptor offset ls lp neq ids asz sn ap pn sep block shade cells path_cells.
  assert (rg : gz_ranges g) by (apply ranges;assumption).
  assert (owned : gz_blks g=[self;b]) by (unfold g,gz_opened;destruct (gm_mode gm=?GZ_READ);reflexivity).
  split.
  - unfold GzStateAU.gzrepA.
    exists dest,0,(U.jv 48 8 J),(U.jv 56 8 J),(U.jv 8 8 J),(U.jv 80 8 J),(U.jv 68 4 J),(U.jv 72 4 J),
      (U.jv 88 4 J),(U.jv 104 4 J),(U.jv 108 4 J),(U.jv 136 8 J),(U.jv 160 8 J),(U.jv 168 4 J),
      (U.jsl 4 4 J),(U.jsl 124 4 J),(U.jsl 148 12 J),(U.jsl 172 76 J).
    split;[exists ks;change (index self=Some ks /\ ab3_addr ks=p /\ 248<=ab3_size ks);auto with zarith|].
    split.
    + eapply rw_cells_recast;[exact cells| | |destruct rd;reflexivity].
      * cbn [gz_cells cells_wf cell_wf c4 c8]. repeat split;apply U.jsl_length;lia.
      * unfold rd,g,gz_opened. destruct (gm_mode gm=?GZ_READ);
        apply U.cells_bytes_pw;unfold U.jv;
        repeat constructor; first [reflexivity|apply U.c4_of_bytes;apply U.jsl_length;lia|apply U.c8_of_bytes;apply U.jsl_length;lia].
    + do 4 (split;[apply U.jsl_length;lia|]). split;[exact rg|].
      split.
      * unfold GzStateAU.gzrestA. change (gz_path_blk g) with b. change (gz_path g) with path.
        split;[exists kp;auto with zarith|]. split;[exact path_cells|]. split;[exact shade|].
        split;[reflexivity|]. split;[intros no;discriminate|exact I].
      * split;[intros _;split;reflexivity|]. split.
        -- unfold g,gz_opened. destruct (gm_mode gm=?GZ_READ);[now left|now right].
        -- split;[|exact block]. intros x k member look. unfold gz_ownedA in member. rewrite owned in member.
           destruct member as [<-|[]]. rewrite lp in look;injection look as <-. now rewrite ap,pn.
  - split; [|exact (GzPathS.gz_path_ok_opened _ _ _ _ _ _ size)].
    unfold gz_in_heapA. rewrite owned. split.
    + constructor;[intros member;apply U.elem_in in member;destruct member as [e|[]];congruence|].
      constructor;[intros member;apply U.elem_in in member;destruct member|constructor].
    + split;[intros x [<-|[<-|[]]];[exists ks|exists kp];auto with datatypes|].
      intros x y k h [<-|[<-|[]]] [<-|[<-|[]]] atx aty eq;try reflexivity.
            * replace k with ks in eq by congruence. replace h with kp in eq by congruence. contradiction.
      * replace k with kp in eq by congruence. replace h with ks in eq by congruence. congruence.
Qed.
