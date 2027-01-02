(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells FP Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzGetsM GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_runW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzReadSAU GzRepsCAU stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFrameAU GzipGetcRangeAU
  GzipGetsBufferedCopyAU GzipGetsCopyInputsAU GzipGetsBufferedEndAU GzipGetsBufferedInputsAU GzipGetcCallerAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsLineCopyA.
Import ListNotations. Local Open Scope Z_scope.
Module Line := GzipBufferedGets.
Module Copy := GzipGetsBufferedCopyAU.
Module Op := stage_siteSA_io_proof.
Local Notation wz := (Z_to_bv 64).
Local Notation zero := (Z_to_bv 8 0).
Local Notation io := AddrAUS.d_sc_io.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation saved len junk s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra :=
  ([CB 8 junk;C8 (wz 3);C8 (wz len);C8 (wz io);C8 (wz SHB)]++
    GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).

Definition returned_at m d lib p g prior bytes old lo top ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc ms :=
  let k:=count bytes in let dst:=io+count prior in
  exists u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 final,
    ms=MS (mkR ra (wz top) gp tp u0 u1 u2 s0 s1 (wz io) y1 y2 y3 y4 y5 y6 y7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      u3 u4 u5 u6) fr (ret_pc ra) fc None final (seg_rom psegsAUS) /\
    handle final d lib p (GzGetsM.gz_x_consume k g) /\ GzReadSAU.buf_bytesA io ((prior++bytes)++[0]) final /\
    rw_cells psegsAUS final io [CB 32769 (GzStateP.zbytes ((prior++bytes)++[0])++skipn (S (length (prior++bytes))) old)] /\
    munch [(dst,dst+k+1);(top-4240,top-144);(p,p+4);(p+8,p+24)] m final /\ wmono psegsAUS m final /\
    mem_inv psegsAUS final /\ stk psegsAUS final lo top.

Theorem run_at {rc:runConstT} R m d lib p g len cursor prior top lo
    ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk old
    link r6 r7 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let offset:=count prior in let dst:=io+offset in let left:=len-offset-1 in let cap:=Z.min (gz_have g) left in let input:=Line.chunk g left in
  let bytes:=Line.line input in let k:=count bytes in let mark:=GzipGetsLineCopyA.found_at cursor (GzGetsM.eol_index input 0) in
  gz_mode g=GZ_READ -> 0<gz_have g -> offset+1<len<=32768 -> (left<=gz_have g \/ In 10 input) ->
  AddrAUS.img_hi<=cursor -> cursor+cap<=lo ->
  GzReadSAU.buf_bytesA io prior m -> GzipGetsCopyInputsAU.ready_at dst R top lo m d lib p g (len-offset) cursor bytes old ->
  rw_cells psegsAUS m (top-144) (saved len junk s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evtF psegsAUS R (returned_at m d lib p g prior bytes old lo top ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc)
    (Copy.entry_at dst top p cursor cap left mark r6 r7 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros offset dst left cap input bytes k mark mode have limit stops srcbase srctop before inputs stackframe.
  assert (start_bound:0<=offset) by (unfold offset;lia).
  assert (dst_bounds:io<=dst /\ dst+(len-offset)<=io+32768) by (unfold dst;lia).
  destruct inputs as (raw & b & ready & amount & have_width & ranges & block & area & above & below & lohigh & lower &
      ceiling & geo & footprint & valid & frame & count_cell & ptr & pos_cell & old_zero & write_range &
      shadow & shadow_range & hand & entire & kept_all).
  pose proof ((proj1 (proj2 (proj1 hand))) mode) as (rh & _).
  destruct (Line.copy_shape g left rh have ltac:(unfold left;lia) stops) as (take & _ & stopped).
  change (0<k<=Z.min (gz_have g) left) in take.
  assert (consume:0<k<=gz_have g) by (split;[exact (proj1 take)|exact (Z.le_trans _ _ _ (proj2 take) (Z.le_min_l _ _))]).
  assert (pos_low:-2^63<=gz_pos g) by (pose proof (proj1 (proj2 ranges));unfold gz_s64 in *;lia).
  assert (pos_high:gz_pos g+k<2^63).
  { assert (bound:gz_posbound g) by (unfold gz_ranges in ranges;tauto).
    unfold gz_posbound,GZ_OFF_MAX in bound;lia. }
  assert (image:0<io /\ io+32769<=AddrAUS.img_hi /\ AddrAUS.img_hi<SHB /\ SHB<HIGHMEM_LO)
    by (repeat split;apply Z.leb_le || apply Z.ltb_lt;reflexivity).
  assert (pc:GzipGetsLineCopyAU.next_offset mark left k=732 /\ GzipGetsLineCopyAU.remaining mark left k=(if mark=?0 then 0 else left)).
  { fold k mark input in stopped. unfold mark,GzipGetsLineCopyA.found_at,GzipGetsLineCopyAU.next_offset,GzipGetsLineCopyAU.remaining.
    destruct (GzGetsM.eol_index input 0) as [index|] eqn:found.
    - rewrite (proj2 (Z.eqb_neq (cursor+index) 0) ltac:(lia));auto.
    - rewrite <-stopped,Z.sub_diag;auto. }
  destruct pc as [done_pc done_left].
  fold k in amount,old_zero,write_range,shadow,shadow_range,kept_all.
  eapply evtF_cut.
  - apply (Copy.transfer_at R dst top p cursor lo (len-offset) g r6 r7 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m raw);
      first [eassumption|exact (proj1 footprint)|lia].
  - intros body (u0 & u1 & u2 & z1 & z2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & mid &
        arrived & data & count' & cursor' & pos' & writes & wm & valid' & frame').
    fold left cap input bytes k mark in arrived. rewrite done_pc,done_left in arrived. subst body.
    fold left cap input bytes k mark in data,count',cursor',pos',writes,wm,valid',frame' |- *.
    set (W:=[(dst,dst+k);(top-4240,top-144);(p,p+4);(p+8,p+24)]) in *.
    assert (saved':rw_cells psegsAUS mid (top-144) (saved len junk s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { eapply rw_cells_transport;[exact stackframe|exact writes|exact wm|].
      change (disjoint_from W (top-144) 144). unfold W;clear -image amount limit above below lower lohigh dst_bounds start_bound;cbn [disjoint_from];intuition lia. }
    assert (byte':rw_cells psegsAUS mid (dst+k) [C1 b]).
    { eapply rw_cells_transport;[exact old_zero|exact writes|exact wm|]. change (disjoint_from W (dst+k) 1).
      unfold W;clear -image amount limit above below lower lohigh dst_bounds start_bound;cbn [disjoint_from];intuition lia. }
    assert (shadow':u8ro psegsAUS mid (shadow_of (dst+k)) [zero]).
    { eapply u8ro_transport;[exact shadow|exact writes|]. change (disjoint_from W (shadow_of (dst+k)) 1).
      destruct block as (_ & _ & app). unfold W,dst;cbn [disjoint_from]. clear -app image amount limit start_bound above below lohigh lower. unfold amem_rng,shadow_of,SHB,HIGHMEM_LO in *.
      rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;intuition lia. }
    replace (dst+k) with (io+(offset+k)) in byte',write_range,shadow',shadow_range |- * by (unfold dst;lia).
    eapply evtF_mono.
    + eapply (GzipGetsBufferedEndAU.finish_regs R mid p top lo len (offset+k) junk b (wz (if mark=?0 then io+(offset+k) else dst))
        (wz mark) (wz k) (wz cursor) (wz k) (if mark=?0 then 0 else left) (wz (AddrAUS.f_gzgets+516))
        ra gp tp u0 u1 u2 z1 z2 y3 y4 y5 y6 y7 u3 u4 u5 u6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc);
        first [eassumption|lia].
    + intros returned (y1 & y2 & final & eqn & terminator & last_write & wm' & good & restored).
      replace (io+(offset+k)) with (dst+k) in terminator,last_write by (unfold dst;lia).
      assert (whole_writes:munch [(dst,dst+k+1);(top-4240,top-144);(p,p+4);(p+8,p+24)] m final).
      { eapply munch_trans;eapply munch_weaken;[|exact writes| |exact last_write];intros a away;unfold W;clear -away amount;cbn [outside] in *;intuition lia. }
      assert (all_wm:=wmono_trans _ _ _ _ wm wm').
      assert (kept:forall addr cs,p<=addr -> addr+Z.of_nat (cells_size cs)<=p+248 ->
        rw_cells psegsAUS mid addr cs -> rw_cells psegsAUS final addr cs).
      { intros addr cs low high cells. eapply rw_cells_transport;[exact cells|exact last_write|exact wm'|].
        cbn [disjoint_from];intuition lia. }
      assert (represented:handle final d lib p (GzGetsM.gz_x_consume k g)).
      { rewrite gzgets_siteP_runW.gzs43_consume_xfer. eapply GzipGetcRangeAU.pending_at with (m:=m)(addr:=cursor);
          [exact hand|exact mode| |exact ptr|exact all_wm| |eapply kept;[lia|cbn;lia|exact count']|
           eapply kept;[lia|cbn;lia|exact cursor']|eapply kept;[lia|cbn;lia|exact pos']].
        - exact consume.
        - apply kept_all;exact whole_writes. }
      assert (prefix:rw_cells psegsAUS final dst [CB (length bytes) (GzStateP.zbytes bytes)]).
      { eapply rw_cells_transport;[exact data|exact last_write|exact wm'|].
        cbn [cells_size csize];rewrite Nat.add_0_r;fold k;cbn [disjoint_from];intuition lia. }
      assert (zero_cell:rw_cells psegsAUS final (dst+k) [CB 1 [zero]]).
      { destruct terminator as ((_ & value) & wr);split;[split;[cbn;auto|exact value]|exact wr]. }
      assert (chunk:GzReadSAU.buf_bytesA dst (bytes++[0]) final).
      { unfold GzReadSAU.buf_bytesA,GzStateP.zbytes;rewrite length_app,map_app.
        apply Op.rw_cells_CB_appA;[exact prefix|exact zero_cell]. }
      assert (first:GzReadSAU.buf_bytesA io prior final).
      { eapply rw_cells_transport;[exact before|exact whole_writes|exact all_wm|].
        cbn [cells_size csize];rewrite Nat.add_0_r;fold offset.
        unfold dst in *;clear -image limit start_bound above lohigh lower;cbn [disjoint_from];intuition lia. }
      assert (out:GzReadSAU.buf_bytesA io ((prior++bytes)++[0]) final).
      { rewrite <-app_assoc. unfold GzReadSAU.buf_bytesA,GzStateP.zbytes. rewrite length_app,map_app.
        apply Op.rw_cells_CB_appA;[exact first|exact chunk]. }
      assert (written:count (prior++bytes)=offset+k) by (rewrite length_app,Nat2Z.inj_add;reflexivity).
      set (prefix_length:=S (length (prior++bytes))).
      set (remaining:=(32769-prefix_length)%nat).
      assert (fits:(prefix_length<=32769)%nat).
      { apply Nat2Z.inj_le;unfold prefix_length;rewrite Nat2Z.inj_succ,written.
        change (offset+k+1<=32769);lia. }
      assert (total:(prefix_length+remaining)%nat=32769%nat) by (unfold remaining;rewrite Nat.add_comm;apply Nat.sub_add;exact fits).
      assert (full:rw_cells psegsAUS final io [CB 32769 (GzStateP.zbytes ((prior++bytes)++[0])++skipn prefix_length old)]).
      { rewrite <-total. apply Op.rw_cells_CB_appA.
        - unfold GzReadSAU.buf_bytesA in out. rewrite length_app in out;replace (length (prior++bytes)+length [0])%nat with prefix_length in out by (unfold prefix_length;cbn;lia).
          exact out.
        - eapply rw_cells_transport;[apply Op.rw_cells_CB_suffixA;rewrite total;exact entire|exact whole_writes|exact all_wm|].
          pose proof (f_equal Z.of_nat total) as size.
          rewrite Nat2Z.inj_add in size. change (Z.of_nat prefix_length+Z.of_nat remaining=32769) in size.
          assert (start:Z.of_nat prefix_length=offset+k+1) by
            (unfold prefix_length;rewrite Nat2Z.inj_succ,written;lia).
          cbn [cells_size csize];rewrite Nat.add_0_r. unfold dst in *;clear -start size amount limit image above below lower lohigh start_bound.
          cbn [disjoint_from];intuition lia. }
      exists u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,final. split.
      * exact eqn.
      * exact (conj represented (conj out (conj full (conj whole_writes (conj all_wm (conj good restored)))))).
Qed.

Theorem run {rc:runConstT} R m d lib p g len cursor top lo
    ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk old
    link r6 r7 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let left:=len-1 in let cap:=Z.min (gz_have g) left in let input:=Line.chunk g left in
  let bytes:=Line.line input in let k:=count bytes in let mark:=GzipGetsLineCopyA.found_at cursor (GzGetsM.eol_index input 0) in
  gz_mode g=GZ_READ -> 0<gz_have g -> 1<len<=32768 -> (left<=gz_have g \/ In 10 input) ->
  AddrAUS.img_hi<=cursor -> cursor+cap<=lo ->
  GzipGetsCopyInputsAU.ready R top lo m d lib p g len cursor bytes old ->
  rw_cells psegsAUS m (top-144) (saved len junk s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evtF psegsAUS R (fun ms=>exists u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 final,
    ms=MS (mkR ra (wz top) gp tp u0 u1 u2 s0 s1 (wz io) y1 y2 y3 y4 y5 y6 y7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      u3 u4 u5 u6) fr (ret_pc ra) fc None final (seg_rom psegsAUS) /\
    handle final d lib p (GzGetsM.gz_x_consume k g) /\ GzReadSAU.buf_bytesA io (bytes++[0]) final /\
    rw_cells psegsAUS final io [CB 32769 (GzStateP.zbytes (bytes++[0])++skipn (S (length bytes)) old)] /\
    munch [(io,io+k+1);(top-4240,top-144);(p,p+4);(p+8,p+24)] m final /\ wmono psegsAUS m final /\
    mem_inv psegsAUS final /\ stk psegsAUS final lo top)
    (Copy.entry top p cursor cap left mark r6 r7 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros left cap input bytes k mark mode have limit stops low high prepared saved.
  pose proof prepared as (raw & b & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & all & _).
  assert (empty:GzReadSAU.buf_bytesA io [] m) by exact (Op.rw_cells_CB_prefixA m io 0 32769 old all).
  pose proof (run_at R m d lib p g len cursor [] top lo ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk old
    link r6 r7 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc) as use.
  cbv zeta in use. change (count ([]:list Z)) with 0 in use. rewrite ?Z.sub_0_r,?Z.add_0_r in use.
  exact (use mode have limit stops low high empty prepared saved).
Qed.

Theorem from_call {rc:runConstT} resv D T L R m st d lb lib fk p g len cursor prior lo B
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk old
    link r6 r7 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let top:=bv_unsigned sp in let off:=count prior in let left:=len-off-1 in let cap:=Z.min (gz_have g) left in
  let input:=Line.chunk g left in let bytes:=Line.line input in let mark:=GzipGetsLineCopyA.found_at cursor (GzGetsM.eol_index input 0) in
  4368<=D -> GzipGetcCallerAU.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  gz_mode g=GZ_READ -> 0<gz_have g -> off+1<len<=32768 -> (left<=gz_have g \/ In 10 input) ->
  AddrAUS.img_hi<=cursor -> cursor+cap<=lo -> rw_cells psegsAUS m (p+8) [C8 (wz cursor)] ->
  GzReadSAU.buf_bytesA io prior m -> rw_cells psegsAUS m io [CB 32769 old] ->
  rw_cells psegsAUS m (top-144) (saved len junk s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evtF psegsAUS R (returned_at m d lib p g prior bytes old lo top ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc)
    (Copy.entry_at (io+off) top p cursor cap left mark r6 r7 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros top off left cap input bytes mark deep entry hand mode have width stops low high ptr prefix whole slots.
  pose proof entry as [(_ & _ & _ & _ & limit & system & _) (_ & _ & _ & _ & bp & _)].
  destruct (GzipGetsBufferedInputsAU.C.gzc_sys_pre_lawA _ _ _ _ _ _ system) as (_ & _ & space).
  assert (0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity). fold top in limit,space.
  pose proof (GzipGetsBufferedInputsAU.at_offset resv D T L R m st d lb lib fk ra sp tp fc lo B p g (len-off) cursor off old
    deep entry hand mode have ltac:(lia) ltac:(unfold off;lia) ltac:(lia) ltac:(unfold cap,left in *;lia) ptr whole) as ready.
  exact (run_at R m d lib p g len cursor prior top lo ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk old
    link r6 r7 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mode have width stops low high prefix ready slots).
Qed.
