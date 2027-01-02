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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzReadSA GzRepsCA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsKNrLeafPfA GzipReadFileStartFrameA GzipReadFrameA GzipReadInputsA GzipGetcRangeA
  GzipGetsLineCopyA GzipGetsBufferedCopyA GzipGetsBufferedInputsA GzipGetsBufferedEndA.
Import ListNotations. Local Open Scope Z_scope.
Module Line := GzipBufferedGets.
Module Copy := GzipGetsBufferedCopyA.
Module Op := stage_siteSA_io_proof.
Local Notation wz := (Z_to_bv 64).
Local Notation zero := (Z_to_bv 8 0).
Local Notation io := AddrAS.d_sc_io.
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation saved p len junk s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra :=
  ([CB 32 junk;C8 (wz (shadow_of (p+120)));C8 (wz 3);C8 (wz len);C8 (wz io);C8 (wz SHB)]++
    GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).

Definition returned_at m d lib p g prior bytes old lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc ms :=
  let top:=bv_unsigned sp in let k:=count bytes in let dst:=io+count prior in
  exists u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 final,
    ms=MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (wz io) y1 y2 y3 y4 y5 y6 y7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      u3 u4 u5 u6) fr (ret_pc ra) fc None final (seg_rom psegsAS) /\
    handle final d lib p (GzGetsM.gz_x_consume k g) /\ GzReadSA.buf_bytesA io ((prior++bytes)++[0]) final /\
    rw_cells psegsAS final io [CB 32769 (GzStateP.zbytes ((prior++bytes)++[0])++skipn (S (length (prior++bytes))) old)] /\
    munch [(dst,dst+k+1);(top-4272,top-176);(p,p+4);(p+8,p+24)] m final /\ wmono psegsAS m final /\
    mem_inv psegsAS final /\ stk psegsAS final lo top.

Definition returned m d lib p g bytes old lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc ms :=
  let top:=bv_unsigned sp in let k:=count bytes in
  exists u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 final,
    ms=MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (wz io) y1 y2 y3 y4 y5 y6 y7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      u3 u4 u5 u6) fr (ret_pc ra) fc None final (seg_rom psegsAS) /\
    handle final d lib p (GzGetsM.gz_x_consume k g) /\ GzReadSA.buf_bytesA io (bytes++[0]) final /\
    rw_cells psegsAS final io [CB 32769 (GzStateP.zbytes (bytes++[0])++skipn (S (length bytes)) old)] /\
    munch [(io,io+k+1);(top-4272,top-176);(p,p+4);(p+8,p+24)] m final /\ wmono psegsAS m final /\
    mem_inv psegsAS final /\ stk psegsAS final lo top.

Theorem run_at {rc:runConstT} resv D T L R m st d lb lib fk p g len cursor prior lo B
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk old
    link r6 r7 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let top:=bv_unsigned sp in let offset:=count prior in let dst:=io+offset in let left:=len-offset-1 in let cap:=Z.min (gz_have g) left in let input:=Line.chunk g left in
  let bytes:=Line.line input in let k:=count bytes in let mark:=GzipGetsLineCopyA.found_at cursor (GzGetsM.eol_index input 0) in
  4368<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g -> gz_mode g=GZ_READ ->
  gz_skip g=0 -> 0<gz_have g -> offset+1<len<=32768 -> (left<=gz_have g \/ In 10 input) ->
  AddrAS.img_hi<=cursor -> cursor+cap<=lo -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  GzReadSA.buf_bytesA io prior m -> rw_cells psegsAS m io [CB 32769 old] ->
  rw_cells psegsAS m (top-176) (saved p len junk s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evtF psegsAS R (returned_at m d lib p g prior bytes old lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc)
    (Copy.entry_at dst top p cursor cap left mark r6 r7 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros top offset dst left cap input bytes k mark depth origin hand mode skip have limit stops srcbase srctop ptr prior_at entire stackframe.
  assert (start_bound:0<=offset) by (unfold offset;lia).
  assert (dst_bounds:io<=dst /\ dst+(len-offset)<=io+32768) by (unfold dst;lia).
  pose proof ((proj1 (proj2 (proj1 hand))) mode) as (rh & _).
  pose proof origin as [(_ & _ & _ & _ & _ & sys & _) _].
  pose proof (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). fold top in room.
  pose proof (GzRdOpsKNrLeafPfA.word_rangeA sp top eq_refl) as top_range.
  assert (image:0<io /\ io+32769<=AddrAS.img_hi /\ AddrAS.img_hi<SHB /\ SHB<HIGHMEM_LO)
    by (repeat split;apply Z.leb_le || apply Z.ltb_lt;reflexivity).
  pose proof (GzipGetsBufferedInputsA.prepare_at resv D T L R m st d lb lib fk ra sp tp fc lo B p g (len-offset) cursor offset old
    depth origin hand mode skip have ltac:(lia) start_bound ltac:(lia) ltac:(unfold cap,left in *;lia) ptr entire)
    as (raw & b & ready & amount & have_width & block & area & above & below & lohigh & lower & ceiling & geo & footprint &
        valid & frame & count_cell & pos_cell & old_zero & write_range & shadow & shadow_range & dest).
  fold dst in ready,old_zero,write_range,shadow,shadow_range,dest.
  fold top left cap input bytes k in ready,amount,count_cell,pos_cell,old_zero,write_range,shadow,shadow_range,lower,ceiling,geo,footprint,frame.
  destruct (Copy.finished g left cursor rh have ltac:(unfold left;lia) ltac:(lia) stops) as (finish_pc & finish_left).
  fold input bytes k mark in finish_pc,finish_left.
  eapply evtF_cut.
  - eapply (Copy.transfer_at R dst top p cursor lo (len-offset) g r6 r7 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m raw);
      first [eassumption|exact (proj1 footprint)|lia].
  - intros body (u0 & u1 & u2 & z0 & z1 & z2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & mid &
        arrived & data & count' & cursor' & pos' & writes & wm & valid' & frame').
    fold top left cap input bytes k mark in arrived. rewrite finish_pc,finish_left in arrived;subst body.
    fold top left cap input bytes k mark in data,count',cursor',pos',writes,wm,valid',frame' |- *.
    set (W:=[(dst,dst+k);(top-4272,top-176);(p,p+4);(p+8,p+24)]) in *.
    assert (saved':rw_cells psegsAS mid (top-176) (saved p len junk s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { eapply rw_cells_transport;[exact stackframe|exact writes|exact wm|].
      change (disjoint_from W (top-176) 176). unfold W;clear -image amount limit above below lower lohigh dst_bounds start_bound;cbn [disjoint_from];intuition lia. }
    assert (byte':rw_cells psegsAS mid (dst+k) [C1 b]).
    { eapply rw_cells_transport;[exact old_zero|exact writes|exact wm|]. change (disjoint_from W (dst+k) 1).
      unfold W;clear -image amount limit above below lower lohigh dst_bounds start_bound;cbn [disjoint_from];intuition lia. }
    assert (shadow':u8ro psegsAS mid (shadow_of (dst+k)) [zero]).
    { eapply u8ro_transport;[exact shadow|exact writes|]. change (disjoint_from W (shadow_of (dst+k)) 1).
      destruct block as (_ & _ & app). unfold W,dst;cbn [disjoint_from].
      clear -app image amount limit start_bound above below lohigh lower.
      unfold amem_rng,shadow_of,SHB,HIGHMEM_LO in *.
      rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;intuition lia. }
    replace (dst+k) with (io+(offset+k)) in byte',write_range,shadow',shadow_range |- * by (unfold dst;lia).
    eapply evtF_mono.
    + eapply (GzipGetsBufferedEndA.finish_at R mid p top lo len (offset+k) k junk b mark cursor (if mark=?0 then 0 else left)
        (wz (AddrAS.f_gzgets+996)) ra gp tp u0 u1 u2 z0 z1 z2 y3 y4 y5 y6 y7 u3 u4 u5 u6
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc);first [eassumption|lia].
    + intros returned (y1 & y2 & final & eqn & terminator & last_write & wm' & good & restored).
      replace (io+(offset+k)) with (dst+k) in terminator,last_write by (unfold dst;lia).
      assert (whole_writes:munch [(dst,dst+k+1);(top-4272,top-176);(p,p+4);(p+8,p+24)] m final).
      { eapply munch_trans;eapply munch_weaken;[|exact writes| |exact last_write];intros a away;unfold W;clear -away amount;cbn [outside] in *;intuition lia. }
      assert (all_wm:=wmono_trans _ _ _ _ wm wm').
      assert (kept:forall addr cs,p<=addr -> addr+Z.of_nat (cells_size cs)<=p+248 ->
        rw_cells psegsAS mid addr cs -> rw_cells psegsAS final addr cs).
      { intros addr cs low high cells. eapply rw_cells_transport;[exact cells|exact last_write|exact wm'|].
        cbn [disjoint_from];intuition lia. }
      assert (represented:handle final d lib p (GzGetsM.gz_x_consume k g)).
      { rewrite gzgets_siteP_runW.gzs43_consume_xfer. eapply GzipGetcRangeA.pending_at with (m:=m)(addr:=cursor);
          [exact hand|exact mode| |exact ptr|exact all_wm| |eapply kept;[lia|cbn;lia|exact count']|
           eapply kept;[lia|cbn;lia|exact cursor']|eapply kept;[lia|cbn;lia|exact pos']].
        - destruct (Line.copy_shape g left rh have ltac:(unfold left;lia) stops) as (take & _). change (0<k<=Z.min (gz_have g) left) in take.
          split;[exact (proj1 take)|exact (Z.le_trans _ _ _ (proj2 take) (Z.le_min_l _ _))].
        - apply (GzipReadInputsA.unchanged resv D T L R m final st d lb lib fk ra sp tp fc lo B p g dst (len-offset));
            [exact depth|exact origin|exact hand|lia|exact dest|].
          eapply munch_weaken;[|exact whole_writes];intros a away;unfold top in *;clear -away amount;cbn [outside] in *;intuition lia. }
      assert (prefix:rw_cells psegsAS final dst [CB (length bytes) (GzStateP.zbytes bytes)]).
      { eapply rw_cells_transport;[exact data|exact last_write|exact wm'|].
        cbn [cells_size csize];rewrite Nat.add_0_r;fold k;cbn [disjoint_from];intuition lia. }
      assert (zero_cell:rw_cells psegsAS final (dst+k) [CB 1 [zero]]).
      { destruct terminator as ((_ & value) & wr);split;[split;[cbn;auto|exact value]|exact wr]. }
      assert (chunk:GzReadSA.buf_bytesA dst (bytes++[0]) final).
      { unfold GzReadSA.buf_bytesA,GzStateP.zbytes;rewrite length_app,map_app.
        apply Op.rw_cells_CB_appA;[exact prefix|exact zero_cell]. }
      assert (first:GzReadSA.buf_bytesA io prior final).
      { eapply rw_cells_transport;[exact prior_at|exact whole_writes|exact all_wm|].
        cbn [cells_size csize];rewrite Nat.add_0_r;fold offset.
        unfold dst in *;clear -image limit start_bound above lohigh lower;cbn [disjoint_from];intuition lia. }
      assert (out:GzReadSA.buf_bytesA io ((prior++bytes)++[0]) final).
      { rewrite <-app_assoc. unfold GzReadSA.buf_bytesA,GzStateP.zbytes. rewrite length_app,map_app.
        apply Op.rw_cells_CB_appA;[exact first|exact chunk]. }
      assert (written:count (prior++bytes)=offset+k) by (rewrite length_app,Nat2Z.inj_add;reflexivity).
      set (prefix_length:=S (length (prior++bytes))).
      set (remaining:=(32769-prefix_length)%nat).
      assert (fits:(prefix_length<=32769)%nat).
      { apply Nat2Z.inj_le;unfold prefix_length;rewrite Nat2Z.inj_succ,written.
        change (offset+k+1<=32769);lia. }
      assert (total:(prefix_length+remaining)%nat=32769%nat) by (unfold remaining;rewrite Nat.add_comm;apply Nat.sub_add;exact fits).
      assert (full:rw_cells psegsAS final io [CB 32769 (GzStateP.zbytes ((prior++bytes)++[0])++skipn prefix_length old)]).
      { rewrite <-total. apply Op.rw_cells_CB_appA.
        - unfold GzReadSA.buf_bytesA in out. rewrite length_app in out;replace (length (prior++bytes)+length [0])%nat with prefix_length in out by (unfold prefix_length;cbn;lia).
          exact out.
        - eapply rw_cells_transport;[apply Op.rw_cells_CB_suffixA;rewrite total;exact entire|exact whole_writes|exact all_wm|].
          pose proof (f_equal Z.of_nat total) as size.
          rewrite Nat2Z.inj_add in size. change (Z.of_nat prefix_length+Z.of_nat remaining=32769) in size.
          assert (start:Z.of_nat prefix_length=offset+k+1) by
            (unfold prefix_length;rewrite Nat2Z.inj_succ,written;lia).
          cbn [cells_size csize];rewrite Nat.add_0_r. unfold dst in *;clear -start size amount limit image above below lower lohigh start_bound.
          cbn [disjoint_from];intuition lia. }
      exists u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,final. split.
      * unfold top in eqn;rewrite Z_to_bv_bv_unsigned in eqn;exact eqn.
      * exact (conj represented (conj out (conj full (conj whole_writes (conj all_wm (conj good restored)))))).
Qed.

Theorem run {rc:runConstT} resv D T L R m st d lb lib fk p g len cursor lo B
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk old
    link r6 r7 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let top:=bv_unsigned sp in let left:=len-1 in let cap:=Z.min (gz_have g) left in let input:=Line.chunk g left in
  let bytes:=Line.line input in let k:=count bytes in let mark:=GzipGetsLineCopyA.found_at cursor (GzGetsM.eol_index input 0) in
  4368<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g -> gz_mode g=GZ_READ ->
  gz_skip g=0 -> 0<gz_have g -> 1<len<=32768 -> (left<=gz_have g \/ In 10 input) ->
  AddrAS.img_hi<=cursor -> cursor+cap<=lo -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAS m io [CB 32769 old] ->
  rw_cells psegsAS m (top-176) (saved p len junk s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evtF psegsAS R (returned m d lib p g bytes old lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc)
    (Copy.entry top p cursor cap left mark r6 r7 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros top left cap input bytes k mark depth origin hand mode skip have limit stops srcbase srctop ptr entire stackframe.
  assert (empty:GzReadSA.buf_bytesA io [] m) by (exact (Op.rw_cells_CB_prefixA m io 0 32769 old entire)).
  pose proof (run_at resv D T L R m st d lb lib fk p g len cursor [] lo B ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk old link r6 r7 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc) as common.
  cbv zeta in common. change (count []) with 0 in common. rewrite Z.sub_0_r,Z.add_0_r in common.
  exact (common depth origin hand mode skip have limit stops srcbase srctop ptr empty entire stackframe).
Qed.
