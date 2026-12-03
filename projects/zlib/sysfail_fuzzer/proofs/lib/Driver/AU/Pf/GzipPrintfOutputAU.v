(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzCallInstSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfHeadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import I_vsnprintf_snA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfMiddleNativeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_sn2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzPrintf_m GzipPrintfFormats.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzVprintfPfHeadU GzVprintfPfPrintfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzLeafKeepAU GzRepsCKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfPhasesAU GzipPrintfHeadBytesAU GzipPrintfRenderedAU GzipPrintfOutputKeepAU GzipPrintfOutputFieldsAU GzipPrintfOutputBufferAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module E := GzipPrintfHeadFrameAU.
Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation stype := ModelA.PStateA.
Local Notation parg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.parg.
Local Notation map d bs := (LibBlkMapA.bmapA (DState.d_blocks d) bs).
Local Notation writer := (GzWriteSAU.gz_whandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Section Handle.
Context {rc:runConstT}.
Local Notation mem := (word->option byte).
Variables (resv:list (Z*Z)).
Variables (ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2:word) (fc:bv 32) (m:mem)
  (L:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (R:footprint) (st:stype) (d:DS)
  (LB bs:list (AsanCtrl.aptr*Z*Z)) (FK:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock) (p:Z) (g:gzst)
  (lo B A VA:Z) (fmt:list Z) (slots:list word) (args:list parg) (ps:list (list Z)) (r:Z) (canary:word).
Variables (T:Z) (mx:mem) (sx:stype) (dx:DS) (bx:list (AsanCtrl.aptr*Z*Z)) (gx:gzst) (fx:bv 32) (Rx:footprint).
Local Notation saved rule := (E.state resv rule ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK p g lo B A VA
  fmt slots args r).
Hypothesis input:E.pre resv GzipPrintfFormats.format_result ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary.
Hypothesis state:saved (fun g=>gz_size g<>0) T mx sx dx bx gx fx Rx.

Local Notation n := (gz_size gx).
Local Notation top := (bv_unsigned sp).
Local Notation high := (top-128).
Local Notation low := (high-ICVSN_DEPTH).
Local Notation done mf fy := (GzipPrintfMiddleNativeAU.formatted sp p ps r mx dx bx gx mf fy).

Theorem handle mf fy : done mf fy ->
  exists gy, writer mf dx bx p gy /\ gz_size gy=n /\ gz_self gy=gz_self gx /\ gz_blks gy=gz_blks gx /\
    gz_pos gy+gz_skip gy+gz_have gy=gz_pos gx+gz_skip gx+gz_have gx /\
    (forall H (hk:ZHooksS.gzhooks H),GzVprintfPhasesAU.gzv_bodyA hk gx (concat ps) r=
      if (r=?0)||(n<=?r) then ZIface.sret (0,gy) else GzPrintf_m.gzv_tail hk gy r) /\
    (0<r<n -> GzVprintfPhasesAU.gzv_inlive mf dx bx gy r).
Proof.
  intros (b & data & k & q & prefix & mp & buf & mapped & cap & normalized & live & q0 & av0 & upto & sz & len &
    prefix_len & setup & mono0 & inv0 & next & edits & mono1 & inv1 & rounded & local & rendered).
  cbv zeta in *. set (base:=LibBlkMapA.ab3_addr k) in *. set (av:=gz_avail_in gx) in *.
  set (out:=concat ps) in *. set (s:=GzipPrintfRenderedAU.contents data out q av n r).
  set (gy:=GzipPrintfRenderedAU.writer gx b data out q r). exists gy.
  pose proof state as (_ & _ & wh & sized & _ & _ & _ & _ & _ & [(allocated & _ & _ & _ & _ & sys & _ & _ & floor & _) _] & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). change (lo<=top-E.depth) in room. change (ATOP+4096<=lo) in floor.
  assert (cost:128+ICVSN_DEPTH<=E.depth) by (apply Z.leb_le;reflexivity).
  pose proof input as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    (id & number & string & width & parts & _ & _ & _ & pieces & same & _) & _).
  assert (amount:r=Z.of_nat(length out)).
  { unfold out;rewrite same. eapply Printf_sn2.printf_pieces2_length;exact pieces. }
  pose proof (GzipPrintfHeadBytesAU.output _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ input) as chars.
  assert (qzero:=GzipPrintfRenderedAU.q_zero gx q normalized).
  destruct (GzipPrintfOutputKeepAU.keep _ _ L Rx _ LB bx FK mx mp mf dx p gx b data k q r low high wh allocated
    buf mapped q0 av0 ltac:(lia) ltac:(lia) upto cap ltac:(unfold ICVSN_DEPTH in *;lia) ltac:(unfold ICVSN_DEPTH;lia) setup edits mono1 next)
    as (base_lo & p0 & ptop & btop & sh_same & state_same & in_same & field & keep).
  fold base av in base_lo,btop,in_same,field.
  destruct wh as (mode & (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & z1 & z2 & z3 & z4 &
    self & cs & pad1 & pad2 & pad3 & pad4 & ranges & rest & empty & modes & apart & block) & have & [good _] & owns).
  destruct (GzipPrintfRenderedAU.bytes gx b data out q r buf good sized qzero q0 av0 upto amount chars)
    as (same_len & same_live & added & nul & valid). fold av s gy in same_len,same_live,added,nul,valid.
  assert (ids:=GzipPrintfRenderedAU.footprint gx b data out q r buf);fold gy in ids.
  assert (want:=proj1 (GzVprintfPfHeadU.hd_wok_next gx good sized)).
  assert (live':gz_in_live gy=(q,q+av)).
  { unfold gz_in_live. change (gz_next_in gy) with (GpBuf q);change (gz_avail_in gy) with av.
    destruct (Z.eqb_spec av 0) as [zero|];[rewrite (qzero zero),zero;reflexivity|reflexivity]. }
  assert (buffers:GzStateP.gz_bufs gx=true).
  { unfold GzStateP.gz_bufs;rewrite (proj2 (Z.eqb_neq _ _) sized);reflexivity. }
  pose proof (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 rest)))) buffers)) as old.
  rewrite buf,live in old;cbn [fst snd] in old. pose proof (proj1 old) as (k' & mapped' & addr & _).
  rewrite mapped in mapped';injection mapped' as <-;fold base in addr;subst ia.
  pose proof (proj2 (proj2 (proj2 (proj2 old)))) as shadow.
  assert (mono:=wmono_trans psegsAUS _ _ _ mono0 mono1).
  assert (shadow':GzStateAU.blk_shA mf base (Z.of_nat(length data))).
  { eapply GzStateAU.blk_shA_agree;[lia|exact shadow| |].
    - apply sh_same;pose proof (@ATOP_hi rc);lia.
    - intros x inside;apply sh_same;pose proof (@ATOP_hi rc);lia. }
  destruct (GzipPrintfOutputBufferAU.restore mx mf base (map dx bx) b data s q av r out old base_lo mono q0 av0 ltac:(lia) amount in_same
    same_len same_live shadow') as [current extended].
  assert (full:GzStateAU.gzrestA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA mf (map dx bx) p gy pa ma base oa).
  { eapply GzipPrintfOutputFieldsAU.gzv_rest_newinA with (s:=data);
      [apply GzLeafKeepAU.gz_defrep_frame_of_keepA;exact GzRepsCKeepAU.gz_defrepCA_keepA|
       apply GzLeafKeepAU.gz_infrep_frame_of_keepA;exact GzRepsCKeepAU.gz_infrepCA_keepA|exact rest|exact apart|exact mono|exact buf|exact keep|].
    change (GzStateAU.buf_okA mf (map dx bx) (Some(b,s)) base (fst (gz_in_live gy)) (snd (gz_in_live gy))).
    rewrite live';exact current. }
  assert (ranges':gz_ranges gy).
  { apply GzVprintfPfPrintfU.pr_ranges_next. apply GzVprintfPfPrintfU.pr_ranges_in with (s:=data);
      [exact ranges|exact buf|].
    destruct (GzVprintfPfHeadU.hd_wok_next gy valid sized) as (_ & _ & (buffer_id & contents & eq & _ & good_bytes) & _).
    change (Some(b,s)=Some(buffer_id,contents)) in eq. injection eq as <- <-;exact good_bytes. }
  assert (updated:writer mf dx bx p gy).
  { split;[exact mode|]. split.
    - exists pa,ma,base,oa,nx,st0,jk,hw,ef,rs,fn,(base+q),no,ao,z1,z2,z3,z4.
      split;[exact self|]. split;[eapply GzipPrintfOutputKeepAU.state_cells;[exact cs|exact mono|exact state_same|exact field]|].
      split;[exact pad1|]. split;[exact pad2|]. split;[exact pad3|]. split;[exact pad4|]. split;[exact ranges'|]. split;[exact full|].
      split;[intros bad;change (GzStateP.gz_bufs gx=false) in bad;rewrite buffers in bad;discriminate bad|]. split;[exact modes|].
      split;[unfold GzStateBlkA.gz_apartA,GzStateBlkA.gz_ownedA;rewrite ids;exact apart|].
      destruct block as (aligned & sh & region);split;[exact aligned|]. split;[|exact region].
      eapply GzStateAU.shz0_agreeA;[exact p0|lia|exact sh|]. intros x bound;apply sh_same;pose proof (@ATOP_hi rc);lia.
    - split;[exact have|]. split;[|unfold GzStateBlkA.gz_in_heapA;rewrite ids;exact owns].
      split;[exact valid|]. intros _. exists b,s,k;split;[reflexivity|]. split;[exact mapped|exact field]. }
  split;[exact updated|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact ids|]. split;[reflexivity|]. split.
  - intros H hk;eapply GzipPrintfRenderedAU.program;[exact buf|exact normalized|lia|exact nul].
  - intros fits. exists q;split;[reflexivity|]. split;[exact q0|]. split;[exact upto|].
    split;[change (q+av+r<=2*gz_want gx);lia|].
    intros id' s' k' model_entry location. change (Some(b,s)=Some(id',s')) in model_entry;injection model_entry as <- <-.
    rewrite mapped in location;injection location as <-. change (gz_avail_in gy) with av. replace (q+av+r) with (q+(av+r)) by lia. apply extended;[lia|apply added;lia|].
    rewrite (Z.min_l r (n-1) ltac:(lia)) in rendered.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsAUS mf (base+q+av) [CB (Z.to_nat r) (F_fmt_fp_lib.zb (firstn (Z.to_nat r) out))] _) rendered) as [written _].
    exact written.
Qed.
End Handle.
Arguments handle {rc resv ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary T mx sx dx bx gx fx Rx} input state {mf fy}.
