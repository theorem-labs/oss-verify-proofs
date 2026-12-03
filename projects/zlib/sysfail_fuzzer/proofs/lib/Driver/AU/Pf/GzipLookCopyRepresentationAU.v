(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells RunConst Mem Step ZBridge InitMem Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzipLookCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU GzLeafKeepAU GzLeafStateAU GzLeafRebuildAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookCopyAU GzipLookCopyDataAU GzipLookCopyKeepAU
  GzipLookCopyCellsAU GzipLookCopyContentsAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU.
Module Model:=GzipLookCopyModel.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation image:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation gd:=GzRepsCAU.gz_defrepCA.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation rep:=(GzLeafStateAU.gzrepA gd gi).
Local Notation rest:=(GzLeafStateAU.gzrestA gd gi).
Local Notation buffer:=GzLeafStateAU.buf_okA.
Local Notation writes:=GzipLookCopyAU.effects.

Lemma pointer_unique m p a b :
  0<=a<2^64 -> 0<=b<2^64 -> rw_cells image m p [C8 (wz a)] -> rw_cells image m p [C8 (wz b)] -> a=b.
Proof.
  intros low high x y. pose proof (rw_cells_read image m p _ 0 (C8 (wz a)) x eq_refl) as r.
  pose proof (rw_cells_read image m p _ 0 (C8 (wz b)) y eq_refl) as s.
  rewrite r in s. assert (eqbytes:le8 (wz a)=le8 (wz b)) by (exact (f_equal (fun o=>match o with Some v=>v | None=>[] end) s)).
  apply (f_equal le_bytes_to_word) in eqbytes;rewrite !le_bytes_to_word_le8 in eqbytes.
  apply (f_equal bv_unsigned) in eqbytes;rewrite !unsigned_lit in eqbytes by lia;exact eqbytes.
Qed.

Theorem rebuild {rc:runConstT} L R m mf st bl lb lib fk p h q src dst oldptr old :
  let table:=bmapA bl lib in let n:=gz_avail_in h in let raw:=GzStateP.zbytes (GzReadM.gz_in_bytes h) in
  heap L R st (GzCallAU.gz_blocksA lb lib fk) m -> rep m table p h -> gz_in_heapA table h (lb++lib) ->
  GzReadM.gz_rhinv h -> gz_have h=0 -> gz_pos h+gz_skip h+n<=GZ_OFF_MAX -> ATOP<=q-4096 ->
  Z.of_nat (length old)=2*gz_size h -> GzipLookCopyDataAU.buffers m R p n src dst oldptr raw old ->
  munch (writes p dst n q) m mf -> wmono image m mf ->
  rw_cells image mf p [C4 (wz n)] -> rw_cells image mf (p+8) [C8 (wz dst)] ->
  rw_cells image mf (p+72) [C4 (wz 1)] -> rw_cells image mf (p+144) [C4 (wz 0)] ->
  rw_cells image mf dst [CB (length raw) raw] -> rw_cells image mf (dst+n) [CB (length old-length raw) (skipn (length raw) old)] ->
  rep mf table p (Model.state h).
Proof.
  intros table n raw hp original owned rh no_out limit room extent
    [pos qty _ dst_bounds space _ _ away _ output_word _ source_bytes _ _ _ _ (_ & (dband & _) & _)] actual mono have cursor how count copied suffix.
  destruct original as (pa & ma & ia & oa & nx & zs & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
    self & cells & l1 & l2 & l3 & l4 & ranges & outside0 & no_buffers & modes & apart & block).
  pose proof rh as (mode & _ & alloc & _ & _ & span & inner & _).
  fold n in span,inner. destruct alloc as [(sz & _)|(sz & bi & ii & bo & oo & in0 & ilen & out0 & olen)];[lia|].
  destruct (inner ltac:(lia)) as (offset & next & off0 & offlimit).
  assert (enabled:GzStateP.gz_bufs h=true) by (unfold GzStateP.gz_bufs;apply Bool.negb_true_iff,Z.eqb_neq;lia).
  pose proof outside0 as (_ & _ & _ & _ & bufs & _). destruct (bufs enabled) as [_ outbuf].
  assert (inactive:gz_out_live h=(0,0)) by (unfold gz_out_live;rewrite mode,Z.eqb_refl,no_out;reflexivity).
  rewrite inactive,out0 in outbuf;cbn [fst snd] in outbuf.
  pose proof outbuf as ((obj & mapped & address & fits) & _ & _ & _ & shadow0).
  assert (listed:forall id k,table id=Some k -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk)).
  { intros id k hit;apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit. }
  assert (bound:forall id k,table id=Some k -> 0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
  { intros id k hit;exact (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp (listed _ _ hit)). }
  destruct self as (obj0 & hit0 & addr0 & fits0).
  pose proof (bound _ _ mapped) as boundout;pose proof (bound _ _ hit0) as boundself.
  rewrite address in boundout;rewrite addr0 in boundself. pose proof (@ATOP_hi rc).
  assert (d0:0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity).
  assert (ident:dst=oa) by (eapply pointer_unique;[lia|lia|exact output_word|exact (GzqRepCellsP.rw_cells_slice image m p _ 10 1 cells)]).
  subst dst. assert (nfit:0<=n<=ab3_size obj) by lia.
  pose proof (proj2 (proj2 block)) as pband.
  rewrite <-address in actual,dband.
  destruct (GzipLookCopyKeepAU.preserve L R m mf st bl lb lib fk p h q bo oo obj n hp owned apart out0 mapped nfit
    ltac:(lia) ltac:(lia) pband ltac:(unfold amem_rng in dband |- *;lia) room actual mono) as (unchanged & shade & subset).
  assert (prior:rest m table p (gz_set_out None h) pa ma ia oa).
  { destruct outside0 as (path_block & path_data & path_shadow & msg & buffers & zs_good).
    split;[exact path_block|]. split;[exact path_data|]. split;[exact path_shadow|]. split;[exact msg|].
    split;[intros on;exact (conj (proj1 (buffers enabled)) I)|exact zs_good]. }
  assert (other:rest mf table p (gz_set_out None h) pa ma ia oa).
  { eapply GzLeafRebuildAU.gzrestA_munch_fp_L;[eapply GzLeafKeepAU.gz_defrep_frame_of_keepA;exact GzRepsCKeepAU.gz_defrepCA_keepA|
      eapply GzLeafKeepAU.gz_infrep_frame_of_keepA;exact GzRepsCKeepAU.gz_infrepCA_keepA|exact prior| |exact mono|reflexivity|exact subset].
    intros id k inside hit;apply (apart id k (GzipLookCopyKeepAU.subset h bo oo id out0 inside) hit). }
  assert (final:rep mf table p (Model.state h)).
  { exists pa,ma,ia,oa,nx,zs,jk,hw,ef,rs,fn,(ia+offset),no,ao,pd1,pd2,zr1,zr2.
    split;[unfold Model.state;rewrite out0;exists obj0;auto|].
    split;[eapply GzipLookCopyCellsAU.update;[exact mode|exact out0|exact next|exact (proj1 pos)|exact cells|exact mono|exact unchanged|exact have|exact cursor|exact how|exact count]|].
    do 4 (split;[assumption|]). split;[eapply Model.ranges;[exact ranges|exact rh|exact no_out|exact (proj1 pos)|exact limit]|].
    unfold Model.state;rewrite out0.
    set (h':=gz_set_how COPY (gz_set_avail_in 0 (gz_set_x n 0 (gz_pos h) (gz_set_out (Some (bo,GzReadM.write_at oo 0 (GzReadM.gz_in_bytes h))) h)))).
    split.
    - destruct other as (path_block & path_data & path_shadow & msg & buffers & zs_good).
      split;[exact path_block|]. split;[exact path_data|]. split;[exact path_shadow|]. split;[exact msg|]. split;[|exact zs_good].
      intros on. assert (inlive:gz_in_live h'=(0,0)) by (unfold gz_in_live;change (gz_next_in h') with (gz_next_in h);rewrite next;reflexivity).
      assert (outlive:gz_out_live h'=(0,n)).
      { unfold gz_out_live;change (gz_mode h') with (gz_mode h);change (gz_have h') with n;rewrite mode,Z.eqb_refl,(proj2 (Z.ltb_lt 0 n) ltac:(lia));reflexivity. }
      rewrite inlive,outlive;cbn [fst snd]. split.
      + change (buffer mf table (gz_in h) ia 0 0);rewrite in0. pose proof (proj1 (buffers enabled)) as old_in.
        change (gz_in (gz_set_out None h)) with (gz_in h) in old_in;rewrite in0 in old_in;eapply GzipLookCopyContentsAU.inactive;exact old_in.
      + eapply GzipLookCopyContentsAU.output with (old:=old);[exact outbuf|lia| |lia|lia|exact shade|exact copied|exact suffix].
        unfold raw,GzStateP.zbytes in qty;rewrite length_map in qty;exact qty.
    - split;[intros off;change (GzStateP.gz_bufs h=false) in off;congruence|]. split;[exact modes|]. split.
      + intros id k inside hit;eapply (apart id k);[|exact hit]. unfold gz_ownedA,gz_blks in inside |- *;rewrite out0;exact inside.
      + destruct block as (align & clean & band). split;[exact align|]. split;[|exact band].
        eapply GzLeafStateAU.shz0_agreeA;[lia|lia|exact clean|intros;apply shade;lia]. }
  exact final.
Qed.
