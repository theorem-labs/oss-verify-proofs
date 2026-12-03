(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS GzReadM GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA ArmStmtSAU SAUSpFrame LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzStateAU GzRepsCAU GzCallAU LibRepFullA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcCallerAU GzipReadFieldsAU GzReadOperationsAU GzRdOpsNrLeafPfAU BufferSourceAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
Import ListNotations. Local Open Scope Z_scope.
Module Op := stage_siteSA_io_proof.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation io := AddrAUS.d_sc_io.
#[local] Abbreviation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Src := GzipGetcCallerAU.
#[local] Abbreviation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).



Lemma first_byte m old : rw_cells psegsAUS m io [CB 32769 old] -> exists b,rw_cells psegsAUS m io [C1 b].
Proof.
  intro cell. pose proof (Op.rw_cells_CB_prefixA m io 1 32768 old cell) as one.
  destruct old as [|b old];[destruct one as [([bad _] & _) _];discriminate|].
  exists b. destruct one as ((_ & area) & wr);split;[split;[cbn;auto|exact area]|exact wr].
Qed.

Lemma first_shadow {rc:runConstT} F R m : fpA F R -> glob_shzSAU m ->
  u8ro psegsAUS m (shadow_of io) [Z_to_bv 8 0] /\ rng R (shadow_of io) 1.
Proof.
  intros fp global. destruct (BufferSourceAU.geometry false F R m 16 ltac:(change (0<16<=32769);lia) fp global)
    as ((r & _ & bytes) & _). change (bytes_at psegsAUS m (shadow_of io) ([Z_to_bv 8 0]++[Z_to_bv 8 r])) in bytes.
  split;[exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) bytes))|].
  destruct fp as (_ & _ & _ & band & _).
  eapply rng_sub;[exact band|apply Z.leb_le;reflexivity|apply Z.leb_le;reflexivity].
Qed.

Lemma selected_handle {rc:runConstT} F FB R d s m c idx e g p :
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> dinv d -> SA_A43_proof.hslot43 d c idx e p -> h_p e=Some (DslZlibS.ZO_gz g) ->
  exists la lib er,M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er /\ handle m d lib p g.
Proof.
  intros mc inv (_ & index & selected & _ & pointer) payload.
  destruct (proj1 (M.MemInvAc_iff _ _ _ _ _ _ _ _ _) mc) as (la & lib & er & opened).
  exists la,lib,er. split;[exact opened|]. pose proof opened as (_ & _ & _ & _ & _ & heap & library & _).
  pose proof (Src.Id.lbl_ptr_nodupA _ _ _ _ (H.AI_hb_ids AI _ _ _ _ _ heap)) as ids. rewrite <-selected in payload.
  pose proof (Src.Lib.LR_GZ_REP_LAW_A_ok Src.Zd.srep_defA Src.Zi.srep_infA Src.Zt.trepA Src.Zt.tfpA
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA _ _ _ _ _ _ _ library index (proj2 (di_ids _ inv)) ids payload) as hand.
  rewrite pointer in hand. exact hand.
Qed.

Theorem geometry {rc:runConstT} F FB R d s m c sv idx e g p depth :
  let top:=ac_s1 F in let sp:=wz top in
  0<depth<=ARM_STACK_A-SAU_DS_FRAME ->
  actx_okA F -> ac_sp F=top+SAU_DS_FRAME -> B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists l md,dframeA F FB l md sv m) -> dfkA FB m ->
  dinv d -> SA_A43_proof.hslot43 d c idx e p -> h_p e=Some (DslZlibS.ZO_gz g) ->
  exists la lib er, M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er /\ handle m d lib p g /\
    bv_unsigned (wz p)=p /\ AddrAUS.img_hi<=p /\ gz_blkA m p /\ gz_fpA R p /\ shbase_ok psegsAUS m /\
    GzRdOpsNrLeafPfAU.nrl_geoA depth (bv_unsigned sp) (ac_lo F) /\ GzRdOpsNrLeafPfAU.nrl_fpA R depth (bv_unsigned sp) /\
    p+248<=bv_unsigned sp-depth /\ mem_inv psegsAUS m /\ stk psegsAUS m (ac_lo F) (bv_unsigned sp) /\ bv_unsigned sp=top.
Proof.
  intros top sp depth_range ok eqtop fb slen fp mc (lo & md & frame) fake inv source payload.
  destruct (selected_handle F FB R d s m c idx e g p mc inv source payload) as (la & lib & er & opened & hand).
  pose proof source as (pbound & index & selected & _ & esp). rewrite <-selected in payload.
  destruct (GzReadOperationsAU.gz_query_call F FB R d s m c lo md sv idx g p ok eqtop fb slen fp mc frame fake inv
    index payload esp ltac:(lia)) as ((valid & range & stack & _ & floor & _ & image & _ & _ & _ & base & block & hfp & upper) & _).
  pose proof hand as [(represented & rights & _) own].
  pose proof represented as (pa & ma & ia & oa & nx & stream & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    (k & mapped & address & sizek) & cells & _).
  pose proof opened as (_ & _ & _ & _ & _ & heap & _). pose proof (GzStateAU.gz_in_heapA_blk _ g lib (gz_self g) k own (or_introl eq_refl) mapped) as listed.
  assert (member:In (to_ablock k) (map to_ablock (ac_lb (arm_ctxA F FB)++la++lib) ++ ac_fk (arm_ctxA F FB)))
    by (apply in_or_app;left;apply in_map,in_or_app;right;apply in_or_app;right;exact listed).
  pose proof (H.AI_block_bounds AI _ _ _ _ _ _ heap member) as (above & _ & bound).
  change (AddrAUS.img_hi<=ab3_addr k) in above. change (ab3_addr k+ab3_size k<=ATOP) in bound.
  change (ab3_addr k=p) in address. change (248<=ab3_size k) in sizek.
  pose proof ok as (align & low & room & ab & ab47 & _ & _ & ftop & _). pose proof fp as (stackfp & _).
  pose proof (@ATOP_lo rc). unfold SAU_DS_FRAME,ARM_STACK_A in eqtop,room,depth_range.
  assert (topw:bv_unsigned sp=top) by (unfold sp,top;apply unsigned_lit;exact range).
  assert (geo:GzRdOpsNrLeafPfAU.nrl_geoA depth top (ac_lo F)).
  { unfold GzRdOpsNrLeafPfAU.nrl_geoA,top,HIGHMEM_LO;fold top in eqtop,range,stack |- *.
    assert (aligned:top mod 16=0) by (unfold top;unfold SAU_DS_FRAME in *;Z.div_mod_to_equations;lia).
    repeat split;lia. }
  assert (entryfp:GzRdOpsNrLeafPfAU.nrl_fpA R depth top).
  { split;[exact image|]. eapply rng_sub;[exact stackfp|pose proof (proj1 geo);lia|lia]. }
  exists la,lib,er. split;[exact opened|]. split;[exact hand|]. rewrite topw.
  repeat first [assumption|apply unsigned_lit;lia|lia|split].
Qed.

Theorem inputs {rc:runConstT} F FB R d s m c sv idx e g p depth :
  let top:=ac_s1 F in let sp:=wz top in
  0<depth<=ARM_STACK_A-SAU_DS_FRAME ->
  actx_okA F -> ac_sp F=top+SAU_DS_FRAME -> B.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists l md,dframeA F FB l md sv m) -> dfkA FB m ->
  dinv d -> SA_A43_proof.hslot43 d c idx e p -> h_p e=Some (DslZlibS.ZO_gz g) ->
  GzipBufferedGets.accepted g ->
  exists old,
    bv_unsigned (wz p)=p /\ AddrAUS.img_hi<=p /\ gz_blkA m p /\ gz_fpA R p /\ shbase_ok psegsAUS m /\
    GzRdOpsNrLeafPfAU.nrl_geoA depth (bv_unsigned sp) (ac_lo F) /\ GzRdOpsNrLeafPfAU.nrl_fpA R depth (bv_unsigned sp) /\
    p+248<=bv_unsigned sp-depth /\ mem_inv psegsAUS m /\ stk psegsAUS m (ac_lo F) (bv_unsigned sp) /\
    rw_cells psegsAUS m (p+24) [C4 (wz GZ_READ)] /\ rw_cells psegsAUS m (p+120) [C4 (wz (gz_err g))] /\
    rw_cells psegsAUS m p [C4 (wz (gz_have g))] /\ rw_cells psegsAUS m (p+76) [C4 (wz 0)] /\
    rw_cells psegsAUS m (p+112) [C8 (wz 0)] /\ -2^31<=gz_err g<2^31 /\ 0<=gz_have g<2^31 /\
    (gz_err g=0 \/ gz_err g=(-5) \/ 0<gz_have g) /\ rw_cells psegsAUS m io [C1 old] /\
    u8ro psegsAUS m (shadow_of io) [Z_to_bv 8 0] /\ rng R (shadow_of io) 1 /\ bv_unsigned sp=top.
Proof.
  intros top sp depth_range ok eqtop fb slen fp mc frame fake inv source payload (mode & again & skip & accept).
  destruct (geometry F FB R d s m c sv idx e g p depth depth_range ok eqtop fb slen fp mc frame fake inv source payload)
    as (la & lib & er & opened & hand & ptr & above & block & hfp & base & geo & entryfp & apart & valid & stack & topw).
  pose proof hand as [(represented & rights & _) own].
  pose proof represented as (pa & ma & ia & oa & nx & stream & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    _ & cells & _).
  pose proof (GzipReadFieldsAU.status_fields _ _ _ _ represented) as (ranges & _ & mdcell & error & ag & empty).
  rewrite mode in mdcell. rewrite again in ag.
  assert (sk:rw_cells psegsAUS m (p+112) [C8 (wz 0)]).
  { rewrite <-skip. unfold GzStateP.gz_cells,GzStateP.c4,GzStateP.c8 in cells.
    rdk_split_groups cells [22;1;9]%nat. assumption. }
  pose proof (GzipReadFieldsAU.have_range g (proj1 (rights mode))) as h32.
  pose proof ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & e32 & _).
  assert (sbuf:sbufs_cellsA m) by (unfold M.MemInvAo in opened;tauto).
  destruct sbuf as ((old & bytes) & _). destruct (first_byte _ _ bytes) as (b & dest).
  assert (global:glob_shzSAU m) by (unfold M.MemInvAo in opened;tauto).
  destruct (first_shadow F R m fp global) as (shadow & sfp).
  exists b. repeat first [assumption|split].
Qed.
