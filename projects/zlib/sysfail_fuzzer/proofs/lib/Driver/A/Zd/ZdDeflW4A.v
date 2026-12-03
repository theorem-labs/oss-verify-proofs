(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ZtRepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require ZSLayout DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader DeflateGz RefDeflatePost DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflSlow6_1_free DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr SymEx2Tac.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

 



Definition zmsg_mapA (cur ma c : Z) : Z :=
  if c =? MSG_ERR Z_STREAM_ERROR then DeflApiF6a.ZMSG_SE_A
  else if c =? MSG_ERR Z_BUF_ERROR then DeflApiF6a.ZMSG_BE_A
  else if c =? cur then ma else 0.

Definition zp_ofB (inp outp resv za zf cur ma : Z) : ZSLayout.zs_ptrs :=
  ZSLayout.ZSP inp outp za zf 0 resv (zmsg_mapA cur ma).

 
Lemma zmsg_defA_se : ZdRepA.zmsg_defA (MSG_ERR Z_STREAM_ERROR) DeflApiF6a.ZMSG_SE_A.
Proof.
  right. exists Z_STREAM_ERROR. split; [reflexivity|]. split; [unfold Z_STREAM_ERROR; lia|].
  destruct (DeflApiF6a.zmsg_cellsA (fun _ => None) ltac:(intros i _; reflexivity)) as (_ & C & _).
  replace (AddrAS.d_z_errmsg + 8 * (2 - Z_STREAM_ERROR)) with (AddrAS.d_z_errmsg + 32)
    by (unfold Z_STREAM_ERROR; lia).
  exact C.
Qed.

Lemma zmsg_defA_be : ZdRepA.zmsg_defA (MSG_ERR Z_BUF_ERROR) DeflApiF6a.ZMSG_BE_A.
Proof.
  right. exists Z_BUF_ERROR. split; [reflexivity|]. split; [unfold Z_BUF_ERROR; lia|].
  destruct (DeflApiF6a.zmsg_cellsA (fun _ => None) ltac:(intros i _; reflexivity)) as (_ & _ & C).
  replace (AddrAS.d_z_errmsg + 8 * (2 - Z_BUF_ERROR)) with (AddrAS.d_z_errmsg + 56)
    by (unfold Z_BUF_ERROR; lia).
  exact C.
Qed.

 
Lemma zmsg_defA_bytes : forall c a b, ZdRepA.zmsg_defA c a -> ZdRepA.zmsg_defA c b ->
  Z_to_le_bytes 8 a = Z_to_le_bytes 8 b.
Proof.
  intros c a b [(E & A0)|(e & E & R & A)] [(E' & B0)|(e' & E' & R' & B)].
  - subst a b. reflexivity.
  - exfalso. rewrite E in E'. unfold MSG_NULL, MSG_ERR in E'.
    destruct ((e' <? -6) || (2 <? e')) eqn:X; [discriminate E'|].
    apply orb_false_iff in X as [X1 X2]. apply Z.ltb_ge in X1, X2. lia.
  - exfalso. rewrite E' in E. unfold MSG_NULL, MSG_ERR in E.
    destruct ((e <? -6) || (2 <? e)) eqn:X; [discriminate E|].
    apply orb_false_iff in X as [X1 X2]. apply Z.ltb_ge in X1, X2. lia.
  - rewrite E in E'. unfold MSG_ERR in E'.
    destruct ((e <? -6) || (2 <? e)) eqn:X; [apply orb_true_iff in X as [X|X]; apply Z.ltb_lt in X; lia|].
    destruct ((e' <? -6) || (2 <? e')) eqn:X'; [apply orb_true_iff in X' as [X'|X']; apply Z.ltb_lt in X'; lia|].
    assert (e = e') by lia. subst e'.
    unfold MemRel.cell in A, B. rewrite A in B. congruence.
Qed.

 
Lemma zmsg_map_bytes : forall cur ma, ZdRepA.zmsg_defA cur ma -> Z_to_le_bytes 8 (zmsg_mapA cur ma cur) = Z_to_le_bytes 8 ma.
Proof.
  intros cur ma D. unfold zmsg_mapA.
  destruct (Z.eqb_spec cur (MSG_ERR Z_STREAM_ERROR)) as [E|E];
    [subst cur; exact (zmsg_defA_bytes _ _ _ zmsg_defA_se D)|].
  destruct (Z.eqb_spec cur (MSG_ERR Z_BUF_ERROR)) as [E'|E'];
    [subst cur; exact (zmsg_defA_bytes _ _ _ zmsg_defA_be D)|].
  rewrite Z.eqb_refl. reflexivity.
Qed.

 
Lemma zmsg_map_def : forall cur ma c, ZdRepA.zmsg_defA cur ma ->
  c = cur \/ c = MSG_ERR Z_STREAM_ERROR \/ c = MSG_ERR Z_BUF_ERROR -> ZdRepA.zmsg_defA c (zmsg_mapA cur ma c).
Proof.
  intros cur ma c D H. unfold zmsg_mapA.
  destruct (Z.eqb_spec c (MSG_ERR Z_STREAM_ERROR)) as [E|E]; [subst c; exact zmsg_defA_se|].
  destruct (Z.eqb_spec c (MSG_ERR Z_BUF_ERROR)) as [E'|E']; [subst c; exact zmsg_defA_be|].
  destruct H as [H|[H|H]]; [| exfalso; exact (E H) | exfalso; exact (E' H)].
  subst c. rewrite Z.eqb_refl. exact D.
Qed.

Lemma zsl_scalars_AB : forall segs (m : mem) pv inp outp resv za zf ma S st,
  Z_to_le_bytes 8 (zmsg_mapA (cs_msg st) ma (cs_msg st)) = Z_to_le_bytes 8 ma ->
  ZSLayout.zsl_scalars segs m pv (ZdDeflRepA.zp_ofA inp outp resv za zf ma) S st ->
  ZSLayout.zsl_scalars segs m pv (zp_ofB inp outp resv za zf (cs_msg st) ma) S st.
Proof.
  intros segs m pv inp outp resv za zf ma S st EB H.
  unfold ZSLayout.zsl_scalars, ZSLayout.zsl_vals, ZSLayout.zsl_layout, zp_ofB, ZdDeflRepA.zp_ofA in *.
  cbn [ZSLayout.zp_in ZSLayout.zp_out ZSLayout.zp_msg ZSLayout.zp_zalloc ZSLayout.zp_zfree ZSLayout.zp_opaque
       ZSLayout.zp_reserved MemRel.fields] in *.
  destruct H as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & R).
  split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|]. split; [exact C5|].
  split; [exact C6|]. split; [unfold MemRel.cell in *; rewrite EB; exact C7| exact R].
Qed.

Lemma zsl_scalars_BA : forall segs (m : mem) pv inp outp resv za zf cur ma S st,
  ZSLayout.zsl_scalars segs m pv (zp_ofB inp outp resv za zf cur ma) S st ->
  ZSLayout.zsl_scalars segs m pv (ZdDeflRepA.zp_ofA inp outp resv za zf (zmsg_mapA cur ma (cs_msg st))) S st.
Proof.
  intros segs m pv inp outp resv za zf cur ma S st H.
  unfold ZSLayout.zsl_scalars, ZSLayout.zsl_vals, zp_ofB, ZdDeflRepA.zp_ofA in *.
  cbn [ZSLayout.zp_in ZSLayout.zp_out ZSLayout.zp_msg ZSLayout.zp_zalloc ZSLayout.zp_zfree ZSLayout.zp_opaque
       ZSLayout.zp_reserved] in *.
  exact H.
Qed.

Lemma zsl_input_AB : forall segs (m : mem) inp outp resv za zf ma cur ma' st,
  ZSLayout.zsl_input segs m (ZdDeflRepA.zp_ofA inp outp resv za zf ma) st ->
  ZSLayout.zsl_input segs m (zp_ofB inp outp resv za zf cur ma') st.
Proof. intros segs m inp outp resv za zf ma cur ma' st H. exact H. Qed.

 



Definition dfactsA (SAFEG : GzHeader.gz_header -> deflate_state -> Z -> Prop) (gzh : GzHeader.gz_header)
    (ds ds' : deflate_state) (zc : ZCall) (flush : Z) : Prop :=
  SAFEG gzh (set_strm ds' (cstrm_of_call zc)) flush
  /\ DeflSlow6_1_free.DWF (set_strm ds' (cstrm_of_call zc))
  /\ (ds_status ds' <> EXTRA_STATE /\ ds_status ds' <> NAME_STATE /\ ds_status ds' <> COMMENT_STATE
      /\ ds_status ds' <> HCRC_STATE)
  /\ snd (Deflate.deflate_m ds zc flush) = snd (Deflate.deflate_m ds' zc flush)
  /\ ZdDeqU.DEQs (fst (Deflate.deflate_m ds zc flush)) (fst (Deflate.deflate_m ds' zc flush))
  /\ RefDeflatePost.zpost_ok zc (ds_strm (fst (Deflate.deflate_core (set_strm ds' (cstrm_of_call zc)) flush)))
                                (snd (Deflate.deflate_core (set_strm ds' (cstrm_of_call zc)) flush))
  /\ ZdRepA.dsk_rangesA (fst (Deflate.deflate_core (set_strm ds' (cstrm_of_call zc)) flush))
  /\ (forall i, 0 <= i < ds_high_water (fst (Deflate.deflate_m ds zc flush)) ->
        0 <= arr_get (ds_window (fst (Deflate.deflate_m ds zc flush))) i < 256)
  /\ (forall i, ds_pending_out (fst (Deflate.deflate_m ds zc flush)) <= i <
                ds_pending_out (fst (Deflate.deflate_m ds zc flush)) + ds_pending (fst (Deflate.deflate_m ds zc flush)) ->
        0 <= arr_get (ds_pending_buf (fst (Deflate.deflate_m ds zc flush))) i < 256)
  /\ (forall i, ds_lit_bufsize (fst (Deflate.deflate_m ds zc flush)) <= i <
                ds_lit_bufsize (fst (Deflate.deflate_m ds zc flush)) + ds_sym_next (fst (Deflate.deflate_m ds zc flush)) ->
        0 <= arr_get (ds_pending_buf (fst (Deflate.deflate_m ds zc flush))) i < 256)
  /\ ZdDeflRepA.dinv_mA (fst (Deflate.deflate_core (set_strm ds' (cstrm_of_call zc)) flush))
  /\ ZdRepA.dsk_ranges4A (fst (Deflate.deflate_m ds zc flush))
  /\ ZdRepA.dsk_legalA (fst (Deflate.deflate_m ds zc flush))
  /\ ZdRepA.dsk_symA (fst (Deflate.deflate_m ds zc flush)).



Definition dfactsGA (SAFEG : GzHeader.gz_header -> deflate_state -> Z -> Prop) (gzh : GzHeader.gz_header) (gh : Z)
    (ds ds' : deflate_state) (zc : ZCall) (flush : Z) : Prop :=
  SAFEG gzh (set_strm (set_gzhead ds' gh) (cstrm_of_call zc)) flush
  /\ DeflSlow6_1_free.DWF (set_strm (set_gzhead ds' gh) (cstrm_of_call zc))
  /\ snd (DeflateGz.deflate_gm gzh ds zc flush) = snd (DeflateGz.deflate_gm gzh ds' zc flush)
  /\ ZdDeqU.DEQs (fst (DeflateGz.deflate_gm gzh ds zc flush)) (fst (DeflateGz.deflate_gm gzh ds' zc flush))
  /\ RefDeflatePost.zpost_ok zc (ds_strm (fst (DeflateGz.deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush)))
                                (snd (DeflateGz.deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush))
  /\ ZdRepA.dsk_rangesA (fst (DeflateGz.deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush))
  /\ (forall i, 0 <= i < ds_high_water (fst (DeflateGz.deflate_gm gzh ds zc flush)) ->
        0 <= arr_get (ds_window (fst (DeflateGz.deflate_gm gzh ds zc flush))) i < 256)
  /\ (forall i, ds_pending_out (fst (DeflateGz.deflate_gm gzh ds zc flush)) <= i <
                ds_pending_out (fst (DeflateGz.deflate_gm gzh ds zc flush))
                + ds_pending (fst (DeflateGz.deflate_gm gzh ds zc flush)) ->
        0 <= arr_get (ds_pending_buf (fst (DeflateGz.deflate_gm gzh ds zc flush))) i < 256)
  /\ (forall i, ds_lit_bufsize (fst (DeflateGz.deflate_gm gzh ds zc flush)) <= i <
                ds_lit_bufsize (fst (DeflateGz.deflate_gm gzh ds zc flush))
                + ds_sym_next (fst (DeflateGz.deflate_gm gzh ds zc flush)) ->
        0 <= arr_get (ds_pending_buf (fst (DeflateGz.deflate_gm gzh ds zc flush))) i < 256)
  /\ ZdDeflRepA.dinv_mA (fst (DeflateGz.deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush))
  /\ ZdRepA.dsk_ranges4A (fst (DeflateGz.deflate_gm gzh ds zc flush))
  /\ ZdRepA.dsk_legalA (fst (DeflateGz.deflate_gm gzh ds zc flush))
  /\ ZdRepA.dsk_symA (fst (DeflateGz.deflate_gm gzh ds zc flush))
   
  /\ DeflateHdrpDef.HDRP gzh (fst (DeflateGz.deflate_gm gzh ds zc flush)).

 
Definition blk_rngsA (BL : N -> option ablk3) (ds : deflate_state) : list (Z * Z) :=
  flat_map (fun b => match BL b with Some blk => [(snd (fst blk), snd blk)] | None => [] end) (LibRepA.def_blksA ds).

Lemma strm_rngsA_blk : forall BL pv ds, ZcDeflStmtA.strm_rngsA BL pv ds = (pv, 112) :: blk_rngsA BL ds.
Proof. reflexivity. Qed.

 
Section HkA1.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).

  Definition deflate_hkA1 (hk : ZRepA.hook_kindA) : Prop :=
    forall (L : alayout) (RNG : footprint) (st : AsanCtrl.astate) (LBk : list ablock) (m : mem)
           (BL : N -> option ablk3) (HA : Z -> option Z) (FR : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv flush inp outp out_cap : Z) (inb : list Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk) m BL HA pv z ds -> ds_gzhead ds = 0 ->
      (forall b blk, In b (LibRepA.def_blksA ds) -> BL b = Some blk ->
         In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock blk) LBk) ->
      (exists b, In b LBk /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= pv
                 /\ pv + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b) ->
      AHEAPa L RNG st LBk m ->
      

      (forall b, In b LBk -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b)
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                                + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b)) ->
      AFake_iface.afake_rng L RNG ->
      amem_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L) AFake_iface.FAKESZ ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L mod 8 = 0 ->
      Mem.mem_inv psegsAS m -> RtCellsA.rt_cellsA m ->
      stk psegsAS m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo + ZcDeflStmtA.DEFL_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegsAS m (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A ->
      ShadowWrA.stk_shw psegsAS m (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> Ck6aStmt.ck_tabs_shz0 m ->
      AddrAS.img_hi <= pv -> pv + 112 <= lo ->
      Forall (fun r => fst r + snd r <= lo \/ bv_unsigned sp <= fst r) (ZcDeflStmtA.strm_rngsA BL pv ds) ->
      ZdDeflRepA.zs_cursorsA m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsAS m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 ->
      rw_cells psegsAS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < inp -> 0 < outp ->
      AddrAS.img_hi <= inp - 1 -> AddrAS.img_hi <= outp - 1 ->
      inp + zlength inb <= 2^47 -> outp + out_cap <= 2^47 ->
      (bv_unsigned sp <= inp - 1 \/ inp + zlength inb <= lo) -> (bv_unsigned sp <= outp - 1 \/ outp + out_cap <= lo) ->
      (forall a, inp - 1 <= a < inp + zlength inb -> ~ in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a) ->
      (forall a, outp - 1 <= a < outp + out_cap ->
         ~ in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a /\ ~ (inp - 1 <= a < inp + zlength inb)) ->
      (forall a, inp - 1 <= a < inp + zlength inb -> ~ in_franges (FrameA.fake_out L) a) ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ in_franges (FrameA.fake_out L) a) ->
      (0 < zlength inb -> ZdStmtA.slice_okA RNG m inp (zlength inb)) -> (0 < out_cap -> ZdStmtA.slice_okA RNG m outp out_cap) ->
       
      DeflKitA6a.rwin m inp (zlength inb) -> DeflKitA6a.rwin m outp out_cap ->
      CalleeF6a.win_shad_rng RNG inp (zlength inb) -> CalleeF6a.win_shad_rng RNG outp out_cap ->
      

      rng RNG inp (zlength inb) -> rng RNG outp out_cap ->
       
      ZdStmtA.slice_okA RNG m pv 112 ->
       
      (out_cap = 0 \/ exists b, In b LBk /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= outp
                               /\ outp + out_cap <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                                                    + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b) ->
      

      Forall (fun r => fst r + snd r <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L
                       \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + AFake_iface.FAKESZ <= fst r)
             (blk_rngsA BL ds) ->
      DeflBlkApiF6a.fake_okA L LBk (pv, 112) ->
      rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
      rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
       
      Z_NO_FLUSH <= flush <= Z_BLOCK -> ZArmsD.dslp_window_bad ds = false ->
      evtF psegsAS RNG
        (fun ms' => let '(ds', zr) := Deflate.deflate_m ds (mkZCall inb out_cap z) flush in
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (junk' : list byte),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (zr_rc zr)) a1 a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsAS)
             /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
             /\ agree_out (ZcDeflStmtA.strm_rngsA BL pv ds
                             ++ [(outp, out_cap); (bv_unsigned sp - ZcDeflStmtA.DEFL_STACK_A, ZcDeflStmtA.DEFL_STACK_A)]
                           ++ FrameA.fake_out L) m m'
             /\ FrameA.fk_keep_out (ZcDeflStmtA.strm_rngsA BL pv ds ++ [(outp, out_cap)]) LBk m m'
             /\ (forall x : word, m x <> None -> m' x <> None)
             /\ Mem.mem_inv psegsAS m' /\ RtCellsA.rt_cellsA m' /\ stk psegsAS m' lo (bv_unsigned sp)
             /\ stk_shz0 psegsAS m' (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A /\ AHEAPa L RNG st LBk m'
             /\ TreesApiF6a.trees_tab_shz m' /\ DeflPremA.dcfg_okA m' /\ Ck6aStmt.ck_tabs_shz0 m'
             /\ ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk) m' BL HA pv (zr_strm zr) ds'
             /\ ds_gzhead ds' = 0
             /\ ZdDeflRepA.zs_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                  (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
             /\ rw_cells psegsAS m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                         CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']
             /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
             /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz AddrAS.f_deflate) fc None m (seg_rom psegsAS)).

  

  Definition deflate_hkGA (hk : ZRepA.hook_kindA) : Prop :=
    forall (L : alayout) (RNG : footprint) (st : AsanCtrl.astate) (LBk : list ablock) (m : mem)
           (BL : N -> option ablk3) (HA : Z -> option Z) (t : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (LA : list ablk3) (gzh : GzHeader.gz_header)
           (FR : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv flush inp outp out_cap : Z) (inb : list Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk) m BL HA pv z ds ->
       
      gzh = hd_lookup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t) (ds_gzhead ds) -> ZtRepSA.trepA m t LA HA ->
      (forall m' : mem, munch (ZdStmtA.strm_ivlsA BL pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
         wmono psegsAS m m' -> ZtRepSA.trepA m' t LA HA) ->
      DeflateHdrpDef.HDRP gzh ds ->
      (ds_gzhead ds <> 0 ->
         In (ds_gzhead ds) (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t))
         /\ (forall l, GzHeader.gzh_name gzh = Some l -> In 0 l) /\ (forall l, GzHeader.gzh_comment gzh = Some l -> In 0 l)
         /\ (forall l, GzHeader.gzh_extra gzh = Some l -> Z.land (GzHeader.gzh_extra_len gzh) 65535 <= zlength l)) ->
      (forall blk, In blk LA -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
      (forall blk, In blk LA -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock blk) LBk) ->
      Forall (fun blk => snd (fst blk) + snd blk <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L
                         \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + AFake_iface.FAKESZ <= snd (fst blk))
             LA ->
       
      (forall b blk, In b (LibRepA.def_blksA ds) -> BL b = Some blk ->
         In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.to_ablock blk) LBk) ->
      (exists b, In b LBk /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= pv
                 /\ pv + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b) ->
      AHEAPa L RNG st LBk m ->
      

      (forall b, In b LBk -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b)
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                                + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b)) ->
      AFake_iface.afake_rng L RNG ->
      amem_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L) AFake_iface.FAKESZ ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L mod 8 = 0 ->
      Mem.mem_inv psegsAS m -> RtCellsA.rt_cellsA m ->
      stk psegsAS m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo + ZcDeflStmtA.DEFL_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegsAS m (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A ->
      ShadowWrA.stk_shw psegsAS m (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> Ck6aStmt.ck_tabs_shz0 m ->
      AddrAS.img_hi <= pv -> pv + 112 <= lo ->
      Forall (fun r => fst r + snd r <= lo \/ bv_unsigned sp <= fst r) (ZcDeflStmtA.strm_rngsA BL pv ds) ->
       
      ZdDeflRepA.zs_cursorsA m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsAS m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 ->
      rw_cells psegsAS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 <= inp -> 0 < outp ->
      AddrAS.img_hi <= outp -> inp + zlength inb <= 2^47 -> outp + out_cap <= 2^47 ->
      (bv_unsigned sp <= inp - 1 \/ inp + zlength inb <= lo) -> (bv_unsigned sp <= outp - 1 \/ outp + out_cap <= lo) ->
      (forall a, outp - 1 <= a < outp + out_cap ->
         ~ in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a /\ ~ (inp - 1 <= a < inp + zlength inb)) ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ in_franges (FrameA.fake_out L) a) ->
      (0 < zlength inb -> ZdStmtA.slice_okA RNG m inp (zlength inb)) -> (0 < out_cap -> ZdStmtA.slice_okA RNG m outp out_cap) ->
      DeflKitA6a.rwin m outp out_cap -> CalleeF6a.win_shad_rng RNG outp out_cap -> rng RNG outp out_cap ->
       
      (inp = 0 /\ zlength inb = 0)
      \/ (0 < inp /\ AddrAS.img_hi <= inp - 1
          /\ (forall a, inp - 1 <= a < inp + zlength inb -> ~ in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a)
          /\ (forall a, inp - 1 <= a < inp + zlength inb -> ~ in_franges (FrameA.fake_out L) a)
          /\ DeflKitA6a.rwin m inp (zlength inb) /\ CalleeF6a.win_shad_rng RNG inp (zlength inb)
          /\ rng RNG inp (zlength inb)) ->
      ZdStmtA.slice_okA RNG m pv 112 ->
      (out_cap = 0 \/ exists b, In b LBk /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= outp
                               /\ outp + out_cap <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                                                    + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b) ->
      Forall (fun r => fst r + snd r <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L
                       \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_fake L + AFake_iface.FAKESZ <= fst r)
             (blk_rngsA BL ds) ->
      DeflBlkApiF6a.fake_okA L LBk (pv, 112) ->
      rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
      rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
       
      Z_NO_FLUSH <= flush <= Z_TREES -> ZArmsD.dslp_deflate_bad gzh ds (zlength inb) out_cap flush = false ->
      evtF psegsAS RNG
        (fun ms' => let '(ds', zr) := DeflateGz.deflate_gm gzh ds (mkZCall inb out_cap z) flush in
            
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32)
                  (m' : mem) (junk' : list byte),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (zr_rc zr)) a1 a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc' None m' (seg_rom psegsAS)
             /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
             /\ agree_out (ZcDeflStmtA.strm_rngsA BL pv ds
                             ++ [(outp, out_cap); (bv_unsigned sp - ZcDeflStmtA.DEFL_STACK_A, ZcDeflStmtA.DEFL_STACK_A)]
                           ++ FrameA.fake_out L) m m'
             /\ FrameA.fk_keep_out (ZcDeflStmtA.strm_rngsA BL pv ds ++ [(outp, out_cap)]) LBk m m'
             /\ (forall x : word, m x <> None -> m' x <> None)
             /\ Mem.mem_inv psegsAS m' /\ RtCellsA.rt_cellsA m' /\ stk psegsAS m' lo (bv_unsigned sp)
             /\ stk_shz0 psegsAS m' (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A /\ AHEAPa L RNG st LBk m'
             /\ TreesApiF6a.trees_tab_shz m' /\ DeflPremA.dcfg_okA m' /\ Ck6aStmt.ck_tabs_shz0 m'
             /\ ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk) m' BL HA pv (zr_strm zr) ds'
             /\ ds_gzhead ds' = ds_gzhead ds
              
             /\ DeflateHdrpDef.HDRP gzh ds'
             /\ ZdDeflRepA.zs_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                  (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
             /\ rw_cells psegsAS m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                         CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']
             /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
             /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz AddrAS.f_deflate) fc None m (seg_rom psegsAS)).
End HkA1.
