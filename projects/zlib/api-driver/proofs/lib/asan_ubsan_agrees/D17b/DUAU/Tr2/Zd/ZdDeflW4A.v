(*                      (                         ;                    start,        order,            ed.2 MINE): the AU edition of
   the 11-15 Both D17b/Both/DUA/Zd/ZdDeflW4A.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ).
   The route holds because the AU r2 deflate, deflate_stored, deflate_fast and deflate_slow are EQUAL up to addresses
   to the 11-15 Both asan-ubsan build's (14740 / 5228 / 6020 / 7300 bytes, the same instruction counts; their 14
   differing instructions are low halves of PC-relative pairs that name the same symbol + offset on both: the shadow
   .got slot, z_errmsg's .got slot, configuration_table, _length_code, _dist_code, and one .rodata constant whose
   loaded value is equal), and the data they read is equal (_length_code / _dist_code byte-equal;
   configuration_table / z_errmsg: every pointer word names the same symbol + offset).
   Retarget: no image literal (retarget_r5 made no change). Statements and proofs as the 11-15 text; two comment
   words reworded to "allows" (the brief's word check). *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zd/ZdDeflW4A.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a contract text's twin, NOT built, NOT a delivery
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*              (W4, ASan deflate() at the stream,           ;          ): what W4's proof of DUA/Zc/ZcDeflStmtA's
   deflate_hkA works against (                      /           ):
   - [zp_ofB]: the run's pointer record, ZdDeflRepA.zp_ofA with a message map that also names z_errmsg's two error
     entries (deflate_run6agF's ZMSG_SE_A / ZMSG_BE_A premises); zp_ofA itself is cited by ZdSetDictA1 / A2 / BrA;
   - the run is D6A/DeflApiF6a.deflate_run6agF r4 (G1 laid: fk_keep_out over ZRFo ends its post);
   - [dfactsA]: the per-call model facts at the twin, ZdDeflTopU.dfacts at gzhead 0 over Deflate.deflate_m;
   - [deflate_hkA1]: deflate_hkA r1 DRAFT, r0 plus F1 (flush <= Z_BLOCK), F3 (the output in a live block), F4 (the stream
     apart from the fake region), F5 (the z_stream's slice) and F6 (                  the buffers' rwin windows and
     their shadow footprint at any length; r0's guarded slices kept) and F7 (the buffers' rng at any length, DKF).
                F1 / F3 / F5 FIT. F4 is in unit-d's r5 narrow form (DeflBlkApiF6a.fake_okA on the z_stream's row:
     compress2's stream lives in its own fake frame; the blocks stay apart from the fake region).
   - [dfactsGA] / [deflate_hkGA] (         ; A =        's ZdParamsStmtA r2, B = unit-d's        guard on the kit's
     input rows): the HEADER FORM, deflate_hkA r1 at any gzhead over DeflateGz.deflate_gm, the header record read
     through the table's representation (ZtRepA.trepA), the input NULL and empty or a buffer with r1's facts, the guard
     dslp_deflate_bad (r1: dslp_window_bad), the output above the image. deflateParams' inner deflate(strm, Z_BLOCK)
     calls it.
   Definitions only. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require ZSLayout DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require GzHeader DeflateGz RefDeflatePost DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_1_free DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require NoteKitA.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** * The run's pointer record *)

(** the two entries deflate()'s front stores, then the message word the stream holds ([ma], for its current code
    [cur]) *)
Definition zmsg_mapA (cur ma c : Z) : Z :=
  if c =? MSG_ERR Z_STREAM_ERROR then DeflApiF6a.ZMSG_SE_A
  else if c =? MSG_ERR Z_BUF_ERROR then DeflApiF6a.ZMSG_BE_A
  else if c =? cur then ma else 0.

Definition zp_ofB (inp outp resv za zf cur ma : Z) : ZSLayout.zs_ptrs :=
  ZSLayout.ZSP inp outp za zf 0 resv (zmsg_mapA cur ma).

(** z_errmsg's two error entries, as zmsg_defA reads them *)
Lemma zmsg_defA_se : ZdRepA.zmsg_defA (MSG_ERR Z_STREAM_ERROR) DeflApiF6a.ZMSG_SE_A.
Proof.
  right. exists Z_STREAM_ERROR. split; [reflexivity|]. split; [unfold Z_STREAM_ERROR; lia|].
  destruct (DeflApiF6a.zmsg_cellsA (fun _ => None) ltac:(intros i _; reflexivity)) as (_ & C & _).
  replace (AddrAU.d_z_errmsg + 8 * (2 - Z_STREAM_ERROR)) with (AddrAU.d_z_errmsg + 32)
    by (unfold Z_STREAM_ERROR; lia).
  exact C.
Qed.

Lemma zmsg_defA_be : ZdRepA.zmsg_defA (MSG_ERR Z_BUF_ERROR) DeflApiF6a.ZMSG_BE_A.
Proof.
  right. exists Z_BUF_ERROR. split; [reflexivity|]. split; [unfold Z_BUF_ERROR; lia|].
  destruct (DeflApiF6a.zmsg_cellsA (fun _ => None) ltac:(intros i _; reflexivity)) as (_ & _ & C).
  replace (AddrAU.d_z_errmsg + 8 * (2 - Z_BUF_ERROR)) with (AddrAU.d_z_errmsg + 56)
    by (unfold Z_BUF_ERROR; lia).
  exact C.
Qed.

(** two message words zmsg_defA allows for one code have the same bytes *)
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
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in A, B. rewrite A in B. congruence.
Qed.

(** the map at the stream's own code has the bytes of the stream's word *)
Lemma zmsg_map_bytes : forall cur ma, ZdRepA.zmsg_defA cur ma -> Z_to_le_bytes 8 (zmsg_mapA cur ma cur) = Z_to_le_bytes 8 ma.
Proof.
  intros cur ma D. unfold zmsg_mapA.
  destruct (Z.eqb_spec cur (MSG_ERR Z_STREAM_ERROR)) as [E|E];
    [subst cur; exact (zmsg_defA_bytes _ _ _ zmsg_defA_se D)|].
  destruct (Z.eqb_spec cur (MSG_ERR Z_BUF_ERROR)) as [E'|E'];
    [subst cur; exact (zmsg_defA_bytes _ _ _ zmsg_defA_be D)|].
  rewrite Z.eqb_refl. reflexivity.
Qed.

(** the map at a code deflate() may leave (msk_deflate_core) is a word zmsg_defA allows *)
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
  split; [exact C6|]. split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in *; rewrite EB; exact C7| exact R].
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

(** * G1 is laid: D6A/DeflApiF6a r4's deflate_run6agF ends its post with FrameA.fk_keep_out over ZRFo (unit-d g1-r1) *)

(** * The per-call model facts at the twin [ds'] (ZdDeflTopU.dfacts at gzhead 0, over Deflate.deflate_m): the run
    state's SAFEG and DWF, no header state pending, the twins across the call, the twin's result facts the post reads,
    and the model result's bytes where DREL relates the twin's (the result's twin is byte-normal, ZdNormW) *)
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

(** the header form's per-call model facts (U's ZdDeflCallGU.deflate_call_okg premises on the ASan representation):
    the run state (the twin [ds'] with the record's address [gh] in gzhead) has SAFEG and DWF; the twins across the
    call; the twin's result facts the post reads; the model result's bytes where DREL relates the twin's *)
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
  (* r2 (             ,           FIT       ): the result's header progress, as U's dfactsG_nosafe has it *)
  /\ DeflateHdrpDef.HDRP gzh (fst (DeflateGz.deflate_gm gzh ds zc flush)).

(** the stream's blocks' ranges: ZcDeflStmtA.strm_rngsA without the z_stream's row *)
Definition blk_rngsA (BL : N -> option ablk3) (ds : deflate_state) : list (Z * Z) :=
  flat_map (fun b => match BL b with Some blk => [(snd (fst blk), snd blk)] | None => [] end) (LibRepA.def_blksA ds).

Lemma strm_rngsA_blk : forall BL pv ds, ZcDeflStmtA.strm_rngsA BL pv ds = (pv, 112) :: blk_rngsA BL ds.
Proof. reflexivity. Qed.

(** * deflate_hkA r1 DRAFT *)
Section HkA1.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  Definition deflate_hkA1 (hk : ZRepA.hook_kindA) : Prop :=
    forall (L : alayout) (RNG : footprint) (st : AsanCtrl.astate) (LBk : list ablock) (m : mem)
           (BL : N -> option ablk3) (HA : Z -> option Z) (FR : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv flush inp outp out_cap : Z) (inb : list Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk) m BL HA pv z ds -> ds_gzhead ds = 0 ->
      (forall b blk, In b (LibRepA.def_blksA ds) -> BL b = Some blk ->
         In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LBk) ->
      (exists b, In b LBk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= pv
                 /\ pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) ->
      AHEAPa L RNG st LBk m ->
      (* r2 (unit-d's              lz_live's last conjunct; the arm has it, NoteKitA.lb_ablk): every live block in
         the client windows *)
      (forall b, In b LBk -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                                + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b)) ->
      AFake_iface.afake_rng L RNG ->
      amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) AFake_iface.FAKESZ ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L mod 8 = 0 ->
      Mem.mem_inv psegs m -> RtCellsA.rt_cellsA m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo + ZcDeflStmtA.DEFL_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegs m (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A ->
      ShadowWrA.stk_shw psegs m (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> Ck6aStmt.ck_tabs_shz0 m ->
      AddrAU.img_hi <= pv -> pv + 112 <= lo ->
      Forall (fun r => fst r + snd r <= lo \/ bv_unsigned sp <= fst r) (ZcDeflStmtA.strm_rngsA BL pv ds) ->
      ZdDeflRepA.zs_cursorsA m pv inp (zlength inb) outp out_cap ->
      bytes_at psegs m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < inp -> 0 < outp ->
      AddrAU.img_hi <= inp - 1 -> AddrAU.img_hi <= outp - 1 ->
      inp + zlength inb <= 2^47 -> outp + out_cap <= 2^47 ->
      (bv_unsigned sp <= inp - 1 \/ inp + zlength inb <= lo) -> (bv_unsigned sp <= outp - 1 \/ outp + out_cap <= lo) ->
      (forall a, inp - 1 <= a < inp + zlength inb -> ~ in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a) ->
      (forall a, outp - 1 <= a < outp + out_cap ->
         ~ in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a /\ ~ (inp - 1 <= a < inp + zlength inb)) ->
      (forall a, inp - 1 <= a < inp + zlength inb -> ~ in_franges (FrameA.fake_out L) a) ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ in_franges (FrameA.fake_out L) a) ->
      (0 < zlength inb -> ZdStmtA.slice_okA RNG m inp (zlength inb)) -> (0 < out_cap -> ZdStmtA.slice_okA RNG m outp out_cap) ->
      (* r1 F6 (                ): the buffers' runtime windows and their shadow footprint, at any length *)
      DeflKitA6a.rwin m inp (zlength inb) -> DeflKitA6a.rwin m outp out_cap ->
      CalleeF6a.win_shad_rng RNG inp (zlength inb) -> CalleeF6a.win_shad_rng RNG outp out_cap ->
      (* r1 F7: the buffers in the footprint at any length (DKF's rows for zp_in / zp_out; rng at length 0 still asks
         RNG at the pointer, which a caller has from the range of the block the pointer ends) *)
      rng RNG inp (zlength inb) -> rng RNG outp out_cap ->
      (* r1 F5: the z_stream's slice *)
      ZdStmtA.slice_okA RNG m pv 112 ->
      (* r1 F3: the output buffer inside a live block *)
      (out_cap = 0 \/ exists b, In b LBk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= outp
                               /\ outp + out_cap <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                                                    + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) ->
      (* r1 F4 (unit-d's r5 narrow form, DeflBlkApiF6a.fake_okA): the stream's blocks apart from the fake region; the
         z_stream itself apart from it or inside a live fake frame of LBk *)
      Forall (fun r => fst r + snd r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
                       \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + AFake_iface.FAKESZ <= fst r)
             (blk_rngsA BL ds) ->
      DeflBlkApiF6a.fake_okA L LBk (pv, 112) ->
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
      (* r1 F1: flush <= Z_BLOCK (r0: Z_TREES) *)
      Z_NO_FLUSH <= flush <= Z_BLOCK -> ZArmsD.dslp_window_bad ds = false ->
      evtF psegs RNG
        (fun ms' => let '(ds', zr) := Deflate.deflate_m ds (mkZCall inb out_cap z) flush in
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (junk' : list byte),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (zr_rc zr)) a1 a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
             /\ agree_out (ZcDeflStmtA.strm_rngsA BL pv ds
                             ++ [(outp, out_cap); (bv_unsigned sp - ZcDeflStmtA.DEFL_STACK_A, ZcDeflStmtA.DEFL_STACK_A)]
                           ++ FrameA.fake_out L) m m'
             /\ FrameA.fk_keep_out (ZcDeflStmtA.strm_rngsA BL pv ds ++ [(outp, out_cap)]) LBk m m'
             /\ (forall x : word, m x <> None -> m' x <> None)
             /\ Mem.mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ stk psegs m' lo (bv_unsigned sp)
             /\ stk_shz0 psegs m' (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A /\ AHEAPa L RNG st LBk m'
             /\ TreesApiF6a.trees_tab_shz m' /\ DeflPremA.dcfg_okA m' /\ Ck6aStmt.ck_tabs_shz0 m'
             /\ ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk) m' BL HA pv (zr_strm zr) ds'
             /\ ds_gzhead ds' = 0
             /\ ZdDeflRepA.zs_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                  (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
             /\ rw_cells psegs m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                         CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']
             /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
             /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz AddrAU.f_deflate) fc None m (seg_rom psegs)).

  (** * deflate_hkGA r0 DRAFT, the header form. What differs from deflate_hkA1:
      - any gzhead: the model is DeflateGz.deflate_gm over [gzh], the header the state points to; the record is read
        through the table's representation (trepA, its frame over what the call writes, as deflateParams_stmtA r2
        has it), its strings carry their NUL and its extra_len fits (ztinv's DEF_GZHEAD_NUL / _XLEN), the header
        progress lies inside it (HDRP), and the library arena's blocks LA are live, sliced and apart from the fake
        region (ZdParamsStmtA r2's rows, ZdGzxA.gzx_apartA_of's needs);
      - the input (B, unit-d       ): NULL and empty, or a buffer with r1's facts;
      - the guard dslp_deflate_bad (U's deflate_stmtU form; r1: dslp_window_bad); the output above the image;
      - the post keeps gzhead (r1: gzhead 0);
      - r2 (      's arm 10): flush up to Z_TREES, and the post has HDRP of the result. *)
  Definition deflate_hkGA (hk : ZRepA.hook_kindA) : Prop :=
    forall (L : alayout) (RNG : footprint) (st : AsanCtrl.astate) (LBk : list ablock) (m : mem)
           (BL : N -> option ablk3) (HA : Z -> option Z) (t : zt) (LA : list ablk3) (gzh : GzHeader.gz_header)
           (FR : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv flush inp outp out_cap : Z) (inb : list Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk) m BL HA pv z ds ->
      (* the header record *)
      gzh = hd_lookup (zt_heads t) (ds_gzhead ds) -> ZtRepA.trepA m t LA HA ->
      (forall m' : mem, munch (ZdStmtA.strm_ivlsA BL pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
         wmono psegs m m' -> ZtRepA.trepA m' t LA HA) ->
      DeflateHdrpDef.HDRP gzh ds ->
      (ds_gzhead ds <> 0 ->
         In (ds_gzhead ds) (map fst (zt_heads t))
         /\ (forall l, GzHeader.gzh_name gzh = Some l -> In 0 l) /\ (forall l, GzHeader.gzh_comment gzh = Some l -> In 0 l)
         /\ (forall l, GzHeader.gzh_extra gzh = Some l -> Z.land (GzHeader.gzh_extra_len gzh) 65535 <= zlength l)) ->
      (forall blk, In blk LA -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
      (forall blk, In blk LA -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LBk) ->
      Forall (fun blk => snd (fst blk) + snd blk <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
                         \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + AFake_iface.FAKESZ <= snd (fst blk))
             LA ->
      (* the stream, the heap, the stack: deflate_hkA1's *)
      (forall b blk, In b (LibRepA.def_blksA ds) -> BL b = Some blk ->
         In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LBk) ->
      (exists b, In b LBk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= pv
                 /\ pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) ->
      AHEAPa L RNG st LBk m ->
      (* r2 (unit-d's              lz_live's last conjunct; the arm has it, NoteKitA.lb_ablk): every live block in
         the client windows *)
      (forall b, In b LBk -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                                + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b)) ->
      AFake_iface.afake_rng L RNG ->
      amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) AFake_iface.FAKESZ ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L mod 8 = 0 ->
      Mem.mem_inv psegs m -> RtCellsA.rt_cellsA m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo + ZcDeflStmtA.DEFL_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegs m (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A ->
      ShadowWrA.stk_shw psegs m (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      TreesApiF6a.trees_tab_shz m -> DeflPremA.dcfg_okA m -> Ck6aStmt.ck_tabs_shz0 m ->
      AddrAU.img_hi <= pv -> pv + 112 <= lo ->
      Forall (fun r => fst r + snd r <= lo \/ bv_unsigned sp <= fst r) (ZcDeflStmtA.strm_rngsA BL pv ds) ->
      (* the cursors and the buffers *)
      ZdDeflRepA.zs_cursorsA m pv inp (zlength inb) outp out_cap ->
      bytes_at psegs m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 <= inp -> 0 < outp ->
      AddrAU.img_hi <= outp -> inp + zlength inb <= 2^47 -> outp + out_cap <= 2^47 ->
      (bv_unsigned sp <= inp - 1 \/ inp + zlength inb <= lo) -> (bv_unsigned sp <= outp - 1 \/ outp + out_cap <= lo) ->
      (forall a, outp - 1 <= a < outp + out_cap ->
         ~ in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a /\ ~ (inp - 1 <= a < inp + zlength inb)) ->
      (forall a, outp - 1 <= a < outp + out_cap -> ~ in_franges (FrameA.fake_out L) a) ->
      (0 < zlength inb -> ZdStmtA.slice_okA RNG m inp (zlength inb)) -> (0 < out_cap -> ZdStmtA.slice_okA RNG m outp out_cap) ->
      DeflKitA6a.rwin m outp out_cap -> CalleeF6a.win_shad_rng RNG outp out_cap -> rng RNG outp out_cap ->
      (* B: the input NULL and empty, or a buffer with r1's facts *)
      (inp = 0 /\ zlength inb = 0)
      \/ (0 < inp /\ AddrAU.img_hi <= inp - 1
          /\ (forall a, inp - 1 <= a < inp + zlength inb -> ~ in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a)
          /\ (forall a, inp - 1 <= a < inp + zlength inb -> ~ in_franges (FrameA.fake_out L) a)
          /\ DeflKitA6a.rwin m inp (zlength inb) /\ CalleeF6a.win_shad_rng RNG inp (zlength inb)
          /\ rng RNG inp (zlength inb)) ->
      ZdStmtA.slice_okA RNG m pv 112 ->
      (out_cap = 0 \/ exists b, In b LBk /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= outp
                               /\ outp + out_cap <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                                                    + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) ->
      Forall (fun r => fst r + snd r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
                       \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + AFake_iface.FAKESZ <= fst r)
             (blk_rngsA BL ds) ->
      DeflBlkApiF6a.fake_okA L LBk (pv, 112) ->
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
      (* r2 (      's arm 10): flush up to Z_TREES; flush 6 is deflate()'s Z_STREAM_ERROR return *)
      Z_NO_FLUSH <= flush <= Z_TREES -> ZArmsD.dslp_deflate_bad gzh ds (zlength inb) out_cap flush = false ->
      evtF psegs RNG
        (fun ms' => let '(ds', zr) := DeflateGz.deflate_gm gzh ds (mkZCall inb out_cap z) flush in
           (* r1 (deflateParams' zd_retA keeps F): FR kept, as deflate_hkGA_of's proof already chose it *)
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32)
                  (m' : mem) (junk' : list byte),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (zr_rc zr)) a1 a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
             /\ agree_out (ZcDeflStmtA.strm_rngsA BL pv ds
                             ++ [(outp, out_cap); (bv_unsigned sp - ZcDeflStmtA.DEFL_STACK_A, ZcDeflStmtA.DEFL_STACK_A)]
                           ++ FrameA.fake_out L) m m'
             /\ FrameA.fk_keep_out (ZcDeflStmtA.strm_rngsA BL pv ds ++ [(outp, out_cap)]) LBk m m'
             /\ (forall x : word, m x <> None -> m' x <> None)
             /\ Mem.mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ stk psegs m' lo (bv_unsigned sp)
             /\ stk_shz0 psegs m' (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A /\ AHEAPa L RNG st LBk m'
             /\ TreesApiF6a.trees_tab_shz m' /\ DeflPremA.dcfg_okA m' /\ Ck6aStmt.ck_tabs_shz0 m'
             /\ ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk) m' BL HA pv (zr_strm zr) ds'
             /\ ds_gzhead ds' = ds_gzhead ds
             (* r2 (             ,           FIT       ): the header progress of the result *)
             /\ DeflateHdrpDef.HDRP gzh ds'
             /\ ZdDeflRepA.zs_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                  (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
             /\ rw_cells psegs m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                         CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']
             /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
             /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz AddrAU.f_deflate) fc None m (seg_rom psegs)).
End HkA1.
