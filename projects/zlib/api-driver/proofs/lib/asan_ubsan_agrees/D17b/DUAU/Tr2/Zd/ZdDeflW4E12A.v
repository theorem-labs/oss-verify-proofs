(*            (shared C5               , rules                ):                                ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*          (               ),           ,             helper (                                  ; owner          ;
                          row Zd/ZdDeflW4 + star, the 7 W4 texts): the WRITER of this AU text. Both route, bundle
                            
   (          b06fdb61): port_r4 +             of the       11-15 Both source 83bb8a63529bea4f20d541bdb8b8de1e (guard 0), retarget_r5
   +              SPEED edition carried from the placed ASan r2 twin                                                                 (3-way merge over the
           template                                 , my copies of          's p1carry tools): carried: dsl_lfA's 60 field cases in four `do 15` sentences (was one do 60, 3.1 s u); hkGA_E12_of / hkA1_E12_of's literal-free shadow_of AddrAU.img_hi and the RIS range taken from the statement's RIMS by vm_compute (the port's 11-15 numerals failed on AU).
   Closed arity: 2 Section lemmas carry `Proof using <list>`, each list = the lemma's used Section variables in the Both port + its numeral fixes alone (Set Suggest Proof Using,            ), so the closed arity is the Both port's; a kernel compare against that reference (w4/chk/W4K.v: kc_ types + kb_ eq_refl bodies of every name) passes, and its negative control rejects the unpinned carry. Numeral decisions (decscan r17 0 after the carry): none.
   Statements: the Both port's (paths / names / AddrAU forms only). *)
(*                             (      ): over                                                                   4 border Require(s) re-pointed at the twin's D17b/ texts, 8 line(s) changed; nothing else differs *)
(*         both twin of                       (template md5         ); made by                        ; then edited by hand *)
(* reloc14 5337ba4b378ac07a33ed42b1403bdabd *)
(* pc-inflate (W4b part (c),          ,           ): deflate_hkGA's E1 / E2 classes. deflate() returns through
   ERR_RETURN before it reads last_flush: FINISH at a flush other than Z_FINISH (Z_STREAM_ERROR), or avail_out = 0
   (Z_BUF_ERROR), having written its frame and strm->msg (ZdDeflEarlyA.adz_e12A). The model returns the state with the
   call's stream and the message (gm_e12). The post is ZdDeflW4F6A's with the message: the twin across the three
   writes (ZdLiftKitA.srep_updA, the stream's new message cell zsrep_msgA, last_flush's cell rewritten with its own
   value dsl_lfA), the cursors and the output buffer transported, the tables' shadows and the heap kept. The statement
   is deflate_hkGA r2's text (ZdDeflW4F6A's) with `flush = Z_TREES` replaced by the class premise. NEW. *)
(* Modified by Theorem Labs, 2026-12. Share the stream output conditions. *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Stream Require Result.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require ZSLayout DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require GzHeader DeflateGz RefDeflatePost DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_1_free DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr SymEx2Tac.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflZtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4KeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4PreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4KitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcC2KeepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdParamsModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4F6A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflEarlyA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobRelroHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflM0U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require NoteKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** the error E1 / E2 return: Z_STREAM_ERROR for E1, Z_BUF_ERROR for E2 *)
Definition e12 (st flush : Z) : Z := if ZdDeflEarlyA.adz_e1 st flush then Z_STREAM_ERROR else Z_BUF_ERROR.

(** the model on E1 / E2: ERR_RETURN before last_flush is read, the state holding the call's stream with the message *)
Lemma gm_e12 : forall gzh ds inb oc z flush, Deflate.deflateStateCheck ds = false -> Z_NO_FLUSH <= flush <= Z_BLOCK ->
  (ds_status ds = FINISH_STATE /\ flush <> Z_FINISH) \/ oc = 0 ->
  DeflateGz.deflate_gm gzh ds (mkZCall inb oc z) flush =
    (set_strm (set_strm ds (cstrm_of_call (mkZCall inb oc z)))
              (cset_msg (cstrm_of_call (mkZCall inb oc z)) (MSG_ERR (e12 (ds_status ds) flush))),
     zret_of_cs (cset_msg (cstrm_of_call (mkZCall inb oc z)) (MSG_ERR (e12 (ds_status ds) flush)))
                (e12 (ds_status ds) flush)).
Proof.
  intros gzh ds inb oc z flush CHK FL CL.
  unfold DeflateGz.deflate_gm, DeflateGz.deflate_core_g, e12, ZdDeflEarlyA.adz_e1. cbv zeta.
  replace (Deflate.deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall inb oc z)))) with false
    by (symmetry; exact CHK).
  change (ds_status (set_strm ds (cstrm_of_call (mkZCall inb oc z)))) with (ds_status ds).
  change (cs_avail_out (ds_strm (set_strm ds (cstrm_of_call (mkZCall inb oc z))))) with oc.
  unfold Z_BLOCK, Z_NO_FLUSH, FINISH_STATE, Z_FINISH in *.
  replace (5 <? flush) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (flush <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  cbn [orb].
  destruct ((ds_status ds =? 666) && negb (flush =? 4)) eqn:E1; [reflexivity|].
  destruct CL as [(Ef & Fn)|Eo].
  - exfalso. rewrite Ef, (proj2 (Z.eqb_neq flush 4) Fn) in E1. discriminate E1.
  - subst oc. reflexivity.
Qed.

(** the same for compress2's model (deflate_m, no header record) *)
Lemma gm_e12_m : forall ds inb oc z flush, Deflate.deflateStateCheck ds = false -> Z_NO_FLUSH <= flush <= Z_BLOCK ->
  (ds_status ds = FINISH_STATE /\ flush <> Z_FINISH) \/ oc = 0 ->
  Deflate.deflate_m ds (mkZCall inb oc z) flush =
    (set_strm (set_strm ds (cstrm_of_call (mkZCall inb oc z)))
              (cset_msg (cstrm_of_call (mkZCall inb oc z)) (MSG_ERR (e12 (ds_status ds) flush))),
     zret_of_cs (cset_msg (cstrm_of_call (mkZCall inb oc z)) (MSG_ERR (e12 (ds_status ds) flush)))
                (e12 (ds_status ds) flush)).
Proof.
  intros ds inb oc z flush CHK FL CL.
  unfold Deflate.deflate_m, Deflate.deflate_core, e12, ZdDeflEarlyA.adz_e1. cbv zeta.
  replace (Deflate.deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall inb oc z)))) with false
    by (symmetry; exact CHK).
  change (ds_status (set_strm ds (cstrm_of_call (mkZCall inb oc z)))) with (ds_status ds).
  change (cs_avail_out (ds_strm (set_strm ds (cstrm_of_call (mkZCall inb oc z))))) with oc.
  unfold Z_BLOCK, Z_NO_FLUSH, FINISH_STATE, Z_FINISH in *.
  replace (5 <? flush) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (flush <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  cbn [orb].
  destruct ((ds_status ds =? 666) && negb (flush =? 4)) eqn:E1; [reflexivity|].
  destruct CL as [(Ef & Fn)|Eo].
  - exfalso. rewrite Ef, (proj2 (Z.eqb_neq flush 4) Fn) in E1. discriminate E1.
  - subst oc. reflexivity.
Qed.

Lemma zs_msg_call : forall inb oc z v, zstrm_of_cs (cset_msg (cstrm_of_call (mkZCall inb oc z)) v) = zs_set_msg v z.
Proof. intros inb oc z v. destruct z. reflexivity. Qed.

Lemma set_last_flush_same : forall X, set_last_flush X (ds_last_flush X) = X.
Proof. intros []. reflexivity. Qed.

(** the z_stream after strm->msg is stored (ZdSetDictA3.zsrep_storeA's shape) *)
Lemma zsrep_msgA : forall mok za zf (m m' : mem) pv S z W v ma,
  ZRepA.zsrepA mok za zf m pv S z -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 48 -> disjoint_from W (pv + 56) 56 ->
  mok v ma -> rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 ma)] ->
  ZRepA.zsrepA mok za zf m' pv S (zs_set_msg v z).
Proof.
  intros mok za zf m m' pv S z W v ma ZS MU WM D1 D2 MOK CM.
  destruct ZS as (CST & CZA & CZF & COP & CTI & CTO & CDT & CAD & _
                  & (ni & ai & no & ao & rs & CNI & CAI & CNO & CAO & CRS) & R1 & R2 & R3 & R4 & PV0 & PV8 & PVH).
  unfold ZRepA.zsrepA. cbn [zs_total_in zs_total_out zs_adler zs_data_type zs_msg zs_set_msg].
  split; [eapply rw_cells_transport; [exact CST | exact MU | exact WM | apply (ZdLiftKitA.disj_subA W _ _ _ _ D2); cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CZA | exact MU | exact WM | apply (ZdLiftKitA.disj_subA W _ _ _ _ D2); cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CZF | exact MU | exact WM | apply (ZdLiftKitA.disj_subA W _ _ _ _ D2); cbn; lia]|].
  split; [eapply rw_cells_transport; [exact COP | exact MU | exact WM | apply (ZdLiftKitA.disj_subA W _ _ _ _ D2); cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CTI | exact MU | exact WM | apply (ZdLiftKitA.disj_subA W _ _ _ _ D1); cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CTO | exact MU | exact WM | apply (ZdLiftKitA.disj_subA W _ _ _ _ D1); cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CDT | exact MU | exact WM | apply (ZdLiftKitA.disj_subA W _ _ _ _ D2); cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CAD | exact MU | exact WM | apply (ZdLiftKitA.disj_subA W _ _ _ _ D2); cbn; lia]|].
  split; [exists ma; split; [exact MOK | exact CM]|].
  split.
  { exists ni, ai, no, ao, rs.
    split; [eapply rw_cells_transport; [exact CNI | exact MU | exact WM | apply (ZdLiftKitA.disj_subA W _ _ _ _ D1); cbn; lia]|].
    split; [eapply rw_cells_transport; [exact CAI | exact MU | exact WM | apply (ZdLiftKitA.disj_subA W _ _ _ _ D1); cbn; lia]|].
    split; [eapply rw_cells_transport; [exact CNO | exact MU | exact WM | apply (ZdLiftKitA.disj_subA W _ _ _ _ D1); cbn; lia]|].
    split; [eapply rw_cells_transport; [exact CAO | exact MU | exact WM | apply (ZdLiftKitA.disj_subA W _ _ _ _ D1); cbn; lia]|].
    eapply rw_cells_transport; [exact CRS | exact MU | exact WM | apply (ZdLiftKitA.disj_subA W _ _ _ _ D2); cbn; lia]. }
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj PV0 (conj PV8 PVH)))))).
Qed.

(** the E1 scalars after last_flush's cell is stored (ZdSetDictA3.dsl_wrap0A's shape, field 10 at S + 76) *)
Lemma dsl_lfA : forall (m m' : mem) S p X W v,
  DSLayout.dsl_scalars Segs6a.s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m S p X ->
  munch W m m' -> disjoint_from W S 76 -> disjoint_from W (S + 80) 5888 -> 0 <= S -> S + 5968 <= 2 ^ 64 ->
  rw_cells psegs m' (S + 76) [C4 (Z_to_bv 64 v)] ->
  DSLayout.dsl_scalars Segs6a.s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m' S p
    (set_last_flush X v).
Proof.
  intros m m' S p X W v H MU D1 D2 S0 SH C76.
  apply ZdDeflRepA.rw4_cellA in C76.
  unfold DSLayout.dsl_scalars in *.
  eapply ZdLiftKitA.fields_updA; [exact H | reflexivity |].
  intros k o wd x x' HL HV HV' C.
  (*       the 60 field cases in four sentences of 15 (was one do 60, 3.1 s u); each leaves only the successor case *)
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C76
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 76 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D2); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C76
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 76 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D2); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C76
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 76 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D2); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  do 15 (destruct k as [|k];
         [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
           first [ exact C76
                 | apply (ZdLiftKitA.cell_munchA _ W m m' _ _ _ C MU);
                   [ first [ (apply (ZdLiftKitA.disj_subA W S 76 _ _ D1); cbn; clear; lia)
                           | (apply (ZdLiftKitA.disj_subA W (S + 80) 5888 _ _ D2); cbn; clear; lia) ]
                   | clear - S0; lia | clear - S0 SH; cbn; lia ] ]
         | ]).
  destruct k; cbn in HL; discriminate.
Qed.

(** writes above the image that keep writability keep every mapped byte mapped *)
Lemma grows_hi : forall (m m' : mem) W, munch W m m' -> wmono psegs m m' ->
  (forall x, 0 <= x < AddrAU.img_hi -> outside W x) -> forall x : word, m x <> None -> m' x <> None.
Proof.
  intros m m' W MU WM LOW x Hx.
  destruct (Z_lt_le_dec (bv_unsigned x) AddrAU.img_hi) as [L1|L1].
  - pose proof (bv_unsigned_in_range _ x) as Rx. rewrite (MU x (LOW (bv_unsigned x) ltac:(lia))). exact Hx.
  - pose proof (WM x) as W'. rewrite !ref_wview_overlay in W' by lia. exact (W' Hx).
Qed.

Section E12.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** deflate_hkGA r2 on the classes E1 (FINISH, flush <> Z_FINISH) and E2 (no room) *)
  Lemma hkGA_E12_of : forall hk : ZRepA.hook_kindA,
    0 < ZRepA.hka_za hk < 2^64 -> 0 < ZRepA.hka_zf hk < 2^64 -> 0 <= ZRepA.hka_hdr hk ->
    forall (L : alayout) (RNG : footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LBk : list ablock) (m : mem)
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
             (ZdDeflW4A.blk_rngsA BL ds) ->
      DeflBlkApiF6a.fake_okA L LBk (pv, 112) ->
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
      (* E1 / E2: the flush in range, FINISH at a flush other than Z_FINISH, or no room *)
      Z_NO_FLUSH <= flush <= Z_BLOCK -> (ds_status ds = FINISH_STATE /\ flush <> Z_FINISH) \/ out_cap = 0 ->
      ZArmsD.dslp_deflate_bad gzh ds (zlength inb) out_cap flush = false ->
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
             /\ Result.prefix (rw_cells psegs) CB Stdio.to_bytes zlength m' outp out_cap (zr_output zr) junk'
             /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
             /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz AddrAU.f_deflate) fc None m (seg_rom psegs)).
  Proof using .
    intros hk ZA ZF H0.
    intros L RNG st LBk m BL HA t LA gzh FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
           s11 t3 t4 t5 t6 lo pv flush inp outp out_cap inb z ds junk
           SR EGZ TR HF HDP HNUL LSL LLB LFK
           LBK PVB HP LBA AFR FAM FA8 MI RTC STK LOA LOK SPT SP16 SSH SSW ETP RA2 FRM TT DC CKT PVI PVL SAP
           CUR BI BYR IL OUT OC I0 O0 OIMG I47 O47 ISP OSP OAP OFK ISL OSL ORW OWS ORG INB PSL OLV FKB FKV RSTK RSSH
           RIMG RIMS FLR CL0 DB.
    set (za := ZRepA.hka_za hk) in *. set (zf := ZRepA.hka_zf hk) in *. set (hdr := ZRepA.hka_hdr hk) in *.
    unfold ZcDeflStmtA.DEFL_STACK_A in LOK, SSH.
    set (spz := bv_unsigned sp) in *.
    assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
    (* the twin at its witnesses; the model's ERR_RETURN *)
    pose proof SR as SR0. destruct SR0 as (X & DQ & (S & p & gh & SA) & R4).
    pose proof R4 as (_ & (CHK & _ & LFR & _) & _).
    pose proof R4 as (R4a & R4b & R4c & RD).
    rewrite (gm_e12 gzh ds inb out_cap z flush CHK FLR CL0). cbv beta iota.
    set (e := e12 (ds_status ds) flush).
    assert (EST : ds_status X = ds_status ds) by ZdTwinU.deq_eq DQ.
    assert (ELF : ds_last_flush X = ds_last_flush ds) by ZdTwinU.deq_eq DQ.
    pose proof (ZdDeflW4KeepA.def_blksA_deqW ds X DQ) as EDB.
    assert (CHKX : Deflate.deflateStateCheck X = false)
      by (unfold Deflate.deflateStateCheck; rewrite EST; exact CHK).
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdModelU.deflateStateCheck_false X) CHKX) as SOK.
    rewrite EST in SOK.
    (* the representation's parts *)
    pose proof SA as SA0.
    destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BLs & WR & AP & DI & SH).
    pose proof ZS as ZS0.
    destruct ZS0 as (CST & CZA & CZF & _ & _ & _ & _ & _ & (ma0 & _ & CMS) & _ & TI & TO & _ & DT & PV0 & PV8 & PVH).
    pose proof DI as DI0.
    destruct DI0 as (_ & LVR & BVR & _ & POR & POP & _ & _ & _ & S16 & SIH & S47 & SAM & W16 & WIH & W47 & WAM & P16 & PIH
                     & P47 & PAM & H16 & HIH & H47 & HAM & B16 & BIH & B47 & BAM & STI & STA & _ & _).
    rewrite PS in STI, STA.
    unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
    pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0.
    change ZdRepA.DS_SIZE_A with 5968 in AP0.
    cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & AS & _).
    apply Forall_cons_iff in AV as [AVS AV]. apply Forall_cons_iff in AV as [AVW AV].
    apply Forall_cons_iff in AV as [AVP AV]. apply Forall_cons_iff in AV as [AVH AV].
    apply Forall_cons_iff in AV as [AVB _].
    apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
    apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
    cbn [fst snd] in AVS, AVW, AVP, AVH, AVB, ASW, ASP, ASH, ASB.
    (* the state's five regions, each on its side of the free stack *)
    pose proof (ZdDeflW4PreA.ds_regionsA za zf hdr m BL HA pv z X S p gh SA H0) as RG5.
    pose proof (ZdDeflW4KitA.rngs_forall _ BL pv ds SAP) as (_ & SBK). cbv beta in SBK.
    assert (SIDE : forall R, In R [(S, ZdRepA.DS_SIZE_A); (DSLayout.p_window p, arr_len (ds_window X));
                    (DSLayout.p_prev p, 2 * arr_len (ds_prev X)); (DSLayout.p_head p, 2 * arr_len (ds_head X));
                    (DSLayout.p_pending_buf p, arr_len (ds_pending_buf X))] ->
                    fst R + snd R <= lo \/ spz <= fst R).
    { intros R HR. destruct (RG5 R HR) as (b & blk & Hb & Eb & B1 & B2 & _).
      rewrite EDB in Hb. pose proof (SBK b blk Hb Eb) as Sb. cbn [fst snd] in Sb. clear - Sb B1 B2. lia. }
    pose proof (SIDE _ (or_introl eq_refl)) as KS.
    pose proof (SIDE _ (or_intror (or_introl eq_refl))) as KW.
    pose proof (SIDE _ (or_intror (or_intror (or_introl eq_refl)))) as KP.
    pose proof (SIDE _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) as KH.
    pose proof (SIDE _ (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as KB.
    cbn [fst snd] in KS, KW, KP, KH, KB. change ZdRepA.DS_SIZE_A with 5968 in KS.
    (* the slices; the state's block *)
    destruct (RG5 (S, ZdRepA.DS_SIZE_A) ltac:(left; reflexivity)) as (bS & blkS & HbS & EbS & BS1 & BS2 & GS).
    cbn [fst snd] in GS, BS1, BS2. change ZdRepA.DS_SIZE_A with 5968 in GS, BS2.
    rewrite EDB in HbS.
    pose proof (ZdDeflW4KitA.grant_sliceLB AI L RNG st LBk m hdr BL ds bS S 5968 HP H0 HbS GS LBK) as SLS.
    destruct (ZdLiftKit2A.slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
    destruct (ZdLiftKit2A.slice_atA RNG m pv 112 PSL ltac:(clear; lia)) as (_ & _ & RgV & WsV).
    destruct WR as (WRS & _ & _ & _ & _ & _).
    change ZdRepA.DS_SIZE_A with 5968 in WRS.
    assert (MSm : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
    assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAM; unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
    pose proof (ZdDeflW4PreA.pre_layout AI L RNG st LBk m HP) as (_ & _ & T47 & _).
    pose proof (@RunConst.ATOP_range rc) as AR0. unfold RunConst.ATOP_MIN, RunConst.ATOP_MAX in AR0.
    (* the entry's premises *)
    assert (GEO : ZdDeflZtA.adzA_geo spz lo pv S).
    { unfold ZdDeflZtA.adzA_geo. pose proof STA as STAu.
      unfold amem_rng, SHB in SAM, STAu |- *.
      split; [clear - LOK; lia|]. split; [exact SP16|]. split; [clear - SPT T47; lia|].
      split; [unfold HIGHMEM_LO; clear - LOA LOK AR0; lia|].
      split; [exact PV0|]. split; [exact PV8|]. split; [exact STAu|]. split; [left; exact PVL|].
      split; [exact S0|]. split; [exact S8|]. split; [exact SAM|]. split; [exact KS|].
      split; [clear - AVS; lia|]. split; [exact SIH|]. split; [exact PVI|].
      clear - LOA AR0. lia. }
    assert (FP : ZdDeflZtA.adzA_fp RNG spz pv S).
    { unfold ZdDeflZtA.adzA_fp.
      split; [exact RIMG|].
      split; [apply (rng_sub RNG lo _ (spz - 256) 256 RSTK); [clear - LOK; lia | clear - SPT; lia]|].
      split; [exact RgV|].
      split; [exact (ZdLiftKitA.wsr_shadowA RNG pv 112 WsV ltac:(clear - PV0; lia) PV8 ltac:(clear; lia) eq_refl)|].
      split; [exact RgS|].
      exact (ZdLiftKitA.wsr_shadowA RNG S 5968 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl). }
    assert (ZSc : rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)]).
    { apply A_ckitF.rw_cons; [exact CST|]. cbn [csize].
      apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact CZA]; clear; lia|]. cbn [csize].
      eapply A_ckitF.rw_at_eq; [| exact CZF]; clear; lia. }
    pose proof (DS6a.ds6a_strm _ _ _ _ SC) as C0. pose proof (DS6a.ds6a_status _ _ _ _ SC) as C8s.
    rewrite PS in C0.
    assert (SCc : rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (ds_status X))]).
    { apply A_ckitF.rw_cons.
      - rewrite <- (Z.add_0_r S) at 1.
        apply A_ckitF.rw_of_cell8; [exact C0 | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia]
                                  | clear - S0; lia | clear - SB0; lia].
      - cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
          [exact C8s | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
          clear; lia. }
    rewrite EST in SCc.
    pose proof SH as (SHZ & SHS & _). rewrite PS in SHZ. change ZdRepA.DS_SIZE_A with 5968 in SHS.
    assert (CIN : rw_cells psegs m pv [C8 (Z_to_bv 64 inp); C4 (Z_to_bv 64 (zlength inb))]).
    { destruct CUR as (C1 & C2 & _ & _). apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact C1]; clear; lia|].
      cbn [csize]. eapply A_ckitF.rw_at_eq; [| exact C2]; clear; lia. }
    assert (COUT : rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 outp); C4 (Z_to_bv 64 out_cap)]).
    { destruct CUR as (_ & _ & C3 & C4). apply A_ckitF.rw_cons; [exact C3|].
      cbn [csize]. eapply A_ckitF.rw_at_eq; [| exact C4]; clear; lia. }
    assert (CPEND : rw_cells psegs m (S + 40) [C8 (Z_to_bv 64 (ds_pending X))]).
    { apply A_ckitF.rw_of_cell8; [exact (DS6a.ds6a_pending _ _ _ _ SC)
                               | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia]
                               | clear - S0; lia | clear - SB0; lia]. }
    assert (CLF : rw_cells psegs m (S + 76) [C4 (Z_to_bv 64 (ds_last_flush X))]).
    { apply A_ckitF.rw_of_cell4; [exact (DS6a.ds6a_last_flush _ _ _ _ SC)
                               | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia]
                               | clear - S0; lia | clear - SB0; lia]. }
    pose proof RG as (_ & PDR & _).
    pose proof DC as (HRO & _).
    pose proof (GlobRelroHeapA.zerrmsg_shz_heapA AI L RNG st LBk m HP) as SZE.
    (* r2 port: the image shadow range as r2 numerals (vm_compute), the form the walk saw *)
    let a := eval vm_compute in (shadow_of AddrAU.img_lo) in
    let b := eval vm_compute in (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) in
    assert (RIS : rng RNG a b) by exact RIMS.
    assert (CLS : ZdDeflEarlyA.adz_e1 (ds_status ds) flush = true
                  \/ ZdDeflEarlyA.adz_e2 (ds_status ds) flush out_cap = true).
    { unfold ZdDeflEarlyA.adz_e2. destruct (ZdDeflEarlyA.adz_e1 (ds_status ds) flush) eqn:E1; [left; reflexivity | right].
      cbn [negb andb]. destruct CL0 as [(Ef & Fn)|Eo]; [| rewrite Eo; reflexivity].
      exfalso. unfold ZdDeflEarlyA.adz_e1 in E1. unfold FINISH_STATE in Ef. unfold Z_FINISH in Fn.
      rewrite Ef, (proj2 (Z.eqb_neq flush 4) Fn) in E1. cbn in E1. discriminate E1. }
    (* the RDI facts of the result *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiDeflU.rdi_deflate_ok gzh ds z inb out_cap flush (conj R4a (conj R4b R4c)) RD TI TO DT BYR IL OC
                  ltac:(clear - FLR; unfold Z_NO_FLUSH, Z_TREES, Z_BLOCK in *; lia) DB HDP (fun H => proj2 (HNUL H))
                  ltac:(intros _; rewrite EGZ; exact (ZdDeflW4F6A.byx_A m t LA HA (ds_gzhead ds) TR))) as RDI.
    rewrite (gm_e12 gzh ds inb out_cap z flush CHK FLR CL0) in RDI. cbn [fst snd zr_strm zret_of_cs] in RDI.
    rewrite zs_msg_call in RDI.
    (* the entry: ERR_RETURN, the frame, strm->msg and last_flush written *)
    match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
    apply (ZdDeflEarlyA.adz_e12A RNG FR fc spz lo pv S QQ m za zf (ds_status ds) flush inp (zlength inb) outp out_cap
             (ds_last_flush X) (ds_pending X) (Z_to_bv 64 ma0)
             ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             GEO FP ltac:(apply (rng_sub RNG _ _ _ _ RIMS); vm_compute; intro RISX; discriminate RISX) STK MI RTC ZSc SCc CIN COUT CMS CPEND CLF SHZ SHS SZE HRO ZA ZF SOK
             ltac:(clear - FLR; unfold Z_NO_FLUSH, Z_BLOCK in FLR; lia)
             ltac:(clear - I0 I47; pose proof (zlength_nonneg inb); lia)
             ltac:(clear - IL; pose proof (zlength_nonneg inb); lia)
             ltac:(clear - O0 O47 OC; lia)
             ltac:(clear - OC; lia)
             ltac:(intros Hn; destruct INB as [(Ei & El)|(Ei & _)]; [exfalso; exact (Hn El) | clear - Ei; lia])
             PDR ltac:(rewrite ELF; exact LFR) CLS).
    intros m1 y5 y6 y11 y12 y13 y14 y15 y16 y17 MU1 WM1 MI1 RT1 ST1 CM1 CL1.
    unfold QQ. cbv beta.
    replace (ZdDeflEarlyA.adz_e1 (ds_status ds) flush || ZdDeflEarlyA.adz_e2 (ds_status ds) flush out_cap) with true in CL1
      by (destruct CLS as [C|C]; rewrite C; [reflexivity | destruct (ZdDeflEarlyA.adz_e1 (ds_status ds) flush); reflexivity]).
    set (W1 := [(spz - 256, spz); (pv + 48, pv + 56); (S + 76, S + 80)]) in *.
    (* the three writes: the frame, strm->msg (in the z_stream's row), last_flush (in the state's block) *)
    assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO -> outside W1 x).
    { intros x Hx. unfold W1. cbn [outside]. pose proof STA as STAu. pose proof SAM as SAMu.
      unfold amem_rng in STAu, SAMu. unfold HIGHMEM_LO, SHB in Hx, STAu, SAMu.
      clear - Hx LOA LOK AR0 STAu SAMu. repeat split; lia. }
    assert (LOW1 : forall x, 0 <= x < AddrAU.img_hi -> outside W1 x).
    { intros x Hx. unfold W1. cbn [outside]. clear - Hx LOA LOK AR0 PVI SIH. repeat split; lia. }
    assert (AG1 : MemRel.agree_out (ZdLiftKitA.fr_of W1) m m1) by exact (ZdLiftKitA.munch_agreeA _ m m1 MU1).
    assert (IO1 : forall x, SHB <= x < shadow_of AddrAU.img_hi -> ~ MemRel.in_franges (ZdLiftKitA.fr_of W1) x).
    { intros x Hx Hin. unfold W1 in Hin. cbn [ZdLiftKitA.fr_of MemRel.in_franges] in Hin.
      (* r2 port: shadow_of img_hi is r2's value (vm_compute), not the 11-15 numeral *)
      let v := eval vm_compute in (shadow_of AddrAU.img_hi) in
      assert (E : shadow_of AddrAU.img_hi = v) by (vm_compute; reflexivity). rewrite E in Hx.
      pose proof STA as STAu. pose proof SAM as SAMu. unfold amem_rng in STAu, SAMu.
      unfold HIGHMEM_LO, SHB in Hx, STAu, SAMu. clear - Hx Hin LOA LOK AR0 STAu SAMu. lia. }
    assert (DJ0 : disjoint_from W1 pv 48).
    { unfold W1. cbn [disjoint_from]. clear - PVL LOK AVS. repeat split; lia. }
    assert (DJ1 : forall o n, 0 <= o -> o + n <= 48 -> disjoint_from W1 (pv + o) n).
    { intros o n Ho Hn. unfold W1. cbn [disjoint_from]. clear - PVL LOK AVS Ho Hn. repeat split; lia. }
    assert (DJ2 : disjoint_from W1 (pv + 56) 56).
    { unfold W1. cbn [disjoint_from]. clear - PVL LOK AVS. repeat split; lia. }
    assert (DS1 : disjoint_from W1 S 76).
    { unfold W1. cbn [disjoint_from]. clear - KS LOK AVS. repeat split; lia. }
    assert (DS2 : disjoint_from W1 (S + 80) 5888).
    { unfold W1. cbn [disjoint_from]. clear - KS LOK AVS. repeat split; lia. }
    assert (DST : disjoint_from W1 (S + 212) 5669).
    { unfold W1. cbn [disjoint_from]. clear - KS LOK AVS. repeat split; lia. }
    assert (DWW : disjoint_from W1 (DSLayout.p_window p) (arr_len (ds_window X))).
    { unfold W1. cbn [disjoint_from]. clear - KW LOK AVW ASW. repeat split; lia. }
    assert (DWP : disjoint_from W1 (DSLayout.p_prev p) (2 * arr_len (ds_prev X))).
    { unfold W1. cbn [disjoint_from]. clear - KP LOK AVP ASP. repeat split; lia. }
    assert (DWH : disjoint_from W1 (DSLayout.p_head p) (2 * arr_len (ds_head X))).
    { unfold W1. cbn [disjoint_from]. clear - KH LOK AVH ASH. repeat split; lia. }
    assert (DWB : disjoint_from W1 (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf X))).
    { unfold W1. cbn [disjoint_from]. clear - KB LOK AVB ASB. repeat split; lia. }
    (* the output buffer lies off the z_stream and off the state's block *)
    assert (OPV : outp + out_cap <= pv \/ pv + 112 <= outp - 1).
    { destruct (Z_lt_le_dec pv (outp - 1)) as [Lp|Lp].
      - right. destruct (Z_lt_le_dec (outp - 1) (pv + 112)) as [L2|L2]; [|exact L2].
        exfalso. apply (proj1 (OAP (outp - 1) ltac:(clear - OC; lia))). apply ZdDeflW4KitA.in_rngs_pv.
        clear - Lp L2; lia.
      - left. destruct (Z_lt_le_dec pv (outp + out_cap)) as [L2|L2]; [|exact L2].
        exfalso. apply (proj1 (OAP pv ltac:(clear - Lp L2; lia))). apply ZdDeflW4KitA.in_rngs_pv. clear; lia. }
    assert (OSS : outp + out_cap <= S \/ S + 5968 <= outp - 1).
    { destruct (Z_lt_le_dec S (outp - 1)) as [Lp|Lp].
      - right. destruct (Z_lt_le_dec (outp - 1) (S + 5968)) as [L2|L2]; [|exact L2].
        exfalso. apply (proj1 (OAP (outp - 1) ltac:(clear - OC; lia))).
        apply (ZdDeflW4KitA.in_rngs_blk BL pv ds bS blkS (outp - 1) HbS EbS). clear - Lp L2 BS1 BS2; lia.
      - left. destruct (Z_lt_le_dec S (outp + out_cap)) as [L2|L2]; [|exact L2].
        exfalso. apply (proj1 (OAP S ltac:(clear - Lp L2; lia))).
        apply (ZdDeflW4KitA.in_rngs_blk BL pv ds bS blkS S HbS EbS). clear - BS1 BS2; lia. }
    assert (DOUT : disjoint_from W1 outp out_cap).
    { unfold W1. cbn [disjoint_from]. clear - OSP OC LOK OPV OSS. repeat split; lia. }
    exists y5, y6, t2, y11, y12, y13, y14, y15, y16, y17, t3, t4, t5, t6, fc, m1, junk.
    split; [rewrite ESP; reflexivity|].
    split; [exact FRM|].
    split; [cbn [zr_rc zret_of_cs]; unfold e, e12; destruct (ZdDeflEarlyA.adz_e1 (ds_status ds) flush);
            unfold Z_STREAM_ERROR, Z_BUF_ERROR; clear; lia|].
    split.
    { (* the frame, strm->msg and last_flush: each in a row of the out set *)
      apply (MemRel.agree_out_weaken _ _ m m1 AG1). intros x Hx. unfold W1 in Hx.
      cbn [ZdLiftKitA.fr_of MemRel.in_franges] in Hx. apply ZdDeflW4KeepA.in_franges_app_intro.
      destruct Hx as [Hx|[Hx|[Hx|[]]]].
      - right. cbn [app MemRel.in_franges]. right. left. unfold ZcDeflStmtA.DEFL_STACK_A. clear - Hx; lia.
      - left. apply ZdDeflW4KitA.in_rngs_pv. clear - Hx; lia.
      - left. apply (ZdDeflW4KitA.in_rngs_blk BL pv ds bS blkS x HbS EbS). clear - Hx BS1 BS2; lia. }
    split.
    { (* outside the stream's rows only the frame was written, and it lies in no live block *)
      intros a Ha NI KB'. apply MU1. rewrite unsigned_lit by exact Ha. unfold W1. cbn [outside].
      split; [|split; [|split; [|exact I]]].
      - intros Hs. exact (ZdDeflW4KeepA.stack_not_kept AI L RNG st LBk m lo spz 256 a HP LOA
                            ltac:(clear - LOK; lia) ltac:(clear - Hs; lia) KB').
      - intros Hs. apply NI. apply ZdDeflW4KeepA.in_franges_app_intro. left. apply ZdDeflW4KitA.in_rngs_pv.
        clear - Hs; lia.
      - intros Hs. apply NI. apply ZdDeflW4KeepA.in_franges_app_intro. left.
        apply (ZdDeflW4KitA.in_rngs_blk BL pv ds bS blkS a HbS EbS). clear - Hs BS1 BS2; lia. }
    split; [exact (grows_hi m m1 W1 MU1 WM1 LOW1)|].
    split; [exact MI1|]. split; [exact RT1|]. split; [exact ST1|].
    split.
    { unfold stk_shz0 in SSH |- *. unfold ZcDeflStmtA.DEFL_STACK_A.
      exact (A_u32.shz0_munch psegs _ m m1 (spz - 32768) 32768
               ltac:(clear - LOA LOK AR0; lia) ltac:(clear - SPT T47; lia) ltac:(clear; lia) BAND1 SSH MU1). }
    split.
    { apply (AMalloc_iface.AI_frame AI L RNG st LBk m m1 _ HP MU1 WM1). unfold W1.
      apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]]]; cbn [fst snd];
        unfold AMalloc_iface.aclient_range.
      - left. unfold AMalloc_iface.aclient_app_range. left. clear - SPT T47 LOA LOK. split; lia.
      - right; left. destruct PVB as (b & Hb & B1 & B2). exists b. split; [exact Hb | clear - B1 B2; lia].
      - right; left. exists (ArmStmtA.to_ablock blkS). split; [exact (LBK bS blkS HbS EbS)|].
        cbn [ArmStmtA.to_ablock ABase.ab_addr ABase.ab_size]. clear - BS1 BS2; lia. }
    split; [exact (ZdDeflW4KeepA.trees_tab_agreeW _ m m1 AG1 IO1 TT)|].
    split; [exact (ZdDeflW4F6A.dcfg_munchF6 m m1 _ DC MU1 LOW1 BAND1)|].
    split; [exact (ZcC2KeepA.ck_tabs_agreeA _ m m1 AG1 IO1 CKT)|].
    split.
    { (* the represented stream: the twin with the message, the state otherwise kept *)
      cbn [zr_strm zret_of_cs]. rewrite zs_msg_call.
      assert (EMS : ZdRepA.zmsg_defA (MSG_ERR e)
                      (if ZdDeflEarlyA.adz_e1 (ds_status ds) flush then ZdDeflEarlyA.ZMSG_SE else ZdDeflEarlyA.ZMSG_BE)).
      { unfold e, e12. destruct (ZdDeflEarlyA.adz_e1 (ds_status ds) flush);
          [exact ZdDeflW4A.zmsg_defA_se | exact ZdDeflW4A.zmsg_defA_be]. }
      pose proof (zsrep_msgA _ za zf m m1 pv S z W1 _ _ ZS MU1 WM1 DJ0 DJ2 EMS CM1) as ZS1.
      assert (SC1 : DS6a.ds6a_scalars m1 S p (set_gzhead X gh)).
      { pose proof (dsl_lfA m m1 S p (set_gzhead X gh) W1 (ds_last_flush (set_gzhead X gh)) SC MU1 DS1 DS2
                      ltac:(clear - S0; lia) ltac:(clear - SB0; lia) CL1) as H.
        rewrite set_last_flush_same in H. exact H. }
      assert (HD1 : DS6a.ds6a_headA m1 p X).
      { unfold DS6a.ds6a_headA in HD |- *.
        eapply ZdLiftKitA.cells_munchA; [exact HD | exact MU1 | exact DWH | clear; lia | clear - HIH; lia
                                         | clear - H47; lia]. }
      pose proof (ZdLiftKitA.srep_updA za zf hdr m m1 BL HA pv z (zs_set_msg (MSG_ERR e) z) X X S p gh W1 SA MU1 WM1
                    DWW DWP DWB DST
                    (ZdLiftKitA.dsk_shA_munchA m m1 W1 X X S p SH MU1 BAND1 DI DZ eq_refl eq_refl eq_refl eq_refl)
                    ZS1 SC1 HD1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                    (fun mm H => H) TL RG DZ BY DI) as SA1.
      exists (set_strm (set_strm X (cstrm_of_call (mkZCall inb out_cap z)))
                       (cset_msg (cstrm_of_call (mkZCall inb out_cap z)) (MSG_ERR e))).
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.deqs_set_strm _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.deqs_set_strm ds X _ DQ))|].
      split; [exists S, p, gh; exact (ZdLiftKitA.srep_set_strmA _ _ _ _ _ _ _ _ _ _ _ _ _
                                        (ZdLiftKitA.srep_set_strmA _ _ _ _ _ _ _ _ _ _ _ _ _ SA1))|].
      exact (conj R4a (conj R4b (conj R4c RDI))). }
    split; [reflexivity|].
    split; [exact (ZdHdrpU.HDRP_hpk _ _ ds eq_refl HDP)|].
    cbn [zr_consumed zr_output zret_of_cs].
    replace (cs_next_in (cset_msg (cstrm_of_call (mkZCall inb out_cap z)) (MSG_ERR e))) with 0 by reflexivity.
    replace (cs_output (cset_msg (cstrm_of_call (mkZCall inb out_cap z)) (MSG_ERR e))) with (@nil Z) by reflexivity.
    unfold Result.prefix.
    change (zlength (@nil Z)) with 0. change (length (@nil Z)) with 0%nat. rewrite ?Z.add_0_r, ?Z.sub_0_r.
    split.
    { destruct CUR as (C1 & C2 & C3 & C4). split; [|split; [|split]].
      - exact (rw_cells_transport psegs _ m m1 _ _ C1 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)).
      - exact (rw_cells_transport psegs _ m m1 _ _ C2 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)).
      - exact (rw_cells_transport psegs _ m m1 _ _ C3 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)).
      - exact (rw_cells_transport psegs _ m m1 _ _ C4 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)). }
    split.
    { apply ZdDeflW4F6A.CB0_consF6.
      apply (rw_cells_transport psegs _ m m1 _ _ OUT MU1 WM1).
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (clear - OC; lia). exact DOUT. }
    split; [split; [clear; lia | apply zlength_nonneg]|].
    split; [clear - OC; lia|].
    constructor.
  Qed.

  (** deflate_hkA1 on the same classes *)
  Lemma hkA1_E12_of : forall hk : ZRepA.hook_kindA,
    0 < ZRepA.hka_za hk < 2^64 -> 0 < ZRepA.hka_zf hk < 2^64 -> 0 <= ZRepA.hka_hdr hk ->
    forall (L : alayout) (RNG : footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LBk : list ablock)
           (m : mem)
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
             (ZdDeflW4A.blk_rngsA BL ds) ->
      DeflBlkApiF6a.fake_okA L LBk (pv, 112) ->
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
      (* E1 / E2: the flush in range, FINISH at a flush other than Z_FINISH, or no room *)
      Z_NO_FLUSH <= flush <= Z_BLOCK -> (ds_status ds = FINISH_STATE /\ flush <> Z_FINISH) \/ out_cap = 0 ->
      ZArmsD.dslp_window_bad ds = false ->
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
             /\ Result.prefix (rw_cells psegs) CB Stdio.to_bytes zlength m' outp out_cap (zr_output zr) junk'
             /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
             /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz AddrAU.f_deflate) fc None m (seg_rom psegs)).
  Proof using .
    intros hk ZA ZF H0.
    intros L RNG st LBk m BL HA FR fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
           s11 t3 t4 t5 t6 lo pv flush inp outp out_cap inb z ds junk
           SR G0 LBK PVB HP LBA AFR FAM FA8 MI RTC STK LOA LOK SPT SP16 SSH SSW ETP RA2 FRM TT DC CKT PVI PVL
           SAP CUR BI BYR IL OUT OC I0 O0 IIMG OIMG I47 O47 ISP OSP IAP OAP IFK OFK ISL OSL IRW ORW IWS OWS IRG
           ORG PSL OLV FKB FKV RSTK RSSH RIMG RIMS FLR CL0 WB.
    set (za := ZRepA.hka_za hk) in *. set (zf := ZRepA.hka_zf hk) in *. set (hdr := ZRepA.hka_hdr hk) in *.
    unfold ZcDeflStmtA.DEFL_STACK_A in LOK, SSH.
    set (spz := bv_unsigned sp) in *.
    assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
    (* the twin at its witnesses; the model's ERR_RETURN *)
    pose proof SR as SR0. destruct SR0 as (X & DQ & (S & p & gh & SA) & R4).
    pose proof R4 as (_ & (CHK & _ & LFR & _) & _).
    pose proof R4 as (R4a & R4b & R4c & RD).
    rewrite (gm_e12_m ds inb out_cap z flush CHK FLR CL0). cbv beta iota.
    set (e := e12 (ds_status ds) flush).
    assert (EST : ds_status X = ds_status ds) by ZdTwinU.deq_eq DQ.
    assert (ELF : ds_last_flush X = ds_last_flush ds) by ZdTwinU.deq_eq DQ.
    pose proof (ZdDeflW4KeepA.def_blksA_deqW ds X DQ) as EDB.
    assert (CHKX : Deflate.deflateStateCheck X = false)
      by (unfold Deflate.deflateStateCheck; rewrite EST; exact CHK).
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdModelU.deflateStateCheck_false X) CHKX) as SOK.
    rewrite EST in SOK.
    (* the representation's parts *)
    pose proof SA as SA0.
    destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BLs & WR & AP & DI & SH).
    pose proof ZS as ZS0.
    destruct ZS0 as (CST & CZA & CZF & _ & _ & _ & _ & _ & (ma0 & _ & CMS) & _ & TI & TO & _ & DT & PV0 & PV8 & PVH).
    pose proof DI as DI0.
    destruct DI0 as (_ & LVR & BVR & _ & POR & POP & _ & _ & _ & S16 & SIH & S47 & SAM & W16 & WIH & W47 & WAM & P16 & PIH
                     & P47 & PAM & H16 & HIH & H47 & HAM & B16 & BIH & B47 & BAM & STI & STA & _ & _).
    rewrite PS in STI, STA.
    unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
    pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0.
    change ZdRepA.DS_SIZE_A with 5968 in AP0.
    cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & AS & _).
    apply Forall_cons_iff in AV as [AVS AV]. apply Forall_cons_iff in AV as [AVW AV].
    apply Forall_cons_iff in AV as [AVP AV]. apply Forall_cons_iff in AV as [AVH AV].
    apply Forall_cons_iff in AV as [AVB _].
    apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
    apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
    cbn [fst snd] in AVS, AVW, AVP, AVH, AVB, ASW, ASP, ASH, ASB.
    (* the state's five regions, each on its side of the free stack *)
    pose proof (ZdDeflW4PreA.ds_regionsA za zf hdr m BL HA pv z X S p gh SA H0) as RG5.
    pose proof (ZdDeflW4KitA.rngs_forall _ BL pv ds SAP) as (_ & SBK). cbv beta in SBK.
    assert (SIDE : forall R, In R [(S, ZdRepA.DS_SIZE_A); (DSLayout.p_window p, arr_len (ds_window X));
                    (DSLayout.p_prev p, 2 * arr_len (ds_prev X)); (DSLayout.p_head p, 2 * arr_len (ds_head X));
                    (DSLayout.p_pending_buf p, arr_len (ds_pending_buf X))] ->
                    fst R + snd R <= lo \/ spz <= fst R).
    { intros R HR. destruct (RG5 R HR) as (b & blk & Hb & Eb & B1 & B2 & _).
      rewrite EDB in Hb. pose proof (SBK b blk Hb Eb) as Sb. cbn [fst snd] in Sb. clear - Sb B1 B2. lia. }
    pose proof (SIDE _ (or_introl eq_refl)) as KS.
    pose proof (SIDE _ (or_intror (or_introl eq_refl))) as KW.
    pose proof (SIDE _ (or_intror (or_intror (or_introl eq_refl)))) as KP.
    pose proof (SIDE _ (or_intror (or_intror (or_intror (or_introl eq_refl))))) as KH.
    pose proof (SIDE _ (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))) as KB.
    cbn [fst snd] in KS, KW, KP, KH, KB. change ZdRepA.DS_SIZE_A with 5968 in KS.
    (* the slices; the state's block *)
    destruct (RG5 (S, ZdRepA.DS_SIZE_A) ltac:(left; reflexivity)) as (bS & blkS & HbS & EbS & BS1 & BS2 & GS).
    cbn [fst snd] in GS, BS1, BS2. change ZdRepA.DS_SIZE_A with 5968 in GS, BS2.
    rewrite EDB in HbS.
    pose proof (ZdDeflW4KitA.grant_sliceLB AI L RNG st LBk m hdr BL ds bS S 5968 HP H0 HbS GS LBK) as SLS.
    destruct (ZdLiftKit2A.slice_atA RNG m S 5968 SLS ltac:(clear; lia)) as (_ & _ & RgS & WsS).
    destruct (ZdLiftKit2A.slice_atA RNG m pv 112 PSL ltac:(clear; lia)) as (_ & _ & RgV & WsV).
    destruct WR as (WRS & _ & _ & _ & _ & _).
    change ZdRepA.DS_SIZE_A with 5968 in WRS.
    assert (MSm : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
    assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAM; unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
    pose proof (ZdDeflW4PreA.pre_layout AI L RNG st LBk m HP) as (_ & _ & T47 & _).
    pose proof (@RunConst.ATOP_range rc) as AR0. unfold RunConst.ATOP_MIN, RunConst.ATOP_MAX in AR0.
    (* the entry's premises *)
    assert (GEO : ZdDeflZtA.adzA_geo spz lo pv S).
    { unfold ZdDeflZtA.adzA_geo. pose proof STA as STAu.
      unfold amem_rng, SHB in SAM, STAu |- *.
      split; [clear - LOK; lia|]. split; [exact SP16|]. split; [clear - SPT T47; lia|].
      split; [unfold HIGHMEM_LO; clear - LOA LOK AR0; lia|].
      split; [exact PV0|]. split; [exact PV8|]. split; [exact STAu|]. split; [left; exact PVL|].
      split; [exact S0|]. split; [exact S8|]. split; [exact SAM|]. split; [exact KS|].
      split; [clear - AVS; lia|]. split; [exact SIH|]. split; [exact PVI|].
      clear - LOA AR0. lia. }
    assert (FP : ZdDeflZtA.adzA_fp RNG spz pv S).
    { unfold ZdDeflZtA.adzA_fp.
      split; [exact RIMG|].
      split; [apply (rng_sub RNG lo _ (spz - 256) 256 RSTK); [clear - LOK; lia | clear - SPT; lia]|].
      split; [exact RgV|].
      split; [exact (ZdLiftKitA.wsr_shadowA RNG pv 112 WsV ltac:(clear - PV0; lia) PV8 ltac:(clear; lia) eq_refl)|].
      split; [exact RgS|].
      exact (ZdLiftKitA.wsr_shadowA RNG S 5968 WsS ltac:(clear - S0; lia) S8 ltac:(clear; lia) eq_refl). }
    assert (ZSc : rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)]).
    { apply A_ckitF.rw_cons; [exact CST|]. cbn [csize].
      apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact CZA]; clear; lia|]. cbn [csize].
      eapply A_ckitF.rw_at_eq; [| exact CZF]; clear; lia. }
    pose proof (DS6a.ds6a_strm _ _ _ _ SC) as C0. pose proof (DS6a.ds6a_status _ _ _ _ SC) as C8s.
    rewrite PS in C0.
    assert (SCc : rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 (ds_status X))]).
    { apply A_ckitF.rw_cons.
      - rewrite <- (Z.add_0_r S) at 1.
        apply A_ckitF.rw_of_cell8; [exact C0 | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia]
                                  | clear - S0; lia | clear - SB0; lia].
      - cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
          [exact C8s | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia] | clear - S0; lia | clear - SB0; lia]];
          clear; lia. }
    rewrite EST in SCc.
    pose proof SH as (SHZ & SHS & _). rewrite PS in SHZ. change ZdRepA.DS_SIZE_A with 5968 in SHS.
    assert (CIN : rw_cells psegs m pv [C8 (Z_to_bv 64 inp); C4 (Z_to_bv 64 (zlength inb))]).
    { destruct CUR as (C1 & C2 & _ & _). apply A_ckitF.rw_cons; [eapply A_ckitF.rw_at_eq; [| exact C1]; clear; lia|].
      cbn [csize]. eapply A_ckitF.rw_at_eq; [| exact C2]; clear; lia. }
    assert (COUT : rw_cells psegs m (pv + 24) [C8 (Z_to_bv 64 outp); C4 (Z_to_bv 64 out_cap)]).
    { destruct CUR as (_ & _ & C3 & C4). apply A_ckitF.rw_cons; [exact C3|].
      cbn [csize]. eapply A_ckitF.rw_at_eq; [| exact C4]; clear; lia. }
    assert (CPEND : rw_cells psegs m (S + 40) [C8 (Z_to_bv 64 (ds_pending X))]).
    { apply A_ckitF.rw_of_cell8; [exact (DS6a.ds6a_pending _ _ _ _ SC)
                               | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia]
                               | clear - S0; lia | clear - SB0; lia]. }
    assert (CLF : rw_cells psegs m (S + 76) [C4 (Z_to_bv 64 (ds_last_flush X))]).
    { apply A_ckitF.rw_of_cell4; [exact (DS6a.ds6a_last_flush _ _ _ _ SC)
                               | eapply A_ckitF.mapped_sub'; [exact MSm | clear; lia | clear; lia]
                               | clear - S0; lia | clear - SB0; lia]. }
    pose proof RG as (_ & PDR & _).
    pose proof DC as (HRO & _).
    pose proof (GlobRelroHeapA.zerrmsg_shz_heapA AI L RNG st LBk m HP) as SZE.
    (* r2 port: the image shadow range as r2 numerals (vm_compute), the form the walk saw *)
    let a := eval vm_compute in (shadow_of AddrAU.img_lo) in
    let b := eval vm_compute in (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) in
    assert (RIS : rng RNG a b) by exact RIMS.
    assert (CLS : ZdDeflEarlyA.adz_e1 (ds_status ds) flush = true
                  \/ ZdDeflEarlyA.adz_e2 (ds_status ds) flush out_cap = true).
    { unfold ZdDeflEarlyA.adz_e2. destruct (ZdDeflEarlyA.adz_e1 (ds_status ds) flush) eqn:E1; [left; reflexivity | right].
      cbn [negb andb]. destruct CL0 as [(Ef & Fn)|Eo]; [| rewrite Eo; reflexivity].
      exfalso. unfold ZdDeflEarlyA.adz_e1 in E1. unfold FINISH_STATE in Ef. unfold Z_FINISH in Fn.
      rewrite Ef, (proj2 (Z.eqb_neq flush 4) Fn) in E1. cbn in E1. discriminate E1. }
    (* the RDI facts of the result *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRdiDeflM0U.rdi_deflate_m0 ds z inb out_cap flush (conj R4a (conj R4b R4c)) RD G0 TI TO DT BYR IL OC
                  ltac:(clear - FLR; unfold Z_NO_FLUSH, Z_TREES, Z_BLOCK in *; lia)) as RDI.
    rewrite (gm_e12_m ds inb out_cap z flush CHK FLR CL0) in RDI. cbn [fst snd zr_strm zret_of_cs] in RDI.
    rewrite zs_msg_call in RDI.
    (* the entry: ERR_RETURN, the frame, strm->msg and last_flush written *)
    match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
    apply (ZdDeflEarlyA.adz_e12A RNG FR fc spz lo pv S QQ m za zf (ds_status ds) flush inp (zlength inb) outp out_cap
             (ds_last_flush X) (ds_pending X) (Z_to_bv 64 ma0)
             ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             GEO FP ltac:(apply (rng_sub RNG _ _ _ _ RIMS); vm_compute; intro RISX; discriminate RISX) STK MI RTC ZSc SCc CIN COUT CMS CPEND CLF SHZ SHS SZE HRO ZA ZF SOK
             ltac:(clear - FLR; unfold Z_NO_FLUSH, Z_BLOCK in FLR; lia)
             ltac:(clear - I0 I47; pose proof (zlength_nonneg inb); lia)
             ltac:(clear - IL; pose proof (zlength_nonneg inb); lia)
             ltac:(clear - O0 O47 OC; lia)
             ltac:(clear - OC; lia)
             ltac:(intros _; clear - I0; lia)
             PDR ltac:(rewrite ELF; exact LFR) CLS).
    intros m1 y5 y6 y11 y12 y13 y14 y15 y16 y17 MU1 WM1 MI1 RT1 ST1 CM1 CL1.
    unfold QQ. cbv beta.
    replace (ZdDeflEarlyA.adz_e1 (ds_status ds) flush || ZdDeflEarlyA.adz_e2 (ds_status ds) flush out_cap) with true in CL1
      by (destruct CLS as [C|C]; rewrite C; [reflexivity | destruct (ZdDeflEarlyA.adz_e1 (ds_status ds) flush); reflexivity]).
    set (W1 := [(spz - 256, spz); (pv + 48, pv + 56); (S + 76, S + 80)]) in *.
    (* the three writes: the frame, strm->msg (in the z_stream's row), last_flush (in the state's block) *)
    assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO -> outside W1 x).
    { intros x Hx. unfold W1. cbn [outside]. pose proof STA as STAu. pose proof SAM as SAMu.
      unfold amem_rng in STAu, SAMu. unfold HIGHMEM_LO, SHB in Hx, STAu, SAMu.
      clear - Hx LOA LOK AR0 STAu SAMu. repeat split; lia. }
    assert (LOW1 : forall x, 0 <= x < AddrAU.img_hi -> outside W1 x).
    { intros x Hx. unfold W1. cbn [outside]. clear - Hx LOA LOK AR0 PVI SIH. repeat split; lia. }
    assert (AG1 : MemRel.agree_out (ZdLiftKitA.fr_of W1) m m1) by exact (ZdLiftKitA.munch_agreeA _ m m1 MU1).
    assert (IO1 : forall x, SHB <= x < shadow_of AddrAU.img_hi -> ~ MemRel.in_franges (ZdLiftKitA.fr_of W1) x).
    { intros x Hx Hin. unfold W1 in Hin. cbn [ZdLiftKitA.fr_of MemRel.in_franges] in Hin.
      (* r2 port: shadow_of img_hi is r2's value (vm_compute), not the 11-15 numeral *)
      let v := eval vm_compute in (shadow_of AddrAU.img_hi) in
      assert (E : shadow_of AddrAU.img_hi = v) by (vm_compute; reflexivity). rewrite E in Hx.
      pose proof STA as STAu. pose proof SAM as SAMu. unfold amem_rng in STAu, SAMu.
      unfold HIGHMEM_LO, SHB in Hx, STAu, SAMu. clear - Hx Hin LOA LOK AR0 STAu SAMu. lia. }
    assert (DJ0 : disjoint_from W1 pv 48).
    { unfold W1. cbn [disjoint_from]. clear - PVL LOK AVS. repeat split; lia. }
    assert (DJ1 : forall o n, 0 <= o -> o + n <= 48 -> disjoint_from W1 (pv + o) n).
    { intros o n Ho Hn. unfold W1. cbn [disjoint_from]. clear - PVL LOK AVS Ho Hn. repeat split; lia. }
    assert (DJ2 : disjoint_from W1 (pv + 56) 56).
    { unfold W1. cbn [disjoint_from]. clear - PVL LOK AVS. repeat split; lia. }
    assert (DS1 : disjoint_from W1 S 76).
    { unfold W1. cbn [disjoint_from]. clear - KS LOK AVS. repeat split; lia. }
    assert (DS2 : disjoint_from W1 (S + 80) 5888).
    { unfold W1. cbn [disjoint_from]. clear - KS LOK AVS. repeat split; lia. }
    assert (DST : disjoint_from W1 (S + 212) 5669).
    { unfold W1. cbn [disjoint_from]. clear - KS LOK AVS. repeat split; lia. }
    assert (DWW : disjoint_from W1 (DSLayout.p_window p) (arr_len (ds_window X))).
    { unfold W1. cbn [disjoint_from]. clear - KW LOK AVW ASW. repeat split; lia. }
    assert (DWP : disjoint_from W1 (DSLayout.p_prev p) (2 * arr_len (ds_prev X))).
    { unfold W1. cbn [disjoint_from]. clear - KP LOK AVP ASP. repeat split; lia. }
    assert (DWH : disjoint_from W1 (DSLayout.p_head p) (2 * arr_len (ds_head X))).
    { unfold W1. cbn [disjoint_from]. clear - KH LOK AVH ASH. repeat split; lia. }
    assert (DWB : disjoint_from W1 (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf X))).
    { unfold W1. cbn [disjoint_from]. clear - KB LOK AVB ASB. repeat split; lia. }
    (* the output buffer lies off the z_stream and off the state's block *)
    assert (OPV : outp + out_cap <= pv \/ pv + 112 <= outp - 1).
    { destruct (Z_lt_le_dec pv (outp - 1)) as [Lp|Lp].
      - right. destruct (Z_lt_le_dec (outp - 1) (pv + 112)) as [L2|L2]; [|exact L2].
        exfalso. apply (proj1 (OAP (outp - 1) ltac:(clear - OC; lia))). apply ZdDeflW4KitA.in_rngs_pv.
        clear - Lp L2; lia.
      - left. destruct (Z_lt_le_dec pv (outp + out_cap)) as [L2|L2]; [|exact L2].
        exfalso. apply (proj1 (OAP pv ltac:(clear - Lp L2; lia))). apply ZdDeflW4KitA.in_rngs_pv. clear; lia. }
    assert (OSS : outp + out_cap <= S \/ S + 5968 <= outp - 1).
    { destruct (Z_lt_le_dec S (outp - 1)) as [Lp|Lp].
      - right. destruct (Z_lt_le_dec (outp - 1) (S + 5968)) as [L2|L2]; [|exact L2].
        exfalso. apply (proj1 (OAP (outp - 1) ltac:(clear - OC; lia))).
        apply (ZdDeflW4KitA.in_rngs_blk BL pv ds bS blkS (outp - 1) HbS EbS). clear - Lp L2 BS1 BS2; lia.
      - left. destruct (Z_lt_le_dec S (outp + out_cap)) as [L2|L2]; [|exact L2].
        exfalso. apply (proj1 (OAP S ltac:(clear - Lp L2; lia))).
        apply (ZdDeflW4KitA.in_rngs_blk BL pv ds bS blkS S HbS EbS). clear - BS1 BS2; lia. }
    assert (DOUT : disjoint_from W1 outp out_cap).
    { unfold W1. cbn [disjoint_from]. clear - OSP OC LOK OPV OSS. repeat split; lia. }
    exists y5, y6, t2, y11, y12, y13, y14, y15, y16, y17, t3, t4, t5, t6, FR, fc, m1, junk.
    split; [rewrite ESP; reflexivity|].
    split; [exact FRM|].
    split; [cbn [zr_rc zret_of_cs]; unfold e, e12; destruct (ZdDeflEarlyA.adz_e1 (ds_status ds) flush);
            unfold Z_STREAM_ERROR, Z_BUF_ERROR; clear; lia|].
    split.
    { (* the frame, strm->msg and last_flush: each in a row of the out set *)
      apply (MemRel.agree_out_weaken _ _ m m1 AG1). intros x Hx. unfold W1 in Hx.
      cbn [ZdLiftKitA.fr_of MemRel.in_franges] in Hx. apply ZdDeflW4KeepA.in_franges_app_intro.
      destruct Hx as [Hx|[Hx|[Hx|[]]]].
      - right. cbn [app MemRel.in_franges]. right. left. unfold ZcDeflStmtA.DEFL_STACK_A. clear - Hx; lia.
      - left. apply ZdDeflW4KitA.in_rngs_pv. clear - Hx; lia.
      - left. apply (ZdDeflW4KitA.in_rngs_blk BL pv ds bS blkS x HbS EbS). clear - Hx BS1 BS2; lia. }
    split.
    { (* outside the stream's rows only the frame was written, and it lies in no live block *)
      intros a Ha NI KB'. apply MU1. rewrite unsigned_lit by exact Ha. unfold W1. cbn [outside].
      split; [|split; [|split; [|exact I]]].
      - intros Hs. exact (ZdDeflW4KeepA.stack_not_kept AI L RNG st LBk m lo spz 256 a HP LOA
                            ltac:(clear - LOK; lia) ltac:(clear - Hs; lia) KB').
      - intros Hs. apply NI. apply ZdDeflW4KeepA.in_franges_app_intro. left. apply ZdDeflW4KitA.in_rngs_pv.
        clear - Hs; lia.
      - intros Hs. apply NI. apply ZdDeflW4KeepA.in_franges_app_intro. left.
        apply (ZdDeflW4KitA.in_rngs_blk BL pv ds bS blkS a HbS EbS). clear - Hs BS1 BS2; lia. }
    split; [exact (grows_hi m m1 W1 MU1 WM1 LOW1)|].
    split; [exact MI1|]. split; [exact RT1|]. split; [exact ST1|].
    split.
    { unfold stk_shz0 in SSH |- *. unfold ZcDeflStmtA.DEFL_STACK_A.
      exact (A_u32.shz0_munch psegs _ m m1 (spz - 32768) 32768
               ltac:(clear - LOA LOK AR0; lia) ltac:(clear - SPT T47; lia) ltac:(clear; lia) BAND1 SSH MU1). }
    split.
    { apply (AMalloc_iface.AI_frame AI L RNG st LBk m m1 _ HP MU1 WM1). unfold W1.
      apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]]]; cbn [fst snd];
        unfold AMalloc_iface.aclient_range.
      - left. unfold AMalloc_iface.aclient_app_range. left. clear - SPT T47 LOA LOK. split; lia.
      - right; left. destruct PVB as (b & Hb & B1 & B2). exists b. split; [exact Hb | clear - B1 B2; lia].
      - right; left. exists (ArmStmtA.to_ablock blkS). split; [exact (LBK bS blkS HbS EbS)|].
        cbn [ArmStmtA.to_ablock ABase.ab_addr ABase.ab_size]. clear - BS1 BS2; lia. }
    split; [exact (ZdDeflW4KeepA.trees_tab_agreeW _ m m1 AG1 IO1 TT)|].
    split; [exact (ZdDeflW4F6A.dcfg_munchF6 m m1 _ DC MU1 LOW1 BAND1)|].
    split; [exact (ZcC2KeepA.ck_tabs_agreeA _ m m1 AG1 IO1 CKT)|].
    split.
    { (* the represented stream: the twin with the message, the state otherwise kept *)
      cbn [zr_strm zret_of_cs]. rewrite zs_msg_call.
      assert (EMS : ZdRepA.zmsg_defA (MSG_ERR e)
                      (if ZdDeflEarlyA.adz_e1 (ds_status ds) flush then ZdDeflEarlyA.ZMSG_SE else ZdDeflEarlyA.ZMSG_BE)).
      { unfold e, e12. destruct (ZdDeflEarlyA.adz_e1 (ds_status ds) flush);
          [exact ZdDeflW4A.zmsg_defA_se | exact ZdDeflW4A.zmsg_defA_be]. }
      pose proof (zsrep_msgA _ za zf m m1 pv S z W1 _ _ ZS MU1 WM1 DJ0 DJ2 EMS CM1) as ZS1.
      assert (SC1 : DS6a.ds6a_scalars m1 S p (set_gzhead X gh)).
      { pose proof (dsl_lfA m m1 S p (set_gzhead X gh) W1 (ds_last_flush (set_gzhead X gh)) SC MU1 DS1 DS2
                      ltac:(clear - S0; lia) ltac:(clear - SB0; lia) CL1) as H.
        rewrite set_last_flush_same in H. exact H. }
      assert (HD1 : DS6a.ds6a_headA m1 p X).
      { unfold DS6a.ds6a_headA in HD |- *.
        eapply ZdLiftKitA.cells_munchA; [exact HD | exact MU1 | exact DWH | clear; lia | clear - HIH; lia
                                         | clear - H47; lia]. }
      pose proof (ZdLiftKitA.srep_updA za zf hdr m m1 BL HA pv z (zs_set_msg (MSG_ERR e) z) X X S p gh W1 SA MU1 WM1
                    DWW DWP DWB DST
                    (ZdLiftKitA.dsk_shA_munchA m m1 W1 X X S p SH MU1 BAND1 DI DZ eq_refl eq_refl eq_refl eq_refl)
                    ZS1 SC1 HD1 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                    (fun mm H => H) TL RG DZ BY DI) as SA1.
      exists (set_strm (set_strm X (cstrm_of_call (mkZCall inb out_cap z)))
                       (cset_msg (cstrm_of_call (mkZCall inb out_cap z)) (MSG_ERR e))).
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.deqs_set_strm _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdParamsModelU.deqs_set_strm ds X _ DQ))|].
      split; [exists S, p, gh; exact (ZdLiftKitA.srep_set_strmA _ _ _ _ _ _ _ _ _ _ _ _ _
                                        (ZdLiftKitA.srep_set_strmA _ _ _ _ _ _ _ _ _ _ _ _ _ SA1))|].
      exact (conj R4a (conj R4b (conj R4c RDI))). }
    split; [exact G0|].
    cbn [zr_consumed zr_output zret_of_cs].
    replace (cs_next_in (cset_msg (cstrm_of_call (mkZCall inb out_cap z)) (MSG_ERR e))) with 0 by reflexivity.
    replace (cs_output (cset_msg (cstrm_of_call (mkZCall inb out_cap z)) (MSG_ERR e))) with (@nil Z) by reflexivity.
    unfold Result.prefix.
    change (zlength (@nil Z)) with 0. change (length (@nil Z)) with 0%nat. rewrite ?Z.add_0_r, ?Z.sub_0_r.
    split.
    { destruct CUR as (C1 & C2 & C3 & C4). split; [|split; [|split]].
      - exact (rw_cells_transport psegs _ m m1 _ _ C1 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)).
      - exact (rw_cells_transport psegs _ m m1 _ _ C2 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)).
      - exact (rw_cells_transport psegs _ m m1 _ _ C3 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)).
      - exact (rw_cells_transport psegs _ m m1 _ _ C4 MU1 WM1 ltac:(cbn [cells_size csize]; apply DJ1; clear; lia)). }
    split.
    { apply ZdDeflW4F6A.CB0_consF6.
      apply (rw_cells_transport psegs _ m m1 _ _ OUT MU1 WM1).
      cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (clear - OC; lia). exact DOUT. }
    split; [split; [clear; lia | apply zlength_nonneg]|].
    split; [clear - OC; lia|].
    constructor.
  Qed.
End E12.
