(*               (            helper;             brief,            MINE): D17b/DUAU/Tr2/D6A/DeflCallFbF6a.v, the AU
   port of the 11-15 Both text D17b/Both/D6A/DeflCallFbF6a.v (             , unreplayed, five-pattern guard OK, md5
   9a106d746c7bc77c5d739f56c0543145) by the Both route: port_r4 +             (           = r16 byte-identical),
   retarget_r5 +             (0 rows), then decscan r17 / relabel_au r17        (bundle                          ,
   TOOLS         ), every line decided.     by counted          x1 R2 x1 (               , rules with meanings; cited
            in the line below, the file is now           its first comment line was corrected after the run, rules
   unchanged). Values kept: 2^16 (bounds, symex CFG sizes) and 2^31. REVIEW-GOT a___asan_memcpy_2 = the slot holding
   the shadow-base variable on both images; REVIEW-CODEBOUND names = the walked function's own branch points. Comment
   addresses: the both-patched.dis listing (= the Both table + 0xde8 for these functions) written as function + offset
   from each comment's own base (                 ), other cells by name (                ). Relabel data check: the
   zlib tables and descriptors the walk reads are BYTES-EQUAL / POINTERS-SAME on both images (         
                        ); every walked function is dis-EQUAL (         's defl/discmpF_ files). Proof-using pins
   (           ): 27, each the compiler's suggestion on the PRE-speed text (round dfs1). Speed edit, proof only: the
   one slow side goal (rewrite Z2Nat.id .. by ..) tries the narrowed context first, the 11-15 tactic kept as fallback
   (                  ); closed types kernel-compared against the pre-speed text (src/Kc_DF_DeflCallFbF6a.v;
                      carry rule). *)
(* RETARGET     (                               ,                         ): R1 x1 R2 x1 : the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                                  ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 8fac29ac026651d8fedfc22d4defd3dc *)
(*                    (ASan deflate side, footprint form;           item 3; shared with        's lz walks): the
   _tr_flush_block call at any lz strategy frame in the DI form, call_fb6aF, the twin of                       , over
   TreesApiF6a.tr_flush_block_run6aF. build_tree's fake frame (FrameA.fake_out L) lies outside the kit's regions Fd,
   so DI's BR half cannot stay anchored at the call's memory: the anchor and the DI base move onto the call's bytes on
   fake_out (       's DflA6a_9 re-anchor: mfrA, FAKEA, dkha_fakeA, af_fakeA, di_fakeA, copied here for a frame
   (K, FR) of any size). The write set is FfbA ++ fake_out L: the state, the pending buffer, the callee window below
   SP = sp - FR and strm->data_type. Four facts r2's lz_contract6aF does not give are Section hypotheses here or
   premises of the call (       's fit ask        /        /       ): the state's rwin, FAKEA for the stack window,
   the stack window's shadow in the footprint, trees_rod_clearA.
   F4 (unit-d, DeflBlkApiF6a r5 NARROW;           /       ): the z_stream may lie inside a live fake frame of LB.
   FAKEB takes LB, with the z_stream's row as FakeOkA.fake_okA. tfb_run9's strm->data_type row takes the same form
   (        proves TFB against it). The re-anchor is mfrSB: the call's bytes on fake_out except the z_stream's row,
   which keeps the anchor's bytes. call_fb6aF keeps the z_stream outside FfbB through TFB's (f) and lz_live's
   z_stream block, and its shadow through ssh_anchorB. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FakeOkA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* DeflCall6u's lia helper *)
Local Ltac lia_min :=
  first [ solve [ repeat match goal with H : _ \/ _ |- _ => clear H end; lia ]
        | match goal with D : _ \/ _ |- _ =>
            solve [ repeat match goal with H : _ \/ _ |- _ => tryif constr_eq H D then fail else clear H end; lia ] end
        | lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** * Memory merged on a range list (       's DflA6a_9 mfrA) *)
Fixpoint in_frbB (F : franges) (x : Z) : bool :=
  match F with [] => false | (lo, n) :: F' => ((lo <=? x) && (x <? lo + n)) || in_frbB F' x end.

Lemma in_frbB_iff : forall F x, in_frbB F x = true <-> in_franges F x.
Proof using .
  induction F as [|[lo n] F IH]; intros x; cbn [in_frbB in_franges].
  - split; [discriminate | intros []].
  - rewrite Bool.orb_true_iff, Bool.andb_true_iff, Z.leb_le, Z.ltb_lt, IH. tauto.
Qed.

(* b on F, a elsewhere *)
Definition mfrB (F : franges) (a b : word -> option byte) : word -> option byte :=
  fun x => if in_frbB F (bv_unsigned x) then b x else a x.

Lemma mfrB_out : forall F a b x, ~ in_franges F (bv_unsigned x) -> mfrB F a b x = a x.
Proof using .
  intros F a b x H. unfold mfrB. destruct (in_frbB F (bv_unsigned x)) eqn:E; [| reflexivity].
  exfalso. apply H. apply in_frbB_iff. exact E.
Qed.

Lemma mfrB_in : forall F a b x, in_franges F (bv_unsigned x) -> mfrB F a b x = b x.
Proof using . intros F a b x H. unfold mfrB. apply in_frbB_iff in H. rewrite H. reflexivity. Qed.

Lemma mfrB_agree : forall F a b, agree_out F a (mfrB F a b).
Proof using . intros F a b x H. exact (mfrB_out F a b x H). Qed.

Lemma in_franges_appB : forall (F G : franges) x, in_franges (F ++ G) x <-> in_franges F x \/ in_franges G x.
Proof using . induction F as [|[lo n] F IH]; intros G x; cbn [app in_franges]; [tauto|]. rewrite IH. tauto. Qed.

Lemma disj_appB : forall F G a n, disj_franges F a n -> disj_franges G a n -> disj_franges (F ++ G) a n.
Proof using . intros F G a n D1 D2 x Hx Hin. apply in_franges_appB in Hin as [Hin|Hin]; [exact (D1 x Hx Hin) | exact (D2 x Hx Hin)]. Qed.

Lemma disj_subB : forall F a n a' n', disj_franges F a n -> a <= a' -> a' + n' <= a + n -> disj_franges F a' n'.
Proof using . intros F a n a' n' H H1 H2 x Hx. apply H. lia. Qed.

Lemma amem_subB : forall a n a' n', amem_rng a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> amem_rng a' n'.
Proof using . unfold amem_rng. intros. lia. Qed.

(* rwin across a growth of the mapped bytes *)
Lemma rwin_growB : forall (m m' : word -> option byte) R n,
  rwin m R n -> (forall x, m x <> None -> m' x <> None) -> rwin m' R n.
Proof using .
  intros m m' R n (Ha & RLO & RHI & H1 & H2 & H3 & H4 & H4' & H5) G.
  split; [exact Ha|]. exists RLO, RHI. do 5 (split; [assumption|]).
  unfold ShadowWrA.shw, Mem.wr_at in *. destruct H5 as (Wh0 & Wh1 & Wh). split; [exact Wh0|]. split; [exact Wh1|].
  intros i Hi. exact (ShadowKitA.wmono_grow s6a_segs m m' G _ (Wh i Hi)).
Qed.

Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** * TreesApiF6a.tr_flush_block_run6aF r8 with its bufp footprint premise guarded by buf = Some (       's defect
    note         with buf = None, bufp = 0 and stored_len > 0 the r8 premise asks the null page). Text otherwise r8's,
    word for word; replaced by the official name once the fix lands. *)
(* fk_keep_out (FrameA r9): from an agreement, a weakening, a chain *)
Lemma fkk_agreeB : forall W LB (m m' : word -> option byte), agree_out W m m' -> FrameA.fk_keep_out W LB m m'.
Proof using .
  intros W LB m m' AG a Ha NW _. apply AG. change (Z_to_bv 64 a) with (Mem.wa a). rewrite Mem.wa_unsigned by lia.
  exact NW.
Qed.

Lemma fkk_weakenB : forall W W' LB (m m' : word -> option byte), FrameA.fk_keep_out W LB m m' ->
  (forall x, in_franges W x -> in_franges W' x) -> FrameA.fk_keep_out W' LB m m'.
Proof using . intros W W' LB m m' H HW a Ha NW K. apply (H a Ha); [intro Hin; exact (NW (HW _ Hin)) | exact K]. Qed.

Lemma fkk_transB : forall W LB (m1 m2 m3 : word -> option byte),
  FrameA.fk_keep_out W LB m1 m2 -> FrameA.fk_keep_out W LB m2 m3 -> FrameA.fk_keep_out W LB m1 m3.
Proof using . intros W LB m1 m2 m3 H1 H2 a Ha NW K. rewrite (H2 a Ha NW K). exact (H1 a Ha NW K). Qed.

(* r8 with line 313 guarded on buf (unit-d's r9) and, item (f) (unit-d       ), the live blocks and the fake frames'
   shadow kept outside the call's non-fake writes (the state, the pending buffer, the frame, strm's data_type) *)
Definition tfb_run9
  (AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate ->
            list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop)
  (SAFE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> option Z -> Z -> Z -> Prop) : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
         (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock)
         (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges) (mem0 mem : word -> option byte) (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (PBL : Z)
         (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word) (regs : bvmap 5 word)
         (sp : Z) (buf : option Z) (bufp stored_len last : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memset_run6aFk -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memcpy_run6aFk -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtFrameFk6a.stack_malloc_run6aPFk AHEAPa 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BRH F S p PBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges F S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL mem ds -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.BINV PBL ds -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRodA6a.trees_rod_clearA mem ->
    SAFE ds buf stored_len last ->
    0 <= last <= 1 -> 0 <= stored_len < 2 ^ 32 -> 0 < PBL ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.call_frame F mem S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) PBL sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.fb_src6a F mem p ds buf bufp stored_len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.fb_strm6a F mem S p PBL sp ds -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bufp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw stored_len ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw last -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra ->
    AHEAPa L RNG st LB mem -> (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x) ->
    (S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= S) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p + PBL <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) ->
    (* F4 (unit-d,          ;         proves it): strm->data_type apart, or inside a live fake frame of LB *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FakeOkA.fake_okA L LB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 88, 4) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
    (exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= S /\ S + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) ->
    (exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p + PBL <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) ->
    (exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 88 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 92 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) ->
    (* F4 (       's TFB r10 row,       ): every live block in the client windows *)
    (forall b, In b LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) PBL ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) PBL ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.rwin mem S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.rwin mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) PBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz mem ->
    (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a <= sp -> sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG S OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) PBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) PBL ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p) PBL)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TAB_SH_LO (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TAB_SH_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TAB_SH_LO) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.DESC_SH_LO (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.DESC_SH_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.DESC_SH_LO) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 88) 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 88)) 1 ->
    match buf with
    | None => True
    | Some _ => (stored_len <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG bufp stored_len /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG bufp stored_len)
    end ->
    exists R m',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.A6A_TR_FLUSH_BLOCK) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApi6a.BR6a F mem0 S p PBL m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_flush_block ds buf stored_len last)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 88) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_data_type (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_flush_block ds buf stored_len last)))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesRodA6a.trees_rod_clearA m' /\ AHEAPa L RNG st LB m'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a
      /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep_out [(S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p, PBL); (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a);
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p + 88, 4)] LB mem m'.

(* a shadow range of a sub-range *)
Lemma shrng_subB : forall RNG P n P' n', rng RNG (shadow_of P) (Z.of_nat (nshz P n)) -> 0 <= P <= P' -> 0 < n' ->
  P' + n' <= P + n -> rng RNG (shadow_of P') (Z.of_nat (nshz P' n')).
Proof using .
  intros RNG P n P' n' H H1 H2 H3. unfold shadow_of, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia.
  change (2 ^ 3) with 8 in *.
  rewrite Z2Nat.id in * by (Z.div_mod_to_equations; lia).
  eapply rng_sub; [exact H | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia].
Qed.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp K FR : Z) (RNG : footprint).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - FR).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
(* the frame: own frame FR, then _tr_flush_block's window (its frame, 128 on both / 112 on ASan, and build_tree's)
   inside the callee area *)
Hypothesis HKF : FR + TreesApiF6a.TFB_FRAME6a <= K.
Hypothesis HFR0 : 0 < FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* (c) of        's fit ask: the stack window's shadow in the footprint *)
Hypothesis HSHS : rng RNG (shadow_of (sp - K)) (Z.of_nat (nshz (sp - K) K)).
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Local Abbreviation GD := (DeflKit6a.GD S p zp ds sp K FR).
Local Abbreviation GDo := (DeflKit6a.GDo S p zp ds sp K FR).

Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6a ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Let HIS : rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) := dkf_imgsh _ _ _ _ _ _ _ HF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE in H.

Let GDI : forall x, in_franges GD x -> IMG6A_LO <= x < IMG6A_HI -> False := GD_img _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac mappedF i H :=
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H;
  unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Abbreviation in_GDo := (DeflKit6a.in_GDo S p zp ds sp K FR).
Local Abbreviation in_Fd := (DeflKit6a.in_Fd S p zp ds sp K).
Local Abbreviation in_GD := (DeflKit6a.in_GD S p zp ds sp K FR).

(** * The fake frame apart from the kit (       's DflA6a_9.FAKEA): in LowMem / HighMem, 8-aligned, above the image,
    apart from every region (the stack window and the input included) *)
Definition FAKEB (L : ABase.alayout) (LB : list ABase.ablock) : Prop :=
  amem_rng (ABase.al_fake L) AFake_iface.FAKESZ /\ ABase.al_fake L mod 8 = 0 /\ IMG6A_HI <= ABase.al_fake L
  /\ Forall (fun r => fst r + snd r <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= fst r)
            (DeflBlkApiF6a.zr_regions_ns K S sp p zp ds)
  (* F4 (unit-d, DeflApiF6a r5 narrow): the z_stream's row apart, or inside a live fake frame of LB *)
  /\ DeflBlkApiF6a.fake_okA L LB (p_strm p, zsl_SIZE).

(* a range apart from the fake frame, in LowMem / HighMem, is apart from fake_out *)
Lemma fake_disj_regB : forall L LB a n, FAKEB L LB -> amem_rng a n ->
  (a + n <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= a) ->
  disj_franges (FrameA.fake_out L) a n.
Proof using .
  intros L LB a n (FA & F8 & FI & _) Ha Hap y Hy Hin. unfold FrameA.fake_out in Hin. cbn [in_franges] in Hin.
  unfold shadow_of in Hin. rewrite Z.shiftr_div_pow2 in Hin by lia. change (2 ^ 3) with 8 in Hin.
  unfold amem_rng, SHB, HIGHMEM_LO, AFake_iface.FAKESZ in *.
  clear - Hy Hin FA F8 Ha Hap. Z.div_mod_to_equations. lia.
Qed.

(* ... and its shadow too *)
Lemma fake_disj_shB : forall L LB P len, FAKEB L LB -> 0 <= P -> 0 < len -> P + len <= 2 ^ 47 ->
  (P + len <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= P) ->
  disj_franges (FrameA.fake_out L) (shadow_of P) (Z.of_nat (nshz P len)).
Proof using HIS HSHS.
  intros L LB P len (FA & F8 & FI & _) HP Hl HT Hap y Hy Hin.
  assert (NE : Z.of_nat (nshz P len) = Z.shiftr (P + len - 1) 3 - Z.shiftr P 3 + 1).
  { unfold nshz. rewrite Z2Nat.id; [reflexivity|]. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    Z.div_mod_to_equations. lia. }
  rewrite NE in Hy. unfold FrameA.fake_out in Hin. cbn [in_franges] in Hin. unfold shadow_of in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  unfold amem_rng, SHB, HIGHMEM_LO, AFake_iface.FAKESZ in *.
  clear - Hy Hin FA F8 HP Hl HT Hap. Z.div_mod_to_equations. lia.
Qed.

(** * The nine regions apart from fake_out, and the nine apartness facts *)
Lemma fake_regsB : forall L LB, FAKEB L LB ->
  disj_franges (FrameA.fake_out L) (sp - K) K /\ disj_franges (FrameA.fake_out L) S ds6_SIZE
  /\ disj_franges (FrameA.fake_out L) W (2 * ws) /\ disj_franges (FrameA.fake_out L) PV (2 * ws)
  /\ disj_franges (FrameA.fake_out L) HD (2 * hs) /\ disj_franges (FrameA.fake_out L) PB PBL
  /\ disj_franges (FrameA.fake_out L) OUTB (OLEN0 + AV0)
  /\ disj_franges (FrameA.fake_out L) INP (arr_len (cs_input (ds_strm ds))).
Proof using HL.
  intros L LB HFK. pose proof HFK as (_ & _ & _ & FR9 & _).
  pose proof (zrh_band _ _ _ _ _ _ _ HL) as B. unfold zr_regions in B. unfold DeflBlkApiF6a.zr_regions_ns in FR9.
  repeat match type of B with Forall _ (_ :: _) => apply Forall_cons_iff in B; destruct B as [? B] end.
  repeat match type of FR9 with Forall _ (_ :: _) => apply Forall_cons_iff in FR9; destruct FR9 as [? FR9] end.
  cbn [fst snd] in *.
  repeat split; apply (fake_disj_regB L LB); assumption.
Qed.

Lemma fake_apartB : forall L LB, FAKEB L LB ->
  let a := ABase.al_fake L in let e := ABase.al_fake L + AFake_iface.FAKESZ in
  (sp - K + K <= a \/ e <= sp - K) /\ (S + ds6_SIZE <= a \/ e <= S) /\ (W + 2 * ws <= a \/ e <= W)
  /\ (PV + 2 * ws <= a \/ e <= PV) /\ (HD + 2 * hs <= a \/ e <= HD) /\ (PB + PBL <= a \/ e <= PB)
  /\ (OUTB + (OLEN0 + AV0) <= a \/ e <= OUTB)
  /\ (INP + arr_len (cs_input (ds_strm ds)) <= a \/ e <= INP).
Proof using .
  intros L LB HFK a e. pose proof HFK as (_ & _ & _ & FR9 & _). unfold DeflBlkApiF6a.zr_regions_ns in FR9.
  repeat match type of FR9 with Forall _ (_ :: _) => apply Forall_cons_iff in FR9; destruct FR9 as [? FR9] end.
  cbn [fst snd] in *. subst a e. repeat split; assumption.
Qed.

(* fake_disj_shB from the range's band *)
Lemma fk_shB : forall L LB P len, FAKEB L LB -> amem_rng P len -> 0 < len ->
  (P + len <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= P) ->
  disj_franges (FrameA.fake_out L) (shadow_of P) (Z.of_nat (nshz P len)).
Proof using HIS HSHS.
  intros L LB P len HFK Ha Hl Hap.
  eapply fake_disj_shB; [exact HFK | unfold amem_rng, SHB, HIGHMEM_LO in Ha; lia | exact Hl
                       | unfold amem_rng, SHB, HIGHMEM_LO in Ha; lia | exact Hap].
Qed.

(* the image is apart from fake_out *)
Lemma fake_noimgB : forall L LB x, FAKEB L LB -> in_franges (FrameA.fake_out L) x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Proof using .
  intros L LB x (FA & F8 & FI & _) Hx Hi. unfold FrameA.fake_out in Hx. cbn [in_franges] in Hx.
  unfold shadow_of in Hx. rewrite Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  unfold amem_rng, SHB, HIGHMEM_LO, IMG6A_LO, IMG6A_HI, AFake_iface.FAKESZ in *.
  clear - Hx Hi FI FA. Z.div_mod_to_equations. lia.
Qed.

(** * AF across a change on fake_out (       's DflA6a_9.af_fakeA) *)
Lemma af_fakeB : forall L LB (m m0 : word -> option byte), FAKEB L LB -> agree_out (FrameA.fake_out L) m m0 ->
  (forall x, m x <> None -> m0 x <> None) ->
  (* F4: the z_stream's shadow kept (it may sit in a live fake frame, inside fake_out) *)
  (shz0 s6a_segs m strm zsl_SIZE -> shz0 s6a_segs m0 strm zsl_SIZE) ->
  AF m -> AF m0.
Proof using HIS HSHS HWF.
  intros L LB m m0 HFK Hag G SSH (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (fake_apartB L LB HFK) as (F0 & F1 & F2 & F3 & F4 & F5 & F7 & F8). cbv zeta in F0, F1, F2, F3, F4, F5, F7, F8.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK'. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF0.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  pose proof (DeflSlow6_1_free.wf_lbs _ HWF) as Wlbs.
  unfold AF6a. split; [exact (rt_cellsA_agree _ m m0 RTC Hag (fun x Hx => fake_noimgB L LB x HFK Hx))|].
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]]]].
  - eapply shz0_agree; [exact Hag | | exact H1]. eapply fk_shB; [exact HFK | exact A1 | clear - HFK; unfold ds6_SIZE; lia | exact F1].
  - eapply shz0_agree; [exact Hag | | exact H2]. eapply fk_shB; [exact HFK | exact A2 | clear - Wws; lia | exact F2].
  - eapply shz0_agree; [exact Hag | | exact H3]. eapply fk_shB; [exact HFK | exact A3 | clear - Wws; lia | exact F3].
  - eapply shz0_agree; [exact Hag | | exact H4]. eapply fk_shB; [exact HFK | exact A4 | clear - Whs; lia | exact F4].
  - eapply shz0_agree; [exact Hag | | exact H5]. eapply fk_shB; [exact HFK | exact A5 | clear - Wlbs; lia | exact F5].
  - exact (SSH H6).
  - intros P' len' HP1 HP2 Hpos.
    eapply shz_agree; [ | exact Hpos | exact Hag | | exact (H7 P' len' HP1 HP2 Hpos)];
      [clear - A7 HP1; unfold amem_rng, SHB, HIGHMEM_LO in A7; lia |].
    eapply fk_shB; [exact HFK | eapply amem_subB; [exact A7 | exact HP1 | exact HP2 | clear - Hpos; lia] | exact Hpos
                  | clear - F7 HP1 HP2 Hpos; lia].
  - eapply stk_shz0_agree; [exact Hag | | exact H8].
    eapply fk_shB; [exact HFK | eapply amem_subB; [exact A0 | clear - HFK' HKF0; lia | clear - HFK' HKF0; lia | clear - HFK'; lia]
                  | clear - HFK'; lia | clear - F0 HKF0; lia].
  - destruct TB as (T1 & T2 & T3). pose proof HFK as (_ & _ & FI & _). unfold IMG6A_HI in FI.
    split; [|split].
    + eapply shz0_agree; [exact Hag | | exact T1].
      eapply fk_shB; [exact HFK | clear - HFK; unfold amem_rng, SHB; lia | clear - HFK; lia | left; clear - FI; lia].
    + eapply shz0_agree; [exact Hag | | exact T2].
      eapply fk_shB; [exact HFK | clear - HFK; unfold amem_rng, SHB; lia | clear - HFK; lia | left; clear - FI; lia].
    + eapply shz0_agree; [exact Hag | | exact T3].
      eapply fk_shB; [exact HFK | clear - HFK; unfold amem_rng, SHB; lia | clear - HFK; lia | left; clear - FI; lia].
  - intros P' len' HP1 HP2 Hpos.
    pose proof (WIN ltac:(clear - HP1 HP2 Hpos; lia)) as (AIN & _).
    eapply shz_agree; [ | exact Hpos | exact Hag | | exact (HI P' len' HP1 HP2 Hpos)];
      [clear - AIN HP1; unfold amem_rng, SHB, HIGHMEM_LO in AIN; lia |].
    eapply fk_shB; [exact HFK | eapply amem_subB; [exact AIN | exact HP1 | clear - HP2; lia | clear - Hpos; lia]
                  | exact Hpos | clear - F8 HP1 HP2 Hpos; lia].
  - exact (rwin_growB m m0 _ _ WW G).
  - exact (rwin_growB m m0 _ _ WPB G).
  - exact (rwin_growB m m0 _ _ WOUT G).
  - intros Hl. exact (rwin_growB m m0 _ _ (WIN Hl) G).
Qed.

(** * The kit at the new anchor m0 (       's DflA6a_9.dkha_fakeA) *)
Lemma dkha_fakeB : forall L LB m0, FAKEB L LB -> agree_out (FrameA.fake_out L) mem m0 ->
  (forall x, mem x <> None -> m0 x <> None) -> rod6a m0 ->
  (* F4: the z_stream's bytes and shadow kept (it may sit in a live fake frame, inside fake_out) *)
  (forall x : word, strm <= bv_unsigned x < strm + zsl_SIZE -> m0 x = mem x) ->
  (shz0 s6a_segs mem strm zsl_SIZE -> shz0 s6a_segs m0 strm zsl_SIZE) ->
  DKHA ROM m0 S p zp ds flush ra sp K FR.
Proof using HFR0 HIS HL HSHS HWF.
  intros L LB m0 HFK Hag G Hrod SBY SSH.
  pose proof (fake_regsB L LB HFK) as (D0 & D1 & D2 & D3 & D4 & D5 & D7 & D8).
  assert (AGS : agree_out [(0, strm); (strm + zsl_SIZE, 2 ^ 64 - (strm + zsl_SIZE))] mem m0).
  { intros x Hx. apply SBY. cbn [in_franges] in Hx. pose proof (bv_unsigned_in_range _ x) as R.
    unfold bv_modulus in R. cbn [Z.of_N] in R. lia. }
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HA as [[HL0 Hret Hzr Hfl Hwf Hrom Hroml HK] Haf Hal Hfr Hhi].
  pose proof (DeflSlow6_1_free.wf_wlen _ HWF) as Lw. pose proof (DeflSlow6_1_free.wf_plen _ HWF) as Lp.
  pose proof (DeflSlow6_1_free.wf_hlen _ HWF) as Lh. pose proof (DeflSlow6_1_free.wf_blen _ HWF) as Lb.
  pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao.
  constructor.
  - constructor.
    + destruct HL0; constructor; try assumption.
      eapply Forall_impl; [| eassumption]. intros [b k] Hb x Hx. apply G. exact (Hb x Hx).
    + exact Hret.
    + pose proof Hzr as (Zsc & Zar & Ztl & ZwA & ZpA & ZhA & ZbA & Zzs & Zzi & Zzo).
      unfold ZR6a, ds6a_windowA, ds6a_prevA, ds6a_headA, ds6a_pendA, zsl_outA6a in *.
      unfold ds6_SIZE in D1. unfold zsl_SIZE in Hstrm.
      split; [eapply dsl_scalars_agree; [exact Zsc | exact Hag | unfold dsl_SIZE; exact D1 | lia | unfold dsl_SIZE; lia]|].
      split; [eapply dsl_arrays_agree6a; [exact Zar | exact Hag | exact D1 | lia | lia]|].
      split; [exact Ztl|].
      split; [eapply cells_agree_out; [exact Hag | eapply disj_subB; [exact D2 | lia | rewrite Lw; lia] | cbn; lia | lia
                                      | rewrite Lw; lia | exact ZwA]|].
      split; [eapply cells_agree_out; [exact Hag | eapply disj_subB; [exact D3 | lia | rewrite Lp; lia] | cbn; lia | lia
                                      | rewrite Lp; lia | exact ZpA]|].
      split; [eapply cells_agree_out; [exact Hag | eapply disj_subB; [exact D4 | lia | rewrite Lh; lia] | cbn; lia | lia
                                      | rewrite Lh; lia | exact ZhA]|].
      split; [eapply cells_agree_out; [exact Hag | eapply disj_subB; [exact D5 | lia | rewrite Lb; lia] | cbn; lia | lia
                                      | rewrite Lb; lia | exact ZbA]|].
      split; [eapply zsl_scalars_agree; [exact Zzs | exact AGS | intros y Hy Hin; cbn [in_franges] in Hin;
                                          unfold zsl_SIZE in *; lia | lia | unfold zsl_SIZE; lia]|].
      split; [eapply zsl_input_agree; [exact Zzi | exact Hag | exact D8 | lia | lia]|].
      eapply cells_agree_out; [exact Hag | eapply disj_subB; [exact D7 | lia | lia] | cbn; lia | lia | lia | exact Zzo].
    + exact Hfl.
    + exact Hwf.
    + exact ((proj1 Hroml) mem m0 Hrom (fun x Hx => Hag x (fun Hin => fake_noimgB L LB _ HFK Hin Hx))).
    + exact Hroml.
    + exact HK.
  - exact (af_fakeB L LB mem m0 HFK Hag G SSH Haf).
  - exact Hal.
  - exact Hfr.
  - exact Hhi.
Qed.

(** * The call *)
Variable AHEAPa : ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate ->
                  list ABase.ablock -> (word -> option byte) -> Prop.
Hypothesis SMALLOC : BtFrameFk6a.stack_malloc_run6aPFk AHEAPa 1.
Hypothesis FREL : FrameA.fake_release_a AHEAPa.
Hypothesis AMEMSET : asan_memset_run6aFk.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis TFB : tfb_run9 AHEAPa FBSAFE.

(* what _tr_flush_block writes besides build_tree's fake frame: the state, the pending buffer, its window, data_type *)
Definition FfbB : franges :=
  [(S, ds6_SIZE); (PB, PBL); (SP - TreesApiF6a.TFB_FRAME6a, TreesApiF6a.TFB_FRAME6a); (strm + 88, 4)].

Lemma UBT_dsB : UBT S p.
Proof using HL.
  constructor; [exact (zrh_S8 _ _ _ _ _ _ _ HL) | exact (zrh_S1 _ _ _ _ _ _ _ HL) | exact (zrh_PB1 _ _ _ _ _ _ _ HL)
              | exact (zrh_W _ _ _ _ _ _ _ HL) | exact (zrh_strm1 _ _ _ _ _ _ _ HL) | exact (zrh_strm8 _ _ _ _ _ _ _ HL)].
Qed.

(* F4 (unit-d): b on the fake region but a on the z_stream (which may sit in a live fake frame), a elsewhere *)
Definition mfrSB (L : ABase.alayout) (a b : word -> option byte) : word -> option byte :=
  mfrB [(strm, zsl_SIZE)] (mfrB (FrameA.fake_out L) a b) a.

Lemma mfrSB_strm : forall L a b x, strm <= bv_unsigned x < strm + zsl_SIZE -> mfrSB L a b x = a x.
Proof using . intros L a b x H. unfold mfrSB. apply mfrB_in. cbn [in_franges]. lia. Qed.

Lemma mfrSB_out : forall L a b x, ~ (strm <= bv_unsigned x < strm + zsl_SIZE) ->
  mfrSB L a b x = mfrB (FrameA.fake_out L) a b x.
Proof using . intros L a b x H. unfold mfrSB. apply mfrB_out. cbn [in_franges]. lia. Qed.

Lemma mfrSB_agree : forall L a b, agree_out (FrameA.fake_out L) a (mfrSB L a b).
Proof using .
  intros L a b x H. destruct (Z_lt_le_dec (bv_unsigned x) strm) as [Lt|Ge].
  - rewrite mfrSB_out by lia. exact (mfrB_out _ a b x H).
  - destruct (Z_lt_le_dec (bv_unsigned x) (strm + zsl_SIZE)) as [Lt2|Ge2].
    + exact (mfrSB_strm L a b x (conj Ge Lt2)).
    + rewrite mfrSB_out by lia. exact (mfrB_out _ a b x H).
Qed.

(* F4 (unit-d): the z_stream's shadow at a re-anchor mfrSB L m0 m' (DflA6a_9.ssh_anchorA's copy, any base m0) *)
Lemma ssh_anchorB : forall L LB (W : franges) (m m' m0 : word -> option byte),
  FAKEB L LB -> amem_rng strm zsl_SIZE ->
  (forall y, shadow_of strm <= y < shadow_of strm + Z.of_nat (nshz strm zsl_SIZE) -> ~ in_franges W y) ->
  FrameA.fk_keep_out W LB m m' -> shz0 s6a_segs m strm zsl_SIZE ->
  shz0 s6a_segs m0 strm zsl_SIZE -> shz0 s6a_segs (mfrSB L m0 m') strm zsl_SIZE.
Proof using HIS HSHS.
  intros L LB W m m' m0 HFK SAM HWS HKO SZm SZmem.
  pose proof HFK as (FA & F8 & FI & _ & FOK).
  unfold DeflBlkApiF6a.fake_okA in FOK. cbn [fst snd] in FOK.
  destruct FOK as [AP|[AP|(c & A & n & Hc & A64 & N64 & AL & AH & S1 & S2)]].
  - eapply (shz0_agree _ (FrameA.fake_out L) m0); [apply mfrSB_agree | | exact SZmem].
    eapply fake_disj_shB; [exact HFK | unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia | unfold zsl_SIZE; lia
                          | unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia | left; exact AP].
  - eapply (shz0_agree _ (FrameA.fake_out L) m0); [apply mfrSB_agree | | exact SZmem].
    eapply fake_disj_shB; [exact HFK | unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia | unfold zsl_SIZE; lia
                          | unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia | right; exact AP].
  - set (sh := shadow_of strm) in *. set (ln := Z.of_nat (nshz strm zsl_SIZE)) in *.
    eapply (shz0_agree _ [(0, sh); (sh + ln, 2 ^ 64 - (sh + ln))] m);
      [| intros y Hy Hin; cbn [in_franges] in Hin; lia | exact SZm].
    intros x Hx. cbn [in_franges] in Hx. pose proof (bv_unsigned_in_range _ x) as R.
    unfold bv_modulus in R. cbn [Z.of_N] in R.
    assert (Hx' : sh <= bv_unsigned x < sh + ln) by lia.
    set (a := bv_unsigned x) in *.
    assert (NE : ln = Z.shiftr (strm + zsl_SIZE - 1) 3 - Z.shiftr strm 3 + 1).
    { subst ln. unfold nshz. rewrite Z2Nat.id; [reflexivity|]. unfold amem_rng in SAM. unfold zsl_SIZE in *.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    set (a' := 8 * (a - SHB)).
    assert (ARITH : A <= a' < A + n /\ shadow_of a' = a /\ ~ (strm <= a < strm + zsl_SIZE)
                    /\ shadow_of (ABase.al_fake L) <= a < shadow_of (ABase.al_fake L) + AFake_iface.FAKESZ / 8).
    { subst a' sh. rewrite NE in Hx'. clear - Hx' A64 N64 AL AH S1 S2 SAM F8 FA.
      unfold shadow_of, amem_rng, SHB, HIGHMEM_LO, AFake_iface.FAKESZ, zsl_SIZE in *.
      rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia. }
    destruct ARITH as (W1 & W2 & W3 & W4).
    rewrite (mfrSB_out L m0 m' x W3).
    rewrite (mfrB_in (FrameA.fake_out L) m0 m' x) by (unfold FrameA.fake_out; cbn [in_franges]; right; left; exact W4).
    rewrite <- (zw_u x). change (zw (bv_unsigned x)) with (Z_to_bv 64 a).
    apply (HKO a ltac:(lia) (HWS a Hx')). right. exists a'. split; [| symmetry; exact W2].
    exists c, A, n. split; [exact Hc| exact W1].
Qed.

Lemma call_fb6aF : forall regs m1 m X (ra' : word) (buf : option Z) (bufp len last : Z)
    (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LB : list ABase.ablock),
  DI m1 m X -> AF m -> ret_ok ra' ->
  FBSAFE X buf len last -> BINV PBL X -> 0 <= last <= 1 -> 0 <= len < 2 ^ 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  match buf with
  | None => bufp = 0
  | Some off => bufp = W + off /\ 0 <= off < 2 ^ 32 /\ (len <> 0 -> off + len <= 2 * ws)
  end ->
  (* the heap and the fake frame at the call ((e): the fake region's ablk) *)
  FAKEB L LB -> ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
  AFake_iface.afake_rng L RNG -> AHEAPa L RNG st LB m ->
  RunConst.ATOP + 4096 + K <= sp -> sp <= ABase.al_top L -> DeflBlkApiF6a.lz_live LB S p zp ds ->
  (* the ASan facts at the call r2 does not give through the kit: (a), (d), and the stack's writable shadow *)
  rwin m S dsl_SIZE -> trees_rod_clearA m -> TreesApiF6a.trees_tab_shz m ->
  ShadowWrA.stk_shw s6a_segs m SP TreesApiF6a.TFB_FRAME6a ->
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw SP -> getr regs 1 = ra' -> getr regs 4 = zw RTlsA.RATP_A ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f__tr_flush_block) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ agree_out (FrameA.fake_out L) mem (mfrSB L mem m')
    /\ (forall x, mem x <> None -> mfrSB L mem m' x <> None)
    /\ DKHA ROM (mfrSB L mem m') S p zp ds flush ra sp K FR
    /\ DeflKit6a.DI ROM (mfrSB L mem m') S p zp ds sp K FR (mfrSB L m1 m') m'
         (tr_flush_block X buf len last)
    /\ AF m' /\ AHEAPa L RNG st LB m'
    /\ agree_out (FfbB ++ FrameA.fake_out L) m m'
    /\ (forall r : reg, reg_in r TreesApiF6a.TFB_CLOB6a = false -> getr R r = getr regs r)
    /\ FrameA.fk_keep_out FfbB LB m m'.
Proof using AMEMCPY AMEMSET FREL GDI HFR0 HIS HKF HL HRL HSHS HWF SMALLOC TFB.
  intros regs m1 m X ra' buf bufp len last L st LB HDI HAF Hret Hsafe HBI Hlast Hlen Hwb Hbuf
         HFK HABLK HAFR HHEAP HATOP HTOP HLIVE HRWS HRCA HTTS HSTKW P10 P11 P12 P13 P2 P1 P4.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold dsl_pendA in Hpend. rewrite Epbl in Hpend.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (DeflSlow6_1_free.wf_lbs _ HWF) as Wlbs.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_al _ _ _ _ _ _ _ _ _ _ _ HA) as (Hs16 & HK16 & HF16).
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof (dkf_open _ _ _ _ _ _ _ HF)
    as (FI & FK & FS & FW & FP & FH & FPB & FZ & _ & FSw & FWw & FPw & FHw & FPBw & FZw & _ & FN & FNw).
  pose proof (fake_regsB L LB HFK) as (D0 & D1 & D2 & D3 & D4 & D5 & D7 & D8).
  pose proof HFK as (_ & _ & _ & _ & FOK).
  pose proof HKF as HKF'. unfold TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a in HKF'.
  unfold HIGHMEM_LO in HHI.
  (* every arithmetic step below runs on a CLEARED context: ~20 disjunctions make a bare lia explode *)
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. apartF 0%nat 6%nat A06. apartF 1%nat 6%nat A16. apartF 5%nat 6%nat A56.
  apartF 1%nat 5%nat A15. apartF 0%nat 2%nat A02. apartF 1%nat 2%nat A12. apartF 2%nat 5%nat A25. apartF 2%nat 6%nat A26.
  mappedF 6%nat M6.
  set (F := FfbB ++ FrameA.fake_out L).
  assert (HFF : forall x, in_franges F x <-> in_franges FfbB x \/ in_franges (FrameA.fake_out L) x)
    by (intros x; apply in_franges_appB).
  assert (HFb : forall x, in_franges FfbB x ->
            (S <= x < S + 5968) \/ (PB <= x < PB + PBL) \/ (sp - FR - TreesApiF6a.TFB_FRAME6a <= x < sp - FR)
            \/ (strm + 88 <= x < strm + 92)).
  (* both (            ): the callee window by its laid name, TFB_FRAME6a = 128 + BT_FRAME6a = 4736 on both (ASan's
     literal 4720 summed the ASan _tr_flush_block frame 112;           's callee-window              ) *)
  { intros x Hx. unfold FfbB, ds6_SIZE, TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a in Hx |- *. cbn in Hx.
    clear - Hx. lia. }
  unfold TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a in HFb.
  (* the premises of the contract *)
  assert (HBRH : BRH F S p PBL).
  { unfold BRH, dsl_SIZE. split; [clear - HS; lia|]. split; [clear - HPB; lia|]. split; [clear - A15; lia|].
    split; [intros x Hx; apply HFF; left; unfold FfbB, ds6_SIZE; cbn; clear - Hx; lia|].
    split; [intros x Hx; apply HFF; left; unfold FfbB, ds6_SIZE; cbn; clear - Hx; lia|].
    split; [intros x Hx; apply HFF; left; unfold FfbB, ds6_SIZE; cbn; clear - Hx; lia|].
    intros x Hx; apply HFF; left; unfold FfbB; cbn; clear - Hx; lia. }
  assert (HFS : sub_franges F S dsl_SIZE)
    by (intros x Hx; apply HFF; left; unfold FfbB, ds6_SIZE, dsl_SIZE in *; cbn; clear - Hx; lia).
  assert (Hcf : call_frame F m S PB PBL SP TreesApiF6a.TFB_FRAME6a).
  { unfold call_frame, TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a, dsl_SIZE.
    split; [clear - Hsp HKF' HFR0; lia|].
    split; [intros x Hx; apply HFF; left; unfold FfbB, TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a; cbn;
            clear - Hx; lia|].
    split; [intros x Hx; apply MF; clear - Hx HKF' HFR0; lia|].
    split; [clear - A01 HKF' HFR0; lia | clear - A05 HKF' HFR0; lia]. }
  assert (Hsrc : TreesApiF6a.fb_src6a F m p X buf bufp len).
  { unfold TreesApiF6a.fb_src6a. destruct buf as [off|]; [|exact Hbuf]. destruct Hbuf as (Hbp & Ho & Hrest).
    split; [exact Hbp|]. split; [clear - Hbp Ho HW Wws; lia|]. intros Hnz. pose proof (Hrest Hnz) as Hol'.
    split; [clear - Ho; lia|]. split; [rewrite Lw; clear - Hol'; lia|]. split; [exact Cw|].
    split; [intros j Hj; apply Hwb; clear - Hj Hol' Ho; lia|].
    split; [clear - HW; lia|]. split; [rewrite Lw; clear - HW; lia|].
    split.
    { rewrite Lw. apply disj_appB.
      - unfold FfbB, ds6_SIZE, TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a.
        intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin;
          [clear - Hx Hin A12 | clear - Hx Hin A25 | clear - Hx Hin A02 HKF' HFR0 | clear - Hx Hin A26]; lia.
      - exact D2. }
    split; [rewrite Lw; exact H2 | rewrite Lw; exact WW]. }
  assert (Hstrm' : TreesApiF6a.fb_strm6a F m S p PBL SP X).
  { unfold TreesApiF6a.fb_strm6a, TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a, dsl_SIZE.
    split; [exact (zsl_data_type s6a_segs _ _ _ _ _ Zs)|].
    split; [clear - Hstrm; lia|]. split; [clear - Hstrm; lia|].
    split; [intros x Hx; apply HFF; left; unfold FfbB; cbn; clear - Hx; lia|].
    split; [intros x Hx; apply HGR; apply M6; clear - Hx; lia|].
    split; [clear - A16; lia|]. split; [clear - A56; lia|]. split; [clear - A06 HKF' HFR0; lia|].
    split; [eapply shz0_sub; [exact H6 | clear - Hstrm; lia | lia | unfold zsl_SIZE; lia | lia]|].
    eapply amem_subB; [exact A6 | lia | unfold zsl_SIZE; lia | lia]. }
  assert (HFI : forall x, in_franges F x -> ~ (IMG6A_LO <= x < IMG6A_HI)).
  { intros x Hx Hi. apply HFF in Hx. destruct Hx as [Hx|Hx].
    - apply (GDI x); [apply in_GD; apply HFb in Hx; clear - Hx HKF' HFR0; lia | exact Hi].
    - exact (fake_noimgB L LB x HFK Hx Hi). }
  (* the rest of the contract's premises *)
  pose proof (fake_apartB L LB HFK) as (_ & FA1 & _ & _ & _ & FA5 & _ & _). cbv zeta in FA1, FA5.
  destruct HLIVE as [HLIVE LBA]. unfold DeflBlkApiF6a.lz_wregions in HLIVE.
  apply Forall_cons_iff in HLIVE as [LvS HLIVE]. apply Forall_cons_iff in HLIVE as [_ HLIVE].
  apply Forall_cons_iff in HLIVE as [_ HLIVE]. apply Forall_cons_iff in HLIVE as [_ HLIVE].
  apply Forall_cons_iff in HLIVE as [LvB HLIVE]. apply Forall_cons_iff in HLIVE as [LvZ _].
  cbn [fst snd] in LvS, LvB, LvZ.
  assert (BkS : exists b, In b LB /\ ABase.ab_addr b <= S /\ S + dsl_SIZE <= ABase.ab_addr b + ABase.ab_size b)
    by (destruct LvS as [E|E]; [unfold dsl_SIZE in E; lia | exact E]).
  assert (BkB : exists b, In b LB /\ ABase.ab_addr b <= PB /\ PB + PBL <= ABase.ab_addr b + ABase.ab_size b)
    by (destruct LvB as [E|E]; [clear - E Wlbs; lia | exact E]).
  assert (BkZ : exists b, In b LB /\ ABase.ab_addr b <= strm + 88 /\ strm + 92 <= ABase.ab_addr b + ABase.ab_size b).
  { destruct LvZ as [E|(b & Hb & B1 & B2)]; [unfold zsl_SIZE in E; lia|].
    exists b. split; [exact Hb|]. unfold zsl_SIZE in B2. split; lia. }
  pose proof RTC as (Hsb & _).
  assert (Hmi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs m) by exact ((proj2 HRL) m HRD).
  assert (Hstkz : stk_shz0 s6a_segs m SP TreesApiF6a.TFB_FRAME6a).
  { unfold StackA.stk_shz0 in *. unfold TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a.
    eapply shz0_sub; [exact H8 | clear - HHI; lia | clear - HKF'; lia | clear - HKF' HFR0; lia | lia]. }
  assert (Hamf : amem_rng (SP - TreesApiF6a.TFB_FRAME6a) TreesApiF6a.TFB_FRAME6a).
  { unfold TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a.
    eapply amem_subB; [exact A0 | clear - HKF'; lia | clear - HKF' HFR0; lia | lia]. }
  assert (Rfr : rng RNG (SP - TreesApiF6a.TFB_FRAME6a) TreesApiF6a.TFB_FRAME6a).
  { unfold TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a.
    eapply rng_sub; [exact FK | clear - HKF'; lia | clear - HKF' HFR0; lia]. }
  assert (Rfs : rng RNG (shadow_of (SP - TreesApiF6a.TFB_FRAME6a))
                  (Z.of_nat (nshz (SP - TreesApiF6a.TFB_FRAME6a) TreesApiF6a.TFB_FRAME6a))).
  { unfold TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a.
    eapply shrng_subB; [exact HSHS | clear - HHI HKF'; lia | lia | clear - HKF' HFR0; lia]. }
  assert (RSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)))
    by exact (wsr_shzK RNG S ds6_SIZE ltac:(lia) ltac:(unfold ds6_SIZE; lia) FSw).
  assert (RPs : rng RNG (shadow_of PB) (Z.of_nat (nshz PB PBL)))
    by exact (wsr_shzK RNG PB PBL ltac:(lia) ltac:(clear - Wlbs; lia) FPBw).
  assert (Rtab : rng RNG TreesApiF6a.TAB_SH_LO (TreesApiF6a.TAB_SH_HI - TreesApiF6a.TAB_SH_LO)).
  { eapply rng_sub; [exact HIS | ..]; unfold TreesApiF6a.TAB_SH_LO, TreesApiF6a.TAB_SH_HI, shadow_of;
      vm_compute; intro Hc; discriminate Hc. }
  assert (Rdesc : rng RNG TreesApiF6a.DESC_SH_LO (TreesApiF6a.DESC_SH_HI - TreesApiF6a.DESC_SH_LO)).
  { eapply rng_sub; [exact HIS | ..]; unfold TreesApiF6a.DESC_SH_LO, TreesApiF6a.DESC_SH_HI, shadow_of;
      vm_compute; intro Hc; discriminate Hc. }
  assert (Rz88 : rng RNG (strm + 88) 4) by (eapply rng_sub; [exact FZ | lia | unfold zsl_SIZE; lia]).
  assert (Rz88s : rng RNG (shadow_of (strm + 88)) 1).
  { pose proof (wsr_shzK RNG strm zsl_SIZE ltac:(lia) ltac:(unfold zsl_SIZE; lia) FZw) as Hz.
    pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as Z8.
    unfold shadow_of, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
    rewrite Z2Nat.id in Hz by (unfold zsl_SIZE; first [ (clear - Z8 Hstrm; Z.div_mod_to_equations; lia) | (Z.div_mod_to_equations; lia) ]).
    eapply rng_sub; [exact Hz | | ]; unfold zsl_SIZE; clear - Z8 Hstrm; Z.div_mod_to_equations; lia. }
  assert (Rbuf : match buf with
                 | None => True
                 | Some _ => (len <> 0 -> rng RNG bufp len /\ win_shad_rng RNG bufp len)
                 end).
  { destruct buf as [off|]; [|exact I]. destruct Hbuf as (Hbp & Ho & Hrest). intros Hnz.
    pose proof (Hrest Hnz) as Hol'. subst bufp.
    split; [eapply rng_sub; [exact FW | clear - Ho; lia | clear - Ho Hol'; lia]
           | eapply wsr_subK; [exact FWw | clear - HW Ho; lia | clear - Hlen; lia | clear - Ho Hol'; lia]]. }
  (* the call *)
  destruct (TFB RNG L st LB F m m S p PBL X ra' regs SP buf bufp len last AMEMSET AMEMCPY SMALLOC FREL
              HBRH HFS Hret
              (BR_self s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc _ F _ _ _ _ _ _ HB)
              HBI HRCA Hsafe Hlast Hlen ltac:(clear - Wlbs; lia) Hcf Hsrc Hstrm' UBT_dsB P10 P11 P12 P13 P2 P1
              HHEAP ltac:(intros x Hx; apply HFF; right; exact Hx)
              ltac:(clear - FA1; unfold dsl_SIZE, ds6_SIZE in *; lia) ltac:(clear - FA5; lia)
              (FakeOkA.fake_okA_sub L LB strm zsl_SIZE (strm + 88) 4 FOK ltac:(lia) ltac:(unfold zsl_SIZE; lia) ltac:(lia))
              HABLK P4 BkS BkB BkZ LBA
              RTC Hmi Hsb H1 H5 A1 A5 HRWS WPB HTTS HFI Hstkz HSTKW Hamf
              ltac:(clear - HATOP HKF'; unfold TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a; lia)
              ltac:(clear - HTOP HFR0; lia)
              FI Rfr Rfs FS RSs FSw FPB FPBw RPs HAFR Rtab Rdesc Rz88 Rz88s Rbuf)
    as (R & m' & Hms & HB' & Cdt' & HRCA' & HHEAP' & HSTK' & Hfr & HFKK).
  replace (zw TreesApiF6a.A6A_TR_FLUSH_BLOCK) with ((waddr! AddrAU.f__tr_flush_block) : word) in Hms
    by (apply bv_eq; reflexivity).
  pose proof HB' as (Hsc' & Har' & Hlens' & Hpend' & Epbl' & Hag & MS' & MP' & HGR').
  (* the re-anchor: M0 / M1 take the call's bytes on fake_out *)
  assert (NOT : forall x : word, ~ in_franges FfbB (bv_unsigned x) ->
                  in_frbB (FrameA.fake_out L) (bv_unsigned x) = false -> m' x = m x).
  { intros x H1x H2x. apply Hag. intros Hin. apply HFF in Hin as [Hin|Hin]; [exact (H1x Hin)|].
    apply in_frbB_iff in Hin. rewrite Hin in H2x. discriminate. }
  assert (HFd : forall x, in_franges FfbB x -> in_franges (DeflKit6a.Fd S p zp ds sp K) x).
  { intros x Hx. apply in_Fd. apply HFb in Hx. cbv [ds6_SIZE dsl_SIZE zsl_SIZE].
    clear - Hx HKF' HFR0. lia. }
  assert (HFo : forall x, in_franges FfbB x -> in_franges (GDo (ds_strm X)) x).
  { intros x Hx. apply in_GDo. apply HFb in Hx. cbv [ds6_SIZE dsl_SIZE zsl_SIZE].
    clear - Hx HKF' HFR0. lia. }
  assert (G0 : forall x, mem x <> None -> mfrSB L mem m' x <> None).
  { intros x Hx. unfold mfrSB, mfrB. destruct (in_frbB [(strm, zsl_SIZE)] _); [exact Hx|].
    destruct (in_frbB _ _); [apply HGR', HGR0, Hx | exact Hx]. }
  assert (G1 : forall x, mfrSB L mem m' x <> None -> m' x <> None).
  { intros x Hx. unfold mfrSB, mfrB in Hx. destruct (in_frbB [(strm, zsl_SIZE)] _); [apply HGR', HGR0, Hx|].
    destruct (in_frbB _ _); [exact Hx | apply HGR', HGR0, Hx]. }
  pose proof (zrh_rod _ _ _ _ _ _ _ HL) as Hrod0.
  pose proof (trees_rod_clearA_6a m' HRCA') as Hrod'.
  assert (HrodM0 : rod6a (mfrSB L mem m')).
  { unfold rod6a, trees_rod_clear6a, trees_rod_clear, rom_clear in *.
    destruct Hrod0 as [R1 R2]. destruct Hrod' as [R1' R2'].
    split; intros x Hx; unfold mfrSB, mfrB.
    - destruct (in_frbB [(strm, zsl_SIZE)] (bv_unsigned x)); [apply R1; exact Hx|].
      destruct (in_frbB (FrameA.fake_out L) (bv_unsigned x)); [apply R1' | apply R1]; exact Hx.
    - destruct (in_frbB [(strm, zsl_SIZE)] (bv_unsigned x)); [apply R2; exact Hx|].
      destruct (in_frbB (FrameA.fake_out L) (bv_unsigned x)); [apply R2' | apply R2]; exact Hx. }
  (* F4: the call's (f) over FfbB; with lz_live's z_stream block, the z_stream's bytes outside FfbB are kept (it may sit
     in a live fake frame, inside fake_out) *)
  assert (HFKK' : FrameA.fk_keep_out FfbB LB m m').
  { eapply fkk_weakenB; [exact HFKK|]. intros x Hx. unfold FfbB, ds6_SIZE, dsl_SIZE in *. cbn [in_franges] in *.
    clear - Hx. lia. }
  assert (HagZ : agree_out (FfbB ++ [(0, strm); (strm + zsl_SIZE, 2 ^ 64 - (strm + zsl_SIZE))]) m m').
  { intros x Hx. pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx. cbn [Z.of_N] in Rx.
    set (a := bv_unsigned x) in *.
    assert (Hs : strm <= a < strm + zsl_SIZE).
    { destruct (Z_lt_le_dec a strm) as [Lt|Ge].
      - exfalso. apply Hx. apply in_franges_appB. right. cbn [in_franges]. lia.
      - destruct (Z_lt_le_dec a (strm + zsl_SIZE)) as [Lt2|Ge2]; [lia|].
        exfalso. apply Hx. apply in_franges_appB. right. cbn [in_franges]. lia. }
    rewrite <- (zw_u x). change (zw (bv_unsigned x)) with (Z_to_bv 64 a).
    apply HFKK'; [lia | intro Hin; apply Hx; apply in_franges_appB; left; exact Hin|].
    left. destruct LvZ as [E|(b & Hb & B1 & B2)]; [unfold zsl_SIZE in E; lia|].
    exists b. split; [exact Hb|]. lia. }
  (* the z_stream's shadow is apart from FfbB (all of it in LowMem / HighMem) *)
  assert (HWS : forall y, shadow_of strm <= y < shadow_of strm + Z.of_nat (nshz strm zsl_SIZE) -> ~ in_franges FfbB y).
  { intros y Hy Hin. apply HFb in Hin.
    assert (BAND : SHB <= y < HIGHMEM_LO).
    { clear - Hy A6. unfold amem_rng, shadow_of, nshz, SHB, HIGHMEM_LO, zsl_SIZE in *.
      rewrite ?Z2Nat.id in Hy by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      rewrite !Z.shiftr_div_pow2 in Hy by lia. change (2 ^ 3) with 8 in Hy. Z.div_mod_to_equations. lia. }
    unfold amem_rng, SHB, HIGHMEM_LO in A0, A1, A5, A6, BAND. unfold ds6_SIZE, zsl_SIZE in *.
    clear - Hin BAND A0 A1 A5 A6 HKF' HFR0. lia. }
  assert (SSH0 : shz0 s6a_segs mem strm zsl_SIZE -> shz0 s6a_segs (mfrSB L mem m') strm zsl_SIZE)
    by exact (ssh_anchorB L LB FfbB m m' mem HFK A6 HWS HFKK' H6).
  exists R, m'. split; [exact Hms|].
  split; [apply mfrSB_agree|]. split; [exact G0|].
  split; [exact (dkha_fakeB L LB _ HFK (mfrSB_agree _ _ _) G0 HrodM0 (fun x H => mfrSB_strm L mem m' x H) SSH0)|].
  split.
  { (* DI at the new anchor, base M1 *)
    pose proof (tfb_io X buf len last) as EIO. unfold ds_io, cs_io in EIO.
    injection EIO as Ein' Eni' Eai' Eor' Eao' Eti' Eto' Emsg' Eadl'.
    pose proof (tfb_sizes X buf len last) as Esz. unfold ds_sizes in Esz. injection Esz as Esz1 Esz2 Esz3.
    unfold DeflKit6a.DI. split; [|split].
    - unfold BR. split; [exact Hsc'|]. split; [exact Har'|]. split; [exact Hlens'|]. split; [exact Hpend'|].
      split; [exact Epbl'|].
      split.
      { intros x Hx.
        rewrite mfrSB_out by (intros HSt; apply Hx; apply in_Fd; unfold zsl_SIZE in HSt; clear - HSt; lia).
        unfold mfrB. destruct (in_frbB (FrameA.fake_out L) (bv_unsigned x)) eqn:E; [reflexivity|].
        rewrite (NOT x (fun Hin => Hx (HFd _ Hin)) E). exact (HagF x Hx). }
      split; [exact MS'|]. split; [exact MP'|]. exact G1.
    - rewrite tfb_window, tfb_prev, tfb_head. unfold DeflKit6a.RZ.
      apartF 1%nat 3%nat A13. apartF 3%nat 5%nat A35. apartF 0%nat 3%nat A03. apartF 3%nat 6%nat A36.
      apartF 1%nat 4%nat A14. apartF 4%nat 5%nat A45. apartF 0%nat 4%nat A04. apartF 4%nat 6%nat A46.
      split.
      { eapply cells_agree_out; [exact Hag | | cbn; lia | lia | rewrite Lw; clear - HW; lia | exact Cw].
        rewrite Lw. apply disj_appB; [| eapply disj_subB; [exact D2 | lia | lia]].
        unfold FfbB, ds6_SIZE, TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a.
        intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin;
          [clear - Hx Hin A12 | clear - Hx Hin A25 | clear - Hx Hin A02 HKF' HFR0 | clear - Hx Hin A26]; lia. }
      split.
      { eapply cells_agree_out; [exact Hag | | cbn; lia | lia | rewrite Lp; clear - HPV; lia | exact Cp].
        rewrite Lp. apply disj_appB; [| eapply disj_subB; [exact D3 | lia | lia]].
        unfold FfbB, ds6_SIZE, TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a.
        intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin;
          [clear - Hx Hin A13 | clear - Hx Hin A35 | clear - Hx Hin A03 HKF' HFR0 | clear - Hx Hin A36]; lia. }
      split.
      { eapply cells_agree_out; [exact Hag | | cbn; lia | lia | rewrite Lh; clear - HHD; lia | exact Ch].
        rewrite Lh. apply disj_appB; [| exact D4].
        unfold FfbB, ds6_SIZE, TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a.
        intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin;
          [clear - Hx Hin A14 | clear - Hx Hin A45 | clear - Hx Hin A04 HKF' HFR0 | clear - Hx Hin A46]; lia. }
      split.
      { rewrite tfb_strm_eq. unfold zsl_scalars. rewrite <- zsl_vals_data_type.
        (* F4: over HagZ (the z_stream may sit in a live fake frame, inside fake_out) *)
        eapply (fields_agree_field s6a_segs (FfbB ++ [(0, strm); (strm + zsl_SIZE, 2 ^ 64 - (strm + zsl_SIZE))]) m m'
                  strm zsl_layout (zsl_vals zp S (ds_strm X)) zsl_SIZE 11 88 4%nat);
          [exact Zs | reflexivity | vm_compute; reflexivity | exact zsl_layout_within | exact HagZ | | exact Cdt'
          | clear - Hstrm; lia | unfold zsl_SIZE; clear - Hstrm; lia].
        intros x Hin Hx. apply in_franges_appB in Hin as [Hin|Hin].
        - unfold FfbB, ds6_SIZE, TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a in Hin. unfold zsl_SIZE in Hx.
          destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]];
            [clear - Hx Hin A16 | clear - Hx Hin A56 | clear - Hx Hin A06 HKF' HFR0 | clear - Hx Hin]; lia.
        - exfalso. cbn [in_franges] in Hin. clear - Hx Hin. lia. }
      apartF 1%nat 8%nat A18. apartF 5%nat 8%nat A58. apartF 0%nat 8%nat A08. apartF 6%nat 8%nat A68.
      apartF 1%nat 7%nat A17. apartF 5%nat 7%nat A57. apartF 0%nat 7%nat A07. apartF 6%nat 7%nat A67.
      split.
      { unfold zsl_input in *. rewrite Ein', Ein in *.
        eapply cells_agree_out; [exact Hag | | cbn; lia | lia | lia | exact Zi].
        apply disj_appB; [| eapply disj_subB; [exact D8 | lia | lia]].
        unfold FfbB, ds6_SIZE, TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a.
        intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin;
          [clear - Hx Hin A18 | clear - Hx Hin A58 | clear - Hx Hin A08 HKF' HFR0
          | clear - Hx Hin A68; unfold zsl_SIZE in *]; lia. }
      split.
      { unfold zsl_outA6a, cs_output in *. rewrite Eor'.
        eapply cells_agree_out; [exact Hag | | cbn; lia | lia | lia | exact Zo].
        apply disj_appB; [| eapply disj_subB; [exact D7 | lia | clear - Eout Hao; lia]].
        unfold FfbB, ds6_SIZE, TreesApiF6a.TFB_FRAME6a, TreesApiF6a.BT_FRAME6a.
        intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin;
          [clear - Hx Hin A17 Eout Hao | clear - Hx Hin A57 Eout Hao | clear - Hx Hin A07 HKF' HFR0 Eout Hao
          | clear - Hx Hin A67 Eout Hao; unfold zsl_SIZE in *]; lia. }
      split.
      { unfold DeflKit6a.RZmisc. split; [exact Hrod'|].
        split; [refine (rom_agree6a ROM F m m' HRL HRD Hag _); exact HFI|].
        split.
        { unfold DeflKit6a.GDo in *. rewrite Eor'. intros x Hx.
          rewrite mfrSB_out by (intros HSt; apply Hx; cbn [in_franges]; lia). unfold mfrB.
          destruct (in_frbB (FrameA.fake_out L) (bv_unsigned x)) eqn:E; [reflexivity|].
          rewrite (NOT x (fun Hin => Hx (HFo _ Hin)) E). exact (HAG x Hx). }
        split; [intros x Hx; apply HGR'; apply MF; exact Hx|].
        intros x Hx. unfold mfrSB, mfrB in Hx. destruct (in_frbB [(strm, zsl_SIZE)] _); [apply HGR', HGR, Hx|].
        destruct (in_frbB _ _); [exact Hx | apply HGR', HGR, Hx]. }
      unfold DeflKit6a.CST. rewrite Ein', Eor', Eao'. exact HC.
    - rewrite Esz1, Esz2, Esz3. exact (conj Ews (conj Ehs Elbs)). }
  split.
  { (* AF: fake_out (but the z_stream's row) by af_fakeB, then FfbB by AF_agree_gen *)
    assert (Hag1 : agree_out FfbB (mfrSB L m m') m').
    { intros x Hx.
      assert (OUT : ~ (strm <= bv_unsigned x < strm + zsl_SIZE) -> m' x = mfrSB L m m' x).
      { intros NS. rewrite (mfrSB_out L m m' x NS). unfold mfrB.
        destruct (in_frbB (FrameA.fake_out L) (bv_unsigned x)) eqn:E; [reflexivity|]. exact (NOT x Hx E). }
      destruct (Z_lt_le_dec (bv_unsigned x) strm) as [Lt|Ge]; [apply OUT; lia|].
      destruct (Z_lt_le_dec (bv_unsigned x) (strm + zsl_SIZE)) as [Lt2|Ge2]; [|apply OUT; lia].
      rewrite (mfrSB_strm L m m' x (conj Ge Lt2)). apply HagZ.
      intros Hin. apply in_franges_appB in Hin as [Hin|Hin]; [exact (Hx Hin)|]. cbn [in_franges] in Hin. lia. }
    assert (Gm : forall x, m x <> None -> mfrSB L m m' x <> None).
    { intros x Hx. unfold mfrSB, mfrB. destruct (in_frbB [(strm, zsl_SIZE)] _); [exact Hx|].
      destruct (in_frbB _ _); [apply HGR', Hx | exact Hx]. }
    pose proof (af_fakeB L LB m _ HFK (mfrSB_agree _ _ _) Gm (ssh_anchorB L LB FfbB m m' m HFK A6 HWS HFKK' H6) HAF)
      as HAF1.
    apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA FfbB _ m' HAF1 Hag1).
    - intros x Hx. apply HFb in Hx. unfold amem_rng, SHB, HIGHMEM_LO in A0, A1, A5, A6.
      unfold SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in *. clear - Hx A0 A1 A5 A6 HKF' HFR0. lia.
    - intros x Hx Hi. apply (GDI x); [apply in_GD; apply HFb in Hx; clear - Hx HKF' HFR0; lia | exact Hi]. }
  split; [exact HHEAP'|]. split; [exact Hag|]. split; [exact Hfr|]. exact HFKK'.
Qed.

End Walk.
End FXG.
