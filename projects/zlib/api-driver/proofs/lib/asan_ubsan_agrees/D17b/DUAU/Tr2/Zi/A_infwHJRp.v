(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_infwHJRp.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*              (inflate() G6 the header layer, H4,           ): infw_jrHA (H-R's machine half) from the J6A legs and
   the two bridges, g-residue's A_infwJRp at hp <> 0. From A_INFLATE: InflA_CallE.inf_entryA to __asan_stack_malloc_0's
   return; there ENT-H (A_infwHJRe, Section hypothesis ENTH) gives the J6A world at v = infw_cvAh .. hp, the head-erased
   twin and the record's buffer addresses hb; InflA_CallHh.inflate_callAh runs H1's header loop (Section hypothesis
   LOOPH) to inflate's return; EXT-H (A_infwHJRx, Section hypothesis EXTH) gives infw_jrHA's post. The keep clause
   spares the final record's footprint, so it is read through a patched memory (patchA: the entry memory on the
   record, the exit memory elsewhere) that meets case R's keep_clA, and keep_extA / flags_extA apply unchanged; the
   record lies in the entry record's ranges (hfpA6_in_ranges) and off the fake region's fixed bytes (FBLK).
   rT (          ,                  (1)): the loop hypothesis is the crc tables' T-variant, LOOPHT
   (InflArmT6a.hloop_stmtAT r1); InflA_CallGh feeds its KEEP premise from ENT-H's KEEP clause. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateHead GzHeader InflateCarDef.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwJR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwJRe. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwJRx. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts Prog InflateIeq InflateInvCall InflatePadOk
  InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require RegsFull BridgeKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_LvR5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallE. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallAh. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallHh. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdLoopATH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHPA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHPtop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRe. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRx.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePHead InflateInvC InflateInvApi InflatePadObliv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
#[local] Set Keyed Unification.   (*                   , as in the placed A twin                            (the AU                  sets it #[local]) *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0)).

(** ** the record's footprint as a boolean, and the patched memory *)
Definition obuf_inAb (p : Z) (o : option (list Z)) (x : Z) : bool :=
  match o with Some l => (p <=? x) && (x <? p + zlength l) | None => false end.
Definition hfpA6b (H : Z) (hb : InflHdSA.hbufsA) (g : gz_header) (x : Z) : bool :=
  ((H <=? x) && (x <? H + 80)) || obuf_inAb (InflHdSA.hba_x hb) (gzh_extra g) x
  || obuf_inAb (InflHdSA.hba_n hb) (gzh_name g) x || obuf_inAb (InflHdSA.hba_c hb) (gzh_comment g) x.

Lemma obuf_inAb_spec : forall p o x, obuf_inAb p o x = true <-> InflHdSA.obuf_inA p o x.
Proof.
  intros p [l|] x; cbn [obuf_inAb InflHdSA.obuf_inA]; [| split; [discriminate | intros []]].
  rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. reflexivity.
Qed.

Lemma hfpA6b_spec : forall H hb g x, hfpA6b H hb g x = true <-> InflHdSA.hfpA6 H hb g x.
Proof.
  intros H hb g x. unfold hfpA6b, InflHdSA.hfpA6.
  rewrite !Bool.orb_true_iff, Bool.andb_true_iff, Z.leb_le, Z.ltb_lt, !obuf_inAb_spec.
  tauto.
Qed.

(** the exit memory off the record, the entry memory on it *)
Definition patchA (H : Z) (hb : InflHdSA.hbufsA) (g : gz_header) (m M : word -> option byte) : word -> option byte :=
  fun x => if hfpA6b H hb g (bv_unsigned x) then m x else M x.

Lemma in_franges_app : forall F1 F2 x,
  MemRel.in_franges (F1 ++ F2) x <-> MemRel.in_franges F1 x \/ MemRel.in_franges F2 x.
Proof.
  induction F1 as [|[a n] F1 IH]; intros F2 x; cbn [app MemRel.in_franges]; [tauto|]. rewrite IH. tauto.
Qed.

(** the record (at the entry's buffer addresses) lies in the DSL record's ranges *)
Lemma hfpA6_in_ranges : forall HA id H hb g x, HA id = Some H -> A_infwHJRe.hb_ofA HA id g hb ->
  InflHdSA.hfpA6 H hb g x -> MemRel.in_franges (ZtRepA.head_rangesA HA (id, g)) x.
Proof.
  intros HA id H hb g x EH (BX & BN & BC) Hx. unfold ZtRepA.head_rangesA. cbv beta iota. rewrite EH.
  rewrite !in_franges_app. cbn [MemRel.in_franges].
  destruct Hx as [Hx|[Hx|[Hx|Hx]]].
  - left. left. change (Z.of_N SIZEOF_gz_header) with 80. exact Hx.
  - right. left. destruct (gzh_extra g) as [l|]; [| destruct Hx]. cbn [ZtRepA.obuf_ptrA InflHdSA.obuf_inA] in BX, Hx.
    unfold ZtRepA.obuf_rangeA. rewrite BX. cbn [MemRel.in_franges]. left. unfold zlength in Hx. exact Hx.
  - right. right. left. destruct (gzh_name g) as [l|]; [| destruct Hx].
    cbn [ZtRepA.obuf_ptrA InflHdSA.obuf_inA] in BN, Hx.
    unfold ZtRepA.obuf_rangeA. rewrite BN. cbn [MemRel.in_franges]. left. unfold zlength in Hx. exact Hx.
  - right. right. right. destruct (gzh_comment g) as [l|]; [| destruct Hx].
    cbn [ZtRepA.obuf_ptrA InflHdSA.obuf_inA] in BC, Hx.
    unfold ZtRepA.obuf_rangeA. rewrite BC. cbn [MemRel.in_franges]. left. unfold zlength in Hx. exact Hx.
Qed.

(** EXT's KEEP through the patched memory: the record's bytes join the object writes *)
Lemma keep_out_patchA : forall (objs RG : list (Z * Z)) L0 (m' M' : word -> option byte) H hb g',
  FrameA.fk_keep_out objs L0 m' (patchA H hb g' m' M') ->
  (forall x, InflHdSA.hfpA6 H hb g' x -> MemRel.in_franges RG x) ->
  FrameA.fk_keep_out (objs ++ RG) L0 m' M'.
Proof.
  intros objs RG L0 m' M' H hb g' K SUB a Ha HnW HB.
  rewrite in_franges_app in HnW.
  pose proof (K a Ha (fun X => HnW (or_introl X)) HB) as E. unfold patchA in E.
  rewrite (wa_unsigned a Ha) in E.
  destruct (hfpA6b H hb g' a) eqn:EB; [| exact E].
  exfalso. apply HnW. right. apply SUB. apply hfpA6b_spec. exact EB.
Qed.

(** EXT's FLAGS through the patched memory: the record is off the fake region's fixed bytes *)
Section FPA.
Context {rc : runConstT}.
Lemma flags_patchA : forall L (m' M' : word -> option byte) H hb g',
  A_infwX1.fgeoA L ->
  (forall x, InflHdSA.hfpA6 H hb g' x ->
     ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 88 <= x
        < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864)) ->
  (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 88 <= a
             < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 97 ->
     patchA H hb g' m' M' (wa a) = m' (wa a)) ->
  (forall c pos, 0 <= c < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FK_NCLS ->
     0 <= pos < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_nframes c ->
     patchA H hb g' m' M' (wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_flag L c pos))
     = m' (wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_flag L c pos))) ->
  (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 88 <= a
             < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 97 -> M' (wa a) = m' (wa a))
  /\ (forall c pos, 0 <= c < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FK_NCLS ->
        0 <= pos < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_nframes c ->
        M' (wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_flag L c pos))
        = m' (wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_flag L c pos))).
Proof.
  intros L m' M' H hb g' (FKB & FKT) AP PM PF.
  (* a byte of the fake region's head lies in [0, 2^64) and off the record *)
  assert (KEY : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 88 <= a
                          < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864 ->
                patchA H hb g' m' M' (wa a) = M' (wa a)).
  { intros a Ha.
    assert (AB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk a (a + 1)).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk_sub _ _ _ _ FKB);
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ; lia. }
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    assert (HA : 0 <= a < 2 ^ 64)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in AB; lia).
    unfold patchA, wa. rewrite (wa_unsigned a HA).
    destruct (hfpA6b H hb g' a) eqn:EB; [| reflexivity].
    exfalso. apply (AP a); [apply hfpA6b_spec; exact EB | exact Ha]. }
  split.
  - intros a Ha. rewrite <- (KEY a ltac:(lia)). exact (PM a Ha).
  - intros c pos Hc Hpos.
    assert (HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 88
                 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_flag L c pos
                 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_flag,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_flags.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FK_NCLS,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_nframes in *.
      assert (P2 : 2 ^ (15 - c) = 2 * 2 ^ (14 - c)).
      { replace (15 - c) with (Z.succ (14 - c)) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
      assert (P3 : 0 < 2 ^ (14 - c)) by (apply Z.pow_pos_nonneg; lia).
      assert (P4 : 2 ^ (14 - c) <= 2 ^ 14) by (apply Z.pow_le_mono_r; lia).
      change (2 ^ 14) with 16384 in P4. lia. }
    rewrite <- (KEY _ HR). exact (PF c pos Hc Hpos).
Qed.
End FPA.

(** case R's keep clause, at the patched memory, from the header case's (the record's footprint spared) *)
Section KP.
  Variables (R0 : bvmap 5 word) (SP pv S inp outp W n ocap WN flush TOT0 F : Z)
            (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
            (L0 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (hp : Z) (hb : InflHdSA.hbufsA)
            (g' : gz_header).
  Local Notation vBh := (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh R0 SP pv S inp outp W n ocap WN flush TOT0 F L hp)
                                         (FKBo0 F :: L0)).

  Lemma keep_patchA : forall (p0 p1 : Z) (m' M' : word -> option byte), p0 = 0 ->
    (forall x : word, ~ InflA_CallAh.bodyXAH0 vBh hb g' p0 p1 (bv_unsigned x) ->
       InflCtx6a.scr_keepA vBh (bv_unsigned x) ->
       ~ (InflCtx6a.ca_WB vBh <= bv_unsigned x < InflCtx6a.ca_WB vBh + InflCtx6a.ca_WN vBh) -> M' x = m' x) ->
    A_infwK.keep_clA R0 SP pv S inp outp W n ocap WN flush TOT0 F L L0 p1 m' (patchA hp hb g' m' M').
  Proof.
    intros p0 p1 m' M' E0 KH x Hx HK HW. subst p0. unfold patchA.
    destruct (hfpA6b hp hb g' (bv_unsigned x)) eqn:E; [reflexivity|].
    apply KH; [| exact HK | exact HW].
    intros [B|B]; [exact (Hx B)|]. apply hfpA6b_spec in B. rewrite B in E. discriminate.
  Qed.
End KP.

Section JRp.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable RESV : list (Z * Z).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  (* rH: the header loop with G4's heap fact read through *)
  Hypothesis LOOPHTH : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState,
    @InflHdLoopATH.hloop_stmtATH fx (A_infwHPA.HPI AI).
  Hypothesis ADLER : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, @InflA_LvR5a.adler32_run6aF_any fx.
  Hypothesis CRC : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, @Ck6aStmtF.crc32_run6aF fx.
  Hypothesis MC : CalleeR6a.asan_memcpy_run6aR.
  Hypothesis UWW : A_updwinStmt.auwA_enterW.
  Hypothesis UWF : A_updwinStmt.auwA_from_win.
  Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.
  Hypothesis ENTRYC : InflCallC.entryc_stmt.
  Hypothesis PADC : InflCallC.padc_stmt.
  (** U's MR (zmsgU of the result): inflate keeps strm->msg NULL or one of its own messages *)
  Hypothesis MSGV : forall (ans : option (Prog.blk * (Z -> Z))) (s : inflate_state) (zc : ZCall) (fl : Z),
    InflateInvC.UIc s -> InflateInvW.WCL s -> InflateInvCall.zcall_ok zc ->
    (zs_msg (zc_strm zc) = MSG_NULL \/ 10 <= zs_msg (zc_strm zc) <= 27) ->
    zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) = MSG_NULL
    \/ 10 <= zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) <= 27.
  Hypothesis ENTH : A_infwHJRe.infw_entry2HA AI RESV.
  Hypothesis EXTH : A_infwHJRx.infw_exitHA AI RESV.
  (** r4b (KEEP): the heap laws the keep clause's reading needs *)
  Hypothesis FFA : FrameFlagA.fake_flag_a AI.
  Hypothesis FBLK : A_infwK.frame_blk_aX AI.
  (** rH:          's laws for HPI at the stack_malloc return memory and its read-through *)
  Hypothesis FSH : A_infwX5.frame_sh_aX AI.
  Hypothesis FHB : FrameShA.frame_hb_a AI.
  Hypothesis FGEO : FrameShA.frame_geo_a AI.

  (** a saved register read back: Dsv at (q, o), then the two getr_mkR facts *)
  Local Ltac sv Dsv q o g r :=
    pose proof (Dsv q o ltac:(unfold InflCtx6a.ia_saved; cbn [In]; repeat (first [left; reflexivity | right]))) as SV;
    match type of g with ?gg _ ?k = _ =>
      let KK := fresh "KK" in assert (KK : Z_to_bv 5 q = k) by (apply bv_eq; reflexivity);
      rewrite KK in SV; clear KK; rewrite <- g, <- r; exact SV end.

  (** an object in a heap block of the caller lies below ATOP *)
  Lemma in_blocks_atop : forall L RNG st (LBk : list ablk3) FK m P n,
    AHEAPa L RNG st (map to_ablock LBk ++ FK) m -> in_blocksA LBk P n -> P + n <= ATOP.
  Proof.
    intros L RNG st LBk FK m P n HH (b & Hin & H1 & H2).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st _ m (to_ablock b) HH
                  (in_or_app _ _ _ (or_introl (in_map _ _ _ Hin)))) as (_ & _ & B).
    unfold to_ablock in B. cbn in B. unfold ab3_addr, ab3_size in *. lia.
  Qed.

  Theorem infw_jrH_ok : A_infwHJR.infw_jrHA AI RESV.
  Proof.
    unfold A_infwHJR.infw_jrHA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv flush inp outp out_cap hp inb z ist hd junk sT S W ans
      PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ
      OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE HP0 SQ NSY SAt ASK.
    pose proof (ENTH L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk sT S W ans
                  PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP
                  INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK
                  HP0 SQ NSY SAt ASK) as EN.
    pose proof (EXTH L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk sT S W ans
                  PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP
                  INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK
                  HP0 SQ SAt ASK) as EX.
    cbv zeta in EN, EX |- *.
    (* the header id and its address *)
    pose proof HAT as HAT0. unfold head_atA in HAT.
    destruct (Z.eqb_spec (is_head ist) 0) as [E0|HI0]; [exfalso; exact (HP0 HAT)|].
    pose proof PRE as (HEAP & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & RT & STK & ATL & HML & LOSP & SPT & SP16 & STZ
                       & TP & RAE & FRM0 & RLO & _ & RIMG & _).
    subst tp.
    (* the numbers inf_entryA asks *)
    assert (PVA : pv + 112 <= ATOP) by exact (in_blocks_atop L RNG (psa_m s) (LB ++ LBL) FK m pv 112 HEAP PVB).
    pose proof (@ATOP_hi rc) as AHI.
    pose proof SAt as (ZS & _). pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & _).
    assert (UPV : bv_unsigned (wz pv) < 2 ^ 63)
      by (change (wz pv) with (SymEx2Expr.zw pv); rewrite SymEx2Expr.u_zw_small by lia; lia).
    assert (UFL : bv_unsigned (wz flush) <= 6)
      by (unfold Z_NO_FLUSH, Z_TREES in FLR; change (wz flush) with (SymEx2Expr.zw flush);
          rewrite SymEx2Expr.u_zw_small by lia; lia).
    assert (ILO : AddrAU.img_hi <= lo) by (unfold HIGHMEM_LO in HML; lia).
    unfold INFW_STACK_A in LOSP, STZ.
    (* from A_INFLATE to __asan_stack_malloc_0's return *)
    eapply evtF_eq; [| eapply (InflA_CallE.inf_entryA AI HSM0 _ m L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK)
                                (bv_unsigned sp) lo ra gp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc ILO ATL ltac:(lia) SP16 SPL SPT UPV UFL
                                STK MI RT HEAP STZ SMF RLO RIMG AFK)].
    { rewrite Z_to_bv_bv_unsigned. reflexivity. }
    intros m' F R HRF R1 R2 R8 R9 R10 R18 R21 R25 R3 R4 Csv AG GR MI' RT' STK' STZ' F0 F64 FBK FLO FHI HEAP' SHZ SHW RWF
      KP.
    rewrite Z_to_bv_bv_unsigned in Csv.
    assert (FOK : A_infwEntry.infw_fkokA L F) by (split; [exact F0|]; split; [exact F64|]; split; [exact FBK|]; split; lia).
    destruct (EN m' F AG KP GR MI' RT' STK' STZ' FOK HEAP' SHZ SHW RWF)
      as (hb & HBOF & HCX & HFT & HR6 & C & FP & HM & HX & Hmode & FKP & KEEP & W15 & WSW & WSO & HPC & UIs & WCLs & WSH).
    set (v := A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush
                (zs_total_out z) F L hp) in *.
    (* the body runs at v with the body's live blocks *)
    set (L0 := map to_ablock (LB ++ LBL) ++ FK) in *.
    set (vB := A_infwK.icv_lbA v (FKBo0 F :: L0)).
    set (c := InflA_CallH.cpA [0; 0; 0; 0] (mkZCall inb out_cap z)) in *.
    set (flagp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F) in *.
    (* the call's model facts, at the head-erased twin *)
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4 & _).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm].
      repeat split; try exact INBB; lia. }
    assert (CM : InflA_CallH.callmA v (iset_head sT 0) (mkZCall inb out_cap z) [0; 0; 0; 0]).
    { unfold InflA_CallH.callmA. cbn [v A_infwHJRe.infw_cvAh InflCtx6a.ca_NI InflCtx6a.ca_NO InflCtx6a.ca_TOT0
                                      InflCtx6a.ca_WN zc_input zc_avail_out zc_strm].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact UIs|]. split; [exact WCLs|]. split; [exact ZC|]. split; [lia|]. split; [lia|].
      split; [exact InflatePadOk.pad_bytes_zero | right; reflexivity]. }
    (* rH: HPI at __asan_stack_malloc_0's return memory, then the header loop's read-through premise *)
    assert (F8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L mod 8 = 0).
    { destruct (FGEO _ _ _ _ _ HEAP') as (G1 & _). clear - G1. Z.to_euclidean_division_equations; lia. }
    pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & (BKS0 & BKW0) & _ & _ & IV0 & _).
    assert (H0hdr0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbv; discriminate).
    pose proof (InflA_En5a.cm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & SZ0).
    pose proof (A_infwHPtop.HPI_entryA AI FHB FFA vB RNG
                  (psa_m s) LB LBL FK m m' lo eq_refl eq_refl eq_refl (A_infwK.ictxA_lb v _ C) HEAP' FOK FKA F8 AFK
                  eq_refl ATL HML LOSP SPT (A_infwHPtop.inblocks_of_grantA _ LB LBL _ _ S _ BKS0 H0hdr0) PVB
                  (fun _ => INBK) (fun H => proj1 (proj2 (OPOS H)))
                  (A_infwHPtop.win_okA _ LB LBL _ sT S W pv BKW0 H0hdr0 IV0 W15)
                  TLB TLE TDB TDE AG SZ0) as HPm.
    assert (PUT0 : 0 <= ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) c)))
      by (change (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) c))) with 0; apply Z.le_refl).
    pose proof (A_infwHPtop.hfp_inblkA HA (is_head ist) hp hd hb LB LBL FK F HAT HBOF
                  (fun r Hr => proj1 (HRNG HI0 r Hr))) as HFB.
    pose proof (A_infwHPtop.HPKH_ofA AI FSH FBLK vB RNG LB
                  LBL FK hb hd m' _ eq_refl FOK F8 HFB (A_infwK.ictxA_lb v _ C) HPm PUT0) as HPK.
    (* inflate_callAh from en_SMRET, at the entry's FP registers, at vB *)
    pose proof (@InflA_CallHh.inflate_callAh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkFP FR fc) vB
                  (A_infwK.ictxA_lb v _ C) (A_infwHPA.HPI AI) (LOOPHTH _) HP0 (ADLER _) (CRC _) MC
                  UWW UWF DISPATCH ENTRYC PADC hb RNG (iset_head sT 0) (mkZCall inb out_cap z) [0; 0; 0; 0] ans R m' flagp
                  hd CM Hmode ASK
                  HRF (A_infwK.iafpA_lb v _ RNG FP) (A_infwK.cmemA_lb v _ (iset_head sT 0) _ m' HM) Csv WSH R2 R8 R9 R18
                  R21 R25 R10 R3 R4 F0 eq_refl eq_refl ltac:(exact SPL)
                  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) HX FKP HCX HFT HR6 KEEP HPK W15 WSW WSO
                  HPC ORNG) as CALL.
    fold c in CALL.
    destruct (InflateHead.inf_loop_h ivar_16 (InflCtx6a.ca_flush vB)
                (InflatePHead.whd (InflA_En5a.W1A (iset_head sT 0) c) (InflCtx6a.ca_hd vB), hd)) as [stop x'] eqn:EQL.
    destruct (InflA_CallG.finA vB stop (InflatePHead.whd (fst x') 0)) as [wf rcf] eqn:EF.
    destruct CALL as (ms1 & RUN & R' & M' & EMS & BRL & LEN & LRq & SIq & HLX & HLS & HNX & HLMB & D2 & D10 & Dsv & D3 & D4
                      & FRM & GR2 & FKF & KCL & HHD & HRP & HREL).
    pose proof (A_infwK.lmemANS_lb v _ wf M' HLMB) as HLM.
    assert (MV : zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z)
                                              flush))))
                   = MSG_NULL
                 \/ 10 <= zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0)
                                                     (mkZCall inb out_cap z) flush))))
                       <= 27).
    { apply (MSGV ans (iset_head sT 0) (mkZCall inb out_cap z) flush UIs WCLs ZC). cbn [zc_strm].
      pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & MOK & _) & _).
      unfold ZiRepA.zmsg_infA in MOK. destruct MOK as [(E & _) | (E & _)]; [left; exact E | right; exact E]. }
    (* the keep clause spares the final record: read it through the patched memory as case R's *)
    set (MP := patchA hp hb (snd x') m' M').
    assert (KC : A_infwK.keep_clA (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush (zs_total_out z)
                   F L L0 (ir_put (w_r (fst x'))) m' MP).
    { exact (keep_patchA (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush (zs_total_out z)
               F L L0 hp hb (snd x') _ (ir_put (w_r (fst x'))) m' M' eq_refl KCL). }
    assert (LRq2 : InflateInv.LRNGq (zlength inb + 4) out_cap (arr_len (is_window sT)) (zs_total_out z)
                     (InflatePHead.whd (fst x') 0))
      by exact LRq.
    unfold InflateInv.LRNGq in LRq2. cbv zeta in LRq2.
    destruct LRq2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rp & Rl & Rpl & _).
    assert (PU : ir_put (w_r (fst x')) <= out_cap) by (clear - Rp Rl Rpl; cbn [InflatePHead.whd w_r] in *; lia).
    assert (LOSP' : lo + 17152 <= bv_unsigned sp) by (clear - LOSP; lia).
    assert (SPH : bv_unsigned sp <= 2 ^ 47) by (clear - SPL; lia).
    pose proof (A_infwX6.x_hbl AI FFA L RNG (psa_m s) L0 m' F HEAP' FKA) as HBL.
    pose proof (A_infwK.keep_extA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' MP KC PU HBL ATL LOSP' SPH) as KEEPX0.
    (* the final record lies in the entry record's ranges *)
    assert (SUBR : forall x, InflHdSA.hfpA6 hp hb (snd x') x ->
                   MemRel.in_franges (ZtRepA.head_rangesA HA (is_head ist, hd)) x).
    { intros x Hx. apply (hfpA6_in_ranges HA (is_head ist) hp hb hd x HAT HBOF).
      exact (InflHdFrA.hfpA6_hrel M' hp hb hd (snd x') HREL HRP x Hx). }
    pose proof (keep_out_patchA _ _ L0 m' M' hp hb (snd x') KEEPX0 SUBR) as KEEPX.
    pose proof (FFA L RNG (psa_m s) (FKBo0 F :: L0) m' 0 F
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0) HEAP' (or_introl eq_refl))
      as (_ & _ & _ & _ & _ & _ & _ & FFL & FFH).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI L RNG (psa_m s) _ m' HEAP')
      as (_ & _ & _ & _ & _ & _ & ALF & AFT).
    assert (EKS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ = 11571200) by reflexivity.
    assert (FG : A_infwX1.fgeoA L) by (split; [exact FKA | clear - AFT EKS; lia]).
    assert (FAT : F + 64 <= ATOP).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize in FFH. change (2 ^ (6 + 0)) with 64 in FFH.
      clear - FFH AFT EKS. lia. }
    (* the body's four objects lie in blocks of the list, so off the fixed bytes (FBLK) *)
    pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & BK & _ & _ & IV & _).
    pose proof IV as (_ & _ & _ & _ & _ & _ & WIFF & _).
    destruct BK as (BKS & BKW).
    assert (H0hdr : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbv; discriminate).
    assert (BS := A_infwX6.inblk_of_grant _ LB LBL FK F _ _ S _ BKS H0hdr).
    assert (BP := A_infwX6.inblk_of_blocks LB LBL FK F pv 112 PVB).
    pose proof (InflCtx6a.ia_WB _ C) as CWB. unfold v in CWB.
    cbn [A_infwHJRe.infw_cvAh InflCtx6a.ca_WB InflCtx6a.ca_WN] in CWB.
    assert (APART : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 88 <= a
                              < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864 ->
              ~ (S <= a < S + 7176) /\ ~ (pv <= a < pv + 112) /\ ~ (outp <= a < outp + out_cap)
              /\ ~ (W <= a < W + arr_len (is_window sT))).
    { intros a Ha.
      split; [exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' S 7176 FBLK HEAP' BS a Ha)|].
      split; [exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' pv 112 FBLK HEAP' BP a Ha)|].
      split.
      - destruct (Z_lt_le_dec 0 out_cap) as [Hp|Hp]; [| clear - Hp; lia].
        exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' outp out_cap FBLK HEAP'
                 (A_infwX6.inblk_of_blocks LB LBL FK F outp out_cap (proj1 (proj2 (OPOS Hp)))) a Ha).
      - destruct (Z_lt_le_dec 0 (arr_len (is_window sT))) as [Hw|Hw]; [| clear - Hw; lia].
        assert (HW : W <> 0) by (clear - CWB Hw; lia).
        destruct (is_window_blk sT) as [bw|] eqn:EB; [| exfalso; apply HW; apply (proj2 WIFF); reflexivity].
        exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' W _ FBLK HEAP'
                 (A_infwX6.inblk_of_grant _ LB LBL FK F _ _ W _ BKW H0hdr) a Ha). }
    (* the final record is off the fake region's fixed bytes: it lies in blocks of the list (HRNG, FBLK) *)
    assert (RECAP : forall x, InflHdSA.hfpA6 hp hb (snd x') x ->
              ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 88 <= x
                 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864)).
    { intros x Hx Ha. destruct (InflHdFrA.in_franges_In _ x (SUBR x Hx)) as (a & n & Hi & Hr).
      destruct (HRNG HI0 (a, n) Hi) as (IB & _). cbn [fst snd] in IB.
      exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' a n FBLK HEAP'
               (A_infwX6.inblk_of_blocks LB LBL FK F a n IB) x Ha Hr). }
    destruct (A_infwK.flags_extA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' MP KC PU ATL LOSP' SPH FFL FAT FG APART)
      as (HDS0 & FLS0).
    destruct (flags_patchA L m' M' hp hb (snd x') FG RECAP HDS0 FLS0) as (HDS & FLS).
    destruct (EX m' F hb stop x' wf rcf M' AG GR MI' RT' STK' STZ' FOK HEAP' SHZ SHW C FP HM HBOF HCX HFT HR6 EQL EF
                 BRL LEN LRq SIq HNX HLM FRM GR2 FKF HHD HRP HREL KP KEEPX HDS FLS MV)
      as (HEAP2 & AEF2 & MI2 & RT2 & STK2 & STZ2 & FRAME2 & SRJ & CURJ & OUTJ & CONS & OLEN & RCR & BYT & HRA).
    (* the header loop's run from the padded entry is JR-H's (wpad form) *)
    assert (EW1 : InflA_En5a.W1A (iset_head sT 0) c
                  = InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z)))).
    { change (InflA_En5a.W1A (iset_head sT 0) c)
        with (InflatePadObliv.spad [0; 0; 0; 0] (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0)
                                                    (icall_of_zcall (mkZCall inb out_cap z))))).
      exact (InflatePadOk.spad_zero_wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z)))
               (zc_input (mkZCall inb out_cap z)) eq_refl). }
    assert (EXH : InflateHead.inf_loop_h ivar_16 flush (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M
                    (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z)))) hp, hd) = (stop, x')).
    { rewrite <- EW1. exact EQL. }
    rewrite EXH. cbn [fst snd].
    (* the exit state: a full register file with the saved registers back *)
    pose proof (RegsFull.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG _ _ RUN) HRF) as HR'.
    subst ms1. cbn [ms_regs PropExec.mkst] in HR'.
    destruct HR' as (y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18
                     & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & ER').
    subst R'.
    destruct (BridgeKit.getr_mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23
                y24 y25 y26 y27 y28 y29 y30 y31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19
          & g20 & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    (* the entry registers' values, and the saved ones read back *)
    destruct (BridgeKit.getr_mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19
          & r20 & r21 & r22 & r23 & r24 & r25 & r26 & r27 & r28 & r29 & r30 & r31).
    change (InflCtx6a.ca_R0 vB) with (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) in Dsv, D3, D4, RUN.
    assert (E1 : y1 = ra) by (sv Dsv 1 664 g1 r1).
    assert (E8 : y8 = s0) by (sv Dsv 8 656 g8 r8).
    assert (E9 : y9 = s1) by (sv Dsv 9 648 g9 r9).
    assert (E18 : y18 = s2) by (sv Dsv 18 640 g18 r18).
    assert (E19 : y19 = s3) by (sv Dsv 19 632 g19 r19).
    assert (E20 : y20 = s4) by (sv Dsv 20 624 g20 r20).
    assert (E21 : y21 = s5) by (sv Dsv 21 616 g21 r21).
    assert (E22 : y22 = s6) by (sv Dsv 22 608 g22 r22).
    assert (E23 : y23 = s7) by (sv Dsv 23 600 g23 r23).
    assert (E24 : y24 = s8) by (sv Dsv 24 592 g24 r24).
    assert (E25 : y25 = s9) by (sv Dsv 25 584 g25 r25).
    assert (E26 : y26 = s10) by (sv Dsv 26 576 g26 r26).
    assert (E27 : y27 = s11) by (sv Dsv 27 568 g27 r27).
    assert (E2 : y2 = sp)
      by (rewrite <- g2, D2; change (SymEx2Expr.zw (InflCtx6a.ca_sp vB)) with (Z_to_bv 64 (bv_unsigned sp));
          apply Z_to_bv_bv_unsigned).
    assert (E3 : y3 = gp) by (rewrite <- g3, <- r3; exact D3).
    assert (E4 : y4 = wz RATP_A) by (rewrite <- g4, <- r4; exact D4).
    change (InflCtx6a.ca_flush vB) with flush in BRL.
    pose proof BRL as (B1 & B2 & B3 & B4). cbn [fst snd] in B1, B2, B3, B4.
    assert (ERC : zr_rc (snd (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush)))
                  = rcf)
      by (rewrite <- B4; reflexivity).
    assert (E10 : y10 = wz (zr_rc (snd (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z)
                                                flush)))))
      by (rewrite <- g10, D10, ERC; apply SymEx2Expr.zw_mod).
    match type of r1 with ?gg _ ?k = _ => assert (KK1 : Z_to_bv 5 1 = k) by (apply bv_eq; reflexivity) end.
    rewrite KK1, r1 in RUN.
    pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
    pose proof (ret_pc_even (bv_unsigned ra) ltac:(lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP.
    (* zlib 1.4 (the 1.4 header call, as A_infwJRp): the walk returns to ra & -2; ra is even *)
    rewrite ?(InflA_Lv7a.land_m2_even (bv_unsigned ra) ltac:(clear - RR; lia) RAE) in RUN.
    clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 g30 g31
          Dsv D2 D3 D4 D10.
    subst y1 y2 y3 y4 y8 y9 y10 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27.
    exists (@PropExec.mkst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkFP FR fc)
              (mkR ra sp gp (wz RATP_A) y5 y6 y7 s0 s1
                   (wz (zr_rc (snd (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z)
                                           flush)))))
                   y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
              (SymEx2Expr.zw (bv_unsigned ra))
              (InflA_Lv7a.lv_memEF M' (InflCtx6a.ca_NF vB) (shadow_of (InflCtx6a.ca_NF vB)) flagp) Segs6a.s6a_rom).
    split; [exact RUN|].
    exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc,
      (InflA_Lv7a.lv_memEF M' F (shadow_of F) flagp), (w_s wf).
    split.
    { rewrite ERP. change (SymEx2Expr.zw (bv_unsigned ra)) with (Z_to_bv 64 (bv_unsigned ra)).
      rewrite Z_to_bv_bv_unsigned. reflexivity. }
    split; [exact FRM0|].
    split; [exact HEAP2|]. split; [exact AEF2|]. split; [exact MI2|]. split; [exact RT2|]. split; [exact STK2|].
    split; [exact STZ2|]. split; [exact FRAME2|].
    (* the machine's exit state against inflate_p's, and the header run's length *)
    split.
    { split; [exact B1|]. split; [exact B2|]. split; [exact B3 | reflexivity]. }
    split; [exact LEN|].
    split; [exact SRJ|]. split; [exact CURJ|]. split; [exact OUTJ|]. split; [exact CONS|]. split; [exact OLEN|].
    split; [rewrite ERC; exact RCR|]. split; [exact BYT|].
    split; [exact HRA | exact HREL].
  Qed.
End JRp.
