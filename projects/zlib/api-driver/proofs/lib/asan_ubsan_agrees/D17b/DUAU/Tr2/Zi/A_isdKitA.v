(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text                         (mmap-port,           ; my owner row): the both twin of the ASan
   DUA/Zi/A_isdKitA.v, whose header follows. Module paths moved to Both where the both text exists
   (                 ); judged by hand: the stack budget below sp, 240 on ASan, is 256 on both (the both
   A_isdF re-states it: 80 + Both CkAIface.CK_ADLER32Z_STACK = 80 + 176); 3 such place(s) here. *)
(*         (ASan arm 16's contract A_irwStmt.inflateSetDictionary_stmtA, r0           ;          ): the kit of the
   whole-call proof (A_isdA), on ZiRepA / ISLayout over the ASan segments:
   - seq_coreA / car_factsA: what SEQ keeps of the state's core, what CAR says of wrap and wbits;
   - isd_cellsA_ofA / uw_cellsA_ofA: the state's head (S .. S + 48) and window block (S + 68 .. S + 96) as the walks
     read them (U's ZiSetdictKit.isd_cells_of / uw_cells_of on the ASan segments);
   - isd_openA: the representation opened at the call's premises (A_pureA.pure_openP at the hook form), with
     A_isdF's geometry, footprint and entry facts;
   - isd_post_keepA: the post when only the stack below sp changed (the stream and the data errors). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq InflateCarDef.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_pureA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_isdF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ZA0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
Local Notation ZF0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).

(** ** the model's state *)
(** what SEQ keeps of the state's core (U's F_core) *)
Lemma seq_coreA : forall a b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateIeq.SEQ a b ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode b = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode a /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap b = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap a /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk b = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk a /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_self_blk b = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_self_blk a
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits b = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits a /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize b = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize a /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave b = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave a /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext b = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext a
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict b = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict a.
Proof. intros a b (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.

(** CAR's wrap and wbits (LXSw): wrap is 0 .. 7; wbits is 0 only at HEAD / BAD / SYNC, else 8 .. 15; a raw stream
    (wrap = 0) has wbits >= 8 *)
Lemma car_factsA : forall s, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR s ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s <= 7 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s <= 15
  /\ ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s = 0 /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.SYNC)) \/ 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s <= 23)
  /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s = 0 -> 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s).
Proof. intros s (_ & _ & WB & _ & (X1 & X2 & _)). split; [lia|]. split; [exact WB|]. split; [exact X2| lia]. Qed.

(** ** the state's cells, from ISLayout's scalars *)
(** zlib 1.4 (                       ): [n] writable bytes outside the image read as some [n] bytes (the ASan twin of
    DU/RHeapTailU.wr_bytes_rd, on DAImg's segments), and such bytes as one byte cell (J6A/InflA_UwB.rw_CB_of's form) *)
Lemma wr_bytes_rdA : forall (m : mem) a n, 0 <= n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a n ->
  (a + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= a) ->
  exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a bs /\ Z.of_nat (length bs) = n.
Proof.
  intros m a n N0 (A0 & AN & W) OUT.
  set (f := fun i : nat => match Mem.mrd psegs m (Mem.wa (a + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end).
  exists (map f (seq 0 (Z.to_nat n))).
  assert (L : length (map f (seq 0 (Z.to_nat n))) = Z.to_nat n) by (rewrite length_map, length_seq; reflexivity).
  split; [| rewrite L; lia].
  split; [exact A0|]. split; [rewrite L; lia|].
  intros i Hi. rewrite L in Hi. rewrite nth_error_map, nth_error_seq.
  replace ((i <? Z.to_nat n)%nat) with true by (symmetry; apply Nat.ltb_lt; exact Hi). cbn [option_map]. rewrite Nat.add_0_l.
  unfold f. pose proof (W (Z.of_nat i) ltac:(lia)) as WV.
  assert (UA : bv_unsigned (Mem.wa (a + Z.of_nat i)) = a + Z.of_nat i) by (apply Mem.wa_unsigned; lia).
  rewrite (ref_wview_overlay m (Mem.wa (a + Z.of_nat i))) in WV by (rewrite UA; lia).
  rewrite (ref_mrd_overlay m (Mem.wa (a + Z.of_nat i))) by (rewrite UA; lia).
  destruct (m (Mem.wa (a + Z.of_nat i))); [reflexivity| contradiction].
Qed.

Lemma rw_CB_ofA : forall (m : mem) a bs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a bs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a (Z.of_nat (length bs)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (length bs) bs].
Proof.
  intros m a bs Hb Hw. unfold rw_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize].
  rewrite app_nil_r, Nat.add_0_r. split; [split; [split; [reflexivity | exact I] | exact Hb] | exact Hw].
Qed.

(** the head (S .. S + 48) as inflateSetDictionary reads it, last / havedict / flags as their low 32 bits.
    zlib 1.4 (                       ; A_isdF's 1.4 isd_cellsA,       's ZiSetdictKit.isd_cells_of): reqwrap at
    S + 20 (ISLayout's 33rd scalar), four padding bytes at S + 36 (whatever the block holds: the representation names
    the scalars only), so the padding is an existential; the state outside the image, for its bytes *)
Lemma isd_cellsA_ofA : forall (m : mem) S pv W s,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.isl_scalars OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.DISTFIX_A m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.ISP pv W) s ->
  0 <= S -> S + 7176 <= 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S ->
  exists ipad,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isd_cellsA pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_last s mod 2^32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict s mod 2^32)
                                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s mod 2^32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_dmax s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_reqwrap s) ipad).
Proof.
  intros m S pv W s SC S0 SH WS OUT.
  destruct (wr_bytes_rdA m (S + 36) 4 ltac:(lia) ltac:(eapply A_isyncKitA.wr_at_subI; [exact WS| lia| lia| lia])
              ltac:(lia)) as (ipad & PB & PL).
  exists ipad.
  assert (PD : rw_cells psegs m (S + 36) [CB 4 ipad]).
  { replace 4%nat with (length ipad) by lia. apply rw_CB_ofA; [exact PB|].
    rewrite PL. eapply A_isyncKitA.wr_at_subI; [exact WS| lia| lia| lia]. }
  assert (CRW : MemRel.cell Segs6a.s6a_segs m (S + 20) 4 (is_reqwrap s))
    by exact (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 32 20 4%nat _ SC eq_refl eq_refl).
  pose proof (ISLayout.isl_strm _ _ _ _ _ _ _ SC) as C0. cbn [ISLayout.q_strm] in C0. rewrite Z.add_0_r in C0.
  pose proof (ISLayout.isl_mode _ _ _ _ _ _ _ SC) as C8.
  pose proof (ISLayout.isl_last _ _ _ _ _ _ _ SC) as C12.
  pose proof (ISLayout.isl_wrap _ _ _ _ _ _ _ SC) as C16.
  pose proof (ISLayout.isl_havedict _ _ _ _ _ _ _ SC) as C24.
  pose proof (ISLayout.isl_flags _ _ _ _ _ _ _ SC) as C28.
  assert (C32 : MemRel.cell Segs6a.s6a_segs m (S + 32) 4 (is_dmax s))
    by exact (MemRel.fields_nth Segs6a.s6a_segs m S _ _ 6 32 4%nat _ SC eq_refl eq_refl).
  pose proof (ISLayout.isl_check _ _ _ _ _ _ _ SC) as C40.
  assert (R4 : forall a v, MemRel.cell psegs m a 4 v -> S <= a -> a + 4 <= S + 7176 -> rw_cells psegs m a [C4 (wz v)])
    by (intros a v C L1 L2; eapply A_isyncKitA.cell_rw_C4I; [exact C| exact WS| lia| lia]).
  assert (M4 : forall a v, MemRel.cell psegs m a 4 v -> MemRel.cell psegs m a 4 (v mod 2^32))
    by (intros a v C; eapply A_isyncKitA.cell_eqm32A; [exact C| rewrite Z.mod_mod by lia; reflexivity]).
  unfold isd_cellsA.
  apply (A_pureA.rw_cells_consP m S (S + 8));
    [eapply A_isyncKitA.cell_rw_C8I; [exact C0| exact WS| lia| lia]| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
  apply (A_pureA.rw_cells_consP m (S + 8) (S + 12));
    [apply R4; [exact C8| lia| lia]| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
  apply (A_pureA.rw_cells_consP m (S + 12) (S + 16));
    [apply R4; [apply M4; exact C12| lia| lia]| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
  apply (A_pureA.rw_cells_consP m (S + 16) (S + 20));
    [apply R4; [exact C16| lia| lia]| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
  apply (A_pureA.rw_cells_consP m (S + 20) (S + 24));
    [apply R4; [exact CRW| lia| lia]| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
  apply (A_pureA.rw_cells_consP m (S + 24) (S + 28));
    [apply R4; [apply M4; exact C24| lia| lia]| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
  apply (A_pureA.rw_cells_consP m (S + 28) (S + 32));
    [apply R4; [apply M4; exact C28| lia| lia]| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
  apply (A_pureA.rw_cells_consP m (S + 32) (S + 36));
    [apply R4; [exact C32| lia| lia]| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
  apply (A_pureA.rw_cells_consP m (S + 36) (S + 40)); [exact PD| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
  eapply A_isyncKitA.cell_rw_C8I; [exact C40| exact WS| lia| lia].
Qed.

(** the window block (S + 68 .. S + 96) as updatewindow reads it *)
Lemma uw_cellsA_ofA : forall (m : mem) S pv W s,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.isl_scalars OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.DISTFIX_A m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.ISP pv W) s ->
  0 <= S -> S + 7176 <= 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 7176 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s) W.
Proof.
  intros m S pv W s SC S0 SH WS.
  pose proof (ISLayout.isl_wbits _ _ _ _ _ _ _ SC) as C56.
  pose proof (ISLayout.isl_wsize _ _ _ _ _ _ _ SC) as C60.
  pose proof (ISLayout.isl_whave _ _ _ _ _ _ _ SC) as C64.
  pose proof (ISLayout.isl_wnext _ _ _ _ _ _ _ SC) as C68.
  pose proof (ISLayout.isl_window _ _ _ _ _ _ _ SC) as C72. cbn [ISLayout.q_window] in C72.
  assert (R4 : forall a v, MemRel.cell psegs m a 4 v -> S <= a -> a + 4 <= S + 7176 -> rw_cells psegs m a [C4 (wz v)])
    by (intros a v C L1 L2; eapply A_isyncKitA.cell_rw_C4I; [exact C| exact WS| lia| lia]).
  unfold A_updwinStmt.uw_blk, A_updwinStmt.uw_cells. split.
  - apply (A_pureA.rw_cells_consP m (S + 68) (S + 72));
      [apply R4; [exact C56| lia| lia]| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
    apply (A_pureA.rw_cells_consP m (S + 72) (S + 76));
      [apply R4; [exact C60| lia| lia]| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
    apply (A_pureA.rw_cells_consP m (S + 76) (S + 80));
      [apply R4; [exact C64| lia| lia]| | cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]; lia].
    apply R4; [exact C68| lia| lia].
  - eapply A_isyncKitA.cell_rw_C8I; [exact C72| exact WS| lia| lia].
Qed.

Section KitA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  (** ** the representation at the call's premises: the twin, its witnesses, A_isdF's entry facts *)
  Lemma isd_openA : forall L RNG (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) LB LBL FK HA (m : mem) (ra sp tp : word) fc lo pv z ist,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ISDW_STACK_A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA pv z ist ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_apartA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ist lo sp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_strm_fpA RNG m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ist ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR ist ->
    exists s' S W h AS nS ipad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiSeqR.SEQr ist s'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA pv z s' S W h
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isdA_geo (bv_unsigned sp) lo pv S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isdA_fp RNG (bv_unsigned sp) pv S
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isdA_pre m lo (bv_unsigned sp) pv S ZA0 ZF0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_last s' mod 2^32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s')
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_havedict s' mod 2^32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s' mod 2^32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_dmax s') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_reqwrap s') ipad
      /\ (W <> 0 -> W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s') <= lo \/ bv_unsigned sp <= W)
      /\ In (AS, AS + nS) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.strm_ivlsIA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ist) /\ AS <= S
      /\ S + 7176 <= AS + nS.
  Proof.
    intros L RNG d s LB LBL FK HA m ra sp tp fc lo pv z ist PRE SR APT FPS CAR.
    destruct PRE as (HP & RV & HCI & LREL & AEF & SCH & AN0 & AN1 & CFG & IDS & MI & RT & ST & LOA & LOH & LOS & SPT
                     & SP16 & SZ0 & TP & RA2 & FRM & FSTK & FSTKS & FIMG & FIMGS).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    unfold A_irwStmt.ISDW_STACK_A, A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK
      in LOS, SZ0.
    assert (PRE16 : A_irwStmt.zi_preA m lo sp ra fc 16).
    { unfold A_irwStmt.zi_preA. split; [exact MI|]. split; [exact RT|]. split; [exact ST|]. split; [lia|].
      split; [unfold HIGHMEM_LO in *; lia|]. split; [exact LOH|]. split; [lia|]. split; [exact SP16|].
      split; [unfold stk_shz0 in *; eapply (ShadowKitA.shz0_sub psegs); [| | | | | exact SZ0]; lia|].
      split; [exact RA2| exact FRM]. }
    assert (FP16 : A_irwStmt.zi_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist sp 16).
    { split; [exact FIMG|]. split; [exact FIMGS|]. split; [eapply rng_sub; [exact FSTK| lia| lia]| exact FPS]. }
    destruct (A_pureA.pure_openP RNG m _ HA pv z ist lo sp ra fc SR PRE16 APT FP16)
      as (s' & S & W & h & AS & nS & SQ & SAt & GEO & FP & LIVE & WAP & INS & AS1 & AS2).
    pose proof SAt as (_ & _ & SC & _ & _ & _ & _ & RG & _ & WRb & _ & IV & _).
    pose proof WRb as (WS & _ & _). pose proof IV as (S16 & SI & SH47 & _).
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in WS, SH47.
    pose proof GEO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G14o & _).
    destruct (isd_cellsA_ofA m S pv W _ SC ltac:(lia) ltac:(lia) WS G14o) as (ipad & IC).
    exists s', S, W, h, AS, nS, ipad. split; [exact SQ|]. split; [exact SAt|].
    destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
    split.
    { unfold isdA_geo. split; [lia|]. split; [exact G2|]. split; [exact G3|]. split; [unfold HIGHMEM_LO in *; lia|].
      exact (conj G5 (conj G6 (conj G7 (conj G8 (conj G9 (conj G10 (conj G11 (conj G12 (conj G13 (conj G14
              (conj G15 G16))))))))))). }
    destruct FP as (F1 & F2 & F3 & F4 & F5 & F6).
    split.
    { unfold isdA_fp. split; [exact F1|]. split; [eapply rng_sub; [exact FSTK| lia| lia]|].
      exact (conj F3 (conj F4 (conj F5 F6))). }
    destruct LIVE as (ZSH & _ & SZP & SZS & RZA & RZF & RMD).
    pose proof (seq_coreA _ _ (ZiSeqR.seqr_seq _ _ SQ)) as (EM & EW & _).
    pose proof (car_factsA _ CAR) as (WR & _).
    unfold ZiRepA.isk_rangesA in RG.
    destruct RG as (_ & _ & _ & _ & _ & DMR & CKR & _).
    split.
    { unfold isdA_pre. split; [exact ST|]. split; [exact MI|]. split; [exact RT|]. split; [exact ZSH|].
      split; [cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_reqwrap iset_head] in IC; exact IC|].
      split; [exact SZP|]. split; [exact SZS|]. split; [exact RZA|]. split; [exact RZF|]. split; [exact RMD|].
      split; [rewrite EW; lia|].
      split; [apply Z.mod_pos_bound; lia|]. split; [apply Z.mod_pos_bound; lia|]. split; [apply Z.mod_pos_bound; lia|].
      split; [exact DMR| exact CKR]. }
    split; [exact WAP|]. split; [exact INS|]. split; lia.
  Qed.

  (** ** the post when only the stack below sp changed: the state and the D-state as they were *)
  Lemma isd_post_keepA : forall L RNG (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) LB LBL FK HA (m m' : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (FR : bvmap 5 word) lo pv z ist s' S W h
      (rv : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ISDW_STACK_A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiSeqR.SEQr ist s' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA pv z s' S W h ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isdF.isdA_geo (bv_unsigned sp) lo pv S -> (W <> 0 -> W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s') <= lo \/ bv_unsigned sp <= W) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(bv_unsigned sp - 256, bv_unsigned sp)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (bv_unsigned sp) -> -2^31 <= rv < 2^31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.isdw_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist m
      ((ist, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zret0 z rv), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) s RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros L RNG d s LB LBL FK HA m m' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc FR lo pv z ist s' S W h
      rv t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 PRE SQ SAt GEO WAP MU WM MI' ST' RV.
    destruct PRE as (HP & RV0 & HCI & LREL & AEF & SCH & AN0 & AN1 & CFG & IDS & MI & RT & ST & LOA & LOH & LOS & SPT
                     & SP16 & SZ0 & TP & RA2 & FRM & FSTK & FSTKS & FIMG & FIMGS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
    unfold A_irwStmt.ISDW_STACK_A, A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK
      in LOS, SZ0.
    unfold A_irwStmt.isdw_postA. cbv beta iota.
    set (SP := bv_unsigned sp) in *.
    unfold HIGHMEM_LO in *.
    split; [apply ITreeAU2.fp_le_refl|].
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR, fc, m', [], [].
    split; [reflexivity|]. split; [exact FRM|].
    split; [destruct d; reflexivity|].
    replace (sd_alloc_n d (d_alloc_n d)) with d by (destruct d; reflexivity).
    split; [lia|].
    split; [intros b []|]. split; [constructor|]. split; [exact I|].
    split.
    { cbn [app]. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m' _ HP MU WM).
      constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
    split; [reflexivity|].
    split.
    { eapply A_i2wKitA.aef_cells_munchA; [exact AEF| exact MU| exact WM|].
      intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd]. repeat split; try exact I; lia. }
    split; [exact MI'|].
    split.
    { eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|]. intros ? ?. cbn [outside].
      split; [lia| exact I]. }
    split; [exact ST'|].
    split.
    { unfold stk_shz0 in *. unfold A_irwStmt.ISDW_STACK_A, A_hookStmt.HOOK_STACK_A,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK.
      eapply ZiRepLawsA.shz0_keepK; [lia| clear - SP16; Z.div_mod_to_equations; lia| lia| exact SZ0|].
      intros a Ha. pose proof (A_pureA.shadow_belowP a ltac:(lia)) as SB. unfold HIGHMEM_LO in SB.
      apply (A_pureA.munch_atP _ m m' _ MU); [lia| cbn [outside]; split; [lia| exact I]]. }
    split.
    { intros a Ha HC NX.
      assert (O1 : outside [(SP - 256, SP)] a).
      { destruct (A_i2wKitA.aclient_splitA AI _ _ _ _ _ _ _ HP HC) as [X|X]; cbn [outside fst snd];
          repeat split; try exact I; lia. }
      split; [exact (A_i2wKitA.munch_keepA _ _ _ _ MU Ha O1)| intros X; apply WM, X]. }
    split; [cbn [zr_rc zret0]; exact RV|].
    split; [cbn [map app]; apply Permutation_refl|].
    split.
    { cbn [zr_strm zret0 app]. unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
      exists s'. split; [exact SQ|]. exists S, W, h.
      pose proof SAt as (ZS & _ & _ & _ & _ & _ & _ & _ & _ & _ & APt & IV & _).
      pose proof IV as (S16 & SI & SH47 & SM & PVI & PVM & WEQ & WIV & _).
      apply (A_pureA.pure_keepP [(SP - 256, SP)] m m' _ HA pv z s' S W h SAt); [| | | | exact MU].
      - intros x Hx. cbn [outside]. split; [lia| exact I].
      - intros x Hx. cbn [outside]. split; [lia| exact I].
      - intros NW x Hx. cbn [outside]. split; [| exact I]. specialize (WAP NW). lia.
      - intros x Hx. unfold HIGHMEM_LO in Hx. cbn [outside]. split; [lia| exact I]. }
    split; [intros C; exact C| reflexivity].
  Qed.
End KitA.
