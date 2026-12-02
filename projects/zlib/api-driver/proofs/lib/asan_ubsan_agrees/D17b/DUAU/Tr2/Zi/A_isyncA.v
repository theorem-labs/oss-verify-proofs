(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   RETARGET (             ,                     , by                 after retarget_r5): the 11-15 decimal return pc (inflateSync + 0x4f0 on the Both image) is named (addr! (AddrAU.f_inflateSync + 0x4f0)); the z_stream field offsets next_out / avail_out are AddrAUo.o_z_stream__next_out / __avail_out (r2 home D17b/DUAU/Tr2/AddrAUo, Required here); Lib.AddrEval is imported for addr!. Nothing else changed. *)
(*                      (                          , split off              's              ;                         ):     
   SPEED EDITION of              's text                                  (its first build: 206.7 s user, sentences of 80 / 30
   / 24 s). Proof only; no statement changes. (1) The three `A_isyncKitA.fupdW_goA` calls run after `clear - K..` (their
   per-field disjointness lias need no other fact); tauto / lia side goals run over their own facts first (`clear - ..`),
   with the old form as fallback where a fact list is a guess. (2) The     blocks close their four cell goals by
   `first [exact AE0 | ..]` in place of eassumption, one goal per sentence, one step per sentence; the cell-size cbn first
   tries vm_compute (closed lists only). (3) The Qed split (3.18 s as one Qed): the got <> 4 path, the reset-returned tail
   and the Z_BUF_ERROR path are Section lemmas isync_c1A / isync_c3A / isync_c4A over their proof states (                 
   from       dumps; context pruned to the names the body uses, the arithmetic, wmono, rng and mem_inv facts); the reset
   call's bullet stays inline (its goal holds an evar the next bullet resolves). *)
(*                             (      ): over                                                               5 border Require(s) re-pointed at the twin's D17b/ texts, 85 line(s) changed; nothing else differs *)
(* BOTH-image text Both/DUA/Zi/A_isyncA.v (mmap-port (               ),           ;             's       
                                     the composition is mmap-port's own new text, its statement line sent       ):
   THE PROOF of the laid Both/DUA/Zi/A_isyncStmt.inflateSync_stmtA (        ) on the both image, composed from the
   both walks: entry (A_isyncEntA, + 0x0 .. + 0x164, or Z_BUF_ERROR to + 0x5fc) -> drain (A_isyncDrainA, .. + 0x368)
   -> search (A_isyncSearchA, .. + 0x4a8, or Z_DATA_ERROR to + 0x5fc) -> found: FoundPre (A_isyncFoundA, .. the call),
   the CALL of inflateReset (its strong contract A_irwStmt.inflateReset_stmtA_cur, the one Section hypothesis, under
   ZcLiftA.zliftD_seqA), FoundTail (A_isyncFoundA, + 0x4f0 .. + 0x5fc) -> exit (A_isyncExitA, + 0x5fc .. ret).
   The template is the ASan composition DUA/Zi/A_isyncA (mmap-port's           ,         ); the model side (DP/Zi/
   ZiSync14P, ZiSyncFinP) is unchanged. What the both code changes:
   - no fake frame: the 4-byte sync buffer and the found path's four spills are bytes of the call's own 144-byte frame
     at SB = SP - 144, so there is no frame block in the heap list, no frame release, no FrameOccA / FREL / FFA
     hypothesis; the entry's post is a plain prologue's frame rule (munch over [SP - 144, SP));
   - the closing kit (the ASan A_isyncCloseA) is local and smaller: the writes after the entry are to the z_stream,
     the state and the frame ([safeB]);
   - the premise `0 < |input| -> 0 < inp` of A_isyncSearchA is discharged here: a non-empty input lies in a live
     block (A_isyncStmt's in_heap_listIA, l.194-195), and every block lies above the image (AI_block_bounds). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateSync InflateIeq InflateInvW
  InflateCarDef InflateCarReq InflateCarrier InflateCarrier14.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.   (* to_bytes *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncEntA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncDrainA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncSearchA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncFoundA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_isyncExitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiSyncLemP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiReset2Rep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiResetU.   (* ir2p, conj_map2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcLiftA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiSync14P. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiSyncFinP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
Local Notation ZA0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
Local Notation ZF0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.
Local Ltac showg := match goal with |- ?G => idtac "GOAL:" G end.

(** the z_stream's cells under agreement on its 112 bytes *)
Ltac rwkI AZ := eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.rw_cells_keepK; [eassumption|]; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.agree_on_sub; [exact AZ| |];
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia.

(** the twin's core scalars the call reads are the model's *)
Lemma seq_coreI : forall s s', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateIeq.SEQ s s' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk s.
Proof. intros s s' (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; congruence. Qed.

(** the drain's four cells as one update of the twin: pre_sync, in either mode (SYNC: the same values) *)
Lemma drain_twinI : forall s md hd bt hv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.isk_rangesA s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s < 40 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncDrainA.drain_postA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s) = (md, hd, bt, hv) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s md) hd) bt) hv
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.isk_rangesA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s md) hd) bt) hv) /\ md = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.SYNC.
Proof.
  intros s md hd bt hv RG B40 E. unfold A_isyncDrainA.drain_postA in E.
  pose proof RG as RG0. unfold ZiRepA.isk_rangesA in RG0.
  assert (HB : 0 <= is_hold s /\ 0 <= is_bits s) by tauto. clear RG0.
  revert E. destruct (Z.eqb_spec (is_mode s) InflateState.SYNC) as [MS|MS]; intros E; cbv beta iota in E;
    injection E as <- <- <- <-.
  - assert (ES : iset_have (iset_bits (iset_hold (iset_mode s (is_mode s)) (is_hold s)) (is_bits s)) (is_have s) = s)
      by (destruct s; reflexivity).
    rewrite ES. split; [| split; [exact RG| exact MS]].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync. rewrite (proj2 (Z.eqb_eq _ _) MS). reflexivity.
  - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync_drain by lia. split; [reflexivity|]. split; [| reflexivity].
    apply A_isyncKitA.isk_rangesA_drainI; [exact RG|].
    destruct (InflateSync.syncsearch 0 _) as [g n] eqn:Eg. cbn [fst].
    unfold InflateSync.syncsearch in Eg. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.ss_loop_range _ _ _ _ _ Eg ltac:(lia)) as GR. lia.
Qed.

(** the search's count stays a 32-bit count from any start (at 4 or more it returns at once) *)
Lemma ss_loop_rangeI : forall l g j G N, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateSync.syncsearch_loop l g j = (G, N) -> 0 <= g < 2 ^ 32 -> 0 <= G < 2 ^ 32.
Proof.
  induction l as [|b l IH]; intros g j G N E Hg; cbn [InflateSync.syncsearch_loop] in E.
  - injection E as <- _. exact Hg.
  - revert E. destruct (Z.ltb_spec g 4) as [Lt|Ge]; intros E.
    + eapply IH; [exact E|]. destruct (b =? (if g <? 2 then 0 else 255)); [lia|]. destruct (negb (b =? 0)); lia.
    + injection E as <- _. exact Hg.
Qed.

(** a zero shadow across stores that miss it *)
Lemma shz0_carryI : forall (mE mX : mem) Wall P len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mE P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch Wall mE mX ->
  0 <= P -> P mod 8 = 0 -> 0 < len -> P + len <= 2 ^ 64 ->
  (forall a, P <= a < P + len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside Wall (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX P len.
Proof.
  intros mE mX Wall P len H MU P0 P8 L0 PH OUT.
  apply (ZiRepLawsA.shz0_keepK mE mX P len P0 P8 L0 H). intros a Ha. apply MU.
  rewrite Mem.wa_unsigned by (apply ZiRepLawsA.shadow_of_range; lia). exact (OUT a Ha).
Qed.

(** the ranges the blocks after the call's entry write: the z_stream, the state, the call's own frame *)
Definition safeB (pv S SP : Z) (iv : Z * Z) : Prop :=
  (pv <= fst iv /\ snd iv <= pv + 112) \/ (S <= fst iv /\ snd iv <= S + 7176) \/ (SP - 144 <= fst iv /\ snd iv <= SP).

Lemma outside_safeB : forall (G : Z * Z -> Prop) W x, Forall G W ->
  (forall iv, G iv -> ~ (fst iv <= x < snd iv)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x.
Proof.
  intros G W x FW H. induction FW as [|[l h] W' Hlh FW' IH]; cbn [outside]; [exact I|].
  split; [exact (H (l, h) Hlh)| exact IH].
Qed.

(** a shadow address as a quotient *)
Lemma shadow_divI : forall a, 0 <= a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a = a / 8 + 2147450880.
Proof. intros a Ha. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
Lemma shad_divI : forall a, 0 <= a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad a = a / 8 + 2147450880.
Proof. intros a Ha. unfold AsanEmbed.shad, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. lia. Qed.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

(** the z_stream's representation under agreement on its 112 bytes *)
Lemma zsrepA_keepI : forall mok za zf (m m' : mem) pv S z, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.zsrepA mok za zf m pv S z ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.agree_on m m' pv (pv + 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.zsrepA mok za zf m' pv S z.
Proof.
  intros mok za zf m m' pv S z ZS AZ.
  destruct ZS as (Zst & Zza & Zzf & Zop & Zti & Zto & Zdt & Zad & (ma & MOK & Zmsg)
                  & (ni & ai & no & ao & rs & C1 & C2 & C3 & C4 & C5) & R1 & R2 & R3 & R4 & P0 & P8 & P256).
  split; [rwkI AZ|]. split; [rwkI AZ|]. split; [rwkI AZ|]. split; [rwkI AZ|]. split; [rwkI AZ|].
  split; [rwkI AZ|]. split; [rwkI AZ|]. split; [rwkI AZ|].
  split; [exists ma; split; [exact MOK| rwkI AZ]|].
  split; [exists ni, ai, no, ao, rs; split; [rwkI AZ| split; [rwkI AZ| split; [rwkI AZ| split; [rwkI AZ| rwkI AZ]]]]|].
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj P0 (conj P8 P256)))))).
Qed.

(** the call's 40 work bytes (SB = SP - 144) as the found path's four spill words (SB .. SB + 32), four junk bytes and
    the 4-byte sync buffer (SB + 36): read on B l.120885 .. (`sb a7,36(sp)` .. `sb t0,39(sp)`) and l.120992
    (`add a7,sp,36`), the spills on B l.121099-       (`sd` to sp + 0 .. sp + 24) *)
Lemma frame40I : forall (m : mem) SB jk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m SB [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 40 jk] ->
  (exists j0 j8 j16 j24 : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m SB [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j16; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 j24])
  /\ exists c0 c1 c2 c3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (SB + 36) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 c0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 c1; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 c2; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1 c3].
Proof.
  intros m SB jk H.
  apply (rw_cells_split_CB psegs m SB [] 40 jk [] [8%nat; 8%nat; 8%nat; 8%nat; 4%nat; 4%nat]) in H; [| reflexivity].
  cbn [app mk_CB_cells] in H.
  lazymatch type of H with rw_cells _ _ _ [?a; ?b; ?c; ?d; ?e; ?f] =>
    pose proof (proj1 (Startup_kit.rw_cells_app psegs m SB [a; b; c; d] [e; f]) H) as (H1 & H2) end.
  cbn [cells_size csize Nat.add] in H2.
  lazymatch type of H2 with rw_cells _ _ _ [?e; ?f] =>
    pose proof (proj1 (Startup_kit.rw_cells_app psegs m _ [e] [f]) H2) as (_ & H3) end.
  cbn [cells_size csize Nat.add] in H3.
  split.
  - do 4 A_isyncKitA.c8ifyI H1. do 4 eexists. exact H1.
  - replace (SB + Z.of_nat 32 + Z.of_nat 4) with (SB + 36) in H3 by lia. exact (A_isyncKitA.cb4_c1I m _ _ H3).
Qed.

(** the image's data (the     cells and the runtime's cells live there) is untouched by writes over safe ranges *)
Lemma img_keepB : forall (m mX : mem) (SP lo pv S : Z) Wall,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + 144 <= SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch Wall m mX -> Forall (safeB pv S SP) Wall ->
  forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> mX x = m x.
Proof.
  intros m mX SP lo pv S Wall LOH LOS PVI SI MUX SAFE x Hx. apply MUX.
  apply (outside_safeB _ Wall _ SAFE). intros [l h] SF Hin. cbn [fst snd] in Hin. unfold safeB in SF. cbn [fst snd] in SF.
  unfold HIGHMEM_LO in LOH. destruct SF as [SF|[SF|SF]]; lia.
Qed.

Section IsyncA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  (** zlib 1.4: the found path CALLS inflateReset; its STRONG contract (A_irwStmt.inflateReset_stmtA_cur) is taken
      here, the composition's one Section hypothesis *)
  Hypothesis IR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.inflateReset_stmtA_cur AI RESV.

  (** an addressable range inside a heap block, from the heap at that memory (AI_block's shadow) *)
  Lemma shz_heapI : forall L RNG st LB0 (Mh : mem) p A n P len, AHEAPa L RNG st LB0 Mh ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB0 -> A <= P -> P + len <= A + n -> 0 < len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs Mh P len.
  Proof.
    intros L RNG st LB0 Mh p A n P len HM Hb B1 B2 Hl.
    pose proof (AMalloc_iface.AI_block AI L RNG st _ Mh p A n HM Hb) as (_ & (AB1 & AB2 & AB3 & AB4) & _ & _ & SB & _).
    pose proof (@ATOP_hi rc) as AHi.
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in AB1.
    apply (ShzHeapA.shz_of_ablock_any psegs Mh A n P len SB); [lia | lia | Z.div_mod_to_equations; lia | lia | lia | lia].
  Qed.

  Lemma shz0_heapI : forall L RNG st LB0 (Mh : mem) p A n P len, AHEAPa L RNG st LB0 Mh ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB0 -> A <= P -> P + len <= A + n -> 0 < len -> P mod 8 = 0 ->
    len mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs Mh P len.
  Proof.
    intros L RNG st LB0 Mh p A n P len HM Hb B1 B2 Hl P8 L8.
    pose proof (AMalloc_iface.AI_block_bounds AI L RNG st _ Mh _ HM Hb) as (Bb1 & _ & _).
    cbn [ABase.ab_addr] in Bb1. unfold ABase.AIMG_HI in Bb1.
    apply (GlobShzA.shz0_of_shz8A Mh P len ltac:(lia) P8 L8 Hl). exact (shz_heapI L RNG st LB0 Mh p A n P len HM Hb B1 B2 Hl).
  Qed.

  (** a block the library map names lies in the library list *)
  Lemma bmapA_inI : forall bl (LBL : list ablk3) b blk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA bl LBL b = Some blk -> In blk LBL.
  Proof.
    induction bl as [|[b' x] bl IH]; intros LBL b blk H; [destruct LBL; discriminate H|].
    destruct LBL as [|blk' LBL']; [discriminate H|]. cbn in H.
    destruct (b' =? b)%N; [injection H as <-; left; reflexivity| right; exact (IH _ _ _ H)].
  Qed.

  (** walk the machine first: an implMDA goal as an evtF goal whose continuation is that implMDA *)
  Local Ltac to_evtF :=
    match goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA ?RN ?c ?st ?Q ?ms0 =>
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcLiftA.implMDA_evtF RN c st Q (fun ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RN c st Q ms') ms0); [| intros ms' Hms'; exact Hms'] end.

  (** a row's zliftD whose run calls no hook (an empty log, the tick unchanged): its answer at the D-state as it was *)
  Lemma zliftD_noHookA : forall {A} RNG (mm : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zhooks OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zghost -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.SM OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zghost A) (d : DS) a s Q ms,
    mm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.hooksD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_fa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.mkG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d) []) =
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.MRet (a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.mkG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d) []) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG (Q (a, d) s RNG) ms ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_fa OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 mm d) s Q ms.
  Proof.
    intros A RNG mm d a s Q ms E H.
    apply (proj2 (ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0 mm d a _ RNG s Q ms E)).
    change (implMDA RNG (retD a (sd_alloc_n d (d_alloc_n d))) s Q ms).
    replace (sd_alloc_n d (d_alloc_n d)) with d by (destruct d; reflexivity).
    exact (ImplAKit.implMDA_ret RNG (a, d) s Q ms H).
  Qed.

  (** the frame rule: a client address (at sp = SP) off the stream is untouched by writes over safe ranges: the
      z_stream and the state are the stream's (P), the call's frame lies below SP, above every block, every client image
      range and every shadow address *)
  Lemma client_keepB : forall L RNG st (LB0 : list ablock) (Mh m mX : mem) (SP lo pv S : Z) (P : Z -> Prop) Wall,
    AHEAPa L RNG st LB0 Mh -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + 144 <= SP -> SP <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch Wall m mX -> Forall (safeB pv S SP) Wall ->
    (forall x, pv <= x < pv + 112 -> P x) -> (forall x, S <= x < S + 7176 -> P x) ->
    forall a, 0 <= a < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB0 SP a -> ~ P a -> mX (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a).
  Proof.
    intros L RNG st LB0 Mh m mX SP lo pv S P Wall HA LOA LOS SPH MUX SAFE PPV PS a Ha CA NP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    apply MUX. rewrite Mem.wa_unsigned by lia. apply (outside_safeB _ Wall a SAFE). intros [l h] SF Hin.
    cbn [fst snd] in Hin. unfold safeB in SF. cbn [fst snd] in SF.
    destruct SF as [SF|[SF|SF]]; [apply NP, PPV; lia| apply NP, PS; lia|].
    unfold AMalloc_iface.aclient_addr, ABase.in_ranges, ABase.in_block, ABase.in_fake in CA.
    destruct CA as [CA|[(iv & Hiv & CA)|[(b & Hb & CA)|(a' & [CA|[(iv & Hiv & CA)|(c & A & n & Hb & CA)]] & ->)]]].
    - lia.
    - pose proof (AMalloc_iface.AI_aci_img AI iv Hiv). unfold ABase.AIMG_HI in *. lia.
    - pose proof (AMalloc_iface.AI_block_bounds AI L RNG st LB0 Mh b HA Hb). lia.
    - rewrite shad_divI in Hin by lia. clear - Hin SF CA LOA LOS AL AH. Z.div_mod_to_equations. lia.
    - pose proof (AMalloc_iface.AI_aci_img AI iv Hiv). pose proof (AMalloc_iface.AI_aci_lo AI iv Hiv).
      rewrite shad_divI in Hin by lia. unfold ABase.AIMG_HI in *. Z.div_mod_to_equations. lia.
    - pose proof (AMalloc_iface.AI_block_bounds AI L RNG st LB0 Mh _ HA Hb) as (B1 & B2 & B3).
      cbn [ABase.ab_addr ABase.ab_size] in B1, B2, B3. unfold ABase.AIMG_HI in B1.
      rewrite shad_divI in Hin by lia. Z.div_mod_to_equations. lia.
  Qed.

  (** zlib 1.4: the call's post (A_isyncStmt.isync_postA over the hooked row) on an exit that called no hook: the
      D-state and the library list unchanged (the window kept, so ir2_frA frees nothing), the footprint the same; the
      memory side from the munch of every write since the call (over safe ranges), the heap and the representation at
      the return *)
  Lemma post_noneB : forall L RNG (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3) (FK : list ablock) HA (m mX : mem)
      (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (SP lo pv inp no ao S : Z) (inb : list Z) (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm) (ist ist' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (zr : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.ZRet)
      (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (Wall : list (Z * Z)),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk ist' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk ist -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.inf_blksA ist' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.inf_blksA ist ->
    AHEAPa L RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo SP ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.ISYNC_STACK_A <= SP -> SP <= 2 ^ 47 -> SP mod 16 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m SP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.ISYNC_STACK_A -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch Wall m mX -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m mX -> Forall (safeB pv S SP) Wall ->
    AHEAPa L RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) mX -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs mX ->
    (forall x, pv <= x < pv + 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.isyncX (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ist x) ->
    (forall x, S <= x < S + 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.isyncX (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) pv ist x) ->
    -2^31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zr_rc zr < 2^31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zr_consumed zr <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA mX (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) HA pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zr_strm zr) ist' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.zi_cursorsA mX pv (inp + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zr_consumed zr) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength inb - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zr_consumed zr) no ao ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR ist -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR ist') -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq ist' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.isync_postA AI ra (wz SP) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA
      lo pv inp no ao inb z ist m ((ist', zr), d) s RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz SP) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 s0 s1 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zr_rc zr)) y11 y12 y13 y14 y15 y16 y17
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
          FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None mX (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros L RNG d s LB LBL FK HA m mX ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc SP lo pv inp no ao S
      inb z ist ist' zr y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 Wall
      EWB IBX HP ST LOA LOH LOS SPH SP16 SZ0 FRM0 AEF RT PVM SM PVI SI MUX WMX SAFE HPX MIX PPV PS RRC RCO
      SRX CURX CARI CQX.
    assert (EFR : A_irwStmt.ir2_frA ist ist' = []).
    { unfold A_irwStmt.ir2_frA. rewrite EWB. destruct (is_window_blk ist); reflexivity. }
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold A_isyncStmt.ISYNC_STACK_A, A_irwStmt.IR_STACK_A, ABase.AFREE_STACK in LOS, SZ0.
    assert (IMK : forall x : word, AddrAU.img_lo <= bv_unsigned x < AddrAU.img_hi -> mX x = m x)
      by exact (img_keepB m mX SP lo pv S Wall LOH ltac:(lia) PVI SI MUX SAFE).
    unfold A_isyncStmt.isync_postA. rewrite EFR. cbn [LibRepA.lremsA LibRepA.bremsA app].
    split; [apply AFpZone.fpk_refl|].
    exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, mX.
    unfold HIGHMEM_LO in LOH. rewrite unsigned_lit by lia.
    split; [reflexivity|]. split; [exact FRM0|].
    split; [destruct d; reflexivity|].
    split; [exact HPX|]. split; [reflexivity|].
    split.
    { (* the     cells: in the image's data, untouched *)
      destruct AEF as (AE0 & AE4 & AE16 & (rest & RL & AEX)).
      unfold PAEF_BLOCK, PAEF_EXT in *.
      refine (conj _ (conj _ (conj _ (ex_intro _ rest (conj RL _))))).
      all: eapply ZiRepLawsA.rw_cells_keepK; [first [exact AE0| exact AE4| exact AE16| exact AEX]|].
      1: intros x Hx. 1: first [ lazymatch type of Hx with context [Z.of_nat (cells_size ?cs)] =>
                     let n := eval vm_compute in (Z.of_nat (cells_size cs)) in
                     lazymatch n with context [cells_size] => fail | context [length] => fail
                     | _ => change (Z.of_nat (cells_size cs)) with n in Hx end end
                 | cbn [cells_size csize Nat.add] in Hx ]. 1: rewrite ?length_app, ?length_map in Hx.
      1: apply IMK.
      1: first [ (rewrite Mem.wa_unsigned by (clear - Hx RL; lia); clear - Hx RL; lia) | (rewrite Mem.wa_unsigned by lia; lia) ].
      1: intros x Hx. 1: first [ lazymatch type of Hx with context [Z.of_nat (cells_size ?cs)] =>
                     let n := eval vm_compute in (Z.of_nat (cells_size cs)) in
                     lazymatch n with context [cells_size] => fail | context [length] => fail
                     | _ => change (Z.of_nat (cells_size cs)) with n in Hx end end
                 | cbn [cells_size csize Nat.add] in Hx ]. 1: rewrite ?length_app, ?length_map in Hx.
      1: apply IMK.
      1: first [ (rewrite Mem.wa_unsigned by (clear - Hx RL; lia); clear - Hx RL; lia) | (rewrite Mem.wa_unsigned by lia; lia) ].
      1: intros x Hx. 1: first [ lazymatch type of Hx with context [Z.of_nat (cells_size ?cs)] =>
                     let n := eval vm_compute in (Z.of_nat (cells_size cs)) in
                     lazymatch n with context [cells_size] => fail | context [length] => fail
                     | _ => change (Z.of_nat (cells_size cs)) with n in Hx end end
                 | cbn [cells_size csize Nat.add] in Hx ]. 1: rewrite ?length_app, ?length_map in Hx.
      1: apply IMK.
      1: first [ (rewrite Mem.wa_unsigned by (clear - Hx RL; lia); clear - Hx RL; lia) | (rewrite Mem.wa_unsigned by lia; lia) ].
      1: intros x Hx. 1: first [ lazymatch type of Hx with context [Z.of_nat (cells_size ?cs)] =>
                     let n := eval vm_compute in (Z.of_nat (cells_size cs)) in
                     lazymatch n with context [cells_size] => fail | context [length] => fail
                     | _ => change (Z.of_nat (cells_size cs)) with n in Hx end end
                 | cbn [cells_size csize Nat.add] in Hx ]. 1: rewrite ?length_app, ?length_map in Hx.
      1: apply IMK.
      1: first [ (rewrite Mem.wa_unsigned by (clear - Hx RL; lia); clear - Hx RL; lia) | (rewrite Mem.wa_unsigned by lia; lia) ]. }
    split; [exact MIX|].
    split; [exact (A_updwinF.rt_cellsA_eq_on m mX RT IMK)|].
    split; [exact (A_isyncKitA.stk_wmonoI m mX lo SP ST WMX ltac:(lia))|].
    split.
    { (* the stack's shadow window under SP: shadow bytes, apart from every safe range *)
      unfold A_isyncStmt.ISYNC_STACK_A, A_irwStmt.IR_STACK_A, ABase.AFREE_STACK. unfold stk_shz0 in SZ0 |- *.
      apply (shz0_carryI m mX Wall (SP - (144 + (144 + 8192))) (144 + (144 + 8192)) SZ0 MUX);
        [lia| clear - SP16; Z.div_mod_to_equations; lia| lia| lia|].
      intros a Ha. apply (outside_safeB _ Wall _ SAFE). intros [l h] SF Hin. cbn [fst snd] in Hin.
      unfold safeB in SF. cbn [fst snd] in SF. rewrite shadow_divI in Hin by lia.
      unfold amem_rng, SHB, HIGHMEM_LO in PVM, SM.
      clear - Ha Hin SF PVM SM LOS LOA AL SPH. destruct SF as [SF|[SF|SF]]; Z.div_mod_to_equations; lia. }
    split.
    { intros a Ha CA NX. split; [| apply WMX].
      exact (client_keepB L RNG (psa_m s) _ m m mX SP lo pv S _ Wall HP LOA ltac:(lia) SPH MUX SAFE PPV PS a Ha CA NX). }
    split; [exact RRC|]. split; [exact RCO|].
    split; [rewrite IBX; apply Permutation_refl|].
    split; [exact SRX|]. split; [exact CURX|]. split; [exact CARI| exact CQX].
  Qed.

  (** the composition: A_isyncStmt.inflateSync_stmtA AI RESV on the both image *)
  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma isync_c4A :
    forall (L : alayout),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (LB LBL : list ablk3),
    forall (FK : list ablock),
    forall (HA : Z -> option Z),
    forall (m : mem),
    forall (ra gp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo pv inp no ao : Z),
    forall (inb : list Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    let LB0 : list ablock := map to_ablock (LB ++ LBL) ++ FK in
    forall (HP : AHEAPa L RNG (psa_m s) LB0 m),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (MI : mem_inv psegs m),
    forall (RT : RtCellsA.rt_cellsA m),
    forall (SP : Z),
    forall (ST : stk psegs m lo SP),
    forall (LOA : ATOP + 4096 <= lo),
    forall (LOH : 17594333495296 <= lo),
    forall (LOS : lo + (144 + (144 + 8192)) <= SP),
    forall (SPT : SP <= ABase.al_top L),
    forall (SP16 : SP mod 16 = 0),
    forall (SZ0 : stk_shz0 psegs m SP (144 + (144 + 8192))),
    forall (RA2 : bv_unsigned ra mod 2 = 0),
    forall (FRM0 : frm0 fc),
    forall (RSTK : rng RNG lo (ABase.al_top L - lo)),
    forall (RSTKS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo)),
    forall (RIMG : rng RNG AddrAU.img_lo (AddrAU.seg3_hi - AddrAU.img_lo)),
    forall (RIMGS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.seg3_hi - shadow_of AddrAU.img_lo)),
    let Lm : N -> option ablk3 := LibRepA.bmapA (d_blocks d) LBL in
    forall (CQ : InflateCarReq.CARq ist),
    forall (CKTIE : is_wrap ist = 0 -> is_flags ist = -1),
    forall (bq : ablk3),
    forall (BQ1 : ab3_addr bq <= pv),
    forall (BQ2 : pv + 112 <= ab3_addr bq + ab3_size bq),
    forall (BITS : is_bits ist < 40),
    forall (INL : zlength inb < 2 ^ 32),
    forall (INS : inp + zlength inb <= lo \/ SP <= inp),
    forall (INSHZ : 0 < zlength inb -> shz psegs m inp (zlength inb) /\ A_isyncStmt.in_heap_listIA LB0 inp (zlength inb)),
    forall (RIN : 0 < zlength inb -> rng RNG inp (zlength inb) /\ rng RNG (shadow_of inp) (Z.of_nat (nshz inp (zlength inb)))),
    forall (TOP47 : ABase.al_top L <= 2 ^ 47),
    forall (AF1 : ABase.AIMG_HI <= ABase.al_fake L),
    forall (AF2 : ABase.al_fake L + 11571200 <= ATOP),
    forall (s' : inflate_state),
    forall (SQR : ZiSeqR.SEQr ist s'),
    forall (S W h0 : Z),
    forall (SAt : ZiRepA.srep_infA_at_hz ZA0 ZF0 (ZRepA.hka_hdr ZRepA.HKA_FA) m Lm HA pv z s' S W h0),
    forall (ZSR : ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m pv S z),
    forall (GZ : ZRepA.gzh_addrA HA (is_head s') h0),
    forall (SC : ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head s' h0)),
    forall (WN : W <> 0 -> MemRel.cells Segs6a.s6a_segs m W 1 1 (arr_len (is_window s')) (arr_get (is_window s'))),
    forall (RG : ZiRepA.isk_rangesA s'),
    forall (IV : ZiRepA.isk_invA s' S W pv),
    forall (S16 : S mod 16 = 0),
    forall (SI : AddrAU.seg3_hi <= S),
    forall (SH47 : S + 7176 <= 2 ^ 47),
    forall (SM : amem_rng S 7176),
    forall (PVI : AddrAU.seg3_hi <= pv),
    forall (PVM : amem_rng pv 112),
    forall (WEQ : W = 0 <-> is_window_blk s' = None),
    forall (WIV : W <> 0 -> 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ W mod 16 = 0 /\ AddrAU.seg3_hi <= W /\ W + arr_len (is_window s') <= 2 ^ 47 /\ amem_rng W (arr_len (is_window s'))),
    forall (ZR1 : 0 <= zs_total_in z < 2 ^ 64),
    forall (ZR2 : 0 <= zs_total_out z < 2 ^ 64),
    forall (ZR3 : 0 <= zs_adler z < 2 ^ 64),
    forall (ZR4 : - 2 ^ 31 <= zs_data_type z < 2 ^ 31),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
    forall (SZP : shz0 psegs m pv 112),
    forall (SZS : shz0 psegs m S 7176),
    forall (SZW : W <> 0 -> shz psegs m W (arr_len (is_window s'))),
    forall (WW : W <> 0 -> wr_at psegs m W (arr_len (is_window s'))),
    forall (APS : pv + 112 <= S \/ S + 7176 <= pv),
    forall (APW : W <> 0 -> (pv + 112 <= W \/ W + arr_len (is_window s') <= pv) /\ (S + 7176 <= W \/ W + arr_len (is_window s') <= S)),
    forall (ESB : is_self_blk s' = is_self_blk ist),
    forall (EWB : is_window_blk s' = is_window_blk ist),
    forall (EHD : is_head s' = is_head ist),
    forall (pS : aptrA),
    forall (AS nS : Z),
    forall (LS : Lm (is_self_blk s') = Some (pS, AS, nS)),
    forall (ES : S = AS + 32),
    forall (ESZ : S + 7176 <= AS + nS),
    forall (NBS : 1 <= nS <= ABase.AREQMAX),
    forall (N0S : 0 <= nS),
    forall (ATPS : AS + nS <= ATOP),
    forall (A16S : AS mod 16 = 0),
    forall (R1S : rng RNG AS nS),
    forall (R2S : rng RNG (AsanEmbed.shad AS) (AsanEmbed.shlen (nS + 7))),
    forall (bp : ablock),
    forall (BP1 : ABase.ab_addr bp <= pv),
    forall (BP2 : pv + 112 <= ABase.ab_addr bp + ABase.ab_size bp),
    forall (PV47 : pv + 112 <= 2 ^ 47),
    forall (APV : pv >= SP \/ pv + 112 <= lo),
    forall (PVS : pv + 112 <= lo \/ SP <= pv),
    forall (RPV : rng RNG pv 112),
    forall (RPV14 : rng RNG (shadow_of pv) 14),
    forall (WBLK : W <> 0 -> exists (pW : aptrA) (AW nW : Z), In {| ABase.ab_kind := ABase.ABHeap pW; ABase.ab_addr := AW; ABase.ab_size := nW |} LB0 /\ AW <= W /\ W + arr_len (is_window s') <= AW + nW),
    forall (RMD : 16180 <= is_mode s' <= 16211),
    forall (RBT : 0 <= is_bits s' < 2 ^ 32 /\ is_bits s' < 64),
    forall (RBH : 0 <= is_hold s' < 2 ^ is_bits s'),
    forall (RHV : 0 <= is_have s' < 2 ^ 32),
    forall (RWRF : - 2 ^ 31 <= is_wrap s' < 2 ^ 31 /\ - 2 ^ 31 <= is_flags s' < 2 ^ 31 /\ 0 <= is_wbits s' < 2 ^ 32),
    forall (CNI : rw_cells psegs m (pv + 0) [C8 (wz inp)]),
    forall (CAI : rw_cells psegs m (pv + 8) [C4 (wz (zlength inb))]),
    forall (CNO : rw_cells psegs m (pv + 24) [C8 (wz no)]),
    forall (CAO : rw_cells psegs m (pv + 32) [C4 (wz ao)]),
    forall (NLT : 0 <= zlength inb),
    forall (EMD : is_mode s' = is_mode ist),
    forall (EBT : is_bits s' = is_bits ist),
    forall (EHL : is_hold s' = is_hold ist),
    forall (EFL : is_flags s' = is_flags ist),
    forall (EWR : is_wrap s' = is_wrap ist),
    forall (EWB' : is_wbits s' = is_wbits ist),
    forall (EWBK : is_window_blk s' = is_window_blk ist),
    forall (SPH : SP <= 2 ^ 47),
    forall (CKF : Inflate.inflateStateCheck ist = false),
    forall (PPV : forall x : Z, pv <= x < pv + 112 -> A_isyncStmt.isyncX Lm pv ist x),
    forall (PS : forall x : Z, S <= x < S + 7176 -> A_isyncStmt.isyncX Lm pv ist x),
    forall (RZA : 0 < ZA0 < 2 ^ 64),
    forall (RZF : 0 < ZF0 < 2 ^ 64),
    forall (RS7 : rng RNG S 7176),
    forall (RSS : rng RNG (shadow_of S) 897),
    forall (SM' : 0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47),
    forall (PVM' : 0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47),
    forall (INAM' : 0 <= inp /\ inp + zlength inb <= 2147450880 \/ 17594333495296 <= inp /\ inp + zlength inb <= 2 ^ 47),
    forall (SAT : S + 7176 <= SP - 144),
    forall (RFR : rng RNG (SP - 144) 144),
    forall (INP0 : 0 < zlength inb -> 0 < inp),
    forall (LEN : Z.of_nat (length (to_bytes inb)) = zlength inb),
    forall (m' : mem) (jk : list byte) (y12 y13 y15 : word), munch [(SP - 144, SP)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> RtCellsA.rt_cellsA m' -> stk psegs m' lo (SP - 144) -> rw_cells psegs m' (SP - 144) [CB 40 jk] -> rw_cells psegs m' (SP - 104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] -> zlength inb = 0 -> is_bits s' < 8 -> implMDA RNG (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk : zhooks zghost => InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) s (A_isyncStmt.isync_postA AI ra (wz SP) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp no ao inb z ist m) (MS (mkR ra (wz (SP - 144)) gp (wz RATP_A) t0 t1 t2 (wz (pv + 72)) s1 (wz pv) (wz (-5)) y12 y13 (wz ((Z.shiftr (pv + 8) 3) + 2147450880)) y15 a6 a7 s2 s3 (wz S) (wz 2147450880) (wz ((Z.shiftr (pv + 72) 3) + 2147450880)) s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz (addr! (AddrAU.f_inflateSync + 0x5fc))) fc None m' (seg_rom psegs)).
  Proof.
    intros L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv inp no ao inb z ist LB0 HP AEF SCH AN0 AN1 MI RT SP ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 RSTK RSTKS RIMG RIMGS Lm CQ CKTIE bq BQ1 BQ2 BITS INL INS INSHZ RIN TOP47 AF1 AF2 s' SQR S W h0 SAt ZSR GZ SC WN RG IV S16 SI SH47 SM PVI PVM WEQ WIV ZR1 ZR2 ZR3 ZR4 PV0 PV8 PVH SZP SZS SZW WW APS APW ESB EWB EHD pS AS nS LS ES ESZ NBS N0S ATPS A16S R1S R2S bp BP1 BP2 PV47 APV PVS RPV RPV14 WBLK RMD RBT RBH RHV RWRF CNI CAI CNO CAO NLT EMD EBT EHL EFL EWR EWB' EWBK SPH CKF PPV PS RZA RZF RS7 RSS SM' PVM' INAM' SAT RFR INP0 LEN.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      intros mE jk y12 y13 y15 MUE WME MIE RTE STE FRL FRH L0 B8.
      to_evtF.
      eapply (A_isyncExitA.isync_exitA_ok RNG mE FR fc _ SP (-5) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [ clear - LOA AL LOS; lia | exact SPH | exact SP16 | exact FRH | exact RFR | ].
      (* the model: Z_BUF_ERROR with no hook called (ZiSync14P.sync14_buf), the D-state as it was *)
      apply (zliftD_noHookA RNG _ d (ist, ZIface.mkZRet 0 [] z Z_BUF_ERROR) s _ _).
      { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSync14P.sync14_buf; [exact CKF|]. rewrite L0, Z.eqb_refl. cbn [andb]. apply Z.ltb_lt.
        rewrite <- EBT. exact B8. }
      apply evtF_done.
      (* the heap at mE: the frame is client stack *)
      assert (HAE : AHEAPa L RNG (psa_m s) LB0 mE).
      { refine (AMalloc_iface.AI_frame AI L RNG (psa_m s) LB0 m mE [(SP - 144, SP)] HP MUE WME _).
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd].
        unfold AMalloc_iface.aclient_range, AMalloc_iface.aclient_app_range. left; left. clear - LOS LOA SPH. lia. }
      (* the stream's bytes: off the frame *)
      assert (KE : forall x, 0 <= x < 2 ^ 64 -> ~ (SP - 144 <= x < SP) -> mE (Mem.wa x) = m (Mem.wa x))
        by (intros x X0 Ho; apply MUE; rewrite Mem.wa_unsigned by (clear - X0; lia); cbn [outside]; exact (conj Ho I)).
      refine (post_noneB L RNG d s LB LBL FK HA m mE ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                FR fc SP lo pv inp no ao S inb z ist ist (ZIface.mkZRet 0 [] z Z_BUF_ERROR)
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ [(SP - 144, SP)] eq_refl eq_refl HP ST LOA LOH LOS SPH
                SP16 SZ0 FRM0 AEF RT PVM SM PVI SI MUE WME _ HAE MIE PPV PS _ _ _ _ (fun H => H) CQ).
      + apply Forall_cons; [| apply Forall_nil]. unfold safeB. cbn [fst snd]. right; right. clear; lia.
      + cbn [zr_rc]. unfold Z_BUF_ERROR. lia.
      + cbn [zr_consumed]. lia.
      + cbn [zr_strm]. unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
        exists s'. split; [exact SQR|]. exists S, W, h0.
        apply (A_isyncKitA.srep_infA_at_updA m mE Lm HA pv z z s' s' S W h0 h0 SAt).
        * intros x Hx. apply KE; [clear - Hx SI SH47; lia| clear - Hx SAT; lia].
        * intros NW x Hx. destruct (WBLK NW) as (pW & AW & nW & HW & W1 & W2).
          pose proof (AMalloc_iface.AI_block_bounds AI L RNG (psa_m s) LB0 m _ HP HW) as (Bb1 & _ & Bb3).
          cbn [ABase.ab_addr ABase.ab_size] in Bb1, Bb3. unfold ABase.AIMG_HI in Bb1.
          apply KE; clear - Hx W1 W2 Bb1 Bb3 AH LOA LOS AL; lia.
        * exact WME.
        * apply (zsrepA_keepI _ _ _ m mE pv S z ZSR). intros x Hx.
          apply KE; [clear - Hx PV0 PV47; lia| clear - Hx PVS LOS; lia].
        * exact GZ.
        * unfold ISLayout.isl_scalars in SC |- *. eapply ZiRepLawsA.fields_keepK;
            [exact SC| exact ISLayout.isl_layout_within| clear - SI; lia| unfold ISLayout.isl_SIZE; clear - SH47; lia|].
          intros x Hx. unfold ISLayout.isl_SIZE in Hx. apply KE; [clear - Hx SI SH47; lia| clear - Hx SAT; lia].
        * reflexivity.
        * reflexivity.
        * reflexivity.
        * reflexivity.
        * reflexivity.
        * reflexivity.
        * exact RG.
        * exact IV.
        * unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. split; [|split].
          -- apply (shz0_carryI m mE _ pv 112 SZP MUE ltac:(clear - PV0; lia) PV8 ltac:(lia) ltac:(clear - PV47; lia)).
             intros a Ha. cbn [outside]. split; [| exact I]. rewrite shadow_divI by (clear - Ha PV0; lia).
             clear - Ha PV47 LOH LOS. Z.div_mod_to_equations. lia.
          -- apply (shz0_carryI m mE _ S 7176 SZS MUE ltac:(clear - SI; lia)
                      ltac:(clear - S16; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(clear - SH47; lia)).
             intros a Ha. cbn [outside]. split; [| exact I]. rewrite shadow_divI by (clear - Ha SI; lia).
             clear - Ha SH47 LOH LOS. Z.div_mod_to_equations. lia.
          -- intros NW. destruct (WBLK NW) as (pW & AW & nW & HW & W1 & W2). destruct (WIV NW) as (WB & WL & _).
             apply (shz_heapI L RNG (psa_m s) LB0 mE pW AW nW W _ HAE HW W1 W2). rewrite WL.
             apply Z.pow_pos_nonneg; clear - WB; lia.
      + cbn [zr_consumed]. rewrite Z.add_0_r, Z.sub_0_r.
        assert (KP : ZiRepLawsA.agree_on m mE pv (pv + 112))
          by (intros x Hx; apply KE; [clear - Hx PV0 PV47; lia| clear - Hx PVS LOS; lia]).
        unfold A_isyncStmt.zi_cursorsA. clear - KP CNI CAI CNO CAO.
        refine (conj _ (conj _ (conj _ _))).
        * eapply ZiRepLawsA.rw_cells_keepK; [exact CNI| eapply ZiRepLawsA.agree_on_sub; [exact KP| |]; cbn; lia].
        * eapply ZiRepLawsA.rw_cells_keepK; [exact CAI| eapply ZiRepLawsA.agree_on_sub; [exact KP| |]; cbn; lia].
        * eapply ZiRepLawsA.rw_cells_keepK; [exact CNO| eapply ZiRepLawsA.agree_on_sub; [exact KP| |]; cbn; lia].
        * eapply ZiRepLawsA.rw_cells_keepK; [exact CAO| eapply ZiRepLawsA.agree_on_sub; [exact KP| |]; cbn; lia].
  Qed.

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma isync_c3A :
    forall (L : alayout),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (LB LBL : list ablk3),
    forall (FK : list ablock),
    forall (HA : Z -> option Z),
    forall (m : mem),
    forall (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word),
    forall (lo pv inp no ao : Z),
    forall (inb : list Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    let LB0 : list ablock := map to_ablock (LB ++ LBL) ++ FK in
    forall (HP : AHEAPa L RNG (psa_m s) LB0 m),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (MI : mem_inv psegs m),
    forall (SP : Z),
    forall (ST : stk psegs m lo SP),
    forall (LOA : ATOP + 4096 <= lo),
    forall (LOH : 17594333495296 <= lo),
    forall (LOS : lo + (144 + (144 + 8192)) <= SP),
    forall (SPT : SP <= ABase.al_top L),
    forall (SP16 : SP mod 16 = 0),
    forall (SZ0 : stk_shz0 psegs m SP (144 + (144 + 8192))),
    forall (RA2 : bv_unsigned ra mod 2 = 0),
    forall (RSTK : rng RNG lo (ABase.al_top L - lo)),
    forall (RSTKS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo)),
    forall (RIMG : rng RNG AddrAU.img_lo (AddrAU.seg3_hi - AddrAU.img_lo)),
    forall (RIMGS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.seg3_hi - shadow_of AddrAU.img_lo)),
    let Lm : BinNums.N -> option ablk3 := LibRepA.bmapA (d_blocks d) LBL in
    forall (CQ : InflateCarReq.CARq ist),
    forall (CW : InflateCarReq.CARw ist),
    forall (CKTIE : is_wrap ist = 0 -> is_flags ist = -1),
    forall (bq : ablk3),
    forall (BQI : In bq LB),
    forall (BQ1 : ab3_addr bq <= pv),
    forall (BQ2 : pv + 112 <= ab3_addr bq + ab3_size bq),
    forall (BITS : is_bits ist < 40),
    forall (INL : zlength inb < 2 ^ 32),
    forall (INS : inp + zlength inb <= lo \/ SP <= inp),
    forall (INSHZ : 0 < zlength inb -> shz psegs m inp (zlength inb) /\ A_isyncStmt.in_heap_listIA LB0 inp (zlength inb)),
    forall (RIN : 0 < zlength inb -> rng RNG inp (zlength inb) /\ rng RNG (shadow_of inp) (Z.of_nat (nshz inp (zlength inb)))),
    forall (TOP47 : ABase.al_top L <= 2 ^ 47),
    forall (AF1 : ABase.AIMG_HI <= ABase.al_fake L),
    forall (AF2 : ABase.al_fake L + 11571200 <= ATOP),
    forall (s' : inflate_state),
    forall (S W h0 : Z),
    forall (SQ : InflateIeq.SEQ ist s'),
    forall (SC : ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head s' h0)),
    forall (WN : W <> 0 -> MemRel.cells Segs6a.s6a_segs m W 1 1 (arr_len (is_window s')) (arr_get (is_window s'))),
    forall (S16 : S mod 16 = 0),
    forall (SI : AddrAU.seg3_hi <= S),
    forall (SH47 : S + 7176 <= 2 ^ 47),
    forall (SM : amem_rng S 7176),
    forall (PVI : AddrAU.seg3_hi <= pv),
    forall (PVM : amem_rng pv 112),
    forall (WEQ : W = 0 <-> is_window_blk s' = None),
    forall (WIV : W <> 0 -> 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ W mod 16 = 0 /\ AddrAU.seg3_hi <= W /\ W + arr_len (is_window s') <= 2 ^ 47 /\ amem_rng W (arr_len (is_window s'))),
    forall (ZR1 : 0 <= zs_total_in z < 2 ^ 64),
    forall (ZR2 : 0 <= zs_total_out z < 2 ^ 64),
    forall (ZR3 : 0 <= zs_adler z < 2 ^ 64),
    forall (ZR4 : - 2 ^ 31 <= zs_data_type z < 2 ^ 31),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
    forall (SZW : W <> 0 -> shz psegs m W (arr_len (is_window s'))),
    forall (WW : W <> 0 -> wr_at psegs m W (arr_len (is_window s'))),
    forall (APS : pv + 112 <= S \/ S + 7176 <= pv),
    forall (APW : W <> 0 -> (pv + 112 <= W \/ W + arr_len (is_window s') <= pv) /\ (S + 7176 <= W \/ W + arr_len (is_window s') <= S)),
    forall (ESB : is_self_blk s' = is_self_blk ist),
    forall (EWB : is_window_blk s' = is_window_blk ist),
    forall (EHD : is_head s' = is_head ist),
    forall (pS : aptrA),
    forall (AS nS : Z),
    forall (LS : Lm (is_self_blk s') = Some (pS, AS, nS)),
    forall (ES : S = AS + 32),
    forall (ESZ : S + 7176 <= AS + nS),
    forall (BSI : In (to_ablock (pS, AS, nS)) LB0),
    forall (NBS : 1 <= nS <= ABase.AREQMAX),
    forall (N0S : 0 <= nS),
    forall (ATPS : AS + nS <= ATOP),
    forall (A16S : AS mod 16 = 0),
    forall (R1S : rng RNG AS nS),
    forall (R2S : rng RNG (AsanEmbed.shad AS) (AsanEmbed.shlen (nS + 7))),
    forall (bp : ablock),
    forall (BPI : In bp LB0),
    forall (BP1 : ABase.ab_addr bp <= pv),
    forall (BP2 : pv + 112 <= ABase.ab_addr bp + ABase.ab_size bp),
    forall (PV47 : pv + 112 <= 2 ^ 47),
    forall (APV : pv >= SP \/ pv + 112 <= lo),
    forall (PVS : pv + 112 <= lo \/ SP <= pv),
    forall (RPV : rng RNG pv 112),
    forall (RPV14 : rng RNG (shadow_of pv) 14),
    forall (RMD : 16180 <= is_mode s' <= 16211),
    forall (RBT : 0 <= is_bits s' < 2 ^ 32 /\ is_bits s' < 64),
    forall (RBH : 0 <= is_hold s' < 2 ^ is_bits s'),
    forall (RHV : 0 <= is_have s' < 2 ^ 32),
    forall (RWRF : - 2 ^ 31 <= is_wrap s' < 2 ^ 31 /\ - 2 ^ 31 <= is_flags s' < 2 ^ 31 /\ 0 <= is_wbits s' < 2 ^ 32),
    forall (CNO : rw_cells psegs m (pv + 24) [C8 (wz no)]),
    forall (CAO : rw_cells psegs m (pv + 32) [C4 (wz ao)]),
    forall (NLT : 0 <= zlength inb),
    forall (EMD : is_mode s' = is_mode ist),
    forall (EBT : is_bits s' = is_bits ist),
    forall (EHL : is_hold s' = is_hold ist),
    forall (EFL : is_flags s' = is_flags ist),
    forall (EWR : is_wrap s' = is_wrap ist),
    forall (EWB' : is_wbits s' = is_wbits ist),
    forall (EWBK : is_window_blk s' = is_window_blk ist),
    forall (SPH : SP <= 2 ^ 47),
    forall (CKF : Inflate.inflateStateCheck ist = false),
    forall (PPV : forall x : Z, pv <= x < pv + 112 -> A_isyncStmt.isyncX Lm pv ist x),
    forall (PS : forall x : Z, S <= x < S + 7176 -> A_isyncStmt.isyncX Lm pv ist x),
    forall (RZA : 0 < ZA0 < 2 ^ 64),
    forall (RZF : 0 < ZF0 < 2 ^ 64),
    forall (RS7 : rng RNG S 7176),
    forall (RSS : rng RNG (shadow_of S) 897),
    forall (SM' : 0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47),
    forall (PVM' : 0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47),
    forall (INAM' : 0 <= inp /\ inp + zlength inb <= 2147450880 \/ 17594333495296 <= inp /\ inp + zlength inb <= 2 ^ 47),
    forall (SAT : S + 7176 <= SP - 144),
    forall (RFR : rng RNG (SP - 144) 144),
    forall (INP0 : 0 < zlength inb -> 0 < inp),
    forall (LEN : Z.of_nat (length (to_bytes inb)) = zlength inb),
    forall (mE : mem),
    forall (WME : wmono psegs m mE),
    forall (MIE : mem_inv psegs mE),
    forall (FRH : rw_cells psegs mE (SP - 104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (KC : zlength inb <> 0 \/ 8 <= is_bits s'),
    forall (mD : mem),
    forall (WMD : wmono psegs mE mD),
    forall (MID : mem_inv psegs mD),
    forall (md hd bt hv : Z),
    forall (EDP : A_isyncDrainA.drain_postA (is_mode s') (is_bits s') (is_hold s') (is_have s') = (md, hd, bt, hv)),
    forall (RHVd : 0 <= hv < 2 ^ 32),
    forall (WMED : wmono psegs m mD),
    forall (INSD : 0 < zlength inb -> shz psegs mD inp (zlength inb)),
    forall (RPV24 : rng RNG pv 24),
    forall (RPVS3 : rng RNG (shadow_of pv) 3),
    forall (mS : mem),
    forall (N : Z),
    forall (WMS : wmono psegs mD mS),
    forall (MIS : mem_inv psegs mS),
    forall (ESS : InflateSync.syncsearch_loop inb hv 0 = (4, N)),
    forall (RNN : 0 <= N <= zlength inb),
    forall (CNIs : rw_cells psegs mS pv [C8 (wz (inp + N))]),
    forall (CAIs : rw_cells psegs mS (pv + 8) [C4 (wz (zlength inb - N))]),
    forall (EPS : ZiSyncLemP.pre_sync s' = iset_have (iset_bits (iset_hold (iset_mode s' md) hd) bt) hv),
    forall (EMDd : md = SYNC),
    forall (WMA : wmono psegs m mS),
    forall (MUES : munch [(SP - 144 + 36, SP - 144 + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160); (S + 156, S + 160); (pv, pv + 24)] mE mS),
    forall (WMES : wmono psegs mE mS),
    forall (NR32 : 0 <= N < 2 ^ 32),
    forall (KPF : forall a b : Z, pv + 24 <= a -> b <= pv + 112 -> ZiRepLawsA.agree_on m mS a b),
    forall (RFL : - 2 ^ 31 <= is_flags s' < 2 ^ 31),
    forall (RSB : rng RNG (SP - 144) 32),
    forall (mF : mem),
    forall (MUF : munch [(SP - 144, SP - 144 + 32)] mS mF),
    forall (WMF : wmono psegs mS mF),
    forall (MIF : mem_inv psegs mF),
    forall (CSPF : rw_cells psegs mF (SP - 144) (A_isyncFoundA.found_spillsA S)),
    forall (NBUF : (zlength inb =? 0) && (is_bits ist <? 8) = false),
    forall (ESS4 : InflateSync.syncsearch_loop inb (is_have (ZiSyncLemP.pre_sync s')) 0 = (4, N)),
    forall (ESm : InflateSync.syncsearch (is_have (ZiSyncLemP.pre_sync ist)) inb = (4, N)),
    forall (EFk : is_flags (ZiSyncLemP.pre_sync ist) = is_flags ist),
    forall (EWRk : is_wrap (ZiSyncLemP.pre_sync ist) = is_wrap ist),
    forall (ECk : is_check (ZiSyncLemP.pre_sync ist) = is_check ist),
    forall (EWbk : is_wbits (ZiSyncLemP.pre_sync ist) = is_wbits ist),
    forall (ESk : is_self_blk (ZiSyncLemP.pre_sync ist) = is_self_blk ist),
    forall (EWk : is_window_blk (ZiSyncLemP.pre_sync ist) = is_window_blk ist),
    forall (CK2 : Inflate.inflateStateCheck (ZiSyncFinP.sync14_s ist 4) = false),
    forall (WN2 : is_wbits (ZiSyncFinP.sync14_s ist 4) = 0 -> is_window_blk (ZiSyncFinP.sync14_s ist 4) = None),
    forall (s3m : inflate_state),
    forall (z3 : zstrm),
    forall (g3 : zghost),
    forall (ER : InflateSync.inflateResetH_m (hooksD req_fa G0) (ZiSyncFinP.sync14_s ist 4) (ZiSyncFinP.sync14_z z N) {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (s3m, z3, Z_OK, g3)),
    forall (EGS : zg_sched32 g3 = zg_sched32 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}),
    forall (EGC : zg_cfg g3 = zg_cfg {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |}),
    forall (WN3 : is_wbits s3m = 0 -> is_window_blk s3m = None),
    forall (EG3 : g3 = {| zg_tick := zg_tick g3; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := zg_log g3 |}),
    forall (EH : InflateSync.V14.inflateSync_m ivar_16 (hooksD req_fa G0) ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |} {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (ZiSyncFinP.sync14_fin (is_flags (ZiSyncLemP.pre_sync ist)) s3m, {| zr_consumed := N; zr_output := []; zr_strm := ZiSyncFinP.sync14_zfin (ZiSyncFinP.sync14_z z N) z3; zr_rc := Z_OK |}, g3)),
    forall (MUEF : munch [(SP - 144, SP); (SP - 144 + 36, SP - 144 + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160); (S + 156, S + 160); (pv, pv + 24); (SP - 144, SP - 144 + 32)] m mF),
    forall (WMTF : wmono psegs m mF),
    forall (SAFEF : Forall (safeB pv S SP) [(SP - 144, SP); (SP - 144 + 36, SP - 144 + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160); (S + 156, S + 160); (pv, pv + 24); (SP - 144, SP - 144 + 32)]),
    forall (EIB : LibRepA.inf_blksA (ZiSyncFinP.sync14_s ist 4) = LibRepA.inf_blksA ist),
    forall (d1 : DS) (s12 : PStateA) (RNG1 : footprint) (ms1 : machine_state), A_irwStmt.irw_post_curA AI (wz (addr! (AddrAU.f_inflateSync + 0x4f0))) (wz (SP - 144)) gp (wz RATP_A) (wz (pv + 72)) (wz ((Z.shiftr (pv + 40) 3) + 2147450880)) (wz (pv + 16)) (wz pv) (wz (pv + 40)) (wz 2147450880) (wz ((Z.shiftr (pv + 72) 3) + 2147450880)) (wz (zs_total_out z)) (wz (is_flags s')) (wz ((Z.shiftr (pv + 16) 3) + 2147450880)) (wz (zs_total_in z + N)) (wz ((Z.shiftr (S + 28) 3) + 2147450880)) L RNG d s LB LBL FK HA lo pv (ZiSyncFinP.sync14_s ist 4) (ZiSyncFinP.sync14_z z N) mF (iset_have (ZiSyncLemP.pre_sync s') 4) S (s3m, z3, Z_OK, d1) s12 RNG1 ms1 -> implMDA RNG1 (zliftD (amallocD RESV) afreeD req_fa G0 (fun _ : zhooks zghost => sret (ZiSyncFinP.sync14_fin (is_flags (ZiSyncLemP.pre_sync ist)) s3m, {| zr_consumed := N; zr_output := []; zr_strm := ZiSyncFinP.sync14_zfin (ZiSyncFinP.sync14_z z N) z3; zr_rc := Z_OK |})) d1) s12 (A_isyncStmt.isync_postA AI ra (wz SP) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp no ao inb z ist m) ms1.
  Proof.
    intros L RNG d s LB LBL FK HA m ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo pv inp no ao inb z ist LB0 HP SCH AN0 AN1 MI SP ST LOA LOH LOS SPT SP16 SZ0 RA2 RSTK RSTKS RIMG RIMGS Lm CQ CW CKTIE bq BQI BQ1 BQ2 BITS INL INS INSHZ RIN TOP47 AF1 AF2 s' S W h0 SQ SC WN S16 SI SH47 SM PVI PVM WEQ WIV ZR1 ZR2 ZR3 ZR4 PV0 PV8 PVH SZW WW APS APW ESB EWB EHD pS AS nS LS ES ESZ BSI NBS N0S ATPS A16S R1S R2S bp BPI BP1 BP2 PV47 APV PVS RPV RPV14 RMD RBT RBH RHV RWRF CNO CAO NLT EMD EBT EHL EFL EWR EWB' EWBK SPH CKF PPV PS RZA RZF RS7 RSS SM' PVM' INAM' SAT RFR INP0 LEN mE WME MIE FRH KC mD WMD MID md hd bt hv EDP RHVd WMED INSD RPV24 RPVS3 mS N WMS MIS ESS RNN CNIs CAIs EPS EMDd WMA MUES WMES NR32 KPF RFL RSB mF MUF WMF MIF CSPF NBUF ESS4 ESm EFk EWRk ECk EWbk ESk EWk CK2 WN2 s3m z3 g3 ER EGS EGC WN3 EG3 EH MUEF WMTF SAFEF EIB.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
          intros d1 ps1 RNG1 ms1 POST1.
          unfold A_irwStmt.irw_post_curA in POST1. cbv beta iota zeta in POST1.
          destruct POST1 as (FPK1 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                             & FR1 & fc1 & m1 & EMS1 & FRM1 & ED1 & HA1 & PSO1 & AEF1 & MI1 & RT1 & ST1 & SZ1 & FRK1
                             & RC1 & PRM1 & (st3 & W3 & h3 & SQ3 & SAt3 & ECH3) & CAR1 & _ & _ & CQ1 & CUK1).
          subst ms1.
          cbv beta.
          rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even (addr! (AddrAU.f_inflateSync + 0x4f0)) ltac:(clear; lia) eq_refl).
          rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ZBridge.Z_to_bv_mod64 (zs_total_in z + N)).
          (* the facts of the call bullet this bullet needs again (that bullet's are local to it) *)
          assert (HAF : AHEAPa L RNG (psa_m s) LB0 mF).
          { refine (AMalloc_iface.AI_frame AI L RNG (psa_m s) LB0 m mF _ HP MUEF WMTF _).
            repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
              unfold AMalloc_iface.aclient_range, AMalloc_iface.aclient_app_range;
              first [ left; left; clear - LOS LOA SPH; lia
                    | right; left; exists (to_ablock (pS, AS, nS)); split; [exact BSI|];
                      cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]; clear - ES ESZ; lia
                    | right; left; exists bp; split; [exact BPI|]; clear - BP1 BP2; lia ]. }
          assert (TRP : forall A cs, rw_cells psegs mS A cs -> (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
                          rw_cells psegs mF A cs).
          { intros A cs H B. apply (rw_cells_transport psegs _ mS mF A cs H MUF WMF).
            cbn [disjoint_from]. clear - B PVS LOS. repeat split; try exact I; lia. }
          (* ---- the reset's result, opened at S ---- *)
          pose proof SAt3 as (ZSRr & GZr & SCr & LNr & WKr & CDr & WNr & RGr & BLr & WRr & APr & IVr & SHr).
          pose proof IVr as (S16r & SIr & SH47r & SMr & PVIr & PVMr & WEQr & WIVr & _).
          pose proof ZSRr as (ZS56r & ZS64r & ZS72r & _ & ZS16r & ZS40r & _ & ZS96r & ZSMSGr & _ & ZR1r & ZR2r & ZR3r
                              & ZR4r & PV0r & PV8r & PVHr).
          pose proof SHr as (SZPr & SZSr & SZWr).
          pose proof WRr as (WSr & WWr & WZr).
          unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SZSr, WSr.
          pose proof (ZiSeqR.seqr_seq _ _ SQ3) as SQ3s.
          pose proof (seq_coreI _ _ SQ3s) as (EMDr & EBTr & EHDr & EFLr & EWRr & EWBr & EWKr).
          pose proof RGr as RGr0. unfold ZiRepA.isk_rangesA in RGr0.
          destruct RGr0 as (_ & _ & RWr0 & _ & _ & _ & _ & _ & RWB0 & _). pose proof (conj RWr0 RWB0) as RWRr.
          set (LB1 := map to_ablock (LB ++ LibRepA.lremsA (A_irwStmt.ir2_frA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s ist 4) s3m) (d_blocks d) LBL)
                        ++ FK) in HA1.
          (* the struct's block after the reset: still a block of the list, so its footprint *)
          pose proof BLr as (GSr & GWr).
          destruct GSr as ([[pS3 AS3] nS3] & LSr & ESr & ESZr). cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA] in ESr, ESZr.
          unfold A_hookStmt.HOOK_HDR_A, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ESr, ESZr.
          assert (BSIr : In (to_ablock (pS3, AS3, nS3)) LB1)
            by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact (bmapA_inI _ _ _ _ LSr)).
          pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ pS3 AS3 nS3 HA1 BSIr) as (_ & (ABKSr & N0Sr & ATPSr & A16Sr) & R1Sr & R2Sr & _).
          assert (RS7r : rng RNG1 S 7176) by (eapply rng_sub; [exact R1Sr| clear - ESr; lia| clear - ESZr; lia]).
          assert (RSSr : rng RNG1 (shadow_of S) 897).
          { eapply rng_sub; [exact R2Sr| |]; unfold shadow_of, SHB, AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF;
              clear - ESr ESZr A16Sr N0Sr ABKSr; unfold ABase.ablk, ABase.AIMG_HI in ABKSr; rewrite !Z.shiftr_div_pow2 by lia;
              Z.div_mod_to_equations; lia. }
          (* the z_stream's block: in LB, kept *)
          destruct bq as [[pq aq] nq]. cbn [ab3_addr ab3_size fst snd] in BQ1, BQ2.
          assert (BPIr : In (to_ablock (pq, aq, nq)) LB1)
            by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact BQI).
          pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ pq aq nq HA1 BPIr) as (_ & (ABKPr & N0Pr & ATPPr & A16Pr) & R1Pr & R2Pr & _).
          assert (RPVr : rng RNG1 pv 112) by (eapply rng_sub; [exact R1Pr| clear - BQ1; lia| clear - BQ2; lia]).
          assert (RPV14r : rng RNG1 (shadow_of pv) 14).
          { eapply rng_sub; [exact R2Pr| |]; unfold shadow_of, SHB, AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF;
              clear - BQ1 BQ2 A16Pr N0Pr ABKPr PV0 PV8; unfold ABase.ablk, ABase.AIMG_HI in ABKPr; rewrite !Z.shiftr_div_pow2 by lia;
              Z.div_mod_to_equations; lia. }
          assert (RSBr : rng RNG1 (SP - 144) 32).
          { apply (AFpZone.rng_fpk L RNG RNG1 (SP - 144) 32 FPK1 RSB).
            apply AFpZone.zapart_atop. clear - LOS LOA. lia. }
          assert (RFRr : rng RNG1 (SP - 144) 144).
          { apply (AFpZone.rng_fpk L RNG RNG1 (SP - 144) 144 FPK1 RFR).
            apply AFpZone.zapart_atop. clear - LOS LOA. lia. }
          (* the stack above SB across the call: client memory, outside the stream *)
          assert (NXS : forall a, lo <= a < SP -> ~ A_isyncStmt.isyncX Lm pv ist a).
          { intros a Ha [X|(b & blk & Hb & Lb & X)].
            - unfold LibRepA.fp_strmA in X. clear - X Ha PVS. lia.
            - pose proof (bmapA_inI _ _ _ _ Lb) as HB. destruct blk as [[pb ab] nb].
              assert (HBI : In (to_ablock (pb, ab, nb)) LB0)
                by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact HB).
              pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ pb ab nb HP HBI) as (_ & (_ & _ & ATb & _) & _).
              cbn [ab3_addr ab3_size fst snd] in X. clear - X Ha ATb LOA. lia. }
          assert (KST : forall a, SP - 144 <= a < SP -> m1 (Mem.wa a) = mF (Mem.wa a)).
          { intros a Ha. refine (proj1 (FRK1 a ltac:(clear - Ha LOS LOA AL SPH; lia) _ _)).
            - left. rewrite unsigned_lit by (clear - LOS LOA AL SPH; lia). clear - Ha SPH. lia.
            - rewrite EIB. exact (NXS a ltac:(clear - Ha LOS; lia)). }
          assert (CSP1 : rw_cells psegs m1 (SP - 144) (A_isyncFoundA.found_spillsA S)).
          { eapply ZiRepLawsA.rw_cells_keepK; [exact CSPF|]. intros x Hx. apply KST.
            unfold A_isyncFoundA.found_spillsA in Hx. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
            clear - Hx. lia. }
          (* the struct's cells the tail reads, as the reset left them *)
          pose proof (ISLayout.isl_mode _ _ _ _ _ _ _ SCr) as CMDr. pose proof (ISLayout.isl_wrap _ _ _ _ _ _ _ SCr) as CWRr.
          pose proof (ISLayout.isl_flags _ _ _ _ _ _ _ SCr) as CFLr. pose proof (ISLayout.isl_wbits _ _ _ _ _ _ _ SCr) as CWBr.
          pose proof (ISLayout.isl_window _ _ _ _ _ _ _ SCr) as CWNr.
          cbn [is_mode is_wrap is_flags is_wbits iset_head ISLayout.q_window] in CMDr, CWRr, CFLr, CWBr, CWNr.
          assert (W3R : 0 <= W3 < 2 ^ 64).
          { destruct (Z.eq_dec W3 0) as [W0|WNZ]; [rewrite W0; clear; lia|].
            destruct (WIVr WNZ) as (WB3 & WL3 & _ & WH3 & WT3 & _).
            assert (LP3 : 0 < arr_len (is_window st3)) by (rewrite WL3; apply Z.pow_pos_nonneg; clear - WB3; lia). clear - WH3 WT3 LP3; lia. }
          assert (WZ3 : is_wbits st3 = 0 -> W3 = 0).
          { intros W0. apply (proj2 WEQr). rewrite EWKr. apply WN3. rewrite <- EWBr. exact W0. }
          to_evtF.
          (* FoundTail: + 0x4f0 .. + 0x5fc *)
          eapply (A_isyncFoundA.isync_found_tailA_ok RNG1 FR1 fc1 _ m1 (SP - 144) pv S (is_flags s') (zs_total_out z)
                    ((zs_total_in z + N) mod 2 ^ 64));
            [ exact MI1 | exact S16 | exact SM | clear - SI; lia | exact PVM | exact PV0 | exact PV8 | exact APS
            | clear - SP16; Z.div_mod_to_equations; lia | unfold amem_rng, HIGHMEM_LO; right; clear - LOH LOS SPH; lia
            | clear - LOH LOS; lia | left; clear - SAT; lia | clear - PVS LOS; lia
            | exact CSP1 | exact ZS16r | exact ZS40r
            | eapply A_isyncKitA.cell_rw_C4I; [exact CMDr| exact WSr| clear - S16; lia| clear - S16; lia]
            | eapply A_isyncKitA.cell_rw_C4I; [exact CWRr| exact WSr| clear - S16; lia| clear - S16; lia]
            | eapply A_isyncKitA.cell_rw_C4I; [exact CFLr| exact WSr| clear - S16; lia| clear - S16; lia]
            | eapply A_isyncKitA.cell_rw_C4I; [exact CWBr| exact WSr| clear - S16; lia| clear - S16; lia]
            | eapply A_isyncKitA.cell_rw_C8I; [exact CWNr| exact WSr| clear - S16; lia| clear - S16; lia]
            | exact RFL | exact ZR2 | apply Z.mod_pos_bound; clear; lia | exact (proj1 RWRr) | exact (proj2 RWRr) | exact W3R
            | exact WZ3
            | exact SZSr | exact SZPr | exact RS7r | exact RSSr | exact RPVr | exact RPV14r | exact RSBr | ].
          intros mT u9 u10 u12 u13 u15 u18 u19 u20 u23 u24 MUTt WMTt MITt CTIT CTOT CMDT CWRT CFLT CWBT.
          (* ---- the epilogue (A_isyncExitA, + 0x5fc to the return, r = Z_OK) ---- *)
          assert (CSVF : rw_cells psegs mF (SP - 104)
                           [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
          { apply (rw_cells_transport psegs _ mE mF _ _ FRH (A_isyncKitA.munch_appI _ _ mE mS mF MUES MUF)
                     (wmono_trans psegs mE mS mF WMES WMF)).
            cbn [app disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
            clear - SAT APS PVS LOS. repeat split; try exact I; lia. }
          assert (CSV1 : rw_cells psegs m1 (SP - 104)
                           [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
          { eapply ZiRepLawsA.rw_cells_keepK; [exact CSVF|]. intros x Hx. apply KST.
            cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. clear - Hx. lia. }
          assert (CSVt : rw_cells psegs mT (SP - 104)
                           [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
          { apply (rw_cells_transport psegs _ m1 mT _ _ CSV1 MUTt WMTt).
            cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
            clear - SAT APS PVS LOS. repeat split; try exact I; lia. }
          to_evtF.
          eapply (A_isyncExitA.isync_exitA_ok RNG1 mT FR1 fc1 _ SP 0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
            [ clear - LOA AL LOS; lia | exact SPH | exact SP16 | exact CSVt | exact RFRr | ].
          apply (zliftD_noHookA RNG1 _ d1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_fin (is_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync ist)) s3m,
                    ZIface.mkZRet N [] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_zfin (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_z z N) z3) Z_OK) ps1 _ _); [reflexivity|].
          apply evtF_done.
          (* ---- the post ---- *)
          assert (EFR : A_irwStmt.ir2_frA ist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_fin (is_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync ist)) s3m)
                        = A_irwStmt.ir2_frA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s ist 4) s3m).
          { unfold A_irwStmt.ir2_frA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_fin.
            cbn [is_window_blk iset_have iset_mode iset_wbits iset_wrap iset_flags]. rewrite EWk. reflexivity. }
          (* the image: the tail does not write it *)
          assert (IMK1 : forall x : word, AddrAU.img_lo <= bv_unsigned x < AddrAU.img_hi -> mT x = m1 x).
          { intros x Hx. apply MUTt. cbn [outside]. clear - Hx PVI SI. repeat split; try exact I; lia. }
          (* the library list after the frees is a sublist of the entry's *)
          assert (LRI : forall F0 bl0 LBL0 x, In x (LibRepA.lremsA F0 bl0 LBL0) -> In x LBL0).
          { intros F0. induction F0 as [|b0 F0 IH]; intros bl0 LBL0 x H; [exact H|].
            cbn [LibRepA.lremsA] in H. apply IH in H. clear IH. revert LBL0 H.
            induction bl0 as [|[b' y] bl0 IHb]; intros LBL0 H; [exact H|].
            destruct LBL0 as [|blk LBL0]; [exact H|]. cbn [LibRepA.lremA] in H.
            destruct (b' =? b0)%N; [right; exact H|]. destruct H as [H|H]; [left; exact H| right; exact (IHb _ H)]. }
          assert (INC : forall b, In b LB1 -> In b LB0).
          { intros b Hb. unfold LB1 in Hb. unfold LB0. apply in_app_or in Hb as [Hb|Hb]; [| apply in_or_app; right; exact Hb].
            apply in_or_app; left. apply in_map_iff in Hb as (x & <- & Hx). apply in_map.
            apply in_app_or in Hx as [Hx|Hx]; apply in_or_app; [left; exact Hx| right; exact (LRI _ _ _ _ Hx)]. }
          assert (CAM : forall a, AMalloc_iface.aclient_addr CI LB1 SP a -> AMalloc_iface.aclient_addr CI LB0 SP a).
          { intros a [CA|[CA|[(b & Hb & CA)|(a' & [CA|[CA|(c & A & n & Hb & CA)]] & E)]]].
            - left; exact CA.
            - right; left; exact CA.
            - right; right; left; exists b; split; [exact (INC b Hb)| exact CA].
            - right; right; right; exists a'; split; [left; exact CA| exact E].
            - right; right; right; exists a'; split; [right; left; exact CA| exact E].
            - right; right; right; exists a'; split; [right; right; exists c, A, n; split; [exact (INC _ Hb)| exact CA]| exact E]. }
          (* the stream (the z_stream, its blocks) apart from the shadow region *)
          assert (NXF : forall a, SHB <= a < HIGHMEM_LO -> ~ A_isyncStmt.isyncX Lm pv ist a).
          { intros a Ha [X|(b & blk & Hb & Lb & X)].
            - unfold LibRepA.fp_strmA in X. unfold SHB, HIGHMEM_LO in Ha. clear - X Ha PVM'. lia.
            - pose proof (bmapA_inI _ _ _ _ Lb) as HB. destruct blk as [[pb ab] nb].
              assert (HBI : In (to_ablock (pb, ab, nb)) LB0)
                by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact HB).
              pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ pb ab nb HP HBI) as (_ & (ABb & _ & ATb & _) & _).
              unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in ABb.
              cbn [ab3_addr ab3_size fst snd] in X. unfold SHB, HIGHMEM_LO in Ha. clear - X Ha ABb ATb AH. lia. }
          assert (KF1 : forall a, 0 <= a < 2 ^ 64 ->
                    AMalloc_iface.aclient_addr CI LB1 (SP - 144) a ->
                    ~ A_isyncStmt.isyncX Lm pv ist a -> m1 (Mem.wa a) = mF (Mem.wa a)).
          { intros a Ha CA NX. refine (proj1 (FRK1 a Ha _ _)).
            - rewrite unsigned_lit by (clear - LOS LOA AL SPH; lia). exact CA.
            - rewrite EIB. exact NX. }
          (* the stack's shadow across the call: shadows of client addresses above ATOP *)
          assert (KSHs : forall a, ATOP <= a < 2 ^ 47 -> m1 (Mem.wa (shadow_of a)) = mF (Mem.wa (shadow_of a))).
          { intros a Ha. apply KF1.
            - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by (clear - Ha AL; lia). clear - Ha AL AH.
              Z.div_mod_to_equations. lia.
            - right; right; right. exists a. split; [left; exact Ha|].
              unfold AsanEmbed.shad, AsanEmbed.ASHOFF, shadow_of, SHB. clear; lia.
            - apply NXF. unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by (clear - Ha AL; lia).
              clear - Ha AL AH. Z.div_mod_to_equations. lia. }
          assert (SZF8 : shz0 psegs mF (SP - (144 + (144 + 8192))) (144 + (144 + 8192))).
          { unfold stk_shz0 in SZ0.
            apply (shz0_carryI m mF _ _ _ SZ0 MUEF ltac:(clear - LOS LOA AL; lia)
                     ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(clear; lia) ltac:(clear - SPH; lia)).
            intros a Ha. apply (outside_safeB _ _ _ SAFEF). intros [l h] SF Hin. cbn [fst snd] in Hin.
            unfold safeB in SF. cbn [fst snd] in SF. rewrite shadow_divI in Hin by (clear - Ha LOS LOA AL; lia).
            clear - Ha Hin SF PVM' SM' LOS LOA AL SPH. destruct SF as [SF|[SF|SF]]; Z.div_mod_to_equations; lia. }
          assert (SZm1 : shz0 psegs m1 (SP - (144 + (144 + 8192))) (144 + (144 + 8192))).
          { apply (ZiRepLawsA.shz0_keepK mF m1 (SP - (144 + (144 + 8192))) (144 + (144 + 8192))
                     ltac:(clear - LOS LOA AL; lia) ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(clear; lia) SZF8).
            intros a Ha. apply KSHs. clear - Ha LOS LOA SPH. lia. }
          assert (SZmX : shz0 psegs mT (SP - (144 + (144 + 8192))) (144 + (144 + 8192))).
          { apply (shz0_carryI m1 mT _ _ _ SZm1 MUTt ltac:(clear - LOS LOA AL; lia)
                     ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(clear; lia) ltac:(clear - SPH; lia)).
            intros a Ha. cbn [outside]. rewrite shadow_divI by (clear - Ha LOS LOA AL; lia).
            clear - Ha PVM' SM' LOS LOA AL SPH. repeat split; try exact I; Z.div_mod_to_equations; lia. }
          (* the heap at mT: the tail's stores are client memory *)
          assert (HAT : AHEAPa L RNG1 (psa_m ps1) LB1 mT).
          { refine (AMalloc_iface.AI_frame AI L RNG1 (psa_m ps1) LB1 m1 mT _ HA1 MUTt WMTt _).
            repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
              unfold AMalloc_iface.aclient_range, AMalloc_iface.aclient_app_range;
              first [ right; left; exists (to_ablock (pq, aq, nq)); split; [exact BPIr|];
                      cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]; clear - BQ1 BQ2; lia
                    | right; left; exists (to_ablock (pS3, AS3, nS3)); split; [exact BSIr|];
                      cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]; clear - ESr ESZr; lia ]. }
          (* the cursors at mT *)
          assert (TRC : forall A cs, rw_cells psegs mF A cs ->
                          (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 16
                           \/ pv + 24 <= A /\ A + Z.of_nat (cells_size cs) <= pv + 40) -> rw_cells psegs mT A cs).
          { intros A cs H B.
            assert (H1 : rw_cells psegs m1 A cs)
              by (eapply ZiRepLawsA.rw_cells_keepK; [exact H| intros x Hx; apply CUK1; clear - Hx B; lia]).
            eapply rw_cells_transport; [exact H1| exact MUTt| exact WMTt|]. cbn [disjoint_from].
            clear - B APS. repeat split; try exact I; lia. }
          assert (CNIX : rw_cells psegs mT pv [C8 (wz (inp + N))])
            by (apply TRC; [apply TRP; [exact CNIs| cbn; clear; lia]| cbn; clear; lia]).
          assert (CAIX : rw_cells psegs mT (pv + 8) [C4 (wz (ZIface.zlength inb - N))])
            by (apply TRC; [apply TRP; [exact CAIs| cbn; clear; lia]| cbn; clear; lia]).
          assert (CNOX : rw_cells psegs mT (pv + AddrAUo.o_z_stream__next_out) [C8 (wz no)]).
          { apply TRC; [| cbn; clear; lia]. apply TRP; [| cbn; clear; lia].
            eapply ZiRepLawsA.rw_cells_keepK; [exact CNO| apply KPF; cbn; clear; lia]. }
          assert (CAOX : rw_cells psegs mT (pv + AddrAUo.o_z_stream__avail_out) [C4 (wz ao)]).
          { apply TRC; [| cbn; clear; lia]. apply TRP; [| cbn; clear; lia].
            eapply ZiRepLawsA.rw_cells_keepK; [exact CAO| apply KPF; cbn; clear; lia]. }
          (* the struct's four new scalars at mT *)
          assert (EFLp : is_flags s' = is_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync ist)) by (rewrite EFk; exact EFL).
          rewrite EFLp in CWRT, CFLT.
          assert (K8f : MemRel.cell psegs mT (S + 8) 4 16191) by (apply A_isyncKitA.c4_cellA; [exact CMDT| clear; lia]).
          assert (K16f : MemRel.cell psegs mT (S + 16) 4
                           (A_isyncFoundA.wr_syncA (is_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync ist)) (is_wrap st3))).
          { pose proof (A_isyncFoundA.wr_syncA_range (is_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync ist)) _ (proj1 RWRr)) as WRR.
            apply A_isyncKitA.c4_cellA; [exact CWRT| clear - WRR; lia]. }
          assert (K28f : MemRel.cell psegs mT (S + 28) 4 (is_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync ist))).
          { apply A_isyncKitA.c4_cellA; [exact CFLT|]. rewrite <- EFLp. clear - RFL. lia. }
          assert (K68f : MemRel.cell psegs mT (S + 68) 4 (if is_wbits st3 =? 0 then 15 else is_wbits st3)).
          { apply A_isyncKitA.c4_cellA; [exact CWBT|]. clear - RWRr. destruct (is_wbits st3 =? 0); lia. }
          (* the reset's result: its next, its check *)
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSync14P.sync14_reset_facts (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s ist 4) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_z z N) _ s3m z3 Z_OK g3 CK2 ER)
            as (NX3 & ECK3s).
          assert (ECK3 : is_check s3m = is_check ist)
            by (rewrite ECK3s; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s; cbn [is_check iset_have]; exact ECk).
          (* the new twin's ranges and placement *)
          assert (RGf : ZiRepA.isk_rangesA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_fin (is_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync ist)) st3)).
          { pose proof RGr as RG0. unfold ZiRepA.isk_rangesA in RG0.
            destruct RG0 as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                             & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26).
            pose proof (A_isyncFoundA.wr_syncA_range (is_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync ist)) _ (proj1 RWRr)) as WRR.
            assert (W15R : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.w15 (is_wbits st3) < 2^32)
              by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.w15; destruct (is_wbits st3 =? 0); clear - RWRr; lia).
            pose proof RFL as RFL'. rewrite EFLp in RFL'.
            unfold ZiRepA.isk_rangesA.
            refine (conj _ (conj R2 (conj _ (conj R4 (conj _ (conj R6 (conj R7 (conj R8 (conj _ (conj R10 (conj R11 (conj R12
                     (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj R19 (conj R20 (conj R21 (conj R22 (conj R23
                     (conj R24 (conj R25 R26))))))))))))))))))))))))).
            - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_fin. cbn [is_mode iset_mode]. unfold HEAD, SYNC, TYPE. clear; lia.
            - exact WRR.
            - exact RFL'.
            - exact W15R. }
          assert (IVf : ZiRepA.isk_invA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_fin (is_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync ist)) st3) S W3 pv).
          { destruct IVr as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11).
            unfold ZiRepA.isk_invA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_fin.
            cbn [is_window_blk is_wbits is_window is_wsize is_wnext is_whave iset_mode iset_wbits iset_wrap iset_flags].
            refine (conj I1 (conj I2 (conj I3 (conj I4 (conj I5 (conj I6 (conj I7 (conj _ (conj I9 (conj I10 I11)))))))))).
            intros WNZ. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.w15. rewrite (proj2 (Z.eqb_neq _ _) (fun E => WNZ (WZ3 E))). exact (I8 WNZ). }
          unfold A_isyncStmt.isync_postA. cbv beta iota zeta. rewrite EFR.
          split; [exact FPK1|].
          do 14 eexists. exists FR1, fc1, mT.
          split; [reflexivity|]. split; [exact FRM1|]. split; [exact ED1|]. split; [exact HAT|]. split; [exact PSO1|].
          split.
          { (* the     cells: in the image's data, untouched by the tail *)
            destruct AEF1 as (AE0 & AE4 & AE16 & (rest & RL & AEX)). unfold PAEF_BLOCK, PAEF_EXT in *.
            refine (conj _ (conj _ (conj _ (ex_intro _ rest (conj RL _))))).
            all: eapply (ZiRepLawsA.rw_cells_keepK psegs m1 mT); [first [exact AE0| exact AE4| exact AE16| exact AEX]|].
            1: intros x Hx. 1: first [ lazymatch type of Hx with context [Z.of_nat (cells_size ?cs)] =>
                     let n := eval vm_compute in (Z.of_nat (cells_size cs)) in
                     lazymatch n with context [cells_size] => fail | context [length] => fail
                     | _ => change (Z.of_nat (cells_size cs)) with n in Hx end end
                 | cbn [cells_size csize Nat.add] in Hx ]. 1: rewrite ?length_app, ?length_map in Hx.
            1: apply IMK1.
            1: rewrite Mem.wa_unsigned by (clear - Hx RL; lia); clear - Hx RL; lia.
            1: intros x Hx. 1: first [ lazymatch type of Hx with context [Z.of_nat (cells_size ?cs)] =>
                     let n := eval vm_compute in (Z.of_nat (cells_size cs)) in
                     lazymatch n with context [cells_size] => fail | context [length] => fail
                     | _ => change (Z.of_nat (cells_size cs)) with n in Hx end end
                 | cbn [cells_size csize Nat.add] in Hx ]. 1: rewrite ?length_app, ?length_map in Hx.
            1: apply IMK1.
            1: rewrite Mem.wa_unsigned by (clear - Hx RL; lia); clear - Hx RL; lia.
            1: intros x Hx. 1: first [ lazymatch type of Hx with context [Z.of_nat (cells_size ?cs)] =>
                     let n := eval vm_compute in (Z.of_nat (cells_size cs)) in
                     lazymatch n with context [cells_size] => fail | context [length] => fail
                     | _ => change (Z.of_nat (cells_size cs)) with n in Hx end end
                 | cbn [cells_size csize Nat.add] in Hx ]. 1: rewrite ?length_app, ?length_map in Hx.
            1: apply IMK1.
            1: rewrite Mem.wa_unsigned by (clear - Hx RL; lia); clear - Hx RL; lia.
            1: intros x Hx. 1: first [ lazymatch type of Hx with context [Z.of_nat (cells_size ?cs)] =>
                     let n := eval vm_compute in (Z.of_nat (cells_size cs)) in
                     lazymatch n with context [cells_size] => fail | context [length] => fail
                     | _ => change (Z.of_nat (cells_size cs)) with n in Hx end end
                 | cbn [cells_size csize Nat.add] in Hx ]. 1: rewrite ?length_app, ?length_map in Hx.
            1: apply IMK1.
            1: rewrite Mem.wa_unsigned by (clear - Hx RL; lia); clear - Hx RL; lia. }
          split; [exact MITt|].
          split; [exact (A_updwinF.rt_cellsA_eq_on m1 mT RT1 IMK1)|].
          split.
          { (* stk at the return: below SB the reset's, [SB, SP) kept across the call, all kept to the end *)
            rewrite unsigned_lit by (clear - LOS LOA AL SPH; lia).
            assert (STF0 : stk psegs mF lo SP)
              by exact (A_isyncKitA.stk_wmonoI m mF lo SP ST WMTF ltac:(clear - LOH; lia)).
            rewrite unsigned_lit in ST1 by (clear - LOS LOA AL SPH; lia).
            assert (ST1' : stk psegs m1 lo SP).
            { destruct ST1 as (S0' & S1' & S2'). split; [exact S0'|]. split; [clear - SPH; lia|].
              intros a Ha. destruct (Z_lt_le_dec a (SP - 144)) as [Hl|Hl]; [exact (S2' a (conj (proj1 Ha) Hl))|].
              destruct STF0 as (_ & _ & S3). destruct (S3 a Ha) as (Hw & b & Hb).
              destruct (FRK1 a ltac:(clear - Ha LOS LOA AL SPH; lia)
                          ltac:(left; rewrite unsigned_lit by (clear - LOS LOA AL SPH; lia); clear - Ha Hl SPH; lia)
                          ltac:(rewrite EIB; exact (NXS a ltac:(clear - Ha Hl; lia)))) as (E & W').
              split; [exact (W' Hw)|]. exists b.
              rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.ref_mrd_overlay
                by (rewrite Mem.wa_unsigned by (clear - Ha LOS LOA AL SPH; lia); clear - Ha LOH; lia).
              rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.ref_mrd_overlay in Hb
                by (rewrite Mem.wa_unsigned by (clear - Ha LOS LOA AL SPH; lia); clear - Ha LOH; lia).
              rewrite E. exact Hb. }
            exact (A_isyncKitA.stk_wmonoI m1 mT lo SP ST1' WMTt ltac:(clear - LOH; lia)). }
          split.
          { (* the stack's shadow under SP *)
            rewrite unsigned_lit by (clear - LOS LOA AL SPH; lia). exact SZmX. }
          split.
          { (* the frame rule: the call's writes to the reset, the reset's, the tail's *)
            rewrite unsigned_lit by (clear - LOS LOA AL SPH; lia).
            intros a Ha CA NX.
            pose proof (CAM a CA) as CA0.
            assert (CA1 : AMalloc_iface.aclient_addr CI LB1 (SP - 144) a)
              by (destruct CA as [CA2|CA2]; [left; clear - CA2; lia| right; exact CA2]).
            pose proof (client_keepB L RNG (psa_m s) LB0 m m mF SP lo pv S (A_isyncStmt.isyncX Lm pv ist) _ HP LOA
                          ltac:(clear - LOS; lia) SPH MUEF SAFEF PPV PS a Ha CA0 NX) as EF.
            assert (SAFE1X : Forall (safeB pv S SP)
                               [(pv + 16, pv + 24); (pv + 40, pv + 48); (S + 8, S + 12); (S + 16, S + 20);
                                (S + 28, S + 32); (S + 68, S + 72)]).
            { repeat apply Forall_cons; try apply Forall_nil; unfold safeB; cbn [fst snd];
                first [ right; left; clear; lia | left; clear; lia ]. }
            pose proof (client_keepB L RNG (psa_m s) LB0 m m1 mT SP lo pv S (A_isyncStmt.isyncX Lm pv ist) _ HP LOA
                          ltac:(clear - LOS; lia) SPH MUTt SAFE1X PPV PS a Ha CA0 NX) as EX.
            destruct (FRK1 a Ha ltac:(rewrite unsigned_lit by (clear - LOS LOA AL SPH; lia); exact CA1)
                        ltac:(rewrite EIB; exact NX)) as (E1 & W1).
            split; [rewrite EX, E1; exact EF|].
            intros Wm. apply WMTt. apply W1. apply WMTF. exact Wm. }
          split; [cbn [zr_rc]; try unfold Z_OK; clear; lia|]. split; [cbn [zr_consumed]; exact RNN|].
          split.
          { (* the blocks: the reset's frees; the tail keeps the blocks *)
            assert (EIF : LibRepA.inf_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_fin (is_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync ist)) s3m)
                          = LibRepA.inf_blksA s3m)
              by (unfold LibRepA.inf_blksA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_fin;
                  cbn [is_self_blk is_window_blk iset_mode iset_wbits iset_wrap iset_flags]; reflexivity).
            rewrite EIF, <- EIB. exact PRM1. }
          split.
          { (* the representation: the reset's twin with the tail's four stores, the searched totals put back *)
            assert (CKT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_w (is_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync ist)) s3m <> 0 -> is_check st3 = is_check s3m).
            { intros WNZ. rewrite ECK3.
              assert (FLN : is_flags ist <> -1).
              { intros E. apply WNZ. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_w. rewrite EFk, E. reflexivity. }
              assert (WRN : is_wrap ist <> 0) by (intros E; exact (FLN (CKTIE E))).
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZSeqSync.live_check_wrap_flags ist FLN WRN) as LCi.
              pose proof SQ as (_ & CKi & _). specialize (CKi LCi).
              rewrite ECH3. cbn [is_check iset_have]. destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync_keep s') as (_ & _ & _ & ECs & _).
              rewrite ECs. exact CKi. }
            unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
            exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_fin (is_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync ist)) st3). split.
            { split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_fin_seq; [exact SQ3s| exact WN3| exact NX3| exact CKT]|].
              rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_fin_rq. exact (proj2 SQ3). }
            exists S, W3, h3.
            apply (A_isyncKitA.srep_infA_at_updA m1 mT _ HA pv z3 _ st3 _ S W3 h3 h3 SAt3).
            - intros x Hx. apply MUTt. rewrite Mem.wa_unsigned by (clear - Hx SI SH47; lia). cbn [outside].
              clear - Hx APS. repeat split; try exact I; lia.
            - intros WNZ x Hx.
              pose proof GWr as GW'. unfold ZRepA.ogrant_atA in GW'. destruct (is_window_blk st3) as [bw|];
                [| exfalso; exact (WNZ GW')].
              destruct GW' as ([[pW AW] nW] & LW & EW & EWZ). cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA] in EW, EWZ.
              unfold A_hookStmt.HOOK_HDR_A in EW, EWZ.
              destruct (proj2 APr WNZ) as (APW1 & APW2). unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in APW2.
              assert (HWI : In (to_ablock (pW, AW, nW)) LB1)
                by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact (bmapA_inI _ _ _ _ LW)).
              pose proof (AMalloc_iface.AI_block_bounds AI L RNG1 (psa_m ps1) LB1 m1 _ HA1 HWI) as (BKW & _ & BFW).
              cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd] in BKW, BFW. unfold ABase.AIMG_HI in BKW.
              apply MUTt. rewrite Mem.wa_unsigned by (clear - Hx EW EWZ BKW BFW AH; lia). cbn [outside].
              clear - Hx EW EWZ APW1 APW2. repeat split; try exact I; lia.
            - exact WMTt.
            - eapply (A_isyncKitA.zsrepA_updA _ _ _ m1 mT pv S z3 _ (wz (inp + N)) (wz (ZIface.zlength inb - N)) ZSRr).
              + intros x Hx. apply MUTt. rewrite Mem.wa_unsigned by (clear - Hx PV0 PV47; lia). cbn [outside].
                clear - Hx APS. repeat split; try exact I; lia.
              + exact CNIX.
              + exact CAIX.
              + replace (zs_total_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_zfin (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_z z N) z3)) with ((zs_total_in z + N) mod 2 ^ 64)
                  by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_zfin, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_z; cbn [zs_total_in ZIface.zs_set_total_in ZIface.zs_set_total_out];
                      unfold ZIface.wrap64; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by (clear; lia);
                      reflexivity).
                exact CTIT.
              + exact CTOT.
              + destruct ZSMSGr as (ma & MOK & CMA). exists ma. split; [exact MOK|].
                eapply rw_cells_transport; [exact CMA| exact MUTt| exact WMTt|].
                cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
                clear - APS. repeat split; try exact I; lia.
              + eapply rw_cells_transport; [exact ZS96r| exact MUTt| exact WMTt|].
                cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
                clear - APS. repeat split; try exact I; lia.
              + reflexivity.
              + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_zfin, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_z. cbn [zs_total_in ZIface.zs_set_total_in ZIface.zs_set_total_out].
                unfold ZIface.wrap64. change 18446744073709551615 with (Z.ones 64).
                rewrite Z.land_ones by (clear; lia). apply Z.mod_pos_bound. clear; lia.
              + exact ZR2.
              + exact ZR3r.
            - exact GZr.
            - eapply (A_isyncKitA.isl_fupdWA m1 mT [(S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32); (S + 68, S + 72)] S _
                        (iset_head st3 h3) _ SCr); [clear - SI; lia| clear - SH47; lia| |].
              + intros x Hx Ho. apply MUTt. rewrite Mem.wa_unsigned by (clear - Hx SI SH47; lia).
                cbn [outside] in Ho |- *. clear - Hx Ho APS. repeat split; try exact I; try tauto; lia.
              + unfold ISLayout.isl_layout, ISLayout.isl_vals. cbn [A_isyncKitA.fupdWA].
                clear - K8f K16f K28f K68f.
                A_isyncKitA.fupdW_goA ltac:(first [exact K8f| exact K16f| exact K28f| exact K68f]).
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - exact RGf.
            - exact IVf.
            - unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. split; [|split].
              + exact (shz0_heapI L RNG1 (psa_m ps1) LB1 mT pq aq nq pv 112 HAT BPIr BQ1 BQ2 ltac:(clear; lia) PV8 eq_refl).
              + exact (shz0_heapI L RNG1 (psa_m ps1) LB1 mT pS3 AS3 nS3 S 7176 HAT BSIr
                         ltac:(clear - ESr; lia) ltac:(clear - ESZr; lia) ltac:(clear; lia)
                         ltac:(clear - S16; Z.div_mod_to_equations; lia) eq_refl).
              + intros WNZ.
                (* the window's block after the reset (case_eq: no hypothesis is abstracted) *)
                assert (WBX : exists pW AW nW, In (to_ablock (pW, AW, nW)) LB1 /\ AW <= W3
                                /\ W3 + arr_len (is_window st3) <= AW + nW).
                { pose proof GWr as GW'. unfold ZRepA.ogrant_atA in GW'. revert GW'.
                  case_eq (is_window_blk st3); [intros bw EB GW'| intros EB GW'; exfalso; exact (WNZ GW')].
                  destruct GW' as ([[pW AW] nW] & LW & EW & EWZ). cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA] in EW, EWZ.
                  unfold A_hookStmt.HOOK_HDR_A in EW, EWZ.
                  exists pW, AW, nW. split.
                  - unfold LB1. apply in_or_app; left. apply in_map. apply in_or_app; right. exact (bmapA_inI _ _ _ _ LW).
                  - split; clear - EW EWZ; lia. }
                destruct WBX as (pW & AW & nW & HWI1 & W1 & W2).
                destruct (WIVr WNZ) as (WB3 & WL3 & _).
                assert (WLP : 0 < arr_len (is_window st3)) by (rewrite WL3; apply Z.pow_pos_nonneg; clear - WB3; lia).
                exact (shz_heapI L RNG1 (psa_m ps1) LB1 mT pW AW nW W3 (arr_len (is_window st3)) HAT HWI1 W1 W2 WLP). }
          split.
          { (* the cursors: the search's next_in / avail_in, the entry's next_out / avail_out; the reset keeps them *)
            unfold A_isyncStmt.zi_cursorsA. change (pv + 0x0) with (pv + 0). rewrite Z.add_0_r.
            exact (conj CNIX (conj CAIX (conj CNOX CAOX))). }
          split.
          { (* CAR *) intros CARi. exact (InflateCarrier14.car_sync14 _ _ _ _ _ _ _ _ EH CARi CQ CW). }
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_fin_carq _ _ CQ1).
  Qed.

  (**               (Qed cut of inf_back_AU): the statement is the proof state at this point (printed by a
            build), its proof the original tactics *)
  Lemma isync_c1A :
    forall (L : alayout),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (LB LBL : list ablk3),
    forall (FK : list ablock),
    forall (HA : Z -> option Z),
    forall (m : mem),
    forall (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (lo pv inp no ao : Z),
    forall (inb : list Z),
    forall (z : zstrm),
    forall (ist : inflate_state),
    let LB0 : list ablock := map to_ablock (LB ++ LBL) ++ FK in
    forall (HP : AHEAPa L RNG (psa_m s) LB0 m),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + 1 < 2 ^ 31),
    forall (MI : mem_inv psegs m),
    forall (RT : RtCellsA.rt_cellsA m),
    forall (SP : Z),
    forall (ST : stk psegs m lo SP),
    forall (LOA : ATOP + 4096 <= lo),
    forall (LOH : 17594333495296 <= lo),
    forall (LOS : lo + (144 + (144 + 8192)) <= SP),
    forall (SPT : SP <= ABase.al_top L),
    forall (SP16 : SP mod 16 = 0),
    forall (SZ0 : stk_shz0 psegs m SP (144 + (144 + 8192))),
    forall (RA2 : bv_unsigned ra mod 2 = 0),
    forall (FRM0 : frm0 fc),
    forall (RSTK : rng RNG lo (ABase.al_top L - lo)),
    forall (RSTKS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo)),
    forall (RIMG : rng RNG AddrAU.img_lo (AddrAU.seg3_hi - AddrAU.img_lo)),
    forall (RIMGS : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.seg3_hi - shadow_of AddrAU.img_lo)),
    let Lm : N -> option ablk3 := LibRepA.bmapA (d_blocks d) LBL in
    forall (CQ : InflateCarReq.CARq ist),
    forall (CKTIE : is_wrap ist = 0 -> is_flags ist = -1),
    forall (bq : ablk3),
    forall (BQI : In bq LB),
    forall (BQ1 : ab3_addr bq <= pv),
    forall (BQ2 : pv + 112 <= ab3_addr bq + ab3_size bq),
    forall (BITS : is_bits ist < 40),
    forall (INL : zlength inb < 2 ^ 32),
    forall (INS : inp + zlength inb <= lo \/ SP <= inp),
    forall (INSHZ : 0 < zlength inb -> shz psegs m inp (zlength inb) /\ A_isyncStmt.in_heap_listIA LB0 inp (zlength inb)),
    forall (RIN : 0 < zlength inb -> rng RNG inp (zlength inb) /\ rng RNG (shadow_of inp) (Z.of_nat (nshz inp (zlength inb)))),
    forall (TOP47 : ABase.al_top L <= 2 ^ 47),
    forall (AF1 : ABase.AIMG_HI <= ABase.al_fake L),
    forall (AF2 : ABase.al_fake L + 11571200 <= ATOP),
    forall (s' : inflate_state),
    forall (SQR : ZiSeqR.SEQr ist s'),
    forall (S W h0 : Z),
    forall (SAt : ZiRepA.srep_infA_at_hz ZA0 ZF0 (ZRepA.hka_hdr ZRepA.HKA_FA) m Lm HA pv z s' S W h0),
    forall (SQ : InflateIeq.SEQ ist s'),
    forall (ZSR : ZRepA.zsrepA ZiRepA.zmsg_infA ZA0 ZF0 m pv S z),
    forall (GZ : ZRepA.gzh_addrA HA (is_head s') h0),
    forall (SC : ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S {| ISLayout.q_strm := pv; ISLayout.q_window := W |} (iset_head s' h0)),
    forall (WN : W <> 0 -> MemRel.cells Segs6a.s6a_segs m W 1 1 (arr_len (is_window s')) (arr_get (is_window s'))),
    forall (RG : ZiRepA.isk_rangesA s'),
    forall (IV : ZiRepA.isk_invA s' S W pv),
    forall (S16 : S mod 16 = 0),
    forall (SI : AddrAU.seg3_hi <= S),
    forall (SH47 : S + 7176 <= 2 ^ 47),
    forall (SM : amem_rng S 7176),
    forall (PVI : AddrAU.seg3_hi <= pv),
    forall (PVM : amem_rng pv 112),
    forall (WEQ : W = 0 <-> is_window_blk s' = None),
    forall (WIV : W <> 0 -> 0 <= is_wbits s' <= 23 /\ arr_len (is_window s') = 2 ^ is_wbits s' /\ W mod 16 = 0 /\ AddrAU.seg3_hi <= W /\ W + arr_len (is_window s') <= 2 ^ 47 /\ amem_rng W (arr_len (is_window s'))),
    forall (ZS40 : rw_cells psegs m (pv + 40) [C8 (wz (zs_total_out z))]),
    forall (ZS96 : rw_cells psegs m (pv + 96) [C8 (wz (zs_adler z))]),
    forall (ZSMSG : exists ma : Z, ZiRepA.zmsg_infA (zs_msg z) ma /\ rw_cells psegs m (pv + 48) [C8 (wz ma)]),
    forall (ZR1 : 0 <= zs_total_in z < 2 ^ 64),
    forall (ZR2 : 0 <= zs_total_out z < 2 ^ 64),
    forall (ZR3 : 0 <= zs_adler z < 2 ^ 64),
    forall (ZR4 : - 2 ^ 31 <= zs_data_type z < 2 ^ 31),
    forall (PV0 : 0 < pv),
    forall (PV8 : pv mod 8 = 0),
    forall (PVH : pv + 2 ^ 8 <= 2 ^ 64),
    forall (SZW : W <> 0 -> shz psegs m W (arr_len (is_window s'))),
    forall (WW : W <> 0 -> wr_at psegs m W (arr_len (is_window s'))),
    forall (APS : pv + 112 <= S \/ S + 7176 <= pv),
    forall (APW : W <> 0 -> (pv + 112 <= W \/ W + arr_len (is_window s') <= pv) /\ (S + 7176 <= W \/ W + arr_len (is_window s') <= S)),
    forall (ESB : is_self_blk s' = is_self_blk ist),
    forall (EWB : is_window_blk s' = is_window_blk ist),
    forall (EHD : is_head s' = is_head ist),
    forall (pS : aptrA),
    forall (AS nS : Z),
    forall (LS : Lm (is_self_blk s') = Some (pS, AS, nS)),
    forall (ES : S = AS + 32),
    forall (ESZ : S + 7176 <= AS + nS),
    forall (BSI : In (to_ablock (pS, AS, nS)) LB0),
    forall (NBS : 1 <= nS <= ABase.AREQMAX),
    forall (N0S : 0 <= nS),
    forall (ATPS : AS + nS <= ATOP),
    forall (A16S : AS mod 16 = 0),
    forall (R1S : rng RNG AS nS),
    forall (R2S : rng RNG (AsanEmbed.shad AS) (AsanEmbed.shlen (nS + 7))),
    forall (bp : ablock),
    forall (BPI : In bp LB0),
    forall (BP1 : ABase.ab_addr bp <= pv),
    forall (BP2 : pv + 112 <= ABase.ab_addr bp + ABase.ab_size bp),
    forall (PV47 : pv + 112 <= 2 ^ 47),
    forall (APV : pv >= SP \/ pv + 112 <= lo),
    forall (PVS : pv + 112 <= lo \/ SP <= pv),
    forall (RPV : rng RNG pv 112),
    forall (RPV14 : rng RNG (shadow_of pv) 14),
    forall (WBLK : W <> 0 -> exists (pW : aptrA) (AW nW : Z), In {| ABase.ab_kind := ABase.ABHeap pW; ABase.ab_addr := AW; ABase.ab_size := nW |} LB0 /\ AW <= W /\ W + arr_len (is_window s') <= AW + nW),
    forall (RMD : 16180 <= is_mode s' <= 16211),
    forall (RBT : 0 <= is_bits s' < 2 ^ 32 /\ is_bits s' < 64),
    forall (RBH : 0 <= is_hold s' < 2 ^ is_bits s'),
    forall (RHV : 0 <= is_have s' < 2 ^ 32),
    forall (RWRF : - 2 ^ 31 <= is_wrap s' < 2 ^ 31 /\ - 2 ^ 31 <= is_flags s' < 2 ^ 31 /\ 0 <= is_wbits s' < 2 ^ 32),
    forall (CNO : rw_cells psegs m (pv + 24) [C8 (wz no)]),
    forall (CAO : rw_cells psegs m (pv + 32) [C4 (wz ao)]),
    forall (NLT : 0 <= zlength inb),
    forall (EMD : is_mode s' = is_mode ist),
    forall (EBT : is_bits s' = is_bits ist),
    forall (EHL : is_hold s' = is_hold ist),
    forall (EFL : is_flags s' = is_flags ist),
    forall (EWR : is_wrap s' = is_wrap ist),
    forall (EWB' : is_wbits s' = is_wbits ist),
    forall (EWBK : is_window_blk s' = is_window_blk ist),
    forall (SPH : SP <= 2 ^ 47),
    forall (CKF : Inflate.inflateStateCheck ist = false),
    forall (PPV : forall x : Z, pv <= x < pv + 112 -> A_isyncStmt.isyncX Lm pv ist x),
    forall (PS : forall x : Z, S <= x < S + 7176 -> A_isyncStmt.isyncX Lm pv ist x),
    forall (RZA : 0 < ZA0 < 2 ^ 64),
    forall (RZF : 0 < ZF0 < 2 ^ 64),
    forall (RS7 : rng RNG S 7176),
    forall (RSS : rng RNG (shadow_of S) 897),
    forall (SM' : 0 <= S /\ S + 7176 <= 2147450880 \/ 17594333495296 <= S /\ S + 7176 <= 2 ^ 47),
    forall (PVM' : 0 <= pv /\ pv + 112 <= 2147450880 \/ 17594333495296 <= pv /\ pv + 112 <= 2 ^ 47),
    forall (INAM' : 0 <= inp /\ inp + zlength inb <= 2147450880 \/ 17594333495296 <= inp /\ inp + zlength inb <= 2 ^ 47),
    forall (SAT : S + 7176 <= SP - 144),
    forall (RFR : rng RNG (SP - 144) 144),
    forall (INP0 : 0 < zlength inb -> 0 < inp),
    forall (LEN : Z.of_nat (length (to_bytes inb)) = zlength inb),
    forall (mE : mem),
    forall (WME : wmono psegs m mE),
    forall (MIE : mem_inv psegs mE),
    forall (FRH : rw_cells psegs mE (SP - 104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
    forall (KC : zlength inb <> 0 \/ 8 <= is_bits s'),
    forall (mD : mem),
    forall (MUD : munch [(SP - 144 + 36, SP - 144 + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] mE mD),
    forall (WMD : wmono psegs mE mD),
    forall (MID : mem_inv psegs mD),
    forall (md hd bt hv : Z),
    forall (EDP : A_isyncDrainA.drain_postA (is_mode s') (is_bits s') (is_hold s') (is_have s') = (md, hd, bt, hv)),
    forall (CMDd : rw_cells psegs mD (S + 8) [C4 (wz md)]),
    forall (CHBd : rw_cells psegs mD (S + 96) [C8 (wz hd); C4 (wz bt)]),
    forall (RHVd : 0 <= hv < 2 ^ 32),
    forall (MUED : munch [(SP - 144, SP); (SP - 144 + 36, SP - 144 + 40); (S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] m mD),
    forall (WMED : wmono psegs m mD),
    forall (INSD : 0 < zlength inb -> shz psegs mD inp (zlength inb)),
    forall (RPV24 : rng RNG pv 24),
    forall (RPVS3 : rng RNG (shadow_of pv) 3),
    forall (mX : mem) (G N : Z) (y5 y6 y7 y9 y0 y1 y14 y2 y16 y17 y18 y25 y26 y28 y29 y30 y31 : word), munch [(S + 156, S + 160); (pv, pv + 24)] mD mX -> wmono psegs mD mX -> mem_inv psegs mX -> InflateSync.syncsearch_loop inb hv 0 = (G, N) -> 0 <= N <= zlength inb -> G <> 4 -> rw_cells psegs mX (S + 156) [C4 (wz G)] -> rw_cells psegs mX pv [C8 (wz (inp + N))] -> rw_cells psegs mX (pv + 8) [C4 (wz (zlength inb - N))] -> rw_cells psegs mX (pv + 16) [C8 (wz (zs_total_in z + N))] -> implMDA RNG (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk : zhooks zghost => InflateSync.V14.inflateSync_m ivar_16 hk ist {| zc_input := inb; zc_avail_out := 0; zc_strm := z |}) d) s (A_isyncStmt.isync_postA AI ra (wz SP) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp no ao inb z ist m) (MS (mkR ra (wz (SP - 144)) gp (wz RATP_A) y5 y6 y7 (wz (pv + 72)) y9 (wz pv) (wz (-3)) y0 y1 y14 y2 y16 y17 y18 (wz (S + 8)) (wz S) (wz 2147450880) (wz ((Z.shiftr (pv + 72) 3) + 2147450880)) (wz ((Z.shiftr (S + 8) 3) + 2147450880)) s8 y25 y26 s11 y28 y29 y30 y31) FR (wz (addr! (AddrAU.f_inflateSync + 0x5fc))) fc None mX (seg_rom psegs)).
  Proof.
    intros L RNG d s LB LBL FK HA m ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo pv inp no ao inb z ist LB0 HP AEF SCH AN0 AN1 MI RT SP ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 RSTK RSTKS RIMG RIMGS Lm CQ CKTIE bq BQI BQ1 BQ2 BITS INL INS INSHZ RIN TOP47 AF1 AF2 s' SQR S W h0 SAt SQ ZSR GZ SC WN RG IV S16 SI SH47 SM PVI PVM WEQ WIV ZS40 ZS96 ZSMSG ZR1 ZR2 ZR3 ZR4 PV0 PV8 PVH SZW WW APS APW ESB EWB EHD pS AS nS LS ES ESZ BSI NBS N0S ATPS A16S R1S R2S bp BPI BP1 BP2 PV47 APV PVS RPV RPV14 WBLK RMD RBT RBH RHV RWRF CNO CAO NLT EMD EBT EHL EFL EWR EWB' EWBK SPH CKF PPV PS RZA RZF RS7 RSS SM' PVM' INAM' SAT RFR INP0 LEN mE WME MIE FRH KC mD MUD WMD MID md hd bt hv EDP CMDd CHBd RHVd MUED WMED INSD RPV24 RPVS3.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
        intros mS G N y5'' y6'' y7'' y9'' y12'' y13'' y14'' y15'' y16'' y17'' y18'' y25'' y26'' y28'' y29'' y30'' y31''
          MUS WMS MIS ESS RNN G4 CHVs CNIs CAIs CTIs.
        destruct (drain_twinI s' md hd bt hv RG ltac:(clear - BITS EBT; lia) EDP) as (EPS & RG1 & EMDd).
        pose proof (A_isyncKitA.munch_appI _ _ m mD mS MUED MUS) as MUA. cbn [app] in MUA.
        pose proof (wmono_trans psegs m mD mS WMED WMS) as WMA.
        (* the save area at mS: off the drain's and the search's ranges *)
        assert (CSVs : rw_cells psegs mS (SP - 104)
                         [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
        { apply (rw_cells_transport psegs _ mE mS _ _ FRH (A_isyncKitA.munch_appI _ _ mE mD mS MUD MUS)
                   (wmono_trans psegs mE mD mS WMD WMS)).
          cbn [app disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
          clear - SAT APS PVS LOS. repeat split; try exact I; lia. }
        to_evtF.
        eapply (A_isyncExitA.isync_exitA_ok RNG mS FR fc _ SP (-3) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
          [ clear - LOA AL LOS; lia | exact SPH | exact SP16 | exact CSVs | exact RFR | ].
        (* the model: the search from the drained count, then Z_DATA_ERROR; the twins stay SEQr *)
        assert (NBUF : (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false).
        { apply andb_false_iff. destruct KC as [KC|KC];
            [left; apply Z.eqb_neq; exact KC| right; apply Z.ltb_ge; rewrite <- EBT; exact KC]. }
        assert (ESS' : InflateSync.syncsearch_loop inb (is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync s')) 0 = (G, N))
          by (rewrite EPS; cbn [is_have iset_have]; exact ESS).
        assert (ESm : InflateSync.syncsearch (is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync ist)) inb = (G, N)).
        { unfold InflateSync.syncsearch. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync_have ist s' SQ). exact ESS'. }
        apply (zliftD_noHookA RNG _ d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s ist G,
                                       ZIface.mkZRet N [] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_z z N) Z_DATA_ERROR) s _ _).
        { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSync14P.sync14_miss _ (hooksD req_fa G0) ist inb z _ G N CKF NBUF ESm G4). }
        apply evtF_done.
        assert (SQ2 : ZiSeqR.SEQr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s ist G) (iset_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync s') G)).
        { split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.pre_sync_seq ist s' G SQ)|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.pre_sync_rq. exact (proj2 SQR). }
        assert (RGG : 0 <= G < 2 ^ 32) by exact (ss_loop_rangeI _ _ _ _ _ ESS RHVd).
        assert (NR32 : 0 <= N < 2 ^ 32) by (clear - RNN INL; lia).
        (* the heap at mS: every range written since the call is client memory *)
        assert (HAS : AHEAPa L RNG (psa_m s) LB0 mS).
        { refine (AMalloc_iface.AI_frame AI L RNG (psa_m s) LB0 m mS _ HP MUA WMA _).
          repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
            unfold AMalloc_iface.aclient_range, AMalloc_iface.aclient_app_range;
            first [ left; left; clear - LOS LOA SPH; lia
                  | right; left; exists (to_ablock (pS, AS, nS)); split; [exact BSI|];
                    cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]; clear - ES ESZ; lia
                  | right; left; exists bp; split; [exact BPI|]; clear - BP1 BP2; lia ]. }
        (* the stream's bytes from m: off every range but their own *)
        assert (KS : forall x, S <= x < S + 7176 ->
                       outside [(S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] x -> mS (Mem.wa x) = m (Mem.wa x)).
        { intros x Hx Ho. apply MUA. rewrite Mem.wa_unsigned by (clear - Hx SI SH47; lia).
          cbn [outside] in Ho |- *. clear - Hx Ho SAT APS. repeat split; try exact I; try tauto; lia. }
        assert (KP : forall x, pv <= x < pv + 112 -> ~ (pv <= x < pv + 24) -> mS (Mem.wa x) = m (Mem.wa x)).
        { intros x Hx Ho. apply MUA. rewrite Mem.wa_unsigned by (clear - Hx PV0 PV47; lia).
          cbn [outside]. clear - Hx Ho PVS LOS APS. repeat split; try exact I; lia. }
        assert (KW : W <> 0 -> ZiRepLawsA.agree_on m mS W (W + arr_len (is_window s'))).
        { intros NW x Hx. destruct (WBLK NW) as (pW & AW & nW & HW & W1 & W2).
          pose proof (AMalloc_iface.AI_block_bounds AI L RNG (psa_m s) LB0 m _ HP HW) as (BkW & _ & BFW).
          cbn [ABase.ab_addr ABase.ab_size] in BkW, BFW. unfold ABase.AIMG_HI in BkW.
          destruct (APW NW) as (APW1 & APW2).
          apply MUA. rewrite Mem.wa_unsigned by (clear - Hx W1 W2 BkW BFW AH; lia).
          cbn [outside]. clear - Hx W1 W2 BkW BFW APW1 APW2 LOS LOA AL.
          repeat split; try exact I; lia. }
        assert (KPA : forall a b, pv + 24 <= a -> b <= pv + 112 -> ZiRepLawsA.agree_on m mS a b)
          by (intros a b A1 A2 x Hx; apply KP; clear - Hx A1 A2 PV0; lia).
        (* the state's four cells at mS *)
        assert (TRX : forall A cs, rw_cells psegs mD A cs -> (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 156) ->
                        rw_cells psegs mS A cs).
        { intros A cs H B. apply (rw_cells_transport psegs _ mD mS A cs H MUS WMS).
          cbn [disjoint_from]. clear - B APS. repeat split; try exact I; lia. }
        apply (proj1 (Startup_kit.rw_cells_app psegs mD (S + 96) [C8 (wz hd)] [C4 (wz bt)])) in CHBd.
        destruct CHBd as (CH80 & CH88). cbn [cells_size csize Nat.add] in CH88. change (S + 96 + Z.of_nat 8) with (S + 96 + 8) in CH88.
        replace (S + 96 + 8) with (S + 104) in CH88 by (clear - S16; lia).
        pose proof RG1 as RG1'. unfold ZiRepA.isk_rangesA in RG1'.
        destruct RG1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RHD & RBT2 & _).
        cbn [is_hold is_bits iset_have iset_bits iset_hold iset_mode] in RHD, RBT2.
        assert (K8 : MemRel.cell psegs mS (S + 8) 4 md).
        { apply A_isyncKitA.c4_cellA; [apply TRX; [exact CMDd| cbn; clear - S16; lia]|]. rewrite EMDd. unfold SYNC. lia. }
        assert (K80 : MemRel.cell psegs mS (S + 96) 8 hd)
          by (apply A_isyncKitA.c8_cellA; [apply TRX; [exact CH80| cbn; clear - S16; lia]| exact RHD]).
        assert (K88 : MemRel.cell psegs mS (S + 104) 4 bt)
          by (apply A_isyncKitA.c4_cellA; [apply TRX; [exact CH88| cbn; clear - S16; lia]| clear - RBT2; lia]).
        assert (K140 : MemRel.cell psegs mS (S + 156) 4 G) by (apply A_isyncKitA.c4_cellA; [exact CHVs| clear - RGG; lia]).
        refine (post_noneB L RNG d s LB LBL FK HA m mS ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  FR fc SP lo pv inp no ao S inb z ist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s ist G)
                  (ZIface.mkZRet N [] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_z z N) Z_DATA_ERROR)
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP ST LOA LOH LOS SPH SP16 SZ0 FRM0 AEF RT PVM SM PVI SI
                  MUA WMA _ HAS MIS PPV PS _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.pre_sync_carq ist G CQ)).
        * (* the window kept *)
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s. cbn [is_window_blk iset_have].
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync_keep ist) as (_ & _ & _ & _ & _ & _ & _ & E2). exact E2.
        * (* the blocks *)
          unfold LibRepA.inf_blksA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s. cbn [is_self_blk is_reqwrap is_reqbits is_window_blk iset_have].
          destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync_keep ist) as (_ & _ & _ & _ & _ & _ & E1 & E2). rewrite E1, E2. reflexivity.
        * (* the writes: the frame, the buffer, the state's cells, the z_stream's cursors *)
          repeat apply Forall_cons; try apply Forall_nil; unfold safeB; cbn [fst snd];
            first [ right; right; clear; lia | right; left; clear; lia | left; clear; lia ].
        * cbn [zr_rc]. unfold Z_DATA_ERROR. lia.
        * cbn [zr_consumed]. exact RNN.
        * (* the representation at the -3 state *)
          cbn [zr_strm]. unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
          exists (iset_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync s') G). split; [exact SQ2|]. exists S, W, h0. rewrite EPS.
          apply (A_isyncKitA.srep_infA_at_updA m mS Lm HA pv z _ s' _ S W h0 h0 SAt).
          -- intros x Hx. apply KS; [clear - Hx; lia| cbn [outside]; clear - Hx; repeat split; try exact I; lia].
          -- exact KW.
          -- exact WMA.
          -- eapply (A_isyncKitA.zsrepA_updA _ _ _ m mS pv S z _ (wz (inp + N)) (wz (ZIface.zlength inb - N)) ZSR).
             ++ intros x Hx. apply KP; clear - Hx; lia.
             ++ exact CNIs.
             ++ exact CAIs.
             ++ cbn [zs_total_in ZIface.zs_set_total_in]. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.tin_bv _ N NR32), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.land32_small N NR32).
                exact CTIs.
             ++ cbn [zs_total_out ZIface.zs_set_total_in].
                eapply ZiRepLawsA.rw_cells_keepK; [exact ZS40| apply KPA; cbn; clear - PV0; lia].
             ++ cbn [zs_msg ZIface.zs_set_total_in]. destruct ZSMSG as (ma & MOK & CMA). exists ma. split; [exact MOK|].
                eapply ZiRepLawsA.rw_cells_keepK; [exact CMA| apply KPA; cbn; clear - PV0; lia].
             ++ cbn [zs_adler ZIface.zs_set_total_in].
                eapply ZiRepLawsA.rw_cells_keepK; [exact ZS96| apply KPA; cbn; clear - PV0; lia].
             ++ reflexivity.
             ++ unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_z. cbn [zs_total_in ZIface.zs_set_total_in]. unfold ZIface.wrap64.
                change 18446744073709551615 with (Z.ones 64).
                rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia.
             ++ exact ZR2.
             ++ exact ZR3.
          -- cbn [is_head iset_have iset_bits iset_hold iset_mode]. exact GZ.
          -- eapply (A_isyncKitA.isl_fupdWA m mS [(S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] S _
                       (iset_head s' h0) _ SC); [clear - SI; lia| clear - SH47; lia| exact KS|].
             unfold ISLayout.isl_layout, ISLayout.isl_vals. cbn [A_isyncKitA.fupdWA].
             clear - K8 K80 K88 K140.
             A_isyncKitA.fupdW_goA ltac:(first [exact K8| exact K80| exact K88| exact K140]).
          -- reflexivity.
          -- reflexivity.
          -- reflexivity.
          -- reflexivity.
          -- reflexivity.
          -- reflexivity.
          -- exact (A_isyncKitA.isk_rangesA_haveI _ G RG1 RGG).
          -- exact IV.
          -- unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. cbn [is_window iset_have iset_bits iset_hold iset_mode].
             split; [|split].
             ++ destruct bq as [[pq aq] nq]. cbn [ab3_addr ab3_size fst snd] in BQ1, BQ2.
                exact (shz0_heapI L RNG (psa_m s) LB0 mS pq aq nq pv 112 HAS
                         (in_or_app _ _ _ (or_introl (in_map to_ablock _ (pq, aq, nq) (in_or_app _ _ _ (or_introl BQI)))))
                         BQ1 BQ2 ltac:(clear; lia) PV8 eq_refl).
             ++ exact (shz0_heapI L RNG (psa_m s) LB0 mS pS AS nS S 7176 HAS BSI ltac:(clear - ES; lia)
                         ltac:(clear - ESZ; lia) ltac:(lia) ltac:(clear - S16; Z.div_mod_to_equations; lia) eq_refl).
             ++ intros NW. destruct (WBLK NW) as (pW & AW & nW & HW & W1 & W2). destruct (WIV NW) as (WB & WL & _).
                apply (shz_heapI L RNG (psa_m s) LB0 mS pW AW nW W _ HAS HW W1 W2). rewrite WL.
                apply Z.pow_pos_nonneg; clear - WB; lia.
        * (* the cursors *)
          cbn [zr_consumed]. unfold A_isyncStmt.zi_cursorsA. refine (conj _ (conj _ (conj _ _))).
          -- change (pv + 0x0) with (pv + 0). rewrite Z.add_0_r. exact CNIs.
          -- exact CAIs.
          -- eapply ZiRepLawsA.rw_cells_keepK; [exact CNO| apply KPA; cbn; clear - PV0; lia].
          -- eapply ZiRepLawsA.rw_cells_keepK; [exact CAO| apply KPA; cbn; clear - PV0; lia].
        * (* the carrier: the drain and the search keep CAR *)
          intros HC. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s.
          destruct (InflateCarrier.car_sync_pre ist HC) as (HC1 & HM1).
          change (InflateCarDef.CAR (iset_have (InflateCarrier.sync_pre ist) G)).
          apply InflateCarrier.car_have_sync; [exact HC1| exact HM1| exact RGG].
  Qed.

  Theorem isync_okA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_isyncStmt.inflateSync_stmtA AI RESV.
  Proof.
    unfold A_isyncStmt.inflateSync_stmtA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv inp no ao inb z ist
      PRE TRR TRZ SR CQ CW CKTIE PVB ZAP ZFP WC BITS CUR INB INR INL INAM INS INSHZ INX RIN.
    (* the hooked PRE, opened *)
    destruct PRE as (HP & RSVOK & HKCI & LBR & AEF & SCH & AN0 & AN1 & CFG & IDS & MI & RT & ST & LOA & LOH & LOS & SPT
                     & SP16 & SZ0 & TP & RA2 & FRM0 & RSTK & RSTKS & RIMG & RIMGS).
    set (Lm := LibRepA.bmapA (d_blocks d) LBL) in *.
    (* sp as a number; tp *)
    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (SP := bv_unsigned sp) in *. clearbody SP. subst sp. subst tp.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _ & _ & _ & AF1 & AF2).
    unfold A_isyncStmt.ISYNC_STACK_A, A_irwStmt.IR_STACK_A, ABase.AFREE_STACK in LOS, SZ0.
    set (LB0 := map to_ablock (LB ++ LBL) ++ FK) in *.
    (* the twin and its witnesses (zlib 1.4: the twin's relation is SEQr) *)
    pose proof SR as (s' & SQR & S & W & h0 & SAt).
    pose proof (ZiSeqR.seqr_seq _ _ SQR) as SQ.
    pose proof SAt as (ZSR & GZ & SC & LN & WK & CD & WN & RG & BL & WRb & APt & IV & SH).
    pose proof IV as (S16 & SI & SH47 & SM & PVI & PVM & WEQ & WIV & _).
    pose proof ZSR as (ZS56 & ZS64 & ZS72 & _ & ZS16 & ZS40 & _ & ZS96 & ZSMSG & _ & ZR1 & ZR2 & ZR3 & ZR4 & PV0 & PV8 & PVH).
    pose proof SH as (SZP & SZS & SZW).
    pose proof WRb as (WS & WW & WZ).
    pose proof APt as (APS & APW).
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SH47, SM, APS, APW, SZS, WS.
    pose proof (ZiRepLawsA.SEQ_ids ist s' SQ) as (ESB & EWB & EHD).
    destruct (ZiRepLawsA.isk_blocksA_fp Lm s' ist S W BL ESB EWB) as (FPS & FPW).
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in FPS.
    (* the state's block: a library block (Lm maps into LBL), so above the image and below ATOP *)
    pose proof BL as (GS & GW).
    destruct GS as ([[pS AS] nS] & LS & ES & ESZ). cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA] in ES, ESZ.
    unfold A_hookStmt.HOOK_HDR_A, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ES, ESZ.
    pose proof (bmapA_inI _ _ _ _ LS) as HSB.
    assert (BSI : In (to_ablock (pS, AS, nS)) LB0)
      by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact HSB).
    pose proof (AMalloc_iface.AI_block AI _ _ _ _ _ pS AS nS HP BSI) as (NBS & (ABKS & N0S & ATPS & A16S) & R1S & R2S & _).
    (* the z_stream's block *)
    destruct PVB as (bq & BQI & BQ1 & BQ2).
    set (bp := to_ablock bq).
    assert (BPI : In bp LB0) by (apply in_or_app; left; apply in_map; apply in_or_app; left; exact BQI).
    assert (BP1 : ABase.ab_addr bp <= pv) by (unfold bp; destruct bq as [[pq aq] nq]; cbn in BQ1 |- *; exact BQ1).
    assert (BP2 : pv + 112 <= ABase.ab_addr bp + ABase.ab_size bp)
      by (unfold bp; destruct bq as [[pq aq] nq]; cbn in BQ2 |- *; exact BQ2).
    clearbody bp.
    assert (PV47 : pv + 112 <= 2 ^ 47) by (clear - PVM; unfold amem_rng, HIGHMEM_LO, SHB in PVM; lia).
    (* the stream's apartness from the stack: the z_stream's interval *)
    unfold A_irwStmt.zi_apartA in ZAP. rewrite Forall_forall in ZAP.
    pose proof (ZAP (pv, pv + 112) ltac:(left; reflexivity)) as APV. cbn [fst snd] in APV.
    rewrite unsigned_lit in APV by (clear - LOA LOH LOS SPT TOP47 AL; unfold HIGHMEM_LO in LOH; lia).
    assert (PVS : pv + 112 <= lo \/ SP <= pv) by (clear - APV; lia).
    (* the z_stream's footprint: its slice *)
    destruct ZFP as (ZFPV & ZFPB).
    destruct (ZFPV pv 112 ltac:(lia) ltac:(lia) ltac:(lia)) as (PSHZ & AWIN & RPV & RPVW).
    assert (RPV14 : rng RNG (shadow_of pv) 14).
    { unfold CalleeF6a.win_shad_rng in RPVW. eapply rng_sub; [exact RPVW| |];
        unfold shadow_of, SHB, AsanEmbed.shad, AsanEmbed.ASHOFF; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - PV0 PV8; Z.div_mod_to_equations; lia. }
    assert (WBLK : W <> 0 -> exists pW AW nW, In (ABase.mkABlock (ABase.ABHeap pW) AW nW) LB0 /\ AW <= W
                              /\ W + arr_len (is_window s') <= AW + nW).
    { intros NW. pose proof GW as GW'. unfold ZRepA.ogrant_atA in GW'. destruct (is_window_blk s') as [bw|];
        [| exfalso; exact (NW GW')].
      destruct GW' as ([[pW AW] nW] & LW & EW & EWZ). cbn [fst snd ZRepA.hka_hdr ZRepA.HKA_FA] in EW, EWZ.
      unfold A_hookStmt.HOOK_HDR_A in EW, EWZ.
      exists pW, AW, nW. split; [| first [ (clear - EW EWZ; lia) | lia ] ].
      apply in_or_app; left. apply (in_map to_ablock (LB ++ LBL) (pW, AW, nW)). apply in_or_app; right.
      exact (bmapA_inI _ _ _ _ LW). }
    (* the model's scalars on the twin *)
    pose proof RG as RG0. unfold ZiRepA.isk_rangesA in RG0.
    assert (RMD : HEAD <= is_mode s' <= SYNC) by (clear - RG0; tauto).
    assert (RBT : 0 <= is_bits s' < 2^32 /\ is_bits s' < 64) by (clear - RG0; tauto).
    assert (RBH : 0 <= is_hold s' < 2 ^ is_bits s') by (clear - RG0; tauto).
    assert (RHV : 0 <= is_have s' < 2 ^ 32) by (clear - RG0; tauto).
    assert (RWRF : -2^31 <= is_wrap s' < 2^31 /\ -2^31 <= is_flags s' < 2^31 /\ 0 <= is_wbits s' < 2^32) by (clear - RG0; tauto).
    clear RG0. unfold HEAD, SYNC in RMD.
    (* the entry's cells *)
    assert (ZSH : rw_cells psegs m (pv + 56) [C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)]).
    { change [C8 (wz S); C8 (wz ZA0); C8 (wz ZF0)] with ([C8 (wz S)] ++ [C8 (wz ZA0); C8 (wz ZF0)]).
      apply Startup_kit.rw_cells_app. split; [exact ZS56|]. cbn [cells_size csize Nat.add].
      change [C8 (wz ZA0); C8 (wz ZF0)] with ([C8 (wz ZA0)] ++ [C8 (wz ZF0)]).
      apply Startup_kit.rw_cells_app. split.
      - replace (pv + 56 + Z.of_nat 8) with (pv + 64) by lia. exact ZS64.
      - cbn [cells_size csize Nat.add]. replace (pv + 56 + Z.of_nat 8 + Z.of_nat 8) with (pv + 72) by lia. exact ZS72. }
    pose proof (ISLayout.isl_strm _ _ _ _ _ _ _ SC) as C0. pose proof (ISLayout.isl_mode _ _ _ _ _ _ _ SC) as C8m.
    pose proof (ISLayout.isl_bits _ _ _ _ _ _ _ SC) as C88.
    cbn [ISLayout.q_strm is_mode is_bits iset_head] in C0, C8m, C88. rewrite Z.add_0_r in C0.
    assert (SMD : rw_cells psegs m S [C8 (wz pv); C4 (wz (is_mode s'))]).
    { change [C8 (wz pv); C4 (wz (is_mode s'))] with ([C8 (wz pv)] ++ [C4 (wz (is_mode s'))]).
      apply Startup_kit.rw_cells_app. split.
      - eapply A_isyncKitA.cell_rw_C8I; [exact C0| exact WS| lia| lia].
      - cbn [cells_size csize Nat.add]. replace (S + Z.of_nat 8) with (S + 8) by lia.
        eapply A_isyncKitA.cell_rw_C4I; [exact C8m| exact WS| lia| lia]. }
    assert (SBT : rw_cells psegs m (S + 104) [C4 (wz (is_bits s'))])
      by (eapply A_isyncKitA.cell_rw_C4I; [exact C88| exact WS| lia| lia]).
    pose proof CUR as (CNI & CAI & CNO & CAO).
    assert (NLT : 0 <= ZIface.zlength inb) by (unfold ZIface.zlength; lia).
    pose proof (seq_coreI ist s' SQ) as (EMD & EBT & EHL & EFL & EWR & EWB' & EWBK).
    assert (SPH : SP <= 2 ^ 47) by (clear - SPT TOP47; lia).
    assert (CKF : Inflate.inflateStateCheck ist = false).
    { unfold Inflate.inflateStateCheck. rewrite <- EMD. unfold HEAD, SYNC.
      apply orb_false_iff. split; apply Z.ltb_ge; lia. }
    assert (PPV : forall x, pv <= x < pv + 112 -> A_isyncStmt.isyncX Lm pv ist x) by (intros x Hx; left; exact Hx).
    assert (PS : forall x, S <= x < S + 7176 -> A_isyncStmt.isyncX Lm pv ist x) by (intros x Hx; right; exact (FPS x Hx)).
    assert (RZA : 0 < ZA0 < 2 ^ 64) by (cbn [ZRepA.hka_za ZRepA.HKA_FA]; unfold A_hookStmt.A_FA_ZALLOC; lia).
    assert (RZF : 0 < ZF0 < 2 ^ 64) by (cbn [ZRepA.hka_zf ZRepA.HKA_FA]; unfold A_hookStmt.A_FA_ZFREE; lia).
    assert (RS7 : rng RNG S 7176) by (eapply rng_sub; [exact R1S| clear - ES; lia| clear - ESZ; lia]).
    assert (RSS : rng RNG (shadow_of S) 897).
    { eapply rng_sub; [exact R2S| |]; unfold shadow_of, SHB, AsanEmbed.shad, AsanEmbed.shlen, AsanEmbed.ASHOFF;
        rewrite !Z.shiftr_div_pow2 by lia; clear - ES ESZ A16S N0S ABKS; unfold ABase.ablk, ABase.AIMG_HI in ABKS;
        Z.div_mod_to_equations; lia. }
    (* both: the frame and the state, the input's address (in_heap_listIA, l.194-195 of the statement, and
       AI_block_bounds) *)
    unfold HIGHMEM_LO in LOH.
    pose proof SM as SM'. unfold amem_rng, SHB, HIGHMEM_LO in SM'.
    pose proof PVM as PVM'. unfold amem_rng, SHB, HIGHMEM_LO in PVM'.
    pose proof INAM as INAM'. unfold amem_rng, SHB, HIGHMEM_LO in INAM'.
    assert (SAT : S + 7176 <= SP - 144) by (clear - ES ESZ ATPS LOA LOS; lia).
    assert (RFR : rng RNG (SP - 144) 144) by (eapply rng_sub; [exact RSTK| clear - LOS; lia| clear - SPT; lia]).
    assert (INP0 : 0 < ZIface.zlength inb -> 0 < inp).
    { intros LP. destruct (INSHZ LP) as (_ & (bi & BII & BI1 & BI2)).
      pose proof (AMalloc_iface.AI_block_bounds AI L RNG (psa_m s) LB0 m bi HP BII) as (Bb1 & _ & _).
      unfold ABase.AIMG_HI in Bb1. clear - Bb1 BI1. lia. }
    assert (LEN : Z.of_nat (length (to_bytes inb)) = ZIface.zlength inb)
      by (unfold to_bytes, ZIface.zlength; rewrite length_map; reflexivity).
    (* walk the machine first, then the row's zliftD at the state it reaches *)
    to_evtF.
    eapply (A_isyncEntA.isync_entA_ok RNG FR fc _ m SP lo pv S (ZIface.zlength inb) (is_bits s') ZA0 ZF0 (is_mode s'));
      [ exact MI | exact RT | exact ST | clear - LOS; lia | exact SP16 | exact SPH | clear - LOS LOH; unfold HIGHMEM_LO; lia
      | clear - LOA AL; lia | exact PV0 | exact PV8 | exact PVM | exact PVS | clear - SI; lia | exact S16 | exact SM
      | left; clear - ES ESZ ATPS LOA; lia | exact APS | exact CAI | exact ZSH | exact SMD | exact SBT | exact RZA
      | exact RZF | exact RMD | clear - NLT INL; lia | clear - RBT; lia | exact SZP | exact SZS | exact RIMG | exact RFR
      | exact RPV | exact RPV14 | exact RS7 | exact RSS | | ].
    - (* + 0x164: the drain, the search, then Z_DATA_ERROR or the found path *)
      intros mE jk y12 y13 y15 MUE WME MIE RTE STE FRL FRH KC.
      destruct (frame40I mE (SP - 144) jk FRL) as ((j0 & j8 & j16 & j24 & SPL4) & (c0 & c1 & c2 & c3 & CBUF)).
      assert (TRE : forall A cs, rw_cells psegs m A cs -> (A + Z.of_nat (cells_size cs) <= SP - 144 \/ SP <= A) ->
                      rw_cells psegs mE A cs)
        by (intros A cs H D; apply (rw_cells_transport psegs _ m mE A cs H MUE WME); cbn [disjoint_from]; exact (conj D I)).
      (* the state's cells the drain reads, at m then at mE *)
      pose proof (ISLayout.isl_hold _ _ _ _ _ _ _ SC) as C80. pose proof (ISLayout.isl_have _ _ _ _ _ _ _ SC) as C140.
      cbn [is_hold is_have iset_head] in C80, C140.
      assert (SHD : rw_cells psegs m (S + 96) [C8 (wz (is_hold s')); C4 (wz (is_bits s'))]).
      { change [C8 (wz (is_hold s')); C4 (wz (is_bits s'))] with ([C8 (wz (is_hold s'))] ++ [C4 (wz (is_bits s'))]).
        apply Startup_kit.rw_cells_app.
        split; [eapply A_isyncKitA.cell_rw_C8I; [exact C80| exact WS| clear - S16; lia| clear - S16; lia]|].
        cbn [cells_size csize Nat.add]. change (S + 96 + Z.of_nat 8) with (S + 96 + 8).
        replace (S + 96 + 8) with (S + 104) by (clear - S16; lia). exact SBT. }
      assert (SHV : rw_cells psegs m (S + 156) [C4 (wz (is_have s'))])
        by (eapply A_isyncKitA.cell_rw_C4I; [exact C140| exact WS| clear - S16; lia| clear - S16; lia]).
      assert (SMD8 : rw_cells psegs m (S + 8) [C4 (wz (is_mode s'))])
        by (eapply A_isyncKitA.cell_rw_C4I; [exact C8m| exact WS| clear - S16; lia| clear - S16; lia]).
      assert (CMD : rw_cells psegs mE (S + 8) [C4 (wz (is_mode s'))])
        by (apply TRE; [exact SMD8| left; cbn; clear - SAT; lia]).
      assert (CHB : rw_cells psegs mE (S + 96) [C8 (wz (is_hold s')); C4 (wz (is_bits s'))])
        by (apply TRE; [exact SHD| left; cbn; clear - SAT; lia]).
      assert (CHV : rw_cells psegs mE (S + 156) [C4 (wz (is_have s'))])
        by (apply TRE; [exact SHV| left; cbn; clear - SAT; lia]).
      assert (SZSE : shz0 psegs mE S 7176).
      { apply (shz0_carryI m mE _ S 7176 SZS MUE ltac:(clear - SI; lia) ltac:(clear - S16; Z.div_mod_to_equations; lia)
                 ltac:(lia) ltac:(clear - SH47; lia)).
        intros a Ha. cbn [outside]. split; [| exact I]. rewrite shadow_divI by (clear - Ha SI; lia).
        clear - Ha SH47 LOH LOS. Z.div_mod_to_equations. lia. }
      to_evtF.
      eapply (A_isyncDrainA.isync_drainA_ok RNG FR fc _ mE S (SP - 144) (is_mode s') (is_bits s') (is_hold s')
                (is_have s') c0 c1 c2 c3);
        [ exact MIE | exact S16 | exact SM | clear - SI; lia | clear - SP16; Z.div_mod_to_equations; lia
        | unfold amem_rng, HIGHMEM_LO; right; clear - LOH LOS SPH; lia | clear - LOH LOS; lia | left; exact SAT
        | exact CMD | exact CHB | exact CHV | exact CBUF | exact SZSE | exact RMD | clear - BITS EBT RBT; lia | exact RBH
        | exact RHV | exact RS7 | exact RSS | eapply rng_sub; [exact RSTK| clear - LOS; lia| clear - SPT; lia] | ].
      intros mD y5' y6' y7' y12' y13' y15' y16' y17' MUD WMD MID DPOST.
      revert DPOST. destruct (A_isyncDrainA.drain_postA (is_mode s') (is_bits s') (is_hold s') (is_have s'))
        as [[[md hd] bt] hv] eqn:EDP.
      intros (CMDd & CHBd & CHVd & RHVd).
      pose proof (A_isyncKitA.munch_appI _ _ m mE mD MUE MUD) as MUED. cbn [app] in MUED.
      pose proof (wmono_trans psegs m mE mD WME WMD) as WMED.
      (* the z_stream's bytes kept from m: off the frame and the drain's ranges *)
      assert (KPD : ZiRepLawsA.agree_on m mD pv (pv + 112)).
      { intros x Hx. apply MUED. rewrite Mem.wa_unsigned by (clear - Hx PV0 PV47; lia). cbn [outside].
        clear - Hx PVS LOS APS. repeat split; try exact I; lia. }
      rewrite Z.add_0_r in CNI.
      assert (CNID : rw_cells psegs mD pv [C8 (wz inp)])
        by (eapply ZiRepLawsA.rw_cells_keepK; [exact CNI| eapply ZiRepLawsA.agree_on_sub; [exact KPD| |]; cbn; lia]).
      assert (CAID : rw_cells psegs mD (pv + 8) [C4 (wz (ZIface.zlength inb))])
        by (eapply ZiRepLawsA.rw_cells_keepK; [exact CAI| eapply ZiRepLawsA.agree_on_sub; [exact KPD| |]; cbn; lia]).
      assert (CTID : rw_cells psegs mD (pv + 16) [C8 (wz (zs_total_in z))])
        by (eapply ZiRepLawsA.rw_cells_keepK; [exact ZS16| eapply ZiRepLawsA.agree_on_sub; [exact KPD| |]; cbn; lia]).
      (* no shadow byte is written: the frame is in HighMem, the state's and the buffer's bytes are application memory *)
      assert (OUTSHD : forall a, 0 <= a < 2 ^ 47 ->
                         outside [(SP - 144, SP); (SP - 144 + 36, SP - 144 + 40); (S + 8, S + 12); (S + 96, S + 108);
                                  (S + 156, S + 160)] (shadow_of a)).
      { intros a Ha. rewrite shadow_divI by (clear - Ha LOH LOS SM' SI SH47; lia). cbn [outside]. clear - Ha LOH LOS SM' SI SH47.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      assert (SZSD : shz0 psegs mD S 7176).
      { apply (shz0_carryI m mD _ S 7176 SZS MUED ltac:(clear - SI; lia) ltac:(clear - S16; Z.div_mod_to_equations; lia)
                 ltac:(lia) ltac:(clear - SH47; lia)).
        intros a Ha. apply OUTSHD. clear - Ha SI SH47. lia. }
      assert (SZPD : shz0 psegs mD pv 112).
      { apply (shz0_carryI m mD _ pv 112 SZP MUED ltac:(clear - PV0; lia) PV8 ltac:(lia) ltac:(clear - PV47; lia)).
        intros a Ha. apply OUTSHD. clear - Ha PV0 PV47. lia. }
      (* the input at mD: off the frame (it is apart from the stack), off the state (it is not the stream's) *)
      assert (INBD : bytes_at psegs mD inp (to_bytes inb)).
      { destruct (Z_lt_le_dec 0 (ZIface.zlength inb)) as [LP|LZ].
        - eapply ShadowKitA.bytes_at_munch; [exact INB| exact MUED|].
          intros i Hi.
          assert (NXi : ~ (S <= inp + Z.of_nat i < S + 7176))
            by (intros Hs; exact (INX (inp + Z.of_nat i) ltac:(clear - Hi LEN; lia) (PS _ Hs))).
          cbn [outside]. clear - Hi LEN INS LOS NXi. repeat split; try exact I; lia.
        - assert (EL : to_bytes inb = [])
            by (clear - LZ; destruct inb; [reflexivity| unfold ZIface.zlength in LZ; cbn [length] in LZ; lia]).
          rewrite EL in INB |- *. destruct INB as (I0 & I1 & _).
          split; [exact I0| split; [exact I1| intros i Hi; exfalso; cbn in Hi; clear - Hi; lia]]. }
      assert (INSD : 0 < ZIface.zlength inb -> shz psegs mD inp (ZIface.zlength inb)).
      { intros LP. destruct (INSHZ LP) as ((r & Hr & HB) & _). exists r. split; [exact Hr|]. unfold u8ro in *.
        assert (LSB : length (shz_bytes inp (ZIface.zlength inb) r) = nshz inp (ZIface.zlength inb))
          by (unfold shz_bytes; rewrite length_app, repeat_length; cbn [length];
              pose proof (nshz_pos inp _ ltac:(clear - INAM'; lia) LP) as NP; clear - NP; lia).
        eapply ShadowKitA.bytes_at_munch; [exact HB| exact MUED|]. intros i Hi. rewrite LSB in Hi.
        clear - Hi INAM' SM' SI SH47 LOS LOH LP.
        unfold nshz in Hi. cbn [outside]. unfold shadow_of, SHB.
        rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
        repeat split; try exact I; Z.div_mod_to_equations; lia. }
      assert (RPV24 : rng RNG pv 24) by (eapply rng_sub; [exact RPV| clear - PV0; lia| clear - PV0; lia]).
      assert (RPVS3 : rng RNG (shadow_of pv) 3) by (eapply rng_sub; [exact RPV14| clear - PV0; lia| clear - PV0; lia]).
      to_evtF.
      eapply (A_isyncSearchA.isync_searchA_ok RNG FR fc _ mD S pv inp (zs_total_in z) hv (SP - 144) inb);
        [ exact MID | exact S16 | exact SM | clear - SI; lia | exact PVM | exact PV0 | exact APS
        | exact CNID | exact CAID | exact CTID | exact CHVd | exact RHVd | exact ZR1 | exact SZSD | exact SZPD
        | exact INBD | exact INR | exact INL | clear - INAM'; lia | exact INSD | exact INP0
        | exact RS7 | exact RSS | exact RPV24 | exact RPVS3 | exact (fun LP => proj1 (RIN LP))
        | exact (fun LP => proj2 (RIN LP)) | | ].
      + (* got <> 4: Z_DATA_ERROR to the epilogue *)
        exact (isync_c1A L RNG d s LB LBL FK HA m ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo pv inp no ao inb z ist HP AEF SCH AN0 AN1 MI RT SP ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 RSTK RSTKS RIMG RIMGS CQ CKTIE bq BQI BQ1 BQ2 BITS INL INS INSHZ RIN TOP47 AF1 AF2 s' SQR S W h0 SAt SQ ZSR GZ SC WN RG IV S16 SI SH47 SM PVI PVM WEQ WIV ZS40 ZS96 ZSMSG ZR1 ZR2 ZR3 ZR4 PV0 PV8 PVH SZW WW APS APW ESB EWB EHD pS AS nS LS ES ESZ BSI NBS N0S ATPS A16S R1S R2S bp BPI BP1 BP2 PV47 APV PVS RPV RPV14 WBLK RMD RBT RBH RHV RWRF CNO CAO NLT EMD EBT EHL EFL EWR EWB' EWBK SPH CKF PPV PS RZA RZF RS7 RSS SM' PVM' INAM' SAT RFR INP0 LEN mE WME MIE FRH KC mD MUD WMD MID md hd bt hv EDP CMDd CHBd RHVd MUED WMED INSD RPV24 RPVS3).
      + (* got = 4: the found path (FoundPre, the call of inflateReset, FoundTail, the epilogue) *)
        intros mS N y5'' y6'' y7'' y9'' y11'' y12'' y13'' y14'' y15'' y16'' y17'' y28'' y29'' y30'' y31''
          MUS WMS MIS ESS RNN CHVs CNIs CAIs CTIs.
        destruct (drain_twinI s' md hd bt hv RG ltac:(clear - BITS EBT; lia) EDP) as (EPS & RG1 & EMDd).
        pose proof (A_isyncKitA.munch_appI _ _ m mD mS MUED MUS) as MUA. cbn [app] in MUA.
        pose proof (wmono_trans psegs m mD mS WMED WMS) as WMA.
        pose proof (A_isyncKitA.munch_appI _ _ mE mD mS MUD MUS) as MUES. cbn [app] in MUES.
        pose proof (wmono_trans psegs mE mD mS WMD WMS) as WMES.
        assert (NR32 : 0 <= N < 2 ^ 32) by (clear - RNN INL; lia).
        (* the cells FoundPre reads at mS *)
        assert (SPL4s : rw_cells psegs mS (SP - 144) [C8 j0; C8 j8; C8 j16; C8 j24]).
        { apply (rw_cells_transport psegs _ mE mS _ _ SPL4 MUES WMES).
          cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
          clear - SAT APS PVS LOS. repeat split; try exact I; lia. }
        pose proof (ISLayout.isl_flags _ _ _ _ _ _ _ SC) as Cfl. cbn [is_flags iset_head] in Cfl.
        assert (CFLm : rw_cells psegs m (S + 28) [C4 (wz (is_flags s'))])
          by (eapply A_isyncKitA.cell_rw_C4I; [exact Cfl| exact WS| clear - S16; lia| clear - S16; lia]).
        assert (KPF : forall a b, pv + 24 <= a -> b <= pv + 112 -> ZiRepLawsA.agree_on m mS a b).
        { intros a b A1 A2 x Hx. apply MUA. rewrite Mem.wa_unsigned by (clear - Hx A1 A2 PV0 PV47; lia).
          cbn [outside]. clear - Hx A1 A2 PVS LOS APS. repeat split; try exact I; lia. }
        assert (KSF : forall a b, S + 12 <= a -> b <= S + 96 -> ZiRepLawsA.agree_on m mS a b).
        { intros a b A1 A2 x Hx. apply MUA. rewrite Mem.wa_unsigned by (clear - Hx A1 A2 SI SH47; lia).
          cbn [outside]. clear - Hx A1 A2 SAT APS. repeat split; try exact I; lia. }
        assert (CFLs : rw_cells psegs mS (S + 28) [C4 (wz (is_flags s'))])
          by (eapply ZiRepLawsA.rw_cells_keepK; [exact CFLm| apply KSF; cbn; clear - S16; lia]).
        assert (CTOs : rw_cells psegs mS (pv + 40) [C8 (wz (zs_total_out z))])
          by (eapply ZiRepLawsA.rw_cells_keepK; [exact ZS40| apply KPF; cbn; clear - PV0; lia]).
        (* the stream's shadows at mS: nothing since the call writes a shadow byte *)
        assert (OUTSHS : forall a, 0 <= a < 2 ^ 47 ->
                           outside [(SP - 144, SP); (SP - 144 + 36, SP - 144 + 40); (S + 8, S + 12); (S + 96, S + 108);
                                    (S + 156, S + 160); (S + 156, S + 160); (pv, pv + 24)] (shadow_of a)).
        { intros a Ha. rewrite shadow_divI by (clear - Ha LOH LOS SM' PVM' SI SH47 PV0 PV47; lia). cbn [outside]. clear - Ha LOH LOS SM' PVM' SI SH47 PV0 PV47.
          repeat split; try exact I; Z.div_mod_to_equations; lia. }
        assert (SZSs : shz0 psegs mS S 7176).
        { apply (shz0_carryI m mS _ S 7176 SZS MUA ltac:(clear - SI; lia) ltac:(clear - S16; Z.div_mod_to_equations; lia)
                   ltac:(lia) ltac:(clear - SH47; lia)).
          intros a Ha. apply OUTSHS. clear - Ha SI SH47. lia. }
        assert (SZPs : shz0 psegs mS pv 112).
        { apply (shz0_carryI m mS _ pv 112 SZP MUA ltac:(clear - PV0; lia) PV8 ltac:(lia) ltac:(clear - PV47; lia)).
          intros a Ha. apply OUTSHS. clear - Ha PV0 PV47. lia. }
        assert (RFL : -2 ^ 31 <= is_flags s' < 2 ^ 31) by (clear - RWRF; lia).
        assert (RSB : rng RNG (SP - 144) 32) by (eapply rng_sub; [exact RSTK| clear - LOS; lia| clear - SPT; lia]).
        to_evtF.
        eapply (A_isyncFoundA.isync_found_preA_ok RNG FR fc _ mS (SP - 144) pv S (is_flags s') (zs_total_out z)
                  j0 j8 j16 j24);
          [ exact MIS | exact S16 | exact SM | clear - SI; lia | exact PVM | exact PV0 | exact PV8 | exact APS
          | clear - SP16; Z.div_mod_to_equations; lia | unfold amem_rng, HIGHMEM_LO; right; clear - LOH LOS SPH; lia
          | clear - LOH LOS; lia | left; clear - SAT; lia | clear - PVS LOS; lia
          | exact SPL4s | exact CFLs | exact CTOs | exact RFL | exact ZR2 | exact SZSs | exact SZPs
          | exact RS7 | exact RSS | exact RPV | exact RPV14 | exact RSB | ].
        intros mF y11F MUF WMF MIF CSPF.
        (* inflateReset's entry: the call under the row's zliftD (ZcLiftA.zliftD_seqA) *)
        assert (NBUF : (ZIface.zlength inb =? 0) && (is_bits ist <? 8) = false).
        { apply andb_false_iff. destruct KC as [KC|KC];
            [left; apply Z.eqb_neq; exact KC| right; apply Z.ltb_ge; rewrite <- EBT; exact KC]. }
        assert (ESS4 : InflateSync.syncsearch_loop inb (is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync s')) 0 = (4, N))
          by (rewrite EPS; cbn [is_have iset_have]; exact ESS).
        assert (ESm : InflateSync.syncsearch (is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync ist)) inb = (4, N)).
        { unfold InflateSync.syncsearch. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync_have ist s' SQ). exact ESS4. }
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync_keep ist) as (_ & EFk & EWRk & ECk & _ & EWbk & ESk & EWk).
        assert (CK2 : Inflate.inflateStateCheck (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s ist 4) = false) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync_ck ist).
        assert (WN2 : is_wbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s ist 4) = 0 -> is_window_blk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s ist 4) = None).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s. cbn [is_wbits is_window_blk iset_have]. rewrite EWbk, EWk.
          intros W0. exact (proj2 (proj2 (WC W0))). }
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSync14P.sync14_reset_run (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s ist 4) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_z z N)
                    (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) CK2 WN2) as (s3m & z3 & g3 & ER & EGS & EGC & WN3).
        assert (EG3 : g3 = mkG (zg_tick g3) (d_sched32 d) (d_cfg d) (zg_log g3)).
        { revert EGS EGC. destruct g3 as [tk sc cf lg]. cbn. intros EGS EGC. rewrite EGS, EGC. reflexivity. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSync14P.sync14_hit ist inb z N _ s3m z3 Z_OK g3 CKF NBUF ESm ER WN3) as EH.
        (* the writes from the call to the reset, as one munch from m *)
        pose proof (A_isyncKitA.munch_appI _ _ m mS mF MUA MUF) as MUEF. cbn [app] in MUEF.
        pose proof (wmono_trans psegs m mS mF WMA WMF) as WMTF.
        assert (SAFEF : Forall (safeB pv S SP)
                          [(SP - 144, SP); (SP - 144 + 36, SP - 144 + 40); (S + 8, S + 12); (S + 96, S + 108);
                           (S + 156, S + 160); (S + 156, S + 160); (pv, pv + 24); (SP - 144, SP - 144 + 32)]).
        { repeat apply Forall_cons; try apply Forall_nil; unfold safeB; cbn [fst snd];
            first [ right; right; clear; lia | right; left; clear; lia | left; clear; lia ]. }
        assert (EIB : LibRepA.inf_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s ist 4) = LibRepA.inf_blksA ist).
        { unfold LibRepA.inf_blksA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s. cbn [is_self_blk is_window_blk iset_have]. rewrite ESk, EWk.
          reflexivity. }
        eapply (ZcLiftA.zliftD_seqA (amallocD RESV) afreeD req_fa G0
                  (fun hk => InflateSync.inflateResetH_m hk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s ist 4) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_z z N))
                  (fun _ _ => ZIface.sret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_fin (is_flags (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync ist)) s3m,
                                           ZIface.mkZRet N [] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_zfin (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_z z N) z3) Z_OK))
                  (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d
                  (s3m, z3, Z_OK) g3 _ (zg_tick g3) []).
        * exact ER.
        * cbn [app]. rewrite <- EG3. exact EH.
        * reflexivity.
        * (* the call: the hooked reset's contract at the searched representation, sp = SB = SP - 144 *)
          (* the heap at mF: every range written since the call is client memory *)
          assert (HAF : AHEAPa L RNG (psa_m s) LB0 mF).
          { refine (AMalloc_iface.AI_frame AI L RNG (psa_m s) LB0 m mF _ HP MUEF WMTF _).
            repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
              unfold AMalloc_iface.aclient_range, AMalloc_iface.aclient_app_range;
              first [ left; left; clear - LOS LOA SPH; lia
                    | right; left; exists (to_ablock (pS, AS, nS)); split; [exact BSI|];
                      cbn [to_ablock ABase.ab_addr ABase.ab_size fst snd]; clear - ES ESZ; lia
                    | right; left; exists bp; split; [exact BPI|]; clear - BP1 BP2; lia ]. }
          (* the image's data, the     cells there *)
          assert (IMKF : forall x : word, AddrAU.img_lo <= bv_unsigned x < AddrAU.img_hi -> mF x = m x)
            by exact (img_keepB m mF SP lo pv S _ LOH ltac:(clear - LOS; lia) PVI SI MUEF SAFEF).
          assert (AEFF : aef_cells psegs PAEF_BLOCK PAEF_EXT mF d).
          { pose proof AEF as (AE0 & AE4 & AE16 & (rest & RL & AEX)). unfold PAEF_BLOCK, PAEF_EXT in *.
            refine (conj _ (conj _ (conj _ (ex_intro _ rest (conj RL _))))).
            all: eapply ZiRepLawsA.rw_cells_keepK; [first [exact AE0| exact AE4| exact AE16| exact AEX]|].
            1: intros x Hx. 1: first [ lazymatch type of Hx with context [Z.of_nat (cells_size ?cs)] =>
                     let n := eval vm_compute in (Z.of_nat (cells_size cs)) in
                     lazymatch n with context [cells_size] => fail | context [length] => fail
                     | _ => change (Z.of_nat (cells_size cs)) with n in Hx end end
                 | cbn [cells_size csize Nat.add] in Hx ]. 1: rewrite ?length_app, ?length_map in Hx.
            1: apply IMKF.
            1: rewrite Mem.wa_unsigned by (clear - Hx; lia); clear - Hx; lia.
            1: intros x Hx. 1: first [ lazymatch type of Hx with context [Z.of_nat (cells_size ?cs)] =>
                     let n := eval vm_compute in (Z.of_nat (cells_size cs)) in
                     lazymatch n with context [cells_size] => fail | context [length] => fail
                     | _ => change (Z.of_nat (cells_size cs)) with n in Hx end end
                 | cbn [cells_size csize Nat.add] in Hx ]. 1: rewrite ?length_app, ?length_map in Hx.
            1: apply IMKF.
            1: rewrite Mem.wa_unsigned by (clear - Hx; lia); clear - Hx; lia.
            1: intros x Hx. 1: first [ lazymatch type of Hx with context [Z.of_nat (cells_size ?cs)] =>
                     let n := eval vm_compute in (Z.of_nat (cells_size cs)) in
                     lazymatch n with context [cells_size] => fail | context [length] => fail
                     | _ => change (Z.of_nat (cells_size cs)) with n in Hx end end
                 | cbn [cells_size csize Nat.add] in Hx ]. 1: rewrite ?length_app, ?length_map in Hx.
            1: apply IMKF.
            1: rewrite Mem.wa_unsigned by (clear - Hx; lia); clear - Hx; lia.
            1: intros x Hx. 1: first [ lazymatch type of Hx with context [Z.of_nat (cells_size ?cs)] =>
                     let n := eval vm_compute in (Z.of_nat (cells_size cs)) in
                     lazymatch n with context [cells_size] => fail | context [length] => fail
                     | _ => change (Z.of_nat (cells_size cs)) with n in Hx end end
                 | cbn [cells_size csize Nat.add] in Hx ]. 1: rewrite ?length_app, ?length_map in Hx.
            1: apply IMKF.
            1: rewrite Mem.wa_unsigned by (clear - Hx; lia); clear - Hx; lia. }
          assert (RTF : RtCellsA.rt_cellsA mF) by exact (A_updwinF.rt_cellsA_eq_on m mF RT IMKF).
          (* the stack below SB *)
          assert (STF : stk psegs mF lo (SP - 144)).
          { pose proof (A_isyncKitA.stk_wmonoI m mF lo SP ST WMTF ltac:(clear - LOH; lia)) as STF0.
            exact (proj1 (stk_split psegs mF lo (SP - 144) SP STF0 ltac:(clear - LOS LOA AL; lia))). }
          assert (SZF : stk_shz0 psegs mF (SP - 144) (144 + 8192)).
          { unfold stk_shz0 in SZ0 |- *.
            assert (SZ0' : shz0 psegs m (SP - 144 - (144 + 8192)) (144 + 8192))
              by (apply (ShadowKitA.shz0_sub psegs m (SP - (144 + (144 + 8192))) (144 + (144 + 8192)));
                  [clear - LOS LOA AL; lia| clear; lia| clear; lia| clear; lia| clear - SPH; lia| exact SZ0]).
            apply (shz0_carryI m mF _ _ _ SZ0' MUEF ltac:(clear - LOS LOA AL; lia)
                     ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(clear; lia) ltac:(clear - SPH; lia)).
            intros a Ha. apply (outside_safeB _ _ _ SAFEF). intros [l h] SF Hin. cbn [fst snd] in Hin.
            unfold safeB in SF. cbn [fst snd] in SF. rewrite shadow_divI in Hin by (clear - Ha LOS LOA AL; lia).
            clear - Ha Hin SF PVM' SM' LOS LOA AL SPH. destruct SF as [SF|[SF|SF]]; Z.div_mod_to_equations; lia. }
          (* the stream's bytes from m: off every range but their own *)
          assert (KS : forall x, S <= x < S + 7176 ->
                         outside [(S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] x -> mF (Mem.wa x) = m (Mem.wa x)).
          { intros x Hx Ho. apply MUEF. rewrite Mem.wa_unsigned by (clear - Hx SI SH47; lia).
            cbn [outside] in Ho |- *. clear - Hx Ho SAT APS. repeat split; try exact I; try tauto; lia. }
          assert (KP : forall x, pv <= x < pv + 112 -> ~ (pv <= x < pv + 24) -> mF (Mem.wa x) = m (Mem.wa x)).
          { intros x Hx Ho. apply MUEF. rewrite Mem.wa_unsigned by (clear - Hx PV0 PV47; lia).
            cbn [outside]. clear - Hx Ho PVS LOS APS. repeat split; try exact I; lia. }
          assert (KW : W <> 0 -> ZiRepLawsA.agree_on m mF W (W + arr_len (is_window s'))).
          { intros NW x Hx. destruct (WBLK NW) as (pW & AW & nW & HW & W1 & W2).
            pose proof (AMalloc_iface.AI_block_bounds AI L RNG (psa_m s) LB0 m _ HP HW) as (BkW & _ & BFW).
            cbn [ABase.ab_addr ABase.ab_size] in BkW, BFW. unfold ABase.AIMG_HI in BkW.
            destruct (APW NW) as (APW1 & APW2).
            apply MUEF. rewrite Mem.wa_unsigned by (clear - Hx W1 W2 BkW BFW AH; lia).
            cbn [outside]. clear - Hx W1 W2 BkW BFW APW1 APW2 LOS LOA AL.
            repeat split; try exact I; lia. }
          (* the cells the representation reads at mF *)
          pose proof (A_isyncKitA.munch_appI _ _ mD mS mF MUS MUF) as MUSF. cbn [app] in MUSF.
          pose proof (wmono_trans psegs mD mS mF WMS WMF) as WMSF.
          assert (TRX : forall A cs, rw_cells psegs mD A cs -> (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 156) ->
                          rw_cells psegs mF A cs).
          { intros A cs H B. apply (rw_cells_transport psegs _ mD mF A cs H MUSF WMSF).
            cbn [disjoint_from]. clear - B SAT APS. repeat split; try exact I; lia. }
          apply (proj1 (Startup_kit.rw_cells_app psegs mD (S + 96) [C8 (wz hd)] [C4 (wz bt)])) in CHBd.
          destruct CHBd as (CH80 & CH88). cbn [cells_size csize Nat.add] in CH88.
          change (S + 96 + Z.of_nat 8) with (S + 96 + 8) in CH88.
          replace (S + 96 + 8) with (S + 104) in CH88 by (clear - S16; lia).
          pose proof RG1 as RG1'. unfold ZiRepA.isk_rangesA in RG1'.
          destruct RG1' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RHD & RBT2 & _).
          cbn [is_hold is_bits iset_have iset_bits iset_hold iset_mode] in RHD, RBT2.
          assert (K8 : MemRel.cell psegs mF (S + 8) 4 md).
          { apply A_isyncKitA.c4_cellA; [apply TRX; [exact CMDd| cbn; clear - S16; lia]|]. rewrite EMDd. unfold SYNC. lia. }
          assert (K80 : MemRel.cell psegs mF (S + 96) 8 hd)
            by (apply A_isyncKitA.c8_cellA; [apply TRX; [exact CH80| cbn; clear - S16; lia]| exact RHD]).
          assert (K88 : MemRel.cell psegs mF (S + 104) 4 bt)
            by (apply A_isyncKitA.c4_cellA; [apply TRX; [exact CH88| cbn; clear - S16; lia]| clear - RBT2; lia]).
          assert (K140 : MemRel.cell psegs mF (S + 156) 4 4).
          { apply A_isyncKitA.c4_cellA; [| clear; lia].
            apply (rw_cells_transport psegs _ mS mF _ _ CHVs MUF WMF).
            cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
            clear - SAT. repeat split; try exact I; lia. }
          assert (TRP : forall A cs, rw_cells psegs mS A cs -> (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
                          rw_cells psegs mF A cs).
          { intros A cs H B. apply (rw_cells_transport psegs _ mS mF A cs H MUF WMF).
            cbn [disjoint_from]. clear - B PVS LOS. repeat split; try exact I; lia. }
          assert (KPA : forall a b, pv + 24 <= a -> b <= pv + 112 -> ZiRepLawsA.agree_on m mF a b)
            by (intros a b A1 A2 x Hx; apply KP; clear - Hx A1 A2 PV0; lia).
          assert (SQ4 : ZiSeqR.SEQr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s ist 4) (iset_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync s') 4)).
          { split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.pre_sync_seq ist s' 4 SQ)|].
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.pre_sync_rq. exact (proj2 SQR). }
          assert (EIV4 : A_irwStmt.strm_ivlsIA Lm pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s ist 4) = A_irwStmt.strm_ivlsIA Lm pv ist).
          { unfold A_irwStmt.strm_ivlsIA, LibRepA.inf_blksA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s.
            cbn [is_self_blk is_window_blk iset_have]. rewrite ESk, EWk. reflexivity. }
          eapply (IR L RNG d s LB LBL FK HA mF) with (s' := iset_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.pre_sync s') 4)
            (S := S) (W := W) (h := h0).
          { (* the hooked PRE at the call: sp = SB, ra = + 0x4f0 *)
            unfold A_irwStmt.zi_hook_preA. rewrite !unsigned_lit by (clear - LOS LOA AL SPH; lia).
            split; [exact HAF|]. split; [exact RSVOK|]. split; [exact HKCI|]. split; [exact LBR|]. split; [exact AEFF|].
            split; [exact SCH|]. split; [exact AN0|]. split; [exact AN1|]. split; [exact CFG|]. split; [exact IDS|].
            split; [exact MIF|]. split; [exact RTF|]. split; [exact STF|].
            split; [exact LOA|]. split; [exact LOH|].
            split; [unfold A_irwStmt.IR_STACK_A, ABase.AFREE_STACK; clear - LOS; lia|].
            split; [clear - SPT; lia|]. split; [clear - SP16; Z.div_mod_to_equations; lia|].
            split; [exact SZF|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact FRM0|].
            split; [exact RSTK|]. split; [exact RSTKS|]. split; [exact RIMG| exact RIMGS]. }
          { exact TRR. }
          { exact SQ4. }
          { (* the representation at the searched state, at mF: the search's twin, have = 4 *)
            rewrite EPS.
            apply (A_isyncKitA.srep_infA_at_updA m mF Lm HA pv z _ s' _ S W h0 h0 SAt).
            - intros x Hx. apply KS; [clear - Hx; lia| cbn [outside]; clear - Hx; repeat split; try exact I; lia].
            - exact KW.
            - exact WMTF.
            - eapply (A_isyncKitA.zsrepA_updA _ _ _ m mF pv S z _ (wz (inp + N)) (wz (ZIface.zlength inb - N)) ZSR).
              + intros x Hx. apply KP; clear - Hx; lia.
              + apply TRP; [exact CNIs| cbn; clear - PV0; lia].
              + apply TRP; [exact CAIs| cbn; clear - PV0; lia].
              + cbn [zs_total_in ZIface.zs_set_total_in]. rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.tin_bv _ N NR32), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncLemP.land32_small N NR32).
                apply TRP; [exact CTIs| cbn; clear - PV0; lia].
              + cbn [zs_total_out ZIface.zs_set_total_in].
                eapply ZiRepLawsA.rw_cells_keepK; [exact ZS40| apply KPA; cbn; clear - PV0; lia].
              + cbn [zs_msg ZIface.zs_set_total_in]. destruct ZSMSG as (ma & MOK & CMA). exists ma. split; [exact MOK|].
                eapply ZiRepLawsA.rw_cells_keepK; [exact CMA| apply KPA; cbn; clear - PV0; lia].
              + cbn [zs_adler ZIface.zs_set_total_in].
                eapply ZiRepLawsA.rw_cells_keepK; [exact ZS96| apply KPA; cbn; clear - PV0; lia].
              + reflexivity.
              + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_z. cbn [zs_total_in ZIface.zs_set_total_in]. unfold ZIface.wrap64.
                change 18446744073709551615 with (Z.ones 64).
                rewrite Z.land_ones by (clear; lia). apply Z.mod_pos_bound. clear; lia.
              + exact ZR2.
              + exact ZR3.
            - cbn [is_head iset_have iset_bits iset_hold iset_mode]. exact GZ.
            - eapply (A_isyncKitA.isl_fupdWA m mF [(S + 8, S + 12); (S + 96, S + 108); (S + 156, S + 160)] S _
                        (iset_head s' h0) _ SC); [clear - SI; lia| clear - SH47; lia| exact KS|].
              unfold ISLayout.isl_layout, ISLayout.isl_vals. cbn [A_isyncKitA.fupdWA].
              clear - K8 K80 K88 K140.
              A_isyncKitA.fupdW_goA ltac:(first [exact K8| exact K80| exact K88| exact K140]).
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - reflexivity.
            - exact (A_isyncKitA.isk_rangesA_haveI _ 4 RG1 ltac:(clear; lia)).
            - exact IV.
            - unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. cbn [is_window iset_have iset_bits iset_hold iset_mode].
              split; [|split].
              + apply (shz0_carryI m mF _ pv 112 SZP MUEF ltac:(clear - PV0; lia) PV8 ltac:(clear; lia)
                         ltac:(clear - PV47; lia)).
                intros a Ha. apply (outside_safeB _ _ _ SAFEF). intros [l h] SF Hin. cbn [fst snd] in Hin.
                unfold safeB in SF. cbn [fst snd] in SF. rewrite shadow_divI in Hin by (clear - Ha PV0; lia).
                clear - Ha Hin SF PVM' SM' LOS LOH PV47. destruct SF as [SF|[SF|SF]]; Z.div_mod_to_equations; lia.
              + refine (shz0_heapI L RNG (psa_m s) LB0 mF pS AS nS S 7176 HAF BSI
                          ltac:(clear - ES; lia) ltac:(clear - ESZ; lia) ltac:(clear; lia)
                          ltac:(clear - S16; Z.div_mod_to_equations; lia) eq_refl).
              + intros NW. destruct (WBLK NW) as (pW & AW & nW & HW & W1 & W2). destruct (WIV NW) as (WB & WL & _).
                apply (shz_heapI L RNG (psa_m s) LB0 mF pW AW nW W _ HAF HW W1 W2).
                rewrite WL. apply Z.pow_pos_nonneg; clear - WB; lia. }
          { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.pre_sync_carq ist 4 CQ). }
          { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.pre_sync_carw ist 4 CW). }
          { exists bq. exact (conj BQI (conj BQ1 BQ2)). }
          { (* the stream apart from the reset's stack: its intervals are the entry's *)
            unfold A_irwStmt.zi_apartA. rewrite EIV4, Forall_forall. intros iv Hiv.
            rewrite unsigned_lit by (clear - LOS LOA AL SPH; lia).
            destruct (ZAP iv Hiv) as [Z1|Z2];
              [left; rewrite unsigned_lit in Z1 by (clear - LOA LOS AL SPH; lia); clear - Z1 LOS; lia| right; exact Z2]. }
          { (* the stream's footprint at mF: each slice's shadow from the heap at mF, its asan windows by writability *)
            assert (SLK : forall blk A k, In (to_ablock blk) LB0 -> ab3_addr blk <= A -> A + k <= ab3_addr blk + ab3_size blk ->
                            A_irwStmt.slice_okIA RNG m A k -> A_irwStmt.slice_okIA RNG mF A k).
            { intros [[p0 A0] n0] A k HB B1 B2 SOK P n P1 P2 P3. unfold ab3_addr, ab3_size in B1, B2. cbn [fst snd] in B1, B2.
              destruct (SOK P n P1 P2 P3) as (_ & AW & RR & WR). refine (conj _ (conj _ (conj RR WR))).
              - exact (shz_heapI L RNG (psa_m s) LB0 mF p0 A0 n0 P n HAF HB
                         ltac:(clear - B1 P1; lia) ltac:(clear - B2 P2; lia) P3).
              - exact (A_uwbodyF.asan_win_wmono m mF P n AW WMTF). }
            assert (EIBs : LibRepA.inf_blksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.ZiSyncFinP.sync14_s ist 4) = LibRepA.inf_blksA ist) by exact EIB.
            unfold A_irwStmt.zi_strm_fpA. rewrite EIBs. split.
            - exact (SLK bq pv 112 ltac:(apply in_or_app; left; apply in_map; apply in_or_app; left; exact BQI)
                       BQ1 BQ2 ZFPV).
            - intros b blk Hb Lb. pose proof (bmapA_inI _ _ _ _ Lb) as HBL.
              apply (SLK blk (ab3_addr blk) (ab3_size blk)); [| clear; lia| clear; lia| exact (ZFPB b blk Hb Lb)].
              apply in_or_app; left; apply in_map; apply in_or_app; right; exact HBL. }
        * (* the reset returned (the strong contract A_irwStmt.irw_post_curA): its post, then FoundTail, the epilogue
             and the post *)
          exact (isync_c3A L RNG d s LB LBL FK HA m ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo pv inp no ao inb z ist HP SCH AN0 AN1 MI SP ST LOA LOH LOS SPT SP16 SZ0 RA2 RSTK RSTKS RIMG RIMGS CQ CW CKTIE bq BQI BQ1 BQ2 BITS INL INS INSHZ RIN TOP47 AF1 AF2 s' S W h0 SQ SC WN S16 SI SH47 SM PVI PVM WEQ WIV ZR1 ZR2 ZR3 ZR4 PV0 PV8 PVH SZW WW APS APW ESB EWB EHD pS AS nS LS ES ESZ BSI NBS N0S ATPS A16S R1S R2S bp BPI BP1 BP2 PV47 APV PVS RPV RPV14 RMD RBT RBH RHV RWRF CNO CAO NLT EMD EBT EHL EFL EWR EWB' EWBK SPH CKF PPV PS RZA RZF RS7 RSS SM' PVM' INAM' SAT RFR INP0 LEN mE WME MIE FRH KC mD WMD MID md hd bt hv EDP RHVd WMED INSD RPV24 RPVS3 mS N WMS MIS ESS RNN CNIs CAIs EPS EMDd WMA MUES WMES NR32 KPF RFL RSB mF MUF WMF MIF CSPF NBUF ESS4 ESm EFk EWRk ECk EWbk ESk EWk CK2 WN2 s3m z3 g3 ER EGS EGC WN3 EG3 EH MUEF WMTF SAFEF EIB).
    - (* Z_BUF_ERROR: no input and less than a byte, straight to the epilogue *)
      exact (isync_c4A L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv inp no ao inb z ist HP AEF SCH AN0 AN1 MI RT SP ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 RSTK RSTKS RIMG RIMGS CQ CKTIE bq BQ1 BQ2 BITS INL INS INSHZ RIN TOP47 AF1 AF2 s' SQR S W h0 SAt ZSR GZ SC WN RG IV S16 SI SH47 SM PVI PVM WEQ WIV ZR1 ZR2 ZR3 ZR4 PV0 PV8 PVH SZP SZS SZW WW APS APW ESB EWB EHD pS AS nS LS ES ESZ NBS N0S ATPS A16S R1S R2S bp BP1 BP2 PV47 APV PVS RPV RPV14 WBLK RMD RBT RBH RHV RWRF CNI CAI CNO CAO NLT EMD EBT EHL EFL EWR EWB' EWBK SPH CKF PPV PS RZA RZF RS7 RSS SM' PVM' INAM' SAT RFR INP0 LEN).
  Qed.
End IsyncA.
