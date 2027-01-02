(*                            ZcC2MainA's general helper lemmas, word for word, in a kit of their own: the
   uncompress chain (ZcU2LoopA3, ZcU2MainA) cites them from here, so it no longer waits behind ZcC2MainA (and
   SetDict6aB). ZcC2MainA keeps its copies until its own 1.4 port. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA FrameA FrameOccA CalleeR6a DeflPremA TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdStmtA A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdEndWalk1U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_i2wStmt A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcStmtA ZcHkStmtA ZcDeflStmtA ZcLiftA ZcC2TopA1 ZcC2TopA5 ZcC2LoopA1 ZcC2LoopA2 ZcKitA ZcC2EntA1 ZcC2EntA2 ZcC2EntA3 ZcC2EntA4 ZcC2KeepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA A_ksiteA LibRepAP A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zc Require ZcHwlU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Cells CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcDeflA1K.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac dlia_l := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.LiaTuning.dlia.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.
Local Notation FKBo c F := (AB.mkABlock (AB.ABFake c) F (AF.fk_fsize c)).
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP.RegsFull.
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.


(** a client address stays one for a larger block list *)
Lemma aclient_addr_mono : forall {rc : runConstT} CI (LB1 LB2 : list AB.ablock) SP x,
  (forall b, In b LB1 -> In b LB2) -> AM.aclient_addr CI LB1 SP x -> AM.aclient_addr CI LB2 SP x.
Proof.
  intros rc CI LB1 LB2 SP x HL H. unfold AM.aclient_addr, AB.in_block, AB.in_fake in *.
  destruct H as [H|[H|[(b & Hb & H)|(a' & Ha' & ->)]]].
  - left; exact H.
  - right; left; exact H.
  - right; right; left. exists b. split; [apply HL; exact Hb| exact H].
  - right; right; right. exists a'. split; [|reflexivity].
    destruct Ha' as [X|[X|(c & A & n & Hin & X)]]; [left; exact X| right; left; exact X| right; right].
    exists c, A, n. split; [apply HL; exact Hin| exact X].
Qed.

(** image cells across a run whose writes lie above the image *)
Lemma img_cells_agreeA : forall (m m' : mem) W A cs, rw_cells psegs m A cs -> agree_out W m m' ->
  (forall A n, 0 <= A -> A + n <= AddrA.img_hi -> disj_franges W A n) ->
  0 <= A -> A + Z.of_nat (Lib.Cells.cells_size cs) <= AddrA.img_hi -> rw_cells psegs m' A cs.
Proof.
  intros m m' W A cs H AG IMG HA0 HAn. eapply (ShadowKitA.rw_cells_agree psegs _ m m'); [exact H| exact AG|].
  intros x Hx. apply (IMG A (Z.of_nat (Lib.Cells.cells_size cs)) HA0 HAn). lia.
Qed.

Lemma aef_cells_agreeA : forall (m m' : mem) (d : DS) W, aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> agree_out W m m' ->
  (forall A n, 0 <= A -> A + n <= AddrA.img_hi -> disj_franges W A n) -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros m m' d W AEF AG IMG.
  assert (EPB : PAEF_BLOCK + 24 <= AddrA.img_hi /\ PAEF_EXT + 4096 <= AddrA.img_hi /\ 0 <= PAEF_BLOCK /\ 0 <= PAEF_EXT)
    by (vm_compute; repeat split; discriminate).
  destruct AEF as (A1 & A2 & A3 & (rest & Hr & A4)).
  assert (B1 := img_cells_agreeA m m' W _ _ A1 AG IMG ltac:(lia) ltac:(cbn; lia)).
  assert (B2 := img_cells_agreeA m m' W _ _ A2 AG IMG ltac:(lia) ltac:(cbn; lia)).
  assert (B3 := img_cells_agreeA m m' W _ _ A3 AG IMG ltac:(lia) ltac:(cbn; lia)).
  (*                the EXT cells' bounds from EPB alone (was 3.1 s u); the 4096-byte cell's size by change, not cbn
     (cbn on the unary nat 4096 was 2.6 s u) *)
  assert (B4 := img_cells_agreeA m m' W _ _ A4 AG IMG ltac:(first [ (clear - EPB; lia) | idtac "FB1-L100"; dlia_l ])
                  ltac:(first [ (clear - EPB Hr; change (Z.of_nat (Lib.Cells.cells_size [CB 4096%nat _])) with 4096%Z; lia)
                              | idtac "FB2-L101"; (cbn; dlia_l) ])).
  exact (conj B1 (conj B2 (conj B3 (ex_intro _ rest (conj Hr B4))))).
Qed.

(**          's cells read the D-state's schedule, counter and configuration only (U's                        ) *)
Lemma aef_cells_eqdA : forall (m : mem) (d d' : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
  d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_cfg d' = d_cfg d -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d'.
Proof. intros m d d' H E1 E2 E3. unfold aef_cells in *. rewrite E1, E2, E3. exact H. Qed.

(** compress2's save area as the release reads it: the saved registers of the entry file *)
Lemma c2_saved_regs : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 r o, In (r, o) ZcC2EntA1.c2_saved ->
  getr (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 5 r)
  = getr (mkR ra sp gp tp ra ra ra s0 s1 ra ra ra ra ra ra ra ra s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra ra ra ra) (Z_to_bv 5 r).
Proof.
  intros. unfold ZcC2EntA1.c2_saved in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [inversion H; subst; reflexivity|]). destruct H.
Qed.

Lemma nodup_app_disj : forall {T} (l1 l2 : list T) x, List.NoDup (l1 ++ l2) -> List.In x l1 -> List.In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; intros l2 x ND H1 H2; [destruct H1|].
  inversion ND as [|? ? NI ND']; subst. destruct H1 as [E|H1].
  - subst. apply NI. apply in_or_app. right. exact H2.
  - exact (IH l2 x ND' H1 H2).
Qed.

(** writability carried address by address *)
Lemma wr_at_pw : forall (m m' : mem) A n, Mem.wr_at psegs m A n ->
  (forall x : word, A <= bv_unsigned x < A + n -> wview psegs m x <> None -> wview psegs m' x <> None) ->
  Mem.wr_at psegs m' A n.
Proof.
  intros m m' A n (H0 & H1 & H) K. split; [exact H0|]. split; [exact H1|].
  intros i Hi. apply K; [rewrite Mem.wa_unsigned by lia; lia| exact (H i Hi)].
Qed.

Lemma wr_at_subA : forall (m : mem) A n A' n', Mem.wr_at psegs m A n -> A <= A' -> A' + n' <= A + n ->
  Mem.wr_at psegs m A' n'.
Proof.
  intros m A n A' n' (H0 & H1 & H) LA LB. split; [lia|]. split; [lia|].
  intros i Hi. replace (A' + i) with (A + (A' - A + i)) by lia. apply H. lia.
Qed.

(** an 8-byte cell from its writability and a value read *)
Lemma rw8_of_wrA : forall (m : mem) a v, Mem.wr_at psegs m a 8 -> MemRel.cell Segs6a.s6a_segs m a 8 v ->
  rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v W C. pose proof W as (W0 & W1 & _). split; [| exact W].
  apply CellBridge.cell_ro_cells_C8; [exact C | exact W0 | lia].
Qed.

(** bytes carried address by address *)
Lemma bytes_at_pwA : forall (m m' : mem) A bs, Mem.bytes_at psegs m A bs ->
  (forall x : word, A <= bv_unsigned x < A + Z.of_nat (length bs) -> m' x = m x) -> Mem.bytes_at psegs m' A bs.
Proof.
  intros m m' A bs H K. pose proof H as (H0 & H1 & _).
  eapply (ShadowKitA.bytes_at_agree psegs _ m m');
    [exact H| exact (ZcC2KeepA.agree_of_pw m m' A (Z.of_nat (length bs)) H0 ltac:(lia) H1 K)|].
  intros i Hi Hin. cbn [in_franges] in Hin. lia.
Qed.

Lemma lbk_sub : forall (LB LBL : list ablk3) (FK : list AB.ablock) b,
  In b (map to_ablock LB ++ FK) -> In b (map to_ablock (LB ++ LBL) ++ FK).
Proof.
  intros LB LBL FK b H. apply in_app_or in H. apply in_or_app. destruct H as [H|H]; [left| right; exact H].
  rewrite map_app. apply in_or_app. left. exact H.
Qed.

(* r2 (                         ): three helpers of DUA/Zd/A_sdbF and one of DUA/Sp/A_j2pDep, word for word but for
   the segment name, so ZcU2MainA does not wait behind those texts' cones either. *)
(** mapped bytes are writable (A_sdbF's) *)
Lemma wr_at_of_mapped : forall (m : mem) a n, MemRel.mapped m a n -> 0 <= a -> a + n <= 2 ^ 64 ->
  Mem.wr_at psegs m a n.
Proof.
  intros m a n H H0 H1. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  assert (Hm : m (Mem.wa (a + i)) <> None) by (apply H; rewrite Mem.wa_unsigned by lia; lia).
  unfold wview. destruct (m (Mem.wa (a + i))); [discriminate | contradiction].
Qed.

(** an E1 cell on mapped bytes is a kit cell (A_sdbF's) *)
Lemma rw_of_cell8 : forall (m : mem) a v, MemRel.cell Segs6a.s6a_segs m a 8 v -> MemRel.mapped m a 8 -> 0 <= a ->
  a + 8 <= 2 ^ 64 -> rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v H M H0 H1. split; [exact (CellBridge.cell_ro_cells_C8 psegs m a v H H0 H1)|].
  cbn [Cells.cells_size Cells.csize]. apply wr_at_of_mapped; [exact M | lia | lia].
Qed.
Lemma rw_of_cell4 : forall (m : mem) a v, MemRel.cell Segs6a.s6a_segs m a 4 v -> MemRel.mapped m a 4 -> 0 <= a ->
  a + 4 <= 2 ^ 64 -> rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v H M H0 H1. split; [exact (CellBridge.cell_ro_cells_C4 psegs m a v H H0 H1)|].
  cbn [Cells.cells_size Cells.csize]. apply wr_at_of_mapped; [exact M | lia | lia].
Qed.

(** a byte run known byte by byte (A_j2pDep's) *)
Lemma rw_cells_of_bytes : forall (m : mem) A bs, 0 <= A -> A + Z.of_nat (length bs) <= 2 ^ 64 ->
  (forall i, (i < length bs)%nat ->
     mrd psegs m (wa (A + Z.of_nat i)) = nth_error bs i /\ wview psegs m (wa (A + Z.of_nat i)) <> None) ->
  rw_cells psegs m A [CB (length bs) bs].
Proof.
  intros m A bs H0 H1 K. split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [Cells.cells_bytes Cells.cbytes]. rewrite app_nil_r. split; [lia|]. split; [lia|].
    intros i Hi. exact (proj1 (K i Hi)).
  - cbn [Cells.cells_size Cells.csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. replace i with (Z.of_nat (Z.to_nat i)) by lia. exact (proj2 (K (Z.to_nat i) ltac:(lia))).
Qed.
