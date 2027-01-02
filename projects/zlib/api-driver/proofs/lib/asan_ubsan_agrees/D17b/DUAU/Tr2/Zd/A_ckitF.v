(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (          ; NEW): the cell kit of the ASan deflate lifts: nine general lemmas that DUA/Zd/A_sdbF
   (deflateSetDictionary's fill_window walk) opens with, word for word, in a text of their own. The lifts that cite
   only these no longer wait behind A_sdbF's closure (D6A's fill_window and setdict walks). A_sdbF keeps its copies.
   - evtF_of_mstepsF_mkR: a silent footprint run from a full-tree state, then the walk on from its end;
   - rw_cons / rw_split1 / rw_at_eq: one kit cell then the rest; the same cells at an equal address;
   - wr_at_of_mapped, rw_of_cell8 / rw_of_cell4, mapped_sub': an E1 cell on mapped bytes is a kit cell;
   - shadow_of_div. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require ZdEnvA.   (*         the Ltac environment (load-time `Ltac X ::=` settings) *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.
Module SK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.
Module CBr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.CellBridge.

(** a silent footprint run from a full-tree state, then the walk on from its end (BridgeKit.evt_of_msteps_mkR's) *)
Lemma evtF_of_mstepsF_mkR : forall segs RNG (Q : machine_state -> Prop) (R F : bvmap 5 word) (pc pc' : word) (fc : bv 32)
    (m m' ro : word -> option byte) (R' : bvmap 5 word),
  RF.rfull R ->
  mstepsF segs RNG (@OP.mkst (OP.mkFP F fc) R pc m ro) (@OP.mkst (OP.mkFP F fc) R' pc' m' ro) ->
  (forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
     R' = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ->
     evtF segs RNG Q
       (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F pc' fc None m' ro)) ->
  evtF segs RNG Q (MS R F pc fc None m ro).
Proof.
  intros segs RNG Q R F pc pc' fc m m' ro R' HR HS HQ.
  rewrite !BK.mkst_MS in HS.
  pose proof (RF.msteps_rfull segs _ _ (mstepsF_msteps segs RNG _ _ HS) HR) as HR'. cbn [ms_regs MS] in HR'.
  destruct HR' as (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20
                   & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & E).
  destruct (HQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E) as (ms2 & H2 & HQ2).
  exists ms2. split; [| exact HQ2]. eapply mstepsF_trans; [exact HS|]. rewrite E. exact H2.
Qed.

(** kit cells: one cell then the rest, and the same cells at an equal address *)
Lemma rw_cons : forall (m : mem) A c cs,
  rw_cells psegs m A [c] -> rw_cells psegs m (A + Z.of_nat (csize c)) cs -> rw_cells psegs m A (c :: cs).
Proof.
  intros m A c cs H1 H2. apply (proj2 (SK.rw_cells_app psegs m A [c] cs)). cbn [cells_size]. rewrite Nat.add_0_r.
  split; assumption.
Qed.
Lemma rw_at_eq : forall (m : mem) A B cs, A = B -> rw_cells psegs m A cs -> rw_cells psegs m B cs.
Proof. intros m A B cs E H. subst B. exact H. Qed.
Lemma rw_split1 : forall (m : mem) A c cs,
  rw_cells psegs m A (c :: cs) -> rw_cells psegs m A [c] /\ rw_cells psegs m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. apply (proj1 (SK.rw_cells_app psegs m A [c] cs)) in H. cbn [cells_size] in H.
  rewrite Nat.add_0_r in H. exact H.
Qed.

(** mapped bytes are writable *)
Lemma wr_at_of_mapped : forall (m : mem) a n, MemRel.mapped m a n -> 0 <= a -> a + n <= 2 ^ 64 ->
  Mem.wr_at psegs m a n.
Proof.
  intros m a n H H0 H1. split; [exact H0|]. split; [exact H1|]. intros i Hi.
  assert (Hm : m (Mem.wa (a + i)) <> None) by (apply H; rewrite Mem.wa_unsigned by lia; lia).
  unfold wview. destruct (m (Mem.wa (a + i))); [discriminate | contradiction].
Qed.

(** an E1 cell on mapped bytes is a kit cell *)
Lemma rw_of_cell8 : forall (m : mem) a v, MemRel.cell Segs6a.s6a_segs m a 8 v -> MemRel.mapped m a 8 -> 0 <= a ->
  a + 8 <= 2 ^ 64 -> rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v H M H0 H1. split; [exact (CBr.cell_ro_cells_C8 psegs m a v H H0 H1)|].
  cbn [cells_size csize]. apply wr_at_of_mapped; [exact M | lia | lia].
Qed.
Lemma rw_of_cell4 : forall (m : mem) a v, MemRel.cell Segs6a.s6a_segs m a 4 v -> MemRel.mapped m a 4 -> 0 <= a ->
  a + 4 <= 2 ^ 64 -> rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v H M H0 H1. split; [exact (CBr.cell_ro_cells_C4 psegs m a v H H0 H1)|].
  cbn [cells_size csize]. apply wr_at_of_mapped; [exact M | lia | lia].
Qed.

Lemma mapped_sub' : forall (m : mem) a n a' n', MemRel.mapped m a n -> a <= a' -> a' + n' <= a + n ->
  MemRel.mapped m a' n'.
Proof. intros m a n a' n' H H1 H2 x Hx. apply H. lia. Qed.

Lemma shadow_of_div : forall x, 0 <= x -> shadow_of x = x / 2 ^ 3 + 2147450880.
Proof. intros x Hx. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
