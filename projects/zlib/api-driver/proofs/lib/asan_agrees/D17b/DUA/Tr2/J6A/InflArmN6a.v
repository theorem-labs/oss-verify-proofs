(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                           + NPA_of_pinvc and the _of_N lifts (each N-form gives its old form back); nothing existing changed *)
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (2 next, 0 index) *)
(*                    DRIVER-WORLD edition (no input pad): NPA is `0 <= ir_next`; NPA_of_NU and the NU-forms left out; ivar_ref -> ivar_16 (7). The N-forms and their lifts are word for word my 1.4 edition's. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflArmN6a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*              (HNE-2 A7, the N-forms, pc-inflate's YES        to the plumbing (a)-(d),           ): the arm
   statements with NPA w at the arm's entry (next past the input's pad, `0 <= ir_next (w_r w)`, and w = wpad w0) as
   their FIRST premise (after the binders), on InflArmT6a's T-form precedent. gzio calls inflate with next_in at its
   buffer's start, so the 4 bytes below it are not the pad (InflCtx6a's input facts cover [I0 + 4, I0 + NI) only). An
   arm reads at next' >= next >= 4; LEN's fast path also takes the plain record w0, which inflate_fast's contract reads
   at I0 + 4 with no pad. The loop (InflLoopTHN6a) keeps spec/zmodel/InflateNoUnder.NU with nu_dispatch and gives each
   arm NPA_of_NU; a fall-through into another arm's code gets NPA by NPA_c.
   - arm_stmtAN / arm_stmtA0N / arm_stmtATN / arm_stmtA0TN / arm_stmtA_HN / arm_stmtA0THN: InflCtx6a's arm_stmtA /
     arm_stmtA0, InflArmT6a's arm_stmtAT / arm_stmtA0T, InflA_G4Sa's arm_stmtA_H and InflLoopTH6a's arm_stmtA0TH with
     the bound;
   - the lifts: every old form gives its N-form (an arm that reads no input keeps its proof), and the N-forms lift
     along the old lifts (A -> AT -> A0T -> A0TH, A0 -> A0T, H -> A0TH). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_G4Sa.
Import ListNotations.
Local Open Scope Z_scope.

(** ** What an arm takes at its entry: next past the pad, and the record is a padded one (its input carries the 4-byte
    pad, so LEN's fast path can call inflate_fast's contract at the plain record with base I0 + 4) *)
Definition NPA (w : iw) : Prop := 0 <= ir_next (w_r w).   (* driver world: no input pad *)

(** a record inside an arm (any state and C locals, the same icall) is padded too: for a fall-through into another
    arm's code (CODELENS -> LEN_), whose statement is then applied at the record reached so far *)
Lemma NPA_c : forall s c r s' r', NPA (mkW s c r) -> 0 <= ir_next r' -> NPA (mkW s' c r').
Proof. intros s c r s' r' _ N0. unfold NPA. cbn [w_r]. exact N0. Qed.

(**                  , driver world: NPA is pinvc's own bound (LRNGq's `0 <= ir_next`) *)
Lemma NPA_of_pinvc : forall NI NO WN TOT0 w, pinvc NI NO WN TOT0 w -> NPA w.
Proof.
  intros NI NO WN TOT0 w P. destruct P as (_ & LR & _). unfold LRNGq in LR. cbv zeta in LR.
  destruct LR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rn & _). exact Rn.
Qed.

(** the bound `0 <= ir_next r` at a call inside an arm, from the context: a hypothesis that is it (up to the record
    projections), or one inside a conjunction of the context (an RGA, a loop invariant that carries RGA, ...) with lia.
    The destructs run in the ltac:() term's own goal, so the caller's context is untouched. *)
Ltac a7nb :=
  cbn [w_r ir_next irset_bits irset_hold irset_next irset_in irset_ret];
  first [ assumption
        | repeat match goal with
                 | H : ?T |- _ =>
                     match type of T with
                     | Prop => lazymatch eval hnf in T with _ /\ _ => destruct H as [? ?] end
                     end
                 end;
          cbn [w_r ir_next irset_bits irset_hold irset_next irset_in irset_ret] in *; lia ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** ** The N-forms *)
Definition arm_stmtAN (m : Z) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

Definition arm_stmtA0N (m : Z) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    ca_hd v = 0 ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

Definition arm_stmtATN (m : Z) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    Ck6aStmt.ck_tabs_shz0 M ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

Definition arm_stmtA0TN (m : Z) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    Ck6aStmt.ck_tabs_shz0 M ->
    ca_hd v = 0 ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

Definition arm_stmtA_HN (m : Z) (HP : icvA -> footprint -> (word -> option byte) -> Prop) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    HP v RNG M ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'
      /\ HP v RNG M'.

Definition arm_stmtA_WN (m : Z) (HP : icvA -> footprint -> (word -> option byte) -> Prop) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    InflA_G4Sa.ENTRYA_W v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    HP v RNG M ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'
      /\ HP v RNG M'.

Definition arm_stmtA0THN (HP : icvA -> footprint -> (word -> option byte) -> Prop) (m : Z) : Prop :=
  forall (v : icvA) (RNG : footprint) (w : iw) (R : bvmap 5 word) (M : word -> option byte),
    NPA w ->
    Ck6aStmt.ck_tabs_shz0 M -> HP v RNG M ->
    ca_hd v = 0 ->
    ictxA v -> IAFP v RNG ->
    is_mode (w_s w) = m ->
    ENTRYA v w R M ->
    pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
    exists R' M' pc',
      mstepsF s6a_segs RNG (mkst R (zw (pca_arm m)) M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ arm_postA v w M (dispatch ivar_16 (ca_flush v) w) R' M' pc'.

(** ** An arm that reads no input keeps its old proof *)
Lemma arm_stmtAN_of : forall m, arm_stmtA m -> arm_stmtAN m.
Proof. intros m H v RNG w R M _. exact (H v RNG w R M). Qed.
Lemma arm_stmtA0N_of : forall m, arm_stmtA0 m -> arm_stmtA0N m.
Proof. intros m H v RNG w R M _. exact (H v RNG w R M). Qed.
Lemma arm_stmtATN_of : forall m, arm_stmtAT m -> arm_stmtATN m.
Proof. intros m H v RNG w R M _. exact (H v RNG w R M). Qed.
Lemma arm_stmtA0TN_of : forall m, arm_stmtA0T m -> arm_stmtA0TN m.
Proof. intros m H v RNG w R M _. exact (H v RNG w R M). Qed.
Lemma arm_stmtA_HN_of : forall m HP, InflA_G4Sa.arm_stmtA_H m HP -> arm_stmtA_HN m HP.
Proof. intros m HP H v RNG w R M _. exact (H v RNG w R M). Qed.
Lemma arm_stmtA_WN_of : forall m HP, InflA_G4Sa.arm_stmtA_W m HP -> arm_stmtA_WN m HP.
Proof. intros m HP H v RNG w R M _. exact (H v RNG w R M). Qed.

(** ** The N-forms along the old lifts *)
Lemma arm_stmtA0N_of_N : forall m, arm_stmtAN m -> arm_stmtA0N m.
Proof. intros m H v RNG w R M N4 _. exact (H v RNG w R M N4). Qed.
Lemma arm_stmtATN_of_N : forall m, arm_stmtAN m -> arm_stmtATN m.
Proof. intros m H v RNG w R M N4 _. exact (H v RNG w R M N4). Qed.
Lemma arm_stmtA0TN_of_A0N : forall m, arm_stmtA0N m -> arm_stmtA0TN m.
Proof. intros m H v RNG w R M N4 _. exact (H v RNG w R M N4). Qed.
Lemma arm_stmtA0TN_of_TN : forall m, arm_stmtATN m -> arm_stmtA0TN m.
Proof. intros m H v RNG w R M N4 TB _. exact (H v RNG w R M N4 TB). Qed.
Lemma arm_stmtA0THN_of_TN : forall HP m, arm_stmtA0TN m -> arm_stmtA0THN HP m.
Proof. intros HP m H v RNG w R M N4 KT _ H0. exact (H v RNG w R M N4 KT H0). Qed.
Lemma arm_stmtA_HN_of_WN : forall m HP, arm_stmtA_WN m HP -> arm_stmtA_HN m HP.
Proof.
  intros m HP H v RNG w R M Np C FP Hm HE Hp HH.
  exact (H v RNG w R M Np C FP Hm (InflA_G4Sa.ENTRYA_W_of v w R M HE) Hp HH).
Qed.
Lemma arm_stmtA0THN_of_HN : forall HP m, arm_stmtA_HN m HP -> arm_stmtA0THN HP m.
Proof.
  intros HP m H v RNG w R M N4 _ HH _ C FP Hm HE Hp.
  destruct (H v RNG w R M N4 C FP Hm HE Hp HH) as (R' & M' & pc' & MS & P & _).
  exists R', M', pc'. split; [exact MS | exact P].
Qed.

(** **                  , driver world: each N-form gives the old form back (NPA_of_pinvc), so a driver edition states
    the lead's statement and keeps my 1.4 proof of the N-form *)
Local Ltac of_n H :=
  intros; match goal with
          | PI : pinvc _ _ _ _ ?w |- _ => apply (H _ _ w _ _ (NPA_of_pinvc _ _ _ _ w PI)); assumption
          end.
Lemma arm_stmtA_of_N : forall m, arm_stmtAN m -> arm_stmtA m.
Proof. intros m H v RNG w R M. of_n H. Qed.
Lemma arm_stmtA0_of_N : forall m, arm_stmtA0N m -> arm_stmtA0 m.
Proof. intros m H v RNG w R M. of_n H. Qed.
Lemma arm_stmtAT_of_N : forall m, arm_stmtATN m -> arm_stmtAT m.
Proof. intros m H v RNG w R M. of_n H. Qed.
Lemma arm_stmtA0T_of_N : forall m, arm_stmtA0TN m -> arm_stmtA0T m.
Proof. intros m H v RNG w R M. of_n H. Qed.
Lemma arm_stmtA_H_of_N : forall m HP, arm_stmtA_HN m HP -> InflA_G4Sa.arm_stmtA_H m HP.
Proof. intros m HP H v RNG w R M. of_n H. Qed.
Lemma arm_stmtA_W_of_N : forall m HP, arm_stmtA_WN m HP -> InflA_G4Sa.arm_stmtA_W m HP.
Proof. intros m HP H v RNG w R M. of_n H. Qed.

End FXG.
