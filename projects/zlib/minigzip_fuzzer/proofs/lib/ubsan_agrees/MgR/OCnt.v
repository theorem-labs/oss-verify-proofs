(** * MgR.OCnt — the opens along a program tree, counted (       , minigzip H_ROOM by Route C, piece C1, 2026-11-03)

    [ocnt t k]: every branch of [t] passes at most [k] open nodes ([NOpen] / [NOpenF], the nodes MgEq's [open_room]
    constrains).  It looks at the tree only: every response of every node and every choice of every [Pick] counts, so
    it needs no model.  [ocntM m k] is the same for every start state of a program in Spec.Monad's [M].
    - itree level: [ocnt_mono], [ocnt_bind] (counts add), [ocnt_ebind];
    - [M] level: [ocntM_ret] / [_unr] / [_get] / [_put] / [_upd] / [_pick] (no node), [ocntM_bind] (counts add),
      [ocntM_sys] (a node that is not an open), [ocntM_sys_open] (an open costs one), [ocntM_loop] (a body with no
      open gives a loop with no open);
    - the gz layer (Gz.GzOps / GzLib / GzRead / GzWrite / GzClose, generic over the record): [GOK ops] says the
      record's monad is [M]'s up to counting and its primitives open nothing, except [gsys_open], which opens once.
      Under it, every gz call minigzip makes opens nothing, except gzopen, which opens once ([oc_gzopen]).
    No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzWrite GzClose.
Import ListNotations.
Import ITree.Exc.

(** The nodes [open_room] constrains. *)
Definition is_openb (n : node) : bool := match n with NOpen _ | NOpenF _ _ => true | _ => false end.

Fixpoint ocnt {R} (t : itree node R) (k : nat) : Prop :=
  match t with
  | Ret _ => True
  | Vis n f =>
      if is_openb n then match k with O => False | S k' => forall rsp, ocnt (f rsp) k' end
      else forall rsp, ocnt (f rsp) k
  | Pick f => forall bs, ocnt (f bs) k
  end.

Lemma ocnt_mono : forall {R} (t : itree node R) k k', ocnt t k -> (k <= k')%nat -> ocnt t k'.
Proof.
  intros R t. induction t as [r|n f IH|f IH]; intros k k' H Hle; cbn [ocnt] in *.
  - exact I.
  - destruct (is_openb n).
    + destruct k as [|k]; [contradiction|]. destruct k' as [|k']; [lia|].
      intros rsp. apply (IH rsp k k'); [exact (H rsp)| lia].
    + intros rsp. exact (IH rsp k k' (H rsp) Hle).
  - intros bs. exact (IH bs k k' (H bs) Hle).
Qed.

Lemma ocnt_bind : forall {A B} (t : itree node A) (f : A -> itree node B) a b,
  ocnt t a -> (forall r, ocnt (f r) b) -> ocnt (ITree.bind node t f) (a + b).
Proof.
  intros A B t. induction t as [r|n k IH|k IH]; intros f a b H Hf; cbn [ITree.bind ocnt] in *.
  - apply (ocnt_mono _ b); [exact (Hf r)| lia].
  - destruct (is_openb n).
    + destruct a as [|a]; [contradiction|]. cbn [Nat.add]. intros rsp. exact (IH rsp f a b (H rsp) Hf).
    + intros rsp. exact (IH rsp f a b (H rsp) Hf).
  - intros bs. exact (IH bs f a b (H bs) Hf).
Qed.

Lemma ocnt_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) a b,
  ocnt t a -> (forall x, ocnt (f x) b) -> ocnt (ebind t f) (a + b).
Proof.
  intros A B t f a b H Hf. unfold ebind. apply ocnt_bind; [exact H|].
  intros [|x]; [exact I| exact (Hf x)].
Qed.

(* ------------------------------------------------------------------------- *)
(* Programs in M                                                             *)
(* ------------------------------------------------------------------------- *)

Section OM.
Context {St : Type}.

Definition ocntM {A} (m : @M St A) (k : nat) : Prop := forall s, ocnt (m s) k.

Lemma ocntM_mono {A} (m : @M St A) k k' : ocntM m k -> (k <= k')%nat -> ocntM m k'.
Proof. intros H Hle s. exact (ocnt_mono _ k k' (H s) Hle). Qed.

Lemma ocntM_ret {A} (a : A) k : ocntM (@mret St A a) k.
Proof. intros s. exact I. Qed.

Lemma ocntM_unr {A} k : ocntM (@munr St A) k.
Proof. intros s. exact I. Qed.

Lemma ocntM_get k : ocntM (@mget St) k.
Proof. intros s. exact I. Qed.

Lemma ocntM_put s0 k : ocntM (@mput St s0) k.
Proof. intros s. exact I. Qed.

Lemma ocntM_upd f k : ocntM (@mupd St f) k.
Proof. intros s. exact I. Qed.

Lemma ocntM_pick n k : ocntM (@mpick St n) k.
Proof. intros s bs. exact I. Qed.

Lemma ocntM_bind {A B} (m : @M St A) (f : A -> @M St B) a b :
  ocntM m a -> (forall x, ocntM (f x) b) -> ocntM (mbind m f) (a + b).
Proof. intros H Hf s. unfold mbind. apply ocnt_ebind; [exact (H s)|]. intros [x s']. exact (Hf x s'). Qed.

Lemma ocntM_bind00 {A B} (m : @M St A) (f : A -> @M St B) :
  ocntM m 0 -> (forall x, ocntM (f x) 0) -> ocntM (mbind m f) 0.
Proof. exact (ocntM_bind m f 0 0). Qed.

Lemma ocntM_bind0k {A B} (m : @M St A) (f : A -> @M St B) k :
  ocntM m 0 -> (forall x, ocntM (f x) k) -> ocntM (mbind m f) k.
Proof. exact (ocntM_bind m f 0 k). Qed.

Lemma ocntM_bindk0 {A B} (m : @M St A) (f : A -> @M St B) k :
  ocntM m k -> (forall x, ocntM (f x) 0) -> ocntM (mbind m f) k.
Proof. intros H1 H2. rewrite <- (Nat.add_0_r k). exact (ocntM_bind m f k 0 H1 H2). Qed.

Lemma ocntM_sys {A} (n : node) (dec : resp -> option A) k :
  is_openb n = false -> ocntM (@msys St A n dec) k.
Proof.
  intros Hn s. unfold msys, enode. cbn [ocnt]. rewrite Hn. intros rsp. destruct (dec rsp); exact I.
Qed.

Lemma ocntM_sys_open {A} (n : node) (dec : resp -> option A) k : ocntM (@msys St A n dec) (S k).
Proof.
  intros s. unfold msys, enode. cbn [ocnt]. destruct (is_openb n); intros rsp; destruct (dec rsp); exact I.
Qed.

Lemma ocntM_loop {X R} (body : X -> @M St (X + R)) :
  (forall x, ocntM (body x) 0) -> forall fuel x, ocntM (mloop fuel body x) 0.
Proof.
  intros Hb fuel. induction fuel as [|f IH]; intros x; cbn [mloop].
  - apply ocntM_unr.
  - apply ocntM_bind00; [apply Hb|]. intros [x'|r]; [apply IH| apply ocntM_ret].
Qed.

End OM.

(** One step of the walk over a program in [M] with no open: [mbind] splits, the primitives close, a branch splits. *)
Ltac ocM_step :=
  match goal with
  | |- forall _, _ => intro
  | |- ocntM ?m (S _) => apply (ocntM_mono m 0); [| lia]
  | |- ocntM (mbind _ _) 0 => apply ocntM_bind00
  | |- ocntM (mret _) _ => apply ocntM_ret
  | |- ocntM munr _ => apply ocntM_unr
  | |- ocntM mget _ => apply ocntM_get
  | |- ocntM (mput _) _ => apply ocntM_put
  | |- ocntM (mupd _) _ => apply ocntM_upd
  | |- ocntM (mpick _) _ => apply ocntM_pick
  | |- ocntM (msys (match ?e with _ => _ end) _) _ => destruct e
  | |- ocntM (msys _ _) _ => apply ocntM_sys; reflexivity
  | |- ocntM (mloop _ _ _) 0 => apply ocntM_loop
  | |- ocntM (mwhen _ _) _ => unfold mwhen
  | |- ocntM (massert _) _ => unfold massert
  | |- ocntM (if ?b then _ else _) _ => destruct b
  | |- ocntM (match ?e with _ => _ end) _ => destruct e
  | |- ocntM ((fun _ => _) _) _ => cbv beta
  | |- ocntM (let _ := _ in _) _ => cbv zeta
  | |- _ => progress unfold in_read   (* 1.4: a read of the pending input, a gfresh pick when the source is short *)
  | |- _ => solve [eauto with ocnt]
  end.
Ltac ocM := repeat ocM_step.

(* ------------------------------------------------------------------------- *)
(* The gz layer                                                              *)
(* ------------------------------------------------------------------------- *)

(** A gz record whose monad is [M]'s up to counting, whose primitives open nothing, and whose [gsys_open] opens
    once. *)
Record GOK {St ptr DS IS : Type} (ops : gz_ops (@M St) ptr DS IS) : Prop := mkGOK {
  gok_ret : forall A (a : A) k, ocntM (gret ops a) k;
  gok_bind : forall A B (m : @M St A) (f : A -> @M St B) a b,
    ocntM m a -> (forall x, ocntM (f x) b) -> ocntM (gbind ops m f) (a + b);
  gok_unr : forall A k, ocntM (@gunr _ _ _ _ ops A) k;
  gok_malloc : forall n, ocntM (gmalloc ops n) 0;
  gok_free : forall o, ocntM (gfree ops o) 0;
  gok_fresh : forall p n, ocntM (gfresh ops p n) 0;
  gok_write : forall fd bs, ocntM (gsys_write ops fd bs) 0;
  gok_read : forall fd n, ocntM (gsys_read ops fd n) 0;
  gok_lseek : forall fd o w, ocntM (gsys_lseek ops fd o w) 0;
  gok_close : forall fd, ocntM (gsys_close ops fd) 0;
  gok_open : forall p fl md, ocntM (gsys_open ops p fl md) 1;
  gok_fcntl : forall fd c a, ocntM (gsys_fcntl ops fd c a) 0;
  gok_dinit : forall l s, ocntM (gd_init2 ops l s) 0;
  gok_dend : forall d, ocntM (gd_end ops d) 0;
  gok_iinit : ocntM (gi_init2 ops) 0;
  gok_infl : forall i b a, ocntM (gi_inflate ops i b a) 0;
  gok_iend : forall i, ocntM (gi_end ops i) 0
}.

Create HintDb ocnt.

Section GzOC.
Context {St ptr DS IS : Type}.
Variable ops : gz_ops (@M St) ptr DS IS.
Hypothesis HG : GOK ops.
Variable gfuel : nat.
Local Notation G := (gzst ptr DS IS).

Local Lemma gb00 {A B} (m : @M St A) (f : A -> @M St B) :
  ocntM m 0 -> (forall x, ocntM (f x) 0) -> ocntM (gbind ops m f) 0.
Proof. exact (gok_bind ops HG A B m f 0 0). Qed.

Local Lemma gb0k {A B} (m : @M St A) (f : A -> @M St B) k :
  ocntM m 0 -> (forall x, ocntM (f x) k) -> ocntM (gbind ops m f) k.
Proof. exact (gok_bind ops HG A B m f 0 k). Qed.

Local Lemma gbk0 {A B} (m : @M St A) (f : A -> @M St B) k :
  ocntM m k -> (forall x, ocntM (f x) 0) -> ocntM (gbind ops m f) k.
Proof. intros H1 H2. rewrite <- (Nat.add_0_r k). exact (gok_bind ops HG A B m f k 0 H1 H2). Qed.

Local Ltac oc_step :=
  match goal with
  | |- forall _, _ => intro
  | |- ocntM (@gbind _ _ _ _ ops _ _ _ _) 0 => apply gb00
  | |- ocntM (@gret _ _ _ _ ops _ _) _ => apply (gok_ret ops HG)
  | |- ocntM (@gunr _ _ _ _ ops _) _ => apply (gok_unr ops HG)
  | |- ocntM (gmalloc ops _) 0 => apply (gok_malloc ops HG)
  | |- ocntM (gfree ops _) 0 => apply (gok_free ops HG)
  | |- ocntM (gfresh ops _ _) 0 => apply (gok_fresh ops HG)
  | |- ocntM (gsys_write ops _ _) 0 => apply (gok_write ops HG)
  | |- ocntM (gsys_read ops _ _) 0 => apply (gok_read ops HG)
  | |- ocntM (gsys_lseek ops _ _ _) 0 => apply (gok_lseek ops HG)
  | |- ocntM (gsys_close ops _) 0 => apply (gok_close ops HG)
  | |- ocntM (gsys_fcntl ops _ _ _) 0 => apply (gok_fcntl ops HG)
  | |- ocntM (gd_init2 ops _ _) 0 => apply (gok_dinit ops HG)
  | |- ocntM (gd_end ops _) 0 => apply (gok_dend ops HG)
  | |- ocntM (gi_init2 ops) 0 => apply (gok_iinit ops HG)
  | |- ocntM (gi_inflate ops _ _ _) 0 => apply (gok_infl ops HG)
  | |- ocntM (gi_end ops _) 0 => apply (gok_iend ops HG)
  | |- ocntM (if ?b then _ else _) _ => destruct b
  | |- ocntM (match ?e with _ => _ end) _ => destruct e
  | |- ocntM ((fun _ => _) _) _ => cbv beta
  | |- ocntM (let _ := _ in _) _ => cbv zeta
  | |- _ => progress unfold in_read   (* 1.4: a read of the pending input, a gfresh pick when the source is short *)
  | |- _ => solve [eauto with ocnt]
  end.
Local Ltac oc := repeat oc_step.

(** The walk at a budget of one open: a bind gives it to its first half when the second has none, else to the second. *)
Local Ltac oc1_step :=
  match goal with
  | |- forall _, _ => intro
  | |- ocntM (@gbind _ _ _ _ ops _ _ _ _) 1 =>
      first [ apply gb0k; [solve [oc] |] | apply gbk0; [| intro; solve [oc]] ]
  | |- ocntM (gsys_open ops _ _ _) 1 => apply (gok_open ops HG)
  | |- ocntM (@gret _ _ _ _ ops _ _) _ => apply (gok_ret ops HG)
  | |- ocntM (@gunr _ _ _ _ ops _) _ => apply (gok_unr ops HG)
  | |- ocntM ?m 1 => apply (ocntM_mono m 0); [solve [oc]| lia]
  | |- ocntM (if ?b then _ else _) _ => destruct b
  | |- ocntM (match ?e with _ => _ end) _ => destruct e
  | |- ocntM ((fun _ => _) _) _ => cbv beta
  | |- ocntM (let _ := _ in _) _ => cbv zeta
  | |- _ => progress unfold in_read   (* 1.4: a read of the pending input, a gfresh pick when the source is short *)
  | |- _ => solve [eauto with ocnt]
  end.
Local Ltac oc1 := repeat oc1_step.

(** musl's wrappers. *)
Lemma oc_c_write : forall fd bs, ocntM (c_write ops fd bs) 0.
Proof. intros. unfold c_write. oc. Qed.
#[local] Hint Resolve oc_c_write : ocnt.

Lemma oc_c_read : forall fd n, ocntM (c_read ops fd n) 0.
Proof. intros. unfold c_read. oc. Qed.
#[local] Hint Resolve oc_c_read : ocnt.

Lemma oc_c_close : forall fd, ocntM (c_close ops fd) 0.
Proof. intros. unfold c_close. oc. Qed.
#[local] Hint Resolve oc_c_close : ocnt.

Lemma oc_c_lseek : forall fd o w, ocntM (c_lseek ops fd o w) 0.
Proof. intros. unfold c_lseek. oc. Qed.
#[local] Hint Resolve oc_c_lseek : ocnt.

Lemma oc_c_open : forall p fl md, ocntM (c_open ops p fl md) 1.
Proof. intros. unfold c_open. oc1. Qed.
#[local] Hint Resolve oc_c_open : ocnt.

(** gzlib.c *)
Lemma oc_gz_error : forall g e m, ocntM (gz_error ops g e m) 0.
Proof. intros. unfold gz_error. oc. Qed.
#[local] Hint Resolve oc_gz_error : ocnt.

Lemma oc_gz_reset : forall g, ocntM (gz_reset ops g) 0.
Proof. intros. unfold gz_reset. oc. Qed.
#[local] Hint Resolve oc_gz_reset : ocnt.

Lemma oc_gz_open : forall p fd m, ocntM (gz_open ops p fd m) 1.
Proof. intros. unfold gz_open. oc1. Qed.
#[local] Hint Resolve oc_gz_open : ocnt.

Lemma oc_gzopen : forall p m, ocntM (gzopen ops p m) 1.
Proof. intros. unfold gzopen. apply oc_gz_open. Qed.

(** gzwrite.c *)
Lemma oc_gz_init : forall g, ocntM (gz_init ops g) 0.
Proof. intros. unfold gz_init. oc. Qed.
#[local] Hint Resolve oc_gz_init : ocnt.

Lemma oc_gz_wloop : forall n g, ocntM (gz_wloop ops n g) 0.
Proof. induction n as [|n IH]; intros; cbn [gz_wloop]; oc. Qed.
#[local] Hint Resolve oc_gz_wloop : ocnt.

Lemma oc_gz_direct_loop : forall n g, ocntM (gz_direct_loop ops n g) 0.
Proof. induction n as [|n IH]; intros; cbn [gz_direct_loop]; oc. Qed.
#[local] Hint Resolve oc_gz_direct_loop : ocnt.

Lemma oc_gz_dloop : forall n g fl pr, ocntM (gz_dloop ops gfuel n g fl pr) 0.
Proof. induction n as [|n IH]; intros; cbn [gz_dloop]; oc. Qed.
#[local] Hint Resolve oc_gz_dloop : ocnt.

Lemma oc_gz_comp : forall g fl, ocntM (gz_comp ops gfuel g fl) 0.
Proof. intros. unfold gz_comp. oc. Qed.
#[local] Hint Resolve oc_gz_comp : ocnt.

Lemma oc_gz_zero_loop : forall n g fst, ocntM (gz_zero_loop ops gfuel n g fst) 0.   (* 1.4: the pending skip is the handle's *)
Proof. induction n as [|n IH]; intros; cbn [gz_zero_loop]; oc. Qed.
#[local] Hint Resolve oc_gz_zero_loop : ocnt.

Lemma oc_gz_zero : forall g, ocntM (gz_zero ops gfuel g) 0.
Proof. intros. unfold gz_zero. oc. Qed.
#[local] Hint Resolve oc_gz_zero : ocnt.

Lemma oc_gz_seek_pending : forall g, ocntM (gz_seek_pending ops gfuel g) 0.
Proof. intros. unfold gz_seek_pending. oc. Qed.
#[local] Hint Resolve oc_gz_seek_pending : ocnt.

Lemma oc_gz_wbuf_loop : forall n g buf len, ocntM (gz_wbuf_loop ops gfuel n g buf len) 0.
Proof. induction n as [|n IH]; intros; cbn [gz_wbuf_loop]; oc. Qed.
#[local] Hint Resolve oc_gz_wbuf_loop : ocnt.

Lemma oc_gz_wdir_loop : forall n g len, ocntM (gz_wdir_loop ops gfuel n g len) 0.
Proof. induction n as [|n IH]; intros; cbn [gz_wdir_loop]; oc. Qed.
#[local] Hint Resolve oc_gz_wdir_loop : ocnt.

Lemma oc_gz_write : forall g buf len, ocntM (gz_write ops gfuel g buf len) 0.
Proof. intros. unfold gz_write. oc. Qed.
#[local] Hint Resolve oc_gz_write : ocnt.

Lemma oc_gzwrite : forall f buf len, ocntM (gzwrite ops gfuel f buf len) 0.
Proof. intros. unfold gzwrite. oc. Qed.

Lemma oc_gzclose_w : forall f, ocntM (gzclose_w ops gfuel f) 0.
Proof. intros. unfold gzclose_w. oc. Qed.
#[local] Hint Resolve oc_gzclose_w : ocnt.

(** gzread.c *)
Lemma oc_gz_load_loop : forall n g len acc, ocntM (gz_load_loop ops n g len acc) 0.
Proof. induction n as [|n IH]; intros; cbn [gz_load_loop]; oc. Qed.
#[local] Hint Resolve oc_gz_load_loop : ocnt.

Lemma oc_gz_load : forall g len, ocntM (gz_load ops gfuel g len) 0.
Proof. intros. unfold gz_load. apply oc_gz_load_loop. Qed.
#[local] Hint Resolve oc_gz_load : ocnt.

Lemma oc_gz_avail : forall g, ocntM (gz_avail ops gfuel g) 0.
Proof. intros. unfold gz_avail. oc. Qed.
#[local] Hint Resolve oc_gz_avail : ocnt.

Lemma oc_gz_look : forall g, ocntM (gz_look ops gfuel g) 0.
Proof. intros. unfold gz_look. oc. Qed.
#[local] Hint Resolve oc_gz_look : ocnt.

Lemma oc_gz_decomp_loop : forall n g user acc had rp, ocntM (gz_decomp_loop ops gfuel n g user acc had rp) 0.
Proof. induction n as [|n IH]; intros; cbn [gz_decomp_loop]; oc. Qed.
#[local] Hint Resolve oc_gz_decomp_loop : ocnt.

Lemma oc_gz_decomp : forall g user, ocntM (gz_decomp ops gfuel g user) 0.
Proof. intros. unfold gz_decomp. oc. Qed.
#[local] Hint Resolve oc_gz_decomp : ocnt.

Lemma oc_gz_fetch_loop : forall n g, ocntM (gz_fetch_loop ops gfuel n g) 0.
Proof. induction n as [|n IH]; intros; cbn [gz_fetch_loop]; oc. Qed.
#[local] Hint Resolve oc_gz_fetch_loop : ocnt.

Lemma oc_gz_fetch : forall g, ocntM (gz_fetch ops gfuel g) 0.
Proof. intros. unfold gz_fetch. oc. Qed.   (* 1.4: gz_fetch tests err / again first *)
#[local] Hint Resolve oc_gz_fetch : ocnt.

Lemma oc_gz_skip_loop : forall n g, ocntM (gz_skip_loop ops gfuel n g) 0.
Proof. induction n as [|n IH]; intros; cbn [gz_skip_loop]; oc. Qed.
#[local] Hint Resolve oc_gz_skip_loop : ocnt.

Lemma oc_gz_skip_pending : forall g, ocntM (gz_skip_pending ops gfuel g) 0.
Proof. intros. unfold gz_skip_pending, gz_skip. oc. Qed.
#[local] Hint Resolve oc_gz_skip_pending : ocnt.

Lemma oc_gz_read_loop : forall n g len acc, ocntM (gz_read_loop ops gfuel n g len acc) 0.
Proof. induction n as [|n IH]; intros; cbn [gz_read_loop]; oc. Qed.
#[local] Hint Resolve oc_gz_read_loop : ocnt.

Lemma oc_gz_read : forall g len, ocntM (gz_read ops gfuel g len) 0.
Proof. intros. unfold gz_read. oc. Qed.
#[local] Hint Resolve oc_gz_read : ocnt.

Lemma oc_gzread : forall f len, ocntM (gzread ops gfuel f len) 0.
Proof. intros. unfold gzread, read_unstall. oc. Qed.   (* 1.4: gzread clears a stall first *)

Lemma oc_gzclose_r : forall f, ocntM (gzclose_r ops f) 0.
Proof. intros. unfold gzclose_r. oc. Qed.
#[local] Hint Resolve oc_gzclose_r : ocnt.

(** gzclose.c *)
Lemma oc_gzclose : forall f, ocntM (gzclose ops gfuel f) 0.
Proof. intros. unfold gzclose. oc. Qed.

End GzOC.

#[export] Hint Resolve oc_gzwrite oc_gzread oc_gzclose oc_gzclose_w oc_gzclose_r oc_gz_error : ocnt.
#[export] Hint Resolve gok_malloc gok_free gok_fresh : ocnt.

(** A bind whose halves fit a budget. *)
Lemma ocntM_bind_le {St A B} (m : @M St A) (f : A -> @M St B) a b k :
  ocntM m a -> (forall x, ocntM (f x) b) -> (a + b <= k)%nat -> ocntM (mbind m f) k.
Proof. intros H1 H2 Hk. apply (ocntM_mono _ (a + b)); [exact (ocntM_bind m f a b H1 H2)| exact Hk]. Qed.
