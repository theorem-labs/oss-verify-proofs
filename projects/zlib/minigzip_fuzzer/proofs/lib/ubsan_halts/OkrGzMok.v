(** * OkrGzMok — the exit fact ([OkrExitsIn.mok]) for the gz reference model (Gz/GzRead, Gz/GzWrite, Gz/GzLib,
      Gz/GzClose), over any operation record whose operations have it

    The model is written over an operation record [ops : gz_ops (M GSt) gptr DS IS].  When the record's bind,
    return and unreachable behave as [Spec.Monad]'s ([HB], [HR], [HU]) and each of its monadic operations has the
    exit fact with no postcondition, so does every reading and writing loop, and [gzopen], [gzread], [gzwrite] and
    [gzclose]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts Require Import OkrExitsIn.
Import ListNotations.
Import ITree.Exc.

(** The head constant of an application. *)
Ltac okr_head t := lazymatch t with ?f _ => okr_head f | _ => t end.

(** The projections of the operation record. *)
Ltac okr_is_proj h :=
  first [ constr_eq h (@gbind) | constr_eq h (@gret) | constr_eq h (@gunr) | constr_eq h (@gmalloc)
        | constr_eq h (@gfree) | constr_eq h (@gfresh) | constr_eq h (@gsys_write) | constr_eq h (@gsys_read)
        | constr_eq h (@gsys_lseek) | constr_eq h (@gsys_close) | constr_eq h (@gsys_open)
        | constr_eq h (@gsys_fcntl) | constr_eq h (@gd_init2) | constr_eq h (@gd_end) | constr_eq h (@gi_init2)
        | constr_eq h (@gi_inflate) | constr_eq h (@gi_end)
        | constr_eq h (@msys) | constr_eq h (@mbind) | constr_eq h (@mret) | constr_eq h (@munr) | constr_eq h (@mget)
        | constr_eq h (@mput) | constr_eq h (@mupd) | constr_eq h (@mpick) | constr_eq h (@mloop) | constr_eq h (@lift) ].

(** Unfold the head constant of the computation (one [red] step), never a projection of the operation record. *)
Ltac okr_unfold :=
  lazymatch goal with
  | |- mok ?P ?Q ?m =>
      let h := okr_head m in
      is_const h;
      first [ okr_is_proj h; fail 1
            | let m' := eval red in m in progress (change (mok P Q m')) ]
  end.

Section GzMok.
Context {DS IS : Type}.
Variable P : Z -> Prop.
Variable ops : gz_ops (M GSt) gptr DS IS.
Variable gfuel : nat.

Hypothesis HB : forall A B (Q : B -> Prop) (m : M GSt A) (f : A -> M GSt B),
  mok P (fun _ => True) m -> (forall a, mok P Q (f a)) -> mok P Q (gbind ops m f).
Hypothesis HR : forall A (Q : A -> Prop) (a : A), Q a -> mok P Q (gret ops a).
Hypothesis HU : forall A (Q : A -> Prop), mok P Q (@gunr _ _ _ _ ops A).
Hypothesis HMA : forall n, mok P (fun _ => True) (gmalloc ops n).
Hypothesis HFR : forall p, mok P (fun _ => True) (gfree ops p).
Hypothesis HFS : forall p n, mok P (fun _ => True) (gfresh ops p n).
Hypothesis HSW : forall fd bs, mok P (fun _ => True) (gsys_write ops fd bs).
Hypothesis HSR : forall fd n, mok P (fun _ => True) (gsys_read ops fd n).
Hypothesis HSL : forall fd off wh, mok P (fun _ => True) (gsys_lseek ops fd off wh).
Hypothesis HSC : forall fd, mok P (fun _ => True) (gsys_close ops fd).
Hypothesis HSO : forall path fl md, mok P (fun _ => True) (gsys_open ops path fl md).
Hypothesis HSF : forall fd c a, mok P (fun _ => True) (gsys_fcntl ops fd c a).
Hypothesis HDI : forall l s, mok P (fun _ => True) (gd_init2 ops l s).
Hypothesis HDE : forall d, mok P (fun _ => True) (gd_end ops d).
Hypothesis HII : mok P (fun _ => True) (gi_init2 ops).
Hypothesis HIF : forall i inb ao, mok P (fun _ => True) (gi_inflate ops i inb ao).
Hypothesis HIE : forall i, mok P (fun _ => True) (gi_end ops i).

Create HintDb okr_gz.

Local Ltac okr_prim :=
  first [ apply HMA | apply HFR | apply HFS | apply HSW | apply HSR | apply HSL | apply HSC | apply HSO | apply HSF
        | apply HDI | apply HDE | apply HII | apply HIF | apply HIE ].

Local Ltac okr_go :=
  repeat (first [ mok_step
                | apply HB; [ | intros ? ]
                | apply HR; mok_leaf
                | apply HU
                | okr_prim
                | (eapply mok_mono_t; [ solve [ eauto 2 with okr_gz ] | intros; exact I ])
                | solve [ eauto 2 with okr_gz ]
                | (match goal with IH : _ |- mok _ _ _ => solve [ eapply IH ] end)
                | okr_unfold ]).

Lemma ok_gz_load_loop : forall n g len acc, mok P (fun _ => True) (gz_load_loop ops n g len acc).
Proof. induction n as [|n IH]; intros; cbn [gz_load_loop]; okr_go. Qed.
#[local] Hint Resolve ok_gz_load_loop : okr_gz.

Lemma ok_gz_decomp_loop : forall n g user acc had rprev,
  mok P (fun _ => True) (gz_decomp_loop ops gfuel n g user acc had rprev).
Proof. induction n as [|n IH]; intros; cbn [gz_decomp_loop]; okr_go. Qed.
#[local] Hint Resolve ok_gz_decomp_loop : okr_gz.

Lemma ok_gz_fetch_loop : forall n g, mok P (fun _ => True) (gz_fetch_loop ops gfuel n g).
Proof. induction n as [|n IH]; intros; cbn [gz_fetch_loop]; okr_go. Qed.
#[local] Hint Resolve ok_gz_fetch_loop : okr_gz.

Lemma ok_gz_skip_loop : forall n g, mok P (fun _ => True) (gz_skip_loop ops gfuel n g).
Proof. induction n as [|n IH]; intros; cbn [gz_skip_loop]; okr_go. Qed.
#[local] Hint Resolve ok_gz_skip_loop : okr_gz.

Lemma ok_gz_read_loop : forall n g len acc, mok P (fun _ => True) (gz_read_loop ops gfuel n g len acc).
Proof. induction n as [|n IH]; intros; cbn [gz_read_loop]; okr_go. Qed.
#[local] Hint Resolve ok_gz_read_loop : okr_gz.

Lemma ok_gz_wloop : forall n g, mok P (fun _ => True) (gz_wloop ops n g).
Proof. induction n as [|n IH]; intros; cbn [gz_wloop]; okr_go. Qed.
#[local] Hint Resolve ok_gz_wloop : okr_gz.

Lemma ok_gz_direct_loop : forall n g, mok P (fun _ => True) (gz_direct_loop ops n g).
Proof. induction n as [|n IH]; intros; cbn [gz_direct_loop]; okr_go. Qed.
#[local] Hint Resolve ok_gz_direct_loop : okr_gz.

Lemma ok_gz_dloop : forall n g flush prev, mok P (fun _ => True) (gz_dloop ops gfuel n g flush prev).
Proof. induction n as [|n IH]; intros; cbn [gz_dloop]; okr_go. Qed.
#[local] Hint Resolve ok_gz_dloop : okr_gz.

Lemma ok_gz_comp : forall g flush, mok P (fun _ => True) (gz_comp ops gfuel g flush).
Proof. intros; okr_go. Qed.
#[local] Hint Resolve ok_gz_comp : okr_gz.

Lemma ok_gz_zero_loop : forall n g first, mok P (fun _ => True) (gz_zero_loop ops gfuel n g first).
Proof. induction n as [|n IH]; intros; cbn [gz_zero_loop]; okr_go. Qed.
#[local] Hint Resolve ok_gz_zero_loop : okr_gz.

Lemma ok_gz_wbuf_loop : forall n g buf len, mok P (fun _ => True) (gz_wbuf_loop ops gfuel n g buf len).
Proof. induction n as [|n IH]; intros; cbn [gz_wbuf_loop]; okr_go. Qed.
#[local] Hint Resolve ok_gz_wbuf_loop : okr_gz.

Lemma ok_gz_wdir_loop : forall n g len, mok P (fun _ => True) (gz_wdir_loop ops gfuel n g len).
Proof. induction n as [|n IH]; intros; cbn [gz_wdir_loop]; okr_go. Qed.
#[local] Hint Resolve ok_gz_wdir_loop : okr_gz.

Lemma ok_gzopen : forall path mode, mok P (fun _ => True) (gzopen ops path mode).
Proof. intros; okr_go. Qed.

Lemma ok_gzread : forall f len, mok P (fun _ => True) (gzread ops gfuel f len).
Proof. intros; okr_go. Qed.

Lemma ok_gzwrite : forall f buf len, mok P (fun _ => True) (gzwrite ops gfuel f buf len).
Proof. intros; okr_go. Qed.

Lemma ok_gzclose : forall f, mok P (fun _ => True) (gzclose ops gfuel f).
Proof. intros; okr_go. Qed.

End GzMok.
