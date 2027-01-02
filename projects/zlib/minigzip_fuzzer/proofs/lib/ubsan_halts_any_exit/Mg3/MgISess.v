(** * Mg3.MgISess — an S5 inflate session as gzio's read side drives it (       , minigzip S3, 2026-11-03)

    The read side's analogue of Mg3.MgS5Sess: gz_decomp calls inflate on what is pending in [in] ([u], left by the
    last call) followed by the bytes gz_avail read since ([extra]), with [ao] bytes of room; the window's malloc answers
    [alloc] ([MgIStep.i_step]).  [i_run i u ops]: the last state, the unread input, the codes, and the output, in order.
    [i_fed ops]: the bytes fed.  The decode bridge R2 is stated over [i_run]: on a stream RT's [zr_inflate _ 31]
    decodes, the codes are not errors (except Z_MEM_ERROR at a NULL window), the output is a prefix of the decoded
    bytes, and all of it once the stream ends. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgIStep.
Import ListNotations.
Open Scope Z_scope.

Record iop : Type := mkIOp { iop_extra : list Z; iop_ao : Z; iop_alloc : option (gptr * list Z) }.

(** The calls [ops] from [i] with [u] unread: the last state, the unread input, the codes, the output. *)
Fixpoint i_run (i : istate gptr) (u : list Z) (ops : list iop) : istate gptr * list Z * list Z * list Z :=
  match ops with
  | [] => (i, u, [], [])
  | o :: ops' =>
      let inb := u ++ iop_extra o in
      let '(i1, used, outb, rc, _) := i_step i inb (iop_ao o) (iop_alloc o) in
      let '(i2, u2, codes, out) := i_run i1 (skipn (Z.to_nat used) inb) ops' in
      (i2, u2, rc :: codes, outb ++ out)
  end.

Definition i_fed (ops : list iop) : list Z := concat (map iop_extra ops).

Lemma i_run_snoc : forall ops i u o,
  i_run i u (ops ++ [o]) =
  let '(i1, u1, codes, out) := i_run i u ops in
  let '(i2, used, outb, rc, _) := i_step i1 (u1 ++ iop_extra o) (iop_ao o) (iop_alloc o) in
  (i2, skipn (Z.to_nat used) (u1 ++ iop_extra o), codes ++ [rc], out ++ outb).
Proof.
  induction ops as [|o0 ops IH]; intros i u o.
  - cbn [app i_run]. destruct (i_step i (u ++ iop_extra o) (iop_ao o) (iop_alloc o)) as [[[[i2 used] outb] rc] m].
    cbn. rewrite !app_nil_r. reflexivity.
  - cbn [app i_run]. destruct (i_step i (u ++ iop_extra o0) (iop_ao o0) (iop_alloc o0)) as [[[[i1 used] outb] rc] m].
    rewrite IH. destruct (i_run i1 (skipn (Z.to_nat used) (u ++ iop_extra o0)) ops) as [[[i3 u3] codes] out].
    destruct (i_step i3 (u3 ++ iop_extra o) (iop_ao o) (iop_alloc o)) as [[[[i4 used4] outb4] rc4] m4].
    cbn. rewrite app_assoc. reflexivity.
Qed.

Lemma i_fed_snoc : forall ops o, i_fed (ops ++ [o]) = i_fed ops ++ iop_extra o.
Proof. intros ops o. unfold i_fed. rewrite map_app, concat_app. cbn. rewrite app_nil_r. reflexivity. Qed.
