(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I4bRun — inflate sessions with a flush per call (pc-inflate,           ;        I4b, step 2)

    [zstep iv i inb ao a fl] is R2/ZRun's [zi_step] (iv = ivar_ref) and R2/ZS2e's [zs_step] (iv = ivar_slow) with
    the call's flush [fl] in place of Z_NO_FLUSH; [zrun] runs a list of [ziopF] (Z1's op with a flush), as the
    harness's [irun] does.  At Z_NO_FLUSH they are the old ones ([zstep_nf]); at Z_SYNC_FLUSH the whole call is the
    no-flush call ([inflate_p_sync] / [inflate_den_sync] / [zstep_sync]), since neither a trip nor the leave reads
    SYNC. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2e.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bFlush.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section RunF.
Context {ptr : Type}.

Record ziopF : Type := mkZIOpF { zf_extra : list Z; zf_ao : Z; zf_alloc : option (ptr * list Z); zf_fl : Z }.

Definition zstep (iv : ivariant) (i : istate ptr) (inb : list Z) (ao : Z) (a : option (ptr * list Z)) (fl : Z)
    : istate ptr * Z * list Z * Z * option (list Z) :=
  if negb (izc_ok inb ao) then (i, 0, [], Z_STREAM_ERROR, None) else
  let zc := izc i inb ao in
  let r0 := inflate_p iv None (ii_x i) zc fl in
  match ii_w i with
  | Some _ => ifin i (ii_w i) (fst r0)
  | None =>
      match snd r0 with
      | Some n =>
          match a with
          | Some (pw, jw) => ifin i (Some pw) (fst (inflate_p iv (Some (IB_WINDOW, jorc jw)) (ii_x i) zc fl))
          | None => ifin i None (inflate_den iv (ii_x i) zc fl)
          end
      | None => ifin i None (fst r0)
      end
  end.

Fixpoint zrun (iv : ivariant) (i : istate ptr) (u : list Z) (ops : list ziopF)
    : istate ptr * list Z * list Z * list Z :=
  match ops with
  | [] => (i, u, [], [])
  | o :: ops' =>
      let inb := u ++ zf_extra o in
      let '(i1, used, outb, rc, _) := zstep iv i inb (zf_ao o) (zf_alloc o) (zf_fl o) in
      let '(i2, u2, codes, out) := zrun iv i1 (skipn (Z.to_nat used) inb) ops' in
      (i2, u2, rc :: codes, outb ++ out)
  end.

Definition zfed (ops : list ziopF) : list Z := concat (map zf_extra ops).

Lemma zstep_nf_ref : forall i inb ao a, zstep ivar_ref i inb ao a Z_NO_FLUSH = zi_step i inb ao a.
Proof. reflexivity. Qed.

Lemma zstep_nf_slow : forall i inb ao a, zstep ivar_slow i inb ao a Z_NO_FLUSH = zs_step i inb ao a.
Proof. reflexivity. Qed.

End RunF.

(** ** Z_SYNC_FLUSH is Z_NO_FLUSH, call for call *)

Lemma iterK_nat_ext : forall {A B} n (f g : A -> A + B) a, (forall x, f x = g x) -> iterK_nat n f a = iterK_nat n g a.
Proof.
  induction n as [|n IH]; intros f g a H; [reflexivity|]. cbn [iterK_nat]. rewrite H.
  destruct (g a); [apply IH; exact H | reflexivity].
Qed.

Lemma iterZ_ext : forall {A B} n (f g : A -> A + B) (d : A -> B) a, (forall x, f x = g x) -> iterZ n f d a = iterZ n g d a.
Proof. intros A B n f g d a H. rewrite !iterZ_nat, (iterK_nat_ext _ f g a H). reflexivity. Qed.

Lemma inf_loop_sync : forall iv w, inf_loop iv Z_SYNC_FLUSH w = inf_loop iv Z_NO_FLUSH w.
Proof. intros iv w. unfold inf_loop. apply iterZ_ext. intros x. rewrite dispatch_sync. reflexivity. Qed.

Lemma inf_leave_p_sync : forall ans w, inf_leave_p ans Z_SYNC_FLUSH w = inf_leave_p ans Z_NO_FLUSH w.
Proof. intros ans w. reflexivity. Qed.

Lemma inflate_p_sync : forall iv ans s zc, inflate_p iv ans s zc Z_SYNC_FLUSH = inflate_p iv ans s zc Z_NO_FLUSH.
Proof.
  intros iv ans s zc. unfold inflate_p. destruct (inflateStateCheck s); [reflexivity|]. cbv zeta.
  rewrite inf_loop_sync. reflexivity.
Qed.

Lemma inflate_den_sync : forall iv s zc, inflate_den iv s zc Z_SYNC_FLUSH = inflate_den iv s zc Z_NO_FLUSH.
Proof.
  intros iv s zc. unfold inflate_den. destruct (inflateStateCheck s); [reflexivity|]. cbv zeta.
  rewrite inf_loop_sync. reflexivity.
Qed.

Lemma zstep_sync : forall {ptr} iv (i : istate ptr) inb ao a,
  zstep iv i inb ao a Z_SYNC_FLUSH = zstep iv i inb ao a Z_NO_FLUSH.
Proof.
  intros ptr iv i inb ao a. unfold zstep. rewrite !inflate_p_sync, inflate_den_sync. reflexivity.
Qed.

End RtBudS.
