(* U twin of           (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZRun — the read side's inflate session on spec/zmodel, and Z1's statement (pc-inflate,           ; R2 for
      minigzip S3,            the zmodel road)

    [zi_step] / [zi_run] / [zi_fed] are        's Mg3/MgIStep [i_step] (9b75acb0) and Mg3/MgISess [i_run] / [i_fed]
    (        ) with the pointer type a parameter, so this file needs only spec/zmodel and GzI/IRealS (       's
    instance is [ptr := gptr]; the two are the same text).
    - [i0 j p]: gz_look's handle, inflateInit2(31) on junk [j] at block [p], then inflateReset after the magic.
    - [zdec31 j p F x]: ONE call on all of [F] with room [zlen x], for any answer to the window's malloc, consumes all of
      [F], writes [x] and returns Z_STREAM_END.
    - [Z1_stmt]: every session of calls on a prefix of [F], with any room per call and any window answers, agrees with
      that one call: (a) codes, (b) output prefix, (c) the end, (d) all of F taken means the end (or a NULL window). *)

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
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section Run.
Context {ptr : Type}.

(** One inflate call at the allocator's answer [a] for the window (       's [i_step]). *)
Definition zi_step (i : istate ptr) (inb : list Z) (ao : Z) (a : option (ptr * list Z))
    : istate ptr * Z * list Z * Z * option (list Z) :=
  if negb (izc_ok inb ao) then (i, 0, [], Z_STREAM_ERROR, None) else
  let zc := izc i inb ao in
  let r0 := inflate_p ivar_ref None (ii_x i) zc Z_NO_FLUSH in
  match ii_w i with
  | Some _ => ifin i (ii_w i) (fst r0)
  | None =>
      match snd r0 with
      | Some n =>
          match a with
          | Some (pw, jw) => ifin i (Some pw) (fst (inflate_p ivar_ref (Some (IB_WINDOW, jorc jw)) (ii_x i) zc Z_NO_FLUSH))
          | None => ifin i None (inflate_den ivar_ref (ii_x i) zc Z_NO_FLUSH)
          end
      | None => ifin i None (fst r0)
      end
  end.

Record ziop : Type := mkZIOp { zop_extra : list Z; zop_ao : Z; zop_alloc : option (ptr * list Z) }.

(**        's [i_run]: the last state, the unread input, the codes, the output. *)
Fixpoint zi_run (i : istate ptr) (u : list Z) (ops : list ziop) : istate ptr * list Z * list Z * list Z :=
  match ops with
  | [] => (i, u, [], [])
  | o :: ops' =>
      let inb := u ++ zop_extra o in
      let '(i1, used, outb, rc, _) := zi_step i inb (zop_ao o) (zop_alloc o) in
      let '(i2, u2, codes, out) := zi_run i1 (skipn (Z.to_nat used) inb) ops' in
      (i2, u2, rc :: codes, outb ++ out)
  end.

Definition zi_fed (ops : list ziop) : list Z := concat (map zop_extra ops).

(** gz_look's handle. *)
Definition i0 (j : list Z) (p : ptr) : istate ptr :=
  gi_reset_of (mkIState (fst (init31 j)) (snd (init31 j)) p None).

(** One call on all of F decodes it. *)
Definition zdec31 (j : list Z) (p : ptr) (F x : list Z) : Prop :=
  forall a : ptr * list Z, exists i1 msg,
    zi_step (i0 j p) F (zlength x) (Some a) = (i1, zlength F, x, Z_STREAM_END, msg).

(** Z1: any session agrees with the one call. *)
Definition Z1_stmt : Prop :=
  forall (F x : list Z) (j : list Z) (p : ptr) (ops : list ziop) (i' : istate ptr) (u codes outs : list Z),
    zdec31 j p F x ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 ->
    (exists rest, zi_fed ops ++ rest = F) ->
    Forall (fun o => 0 < zop_ao o < 2 ^ 32) ops ->
    zi_run (i0 j p) [] ops = (i', u, codes, outs) ->
    (* (a) *) Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END \/ c = Z_MEM_ERROR) codes
              /\ (Forall (fun o => zop_alloc o <> None) ops -> ~ In Z_MEM_ERROR codes)
    (* (b) *) /\ (exists y, outs ++ y = x)
    (* (c) *) /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zi_fed ops = F)
    (* (d) *) /\ (zi_fed ops = F -> u = [] -> In Z_STREAM_END codes \/ In Z_MEM_ERROR codes).

End Run.

End RtBudS.
