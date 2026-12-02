(* SPDX-License-Identifier: MIT *)
(* Kit for the stage-2 start-up certificate at a PMmap node whose mmap is an anonymous read-write grant
   (gate (3, 0x22, null hint)): the check step there is the mmap_null grant followed by the hand-off, so the grant can be
   computed in stages (StartupHSMmap) instead of in one check run. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
Import ListNotations. Import AX2. Import APC. Import AP.

Module N2MM.

(* the first continuation of a PMmap node (the refused branch) *)
Definition pm_ka (p : plan) : plan := match p with PMmap ka _ => ka | _ => p end.

(* node_mmap2 at the gate (3, 0x22, null hint) is the mmap_null grant *)
Lemma node_mmap2_null : forall A nx0 LIMIT cs, mmap_gate cs = Some (3%Z, 34%Z, true) ->
  node_mmap2 A nx0 LIMIT cs =
  match mmap_null A nx0 LIMIT cs KRW true true with Some g => Some (refuse cs, g) | None => None end.
Proof. intros A nx0 LIMIT cs H. unfold node_mmap2. rewrite H. reflexivity. Qed.

(* the check step at a PMmap node whose granted branch is a hand-off to a hole with no state *)
Lemma pmmap_handoff : forall segs IT A nx0 LIMIT XN XE XB HS KC bfuel f cs ka h csg,
  is_ecall_at segs cs = true -> node_mmap2 A nx0 LIMIT cs = Some (refuse cs, csg) -> HS h = None ->
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel (S (S f)) None cs (PMmap ka (PHandoff h)) = CErr 4 (PHandoff h) csg.
Proof.
  intros segs IT A nx0 LIMIT XN XE XB HS KC bfuel f cs ka h csg E N H.
  cbn [check negb]. rewrite E, N. cbn [check negb]. rewrite H. reflexivity.
Qed.

End N2MM.
