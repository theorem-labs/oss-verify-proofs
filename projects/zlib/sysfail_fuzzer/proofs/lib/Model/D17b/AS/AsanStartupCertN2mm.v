(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.AS Require Import AsanPlanCore AsanPlan.
Import ListNotations. Import AX2. Import APC. Import AP.

Module N2MM.

 
Definition pm_ka (p : plan) : plan := match p with PMmap ka _ => ka | _ => p end.

 
Lemma node_mmap2_null : forall A nx0 LIMIT cs, mmap_gate cs = Some (3%Z, 34%Z, true) ->
  node_mmap2 A nx0 LIMIT cs =
  match mmap_null A nx0 LIMIT cs KRW true true with Some g => Some (refuse cs, g) | None => None end.
Proof. intros A nx0 LIMIT cs H. unfold node_mmap2. rewrite H. reflexivity. Qed.

 
Lemma pmmap_handoff : forall segs IT A nx0 LIMIT XN XE XB HS KC bfuel f cs ka h csg,
  is_ecall_at segs cs = true -> node_mmap2 A nx0 LIMIT cs = Some (refuse cs, csg) -> HS h = None ->
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel (S (S f)) None cs (PMmap ka (PHandoff h)) = CErr 4 (PHandoff h) csg.
Proof.
  intros segs IT A nx0 LIMIT XN XE XB HS KC bfuel f cs ka h csg E N H.
  cbn [check negb]. rewrite E, N. cbn [check negb]. rewrite H. reflexivity.
Qed.

End N2MM.
