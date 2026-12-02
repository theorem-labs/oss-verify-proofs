(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool String.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface
  DeflateState Deflate InflateState Inflate HarnessKit HarnessSmall.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sm_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition ocanon (fails : list Z) : horacle :=
  mkHO (fun k => existsb (Z.eqb k) fails) (fun _ _ => 0) (fun _ => zstrm0).

(* [comment removed for export] *)
Definition crun {A} (fails : list Z) (k : Z) (m : SM hst A) : option (A * hst) :=
  hrun m (mkHS (ocanon fails) k [] false).

Definition cb (n : Z) : Z := compressBound_m n.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)(* [comment removed for export] *)
(* [comment removed for export] *)
Inductive cpat : Type := CZ | CD.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Inductive ia_out : Type := IX_W | IX_E (rc : Z) | IX_N.
Inductive ib_out : Type := BX_F | BX_E (rc : Z).
Inductive upat : Type := UN (c : cpat) | UF (c : cpat).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)(* [comment removed for export] *)(* [comment removed for export] *)(* [comment removed for export] *)(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
