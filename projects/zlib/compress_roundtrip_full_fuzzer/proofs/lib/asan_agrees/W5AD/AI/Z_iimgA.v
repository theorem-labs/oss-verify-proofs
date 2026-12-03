(* TWIN at zlib's DEFAULT allocator words, V class (                                , a copy of pc-inflate                        ): from                 md5                                 ; global table                     (0 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_iimgA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (0) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_iimgA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 33ab460b887ce0d627040a0da11c5681 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith List.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.AI.Z_dimgA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [A14 g-residue 11-11] the 1.4 inflate data addresses:             *)
Definition ZA_LENFIX : Z := 0x24300.
Definition ZA_DISTFIX : Z := 0x24d00.
Definition ZA_ORDER : Z := 0x23c00.
Definition ZA_IMSGS : list Z :=
  [0x23c60; 0x23ca0; 0x23ce0; 0x23d20; 0x23d60; 0x23da0; 0x23de0; 0x23e20; 0x23e80; 0x23ec0; 0x23f00; 0x23f60; 0x23fa0;
   0x23fe0; 0x24020; 0x24060; 0x240a0; 0x240e0;
     0x24e80; 0x24e40; 0x24e00].

Definition haII : iimg := mkIimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_LENFIX ZA_DISTFIX ZA_ORDER ZA_ERRMSG_PTRS ZA_IMSGS.
