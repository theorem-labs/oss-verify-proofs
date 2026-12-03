(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                   md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                 md5                                 ; global table                    (0 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]         P4             W5B twin = r9b                                                                                                    (md5                                 ;           ) with W5A -> W5B module paths and RtImageA -> RtImageB; the both lineage had left this text equal to c14 W5A (                    ) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (0) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 33ab460b887ce0d627040a0da11c5681 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_LENFIX : Z := (symaddr (Symbols.Plain.s_vfprintf + 0x150)%Z).   (* [B14 g-residue 11-11] the 1.4 B image: lenfix's bytes are at         (1.3.1 B:        ); the b14 dry relocation had         *)
Definition ZA_DISTFIX : Z := 0x24d00.   (* [B14 g-residue 11-11] distfix at         (1.3.1 B:        ) *)
Definition ZA_ORDER : Z := 0x23c00.
Definition ZA_IMSGS : list Z :=
  [(symaddr (Symbols.Plain.s_fwrite + 0x4)%Z); (symaddr (Symbols.Plain.s_fwrite + 0x44)%Z); (symaddr (Symbols.Plain.s_fwrite + 0x84)%Z); (symaddr (Symbols.Plain.s___towrite + 0xc)%Z); (symaddr (Symbols.Plain.s___towrite + 0x4c)%Z); (symaddr (Symbols.Plain.s___stdio_exit + 0x38)%Z); (symaddr (Symbols.Plain.s___stdio_exit + 0x78)%Z); (symaddr (Symbols.Plain.s___stdio_exit + 0xb8)%Z); (symaddr (Symbols.Plain.s___stdio_exit + 0x118)%Z); (symaddr (Symbols.Plain.s___stdio_exit + 0x158)%Z); (symaddr (Symbols.Plain.s___stdio_exit + 0x198)%Z); (symaddr (Symbols.Plain.s___stdio_close + 0x14)%Z); (symaddr (Symbols.Plain.s___stdio_write + 0x28)%Z);
   (symaddr (Symbols.Plain.s___stdio_write + 0x68)%Z); (symaddr (Symbols.Plain.s___stdio_write + 0xa8)%Z); (symaddr (Symbols.Plain.s___stdio_write + 0xe8)%Z); (symaddr (Symbols.Plain.s___stdio_write + 0x128)%Z); (symaddr (Symbols.Plain.s___stdio_write + 0x168)%Z);
     (symaddr (Symbols.Plain.s_printf_core + 0xb20)%Z); (symaddr (Symbols.Plain.s_printf_core + 0xae0)%Z); (symaddr (Symbols.Plain.s_printf_core + 0xaa0)%Z)].

Definition haII : iimg := mkIimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_LENFIX ZA_DISTFIX ZA_ORDER ZA_ERRMSG_PTRS ZA_IMSGS.
