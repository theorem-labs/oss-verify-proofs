(* TWIN at the round-trip allocator words, e3 V class (pc-inflate                        ): from                 md5                                 ; global table                    (0 hits); per-file table                                                                                    TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_dimgA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta ddec682b9834e239341b7b0bda1e4544 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A Require Import ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ZA_SEGTOP : Z := 0x5fc000.
Definition ZA_ZCALLOC : Z := (symaddr Symbols.Asan.s_rt_zalloc).   (* TWIN: rt_zalloc, ZL2W RtImageA.rta_zalloc_entry *)
Definition ZA_ZCFREE : Z := (symaddr Symbols.Asan.s_rt_zfree).   (* TWIN: rt_zfree, ZL2W RtImageA.rta_zfree_entry *)
Definition ZA_SL_DESC : Z := (symaddr Symbols.Asan.s_static_l_desc).
Definition ZA_SD_DESC : Z := (symaddr Symbols.Asan.s_static_d_desc).
Definition ZA_SBL_DESC : Z := (symaddr Symbols.Asan.s_static_bl_desc).
Definition ZA_ERRMSG_PTRS : list Z := [0x21240; 0x21260; 0x21280; 0x212a0; 0x212c0; 0x212e0; 0x21300; 0x21340; 0x21360; 0x21280].

Definition haI : dimg := mkDimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_SL_DESC ZA_SD_DESC ZA_SBL_DESC ZA_ERRMSG_PTRS.

Definition ZA_GOT_LIB : Z := (symaddr (Symbols.Asan.Sec.s_got + 0xb98)%Z).

Definition ZA_STATUS_MASK : Z := 0x103c8.
