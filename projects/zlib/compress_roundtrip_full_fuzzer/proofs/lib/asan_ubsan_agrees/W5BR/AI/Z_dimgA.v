(* W5BR twin (       ,           ;           s1 (a)):                    MERGE3 from                   md5                                 , A_D                   md5                                 , A_R                   md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                 md5                                 ; global table                    (0 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.v from live:BOA/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 6c5c31c02e1b862137e4f106b07bbc96 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0. From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtSymsB. Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(*         resolution (mk_w5br g1, Z_dimgA): B's values (OURS) with the harness allocator's two entries (THEIRS' change):
   ZA_ZCALLOC := rt_zalloc's entry, ZA_ZCFREE := rt_zfree's entry, at B (ZL2W RtImageB rtb_zalloc_entry         /
   rtb_zfree_entry        ; A:         /        ) *)
Definition ZA_SEGTOP : Z := 0x5ff000.
Definition ZA_ZCALLOC : Z := 0x85454.   (* TWIN: rt_zalloc, ZL2W RtImageB.rtb_zalloc_entry *)
Definition ZA_ZCFREE : Z := 0x85490.   (* TWIN: rt_zfree, ZL2W RtImageB.rtb_zfree_entry *)
Definition ZA_SL_DESC : Z := 0xc0fe0.
Definition ZA_SD_DESC : Z := 0xc1020.
Definition ZA_SBL_DESC : Z := 0xc1060.
Definition ZA_ERRMSG_PTRS : list Z := [(symaddr (RtSymsB.sec_rodata + 0x10f60)); (symaddr (RtSymsB.sec_rodata + 0x10f80)); (symaddr (RtSymsB.sec_rodata + 0x10fa0)); (symaddr (RtSymsB.sec_rodata + 0x10fc0)); (symaddr (RtSymsB.sec_rodata + 0x10fe0)); (symaddr (RtSymsB.sec_rodata + 0x11000)); (symaddr (RtSymsB.sec_rodata + 0x11020)); (symaddr (RtSymsB.sec_rodata + 0x11060)); (symaddr (RtSymsB.sec_rodata + 0x11080)); (symaddr (RtSymsB.sec_rodata + 0x10fa0))].

Definition haI : dimg := mkDimg ZA_SEGTOP ZA_ZCALLOC ZA_ZCFREE ZA_SL_DESC ZA_SD_DESC ZA_SBL_DESC ZA_ERRMSG_PTRS.

Definition ZA_GOT_LIB : Z := 0xc1668.

Definition ZA_STATUS_MASK : Z := 0x103c8.
