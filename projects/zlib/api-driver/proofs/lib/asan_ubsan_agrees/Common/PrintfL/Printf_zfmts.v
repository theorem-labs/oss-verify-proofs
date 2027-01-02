(* [comment removed for export]







 *)
From Stdlib Require Import ZArith List String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
Import ListNotations.
Open Scope Z_scope.


(* dsl.c:543 dsl_report  "  msg"  conversions: - *)
Definition ZW_msg : list Z := str "  msg" ++ [0].
Definition A_ZW_msg : Z := 0x10976.   (* 6 bytes *)
(* dsl.c:544 dsl_note  "  msg none\n"  conversions: - *)
Definition ZF_msg_none : list Z := str "  msg none" ++ [10] ++ [0].
Definition A_ZF_msg_none : Z := 0x1092c.   (* 12 bytes *)
(* dsl.c:552 dsl_note  "  tin=%lu tout=%lu adler=%08lx dtype=%d\n"  conversions: %lu %lu %08lx %d *)
Definition ZF_tin : list Z := str "  tin=%lu tout=%lu adler=%08lx dtype=%d" ++ [10] ++ [0].
Definition A_ZF_tin : Z := 0x10ffa.   (* 41 bytes *)
(* dsl.c:678 dsl_note  "want_def lvl=%d wb=%d ml=%d st=%d rc=%d\n"  conversions: %d %d %d %d %d *)
Definition ZF_want_def_lvl : list Z := str "want_def lvl=%d wb=%d ml=%d st=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_want_def_lvl : Z := 0x10629.   (* 41 bytes *)
(* dsl.c:698 dsl_note  "want_inf wb=%d rc=%d\n"  conversions: %d %d *)
Definition ZF_want_inf_wb : list Z := str "want_inf wb=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_want_inf_wb : Z := 0x104b6.   (* 22 bytes *)
(* dsl.c:721 dsl_note  "  %s done=%d text=%d time=%lu xf=%d os=%d xlen=%u hcrc=%d\n"  conversions: %s %d %d %lu %d %d %u %d *)
Definition ZF_done : list Z := str "  %s done=%d text=%d time=%lu xf=%d os=%d xlen=%u hcrc=%d" ++ [10] ++ [0].
Definition A_ZF_done : Z := 0x102c1.   (* 59 bytes *)
(* dsl.c:725 dsl_report  "  hdr_extra"  conversions: - *)
Definition ZW_hdr_extra : list Z := str "  hdr_extra" ++ [0].
Definition A_ZW_hdr_extra : Z := 0x11023.   (* 12 bytes *)
(* dsl.c:726 dsl_report  "  hdr_name"  conversions: - *)
Definition ZW_hdr_name : list Z := str "  hdr_name" ++ [0].
Definition A_ZW_hdr_name : Z := 0x107fc.   (* 11 bytes *)
(* dsl.c:727 dsl_report  "  hdr_comm"  conversions: - *)
Definition ZW_hdr_comm : list Z := str "  hdr_comm" ++ [0].
Definition A_ZW_hdr_comm : Z := 0x10789.   (* 11 bytes *)
(* dsl.c:801 dsl_note  "info flags=%08lx cbound=%lu crctab=%016llx\n"  conversions: %08lx %lu %016llx *)
Definition ZF_info_flags : list Z := str "info flags=%08lx cbound=%lu crctab=%016llx" ++ [10] ++ [0].
Definition A_ZF_info_flags : Z := 0x10c4e.   (* 44 bytes *)
(* dsl.c:804 dsl_report  "  version"  conversions: - *)
Definition ZW_version : list Z := str "  version" ++ [0].
Definition A_ZW_version : Z := 0x1097c.   (* 10 bytes *)
(* dsl.c:805 dsl_report  "  zerror"  conversions: - *)
Definition ZW_zerror : list Z := str "  zerror" ++ [0].
Definition A_ZW_zerror : Z := 0x1036f.   (* 9 bytes *)
(* dsl.c:837 dsl_note  "compress lvl=%d in=%lu\n"  conversions: %d %lu *)
Definition ZF_compress_lvl : list Z := str "compress lvl=%d in=%lu" ++ [10] ++ [0].
Definition A_ZF_compress_lvl : Z := 0x1104e.   (* 24 bytes *)
(* dsl.c:839 dsl_report  "  out"  conversions: - *)
Definition ZW_out : list Z := str "  out" ++ [0].
Definition A_ZW_out : Z := 0x105bd.   (* 6 bytes *)
(* dsl.c:842 dsl_note  "  rc=%d dlen=%lu\n"  conversions: %d %lu *)
Definition ZF_rc : list Z := str "  rc=%d dlen=%lu" ++ [10] ++ [0].
Definition A_ZF_rc : Z := 0x10bda.   (* 18 bytes *)
(* dsl.c:864 dsl_note  "uncompress two=%d in=%lu used=%lu rc=%d\n"  conversions: %d %lu %lu %d *)
Definition ZF_uncompress_two : list Z := str "uncompress two=%d in=%lu used=%lu rc=%d" ++ [10] ++ [0].
Definition A_ZF_uncompress_two : Z := 0x10298.   (* 41 bytes *)
(* dsl.c:900 dsl_note  "def_new lvl=%d wb=%d ml=%d st=%d plain=%d rc=%d\n"  conversions: %d %d %d %d %d %d *)
Definition ZF_def_new_lvl : list Z := str "def_new lvl=%d wb=%d ml=%d st=%d plain=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_def_new_lvl : Z := 0x10b79.   (* 49 bytes *)
(* dsl.c:937 dsl_note  "def_params lvl=%d st=%d rc=%d pend=%u bits=%d\n"  conversions: %d %d %d %u %d *)
Definition ZF_def_params_lvl : list Z := str "def_params lvl=%d st=%d rc=%d pend=%u bits=%d" ++ [10] ++ [0].
Definition A_ZF_def_params_lvl : Z := 0x10ab6.   (* 47 bytes *)
(* dsl.c:968 dsl_note  "def_tune g=%d l=%d n=%d c=%d rc=%d\n"  conversions: %d %d %d %d %d *)
Definition ZF_def_tune_g : list Z := str "def_tune g=%d l=%d n=%d c=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_def_tune_g : Z := 0x107ad.   (* 36 bytes *)
(* dsl.c:984 dsl_note  "def_setdict n=%lu rc=%d adler=%08lx\n"  conversions: %lu %d %08lx *)
Definition ZF_def_setdict_n : list Z := str "def_setdict n=%lu rc=%d adler=%08lx" ++ [10] ++ [0].
Definition A_ZF_def_setdict_n : Z := 0x104e8.   (* 37 bytes *)
(* dsl.c:1000 dsl_note  "def_getdict rc=%d n=%u\n"  conversions: %d %u *)
Definition ZF_def_getdict_rc : list Z := str "def_getdict rc=%d n=%u" ++ [10] ++ [0].
Definition A_ZF_def_getdict_rc : Z := 0x1095a.   (* 24 bytes *)
(* dsl.c:1002 dsl_report  "  dict"  conversions: - *)
Definition ZW_dict : list Z := str "  dict" ++ [0].
Definition A_ZW_dict : Z := 0x10c87.   (* 7 bytes *)
(* dsl.c:1060 dsl_note  "def_header wb=%d xlen=%u name=%d comm=%d hcrc=%d rw=%d rc=%d\n"  conversions: %d %u %d %d %d %d %d *)
Definition ZF_def_header_wb : list Z := str "def_header wb=%d xlen=%u name=%d comm=%d hcrc=%d rw=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_def_header_wb : Z := 0x1067d.   (* 62 bytes *)
(* dsl.c:1101 dsl_note  "def_prime bits=%d val=%d rc=%d pend=%u pbits=%d\n"  conversions: %d %d %d %u %d *)
Definition ZF_def_prime_bits : list Z := str "def_prime bits=%d val=%d rc=%d pend=%u pbits=%d" ++ [10] ++ [0].
Definition A_ZF_def_prime_bits : Z := 0x10851.   (* 49 bytes *)
(* dsl.c:1143 dsl_note  "def_push wb=%d flush=%d in=%lu cap=%lu rc=%d left=%lu\n"  conversions: %d %d %lu %lu %d %lu *)
Definition ZF_def_push_wb : list Z := str "def_push wb=%d flush=%d in=%lu cap=%lu rc=%d left=%lu" ++ [10] ++ [0].
Definition A_ZF_def_push_wb : Z := 0x10cc2.   (* 55 bytes *)
(* dsl.c:1169 dsl_note  "def_query wb=%d len=%lu bound=%lu cbound=%lu pend=%u bits=%d rc=%d\n"  conversions: %d %lu %lu %lu %u %d %d *)
Definition ZF_def_query_wb : list Z := str "def_query wb=%d len=%lu bound=%lu cbound=%lu pend=%u bits=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_def_query_wb : Z := 0x10ae5.   (* 68 bytes *)
(* dsl.c:1190 dsl_note  "def_copy rc=%d\n"  conversions: %d *)
Definition ZF_def_copy_rc : list Z := str "def_copy rc=%d" ++ [10] ++ [0].
Definition A_ZF_def_copy_rc : Z := 0x1050d.   (* 16 bytes *)
(* dsl.c:1211 dsl_note  "def_reset full=%d rc=%d adler=%08lx\n"  conversions: %d %d %08lx *)
Definition ZF_def_reset_full : list Z := str "def_reset full=%d rc=%d adler=%08lx" ++ [10] ++ [0].
Definition A_ZF_def_reset_full : Z := 0x10f2d.   (* 37 bytes *)
(* dsl.c:1239 dsl_note  "inf_new wb=%d plain=%d rc=%d\n"  conversions: %d %d %d *)
Definition ZF_inf_new_wb : list Z := str "inf_new wb=%d plain=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_inf_new_wb : Z := 0x10378.   (* 30 bytes *)
(* dsl.c:1268 dsl_note  "inf_reset which=%u wb=%d rc=%d\n"  conversions: %u %d %d *)
Definition ZF_inf_reset_which : list Z := str "inf_reset which=%u wb=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_inf_reset_which : Z := 0x10c8e.   (* 32 bytes *)
(* dsl.c:1283 dsl_note  "inf_setdict n=%lu rc=%d\n"  conversions: %lu %d *)
Definition ZF_inf_setdict_n : list Z := str "inf_setdict n=%lu rc=%d" ++ [10] ++ [0].
Definition A_ZF_inf_setdict_n : Z := 0x10dd7.   (* 25 bytes *)
(* dsl.c:1298 dsl_note  "inf_getdict rc=%d n=%u\n"  conversions: %d %u *)
Definition ZF_inf_getdict_rc : list Z := str "inf_getdict rc=%d n=%u" ++ [10] ++ [0].
Definition A_ZF_inf_getdict_rc : Z := 0x106c2.   (* 24 bytes *)
(* dsl.c:1342 dsl_note  "inf_header wb=%d emax=%u nmax=%u cmax=%u rc=%d\n"  conversions: %d %u %u %u %d *)
Definition ZF_inf_header_wb : list Z := str "inf_header wb=%d emax=%u nmax=%u cmax=%u rc=%d" ++ [10] ++ [0].
Definition A_ZF_inf_header_wb : Z := 0x10749.   (* 48 bytes *)
(* dsl.c:1360 dsl_note  "inf_prime bits=%d val=%d rc=%d\n"  conversions: %d %d %d *)
Definition ZF_inf_prime_bits : list Z := str "inf_prime bits=%d val=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_inf_prime_bits : Z := 0x10396.   (* 32 bytes *)
(* dsl.c:1393 dsl_note  "inf_push wb=%d flush=%d in=%lu cap=%lu rc=%d left=%lu\n"  conversions: %d %d %lu %lu %d %lu *)
Definition ZF_inf_push_wb : list Z := str "inf_push wb=%d flush=%d in=%lu cap=%lu rc=%d left=%lu" ++ [10] ++ [0].
Definition A_ZF_inf_push_wb : Z := 0x10e5a.   (* 55 bytes *)
(* dsl.c:1433 dsl_note  "inf_query mark=%ld codes=%lu syncpt=%d val=%d(%d) und=%d(%d)\n"  conversions: %ld %lu %d %d %d %d %d *)
Definition ZF_inf_query_mark : list Z := str "inf_query mark=%ld codes=%lu syncpt=%d val=%d(%d) und=%d(%d)" ++ [10] ++ [0].
Definition A_ZF_inf_query_mark : Z := 0x1044a.   (* 62 bytes *)
(* dsl.c:1453 dsl_note  "inf_sync in=%lu rc=%d left=%lu tin=%lu syncpt=%d\n"  conversions: %lu %d %lu %lu %d *)
Definition ZF_inf_sync_in : list Z := str "inf_sync in=%lu rc=%d left=%lu tin=%lu syncpt=%d" ++ [10] ++ [0].
Definition A_ZF_inf_sync_in : Z := 0x10df0.   (* 50 bytes *)
(* dsl.c:1472 dsl_note  "inf_copy rc=%d\n"  conversions: %d *)
Definition ZF_inf_copy_rc : list Z := str "inf_copy rc=%d" ++ [10] ++ [0].
Definition A_ZF_inf_copy_rc : Z := 0x10779.   (* 16 bytes *)
(* dsl.c:1509 dsl_note  "inf_back init wb=%d rc=%d\n"  conversions: %d %d *)
Definition ZF_inf_back_init_wb : list Z := str "inf_back init wb=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_inf_back_init_wb : Z := 0x1060e.   (* 27 bytes *)
(* dsl.c:1520 dsl_note  "inf_back wb=%d in=%lu pre=%d rc=%d end=%d\n"  conversions: %d %lu %d %d %d *)
Definition ZF_inf_back_wb : list Z := str "inf_back wb=%d in=%lu pre=%d rc=%d end=%d" ++ [10] ++ [0].
Definition A_ZF_inf_back_wb : Z := 0x107d1.   (* 43 bytes *)
(* dsl.c:1522 dsl_note  "  outn=%lu calls=%lu stopped=%d h=%016llx\n"  conversions: %lu %lu %d %016llx *)
Definition ZF_outn : list Z := str "  outn=%lu calls=%lu stopped=%d h=%016llx" ++ [10] ++ [0].
Definition A_ZF_outn : Z := 0x10882.   (* 43 bytes *)
(* dsl.c:1536 dsl_note  "end kind=%s dropped=%d\n"  conversions: %s %d *)
Definition ZF_end_kind : list Z := str "end kind=%s dropped=%d" ++ [10] ++ [0].
Definition A_ZF_end_kind : Z := 0x1051d.   (* 24 bytes *)
(* dsl.c:1572 dsl_note  "checksum n=%lu cut=%lu adler=%08lx crc=%08lx agree=%d\n"  conversions: %lu %lu %08lx %08lx %d *)
Definition ZF_checksum_n : list Z := str "checksum n=%lu cut=%lu adler=%08lx crc=%08lx agree=%d" ++ [10] ++ [0].
Definition A_ZF_checksum_n : Z := 0x10d31.   (* 55 bytes *)
(* dsl.c:1575 dsl_note  "  adler_z=%08lx a1=%08lx a2=%08lx comb=%08lx\n"  conversions: %08lx %08lx %08lx %08lx *)
Definition ZF_adler_z : list Z := str "  adler_z=%08lx a1=%08lx a2=%08lx comb=%08lx" ++ [10] ++ [0].
Definition A_ZF_adler_z : Z := 0x10488.   (* 46 bytes *)
(* dsl.c:1578 dsl_note  "  crc_z=%08lx c1=%08lx c2=%08lx comb=%08lx gen=%08lx op=%08lx\n"  conversions: %08lx %08lx %08lx %08lx %08lx %08lx *)
Definition ZF_crc_z : list Z := str "  crc_z=%08lx c1=%08lx c2=%08lx comb=%08lx gen=%08lx op=%08lx" ++ [10] ++ [0].
Definition A_ZF_crc_z : Z := 0x10f52.   (* 63 bytes *)
(* dsl.c:1614 dsl_note  "mutate kind=%s mode=%u src=%lu off=%lu len=%lu mask=%02x\n"  conversions: %s %u %lu %lu %lu %02x *)
Definition ZF_mutate_kind : list Z := str "mutate kind=%s mode=%u src=%lu off=%lu len=%lu mask=%02x" ++ [10] ++ [0].
Definition A_ZF_mutate_kind : Z := 0x108ad.   (* 58 bytes *)
