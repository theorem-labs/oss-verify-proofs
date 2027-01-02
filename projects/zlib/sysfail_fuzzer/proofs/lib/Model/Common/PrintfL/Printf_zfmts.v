(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
Import ListNotations.
Open Scope Z_scope.


 
Definition ZW_msg : list Z := str "  msg" ++ [0].
Definition A_ZW_msg : Z := 0x10976.    
 
Definition ZF_msg_none : list Z := str "  msg none" ++ [10] ++ [0].
Definition A_ZF_msg_none : Z := 0x1092c.    
 
Definition ZF_tin : list Z := str "  tin=%lu tout=%lu adler=%08lx dtype=%d" ++ [10] ++ [0].
Definition A_ZF_tin : Z := 0x10ffa.    
 
Definition ZF_want_def_lvl : list Z := str "want_def lvl=%d wb=%d ml=%d st=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_want_def_lvl : Z := 0x10629.    
 
Definition ZF_want_inf_wb : list Z := str "want_inf wb=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_want_inf_wb : Z := 0x104b6.    
 
Definition ZF_done : list Z := str "  %s done=%d text=%d time=%lu xf=%d os=%d xlen=%u hcrc=%d" ++ [10] ++ [0].
Definition A_ZF_done : Z := 0x102c1.    
 
Definition ZW_hdr_extra : list Z := str "  hdr_extra" ++ [0].
Definition A_ZW_hdr_extra : Z := 0x11023.    
 
Definition ZW_hdr_name : list Z := str "  hdr_name" ++ [0].
Definition A_ZW_hdr_name : Z := 0x107fc.    
 
Definition ZW_hdr_comm : list Z := str "  hdr_comm" ++ [0].
Definition A_ZW_hdr_comm : Z := 0x10789.    
 
Definition ZF_info_flags : list Z := str "info flags=%08lx cbound=%lu crctab=%016llx" ++ [10] ++ [0].
Definition A_ZF_info_flags : Z := 0x10c4e.    
 
Definition ZW_version : list Z := str "  version" ++ [0].
Definition A_ZW_version : Z := 0x1097c.    
 
Definition ZW_zerror : list Z := str "  zerror" ++ [0].
Definition A_ZW_zerror : Z := 0x1036f.    
 
Definition ZF_compress_lvl : list Z := str "compress lvl=%d in=%lu" ++ [10] ++ [0].
Definition A_ZF_compress_lvl : Z := 0x1104e.    
 
Definition ZW_out : list Z := str "  out" ++ [0].
Definition A_ZW_out : Z := 0x105bd.    
 
Definition ZF_rc : list Z := str "  rc=%d dlen=%lu" ++ [10] ++ [0].
Definition A_ZF_rc : Z := 0x10bda.    
 
Definition ZF_uncompress_two : list Z := str "uncompress two=%d in=%lu used=%lu rc=%d" ++ [10] ++ [0].
Definition A_ZF_uncompress_two : Z := 0x10298.    
 
Definition ZF_def_new_lvl : list Z := str "def_new lvl=%d wb=%d ml=%d st=%d plain=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_def_new_lvl : Z := 0x10b79.    
 
Definition ZF_def_params_lvl : list Z := str "def_params lvl=%d st=%d rc=%d pend=%u bits=%d" ++ [10] ++ [0].
Definition A_ZF_def_params_lvl : Z := 0x10ab6.    
 
Definition ZF_def_tune_g : list Z := str "def_tune g=%d l=%d n=%d c=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_def_tune_g : Z := 0x107ad.    
 
Definition ZF_def_setdict_n : list Z := str "def_setdict n=%lu rc=%d adler=%08lx" ++ [10] ++ [0].
Definition A_ZF_def_setdict_n : Z := 0x104e8.    
 
Definition ZF_def_getdict_rc : list Z := str "def_getdict rc=%d n=%u" ++ [10] ++ [0].
Definition A_ZF_def_getdict_rc : Z := 0x1095a.    
 
Definition ZW_dict : list Z := str "  dict" ++ [0].
Definition A_ZW_dict : Z := 0x10c87.    
 
Definition ZF_def_header_wb : list Z := str "def_header wb=%d xlen=%u name=%d comm=%d hcrc=%d rw=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_def_header_wb : Z := 0x1067d.    
 
Definition ZF_def_prime_bits : list Z := str "def_prime bits=%d val=%d rc=%d pend=%u pbits=%d" ++ [10] ++ [0].
Definition A_ZF_def_prime_bits : Z := 0x10851.    
 
Definition ZF_def_push_wb : list Z := str "def_push wb=%d flush=%d in=%lu cap=%lu rc=%d left=%lu" ++ [10] ++ [0].
Definition A_ZF_def_push_wb : Z := 0x10cc2.    
 
Definition ZF_def_query_wb : list Z := str "def_query wb=%d len=%lu bound=%lu cbound=%lu pend=%u bits=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_def_query_wb : Z := 0x10ae5.    
 
Definition ZF_def_copy_rc : list Z := str "def_copy rc=%d" ++ [10] ++ [0].
Definition A_ZF_def_copy_rc : Z := 0x1050d.    
 
Definition ZF_def_reset_full : list Z := str "def_reset full=%d rc=%d adler=%08lx" ++ [10] ++ [0].
Definition A_ZF_def_reset_full : Z := 0x10f2d.    
 
Definition ZF_inf_new_wb : list Z := str "inf_new wb=%d plain=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_inf_new_wb : Z := 0x10378.    
 
Definition ZF_inf_reset_which : list Z := str "inf_reset which=%u wb=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_inf_reset_which : Z := 0x10c8e.    
 
Definition ZF_inf_setdict_n : list Z := str "inf_setdict n=%lu rc=%d" ++ [10] ++ [0].
Definition A_ZF_inf_setdict_n : Z := 0x10dd7.    
 
Definition ZF_inf_getdict_rc : list Z := str "inf_getdict rc=%d n=%u" ++ [10] ++ [0].
Definition A_ZF_inf_getdict_rc : Z := 0x106c2.    
 
Definition ZF_inf_header_wb : list Z := str "inf_header wb=%d emax=%u nmax=%u cmax=%u rc=%d" ++ [10] ++ [0].
Definition A_ZF_inf_header_wb : Z := 0x10749.    
 
Definition ZF_inf_prime_bits : list Z := str "inf_prime bits=%d val=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_inf_prime_bits : Z := 0x10396.    
 
Definition ZF_inf_push_wb : list Z := str "inf_push wb=%d flush=%d in=%lu cap=%lu rc=%d left=%lu" ++ [10] ++ [0].
Definition A_ZF_inf_push_wb : Z := 0x10e5a.    
 
Definition ZF_inf_query_mark : list Z := str "inf_query mark=%ld codes=%lu syncpt=%d val=%d(%d) und=%d(%d)" ++ [10] ++ [0].
Definition A_ZF_inf_query_mark : Z := 0x1044a.    
 
Definition ZF_inf_sync_in : list Z := str "inf_sync in=%lu rc=%d left=%lu tin=%lu syncpt=%d" ++ [10] ++ [0].
Definition A_ZF_inf_sync_in : Z := 0x10df0.    
 
Definition ZF_inf_copy_rc : list Z := str "inf_copy rc=%d" ++ [10] ++ [0].
Definition A_ZF_inf_copy_rc : Z := 0x10779.    
 
Definition ZF_inf_back_init_wb : list Z := str "inf_back init wb=%d rc=%d" ++ [10] ++ [0].
Definition A_ZF_inf_back_init_wb : Z := 0x1060e.    
 
Definition ZF_inf_back_wb : list Z := str "inf_back wb=%d in=%lu pre=%d rc=%d end=%d" ++ [10] ++ [0].
Definition A_ZF_inf_back_wb : Z := 0x107d1.    
 
Definition ZF_outn : list Z := str "  outn=%lu calls=%lu stopped=%d h=%016llx" ++ [10] ++ [0].
Definition A_ZF_outn : Z := 0x10882.    
 
Definition ZF_end_kind : list Z := str "end kind=%s dropped=%d" ++ [10] ++ [0].
Definition A_ZF_end_kind : Z := 0x1051d.    
 
Definition ZF_checksum_n : list Z := str "checksum n=%lu cut=%lu adler=%08lx crc=%08lx agree=%d" ++ [10] ++ [0].
Definition A_ZF_checksum_n : Z := 0x10d31.    
 
Definition ZF_adler_z : list Z := str "  adler_z=%08lx a1=%08lx a2=%08lx comb=%08lx" ++ [10] ++ [0].
Definition A_ZF_adler_z : Z := 0x10488.    
 
Definition ZF_crc_z : list Z := str "  crc_z=%08lx c1=%08lx c2=%08lx comb=%08lx gen=%08lx op=%08lx" ++ [10] ++ [0].
Definition A_ZF_crc_z : Z := 0x10f52.    
 
Definition ZF_mutate_kind : list Z := str "mutate kind=%s mode=%u src=%lu off=%lu len=%lu mask=%02x" ++ [10] ++ [0].
Definition A_ZF_mutate_kind : Z := 0x108ad.
