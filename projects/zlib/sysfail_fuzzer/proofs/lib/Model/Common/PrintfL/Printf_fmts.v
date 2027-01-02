(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate Printf_fmts to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Common/Printf_fmts.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool String Ascii.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition FMT_snap_digest : list Z := str "snap digest=%016llx steps=%lu ok=%lu err=%lu skip=%lu last=%d live=%u" ++ [10; 0].
Definition A_FMT_snap_digest : Z := 0x10fb3.    
Definition FMT_snap_slot_noser : list Z := str "snap slot=%d kind=%d ser=-" ++ [10; 0].
Definition A_FMT_snap_slot_noser : Z := 0x104cc.    
Definition FMT_snap_slot : list Z := str "snap slot=%d kind=%d ser=%lu/%016llx%s" ++ [10; 0].
Definition A_FMT_snap_slot : Z := 0x10595.    
Definition FMT_expect_short : list Z := str "expect short sub=- FAIL" ++ [10; 0].
Definition A_FMT_expect_short : Z := 0x10f9a.    
Definition FMT_allocs : list Z := str "allocs n=%u" ++ [10; 0].
Definition A_FMT_allocs : Z := 0x10c22.    
Definition FMT_expect_digest_short : list Z := str "expect digest short FAIL" ++ [10; 0].
Definition A_FMT_expect_digest_short : Z := 0x10eea.    
Definition FMT_expect_digest : list Z := str "expect digest want=%016llx got=%016llx %s" ++ [10; 0].
Definition A_FMT_expect_digest : Z := 0x10b4e.    
Definition FMT_expect_count_short : list Z := str "expect count short FAIL" ++ [10; 0].
Definition A_FMT_expect_count_short : Z := 0x10814.    
Definition FMT_expect_count_unknown : list Z := str "expect count sel=%u unknown FAIL" ++ [10; 0].
Definition A_FMT_expect_count_unknown : Z := 0x10938.    
Definition FMT_expect_count : list Z := str "expect count sel=%u want=%lu got=%lu %s" ++ [10; 0].
Definition A_FMT_expect_count : Z := 0x10f04.    
Definition FMT_expect_last_short : list Z := str "expect last short FAIL" ++ [10; 0].
Definition A_FMT_expect_last_short : Z := 0x10bbd.    
Definition FMT_expect_last_unknown : list Z := str "expect last want=%u unknown FAIL" ++ [10; 0].
Definition A_FMT_expect_last_unknown : Z := 0x103b6.    
Definition FMT_expect_last : list Z := str "expect last want=%u got=%d %s" ++ [10; 0].
Definition A_FMT_expect_last : Z := 0x10545.    
Definition FMT_expect_live_short : list Z := str "expect live short FAIL" ++ [10; 0].
Definition A_FMT_expect_live_short : Z := 0x10d15.    
Definition FMT_expect_live_range : list Z := str "expect live kind=%u range FAIL" ++ [10; 0].
Definition A_FMT_expect_live_range : Z := 0x1082d.    
Definition FMT_expect_live : list Z := str "expect live kind=%u want=%u got=%u %s" ++ [10; 0].
Definition A_FMT_expect_live : Z := 0x10306.    
Definition FMT_expect_slot_short : list Z := str "expect slot short FAIL" ++ [10; 0].
Definition A_FMT_expect_slot_short : Z := 0x10564.    
Definition FMT_expect_slot_range : list Z := str "expect slot slot=%u range FAIL" ++ [10; 0].
Definition A_FMT_expect_slot_range : Z := 0x10a0f.    
Definition FMT_expect_slot : list Z := str "expect slot slot=%u want=%u got=%d %s" ++ [10; 0].
Definition A_FMT_expect_slot : Z := 0x10901.    
Definition FMT_expect_obj_short : list Z := str "expect obj short FAIL" ++ [10; 0].
Definition A_FMT_expect_obj_short : Z := 0x105f7.    
Definition FMT_expect_obj_range : list Z := str "expect obj slot=%u range FAIL" ++ [10; 0].
Definition A_FMT_expect_obj_range : Z := 0x10c2f.    
Definition FMT_expect_obj_dead : list Z := str "expect obj slot=%u dead FAIL" ++ [10; 0].
Definition A_FMT_expect_obj_dead : Z := 0x1042c.    
Definition FMT_expect_obj_kind : list Z := str "expect obj slot=%u want kind=%u got kind=%d FAIL" ++ [10; 0].
Definition A_FMT_expect_obj_kind : Z := 0x10a2f.    
Definition FMT_expect_obj_unsupported : list Z := str "expect obj slot=%u kind=%u unsupported FAIL" ++ [10; 0].
Definition A_FMT_expect_obj_unsupported : Z := 0x10a61.    
Definition FMT_expect_obj : list Z := str "expect obj slot=%u kind=%u want=%lu/%016llx got=%lu/%016llx%s %s" ++ [10; 0].
Definition A_FMT_expect_obj : Z := 0x1032d.    
Definition FMT_expect_alloc_short : list Z := str "expect alloc short FAIL" ++ [10; 0].
Definition A_FMT_expect_alloc_short : Z := 0x1057c.    
Definition FMT_expect_alloc : list Z := str "expect alloc want=%lu got=%lu %s" ++ [10; 0].
Definition A_FMT_expect_alloc : Z := 0x10727.    
Definition FMT_expect_unknown : list Z := str "expect unknown sub=%u FAIL" ++ [10; 0].
Definition A_FMT_expect_unknown : Z := 0x103d8.    
Definition FMT_expect_unreached : list Z := str "expect unreached n=%lu budget=%lu FAIL" ++ [10; 0].
Definition A_FMT_expect_unreached : Z := 0x10a8e.    
Definition FMT_summary : list Z := str "%s rep=%u steps=%lu ok=%lu err=%lu skip=%lu chk=%lu fail=%lu out=%lu digest=%016llx" ++ [10; 0].
Definition A_FMT_summary : Z := 0x109ba.    
Definition FMT_report : list Z := str "%s rc=%d n=%lu h=%016llx" ++ [10; 0].
Definition A_FMT_report : Z := 0x108e7.    
Definition FMT_usage : list Z := str "usage: %s INPUT" ++ [10; 0].
Definition A_FMT_usage : Z := 0x106f6.    
Definition FMT_cannot_open : list Z := str "cli: cannot open %s" ++ [10; 0].
Definition A_FMT_cannot_open : Z := 0x10da4.    
Definition FMT_read_error : list Z := str "cli: read error on %s" ++ [10; 0].
Definition A_FMT_read_error : Z := 0x10db9.    
Definition FMT_too_big : list Z := str "cli: input >= %u bytes, refused" ++ [10; 0].
Definition A_FMT_too_big : Z := 0x10b2d.    
Definition STR_pass : list Z := str "pass" ++ [0].
Definition A_STR_pass : Z := 0x10bd5.    
Definition STR_FAIL : list Z := str "FAIL" ++ [0].
Definition A_STR_FAIL : Z := 0x106bd.    
Definition STR_zlib : list Z := str "zlib" ++ [0].
Definition A_STR_zlib : Z := 0x10540.    
Definition STR_trunc : list Z := str " trunc" ++ [0].
Definition A_STR_trunc : Z := 0x10dd0.    
Definition STR_empty : list Z := str "" ++ [0].
Definition A_STR_empty : Z := 0x10007.    



Example pieces_usage_ex : printf_pieces FMT_usage [PA_s (str "prog")] = Some (pieces_usage (str "prog"), 18).
Proof. vm_compute. reflexivity. Qed.
Example pieces_allocs_ex : printf_pieces FMT_allocs [PA_u 12] = Some ([str "allocs n="; []; []; str "12"; [10]], 12).
Proof. vm_compute. reflexivity. Qed.
Example pieces_expect_alloc_ex :
  printf_pieces FMT_expect_alloc [PA_lu 3; PA_lu 18446744073709551615; PA_s (str "FAIL")]
  = Some ([str "expect alloc want="; []; []; str "3"; str " got="; []; []; str "18446744073709551615"; str " "; []; []; str "FAIL"; [10]], 50).
Proof. vm_compute. reflexivity. Qed.
Example pieces_expect_digest_ex :
  option_map (fun pr => (List.concat (fst pr), snd pr)) (printf_pieces FMT_expect_digest [PA_lu 0xcbf29ce484222325; PA_lu 0; PA_s (str "pass")])
  = Some (str "expect digest want=cbf29ce484222325 got=0000000000000000 pass" ++ [10], 62).
Proof. vm_compute. reflexivity. Qed.
Example pieces_summary_ex :
  option_map (fun pr => (List.concat (fst pr), snd pr))
    (printf_pieces FMT_summary [PA_s (str "zlib"); PA_u 1; PA_lu 0; PA_lu 0; PA_lu 0; PA_lu 0; PA_lu 0; PA_lu 0; PA_lu 0; PA_lu 14695981039346656037])
  = Some (str "zlib rep=1 steps=0 ok=0 err=0 skip=0 chk=0 fail=0 out=0 digest=cbf29ce484222325" ++ [10], 80).
Proof. vm_compute. reflexivity. Qed.
Example pieces_report_ex :
  option_map (fun pr => (List.concat (fst pr), snd pr)) (printf_pieces FMT_report [PA_s (str "  msg"); PA_i (-3); PA_lu 7; PA_lu 255])
  = Some (str "  msg rc=-3 n=7 h=00000000000000ff" ++ [10], 35).
Proof. vm_compute. reflexivity. Qed.
Example pieces_ld_08lx_ex :
  option_map (fun pr => (List.concat (fst pr), snd pr)) (printf_pieces (str "m=%ld x=%08lx" ++ [0]) [PA_li (-1); PA_lu 4096])
  = Some (str "m=-1 x=00001000", 15).
Proof. vm_compute. reflexivity. Qed.
