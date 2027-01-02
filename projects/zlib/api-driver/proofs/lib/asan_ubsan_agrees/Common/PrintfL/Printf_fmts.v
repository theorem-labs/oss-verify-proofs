(* [comment removed for export]





 *)
From Stdlib Require Import ZArith List Lia Bool String Ascii.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** the bytes of the format strings (each with its NUL) and their addresses (P = U) *)
Definition FMT_snap_digest : list Z := str "snap digest=%016llx steps=%lu ok=%lu err=%lu skip=%lu last=%d live=%u" ++ [10; 0].
Definition A_FMT_snap_digest : Z := 0x10fb3.   (* 71 bytes *)
Definition FMT_snap_slot_noser : list Z := str "snap slot=%d kind=%d ser=-" ++ [10; 0].
Definition A_FMT_snap_slot_noser : Z := 0x104cc.   (* 28 bytes *)
Definition FMT_snap_slot : list Z := str "snap slot=%d kind=%d ser=%lu/%016llx%s" ++ [10; 0].
Definition A_FMT_snap_slot : Z := 0x10595.   (* 40 bytes *)
Definition FMT_expect_short : list Z := str "expect short sub=- FAIL" ++ [10; 0].
Definition A_FMT_expect_short : Z := 0x10f9a.   (* 25 bytes *)
Definition FMT_allocs : list Z := str "allocs n=%u" ++ [10; 0].
Definition A_FMT_allocs : Z := 0x10c22.   (* 13 bytes *)
Definition FMT_expect_digest_short : list Z := str "expect digest short FAIL" ++ [10; 0].
Definition A_FMT_expect_digest_short : Z := 0x10eea.   (* 26 bytes *)
Definition FMT_expect_digest : list Z := str "expect digest want=%016llx got=%016llx %s" ++ [10; 0].
Definition A_FMT_expect_digest : Z := 0x10b4e.   (* 43 bytes *)
Definition FMT_expect_count_short : list Z := str "expect count short FAIL" ++ [10; 0].
Definition A_FMT_expect_count_short : Z := 0x10814.   (* 25 bytes *)
Definition FMT_expect_count_unknown : list Z := str "expect count sel=%u unknown FAIL" ++ [10; 0].
Definition A_FMT_expect_count_unknown : Z := 0x10938.   (* 34 bytes *)
Definition FMT_expect_count : list Z := str "expect count sel=%u want=%lu got=%lu %s" ++ [10; 0].
Definition A_FMT_expect_count : Z := 0x10f04.   (* 41 bytes *)
Definition FMT_expect_last_short : list Z := str "expect last short FAIL" ++ [10; 0].
Definition A_FMT_expect_last_short : Z := 0x10bbd.   (* 24 bytes *)
Definition FMT_expect_last_unknown : list Z := str "expect last want=%u unknown FAIL" ++ [10; 0].
Definition A_FMT_expect_last_unknown : Z := 0x103b6.   (* 34 bytes *)
Definition FMT_expect_last : list Z := str "expect last want=%u got=%d %s" ++ [10; 0].
Definition A_FMT_expect_last : Z := 0x10545.   (* 31 bytes *)
Definition FMT_expect_live_short : list Z := str "expect live short FAIL" ++ [10; 0].
Definition A_FMT_expect_live_short : Z := 0x10d15.   (* 24 bytes *)
Definition FMT_expect_live_range : list Z := str "expect live kind=%u range FAIL" ++ [10; 0].
Definition A_FMT_expect_live_range : Z := 0x1082d.   (* 32 bytes *)
Definition FMT_expect_live : list Z := str "expect live kind=%u want=%u got=%u %s" ++ [10; 0].
Definition A_FMT_expect_live : Z := 0x10306.   (* 39 bytes *)
Definition FMT_expect_slot_short : list Z := str "expect slot short FAIL" ++ [10; 0].
Definition A_FMT_expect_slot_short : Z := 0x10564.   (* 24 bytes *)
Definition FMT_expect_slot_range : list Z := str "expect slot slot=%u range FAIL" ++ [10; 0].
Definition A_FMT_expect_slot_range : Z := 0x10a0f.   (* 32 bytes *)
Definition FMT_expect_slot : list Z := str "expect slot slot=%u want=%u got=%d %s" ++ [10; 0].
Definition A_FMT_expect_slot : Z := 0x10901.   (* 39 bytes *)
Definition FMT_expect_obj_short : list Z := str "expect obj short FAIL" ++ [10; 0].
Definition A_FMT_expect_obj_short : Z := 0x105f7.   (* 23 bytes *)
Definition FMT_expect_obj_range : list Z := str "expect obj slot=%u range FAIL" ++ [10; 0].
Definition A_FMT_expect_obj_range : Z := 0x10c2f.   (* 31 bytes *)
Definition FMT_expect_obj_dead : list Z := str "expect obj slot=%u dead FAIL" ++ [10; 0].
Definition A_FMT_expect_obj_dead : Z := 0x1042c.   (* 30 bytes *)
Definition FMT_expect_obj_kind : list Z := str "expect obj slot=%u want kind=%u got kind=%d FAIL" ++ [10; 0].
Definition A_FMT_expect_obj_kind : Z := 0x10a2f.   (* 50 bytes *)
Definition FMT_expect_obj_unsupported : list Z := str "expect obj slot=%u kind=%u unsupported FAIL" ++ [10; 0].
Definition A_FMT_expect_obj_unsupported : Z := 0x10a61.   (* 45 bytes *)
Definition FMT_expect_obj : list Z := str "expect obj slot=%u kind=%u want=%lu/%016llx got=%lu/%016llx%s %s" ++ [10; 0].
Definition A_FMT_expect_obj : Z := 0x1032d.   (* 66 bytes *)
Definition FMT_expect_alloc_short : list Z := str "expect alloc short FAIL" ++ [10; 0].
Definition A_FMT_expect_alloc_short : Z := 0x1057c.   (* 25 bytes *)
Definition FMT_expect_alloc : list Z := str "expect alloc want=%lu got=%lu %s" ++ [10; 0].
Definition A_FMT_expect_alloc : Z := 0x10727.   (* 34 bytes *)
Definition FMT_expect_unknown : list Z := str "expect unknown sub=%u FAIL" ++ [10; 0].
Definition A_FMT_expect_unknown : Z := 0x103d8.   (* 28 bytes *)
Definition FMT_expect_unreached : list Z := str "expect unreached n=%lu budget=%lu FAIL" ++ [10; 0].
Definition A_FMT_expect_unreached : Z := 0x10a8e.   (* 40 bytes *)
Definition FMT_summary : list Z := str "%s rep=%u steps=%lu ok=%lu err=%lu skip=%lu chk=%lu fail=%lu out=%lu digest=%016llx" ++ [10; 0].
Definition A_FMT_summary : Z := 0x109ba.   (* 85 bytes *)
Definition FMT_report : list Z := str "%s rc=%d n=%lu h=%016llx" ++ [10; 0].
Definition A_FMT_report : Z := 0x108e7.   (* 26 bytes *)
Definition FMT_usage : list Z := str "usage: %s INPUT" ++ [10; 0].
Definition A_FMT_usage : Z := 0x106f6.   (* 17 bytes *)
Definition FMT_cannot_open : list Z := str "cli: cannot open %s" ++ [10; 0].
Definition A_FMT_cannot_open : Z := 0x10da4.   (* 21 bytes *)
Definition FMT_read_error : list Z := str "cli: read error on %s" ++ [10; 0].
Definition A_FMT_read_error : Z := 0x10db9.   (* 23 bytes *)
Definition FMT_too_big : list Z := str "cli: input >= %u bytes, refused" ++ [10; 0].
Definition A_FMT_too_big : Z := 0x10b2d.   (* 33 bytes *)
Definition STR_pass : list Z := str "pass" ++ [0].
Definition A_STR_pass : Z := 0x10bd5.   (* 5 bytes *)
Definition STR_FAIL : list Z := str "FAIL" ++ [0].
Definition A_STR_FAIL : Z := 0x106bd.   (* 5 bytes *)
Definition STR_zlib : list Z := str "zlib" ++ [0].
Definition A_STR_zlib : Z := 0x10540.   (* 5 bytes *)
Definition STR_trunc : list Z := str " trunc" ++ [0].
Definition A_STR_trunc : Z := 0x10dd0.   (* 7 bytes *)
Definition STR_empty : list Z := str "" ++ [0].
Definition A_STR_empty : Z := 0x10007.   (* 1 bytes *)

(** smoke tests of the extended model on DSL formats (right-hand sides first obtained by vm_compute, and equal to
    what C's printf prints for these arguments) *)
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
