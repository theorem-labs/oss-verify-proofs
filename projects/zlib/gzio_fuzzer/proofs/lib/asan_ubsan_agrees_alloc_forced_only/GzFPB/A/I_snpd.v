(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/colorfill_fuzzer/proofs/lib/K5/A08/I_pcdzu.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 128 of its 231 lines of code are new or changed and 43 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzFPB/A/I_snpd.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import ImageA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P Require Import Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import R_small R_thread I_qck X_atexit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import D_kit I_pck I_pcbits I_pcseg I_pcdint I_pcmsg.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof. intros k x r Hk H. exists (x / k)%Z. rewrite <- H. apply Z.div_mod. lia. Qed.
Local Ltac zlit x := lazymatch x with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end.
Local Ltac zget_mod t :=
  lazymatch type of t with
  | (?x mod ?k = ?r)%Z => let H' := fresh "Hzm" in pose proof t as H'
  | ?A /\ ?B => first [ zget_mod constr:(proj1 t) | zget_mod constr:(proj2 t) ]
  end.
Local Ltac zhide :=
  repeat match goal with
  | H : context [(?x mod ?k)%Z] |- _ => zlit x; zlit k; let v := eval cbv in (x mod k)%Z in change (x mod k)%Z with v in H
  end;
  repeat match goal with
  | H : (?x mod ?k = ?r)%Z |- _ =>
      let q := fresh "zq" in let Hq := fresh "Hzq" in
      destruct (zal_ex k x r (eq_refl : (0 < k)%Z) H) as [q Hq]; change (zal k x r) in H
  | H : context [(?x mod ?k = ?r)%Z] |- _ =>
      lazymatch type of H with (_ mod _ = _)%Z => fail | _ => idtac end;
      (try zget_mod H); change (x mod k = r)%Z with (zal k x r) in H
  end;
  repeat match goal with
  | H : context [(2 ^ ?k)%Z] |- _ => let T := type of H in zify_arith_prop T;
      let v := eval cbv in (2 ^ k)%Z in lazymatch v with Zpos _ => change (2 ^ k)%Z with v in H end
  end.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call bsegs m mm MU WM end end.




Lemma fgvs_int4_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (c qa lo : Z),
  a0 = Z_to_bv 64 c -> a1 = Z_to_bv 64 qa -> a2 = Z_to_bv 64 1 -> (c = 100 \/ c = 105 \/ c = 117 \/ c = 120) ->
  bytes_at bsegs m qa [z8] -> bv_unsigned sp <= qa < 2^64 ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 -> mem_inv bsegs m ->
  evt bsegs (frame_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 4 [(bv_unsigned sp - 32, bv_unsigned sp)] lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4d368) fc None m (seg_rom bsegs)).
Proof.
  intros until lo. intros -> -> -> CC QAb QA0 ST LO SPH MI.
  pose proof (ro_C1_of_bytes m qa z8 QAb) as QA. clear QAb.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(usp - 32, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 usp) = usp) by (apply unsigned_lit; lia).
  assert (EUq : bv_unsigned (Z_to_bv 64 qa) = qa) by (apply unsigned_lit; lia).
  carve_frame 32%nat ST.
  do 12 lstep.
  destruct CC as [-> | [-> | [-> | ->]]].
  all: call internal_strchr_spec; [reflexivity| reflexivity| lia| apply cstr_s_dioux; assumption| assumption|].
  all: match goal with |- context [strchr_res ?a ?c ?l] => let v := eval vm_compute in (strchr_res a c l) in change (strchr_res a c l) with v end.
  all: lstep; if_false.
  all: lstep; lstep; lstep; lstep; if_true.
  all: lstep; if_true.
  all: do 6 lstep.
  all: release_frame FR ST usp.
  all: lstep.
  all: apply evt_done; unfold frame_post; do 15 eexists; split; [rewrite ESP; reflexivity|].
  all: rewrite EU; split; [assumption|]; split; [assumption|]; split; [assumption| exact ST].
Qed.




Lemma fgvs_flt_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (qa lo : Z),
  a0 = Z_to_bv 64 102 -> a1 = Z_to_bv 64 qa -> a2 = Z_to_bv 64 1 ->
  bytes_at bsegs m qa [z8] -> bv_unsigned sp <= qa < 2^64 ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> bv_unsigned sp < 2^63 -> mem_inv bsegs m ->
  evt bsegs (frame_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 8 [(bv_unsigned sp - 32, bv_unsigned sp)] lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4d368) fc None m (seg_rom bsegs)).
Proof.
  intros until lo. intros -> -> -> QAb QA0 ST LO SPH MI.
  pose proof (ro_C1_of_bytes m qa _ QAb) as QA. clear QAb.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(usp - 32, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 usp) = usp) by (apply unsigned_lit; lia).
  assert (EUq : bv_unsigned (Z_to_bv 64 qa) = qa) by (apply unsigned_lit; lia).
  carve_frame 32%nat ST.
  zhide.
  do 12 lstep.
  call internal_strchr_spec; [reflexivity| reflexivity| lia| apply cstr_s_dioux; assumption| assumption|].
  match goal with |- context [strchr_res ?a ?c ?l] => let v := eval vm_compute in (strchr_res a c l) in change (strchr_res a c l) with v end.
  lstep; if_true.
  do 4 lstep.
  call internal_strchr_spec; [reflexivity| reflexivity| lia| apply cstr_s_flt; assumption| assumption|].
  match goal with |- context [strchr_res ?a ?c ?l] => let v := eval vm_compute in (strchr_res a c l) in change (strchr_res a c l) with v end.
  lstep; if_false.
  do 4 lstep. if_false.
  lstep. if_true.
  lstep. if_true.
  do 6 lstep.
  release_frame FR ST usp.
  lstep.
  apply evt_done; unfold frame_post; do 15 eexists; split; [rewrite ESP; reflexivity|].
  rewrite EU; split; [assumption|]; split; [assumption|]; split; [assumption| exact ST].
Qed.


Local Ltac fold_b2z :=
  repeat match goal with
  | |- context [Z.b2z (?a <? ?b)] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.b2z (a <? b)) in change (Z.b2z (a <? b)) with v
  end.
Local Ltac ystep := xstep; fold_b2z; fold_closed_in_goal.
Local Ltac ysteps_to p := repeat (tryif at_pc p then fail else ystep).




Lemma pcom_dintl_spec : forall (q p ap c lo : Z)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  sp = Z_to_bv 64 (q + -2240) -> s0 = Z_to_bv 64 q -> s2 = Z_to_bv 64 10 -> s3 = Z_to_bv 64 p -> s4 = Z_to_bv 64 86697 ->
  s5 = Z_to_bv 64 ap -> s7 = Z_to_bv 64 9 -> s8 = Z_to_bv 64 (q + -2184) -> s10 = Z_to_bv 64 (-1) -> s11 = Z_to_bv 64 37 ->
  (c = 100 \/ c = 105 \/ c = 117 \/ c = 120) ->
  bytes_at bsegs m p (zb8 [37; c; 0]) -> rw_cells bsegs m (q + -2216) DIR0 ->
  stk bsegs m lo (q + -2240) -> lo <= q + -2320 -> p + 3 <= lo -> q <= 2^47 -> 0 <= ap < 2^63 ->
  mem_inv bsegs m ->
  evt bsegs (pcl_post q (p + 2) (ap + 8) gp tp s0 s2 s4 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4a2e4) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros -> -> -> -> -> -> -> -> -> -> CC BY DIR ST LO PLO QH AP MI.
  apply dir0_split in DIR. unfold DIRS in DIR. cbn [repeat] in DIR.
  pose proof (bytes_at_bound _ _ _ _ BY) as PB. cbn [length zb8 map] in PB.
  unfold zb8 in BY. cbn [map] in BY.
  pose proof (bytes_at_nth1 bsegs m p _ 0 _ BY eq_refl) as B0. pose proof (bytes_at_nth1 bsegs m p _ 1 _ BY eq_refl) as B1.
  pose proof (bytes_at_nth1 bsegs m p _ 2 _ BY eq_refl) as B2. clear BY.
  change (Z.of_nat 0) with 0 in B0. change (Z.of_nat 1) with 1 in B1. change (Z.of_nat 2) with 2 in B2. rewrite Z.add_0_r in B0.
  apply ro_C1_of_bytes in B0. apply ro_C1_of_bytes in B1. apply ro_C1_of_bytes in B2.
  pose proof (munch_refl [(q + -2320, q + -2240); (q + -2216, q + -2176)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUp : bv_unsigned (Z_to_bv 64 p) = p) by (apply unsigned_lit; lia).
  assert (EUq : bv_unsigned (Z_to_bv 64 (q + -2184)) = q + -2184) by (apply unsigned_lit; lia).
  assert (EUs : bv_unsigned (Z_to_bv 64 (q + -2240)) = q + -2240) by (apply unsigned_lit; lia).
  assert (EUn : bv_unsigned (Z_to_bv 8 0) = 0) by reflexivity.
  destruct CC as [-> | [-> | [-> | ->]]].
  zhide.
  all: xsteps_to 0x69b5c%Z.
  all: strchr_call.
  all: xsteps_to 0x69b5c%Z.
  all: strchr_call.
  all: xsteps_to 0x69b5c%Z.
  all: strchr_call.
  all: xsteps_to 0x4d368%Z.
  all: call fgvs_int4_spec;
    [ reflexivity | reflexivity | reflexivity
    | first [left; reflexivity | right; left; reflexivity | right; right; left; reflexivity | right; right; right; reflexivity]
    | eapply (cells_byte _ _ _ 34%nat z8); [exact DIR | reflexivity | lia] | rewrite EUs; lia | rewrite EUs; exact ST | rewrite EUs; lia | rewrite EUs; lia
    | assumption | ].
  all: xsteps_to 0x69b5c%Z.
  all: strchr_call.
  all: xsteps_to 0x4aa90%Z.
  all: rewrite EUs in POST.
  all: apply rw_forget in DIR; cbn [cells_size csize Nat.add] in DIR.
  all: apply evt_done; unfold pcl_post; do 19 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact POST| eexists; exact DIR].
Qed.


Lemma pcom_dfltl_spec : forall (q p ap lo : Z)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  sp = Z_to_bv 64 (q + -2240) -> s0 = Z_to_bv 64 q -> s2 = Z_to_bv 64 10 -> s3 = Z_to_bv 64 p -> s4 = Z_to_bv 64 86697 ->
  s5 = Z_to_bv 64 ap -> s7 = Z_to_bv 64 9 -> s8 = Z_to_bv 64 (q + -2184) -> s10 = Z_to_bv 64 (-1) -> s11 = Z_to_bv 64 37 ->
  bytes_at bsegs m p (zb8 [37; 102; 0]) -> rw_cells bsegs m (q + -2216) DIR0 ->
  stk bsegs m lo (q + -2240) -> lo <= q + -2320 -> p + 3 <= lo -> q <= 2^47 -> 0 <= ap < 2^63 ->
  mem_inv bsegs m ->
  evt bsegs (pcl_post q (p + 2) (ap + 8) gp tp s0 s2 s4 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4a2e4) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros -> -> -> -> -> -> -> -> -> -> BY DIR ST LO PLO QH AP MI.
  apply dir0_split in DIR. unfold DIRS in DIR. cbn [repeat] in DIR.
  pose proof (bytes_at_bound _ _ _ _ BY) as PB. cbn [length zb8 map] in PB.
  unfold zb8 in BY. cbn [map] in BY.
  pose proof (bytes_at_nth1 bsegs m p _ 0 _ BY eq_refl) as B0. pose proof (bytes_at_nth1 bsegs m p _ 1 _ BY eq_refl) as B1.
  pose proof (bytes_at_nth1 bsegs m p _ 2 _ BY eq_refl) as B2. clear BY.
  change (Z.of_nat 0) with 0 in B0. change (Z.of_nat 1) with 1 in B1. change (Z.of_nat 2) with 2 in B2. rewrite Z.add_0_r in B0.
  apply ro_C1_of_bytes in B0. apply ro_C1_of_bytes in B1. apply ro_C1_of_bytes in B2.
  pose proof (munch_refl [(q + -2320, q + -2240); (q + -2216, q + -2176)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EUp : bv_unsigned (Z_to_bv 64 p) = p) by (apply unsigned_lit; lia).
  assert (EUq : bv_unsigned (Z_to_bv 64 (q + -2184)) = q + -2184) by (apply unsigned_lit; lia).
  assert (EUs : bv_unsigned (Z_to_bv 64 (q + -2240)) = q + -2240) by (apply unsigned_lit; lia).
  assert (EUn : bv_unsigned (Z_to_bv 8 0) = 0) by reflexivity.
  zhide.
  xsteps_to 0x69b5c%Z. strchr_call.
  xsteps_to 0x69b5c%Z. strchr_call.
  xsteps_to 0x69b5c%Z. strchr_call.
  xsteps_to 0x4d368%Z.
  call fgvs_flt_spec;
    [ reflexivity | reflexivity | reflexivity
    | eapply (cells_byte _ _ _ 34%nat z8); [exact DIR | reflexivity | lia] | rewrite EUs; lia | rewrite EUs; exact ST | rewrite EUs; lia | rewrite EUs; lia
    | assumption | ].
  xsteps_to 0x69b5c%Z. strchr_call.
  xsteps_to 0x4aa90%Z.
  rewrite EUs in POST.
  apply rw_forget in DIR; cbn [cells_size csize Nat.add] in DIR.
  apply evt_done; unfold pcl_post; do 19 eexists; split; [reflexivity|].
  split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact POST| eexists; exact DIR].
Qed.





Definition DIRSW : list cell :=
  [CB 4 (repeat z8 4); CB 4 (repeat z8 4); C4 (Z_to_bv 64 (-1)); C4 (Z_to_bv 64 (-1)); CB 8 (repeat z8 8); CB 8 (repeat z8 8);
   CB 1 [z8]; CB 1 [z8]; CB 1 [z8]; CB 1 [z8]; CB 1 [z8]; CB 3 (repeat z8 3)].


