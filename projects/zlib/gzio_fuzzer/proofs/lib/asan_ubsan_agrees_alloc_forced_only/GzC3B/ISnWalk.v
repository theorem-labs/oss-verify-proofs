(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_vprintfw.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 49 of its 106 lines of code are new or changed and 267 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzC3B/ISnWalk.v of this fuzz target, with its module paths changed. *)
                                                  
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import ImageA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P Require Import Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import R_small R_m2s R_thread I_consts I_qck X_atexit D_kit I_ikit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import I_pck I_pcrr I_pcbits I_pcseg I_pchead I_pcfmt I_vprintfw I_vsnw I_vsnw2 I_snpw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

(* I_snpw's local tactic *)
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

(** the five spilled varargs, read only *)
Lemma isnp_slots : forall (m : mem) usp c0 VA s2 s1 s0 ra c6 a3 a4 a5 a6 a7,
  rw_cells bsegs m (usp + -96) [CB 8 c0; C8 VA; C8 s2; C8 s1; C8 s0; C8 ra; CB 8 c6; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
  ro_cells bsegs m (usp + -40) [C8 a3; C8 a4; C8 a5; C8 a6; C8 a7].
Proof.
  intros until a7. intros [H _].
  do 7 (apply sw_ro_split1 in H; destruct H as [_ H]).
  cbn [csize] in H. replace (usp + -96 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8) with (usp + -40) in H by lia.
  exact H.
Qed.

(** printf_common (0x49ec4) inside the snprintf interceptor, with the varargs it spilled at usp - 40 *)
Definition pcom_ok_sn (lo A usp : Z) (a3 a4 a5 a6 a7 : word) (m : mem) : Prop :=
  forall (m1 : mem) ra gp tp t0 t1 t2 s0 s1 a0 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         (F : bvmap 5 word) (fc : fcsr0),
    munch [(usp - ISNP_DEPTH, usp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo (usp + -2256) ->
    ro_cells bsegs m1 (usp + -40) [C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
    evt bsegs (pcom_post ra (Z_to_bv 64 (usp + -2256)) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m1)
      (MS (mkR ra (Z_to_bv 64 (usp + -2256)) gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 A) (Z_to_bv 64 (usp + -40)) a3' a4' a5' a6' a7'
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x4a1a4) fc None m1 (seg_rom bsegs)).

Section WithRIP.
Hypothesis RIP : rip_stmt.

(** the snprintf interceptor (entered by the trampoline 0x470e8) up to REAL vsnprintf (0xbcaa8); I_snpw.isnp_walkA's
    steps *)
Lemma isnp_walkA_g : forall (usp D n A lo : Z)
    ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  stk bsegs m lo usp -> lo <= usp - ISNP_DEPTH -> kHighShadowEnd + 8 <= lo -> usp <= 2^47 -> usp mod 16 = 0 ->
  0 <= D < 2^64 -> 0 <= n < 2^64 -> 0 <= A < 2^64 ->
  pfcells m -> vsncells m -> mem_inv bsegs m ->
  pcom_ok_sn lo A usp a3 a4 a5 a6 a7 m ->
  evt bsegs (isnpA_post usp D n A ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3 a4 a5 a6 a7 F fc lo m)
    (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x473c8) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until m. intros ST LO LOLO SPH S16 D0 N0 A0 PFC VSN MI PCOM.
  unfold kHighShadowEnd in LOLO.
  pose proof (munch_refl [(usp - ISNP_DEPTH, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 usp) = usp) by (apply unsigned_lit; lia).
  assert (EU96 : bv_unsigned (Z_to_bv 64 (usp + -96)) = usp + -96) by (apply unsigned_lit; lia).
  assert (EU2256 : bv_unsigned (Z_to_bv 64 (usp + -2256)) = usp + -2256) by (apply unsigned_lit; lia).
  destruct PFC as (AI & GCF & CPF & RVP & RVF). unfold vsncells in VSN.
  carve_frame 96%nat ST. rename FR into FRs.
  apply (rw_cells_split_CB bsegs _ _ [] 96 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FRs; [| reflexivity].
  cbn [mk_CB_cells app] in FRs.
  zhide.
  xsteps_to 0x5f72c%Z.
  call try_init_spec; [exact AI | rewrite EU96; exact ST | rewrite EU96; lia | lia | assumption |].
  rename POST into ST. rewrite EU96 in ST.
  xsteps_to 0x4ad20%Z.
  carve_frame 96%nat ST. rename FR into FRt.
  carve_frame 2064%nat ST. rename FR into FRb.
  apply (rw_cells_split_CB bsegs _ _ [] 96 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FRt; [| reflexivity].
  cbn [mk_CB_cells app] in FRt.
  xsteps_to 0x5f72c%Z.
  call try_init_spec; [exact AI | rewrite EU2256; exact ST | rewrite EU2256; lia | lia | assumption |].
  rename POST into ST. rewrite EU2256 in ST.
  xsteps_to 0x4a1a4%Z.
  pose proof (isnp_slots _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRs) as SLOTS.
  unfold pcom_ok_sn in PCOM.
  call PCOM; [exact MU | exact WM | assumption | exact ST | exact SLOTS |].
  rename POST into ST. rewrite EU2256 in ST.
  xsteps_to 0xc1444%Z.
  apply evt_done. unfold isnpA_post. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FRs|]. split; [exact FRt| exact FRb].
Qed.
End WithRIP.
