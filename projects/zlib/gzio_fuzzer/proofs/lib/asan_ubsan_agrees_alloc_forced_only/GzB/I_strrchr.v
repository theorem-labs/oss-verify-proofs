(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_strlen.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 47 of its 152 lines of code are new or changed and 160 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzB/I_strrchr.v of this fuzz target, with its module paths changed. *)
                                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ImageA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_small R_m2s R_thread I_consts I_qck X_atexit. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import IcptSpec. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import D_kit I_ikit I_strnlenw I_strlen I_pck C3_MuslStr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import I_strrchrw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

(* A/I_strlen's context hiding, unchanged *)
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
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.
Local Ltac zidle_nspz H A SP := lazymatch A with context [SP] => fail | _ => zidle1 H end.
Local Ltac zidle_beginz SP n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(SP - n, SP)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nspz H A SP
    | H : ro_cells segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u8arr segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u32arr segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u64arr segs m ?A _ |- _ => zidle_nspz H A SP
    | H : bytes_at segs m ?A _ |- _ => zidle_nspz H A SP
    | H : u8ro segs m ?A _ |- _ => zidle_nspz H A SP
    end
  end.

(* the interceptor's 2144-byte frame, then REAL(strrchr)'s 2256 (its frame and the strlen interceptor's) *)
Notation ISTRRCHR_DEPTH := 4400%Z (only parsing).

(* the intercept_strchr flag and the REAL(strrchr) cell *)
Definition srr_cells (m : mem) : Prop :=
  ro_cells bsegs m 0x1639a5 [C1 (Z_to_bv 8 1)] /\ ro_cells bsegs m 0xca790 [C8 (Z_to_bv 64 0xc23d8)].

Section WithRIP.
Hypothesis RIP : rip_stmt.

Definition istrrchr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo P0 : Z) (str : list byte) (c : byte) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (r t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 r a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - ISTRRCHR_DEPTH, bv_unsigned sp)] m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
    /\ memrchr_resA P0 (str ++ [Z_to_bv 8 0]) c r.

Theorem istrrchr_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (s : Z) (str slack : list byte) (c : byte) (lo : Z),
  a0 = Z_to_bv 64 s -> Z.land (bv_unsigned a1) 255 = bv_unsigned c ->
  stk bsegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - ISTRRCHR_DEPTH -> kHighShadowEnd + 8 <= lo -> bv_unsigned sp < 2^63 ->
  0 < s <= 2^47 -> Z.of_nat (length str) < 2^40 -> s + Z.of_nat (length str) + 1 <= 2^47 ->
  bytes_at bsegs m s (str ++ Z_to_bv 8 0 :: slack) -> ~ In (Z_to_bv 8 0) str ->
  (- (s + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack) ->
  (s + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo \/ bv_unsigned sp <= s) ->
  chk_ok m s (Z.of_nat (length str) + 1) -> m2s_cells m -> icells_sn m -> icells_sl m -> srr_cells m -> mem_inv bsegs m ->
  evt bsegs (istrrchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo s str c m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x48154) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until lo. intros -> HC ST LO LOLO SPH S0 L40 SH BUF NZ PAD SEPS CS M2S IC RSL SRC MI.
  unfold kHighShadowEnd in *.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP.
  pose proof (munch_refl [(usp - 4400, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof IC as (G70 & G2 & RM & RS & SHC & AI & ISL). unfold icells_sl in RSL. destruct SRC as (FLG & RSR).
  assert (EU : bv_unsigned (Z_to_bv 64 usp) = usp) by (apply unsigned_lit; lia).
  assert (EUs : bv_unsigned (Z_to_bv 64 s) = s) by (apply unsigned_lit; lia).
  assert (EU2144 : bv_unsigned (Z_to_bv 64 (usp + -2144)) = usp + -2144) by (apply unsigned_lit; lia).
  assert (ED : STRRCHR_DEPTHA = 2256) by reflexivity.
  carve_frame 72%nat ST. rename FR into FRs. carve_frame 2072%nat ST.
  zidle_beginz usp 2144%Z MUz1 WMz1.
  zhide.
  xsteps_to 0x5e81c%Z.
  zidle_end MUz1 WMz1.
  call asan_inited_spec; [exact AI| assumption|].
  xsteps_to 0x5f72c%Z.
  call try_init_spec; [exact AI| rewrite EU2144; exact ST| lia| lia| assumption|].
  lazymatch goal with H : stk bsegs _ lo (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite EU2144 in H; rename H into ST2 end.
  (* the flag test, then internal_strlen *)
  xsteps_to 0x69bfc%Z.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (CS1 : cstr_at mm s str)
      by (split; [| exact NZ];
          refine (proj1 (proj1 (bytes_at_app bsegs mm s (str ++ [Z_to_bv 8 0]) slack) _)); rewrite <- app_assoc; exact BUF)
  end.
  call internal_strlen_spec; [reflexivity| exact CS1| assumption|].
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (CS2 : chk_ok mm s (Z.of_nat (length str) + 1))
      by (apply (chk_ok_agree m mm s _ CS ltac:(lia) ltac:(lia));
          apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn [outside]; split; [lia| exact I]);
    assert (M2S2 : m2s_cells mm) by (destruct M2S as (M1 & M2 & M3); split; [| split];
      [ apply (rw_cells_agree bsegs m mm _ _ M1); [| assumption]; apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn in Hy |- *; lia
      | apply (rw_cells_agree bsegs m mm _ _ M2); [| assumption]; apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn in Hy |- *; lia
      | apply (rw_cells_agree bsegs m mm _ _ M3); [| assumption]; apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn in Hy |- *; lia ]);
    assert (IC2 : icells_sn mm) by (split; [exact G70| split; [exact G2| split; [exact RM| split; [exact RS| split; [exact SHC| split; [exact AI| exact ISL]]]]]])
  end.
  (* READ_RANGE(s, strlen(s) + 1) *)
  call (srr_chk RIP (usp + -2144) s (Z.of_nat (length str))); [exact ST2| lia| unfold kHighShadowEnd; lia| lia| lia| lia| lia
        | exact CS2| exact M2S2| exact IC2| assumption|].
  lazymatch goal with H : stk bsegs _ lo (usp + -2144) |- _ => rename H into ST3 end.
  (* REAL(strrchr)(s, c) *)
  xsteps_to 0xc23d8%Z.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (CS3 : chk_ok mm (bv_unsigned (Z_to_bv 64 s)) (Z.of_nat (length str) + 1))
      by (rewrite EUs; apply (chk_ok_agree m mm s _ CS ltac:(lia) ltac:(lia));
          apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn [outside]; split; [lia| exact I]);
    assert (M2S3 : m2s_cells mm) by (destruct M2S as (M1 & M2 & M3); split; [| split];
      [ apply (rw_cells_agree bsegs m mm _ _ M1); [| assumption]; apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn in Hy |- *; lia
      | apply (rw_cells_agree bsegs m mm _ _ M2); [| assumption]; apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn in Hy |- *; lia
      | apply (rw_cells_agree bsegs m mm _ _ M3); [| assumption]; apply (agree_of_munch _ _ _ _ MU); intros y Hy; cbn in Hy |- *; lia ]);
    assert (IC3 : icells_sn mm) by (split; [exact G70| split; [exact G2| split; [exact RM| split; [exact RS| split; [exact SHC| split; [exact AI| exact ISL]]]]]]);
    assert (BUF3 : bytes_at bsegs mm (bv_unsigned (Z_to_bv 64 s)) (str ++ Z_to_bv 8 0 :: slack)) by (rewrite EUs; exact BUF);
    assert (ST3' : stk bsegs mm lo (bv_unsigned (Z_to_bv 64 (usp + -2144)))) by (rewrite EU2144; exact ST3)
  end.
  call (strrchr_specA RIP);
    [ exact ST3' | exact BUF3 | exact NZ | rewrite EUs; exact PAD | lia | exact HC | lia | unfold kHighShadowEnd; lia | lia
    | lia | lia | lia | exact CS3 | exact M2S3 | exact IC3 | exact RSL | assumption | ].
  lazymatch goal with H : stk bsegs _ lo (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite EU2144 in H; rename H into ST4 end.
  lazymatch goal with H : memrchr_resA _ _ _ _ |- _ => rewrite EUs in H; rename H into RES end.
  do 11 lstep.
  release_frame FR ST4 (usp + -72). release_frame FRs ST4 usp.
  lstep.
  unfold istrrchr_post. sys_finish.
  all: try (rewrite EU; eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia).
  all: try (rewrite EU; assumption).
Qed.

End WithRIP.
