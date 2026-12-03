(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/leptonica/colorfill_fuzzer/proofs/lib/K5/A08/I_vsnw2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 129 of its 223 lines of code are new or changed and 115 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_ubsan_halts_any_exit/GzFPB/A/I_snpw.v of this fuzz target, with its module paths changed; 3 of its 223 lines of code are new or changed and 3 lines of the source are left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import I_pck I_pcrr I_pcbits I_pcseg I_pchead I_pcfmt I_vprintfw I_vsnw I_vsnw2.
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



Notation ISNP_DEPTH := 4576 (only parsing).


Lemma sw_ro_split1 : forall (m : mem) A c cs, ro_cells bsegs m A (c :: cs) ->
  ro_cells bsegs m A [c] /\ ro_cells bsegs m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs [[W1 W2] B]. cbn [cells_bytes] in B. apply bytes_at_app in B as [B1 B2].
  split; [split; [split; [exact W1 | exact I] | cbn [cells_bytes]; rewrite app_nil_r; exact B1]|].
  split; [exact W2|]. rewrite cbytes_length in B2 by exact W1. exact B2.
Qed.




Definition pcom_silent (lo A usp : Z) (a3 : word) (m : mem) : Prop :=
  forall (m1 : mem) ra gp tp t0 t1 t2 s0 s1 a0 a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : fcsr0),
    munch [(usp - ISNP_DEPTH, usp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> stk bsegs m1 lo (usp + -2256) ->
    ro_cells bsegs m1 (usp + -40) [C8 a3] ->
    evt bsegs (pcom_post ra (Z_to_bv 64 (usp + -2256)) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m1)
      (MS (mkR ra (Z_to_bv 64 (usp + -2256)) gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 A) (Z_to_bv 64 (usp + -40)) a3' a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x4a1a4) fc None m1 (seg_rom bsegs)).

Section WithRIP.
Hypothesis RIP : rip_stmt.


Definition isnpA_post (usp D n A : Z) (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3 a4 a5 a6 a7 : word) (F : bvmap 5 word) (fc : fcsr0)
    (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (m' : mem) (t0 t1 t2 a4' a5' a6' a7' t3 t4 t5 t6 : word) (j0 j48 j8 junk : list byte),
    ms' = MS (mkR (Z_to_bv 64 0x4adb4) (Z_to_bv 64 (usp + -2256)) gp tp t0 t1 t2 (Z_to_bv 64 (usp + -96)) (Z_to_bv 64 A)
                  (Z_to_bv 64 D) (Z_to_bv 64 n) (Z_to_bv 64 A) (Z_to_bv 64 (usp + -40)) a4' a5' a6' a7' (Z_to_bv 64 D) (Z_to_bv 64 n)
                  (Z_to_bv 64 0x1638a8) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0xc1444) fc None m' (seg_rom bsegs)
    /\ munch [(usp - ISNP_DEPTH, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (usp + -2256)
    /\ rw_cells bsegs m' (usp + -96) [CB 8 j0; C8 (Z_to_bv 64 (usp + -40)); C8 s2; C8 s1; C8 s0; C8 ra; CB 8 j48; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]
    /\ rw_cells bsegs m' (usp + -192) [C8 (Z_to_bv 64 (usp + -40)); C8 (Z_to_bv 64 (usp + -40)); CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3;
                                       C8 (Z_to_bv 64 D); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 A); C8 (Z_to_bv 64 0x4b168)]
    /\ rw_cells bsegs m' (usp + -2256) [CB 2064 junk].



Definition isnp_ret (usp r : Z) (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR ra (Z_to_bv 64 usp) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 r) a1' a2' a3' a4' a5' a6' a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ munch [(usp - 2336, usp)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo usp.


Lemma isnp_epi : forall (usp r lo : Z) (j0 j48 j8 junk : list byte)
    (ra' ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s0' s1' s2' s3' s4' s5' s6' s7' s8 s9 s10 s11 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
     VAw VA1 VA2 x0 x1 x2 w3 w4 w5 w6 w7 : word) F (fc : fcsr0) (m0 m : mem),
  stk bsegs m lo (usp + -2256) -> usp <= 2^47 -> 0 <= lo -> lo <= usp - 2336 ->
  rw_cells bsegs m (usp + -96) [CB 8 j0; C8 VAw; C8 s2; C8 s1; C8 s0; C8 ra; CB 8 j48; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7] ->
  rw_cells bsegs m (usp + -192) [C8 VA1; C8 VA2; CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 x2; C8 x1; C8 x0; C8 (Z_to_bv 64 0x4b168)] ->
  rw_cells bsegs m (usp + -2256) [CB 2064 junk] ->
  munch [(usp - 2336, usp)] m0 m -> wmono bsegs m0 m -> mem_inv bsegs m ->
  evt bsegs (isnp_ret usp r ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m0)
    (MS (mkR ra' (Z_to_bv 64 (usp + -2256)) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7
             s2' s3' s4' s5' s6' s7' s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4ae1c) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros ST SPH LO0 LO FRs FRt FRb MU WM MI.
  assert (EU : bv_unsigned (Z_to_bv 64 usp) = usp) by (apply unsigned_lit; lia).
  assert (EU96 : bv_unsigned (Z_to_bv 64 (usp + -96)) = usp + -96) by (apply unsigned_lit; lia).
  assert (EU2256 : bv_unsigned (Z_to_bv 64 (usp + -2256)) = usp + -2256) by (apply unsigned_lit; lia).
  zhide.
  lstep.
  release_frame FRb ST (usp + -192).
  do 11 lstep.
  release_frame FRt ST (usp + -96).
  replace (ret_pc (Z_to_bv 64 0x4b168)) with (Z_to_bv 64 0x4b168) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  do 6 lstep.
  release_frame FRs ST usp.
  apply evt_done. unfold isnp_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ST].
Qed.


Lemma isnp_walkC : forall (usp D n r lo : Z) (j0 j48 j8 junk : list byte)
    (ra' ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s1' s4' s5' s6' s7' s8 s9 s10 s11 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
     VAw VA1 VA2 x0 x1 x2 w3 w4 w5 w6 w7 : word) F (fc : fcsr0) (m : mem),
  stk bsegs m lo (usp + -2256) -> lo <= usp - 2336 -> kHighShadowEnd + 8 <= lo -> usp <= 2^47 ->
  rw_cells bsegs m (usp + -96) [CB 8 j0; C8 VAw; C8 s2; C8 s1; C8 s0; C8 ra; CB 8 j48; C8 w3; C8 w4; C8 w5; C8 w6; C8 w7] ->
  rw_cells bsegs m (usp + -192) [C8 VA1; C8 VA2; CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 x2; C8 x1; C8 x0; C8 (Z_to_bv 64 0x4b168)] ->
  rw_cells bsegs m (usp + -2256) [CB 2064 junk] ->
  - 2^31 <= r < 2^31 -> 0 <= n < 2^31 -> 0 <= D -> D + n < 2^47 ->
  (forall n', 1 <= n' <= n -> chk_ok m D n') -> m2s_cells m -> mem_inv bsegs m ->
  evt bsegs (isnp_ret usp r ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra' (Z_to_bv 64 (usp + -2256)) gp tp t0 t1 t2 (Z_to_bv 64 (usp + -96)) s1' (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 D) (Z_to_bv 64 n) s4' s5' s6' s7' s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4adb4) fc None m (seg_rom bsegs)).
Proof using RIP.
  intros until m. intros ST LO LOLO SPH FRs FRt FRb RR NH D0 DH CHK M2S MI.
  unfold kHighShadowEnd in LOLO.
  pose proof (munch_refl [(usp - 2336, usp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 usp) = usp) by (apply unsigned_lit; lia).
  assert (EU2256 : bv_unsigned (Z_to_bv 64 (usp + -2256)) = usp + -2256) by (apply unsigned_lit; lia).
  assert (EUn : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  assert (EUd : bv_unsigned (Z_to_bv 64 D) = D) by (apply unsigned_lit; lia).
  assert (ESr : bv_signed (Z_to_bv 64 r) = r).
  { rewrite Z_to_bv_signed. apply bv_swrap_small. change (bv_half_modulus 64) with (2^63). lia. }
  zhide.
  lstep.
  destruct (Z_lt_le_dec r 0) as [RNEG|RPOS].
  -
    if_true.
    eapply (isnp_epi usp r lo j0 j48 j8 junk); first [exact ST | exact FRs | exact FRt | exact FRb | exact MU | exact WM | exact MI | lia].
  - if_false.
    assert (EUr : bv_unsigned (Z_to_bv 64 r) = r) by (apply unsigned_lit; lia).
    lstep. lstep. lstep.
    assert (CHKEPI : forall n', 1 <= n' <= n ->
      evt bsegs (isnp_ret usp r ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
        (MS (mkR ra' (Z_to_bv 64 (usp + -2256)) gp tp t0 t1 t2 (Z_to_bv 64 (usp + -96)) (Z_to_bv 64 n') (Z_to_bv 64 r)
                 (Z_to_bv 64 (18446744073709551615 - D)) a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 D) (Z_to_bv 64 n) s4' (Z_to_bv 64 (usp + -2256)) s6' s7' s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x4add4) fc None m (seg_rom bsegs))).
    { intros n' Hn'.
      replace (Z_to_bv 64 (usp + -2256)) with (Z_to_bv 64 (usp + -96 + -2160)) by (f_equal; lia).
      eapply evt_cut.
      { apply (ivsn_chk RIP (usp + -96) D n n' r);
          first [ (replace (usp + -96 + -2160) with (usp + -2256) by lia; exact ST) | exact (CHK n' Hn') | exact M2S | exact MI | lia | (unfold kHighShadowEnd; lia) ]. }
      cbv beta. intros ms' P. unfold ivsn_pre_epi in P.
      destruct P as (m1 & ra1 & u0 & u1 & u2 & u3 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u4 & u5 & u6 & u7 & u8 & u9 & u10 & u11 & -> & MU1 & WM1 & MI1 & ST1).
      pose proof (rw_cells_transport bsegs _ _ _ _ _ FRs MU1 WM1 ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as FRs1.
      pose proof (rw_cells_transport bsegs _ _ _ _ _ FRt MU1 WM1 ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as FRt1.
      pose proof (rw_cells_transport bsegs _ _ _ _ _ FRb MU1 WM1 ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as FRb1.
      assert (MU2 : munch [(usp - 2336, usp)] m m1)
        by (eapply munch_weaken; [| exact MU1]; unfold sub_fp; intros ?x ?Hx; cbn [outside] in *; lia).
      replace (Z_to_bv 64 (usp + -96 + -2160)) with (Z_to_bv 64 (usp + -2256)) by (f_equal; lia).
      replace (usp + -96 + -2160) with (usp + -2256) in ST1 by lia.
      eapply (isnp_epi usp r lo j0 j48 j8 junk); first [exact ST1 | exact FRs1 | exact FRt1 | exact FRb1 | exact MU2 | exact WM1 | exact MI1 | lia]. }
    destruct (Z_le_gt_dec (r + 1) n) as [FIT|TRUNC].
    +
      rewrite (bv_swrap_small 32 (r + 1)) by (change (bv_half_modulus 32) with (2^31); lia).
      assert (EUr1 : bv_unsigned (Z_to_bv 64 (r + 1)) = r + 1) by (apply unsigned_lit; lia).
      if_true.
      lstep. lstep. rewrite (lxor_ones64 D) by lia.
      assert (EUnd : bv_unsigned (Z_to_bv 64 (18446744073709551615 - D)) = 18446744073709551615 - D) by (apply unsigned_lit; lia).
      lstep. lstep. lstep. if_true.
      apply (CHKEPI (r + 1)). lia.
    +
      assert (EA : n < bv_unsigned (Z_to_bv 64 (bv_swrap 32 (r + 1)))).
      { destruct (Z.eq_dec (r + 1) 2147483648) as [E|E].
        - rewrite E. change (bv_unsigned (Z_to_bv 64 (bv_swrap 32 2147483648))) with 18446744071562067968. lia.
        - rewrite (bv_swrap_small 32 (r + 1)) by (change (bv_half_modulus 32) with (2^31); lia). rewrite unsigned_lit by lia. lia. }
      if_cases K; [exfalso; apply negb_true_iff in K; unfold bv_ltu in K; apply Z.ltb_ge in K; rewrite EUn in K; lia|]. clear K.
      lstep. rewrite (lxor_ones64 D) by lia.
      assert (EUnd : bv_unsigned (Z_to_bv 64 (18446744073709551615 - D)) = 18446744073709551615 - D) by (apply unsigned_lit; lia).
      lstep. lstep. lstep. if_false.
      destruct (Z.eq_dec n 0) as [N0|N0].
      * subst n. lstep. lstep. lstep. if_true. lstep. if_false. lstep.
        eapply (isnp_epi usp r lo j0 j48 j8 junk); first [exact ST | exact FRs | exact FRt | exact FRb | exact MU | exact WM | exact MI | lia].
      * apply (CHKEPI n). lia.
Qed.
End WithRIP.
