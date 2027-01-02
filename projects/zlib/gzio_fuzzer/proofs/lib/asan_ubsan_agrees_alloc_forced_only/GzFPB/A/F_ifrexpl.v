(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/I_pcrr.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 155 of its 204 lines of code are new or changed and 216 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_ubsan_halts_any_exit/GzFPB/A/F_ifrexpl.v of this fuzz target, with its module paths changed; 1 of its 204 lines of code is new or changed and 1 line of the source is left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Lib Require Import ImageA SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P Require Import Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import R_small R_m2s R_thread I_consts I_qck X_atexit D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import I_ikit F_achk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModelF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPB.A Require Import F_frexpl F_fpA_kit F_ifrexpl_iface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.



Lemma ifx_lo64_range : forall x, 0 <= lo64 x < 2^64.
Proof. intros. unfold lo64, wrap64, ONES64. rewrite land_W64. apply Z.mod_pos_bound. lia. Qed.
Lemma ifx_hi64_range : forall x, 0 <= hi64 x < 2^64.
Proof. intros. unfold hi64, wrap64, ONES64. rewrite land_W64. apply Z.mod_pos_bound. lia. Qed.
Lemma ifx_ulit_lo64 : forall x, bv_unsigned (Z_to_bv 64 (lo64 x)) = lo64 x.
Proof. intros. apply unsigned_lit. apply ifx_lo64_range. Qed.
Lemma ifx_ulit_hi64 : forall x, bv_unsigned (Z_to_bv 64 (hi64 x)) = hi64 x.
Proof. intros. apply unsigned_lit. apply ifx_hi64_range. Qed.
Lemma ifx_hi64_pair : forall x, hi64 (lo64 x + 2^64 * hi64 x) = hi64 x.
Proof. intros. apply hi64_words; [apply ifx_lo64_range | apply ifx_hi64_range]. Qed.
Lemma ifx_lo64_pair : forall x, lo64 (lo64 x + 2^64 * hi64 x) = lo64 x.
Proof. intros. apply lo64_words. apply ifx_lo64_range. Qed.
Lemma ifx_f128_le_pair : forall a b, f128_le (lo64 a + 2^64 * hi64 a) b = f128_le a b.
Proof. intros. unfold f128_le. rewrite !ifx_lo64_pair, !ifx_hi64_pair. reflexivity. Qed.


Lemma ifx_al8 : forall p, 0 <= p < 2^47 ->
  Z.land (Z.land (SHB + Z.shiftr p 3) 18446744073709551615) 18446744073709551608 = al8 (shad p).
Proof.
  intros p Hp. unfold al8, shad, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.mod_small by (Z.div_mod_to_equations; lia).
  rewrite land_m8' by (Z.div_mod_to_equations; lia). f_equal. f_equal. lia.
Qed.


Lemma ifx_loop : forall (k : nat) (c e : Z) (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F (fc : fcsr0) (m : mem),
  e - c = Z.of_nat (S k) -> 0 <= c -> e < 2^64 ->
  (forall x, c <= x < e -> exists b, bytes_at bsegs m x [b]) -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (a2' a3' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 e) (Z_to_bv 64 e) a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 0x491f8) fc None m (seg_rom bsegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 e) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x491e8) fc None m (seg_rom bsegs)).
Proof.
  induction k as [|k IH]; intros c e ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    Hk Hc He HB MI.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 lstep. lstep. if_false.
    apply evt_done. do 2 eexists. replace e with (c + 1) by lia. reflexivity.
  - destruct (HB c ltac:(lia)) as (b & Hb). pose proof (ro_C1_of_bytes m c b Hb) as CB0.
    pose proof (munch_refl [] m) as MU. pose proof (wmono_refl bsegs m) as WM.
    assert (EUc : bv_unsigned (Z_to_bv 64 c) = c) by (apply unsigned_lit; lia).
    assert (EUe : bv_unsigned (Z_to_bv 64 e) = e) by (apply unsigned_lit; lia).
    assert (EUc1 : bv_unsigned (Z_to_bv 64 (c + 1)) = c + 1) by (apply unsigned_lit; lia).
    do 3 lstep. lstep. if_true.
    apply (IH (c + 1) e); [lia| lia| lia| intros x Hx; apply HB; lia| assumption].
Qed.


Lemma ifx_tail : forall (q P X E : Z) (rest : list cell) (junk : list byte)
    (ra' ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s4' s5' s6' s7 s8 s9 s10 s11 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m0 m : mem),
  stk bsegs m (q - IFX_DEPTH) (q + -2144) ->
  rw_cells bsegs m (q + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells bsegs m (q + -2144) [CB 2080 junk] ->
  rw_cells bsegs m P (C4 (Z_to_bv 64 E) :: rest) ->
  (P + 4 + Z.of_nat (cells_size rest) <= q - IFX_DEPTH \/ q <= P) -> IFX_DEPTH <= q < 2^63 -> 0 <= P < 2^64 ->
  (Z.land (Z.shiftr (hi64 X) 48) 0x7fff <> 0 \/ f128_le X F128_ZERO = 0) ->
  frx_cell m -> munch [(q - IFX_DEPTH, q)] m0 m -> wmono bsegs m0 m -> mem_inv bsegs m ->
  evt bsegs (frexpl_postq ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P (lo64 X + 2^64 * hi64 X) E rest m0)
    (MS (mkR ra' (Z_to_bv 64 (q + -2144)) gp tp t0 t1 t2 (Z_to_bv 64 q) (Z_to_bv 64 P) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 (hi64 X)) (Z_to_bv 64 (lo64 X)) s4' s5' s6' s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x490e0) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros ST FRh FRb CE SEP QR PR PRE FRX MU0 WM0 MI.
  unfold frx_cell in FRX.
  assert (Eq : bv_unsigned (Z_to_bv 64 q) = q) by (apply unsigned_lit; lia).
  assert (Eqs : bv_unsigned (Z_to_bv 64 (q + -2144)) = q + -2144) by (apply unsigned_lit; lia).
  assert (Ep : bv_unsigned (Z_to_bv 64 P) = P) by (apply unsigned_lit; lia).
  pose proof (rw_cells_bound _ _ _ _ CE) as BR. cbn [cells_size csize] in BR.
  pose proof (munch_refl [(q - IFX_DEPTH, q)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  do 5 lstep. lstep.
  apply (proj1 (rw_cells_app bsegs _ _ [_] _)) in CE. destruct CE as [CE CR]. cbn [cells_size csize Nat.add] in CR.
  change (Z.of_nat 4) with 4 in CR.
  destruct (stk_split bsegs m (q - IFX_DEPTH) (q + -2176) (q + -2144) ST ltac:(lia)) as (STa & STb).
  eapply evt_cut.
  { eapply (frexpl_spec (Z_to_bv 64 0x490f8) (Z_to_bv 64 (q + -2144))); rewrite ?Eqs, ?Ep, ?ifx_ulit_lo64, ?ifx_ulit_hi64.
    - replace (q + -2144 - 32) with (q + -2176) by lia. exact STb.
    - exact MI.
    - exact CE.
    - lia.
    - lia.
    - cbv zeta. rewrite ifx_hi64_pair, ifx_f128_le_pair. exact PRE. }
  intros ms' Q. unfold frexpl_post in Q. rewrite !Eqs, !Ep, !ifx_ulit_lo64, !ifx_ulit_hi64 in Q.
  destruct Q as (x' & e' & t0' & t1' & t2' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU1 & WM1 & MI' & ST' & CE' & HF).
  replace (q + -2144 - 32) with (q + -2176) in * by lia.
  pose proof (rw_cells_transport bsegs _ _ _ _ _ FRh MU1 WM1 ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as FRh1.
  pose proof (rw_cells_transport bsegs _ _ _ _ _ FRb MU1 WM1 ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as FRb1.
  pose proof (rw_cells_transport bsegs _ _ _ _ _ CR MU1 WM1 ltac:(cbn [disjoint_from]; lia)) as CR1.
  pose proof (stk_transport_disjoint bsegs _ _ _ _ _ STa MU1 WM1 ltac:(cbn [disjoint_from]; lia)) as STa1.
  pose proof (stk_merge bsegs m' _ _ _ STa1 ST' ltac:(lia)) as ST1.
  assert (MU2 : munch [(q - IFX_DEPTH, q); (P, P + 4)] m0 m').
  { apply (munch_trans _ m0 m m'); [eapply munch_weaken; [| exact MU0]; unfold sub_fp; intros ?x ?Hx; cbn [outside] in *; lia|].
    eapply munch_weaken; [| exact MU1]. unfold sub_fp; intros ?x ?Hx; cbn [outside] in *; lia. }
  pose proof (wmono_trans _ _ _ _ WM0 WM1) as WM2.
  clear MU WM FRh FRb CR STa STb ST MI FRX CE MU0 WM0 STa1 ST'.
  replace (ret_pc (Z_to_bv 64 0x490f8)) with (Z_to_bv 64 0x490f8) by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  pose proof (munch_refl [(q - IFX_DEPTH, q); (P, P + 4)] m') as MU. pose proof (wmono_refl bsegs m') as WM.
  lstep.
  release_frame FRb1 ST1 (q + -64).
  do 9 lstep.
  release_frame FRh1 ST1 q.
  lstep.
  apply evt_done. unfold frexpl_postq. exists x', e'. repeat (lazymatch goal with |- ex _ => eexists end).
  split; [reflexivity|]. split; [exact MU2|]. split; [exact WM2|]. split; [exact MI'|]. split; [exact ST1|]. split; [| exact HF].
  apply (proj2 (rw_cells_app bsegs _ _ [_] _)). split; [exact CE'|]. cbn [cells_size csize Nat.add]. change (Z.of_nat 4) with 4. exact CR1.
Qed.

Theorem ifrexpl_proof : rip_stmt -> ifrexpl_stmt.
Proof.
  intros RIP. unfold ifrexpl_stmt. intros until rest. intros ST MI CE SEP QR PR PRE LOLO CHK IC FRX.
  unfold kHighShadowEnd in LOLO. unfold frx_cell in FRX.
  destruct IC as (_ & _ & ICS & M2S). destruct ICS as (_ & _ & _ & _ & _ & AI & _).
  pose proof (chkr_chk_ok _ _ _ CHK) as CHK0. pose proof CHK0 as (_ & _ & RO0).
  pose proof M2S as (G1 & SHC & HME).
  destruct (RO0 ltac:(lia)) as (RIM & _).
  assert (PH : P + 12 <= 2^47) by (unfold region_in_mem, kLowMemEnd, kHighMemEnd in RIM; lia).
  pose proof (munch_refl [(q - IFX_DEPTH, q)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (Eq : bv_unsigned (Z_to_bv 64 q) = q) by (apply unsigned_lit; lia).
  assert (Eqs : bv_unsigned (Z_to_bv 64 (q + -2144)) = q + -2144) by (apply unsigned_lit; lia).
  assert (Ep : bv_unsigned (Z_to_bv 64 P) = P) by (apply unsigned_lit; lia).
  carve_frame 64%nat ST. rename FR into FRh.
  carve_frame 2080%nat ST. rename FR into FRb.
  apply (rw_cells_split_CB bsegs _ _ [] 64 _ [] [8; 8; 8; 8; 8; 8; 8; 8]%nat) in FRh; [| reflexivity].
  cbn [mk_CB_cells app] in FRh.
  xsteps_to 0x5f72c%Z.
  call try_init_spec; [exact AI | rewrite Eqs; exact ST | rewrite Eqs; lia | lia | assumption |].
  rename POST into ST. rewrite Eqs in ST.
  lstep. if_false.
  do 3 lstep. lstep. if_false.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (CHK1 : chk_ok mm P 4) by
      (eapply chk_ok_agree; [exact CHK0 | lia | lia | apply (agree_of_munch _ _ _ _ MU); intros ?x ?Hx; cbn [outside]; unfold SHB in *; lia]) end.
  destruct CHK1 as (AC & QW & RO).
  destruct (QW ltac:(lia)) as (w1 & w2 & W1 & W2).
  do 10 lstep.
  rewrite (ifx_al8 P), (ifx_al8 (P + 3)) by lia.
  replace (P + 4 - 1) with (P + 3) in W2 by lia.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (TAIL : forall (ra1 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s4' s5' s6' t3' t4' t5' t6' : word),
      evt bsegs (frexpl_postq ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P (lo64 X + 2^64 * hi64 X) E rest m)
        (MS (mkR ra1 (Z_to_bv 64 (q + -2144)) gp tp t0' t1' t2' (Z_to_bv 64 q) (Z_to_bv 64 P) a0' a1' a2' a3' a4' a5' a6' a7'
                 (Z_to_bv 64 (hi64 X)) (Z_to_bv 64 (lo64 X)) s4' s5' s6' s7 s8 s9 s10 s11 t3' t4' t5' t6')
            F (Z_to_bv 64 0x490e0) fc None mm (seg_rom bsegs)));
    [ intros; eapply (ifx_tail q P X E rest); first [exact ST | exact FRh | exact FRb | exact CE | exact SEP | exact PRE | exact FRX | exact MU | exact WM | assumption | lia] |];
    assert (RIPT : forall (ra1 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s4' s5' s6' t3' t4' t5' t6' : word),
      evt bsegs (frexpl_postq ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P (lo64 X + 2^64 * hi64 X) E rest m)
        (MS (mkR ra1 (Z_to_bv 64 (q + -2144)) gp tp t0' t1' t2' (Z_to_bv 64 q) (Z_to_bv 64 P) a0' a1' a2' a3' a4' a5' a6' a7'
                 (Z_to_bv 64 (hi64 X)) (Z_to_bv 64 (lo64 X)) s4' s5' s6' s7 s8 s9 s10 s11 t3' t4' t5' t6')
            F (Z_to_bv 64 0x49200) fc None mm (seg_rom bsegs))) end.
  { intros.
    lstep. lstep. lstep.
    pose proof RIP as RIPs. unfold rip_stmt in RIPs.
    call RIPs; [reflexivity| reflexivity| exact AC| lia| exact RIM| exact (conj G1 (conj SHC HME))| rewrite Eqs; exact ST| rewrite Eqs; lia
               | unfold kHighShadowEnd in *; lia | assumption|].
    lazymatch goal with H : stk bsegs _ _ (bv_unsigned (Z_to_bv 64 _)) |- _ => rewrite Eqs in H; rename H into ST1 end.
    lstep. if_true.
    eapply (ifx_tail q P X E rest); first [exact ST1 | exact FRh | exact FRb | exact CE | exact SEP | exact PRE | exact FRX | exact MU | exact WM | assumption | lia]. }
  lstep. lstep. lstep. lstep.
  if_cases K; [| apply TAIL].

  clear K. unfold SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  replace (2147450880 + (P + 3) / 8) with ((P + 3) / 8 + 2147450880) by lia.
  replace (2147450880 + P / 8) with (P / 8 + 2147450880) by lia.
  pose proof (acc_shadow_bytes _ P 4 AC ltac:(lia) ltac:(lia)) as SB. unfold shad, SHB in SB.
  replace (P + 4 - 1) with (P + 3) in SB by lia.
  destruct (SB ((P + 3) / 8 + 2147450880)) as (bl & BL); [Z.div_mod_to_equations; lia|].
  pose proof (ro_C1_of_bytes _ _ _ BL) as CL.
  assert (EUa : bv_unsigned (Z_to_bv 64 ((P + 3) / 8 + 2147450880)) = (P + 3) / 8 + 2147450880) by (apply unsigned_lit; Z.div_mod_to_equations; lia).
  assert (EUb : bv_unsigned (Z_to_bv 64 (P / 8 + 2147450880)) = P / 8 + 2147450880) by (apply unsigned_lit; Z.div_mod_to_equations; lia).
  do 6 lstep. lstep.
  if_cases K2.
  -
    lstep. lstep. if_cases K3; [apply TAIL | apply RIPT].
  - zify_cond K2.
    eapply evt_cut.
    { eapply (ifx_loop (Z.to_nat ((P + 3) / 8 + 2147450880 - (P / 8 + 2147450880) - 1))).
      - rewrite Nat2Z.inj_succ, Z2Nat.id by (Z.div_mod_to_equations; lia). lia.
      - Z.div_mod_to_equations; lia.
      - Z.div_mod_to_equations; lia.
      - intros y Hy. apply SB. Z.div_mod_to_equations; lia.
      - assumption. }
    intros ms' (a2' & a3' & ->).
    lstep. lstep. if_cases K3; [apply TAIL | apply RIPT].
Qed.
