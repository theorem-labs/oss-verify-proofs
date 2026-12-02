(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_fprintf.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 139 of its 155 lines of code are new or changed and 1060 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Prelim Canon Stdio ZApi ZHarness ZInst ZApiC ZHarnessC ZInstC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_unwind_chain RT_iface D_iface D_defs D_kit D_libiface D_clx L_libA I_lift Zlib_iface Zh_kit ZA_ikit Zc_iface Zc_u2walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Ltac ul := cbv beta; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, ZHC_WRAP_STACK, ZA_STACK in *; lia.
Lemma acc_agree_loc : forall (m m' : mem) a n, acc bsegs m a n ->
  agree_on (fun x => shad a <= x <= shad (a + n)) m m' -> acc bsegs m' a n.
Proof.
  intros m m' a n H AG i Hi. destruct (H i Hi) as (b & Hb & Hok). exists b. split; [| exact Hok].
  apply (bytes_at_agree bsegs m m' _ _ Hb). eapply agree_sub; [exact AG|]. intros x Hx. cbn [length] in Hx.
  unfold shad, SHB in *. Z.div_mod_to_equations. lia.
Qed.

Lemma fs_size_pos' : forall k, 0 < fs_size k.
Proof. intros k. unfold fs_size. rewrite Z.shiftl_mul_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k)). nia. Qed.

Lemma length_to_bytes' : forall l, length (to_bytes l) = length l.
Proof. intros l. unfold to_bytes. apply length_map. Qed.


(* a 48-byte wrapper over uncompress2_z.  It checks destLen's
   shadow, hands uncompress2_z stack copies of *destLen (wsp - 32) and of sourceLen (wsp - 40), and writes the copy back
   (Zc_u2walk u2_wW0 / u2_wW1).  So runcompress2_cpsA is called with the stack cells, s0 = &destLen (below sp: the
   frame-pointer chain stops, fp_stop), and the fuzzer's cell PL is written once, after the call.  1.3.1's 16-byte
   frame walks (unc_pro_walk / unc_ret_walk) are gone. *)

Section Unc.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis U2 : runcompress2_cpsA RT.

Theorem runcompress_of_u2 : runcompress_cpsA RT.
Proof using AF U2.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m U dlen PL C slen
    src uc uout ulen rc lo FDO MST -> -> -> -> TP U2P BU ZL U0 INU LU BC FB LC C0 INC SEP DL SL ENV CH LMAX CRED.
  intros T c Hc Hk. unfold zlength in ZL, LC.
  pose proof ENV as (ART0 & MI0 & ST0 & LOW & LOR & SPT & SPA & SP0 & FRL).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP in Hc.
  assert (LR0 : forall p k, In (p, k) (rt_live RT Σ) -> 0 < p /\ p + k <= rt_sp0 RT Σ - STACK_WIN)
    by (intros p k Hin; pose proof (af_live_range RT AF Σ m p k ART0 Hin) as (X1 & X2 & _); exact (conj X1 X2)).
  assert (FRB : forall f k, In (f, k) (rt_frames RT Σ) -> 0 < f /\ f + fs_size k <= rt_sp0 RT Σ - STACK_WIN)
    by (intros f k Hin; pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (X1 & X2 & _); exact (conj X1 X2)).
  (* the fuzzer's destLen cell: in a fake frame below lo, its shadow byte 0 *)
  pose proof LU as (PLC & PL8 & PLACC & (f & k & Hin & Hf1 & Hf2)).
  pose proof (FRB f k Hin) as [Ff1 Ff2]. pose proof (fs_size_pos' k) as FSK.
  pose proof (acc_granule0 m PL PL8 PLACC) as PSH0.
  assert (PLS : ro_cells bsegs m (shad PL) [C1 (Z_to_bv 8 0)]).
  { split; [cbn; split; [| exact I]| cbn [cells_bytes cbytes]; rewrite app_nil_r; exact PSH0]. pose proof (proj1 PSH0). lia. }
  assert (SRP : 2147450880 <= shad PL) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  assert (SRQ : shad PL + 1 <= usp - 48) by (unfold shad, SHB in *; Z.div_mod_to_equations; ul).
  assert (U32 : 0 <= dlen < 2^64) by (pose proof (LR0 U dlen INU); destruct DL; ul).
  assert (S32 : 0 <= slen < 2^64) by (destruct INC as (pq & kq & INq & Q1 & Q2); pose proof (LR0 pq kq INq); destruct SL; ul).

  (* the wrapper's entry, to the call of uncompress2_z *)
  pose proof (u2_wW0 usp lo U PL C dlen slen ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m ST0 ltac:(ul) ltac:(ul) ltac:(ul) SPA (af_client_consts RT AF Σ m ART0) MI0
                ltac:(lia) ltac:(ul) PL8 ltac:(left; ul) ltac:(left; exact SRQ) U32 S32 PLC PLS) as W1.
  to_cps RT AF W1 c Hc Σ MST.
  intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & j0 & a4' & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1').
  clear Hc1.
  assert (AGS1 : agree_on (fun x => ~ (usp - 48 <= x < usp)) m m1) by (apply (agree_of_munch _ _ _ _ MU1); intros x Hx; cbn; split; [exact Hx| exact I]).
  assert (CLF : forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> ~ (usp - 48 <= x < usp)).
  { intros x [Hx|[Hx|[(p & q & Hin' & Hx)|[(g & q & Hin' & Hx)|(g & q & Hin' & Hx)]]]].
    - lia.
    - pose proof (client_static_range x Hx). ul.
    - pose proof (LR0 p q Hin'). ul.
    - pose proof (FRB g q Hin'). pose proof (fs_size_pos' q). ul.
    - pose proof (FRB g q Hin'). pose proof (fs_size_pos' q). unfold shad, SHB in Hx. ul. }
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp + -48) ART0); [ul| | exact WM1]. intros a Ha. apply AGS1. intros Hin'. apply Ha. left. ul. }
  apply (proj1 (rw_cells_app m1 (usp + -48) [CB 8 j0] _)) in FR1. destruct FR1 as (FJ0 & FR1).
  apply (proj1 (rw_cells_app m1 _ [C8 (wz slen)] _)) in FR1. destruct FR1 as (FPS & FR1).
  apply (proj1 (rw_cells_app m1 _ [C8 (wz dlen)] _)) in FR1. destruct FR1 as (FPL & FRT).
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ mk_CB_cells length] in FPS, FPL, FRT.
  replace (usp + -48 + 8) with (usp + -40) in FPS by lia.
  replace (usp + -48 + 8 + 8) with (usp + -32) in FPL by lia.
  replace (usp + -48 + 8 + 8 + 8) with (usp + -24) in FRT by lia.
  assert (EU48 : bv_unsigned (wz (usp + -48)) = usp + -48) by (apply unsigned_lit; ul).
  assert (PLC1 : rw_cells bsegs m1 PL [C8 (wz dlen)]).
  { apply (rw_cells_agree bsegs m m1 _ _ PLC); [| exact WM1]. eapply agree_sub; [exact AGS1|]. intros x Hx. cbn in Hx. ul. }
  assert (PLS1 : ro_cells bsegs m1 (shad PL) [C1 (Z_to_bv 8 0)]).
  { apply (ro_cells_agree bsegs m m1 _ _ PLS). eapply agree_sub; [exact AGS1|]. intros x Hx. cbn in Hx. ul. }

  (* uncompress2_z on the two stack copies *)
  apply (U2 Σ PMc (wz U2W_RA) (wz (usp + -48)) gp tp t0 t1 t2 (wz PL) (wz (shad PL)) (wz U) (wz (usp + -32)) (wz C) (wz (usp + -40))
            a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 U dlen (usp + -32) C slen (usp + -40) src uc uout ulen rc lo
            FDO MST eq_refl eq_refl eq_refl eq_refl TP eq_refl U2P); try assumption.
  - apply (bytes_at_agree bsegs m m1 _ _ BU). eapply agree_sub; [exact AGS1|]. intros x Hx. pose proof (LR0 U dlen INU) as HU. rewrite length_to_bytes' in Hx. clear - Hx ZL HU LOW LOR SP0. ul.
  - apply (bytes_at_agree bsegs m m1 _ _ BC). eapply agree_sub; [exact AGS1|]. intros x Hx. destruct INC as (p & q & Hin' & H1 & H2). pose proof (LR0 p q Hin') as HP.
    rewrite length_to_bytes', LC in Hx. clear - Hx H1 H2 HP LOW LOR SP0. ul.
  - apply Z.mod_divide; [lia|]. apply Z.mod_divide in SPA; [| lia]. destruct SPA as (q & Hq). exists (2 * q - 5). lia.
  - rewrite EU48. lia.
  - ul.
  - apply Z.mod_divide; [lia|]. apply Z.mod_divide in SPA; [| lia]. destruct SPA as (q & Hq). exists (2 * q - 4). lia.
  - rewrite EU48. lia.
  - ul.
  - lia.
  - split; [exact ART1|]. split; [exact MI1|]. split; [rewrite EU48; exact ST1|]. split; [exact LOW|]. split; [rewrite EU48; ul|].
    split; [rewrite EU48; ul|]. split; [rewrite EU48; apply Z.mod_divide; [lia|]; apply Z.mod_divide in SPA; [| lia]; destruct SPA as (q & Hq); exists (q - 3); lia|].
    split; [rewrite EU48; lia| exact FRL].
  - left. rewrite EU48. rewrite unsigned_lit by ul. ul.
  -
    intros cf2 (Σ2 & slen' & Hc2 & LV2 & FRS2 & SP2 & CR2).
    destruct (ASTA_unpack RT Σ2 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & ST2) & PRES2 & BU2 & LUO & ULR & PL2 & PS2) & Hc2').
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & ->).
    rewrite EU48 in ST2, PRES2.
    rewrite (ret_pc_even U2W_RA) in Hc2' by (unfold U2W_RA; lia).
    (* the wrapper's frame and the fuzzer's cell survive uncompress2_z (its footprint is U and the two copies) *)
    assert (KEEP2 : forall a : word, (usp + -48 <= bv_unsigned a < usp + -40 \/ usp + -24 <= bv_unsigned a < usp) -> m2 a = m1 a).
    { intros a Ha. apply PRES2; [left; clear - Ha SPT; ul|]. cbn [outside]. pose proof (LR0 U dlen INU) as HU.
      clear - Ha HU LOW LOR SP0. ul. }
    assert (FJ2 : rw_cells bsegs m2 (usp + -48) [CB 8 j0]).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ FJ0). intros a Ha. cbn in Ha. apply KEEP2. lia. }
    assert (FRT2 : rw_cells bsegs m2 (usp + -24) [C8 s1; C8 s0; C8 ra]).
    { apply (rw_cells_agree_nw bsegs m1 m2 _ _ FRT). intros a Ha. cbn in Ha. apply KEEP2. lia. }
    assert (FR2 : rw_cells bsegs m2 (usp + -48) [CB 8 j0; C8 (wz slen'); C8 (wz ulen); C8 s1; C8 s0; C8 ra]).
    { apply (proj2 (rw_cells_app m2 (usp + -48) [CB 8 j0] _)). split; [exact FJ2|].
      apply (proj2 (rw_cells_app m2 _ [C8 (wz slen')] _)). split; [cbn; replace (usp + -48 + 8) with (usp + -40) by lia; exact PS2|].
      apply (proj2 (rw_cells_app m2 _ [C8 (wz ulen)] _)). split; [cbn; replace (usp + -48 + 8 + 8) with (usp + -32) by lia; exact PL2|].
      cbn. replace (usp + -48 + 8 + 8 + 8) with (usp + -24) by lia. exact FRT2. }
    (* the stack up to usp, for rt_after_f *)
    pose proof (stk_release bsegs m2 lo (usp + -48) _ ST2 FR2 ltac:(ul)) as STc. cbn [cells_size csize Nat.add] in STc.
    lazymatch type of STc with stk _ _ _ ?h => replace h with usp in STc by lia end.
    pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & _ & _ & FAPU). specialize (FAPU U dlen INU).
    pose proof (proj1 (af_fshadow_apart RT AF Σ m f k ART0 Hin) U dlen INU) as FSHU.
    assert (SHF1 : shad f <= shad PL) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
    assert (SHF2 : shad PL + 1 <= shad (f + fs_size k)) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
    assert (OUTPL : forall a : word, PL <= bv_unsigned a < PL + 8 \/ shad PL <= bv_unsigned a < shad PL + 1 -> m2 a = m1 a).
    { intros a Ha. apply PRES2.
      - destruct Ha as [Ha|Ha]; [right; right; right; left; exists f, k; split; [exact Hin| lia]
                               | right; right; right; right; exists f, k; split; [exact Hin| lia]].
      - cbn [outside]. clear - Ha FAPU FSHU SHF1 SHF2 Ff1 Ff2 Hf1 Hf2 LOW LOR SP0 SPT SRQ. ul. }
    assert (PLC2 : exists v, rw_cells bsegs m2 PL [C8 v]).
    { exists (wz dlen). apply (rw_cells_agree_nw bsegs m1 m2 _ _ PLC1). intros a Ha. cbn in Ha. apply OUTPL. left. lia. }
    assert (PLS2 : ro_cells bsegs m2 (shad PL) [C1 (Z_to_bv 8 0)]).
    { apply (ro_cells_agree bsegs m1 m2 _ _ PLS1). intros a Ha. cbn in Ha. apply OUTPL. right. lia. }
    (* the wrapper's return *)
    pose proof (u2_wW1 usp PL (wz ulen) (wz U2W_RA) gp tp u0 u1 u2 (wint rc) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                  (wz slen') s1 s0 ra j0 F' fc' m2 ltac:(ul) ltac:(lia) ltac:(ul) ltac:(left; ul)
                  ltac:(pose proof (af_frames_hi RT AF Σ m f k ART0 Hin) as FHI; clear - FHI Hf1 Hf2 Ff1 FSK; unfold shad, SHB; destruct FHI; [left| right]; Z.div_mod_to_equations; lia) FR2 PLC2 PLS2 MI2) as W3.
    to_cps RT AF W3 cf2 Hc2' Σ2 MST.
    intros cf3 Hc3. destruct (ASTA_unpack RT Σ2 _ _ cf3 Hc3) as (ms3 & (m3 & RS3 & MU3 & WM3 & MI3 & PL3) & Hc3').
    assert (AG3 : agree_on (fun x => ~ (PL <= x < PL + 8)) m2 m3) by (apply (agree_of_munch _ _ _ _ MU3); intros x Hx; cbn; split; [exact Hx| exact I]).
    assert (ART3 : ART RT Σ2 m3).
    { apply (af_frame RT AF Σ2 m2 m3 usp ART2); [rewrite SP2; ul| | exact WM3]. intros a Ha. apply AG3. intros Hin'. apply Ha.
      rewrite LV2, FRS2. right; right; right; left. exists f, k. split; [exact Hin| lia]. }
    apply Hk. exists Σ2. split; [| split; [exact LV2| split; [exact FRS2| split; [exact SP2| exact CR2]]]].
    apply (ASTA_conseq RT Σ2 _ _ _ cf3 Hc3'). intros ms <-. exists m3. split.
    { rewrite ESP. exact RS3. }
    split; [split; [exact ART3| split; [exact MI3| ]]|].
    { apply (stk_agree bsegs m2 m3 lo usp STc); [eapply agree_sub; [exact AG3|]; intros x Hx; cbn beta in Hx; ul| exact WM3]. }
    split. { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (HoU & HoP & _).
             rewrite (AG3 a HoP). rewrite (PRES2 a).
             - apply AGS1. exact (CLF _ Ha).
             - apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) usp (rt_live RT Σ) (rt_frames RT Σ) (usp + -48) _ Ha); [intros e He; exact He| intros e He; exact He| clear; lia].
             - cbn [outside]. pose proof (CLF _ Ha) as X. split; [exact HoU|]. split; [clear - X; lia|]. split; [clear - X; lia| exact I]. }
    split; [apply (bytes_at_agree bsegs m2 m3 _ _ BU2); eapply agree_sub; [exact AG3|]; intros x Hx; cbv beta in Hx |- *; pose proof (LR0 U dlen INU) as HU;
            rewrite length_to_bytes' in Hx; pose proof (zstore_length uout uc 0) as ZSL; unfold zlength in ZSL; clear - Hx HU ZSL ZL FAPU Hf1 Hf2 FSK; lia|].
    split; [exact LUO|]. split; [exact ULR| exact PL3].
Qed.

End Unc.
