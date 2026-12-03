(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require RuntimeRangesAU ShadowKitA A_zallocA A_hclearA A_u32 A_aefXF A_imemsetXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import TrampSysStmt2SAU FileGetSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteKitP ReadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Local Ltac fix_ret :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia | reflexivity])
  end.

 
Lemma fg_n_eq : forall ab v, 0 <= v < 2 ^ 64 ->
  Z.land (Z.land (bv_unsigned (Z_to_bv 8 (b2z ab)) + -1) 18446744073709551615) (Z.land v 18446744073709551615) =
  if ab then 0 else v.
Proof.
  intros ab v Hv. change 18446744073709551615 with (Z.ones 64).
  destruct ab; cbn [b2z].
  - change (bv_unsigned (Z_to_bv 8 1)) with 1. replace (1 + -1) with 0 by lia. rewrite !Z.land_0_l. reflexivity.
  - change (bv_unsigned (Z_to_bv 8 0)) with 0. replace (0 + -1) with (-1) by lia.
    rewrite Z.land_m1_l, Z.land_comm, !Z.land_ones by lia. rewrite !Z.mod_small by lia. reflexivity.
Qed.

 
Lemma fg_model : forall s cap null,
  sysm_file_get s cap null =
  (if null then 0 else zmin (sysm_file_size s) cap,
   if null then [] else if zmin (sysm_file_size s) cap =? 0 then [] else file_copy_out s 0 (zmin (sysm_file_size s) cap)).
Proof.
  intros s cap null. unfold sysm_file_get, sysm_file_size, zmin.
  set (x := if s_absent s then 0 else s_size s).
  replace (if x >? cap then cap else x) with (if x <? cap then x else cap)
    by (rewrite Z.gtb_ltb; destruct (Z.ltb_spec x cap); destruct (Z.ltb_spec cap x); lia).
  destruct null; reflexivity.
Qed.

 
Lemma fg_bytes_small : forall s n, sys_wf s -> 0 <= n <= 1048576 ->
  map (Z_to_bv 8) (file_copy_out s 0 n) = firstn (Z.to_nat n) (map (Z_to_bv 8) (s_bytes s)).
Proof.
  intros s n WF Hn. unfold file_copy_out, slice, zmin, FILE_MAX.
  replace (0 <? 1048576) with true by reflexivity.
  replace (1048576 - 0 <? n) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite Z.sub_diag. cbn [Z.to_nat repeat skipn]. rewrite app_nil_r, map_firstn'. reflexivity.
Qed.

Lemma fg_bytes_big : forall s n, sys_wf s -> 1048576 < n ->
  map (Z_to_bv 8) (file_copy_out s 0 n) =
  map (Z_to_bv 8) (s_bytes s) ++ repeat (Z_to_bv 8 0) (Z.to_nat (n - 1048576)).
Proof.
  intros s n WF Hn. destruct WF as (LB & _). unfold file_copy_out, slice, zmin, FILE_MAX.
  replace (0 <? 1048576) with true by reflexivity.
  replace (1048576 - 0 <? n) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (1048576 - 0) with 1048576 by reflexivity. change (Z.to_nat 0) with 0%nat. cbn [skipn].
  replace (skipn 0 (s_bytes s)) with (s_bytes s) by reflexivity.
  rewrite firstn_all2 by (rewrite LB; unfold FILE_MAX; apply Nat.le_refl).
  rewrite map_app, map_repeat. reflexivity.
Qed.

 
Lemma fgk_asan_win_sub : forall (m : word -> option byte) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P' n'.
Proof.
  intros m P n P' n' (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) H1 H2 H3.
  split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in *; lia|]. split; [lia|].
  exists RLO, RHI. split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia| exact SW].
Qed.

 
Lemma fgk_win_shad_rng_sub : forall (RNG : footprint) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P' n'.
Proof.
  intros RNG P n P' n' H HP H1 H2 H3. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in *.
  eapply rng_sub; [exact H | |];
    rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.shad_div; Z.div_mod_to_equations; lia.
Qed.

 
Lemma fgk_shz_sub : forall (m : word -> option byte) P len P' len',
  0 <= P -> P <= P' -> 0 < len' -> P' + len' <= P + len -> P + len <= 2 ^ 60 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m P len -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m P' len'.
Proof.
  intros m P len P' len' HP HPP HL' HE HT (r & LOK & U).
  assert (HL : 0 < len) by lia.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz_pos P len HP HL) as NP.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz_pos P' len' ltac:(lia) HL') as NP'.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz_bytes, u8ro, bytes_at, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz in U, NP, NP'.
  rewrite !Z.shiftr_div_pow2 in U, NP, NP' by lia. change (2 ^ 3) with 8 in U, NP, NP'.
  rewrite <- Nat.sub_1_r in U. rewrite length_app, repeat_length in U. cbn [length] in U.
  destruct U as (H0 & H1 & H).
  destruct (Z.eq_dec ((P' + len' - 1) / 8) ((P + len - 1) / 8)) as [E | NE].
  - exists r. split.
    + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz_last_ok in LOK |- *.
      destruct LOK as [R0 | (R1 & R2)]; [left; exact R0 | right; split; [exact R1 |]].
      clear - E R2 HE HL' HP HPP. lia.
    + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz_bytes, u8ro, bytes_at, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite <- Nat.sub_1_r. rewrite length_app, repeat_length. cbn [length].
      split; [lia |]. split; [lia |].
      intros i Hi.
      assert (Jl : (Z.to_nat (P' / 8 - P / 8 + Z.of_nat i) < Z.to_nat ((P + len - 1) / 8 - P / 8 + 1) - 1 + 1)%nat) by lia.
      pose proof (H (Z.to_nat (P' / 8 - P / 8 + Z.of_nat i)) Jl) as Hj. rewrite Z2Nat.id in Hj by lia.
      replace (P' / 8 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB + Z.of_nat i)
        with (P / 8 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB + (P' / 8 - P / 8 + Z.of_nat i)) by lia.
      rewrite Hj.
      destruct (Nat.lt_ge_cases i (Z.to_nat ((P' + len' - 1) / 8 - P' / 8 + 1) - 1)) as [Lt | Ge].
      * rewrite !nth_error_app1 by (rewrite repeat_length; lia).
        rewrite !nth_error_repeat by lia. reflexivity.
      * rewrite !nth_error_app2 by (rewrite repeat_length; lia).
        rewrite !repeat_length.
        replace (Z.to_nat (P' / 8 - P / 8 + Z.of_nat i) - (Z.to_nat ((P + len - 1) / 8 - P / 8 + 1) - 1))%nat
          with 0%nat by lia.
        replace (i - (Z.to_nat ((P' + len' - 1) / 8 - P' / 8 + 1) - 1))%nat with 0%nat by lia.
        reflexivity.
  - exists 0. split; [left; reflexivity |].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz_bytes_zero by lia.
    unfold u8ro, bytes_at, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite repeat_length.
    split; [lia |]. split; [lia |].
    intros i Hi.
    assert (Jl : (Z.to_nat (P' / 8 - P / 8 + Z.of_nat i) < Z.to_nat ((P + len - 1) / 8 - P / 8 + 1) - 1 + 1)%nat) by lia.
    pose proof (H (Z.to_nat (P' / 8 - P / 8 + Z.of_nat i)) Jl) as Hj. rewrite Z2Nat.id in Hj by lia.
    replace (P' / 8 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB + Z.of_nat i)
      with (P / 8 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB + (P' / 8 - P / 8 + Z.of_nat i)) by lia.
    rewrite Hj.
    rewrite nth_error_app1 by (rewrite repeat_length; lia).
    rewrite !nth_error_repeat by lia. reflexivity.
Qed.

 
Lemma fgk_shz_munch : forall W (m m' : word -> option byte) P len, 0 <= P -> 0 < len ->
  (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len) ->
             outside W x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m P len -> munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m' P len.
Proof.
  intros W m m' P len HP HL OUT (r & LOK & U) MU. exists r. split; [exact LOK |].
  unfold u8ro in U |- *. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch psegsAUS W m m'); [exact U | exact MU |].
  intros i Hi. apply OUT.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz_bytes in Hi. rewrite <- Nat.sub_1_r in Hi.
  rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz_pos P len HP HL) as NP. lia.
Qed.

 
Section FP1.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Variable RNG : footprint.
Hypothesis RIMG : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).
 
Variables (buf : word) (k lo SP : Z).
Hypothesis IHI : AddrAUS.img_hi <= lo.
Hypothesis LOS : lo <= SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
Hypothesis HMLS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
Hypothesis S47S : SP <= 2 ^ 47.
Hypothesis RSTKS : rng RNG (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
Hypothesis WSW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG (bv_unsigned buf) k.
Hypothesis RNW : rng RNG (bv_unsigned buf) k.
Hypothesis APS : bv_unsigned buf + k <= SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK \/ SP <= bv_unsigned buf.
Hypothesis RTA : buf_rt_apartA (bv_unsigned buf) k.

Lemma fg_zero_last : forall (Q : machine_state -> Prop) ra gp tp t0 t1 t2 s2 a0 a1 a2 a3 a4 a5 a6 a7
    s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (zs : list byte) (j : Z),
  k - j < 4096 -> 0 <= j < k -> bv_unsigned buf + k <= 2 ^ 64 -> k < 2 ^ 64 ->
  rw_cells psegsAUS m (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) zs] ->
  mem_inv psegsAUS m ->
  stk psegsAUS m lo SP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m (bv_unsigned buf) k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (bv_unsigned buf) k ->
  (forall ra' t0' t1' t2' s2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
     munch [(bv_unsigned buf + j, bv_unsigned buf + k); (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, SP)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) (repeat (Z_to_bv 8 0) (Z.to_nat (k - j)))] ->
     stk psegsAUS m' lo SP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m' SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
     evtF psegsAUS RNG Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0' t1' t2' buf (Z_to_bv 64 k) a0' a1' a2' a3' a4' a5' a6' a7'
                       s2' (Z_to_bv 64 k) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_file_get + 0x98))) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 buf (Z_to_bv 64 j) a0 a1 a2 a3 a4 a5 a6 a7
                    s2 (Z_to_bv 64 k) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_file_get + 0x70))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until j. intros KJ JK KB K64 ZS MI ST SZKs RTs RTIs SZW AWW K.
  pose proof LOS as LOS'; pose proof HMLS as HMLS'; pose proof APS as APS'.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in LOS', HMLS', APS'.
  pose proof AWW as (AMB & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in AMB.
  pose proof RTA as RTA'; unfold buf_rt_apartA, rt_pagesA in RTA'.
  destruct RTA' as [RZ | (RP & RS1 & RS2 & RS3)]; [exfalso; clear - RZ JK; lia |].
  pose proof (bv_unsigned_in_range 64 buf) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 64) with (2 ^ 64) in BR.
  lstep. lstep. lstep. if_cases KC; zify_cond KC.
  all: repeat (rewrite land_ones_id in KC by lia).
  2: { exfalso. lia. }
  lstep. lstep. lstep. lstep.
   
  lazymatch type of ZS with rw_cells _ ?mc ?DST [CB _ ?jk] =>
    assert (SZD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS mc DST (Z.of_nat (Z.to_nat (k - j))))
      by (eapply (fgk_shz_sub mc (bv_unsigned buf) k DST (Z.of_nat (Z.to_nat (k - j))));
          [lia | lia | lia | lia | lia | exact SZW]);
    assert (AWD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mc DST (Z.of_nat (Z.to_nat (k - j))))
      by (eapply (fgk_asan_win_sub mc _ _ DST (Z.of_nat (Z.to_nat (k - j))) AWW); lia);
    assert (WSD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG DST (Z.of_nat (Z.to_nat (k - j))))
      by (eapply (fgk_win_shad_rng_sub RNG _ _ DST (Z.of_nat (Z.to_nat (k - j))) WSW); lia);
    assert (RND : rng RNG DST (Z.of_nat (Z.to_nat (k - j))))
      by (eapply rng_sub; [exact RNW | lia | lia]);
    assert (MAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mc (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)
      by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped mc lo SP); [exact ST | exact IHI | exact LOS | lia]);
    eapply evtF_cut;
    [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_imemsetXF.imemsetA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mc lo SP DST 0 (Z.to_nat (k - j)) jk);
      first [ exact ST | exact IHI | exact ZS | exact SZD | exact AWD | exact RTs | exact RTIs | exact MI
            | exact SZKs | exact MAPS | exact RIMG | exact RND | exact WSD | exact RSTKS | exact HMLS | exact S47S
            | reflexivity | (f_equal; lia) | lia ]
    | ]
  end.
  cbv beta; intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                        & EMS & MU' & WM' & MI' & DC & SZK2 & ST2); subst ms1.
  fix_ret.
  change (0 mod 256) with 0 in DC.
  lstep. lstep. if_cases KX; zify_cond KX.
  all: repeat (rewrite land_ones_id in KX by lia).
  + exfalso. lia.
  + replace (k - j + j) with k by lia.
    eapply K; [| exact WM' | exact MI' | exact DC | exact ST2 | exact SZK2].
    refine (munch_weaken _ _ m m' _ MU'). intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in Hx. cbn [outside] in Hx |- *.
    clear - Hx JK. repeat split; try exact I; lia.
Qed.

Lemma fg_zero_loop : forall (Q : machine_state -> Prop) (nn : nat) ra gp tp t0 t1 t2 s2 a0 a1 a2 a3 a4 a5 a6 a7
    s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (zs : list byte) (j : Z),
  k - j < 4096 * Z.of_nat nn -> 0 <= j < k -> bv_unsigned buf + k <= 2 ^ 64 -> k < 2 ^ 64 ->
  rw_cells psegsAUS m (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) zs] ->
  mem_inv psegsAUS m ->
  stk psegsAUS m lo SP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m (bv_unsigned buf) k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (bv_unsigned buf) k ->
  (forall ra' t0' t1' t2' s2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
     munch [(bv_unsigned buf + j, bv_unsigned buf + k); (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, SP)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     rw_cells psegsAUS m' (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) (repeat (Z_to_bv 8 0) (Z.to_nat (k - j)))] ->
     stk psegsAUS m' lo SP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m' SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK ->
     evtF psegsAUS RNG Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0' t1' t2' buf (Z_to_bv 64 k) a0' a1' a2' a3' a4' a5' a6' a7'
                       s2' (Z_to_bv 64 k) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_file_get + 0x98))) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 buf (Z_to_bv 64 j) a0 a1 a2 a3 a4 a5 a6 a7
                    s2 (Z_to_bv 64 k) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_file_get + 0x70))) fc None m (seg_rom psegsAUS)).
Proof.
  intros Q nn. induction nn as [| nn IH]; intros until j; intros KJ JK KB K64 ZS MI ST SZKs RTs RTIs SZW AWW K.
  { exfalso. cbn [Z.of_nat] in KJ. lia. }
  pose proof LOS as LOS'; pose proof HMLS as HMLS'; pose proof APS as APS'.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in LOS', HMLS', APS'.
  pose proof AWW as (AMB & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in AMB.
  pose proof RTA as RTA'; unfold buf_rt_apartA, rt_pagesA in RTA'.
  destruct RTA' as [RZ | (RP & RS1 & RS2 & RS3)]; [exfalso; clear - RZ JK; lia |].
  destruct (Z_lt_le_dec (k - j) 4096) as [KL4 | KG4].
  { eapply fg_zero_last; [exact KL4 | exact JK | exact KB | exact K64 | exact ZS | exact MI
                         | exact ST | exact SZKs | exact RTs | exact RTIs | exact SZW | exact AWW | exact K]. }
  pose proof (bv_unsigned_in_range 64 buf) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 64) with (2 ^ 64) in BR.
  lstep. lstep. lstep. if_cases KC; zify_cond KC.
  all: repeat (rewrite land_ones_id in KC by lia).
  - exfalso. lia.
  -  
    lstep. lstep. lstep. lstep. lstep.
    destruct (rw_cells_CB_split2 psegsAUS m (bv_unsigned buf + j) (Z.to_nat (k - j)) zs 4096 ltac:(lia) ZS) as [Z1 Z2].
     
    lazymatch type of Z1 with rw_cells _ ?mc ?DST [CB _ ?jk] =>
      assert (SZD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS mc DST (Z.of_nat (Z.to_nat (4096))))
        by (eapply (fgk_shz_sub mc (bv_unsigned buf) k DST (Z.of_nat (Z.to_nat (4096))));
            [lia | lia | lia | lia | lia | exact SZW]);
      assert (AWD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mc DST (Z.of_nat (Z.to_nat (4096))))
        by (eapply (fgk_asan_win_sub mc _ _ DST (Z.of_nat (Z.to_nat (4096))) AWW); lia);
      assert (WSD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG DST (Z.of_nat (Z.to_nat (4096))))
        by (eapply (fgk_win_shad_rng_sub RNG _ _ DST (Z.of_nat (Z.to_nat (4096))) WSW); lia);
      assert (RND : rng RNG DST (Z.of_nat (Z.to_nat (4096))))
        by (eapply rng_sub; [exact RNW | lia | lia]);
      assert (MAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mc (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)
        by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped mc lo SP); [exact ST | exact IHI | exact LOS | lia]);
      eapply evtF_cut;
      [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_imemsetXF.imemsetA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mc lo SP DST 0 (Z.to_nat (4096)) jk);
        first [ exact ST | exact IHI | exact Z1 | exact SZD | exact AWD | exact RTs | exact RTIs | exact MI
              | exact SZKs | exact MAPS | exact RIMG | exact RND | exact WSD | exact RSTKS | exact HMLS | exact S47S
              | reflexivity | (f_equal; lia) | lia ]
      | ]
    end.
    cbv beta; intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                          & EMS & MU' & WM' & MI' & DC & SZK2 & ST2); subst ms1.
    fix_ret.
    change (0 mod 256) with 0 in DC.
    pose proof (rw_cells_magree psegsAUS _ m m' _ _ (magree_of_munch psegsAUS _ m m' MU' WM') Z2) as Z2'.
    specialize (Z2' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
    replace (bv_unsigned buf + j + Z.of_nat 4096) with (bv_unsigned buf + (4096 + j)) in Z2' by lia.
    replace (Z.to_nat (k - j) - 4096)%nat with (Z.to_nat (k - (4096 + j))) in Z2' by lia.
    assert (MUc : munch [(bv_unsigned buf + j, bv_unsigned buf + k); (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, SP)] m m')
      by (refine (munch_weaken _ _ m m' _ MU'); intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in Hx; cbn [outside] in Hx |- *;
          clear - Hx KG4 JK; repeat split; try exact I; lia).
     
    assert (RTs' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m')
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.rt_cellsA_munch; [exact RTs | exact MU' | exact WM' |];
          intros x Hx; cbn [outside]; split; [pose proof (RP x Hx) as RPx; clear - RPx JK KG4; lia |];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.A_rt_pages in Hx; repeat split; try exact I; clear - Hx HMLS'; lia).
    pose proof (magree_of_munch psegsAUS _ m m' MU' WM') as MG.
    pose proof RTIs as RTI1; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots in RTI1;
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RTI1; destruct RTI1 as (RI1 & RI2 & RI3).
    pose proof (rw_cells_magree psegsAUS _ m m' _ _ MG RI1) as RJ1;
      specialize (RJ1 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I;
                            clear - Hx RS1 JK KG4 HMLS'; lia)).
    pose proof (rw_cells_magree psegsAUS _ m m' _ _ MG RI2) as RJ2;
      specialize (RJ2 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I;
                            clear - Hx RS2 JK KG4 HMLS'; lia)).
    pose proof (rw_cells_magree psegsAUS _ m m' _ _ MG RI3) as RJ3;
      specialize (RJ3 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I;
                            clear - Hx RS3 JK KG4 HMLS'; lia)).
    assert (RTIs' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m')
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
          exact (conj RJ1 (conj RJ2 RJ3))).
    assert (SZW' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m' (bv_unsigned buf) k)
      by (lazymatch type of MU' with munch ?W0 _ _ =>
            eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch psegsAUS W0 m m' (bv_unsigned buf) k) end;
          [ lia | lia | lia
          | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
            repeat split; try exact I; clear - Hx AMB JK KG4 HMLS'; lia
          | exact SZW | exact MU' ]).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX m m' _ _ AWW WM') as AWW'.
    clear MG RI1 RI2 RI3 RJ1 RJ2 RJ3.
    clear MU' Z1 Z2 ZS.
    lstep. lstep. if_cases KX; zify_cond KX.
    all: repeat (rewrite land_ones_id in KX by lia).
    +  
      eapply IH with (j := 4096 + j) (zs := skipn 4096 zs).
      1: (rewrite Nat2Z.inj_succ in KJ; lia).
      1-3: lia.
      1: exact Z2'.
      1: exact MI'.
      1: exact ST2.
      1: exact SZK2.
      1: exact RTs'.
      1: exact RTIs'.
      1: exact SZW'.
      1: exact AWW'.
      intros ra'' t0'' t1'' t2'' s2'' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' m'' MU'' WM'' MI'' ZZ ST'' SZK''.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU''.
      pose proof (rw_cells_magree psegsAUS _ m' m'' _ _ (magree_of_munch psegsAUS _ m' m'' MU'' WM'') DC) as DC'.
      specialize (DC' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
      replace (bv_unsigned buf + (4096 + j)) with (bv_unsigned buf + j + Z.of_nat 4096) in ZZ by lia.
      pose proof (rw_cells_CB_merge2 psegsAUS m'' (bv_unsigned buf + j) _ _ _ _ DC' ZZ) as ZM.
      rewrite <- repeat_app in ZM.
      replace (Z.to_nat 4096 + Z.to_nat (k - (4096 + j)))%nat with (Z.to_nat (k - j)) in ZM by lia.
      eapply K; [| exact (wmono_trans psegsAUS _ _ _ WM' WM'') | exact MI'' | exact ZM | exact ST'' | exact SZK''].
      refine (munch_trans _ _ _ _ MUc (munch_weaken _ _ m' m'' _ MU'')).
      intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in Hx. cbn [outside] in Hx |- *. clear - Hx JK KG4. repeat split; try exact I; lia.
    + replace (4096 + j) with k by lia.
      replace (Z.to_nat (k - j)) with (Z.to_nat 4096) in K by lia.
      eapply K; [exact MUc | exact WM' | exact MI' | exact DC | exact ST2 | exact SZK2].
Qed.

Lemma fg_n_eq2 : forall ab v, 0 <= v < 2 ^ 64 ->
  Z.land (Z.land (bv_unsigned (Z_to_bv 8 (b2z ab)) + -1) 18446744073709551615) v = if ab then 0 else v.
Proof. intros ab v Hv. rewrite <- (fg_n_eq ab v Hv). rewrite (land_ones_id v Hv). reflexivity. Qed.

 
Lemma fg_res : forall d nv, 0 <= d -> 0 <= nv < 2 ^ 64 ->
  Z.land (Z.land (Z.b2z (d <? 1) + -1) 18446744073709551615) nv = if d =? 0 then 0 else nv.
Proof.
  intros d nv Hd Hn. destruct (Z.eqb_spec d 0) as [E | E].
  - subst d. reflexivity.
  - replace (d <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
    replace (0 + -1) with (-1) by lia. change 18446744073709551615 with (Z.ones 64).
    rewrite Z.land_m1_l, Z.land_comm, Z.land_ones by lia. apply Z.mod_small; lia.
Qed.

Lemma fg_cb0 : forall segs m A (junk : list byte), rw_cells segs m A [CB 0 junk] -> rw_cells segs m A [CB 0 []].
Proof.
  intros segs m A junk R. pose proof R as W. destruct W as [[W _] _]. cbn [cells_wf cell_wf] in W.
  destruct junk as [| b junk]; [exact R | destruct W as [W _]; cbn in W; discriminate W].
Qed.

End FP1.

Section FgIcpt.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Lemma tramp_sysm_file_getSAU_walk : FileGetSpecAU.tramp_sysm_file_getSAU_stmt3.
Proof.
  unfold FileGetSpecAU.tramp_sysm_file_getSAU_stmt3. intros until junk. intros PRE -> HCAP DSTP ICP BAS RTAP RIMG RSTK.
  unfold FGET_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in PRE, ICP.
  destruct ICP as (IHI & HML & S47 & S16 & SZK & RT & RTI & (SZS & AWS & WSS)).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  destruct (sysm_file_get s cap (bv_unsigned a0 =? 0)) as [r bs] eqn:MODEL.
  rewrite fg_model in MODEL. injection MODEL as ER EBS. subst r bs.
  set (nv := zmin (sysm_file_size s) cap) in *.
  assert (EN : nv = zmin (sysm_file_size s) cap) by reflexivity.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof SC as SC0. pose proof (conj SC I) as SCK.
  destruct SC as (CA & C1 & CT & CBY & CS & WF).
  apply rw_cells_app in C1 as [CSZ _].
  pose proof WF as WF0. destruct WF0 as (LB & _ & _ & _ & _ & _ & _ & _ & SZR & _).
  assert (LB' : length (s_bytes s) = 1048576%nat) by (rewrite LB; unfold FILE_MAX; exact to_nat_1M).
  assert (HNV : 0 <= nv < 2 ^ 64)
    by (rewrite EN; unfold zmin, sysm_file_size; destruct (s_absent s); destruct (_ <? cap); lia).
  pose proof (conj CA (conj CSZ (conj CBY I))) as KEEP. clear CA CSZ CBY CT CS.
  unfold SYS_END, PLAN_TAB in SEP.
  set (lf := if bv_unsigned a0 =? 0 then 0 else nv).
  assert (ELF : lf = if bv_unsigned a0 =? 0 then 0 else nv) by reflexivity.
  pose proof (munch_refl [(bv_unsigned sp - FGET_DEPTH_A, bv_unsigned sp);
                          (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          stk_shadow_ivlA sp FGET_DEPTH_A;
                          (bv_unsigned a0, bv_unsigned a0 + nv)]%Z m) as MU.
  unfold stk_shadow_ivlA, FGET_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (munch_refl [(bv_unsigned sp - FGET_DEPTH_A, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + lf);
                          stk_shadow_ivlA sp FGET_DEPTH_A]%Z m) as MUf.
  unfold stk_shadow_ivlA, FGET_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MUf.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU2.
  pose proof (wmono_refl psegsAUS m) as WM.
  unfold entry_ms.
  carve_frame 48%nat ST.
  lstep. lstep. lstep. lstep. lstep. lstep.
   
  match type of MU2 with munch ?W2 m ?mc =>
    destruct KEEP as (CA & CSZ & CBY & _);
    pose proof (rw_cells_magree psegsAUS _ m mc _ _ (magree_of_munch psegsAUS W2 m mc MU2 WM) CA) as CA';
    pose proof (rw_cells_magree psegsAUS _ m mc _ _ (magree_of_munch psegsAUS W2 m mc MU2 WM) CSZ) as CSZ';
    pose proof (rw_cells_magree psegsAUS _ m mc _ _ (magree_of_munch psegsAUS W2 m mc MU2 WM) CBY) as CBY';
    assert (DSTm : bv_unsigned a0 <> 0 -> rw_cells psegsAUS mc (bv_unsigned a0) [CB (Z.to_nat nv) junk] /\
                     buf_apart AddrAUS.d_fabsent FGET_DEPTH_A (bv_unsigned a0) nv sp tp)
      by (intros A0; destruct (DSTP A0) as (DS & BA); split; [| exact BA];
          refine (rw_cells_magree psegsAUS _ m mc _ _ (magree_of_munch psegsAUS W2 m mc MU2 WM) DS _);
          intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [| exact I];
          unfold buf_apart, FGET_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in BA; destruct BA as [B0 | (_ & B1 & _)]; [rewrite B0 in Hx; cbn in Hx; lia | lia])
  end.
  specialize (CA' ltac:(intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia)).
  specialize (CSZ' ltac:(intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia)).
  match type of CSZ' with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CSZ' end.
  specialize (CBY' ltac:(intros a Ha;
                         change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Ha;
                         rewrite Nat.add_0_r, of_nat_1M in Ha; unfold FBYTES in Ha; cbn [outside];
                         repeat split; try exact I; destruct SEP; lia)).
  match type of CBY' with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CBY' end.
   
  lazymatch type of MU2 with munch ?W0 ?m0 ?mc => lazymatch type of HML with _ <= _ - (48 + ?K) =>
    assert (OUTW : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO -> outside W0 x)
      by (intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx;
          cbn [outside]; repeat split; try exact I; clear - Hx HML; lia);
    assert (SZKA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp) (48 + K))
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZK | exact MU2]);
    assert (SZK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp + -48) K)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKA |- *;
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc (bv_unsigned sp - (48 + K)) (48 + K));
          [lia | lia | lia | lia | lia | exact SZKA]);
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mc)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.rt_cellsA_munch; [exact RT | exact MU2 | exact WM |];
          intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.A_rt_pages in Hx; cbn [outside]; repeat split; try exact I; lia);
    pose proof RTI as RTI1; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots in RTI1;
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RTI1;
    destruct RTI1 as (RI1 & RI2 & RI3);
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MU2 WM) RI1) as RJ1;
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MU2 WM) RI2) as RJ2;
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MU2 WM) RI3) as RJ3;
    specialize (RJ1 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
    specialize (RJ2 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
    specialize (RJ3 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
    assert (RTI2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots mc)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
          exact (conj RJ1 (conj RJ2 RJ3)));
    assert (MAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mc (bv_unsigned sp + -48 - K) K)
      by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped mc lo (bv_unsigned sp + -48)); [exact ST | exact IHI | lia | lia]);
    assert (SAS1 : sys_asanA mc RNG)
      by (unfold sys_asanA; unfold PLAN_TAB, SYS_END in SZS, AWS, WSS |- *; split; [| split; [| exact WSS]];
          [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZS | exact MU2]
          | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [exact AWS | exact WM] ])
  end end.
  lazymatch type of MU2 with munch ?W0 ?m0 ?mc =>
    assert (BAS1 : bv_unsigned a0 <> 0 -> nv <> 0 ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS mc (bv_unsigned a0) nv /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mc (bv_unsigned a0) nv
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG (bv_unsigned a0) nv /\ rng RNG (bv_unsigned a0) nv)
      by (intros A0' NZ; destruct (BAS A0') as [BZ | (SZB & AWB & WSB & RNB)]; [exfalso; exact (NZ BZ) |];
          split; [| split; [| split; [exact WSB | exact RNB]]];
          [ pose proof AWB as (AMB & _);
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in AMB;
            eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch psegsAUS W0 m0 mc);
            [ lia | lia | lia
            | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
              repeat split; try exact I; lia
            | exact SZB | exact MU2 ]
          | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [exact AWB | exact WM] ])
  end.
  clear CA CSZ CBY DSTP MU2.
   
  match goal with |- evtF _ _ ?Q _ => match type of FR with rw_cells _ _ ?FA ?FC =>
  assert (CONT98 : forall (ra' t0' t1' t2' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' t3' t4' t5' t6' : word)
                          (m2 : word -> option byte),
    munch [(bv_unsigned sp - FGET_DEPTH_A, bv_unsigned sp);
           (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
           stk_shadow_ivlA sp FGET_DEPTH_A;
           (bv_unsigned a0, bv_unsigned a0 + nv)] m m2 ->
    munch [(bv_unsigned sp - FGET_DEPTH_A, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + lf);
           stk_shadow_ivlA sp FGET_DEPTH_A] m m2 ->
    wmono psegsAUS m m2 -> mem_inv psegsAUS m2 -> stk psegsAUS m2 lo (bv_unsigned sp + -48) ->
    rw_cells psegsAUS m2 FA FC ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m2 (bv_unsigned sp) FGET_DEPTH_A ->
    (bv_unsigned a0 <> 0 -> rw_cells psegsAUS m2 (bv_unsigned a0)
                              [CB (Z.to_nat nv) (map (Z_to_bv 8) (if nv =? 0 then [] else file_copy_out s 0 nv))]) ->
    evtF psegsAUS RNG Q (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' a0 s1' a0' a1' a2' a3' a4' a5' a6' a7'
                          s2' (Z_to_bv 64 nv) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                     F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_file_get + 0x98))) fc None m2 (seg_rom psegsAUS)))
  end end.
  { intros ra' t0' t1' t2' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' t3' t4' t5' t6' m2 MUt MUft WMt MI2 ST2 FR2 SZKc DSTC.
    unfold stk_shadow_ivlA, FGET_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MUft.
    pose proof (bv_unsigned_in_range 64 a0) as AR. unfold bv_modulus in AR; change (2 ^ Z.of_N 64) with (2 ^ 64) in AR.
    lstep. lstep. lstep.
    rewrite ?(land_ones_id nv HNV), (fg_res (bv_unsigned a0) nv ltac:(lia) HNV).
    lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    release_frame FR2 ST2 (bv_unsigned sp).
    apply evtF_done. unfold sys_postA.
    do 15 eexists. split; [reflexivity |].
    split; [exact MUt |]. split; [exact WMt |]. split; [exact MI2 |]. split; [exact ST2 |].
    split; [exact SZKc |].
    split.
    - apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MUft WMt)); [| exact (proj1 SCK)].
      intros x Hx; unfold PLAN_TAB, SYS_END in Hx; cbn [outside];
        split; [destruct SEP; lia | split; [| split; [| exact I]]];
        [| intros [HX _]; clear - Hx HX HML; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in HX;
           rewrite Z.shiftr_div_pow2 in HX by lia; change (2 ^ 3) with 8 in HX; Z.div_mod_to_equations; lia].
      rewrite ELF. destruct (Z.eqb_spec (bv_unsigned a0) 0) as [A0 | A0]; [lia |].
      destruct (DSTm A0) as (_ & BA). unfold buf_apart, FGET_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, PLAN_TAB, SYS_END in BA.
      destruct BA as [B0 | (B1 & _ & _)]; [rewrite B0; lia | lia].
    - intros A0. replace (bv_unsigned a0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact A0). exact (DSTC A0). }
   
  match goal with |- evtF _ _ ?Q (MS _ _ _ _ _ ?mm _) =>
  assert (CONT3c : forall a2' : word,
    evtF psegsAUS RNG Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 a0 s1 a0 (Z_to_bv 64 cap) a2'
                          (Z_to_bv 64 (bv_unsigned (Z_to_bv 8 (b2z (s_absent s))) + -1)) a4 a5 a6 a7
                          s2 (Z_to_bv 64 nv) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_file_get + 0x3c))) fc None mm (seg_rom psegsAUS)))
  end.
  { intros a2'.
    lstep. if_cases KD; zify_cond KD.
    -  
      eapply CONT98; [exact MU | exact MUf | exact WM | exact MI | exact ST | exact FR | exact SZKA |].
      intros A0; exfalso; exact (A0 KD).
    - lstep. if_cases KN; zify_cond KN; rewrite ?(land_ones_id nv HNV) in KN.
      +  
        eapply CONT98; [exact MU | exact MUf | exact WM | exact MI | exact ST | exact FR | exact SZKA |].
        intros A0. rewrite KN. cbn [Z.eqb map Z.to_nat]. destruct (DSTm A0) as (DS & _). rewrite KN in DS.
        exact (fg_cb0 _ _ _ _ DS).
      +  
        destruct (DSTm KD) as (DS & BA).
        pose proof (rw_CB_bytes_at _ _ _ _ _ DS) as DB. pose proof (Mem.bytes_at_bound _ _ _ _ DB) as DBB.
        pose proof DS as DW. destruct DW as [[DW _] _]. cbn [cells_wf cell_wf] in DW. destruct DW as [DLEN _].
        rewrite DLEN, Z2Nat.id in DBB by lia.
        pose proof (bv_unsigned_in_range 64 a0) as AR. unfold bv_modulus in AR; change (2 ^ Z.of_N 64) with (2 ^ 64) in AR.
        unfold buf_apart, FGET_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, PLAN_TAB, SYS_END in BA.
        destruct BA as [B0 | (BA1 & BA2 & BA3)]; [exfalso; exact (KN B0) |].
        clear BA3.
        destruct (BAS1 KD KN) as (SZB & AWB & WSB & RNB).
        pose proof AWB as (AMB & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in AMB.
        assert (LFN : lf = nv) by (rewrite ELF; replace (bv_unsigned a0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact KD); reflexivity).
        match goal with |- evtF _ _ ?Q (MS _ _ _ _ _ ?mm _) =>
        assert (CONT54 : forall c, c = zmin nv 1048576 ->
          evtF psegsAUS RNG Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 a0 (Z_to_bv 64 c) a0 (Z_to_bv 64 cap) a2'
                                (Z_to_bv 64 (bv_unsigned (Z_to_bv 8 (b2z (s_absent s))) + -1)) a4 a5 a6 a7
                                (Z_to_bv 64 1048576) (Z_to_bv 64 nv) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_file_get + 0x54))) fc None mm (seg_rom psegsAUS)))
        end.
        { intros c EC.
          assert (HC : 0 < c <= 1048576 /\ c <= nv) by (rewrite EC; unfold zmin; destruct (Z.ltb_spec nv 1048576); lia).
          destruct (rw_cells_CB_split2 psegsAUS _ _ (Z.to_nat nv) junk (Z.to_nat c) ltac:(lia) DS) as [D1 D2].
          destruct (rw_cells_CB_split2 psegsAUS _ _ 1048576 _ (Z.to_nat c) (nat_1M_le c ltac:(lia)) CBY') as [F1 _].
          pose proof (rw_CB_bytes_at _ _ _ _ _ F1) as SRC.
          lstep. lstep. lstep. lstep. lstep.
          assert (LENS : length (firstn (Z.to_nat c) (map (Z_to_bv 8) (s_bytes s))) = Z.to_nat c)
            by (rewrite firstn_length_le; [reflexivity | rewrite length_map, LB'; apply nat_1M_le; lia]).
          pose proof SAS1 as (SZS1 & AWS1 & WSS1); unfold PLAN_TAB, SYS_END in SZS1, AWS1, WSS1.
           
          lazymatch type of SRC with bytes_at _ ?mc ?SA _ =>
            assert (SZSR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS mc SA c)
              by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0_shz psegsAUS); [lia | lia |];
                  lazymatch type of SZS1 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 _ _ ?PP ?LEN =>
                    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc PP LEN SA c); [lia | lia | lia | lia | lia | exact SZS1] end);
            assert (AWSR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mc SA c)
              by (eapply (fgk_asan_win_sub mc _ _ SA c AWS1); lia);
            assert (WSSR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG SA c)
              by (eapply (fgk_win_shad_rng_sub RNG _ _ SA c WSS1); lia);
            assert (RNSR : rng RNG SA c)
              by (eapply rng_sub; [exact RIMG | lia | lia])
          end.
          lazymatch type of SRC with bytes_at _ ?mc _ _ =>
            assert (SZDD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS mc (bv_unsigned a0) c)
              by (eapply (fgk_shz_sub mc (bv_unsigned a0) nv (bv_unsigned a0) c); [lia | lia | lia | lia | lia | exact SZB]);
            assert (AWDD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mc (bv_unsigned a0) c)
              by (eapply (fgk_asan_win_sub mc _ _ (bv_unsigned a0) c AWB); lia);
            assert (WSDD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG (bv_unsigned a0) c)
              by (eapply (fgk_win_shad_rng_sub RNG _ _ (bv_unsigned a0) c WSB); lia);
            assert (RNDD : rng RNG (bv_unsigned a0) c)
              by (eapply rng_sub; [exact RNB | lia | lia])
          end.
          lazymatch type of SRC with bytes_at _ ?mc ?SA _ =>
            eapply evtF_cut;
            [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.imemcpyA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mc lo
                        (bv_unsigned sp + -48) (bv_unsigned a0) SA (Z.to_nat c)
                        (firstn (Z.to_nat c) (map (Z_to_bv 8) (s_bytes s))) (firstn (Z.to_nat c) junk));
              rewrite ?Z2Nat.id by lia;
              first [ exact ST | exact IHI | exact SRC | exact D1 | exact LENS | exact SZSR | exact SZDD | exact AWSR | exact AWDD
                    | exact RT1 | exact RTI2 | exact MI | exact SZK1 | exact MAPS | exact RIMG | exact RNSR | exact RNDD
                    | exact WSSR | exact WSDD | reflexivity | (symmetry; apply Z_to_bv_unsigned_id) | (f_equal; lia)
                    | (eapply rng_sub; [exact RSTK | lia | lia])
                    | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; lia) | lia ]
            | ]
          end.
          cbv beta; intros ms1 (t0' & t1' & t2' & a1' & a2'' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mcp
                                & EMS & MUm & WMm & MIm & DC & SZK2 & ST3); subst ms1.
          fix_ret.
          

          lazymatch type of MUm with munch [_; _; (?SLO, ?SHI)] _ _ =>
            assert (SHIV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= SLO /\ SHI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO)
              by (clear - HML S47;
                  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO;
                  rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                  rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia);
                  split; Z.div_mod_to_equations; lia);
            assert (BSH : (bv_unsigned a0 + nv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (bv_unsigned a0)
                           \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (bv_unsigned a0) + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (bv_unsigned a0) nv)
                              <= bv_unsigned a0)
                          /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (bv_unsigned a0) + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (bv_unsigned a0) nv)
                             <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO
                          /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (bv_unsigned a0) + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (bv_unsigned a0) nv) <= SLO
                              \/ SHI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (bv_unsigned a0)))
              by (clear - HML S47 S16 BA2 AMB HNV KN;
                  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO;
                  rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                  rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia);
                  repeat split; Z.div_mod_to_equations; lia)
          end.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in SHIV, BSH.
          lazymatch type of MUm with munch [_; _; (?SLO, ?SHI)] _ _ => lazymatch type of MU with munch [_; _; (?TLO, ?THI); _] _ _ =>
            assert (SHSUB : TLO <= SLO /\ SHI <= THI)
              by (clear - HML S47;
                  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz; rewrite !Z.shiftr_div_pow2 by lia;
                  change (2 ^ 3) with 8; rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia);
                  split; Z.div_mod_to_equations; lia)
          end end.
          pose proof (magree_of_munch psegsAUS _ _ _ MUm WMm) as MG.
          pose proof (rw_cells_magree psegsAUS _ _ mcp _ _ MG FR) as FR3;
            specialize (FR3 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; clear - Hx BA2 HC SHIV HML; lia)).
          pose proof (rw_cells_magree psegsAUS _ _ mcp _ _ MG D2) as D22;
            specialize (D22 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I;
                                  clear - Hx BA2 HC HNV AMB SHIV; lia)).
          match type of MU with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MUw : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *; clear - Hx SHSUB HC; repeat split; try exact I; lia)
          end end.
          match type of MUf with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MUfw : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *; rewrite ?LFN;
                   try (replace (bv_unsigned a0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact KD));
                   clear - Hx LFN SHSUB HC; repeat split; try exact I; lia)
          end end.
          pose proof (munch_trans _ _ _ _ MU MUw) as MUt.
          pose proof (munch_trans _ _ _ _ MUf MUfw) as MUft.
          pose proof (wmono_trans psegsAUS _ _ _ WM WMm) as WMt.
           
          lazymatch type of SZK2 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 _ ?mp _ ?KK =>
            assert (FRSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS mp (bv_unsigned sp - (KK + 48) + KK) 48)
              by (lazymatch type of SZKA with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 _ ?mc _ _ =>
                    assert (FRS0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS mc (bv_unsigned sp - (KK + 48) + KK) 48)
                      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKA;
                          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc (bv_unsigned sp - (48 + KK)) (48 + KK));
                          [lia | lia | lia | lia | lia | exact SZKA]) end;
                  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0, u8ro in FRS0 |- *;
                  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch; [exact FRS0 | exact MUm |];
                  intros i Hi; rewrite repeat_length in Hi; clear - Hi HML S47 S16 SEP AMB HC;
                  cbn [outside]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *;
                  rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
                  rewrite !Z2Nat.id in * by (Z.div_mod_to_equations; lia);
                  repeat split; try exact I; destruct SEP; Z.div_mod_to_equations; lia);
            assert (SZKP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mp (bv_unsigned sp) (48 + KK))
              by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK2 |- *;
                  replace (48 + KK) with (KK + 48) by lia;
                  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app psegsAUS mp (bv_unsigned sp - (KK + 48)) KK 48);
                  [ lia | lia | lia | clear - S16; Z.div_mod_to_equations; lia | clear - S16; Z.div_mod_to_equations; lia | lia
                  | replace (bv_unsigned sp - (KK + 48)) with (bv_unsigned sp + -48 - KK) by lia; exact SZK2
                  | exact FRSH ])
          end.
           
          pose proof (RTAP KD) as RTA'; unfold buf_rt_apartA, rt_pagesA in RTA'.
          destruct RTA' as [RZ | (RP & RS1 & RS2 & RS3)]; [exfalso; exact (KN RZ) |].
          assert (RTm : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mcp)
            by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.rt_cellsA_munch; [exact RT1 | exact MUm | exact WMm |];
                intros x Hx; cbn [outside]; split; [pose proof (RP x Hx) as RPx; clear - RPx HC; lia |];
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.A_rt_pages in Hx; repeat split; try exact I; clear - Hx HML SHIV; lia).
          pose proof (rw_cells_magree psegsAUS _ _ mcp _ _ MG RJ1) as RK1;
            specialize (RK1 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I;
                                  clear - Hx RS1 HC HML SHIV; lia)).
          pose proof (rw_cells_magree psegsAUS _ _ mcp _ _ MG RJ2) as RK2;
            specialize (RK2 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I;
                                  clear - Hx RS2 HC HML SHIV; lia)).
          pose proof (rw_cells_magree psegsAUS _ _ mcp _ _ MG RJ3) as RK3;
            specialize (RK3 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I;
                                  clear - Hx RS3 HC HML SHIV; lia)).
          assert (RTIm : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots mcp)
            by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
                exact (conj RK1 (conj RK2 RK3))).
          assert (SZBm : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS mcp (bv_unsigned a0) nv)
            by (eapply (fgk_shz_munch _ _ mcp (bv_unsigned a0) nv); [lia | lia | | exact SZB | exact MUm];
                intros x Hx; cbn [outside]; repeat split; try exact I; clear - Hx BSH HML SHIV HC; lia).
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX _ mcp _ _ AWB WMm) as AWBm.
          clear RP RS1 RS2 RS3 RK1 RK2 RK3.
          clear MUw MUfw MG.
          lstep. lstep. if_cases KL; zify_cond KL; rewrite ?(land_ones_id nv HNV) in KL.
          -  
            assert (ECN : c = nv) by (rewrite EC; unfold zmin; destruct (Z.ltb_spec nv 1048576); lia).
            eapply CONT98; [exact MUt | exact MUft | exact WMt | exact MIm | exact ST3 | exact FR3 | exact SZKP |].
            intros _. replace (nv =? 0) with false by (symmetry; apply Z.eqb_neq; exact KN).
            rewrite (fg_bytes_small s nv WF ltac:(lia)). rewrite <- ECN. exact DC.
          -  
            assert (EC1 : c = 1048576) by (rewrite EC; unfold zmin; destruct (Z.ltb_spec nv 1048576); lia).
            replace (Z.to_nat nv - Z.to_nat c)%nat with (Z.to_nat (nv - c)) in D22 by lia.
            rewrite Z2Nat.id in D22 by lia.
            eapply fg_zero_loop with (RNG := RNG) (buf := a0) (k := nv) (lo := lo) (SP := bv_unsigned sp + -48)
              (nn := (Z.to_nat ((nv - c) / 4096 + 1))) (zs := skipn (Z.to_nat c) junk) (j := c) (m := mcp).
            1-10: first [ exact RIMG | exact IHI | exact WSB | exact RNB | exact (RTAP KD)
                        | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; clear - LO HML S47 BA2; lia)
                        | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; eapply rng_sub; [exact RSTK | clear - LO; lia | clear - LO; lia]) ].
            1: (clear - HC; rewrite Z2Nat.id by (apply Z.add_nonneg_nonneg; [apply Z.div_pos; lia | lia]); Z.div_mod_to_equations; lia).
            1-3: lia.
            1: exact D22.
            1: exact MIm.
            1: exact ST3.
            1: exact SZK2.
            1: exact RTm.
            1: exact RTIm.
            1: exact SZBm.
            1: exact AWBm.
            intros ra'' t0'' t1'' t2'' s2'' a0'' a1'' a2''' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' mz MUz WMz MIz ZZ STz SZKz.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MUz, SZKz.
            pose proof (magree_of_munch psegsAUS _ _ _ MUz WMz) as MGz.
            pose proof (rw_cells_magree psegsAUS _ _ mz _ _ MGz FR3) as FR4;
              specialize (FR4 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; clear - Hx BA2 HC SHIV HML; lia)).
            pose proof (rw_cells_magree psegsAUS _ _ mz _ _ MGz DC) as DC4;
              specialize (DC4 ltac:(intros x Hx; cbn [cells_size csize] in Hx; clear - Hx BA2 HC; cbn [outside]; repeat split; try exact I; lia)).
            match type of MUt with munch ?W ?ma ?mb => match type of MUz with munch _ _ ?mc =>
              assert (MUw : munch W mb mc)
                by (refine (munch_weaken _ _ _ _ _ MUz); intros x Hx; cbn [outside] in Hx |- *; clear - Hx SHSUB HC; repeat split; try exact I; lia)
            end end.
            match type of MUft with munch ?W ?ma ?mb => match type of MUz with munch _ _ ?mc =>
              assert (MUfw : munch W mb mc)
                by (refine (munch_weaken _ _ _ _ _ MUz); intros x Hx; cbn [outside] in Hx |- *; rewrite ?LFN;
                   try (replace (bv_unsigned a0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact KD));
                   clear - Hx LFN SHSUB HC; repeat split; try exact I; lia)
            end end.
             
            lazymatch type of SZKz with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 _ ?mp _ ?KK =>
              assert (FRSHz : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS mp (bv_unsigned sp - (KK + 48) + KK) 48)
                by (lazymatch type of SZKP with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 _ ?mc _ _ =>
                      assert (FRS0z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS mc (bv_unsigned sp - (KK + 48) + KK) 48)
                        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKP;
                            eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc (bv_unsigned sp - (48 + KK)) (48 + KK));
                            [lia | lia | lia | lia | lia | exact SZKP]) end;
                    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0, u8ro in FRS0z |- *;
                    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch; [exact FRS0z | exact MUz |];
                    intros i Hi; rewrite repeat_length in Hi; clear - Hi HML S47 S16 SEP AMB HC;
                    cbn [outside]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *;
                    rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
                    rewrite ?Z2Nat.id in * by (Z.div_mod_to_equations; lia);
                    repeat split; try exact I; destruct SEP; Z.div_mod_to_equations; lia);
              assert (SZKPz : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mp (bv_unsigned sp) (48 + KK))
                by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKz |- *;
                    replace (48 + KK) with (KK + 48) by lia;
                    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app psegsAUS mp (bv_unsigned sp - (KK + 48)) KK 48);
                    [ lia | lia | lia | clear - S16; Z.div_mod_to_equations; lia | clear - S16; Z.div_mod_to_equations; lia | lia
                    | replace (bv_unsigned sp - (KK + 48)) with (bv_unsigned sp + -48 - KK) by lia; exact SZKz
                    | exact FRSHz ])
            end.
            eapply CONT98; [exact (munch_trans _ _ _ _ MUt MUw) | exact (munch_trans _ _ _ _ MUft MUfw)
                           | exact (wmono_trans psegsAUS _ _ _ WMt WMz) | exact MIz | exact STz | exact FR4 | exact SZKPz |].
            intros _. replace (nv =? 0) with false by (symmetry; apply Z.eqb_neq; exact KN).
            rewrite (fg_bytes_big s nv WF ltac:(lia)).
            replace (bv_unsigned a0 + c) with (bv_unsigned a0 + Z.of_nat (Z.to_nat c)) in ZZ by (rewrite Z2Nat.id; lia).
            pose proof (rw_cells_CB_merge2 psegsAUS mz _ _ _ _ _ DC4 ZZ) as ZM.
            rewrite EC1, to_nat_1M in ZM.
            rewrite (firstn_all2 (n := 1048576%nat) (map (Z_to_bv 8) (s_bytes s))) in ZM
              by (rewrite length_map, LB'; apply Nat.le_refl).
            replace (1048576 + Z.to_nat (nv - 1048576))%nat with (Z.to_nat nv) in ZM
              by (apply Nat2Z.inj; rewrite Nat2Z.inj_add, of_nat_1M, !Z2Nat.id by lia; lia).
            exact ZM. }
         
        lstep. lstep. lstep. if_cases KM; zify_cond KM; rewrite ?(land_ones_id nv HNV) in KM.
        * apply CONT54. unfold zmin. replace (nv <? 1048576) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
        * lstep. apply CONT54. unfold zmin. replace (nv <? 1048576) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
  lstep. lstep. lstep. lstep. lstep. lstep. if_cases K; zify_cond K.
  - lstep. lstep.
    first [rewrite (fg_n_eq (s_absent s) (s_size s) SZR) | rewrite (fg_n_eq2 (s_absent s) (s_size s) SZR)].
    replace (if s_absent s then 0 else s_size s) with nv
      by (rewrite EN; unfold zmin, sysm_file_size; rewrite ?(land_ones_id _ SZR) in K;
          destruct (s_absent s); destruct (Z.ltb_spec 0 cap); destruct (Z.ltb_spec (s_size s) cap); lia).
    apply CONT3c.
  - lstep. lstep. lstep.
    first [rewrite (fg_n_eq2 (s_absent s) cap HCAP) | rewrite (fg_n_eq (s_absent s) cap HCAP)].
    replace (if s_absent s then 0 else cap) with nv
      by (rewrite EN; unfold zmin, sysm_file_size; rewrite ?(land_ones_id _ SZR) in K;
          destruct (s_absent s); destruct (Z.ltb_spec 0 cap); destruct (Z.ltb_spec (s_size s) cap); lia).
    apply CONT3c.
Qed.

End FgIcpt.

Theorem tramp_sysm_file_getSAU_spec : forall (rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT), FileGetSpecAU.tramp_sysm_file_getSAU_stmt3.
Proof. intros rc. exact (@tramp_sysm_file_getSAU_walk rc). Qed.
