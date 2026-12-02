(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_isync_defsA Zg_isync_pureA Zg_iresetGA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ISYRC.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Variable PMc : Model -> Prop.
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.

Lemma isy_reset_cps : forall (Σ : rts RT) (lo spb f : Z) (k : nat) (L : ilay) (s : inflate_state) (ni ai ti no ao to msg adler : Z) (p1 p2 p3 pad : list byte) (dt resv : word)
    (gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  HEAD <= is_mode s <= SYNC -> is_wbits s = is_reqbits s -> 0 <= is_reqbits s < 2^31 -> 0 <= is_reqwrap s < 2^31 ->
  stk asegs m lo spb -> lo + RT_STACK + 144 <= spb -> 0x7fff7f800000 <= lo -> spb + 16 <= 2^47 -> spb mod 16 = 0 ->
  mem_inv asegs m -> S + 112 <= lo -> As + 7176 <= lo ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (As, 7176) (rt_live RT Σ) ->
  In (f, k) (rt_frames RT Σ) -> f <= S -> S + 112 <= f + fs_size k - 8 ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) -> zsh asegs m S 14 ->
  rw_cells asegs m As (isA_cells haII L s) -> rw_cells asegs m (As + 7160) (isT_cells s pad) ->
  cps asegs
    (ASTA RT Σ PMc (eq (MS (mkR (wz ISY_RST_RA) (wz spb) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                           F (wz ISY_IRESET) fc None m (seg_rom asegs))))
    (ASTA RT Σ PMc (fun ms => exists (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (F' : bvmap 5 word) (fc' : bv 32),
       ms = MS (mkR (wz ISY_RST_RA) (wz spb) gp tp y5 y6 y7 s0 s1 (wz 0) y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
               F' (wz ISY_RST_RA) fc' None m' (seg_rom asegs)
       /\ ART RT Σ m' /\ mem_inv asegs m' /\ wmono asegs m m' /\ stk asegs m' lo spb
       /\ rw_cells asegs m' S (zs_pub ni ai 0 no ao 0 p1 p2 ++ irg_priv0 L (if is_reqwrap s =? 0 then adler else Z.land (is_reqwrap s) 1) p3 resv)
       /\ zsh asegs m' S 14
       /\ rw_cells asegs m' As (isA_cells haII L (irg_keep (irg_s1 s))) /\ rw_cells asegs m' (As + 7160) (isT_cells (irg_keep (irg_s1 s)) pad)
       /\ (forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) spb (bv_unsigned a) -> outside (irg_W L lo spb) (bv_unsigned a) -> m' a = m a))).
Proof using AF MSET FDO MST.
  intros until m. cbv zeta.
  intros LAY MR WB RBR RWR ST LOSP LOS SPH SP16 MI SLO AsLO HA LOW IN INf fS Sf CELLS ZS GA GT.
  intros T c Hc Hk.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & SHAL & SHSL & _). unfold apart, sh_apart in AP, SHAL, SHSL.
  assert (RTS : RT_STACK = 0x10000) by reflexivity.
  assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  assert (EUB144 : bv_unsigned (wz (spb - 144)) = spb - 144) by (apply unsigned_lit; lia).
  pose proof (af_client_consts RT AF Σ m HA) as CC.
  (* leg 1 *)
  pose proof (iresetG_w1 RT AF lo f k L s ni ai ti no ao to msg adler p1 p2 p3 pad dt resv
                (wz ISY_RST_RA) (wz spb) gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Σ F fc m) as W1.
  cbv zeta in W1. rewrite EUB in W1.
  specialize (W1 LAY MR WB RBR RWR ST ltac:(lia) LOS SPH CC MI SLO AsLO HA LOW IN INf fS Sf CELLS ZS GA GT).
  eapply (cps_realizes asegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt asegs _) W1 ms0 E)) Hc).
  intros cf1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & j & x5 & x6 & x7 & x9 & x13 & x14 & x15 & x16 & x17 & x21 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31
                                                  & -> & MU1 & WM1 & MI1 & ST1 & FR1 & CELLS1 & ZS1 & GA1 & GT1) & Hc1'). clear Hc1 W1.
  assert (ART1 : ART RT Σ m1) by exact (irg_AM RT AF Σ f k L lo spb m HA LOW SPH IN INf fS Sf m1 MU1 WM1).
  (* the memset contract: memset(strm + 40, 0, 16) *)
  eapply (cps_realizes asegs _ _ T cf1).
  { eapply (MSET Σ PMc (wz IRG_MSET_RA) (wz (spb - 144)) gp tp x5 x6 x7 (wz (il_As L)) x9 (wz (il_S L + 40)) (wz 0) (wz 16) x13 x14 x15 x16 x17
              (wz (il_As L + 16)) (wz (Z.shiftr (il_As L + 8) 3 + SHB)) (wz (il_S L)) x21 (wz SHB) x23 x24 x25 x26 x27 x28 x29 x30 x31
              F fc m1 (il_S L + 40) 16 z8 lo FDO MST); try reflexivity.
    - lia.
    - lia.
    - unfold checked_dst. split; [intros _; split|split].
      + pose proof (acc_of_zsh m1 (il_S L) 14 S8 ltac:(lia) ZS1) as ACC.
        exact (acc_sub asegs m1 (il_S L) (8 * Z.of_nat 14) (il_S L + 40) 16 ACC ltac:(lia) ltac:(lia)).
      + right; left. exists f, k. split; [exact INf| lia].
      + intros i Hi. right; right; right; left. exists f, k. split; [exact INf| lia].
      + assert (WS : wr_at asegs m1 (il_S L) 112) by (destruct CELLS1 as [_ W]; exact W).
        apply (wr_at_sub _ (il_S L) 112); [exact WS| lia| lia| lia].
    - exact ART1.
    - exact MI1.
    - unfold call_ok. rewrite EUB144. split; [exact ST1|]. split; [exact LOW|]. split; [lia|]. split; [unfold USTACK_TOP; lia|].
      clear - SP16. Z.div_mod_to_equations. lia. }
  { exact Hc1'. }
  intros cf2 Hc2. unfold icpt_post in Hc2.
  destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PR2 & BZ) & Hc2'). clear Hc2.
  destruct RS2 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & fc2 & ->).
  rewrite EUB144 in ST2, PR2.
  unfold IRG_MSET_RA in Hc2'. rewrite (ret_pc_even 0x9b788) in Hc2' by (first [lia | reflexivity]).
  (* leg 1's facts across the memset *)
  assert (AG : forall a, (spb - 144 <= a < spb - 144 + 144) \/ (il_S L <= a < il_S L + 40) \/ (il_S L + 56 <= a < il_S L + 112)
                         \/ (il_As L <= a < il_As L + 7176) \/ (shad (il_S L) <= a < shad (il_S L) + 14) -> m2 (wa a) = m1 (wa a)).
  { intros a Ha.
    pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
    assert (Ra : 0 <= a < 2^64) by (destruct Ha as [H|[H|[H|[H|H]]]]; lia).
    apply PR2; rewrite (wa_unsigned a Ra).
    - destruct Ha as [H|[H|[H|[H|H]]]].
      + left. unfold USTACK_TOP. lia.
      + right; right; right; left. exists f, k. split; [exact INf| lia].
      + right; right; right; left. exists f, k. split; [exact INf| lia].
      + right; right; left. exists (il_As L), 7176. split; [exact IN| lia].
      + do 4 right. exists f, k. split; [exact INf|].
        pose proof (shad_mono f (il_S L) fS) as M1. pose proof (shad_mono (il_S L + 112) (f + fs_size k) ltac:(lia)) as M2.
        rewrite (shad_add (il_S L) 112) in M2 by lia. change (112 / 8) with 14 in M2. lia.
    - destruct Ha as [H|[H|[H|[H|H]]]]; lia. }
  destruct (irg_mid_agree L (irg_s1 s) ni ai no ao to msg adler p1 p2 p3 pad j resv (wz ISY_RST_RA) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (spb - 144) m1 m2 AG WM2 BZ FR1 CELLS1 ZS1 GA1 GT1) as (FR2 & CELLS2 & ZS2 & GA2 & GT2).
  (* leg 2 *)
  pose proof (iresetG_w2 RT AF lo f k L (irg_s1 s) ni ai no ao adler p1 p2 p3 pad j resv
                (wz ISY_RST_RA) (wz spb) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x9 x21 x23 x24 x25 x26 x27
                w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 w3 w4 w5 w6 Σ F2 fc2 m2) as W2.
  cbv zeta in W2. rewrite EUB in W2.
  specialize (W2 LAY RWR ST2 ltac:(lia) LOS SPH MI2 SLO AsLO ART2 LOW IN INf fS Sf FR2 CELLS2 ZS2 GA2 GT2).
  eapply (cps_realizes asegs _ _ T cf2 (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt asegs _) W2 ms0 E)) Hc2').
  intros cf3 Hc3. apply Hk. apply (ASTA_conseq RT Σ _ _ _ cf3 Hc3).
  intros ms (m3 & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & -> & MU3 & WM3 & MI3 & ST3 & CELLS3 & ZS3 & GA3 & GT3).
  unfold ISY_RST_RA. rewrite (ret_pc_even 0xa2670) by (first [lia | reflexivity]).
  exists m3. do 16 eexists. split; [reflexivity|].
  split; [exact (irg_AM RT AF Σ f k L lo spb m2 ART2 LOW SPH IN INf fS Sf m3 MU3 WM3)|].
  split; [exact MI3|].
  split; [exact (wmono_trans asegs m m1 m3 WM1 (wmono_trans asegs m1 m2 m3 WM2 WM3))|].
  split; [exact ST3|]. split; [exact CELLS3|]. split; [exact ZS3|]. split; [exact GA3|]. split; [exact GT3|].
  intros a HC HO.
  assert (NH : ~ (il_S L + 40 <= bv_unsigned a < il_S L + 40 + 16)) by (unfold irg_W in HO; cbn [outside] in HO; destruct HO as (_ & O2 & _); lia).
  assert (HC' : aclient (rt_live RT Σ) (rt_frames RT Σ) (spb - 144) (bv_unsigned a)).
  { apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) spb (rt_live RT Σ) (rt_frames RT Σ) (spb - 144) (bv_unsigned a) HC); [intros e H; exact H| intros e H; exact H| lia]. }
  rewrite (MU3 a HO). rewrite (PR2 a HC' NH). exact (MU1 a HO).
Qed.

End ISYRC.
