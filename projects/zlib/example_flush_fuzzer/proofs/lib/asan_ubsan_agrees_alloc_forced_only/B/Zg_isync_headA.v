(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Zg_adler32_loops.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms RefInflateSafeD RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dimgA Z_iimgA Zg_isync_defsA Zg_isync_proA Zg_isync_chkA Zg_isync_epiA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** the 40 bytes below the 13 saves as one CB cell *)
Lemma isy_frame_low : forall (m : mem) A (low saved : list cell), rw_cells bsegs m A (low ++ saved) -> cells_size low = 40%nat ->
  exists j, rw_cells bsegs m A (CB 40 j :: saved).
Proof.
  intros m A low saved H SZ. exists (cells_bytes low).
  pose proof H as [[W _] _]. apply cells_wf_app in W. destruct W as [Wl Ws].
  apply (rw_cells_recast m A (low ++ saved) _ H).
  - cbn [cells_wf]. split; [| exact Ws]. cbn [cell_wf]. rewrite (cells_bytes_length low Wl). exact SZ.
  - cbn [cells_bytes cbytes]. rewrite cells_bytes_app. reflexivity.
Qed.

Lemma isy_head : forall (usp lo : Z) (L : ilay) (s : inflate_state) (ni ai ti no ao to msg adler : Z) (p1 p2 p3 : list byte) (dt resv : word)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  HEAD <= is_mode s <= SYNC -> 0 <= ai < 2^31 -> 0 <= is_bits s < 64 ->
  stk bsegs m lo usp -> lo <= usp - 144 -> 0x7fff7f800000 <= lo -> usp < 2^63 ->
  As + 7176 <= lo -> (usp <= S \/ S + 112 <= lo) ->
  mem_inv bsegs m -> isy_shb_cells m ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) -> zsh bsegs m S 14 ->
  rw_cells bsegs m As (isA_cells haII L s) -> zsh bsegs m As 897 ->
  evt bsegs (fun ms => exists (m1 : mem),
      munch [(usp - 144, usp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ isy_shb_cells m1
      /\ rw_cells bsegs m1 S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) /\ zsh bsegs m1 S 14
      /\ rw_cells bsegs m1 As (isA_cells haII L s) /\ zsh bsegs m1 As 897
      /\ ((~ (ai = 0 /\ is_bits s < 8)
           /\ stk bsegs m1 lo (usp + -144)
           /\ (exists j0 j8 j16 j24 jp b0 b1 b2 b3 : list byte,
                 rw_cells bsegs m1 (usp + -144) (isy_low j0 j8 j16 j24 jp b0 b1 b2 b3 ++ isy_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
           /\ exists y12 y13 : word,
              ms = MS (isy_chk_regs L ra (wz (usp + -144)) gp tp t0 t1 t2 s1 a6 a7 s2 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 (wz (S + 8)) y12 y13)
                      F (wz ISY_B) fc None m1 (seg_rom bsegs))
          \/ (ai = 0 /\ is_bits s < 8
           /\ stk bsegs m1 lo usp
           /\ exists y12 y13 y14 y15 : word,
              ms = MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz (-5)) (wz (-5)) y12 y13 y14 y15 a6 a7
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (ret_pc ra) fc None m1 (seg_rom bsegs))))
    (MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ISY_ENTRY) fc None m (seg_rom bsegs)).
Proof.
  intros until m. cbv zeta. intros LAY MR AIR BR ST LO LOS SPH AsLO SSP MI CC CELLS ZS GA ZA.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. pose proof (shad_range (il_As L) ltac:(lia)) as SRA. unfold K_HIGH_SHADOW_hi in SR, SRA.
  pose proof (eq_refl : SHB = 2147450880) as ESHB.
  destruct CC as (G1 & G2). unfold ISY_GOT_SHB, ISY_SHB_VAR in G1, G2.
  (* the frame and the saves *)
  eapply evt_cut; [ exact (isy_wA usp lo (il_S L) ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                             F fc m ST LO LOS SPH MI) |].
  intros ms1 (m1 & j0 & j8 & j16 & j24 & jp & b0 & b1 & b2 & b3 & -> & MU & WM & MI1 & ST1 & FR).
  unfold zs_pub, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  transport_after_call bsegs m m1 MU WM.
  assert (CC1 : isy_shb_cells m1) by (split; assumption).
  assert (CELLS1 : rw_cells bsegs m1 (il_S L) (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv))
    by (unfold zs_pub, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact CELLS).
  assert (GA1 : rw_cells bsegs m1 (il_As L) (isA_cells haII L s))
    by (unfold isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; exact GA).
  assert (ZS1 : zsh bsegs m1 (il_S L) 14) by (first [ exact ZS | apply (zsh_munch bsegs _ m m1 _ _ ZS MU); disjoint_goal ]).
  assert (ZA1 : zsh bsegs m1 (il_As L) 897) by (first [ exact ZA | apply (zsh_munch bsegs _ m m1 _ _ ZA MU); disjoint_goal ]).
  (* the checks *)
  pose proof (isy_wC L s ni ai ti no ao to msg adler p1 p2 p3 dt resv ra (wz (usp + -144)) gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1) as HC.
  cbv zeta in HC.
  eapply evt_cut;
    [ apply HC; [exact LAY | exact MR | exact AIR | exact BR | exact MI1 | exact CC1 | exact CELLS1 | exact ZS1 | exact GA1 | exact ZA1] |].
  clear HC.
  intros ms2 (y12 & y13 & [(NB & ->) | (Z1 & Z2 & ->)]).
  - (* cut B *)
    apply evt_done. exists m1.
    split; [exact MU|]. split; [exact WM|]. split; [exact MI1|]. split; [exact CC1|].
    split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    left. split; [exact NB|]. split; [exact ST1|]. split; [do 9 eexists; exact FR|]. do 2 eexists. reflexivity.
  - (* Z_BUF_ERROR: the exit *)
    destruct (isy_frame_low m1 _ _ _ FR eq_refl) as (j & FR').
    unfold isy_chk_regs. cbv zeta.
    eapply evt_mono;
      [ exact (isy_wX usp lo (-5) j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ gp tp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                      F fc m1 ST1 LO LOS SPH MI1 FR') |].
    intros ms3 (-> & ST3). exists m1.
    split; [exact MU|]. split; [exact WM|]. split; [exact MI1|]. split; [exact CC1|].
    split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    right. split; [exact Z1|]. split; [exact Z2|]. split; [exact ST3|]. do 4 eexists. reflexivity.
Qed.
