(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_isync_defsA Zg_isync_pureA Zg_isync_proA Zg_isync_chkA Zg_isync_cmtA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* set the address of a cell fact to a given (equal) expression *)
Local Ltac rw_addr H B :=
  lazymatch type of H with rw_cells _ _ ?A _ => first [ constr_eq A B | replace A with B in H by lia ] end.

Section ISYH.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM0 : stack_malloc_contract RT 0.
Variable PMc : Model -> Prop.
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** a client address of the state before the fake frame was pushed is neither in the new frame nor in its shadow
    (A/Zg_infl_proA5.v's fresh_frame_apart, restated here without that text's section) *)
Lemma isy_fresh_frame_apart : forall (Σ Σ1 : rts RT) (m1 : mem) (usp Fr x : Z),
  ART RT Σ1 m1 -> rt_frames RT Σ1 = (Fr, 0%nat) :: rt_frames RT Σ -> rt_live RT Σ1 = rt_live RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  usp + 16 <= 2^47 -> rt_sp0 RT Σ - STACK_WIN <= usp ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> ~ (Fr <= x < Fr + 64) /\ ~ (shad Fr <= x < shad Fr + 8).
Proof using AF.
  intros Σ Σ1 m1 usp Fr x HA1 FRS LV SP0 USPH LOWU H.
  assert (INF : In (Fr, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS; left; reflexivity).
  pose proof (af_frames_range RT AF Σ1 m1 Fr 0 HA1 INF) as (F0 & F1 & F2 & F3). change (fs_size 0) with 64 in F1, F2, F3.
  pose proof (af_frames_align RT AF Σ1 m1 Fr 0 HA1 INF) as (F64 & FSEG).
  pose proof (af_fshadow_apart RT AF Σ1 m1 Fr 0 HA1 INF) as (S1 & S2). change (fs_size 0) with 64 in S1, S2.
  rewrite (shad_add Fr 64) in S1, S2 by lia. change (64 / 8) with 8 in S1, S2.
  pose proof (shad_range Fr ltac:(ul)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (af_sp0_win RT AF Σ1 m1 HA1) as SPW. rewrite SP0 in F1, SPW.
  destruct H as [H|[H|[(p & k & Hin & H)|[(f & k & Hin & H)|(f & k & Hin & H)]]]].
  - split; ul.
  - pose proof (client_static_range x H). unfold shad, SHB in *. ul.
  - rewrite <- LV in Hin. split; [pose proof (F3 p k Hin); lia| pose proof (S1 p k Hin); lia].
  - assert (Hin1 : In (f, k) ([] ++ rt_frames RT Σ)) by exact Hin.
    pose proof (af_frames_disj RT AF Σ1 m1 Fr 0 f k [] (rt_frames RT Σ) HA1 ltac:(rewrite FRS; reflexivity) Hin1) as D. change (fs_size 0) with 64 in D.
    pose proof (fs_size_nonneg k). split; [lia|].
    pose proof (S2 f k ltac:(rewrite FRS; right; exact Hin)). lia.
  - assert (Hin1 : In (f, k) ([] ++ rt_frames RT Σ)) by exact Hin.
    pose proof (af_frames_disj RT AF Σ1 m1 Fr 0 f k [] (rt_frames RT Σ) HA1 ltac:(rewrite FRS; reflexivity) Hin1) as D. change (fs_size 0) with 64 in D.
    pose proof (fs_size_nonneg k).
    pose proof (af_fshadow_apart RT AF Σ1 m1 f k HA1 ltac:(rewrite FRS; right; exact Hin)) as (_ & T2).
    pose proof (T2 Fr 0%nat INF) as T. change (fs_size 0) with 64 in T. split; [lia|].
    pose proof (af_frames_align RT AF Σ1 m1 f k HA1 ltac:(rewrite FRS; right; exact Hin)) as (K64 & _).
    assert (E : (Fr + 64) / 8 = Fr / 8 + 8) by (replace (Fr + 64) with (Fr + 8 * 8) by lia; rewrite Z.div_add by lia; reflexivity).
    destruct D as [D|D].
    + pose proof (Z.div_le_mono (Fr + 64) f 8 ltac:(lia) D) as M. unfold shad in *. lia.
    + pose proof (Z.div_le_mono (f + fs_size k) Fr 8 ltac:(lia) D) as M. unfold shad in *. lia.
Qed.

Lemma isy_head_cps : forall (Σ : rts RT) (usp lo f : Z) (k : nat) (L : ilay) (s : inflate_state) (ni ai ti no ao to msg adler : Z) (p1 p2 p3 : list byte) (dt resv : word)
    (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ART RT Σ m -> mem_inv asegs m -> stk asegs m lo usp -> 0x7fff7f800000 <= lo -> lo + 0x10200 <= usp -> usp + 16 <= 2^47 -> usp mod 16 = 0 ->
  rt_sp0 RT Σ - STACK_WIN <= lo -> (length (rt_frames RT Σ) < FRAMES_MAX)%nat -> 1 <= rt_credit RT Σ ->
  ilay_okA haII L s -> HEAD <= is_mode s <= SYNC -> 0 <= ai < 2^31 -> 0 <= is_bits s < 64 ->
  In (As, 7176) (rt_live RT Σ) -> In (f, k) (rt_frames RT Σ) -> f <= S -> S + 112 <= f + fs_size k - 8 ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) -> zsh asegs m S 14 ->
  rw_cells asegs m As (isA_cells haII L s) ->
  cps asegs
    (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp (wz TP_A) t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                 t3 t4 t5 t6 F fc ISY_ENTRY m)))
    (fun cf => exists (Σ1 : rts RT) (spb Fr : Z),
       ASTA RT Σ1 PMc (fun ms => exists (m4 : mem) (hb j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
                                        (w0 w1 w2 e7 w3 w4 w5 w6 y12 y13 : word) (F2 : bvmap 5 word) (fc2 : bv 32),
           ((~ (ai = 0 /\ is_bits s < 8)
             /\ ms = MS (isy_chk_regs L usp spb Fr gp (wz TP_A) w0 w1 w2 e7 s4 s6 s7 w3 w4 w5 w6 (wz (S + 8)) y12 y13)
                        F2 (wz ISY_B) fc2 None m4 (seg_rom asegs))
            \/ (ai = 0 /\ is_bits s < 8
             /\ ms = MS (isy_chk_regs L usp spb Fr gp (wz TP_A) w0 w1 w2 e7 s4 s6 s7 w3 w4 w5 w6 (wz (-5)) y12 y13)
                        F2 (wz ISY_X) fc2 None m4 (seg_rom asegs)))
           /\ ART RT Σ1 m4 /\ mem_inv asegs m4 /\ wmono asegs m m4 /\ stk asegs m4 lo spb
           /\ rw_cells asegs m4 (usp + -104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
           /\ rw_cells asegs m4 (spb + 24) (isy_slots9 j24 j32 j40 j48 j56 j64 j72 j80 j88)
           /\ rw_cells asegs m4 Fr [C8 (wz ISY_MAGIC); C8 (wz ISY_DESCR); C8 (wz ISY_ENTRY)]
           /\ rw_cells asegs m4 (Fr + 32) [CB 4 hb] /\ rw_cells asegs m4 (shad Fr) ifake_sh
           /\ agree_on (aclient (rt_live RT Σ) (rt_frames RT Σ) usp) m m4) cf
       /\ (spb = usp + -224 \/ spb = usp + -240) /\ spb mod 32 = 0
       /\ rt_frames RT Σ1 = (Fr, 0%nat) :: rt_frames RT Σ /\ rt_live RT Σ1 = rt_live RT Σ /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ
       /\ rt_credit RT Σ1 = rt_credit RT Σ - 1).
Proof using AF SM0 FDO MST.
  intros until m. cbv zeta.
  intros HA0 MI0 STK0 LOS LOU USPH USP16 LOW FRMAX CRED LAY MR AIR BR INAs INsf SF1 SF2 CELLS0 ZSH0 GA0.
  intros T c Hc Hk.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R.
  assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - USP16; Z.div_mod_to_equations; lia).
  assert (CC : client_consts m) by exact (af_client_consts RT AF Σ m HA0).
  assert (MID : forall (spb : Z) (m1 : mem) (a1' : word) (js : list byte),
    (spb = usp + -224 \/ spb = usp + -240) -> spb mod 32 = 0 ->
    munch [(spb, usp)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 -> stk asegs m1 lo spb ->
    rw_cells asegs m1 (spb + 24) [CB 96 js] ->
    rw_cells asegs m1 (usp + -104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
    forall cf, ASTA RT Σ PMc (eq (entry_st (wz ISY_RA1) (wz spb) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spb) (wz 64) a1' (wz 1) a3 a4 a5 a6 a7
                                   (wz (il_S L)) s3 s4 s5 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6 F fc (e_stack_malloc 0) m1)) cf ->
    rz asegs cf T).
  { intros spb m1 a1' js HSPB SPB32 MU1 WM1 MI1 ST1 SL1 SAV1 cf Hcf. clear A32.
    assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; ul).
    assert (ART1 : ART RT Σ m1).
    { apply (af_frame RT AF Σ m m1 spb HA0 ltac:(ul)); [| exact WM1]. intros a Ha. apply MU1. cbn [outside]. split; [| exact I].
      intros R. apply Ha. left. ul. }
    (* the stack_malloc contract: the class-0 fake frame *)
    eapply (cps_realizes asegs _ _ _ cf).
    { eapply (SM0 Σ PMc (wz ISY_RA1) (wz spb) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spb) (wz 64) a1' (wz 1) a3 a4 a5 a6 a7
                (wz (il_S L)) s3 s4 s5 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6 F fc m1 lo FDO MST); try reflexivity.
      - left; reflexivity.
      - exact FRMAX.
      - exact CRED.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EUB. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|]. clear - SPB32. Z.div_mod_to_equations. lia. }
    { exact Hcf. }
    intros cf2 (Σ1 & Fr & Hc2 & FRS1 & LV1 & SP1 & CR1 & F0' & F64 & FUT).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PR2 & WF2 & WS2) & Hc2'). clear Hc2.
    destruct RS2 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & fc2 & ->).
    rewrite EUB in ST2, PR2.
    change (fs_size 0) with 64 in WF2, WS2. change (64 - 8) with 56 in WF2. change (64 / 8) with 8 in WS2.
    assert (INF : In (Fr, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
    pose proof (af_frames_range RT AF Σ1 m2 Fr 0 ART2 INF) as (_ & FR1' & _ & FRA). change (fs_size 0) with 64 in FR1', FRA. rewrite SP1 in FR1'.
    pose proof (af_frames_align RT AF Σ1 m2 Fr 0 ART2 INF) as (_ & FSEG).
    pose proof (af_frames_hi RT AF Σ1 m2 Fr 0 ART2 INF) as FPL. change (fs_size 0) with 64 in FPL.
    pose proof (shad_range Fr ltac:(ul)) as SRF. pose proof (shad_range (il_S L) ltac:(lia)) as SRS. unfold SHB, K_HIGH_SHADOW_hi in SRF, SRS.
    set (AC := aclient (rt_live RT Σ) (rt_frames RT Σ) usp).
    assert (ACL : forall x, AC x -> usp <= x \/ x < lo).
    { intros x Hx. exact (aclient_low' RT AF Σ m _ _ usp lo x HA0 LOW (fun e H => H) (fun e H => H) Hx). }
    assert (AG01 : agree_on AC m m1).
    { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [outside]. split; [| exact I]. destruct (ACL x Hx); lia. }
    assert (AG12 : agree_on AC m1 m2).
    { apply (agree_of_pres _ _ _ _ _ _ PR2). intros x Hx. apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) usp); [exact Hx| intros e He; exact He| intros e He; exact He| lia]. }
    destruct (wr_at_rw_CB m2 Fr 24 (wr_at_sub m2 Fr 56 Fr 24 WF2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh & HDR).
    destruct (wr_at_rw_CB m2 (Fr + 32) 4 (wr_at_sub m2 Fr 56 (Fr + 32) 4 WF2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (hb & HBUF).
    destruct (wr_at_rw_CB m2 (shad Fr) 8 WS2 ltac:(lia)) as (js8 & SHF).
    change (Z.to_nat 24) with 24%nat in HDR. change (Z.to_nat 4) with 4%nat in HBUF. change (Z.to_nat 8) with 8%nat in SHF.
    assert (STKL : forall y, spb <= y < usp -> aclient (rt_live RT Σ) (rt_frames RT Σ) spb y) by (intros y Hy; left; ul).
    assert (SL2 : rw_cells asegs m2 (spb + 24) [CB 96 js]).
    { apply (rw_cells_agree_nw asegs m1 m2 _ _ SL1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL. cbn [cells_size csize Nat.add] in Hy. lia. }
    assert (SAV2 : rw_cells asegs m2 (usp + -104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { apply (rw_cells_agree_nw asegs m1 m2 _ _ SAV1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL. unfold isaved_regs in Hy. cbn [cells_size csize Nat.add] in Hy. lia. }
    (* the slots 24 .. 88 and the cell at 112 out of the frame's junk *)
    apply (rw_cells_split_CB asegs _ _ [] 96 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 16; 8]%nat) in SL2; [| reflexivity]. cbn [mk_CB_cells app] in SL2.
    assert (SLx : exists j24 j32 j40 j48 j56 j64 j72 j80 j88 jp j112,
               rw_cells asegs m2 (spb + 24) (isy_slots9 j24 j32 j40 j48 j56 j64 j72 j80 j88 ++ ([CB 16 jp] ++ [CB 8 j112]))) by (do 11 eexists; exact SL2).
    clear SL2. destruct SLx as (j24 & j32 & j40 & j48 & j56 & j64 & j72 & j80 & j88 & jp & j112 & SLx).
    apply rw_cells_app in SLx as (SLa & SLb). unfold isy_slots9 in SLb. cbn [cells_size csize Nat.add] in SLb.
    apply rw_cells_app in SLb as (_ & SLd). cbn [cells_size csize Nat.add] in SLd.
    rw_addr SLd (spb + 112).
    (* W1a *)
    eapply (cps_realizes asegs _ _ T cf2). 2: exact Hc2'.
    { eapply (asta_evt' RT AF Σ1 PMc _ _ MST). intros ms0 <-.
      exact (isy_wB usp spb Fr (il_S L) jh js8 j112 gp (wz TP_A) w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 s3 s4 s5 s6 s7 s8 s9 s11 w3 w4 w5 w6 F2 fc2 m2
               ltac:(ul) F64 FPL ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) ltac:(lia) HDR SHF SLd MI2). }
    cbv beta. intros cf3 Hc3.
    destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & y12 & y13 & -> & MU3 & WM3 & MI3 & HDR3 & SHF3 & SLd3) & Hc3'). clear Hc3.
    assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
    assert (ART3 : ART RT Σ1 m3).
    { apply (ART_of_munch RT AF Σ1 m2 m3 _ lo ART2 LOW1 MU3 WM3).
      apply wclient_cons; [intros x Hx; right; right; right; left; exists Fr, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
      apply wclient_cons; [intros x Hx; right; right; right; right; exists Fr, 0%nat; split; [exact INF| change (fs_size 0) with 64; rewrite (shad_add Fr 64) by lia; change (64 / 8) with 8; lia]|].
      apply wclient_cons; [intros x Hx; left; ul| apply wclient_nil]. }
    assert (AG23 : agree_on AC m2 m3).
    { apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn [outside].
      destruct (isy_fresh_frame_apart Σ Σ1 m2 usp Fr x ART2 FRS1 LV1 SP1 USPH ltac:(ul) Hx) as [N1 N2].
      destruct (ACL x Hx) as [K|K]; clear - N1 N2 K HSPB LOU; repeat split; lia. }
    assert (AG03 : agree_on AC m m3) by (eapply agree_trans; [eapply agree_trans; [exact AG01| exact AG12]| exact AG23]).
    assert (ACs : forall y, il_S L <= y < il_S L + 112 -> AC y).
    { intros y Hy. unfold AC. right; right; right; left. exists f, k. split; [exact INsf| lia]. }
    assert (ACsh : forall y, shad (il_S L) <= y < shad (il_S L) + 14 -> AC y).
    { intros y Hy. unfold AC. do 4 right. exists f, k. split; [exact INsf|].
      pose proof (shad_mono f (il_S L) SF1) as M1. pose proof (shad_mono (il_S L + 112) (f + fs_size k) ltac:(lia)) as M2.
      rewrite (shad_add (il_S L) 112) in M2 by lia. change (112 / 8) with 14 in M2. lia. }
    assert (ACst : forall y, il_As L <= y < il_As L + 7176 -> AC y).
    { intros y Hy. unfold AC. right; right; left. exists (il_As L), 7176. split; [exact INAs| exact Hy]. }
    assert (CELLS3 : rw_cells asegs m3 (il_S L) (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv)).
    { apply (rw_cells_agree_nw asegs m m3 _ _ CELLS0). eapply agree_sub; [exact AG03|]. intros x Hx. apply ACs.
      unfold zs_pub, izs_priv_cells in Hx. cbn [app cells_size csize Nat.add] in Hx. lia. }
    assert (ZSH3 : zsh asegs m3 (il_S L) 14).
    { apply (zsh_agree asegs m m3 _ _ ZSH0). intros y Hy. apply AG03. rewrite wa_unsigned by lia. apply ACsh. exact Hy. }
    assert (GA3 : rw_cells asegs m3 (il_As L) (isA_cells haII L s)).
    { apply (rw_cells_agree_nw asegs m m3 _ _ GA0). eapply agree_sub; [exact AG03|]. intros x Hx. apply ACst.
      unfold isA_cells in Hx. cbn [cells_size csize Nat.add] in Hx. lia. }
    assert (INAs1 : In (il_As L, 7176) (rt_live RT Σ1)) by (rewrite LV1; exact INAs).
    assert (SAV3 : rw_cells asegs m3 (usp + -104) (isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { eapply (rw_cells_transport asegs _ m2 m3); [exact SAV2| exact MU3| exact WM3|]. unfold isaved_regs. cbn [cells_size csize Nat.add disjoint_from]. ul. }
    assert (SLa3 : rw_cells asegs m3 (spb + 24) (isy_slots9 j24 j32 j40 j48 j56 j64 j72 j80 j88)).
    { eapply (rw_cells_transport asegs _ m2 m3); [exact SLa| exact MU3| exact WM3|]. unfold isy_slots9. cbn [cells_size csize Nat.add disjoint_from]. ul. }
    assert (HBUF3 : rw_cells asegs m3 (Fr + 32) [CB 4 hb]).
    { eapply (rw_cells_transport asegs _ m2 m3); [exact HBUF| exact MU3| exact WM3|]. cbn [cells_size csize Nat.add disjoint_from]. ul. }
    assert (STK3 : stk asegs m3 lo spb) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn [disjoint_from]; ul]).
    (* W1b *)
    eapply (cps_realizes asegs _ _ T cf3). 2: exact Hc3'.
    { eapply (asta_evt' RT AF Σ1 PMc _ _ MST). intros ms0 <-.
      exact (isy_wC RT AF usp spb Fr L s ni ai ti no ao to msg adler p1 p2 p3 dt resv
               gp (wz TP_A) w0 w1 w2 y12 y13 e5 e6 e7 s3 s4 s5 s6 s7 s11 w3 w4 w5 w6 Σ1 F2 fc2 m3
               LAY MR AIR BR MI3 ART3 INAs1 CELLS3 ZSH3 GA3). }
    cbv beta. intros cf4 Hc4.
    apply Hk. exists Σ1, spb, Fr.
    split; [| split; [exact HSPB| split; [exact SPB32| split; [exact FRS1| split; [exact LV1| split; [exact SP1| exact CR1]]]]]].
    apply (ASTA_conseq RT Σ1 _ _ _ cf4 Hc4). intros ms (z12 & z13 & ALT).
    exists m3, hb, j24, j32, j40, j48, j56, j64, j72, j80, j88, w0, w1, w2, e7, w3, w4, w5, w6, z12, z13, F2, fc2.
    split; [exact ALT|].
    split; [exact ART3|]. split; [exact MI3|].
    split; [exact (wmono_trans asegs m m1 m3 WM1 (wmono_trans asegs m1 m2 m3 WM2 WM3))|].
    split; [exact STK3|]. split; [exact SAV3|]. split; [exact SLa3|]. split; [exact HDR3|]. split; [exact HBUF3|]. split; [exact SHF3|].
    exact AG03. }
  destruct A32 as [A32|A32].
  - pose proof (isy_wA0 usp lo (il_S L) ra gp (wz TP_A) t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  STK0 ltac:(lia) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes asegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt asegs _) W ms0 E)) Hc).
    intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & j & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1 W.
    change (C8 (wz 0) :: CB 112 j :: isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      with ([C8 (wz 0); CB 112 j] ++ isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) in FR1.
    apply rw_cells_app in FR1 as (FRa & SAV1). cbn [cells_size csize Nat.add app] in SAV1. rw_addr SAV1 (usp + -104).
    apply (rw_cells_split_CB asegs _ _ [C8 (wz 0)] 112 _ [] [16; 96]%nat) in FRa; [| reflexivity]. cbn [mk_CB_cells app] in FRa.
    assert (FRx : exists ja jb, rw_cells asegs m1 (usp + -224) ([C8 (wz 0); CB 16 ja] ++ [CB 96 jb])) by (do 2 eexists; exact FRa).
    clear FRa. destruct FRx as (ja & jb & FRx). apply rw_cells_app in FRx as (_ & SLx). cbn [cells_size csize Nat.add] in SLx.
    rw_addr SLx (usp + -224 + 24).
    replace (usp - 224) with (usp + -224) in MU1 by lia.
    exact (MID (usp + -224) m1 a1' jb ltac:(left; reflexivity) ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1 SLx SAV1 cf1 Hc1').
  - pose proof (isy_wA16 usp lo (il_S L) ra gp (wz TP_A) t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                  STK0 ltac:(lia) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes asegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt asegs _) W ms0 E)) Hc).
    intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & jg0 & j & jg & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1 W.
    change (CB 16 jg0 :: C8 (wz 0) :: CB 96 j :: CB 16 jg :: isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      with ([CB 16 jg0; C8 (wz 0)] ++ ([CB 96 j] ++ ([CB 16 jg] ++ isaved_regs s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))) in FR1.
    apply rw_cells_app in FR1 as (_ & FR1). cbn [cells_size csize Nat.add] in FR1. rw_addr FR1 (usp + -240 + 24).
    apply rw_cells_app in FR1 as (SLx & FR1). cbn [cells_size csize Nat.add] in FR1.
    apply rw_cells_app in FR1 as (_ & SAV1). cbn [cells_size csize Nat.add app] in SAV1. rw_addr SAV1 (usp + -104).
    replace (usp - 240) with (usp + -240) in MU1 by lia.
    exact (MID (usp + -240) m1 a1' j ltac:(right; reflexivity) ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1 SLx SAV1 cf1 Hc1').
Qed.

End ISYH.
