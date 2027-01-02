(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateSync RefInflateSafeD RefInflateSafeS2 ZSyncStep ZSyncStep2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dimgA Z_iimgA Zg_isync_defsA Zg_isync_chkA Zg_isync_cmtA Zg_iresetGA Zg_isync_rstA Zg_isync_epiA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_isync_headA Zg_isync_midA Zg_isync_rstcA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** the carved frame as its parts: the four slots, the padding, buf, the saves *)
Lemma isy_frame_split : forall (m : mem) A (j0 j8 j16 j24 jp b0 b1 b2 b3 : list byte) (saved : list cell),
  rw_cells bsegs m A (isy_low j0 j8 j16 j24 jp b0 b1 b2 b3 ++ saved) ->
  rw_cells bsegs m A (isy_slots4 j0 j8 j16 j24) /\ rw_cells bsegs m (A + 32) [CB 4 jp]
  /\ (exists hb, rw_cells bsegs m (A + 36) [CB 4 hb]) /\ rw_cells bsegs m (A + 40) saved.
Proof.
  intros m A j0 j8 j16 j24 jp b0 b1 b2 b3 saved H.
  destruct (proj1 (rw_cells_app m A (isy_slots4 j0 j8 j16 j24) ([CB 4 jp] ++ ([CB 1 b0; CB 1 b1; CB 1 b2; CB 1 b3] ++ saved))) H) as [H1 H2].
  change (Z.of_nat (cells_size (isy_slots4 j0 j8 j16 j24))) with 32 in H2.
  destruct (proj1 (rw_cells_app m (A + 32) [CB 4 jp] ([CB 1 b0; CB 1 b1; CB 1 b2; CB 1 b3] ++ saved)) H2) as [H3 H4].
  change (Z.of_nat (cells_size [CB 4 jp])) with 4 in H4. replace (A + 32 + 4) with (A + 36) in H4 by lia.
  destruct (proj1 (rw_cells_app m (A + 36) [CB 1 b0; CB 1 b1; CB 1 b2; CB 1 b3] saved) H4) as [H5 H6].
  change (Z.of_nat (cells_size [CB 1 b0; CB 1 b1; CB 1 b2; CB 1 b3])) with 4 in H6. replace (A + 36 + 4) with (A + 40) in H6 by lia.
  destruct (rw_cells_forget bsegs m (A + 36) _ H5) as (hb & H7).
  change (cells_size [CB 1 b0; CB 1 b1; CB 1 b2; CB 1 b3]) with 4%nat in H7.
  split; [exact H1|]. split; [exact H3|]. split; [exists hb; exact H7| exact H6].
Qed.

(** ... and back: any four-slot cell list of 32 bytes, the padding, buf, the saves *)
Lemma isy_frame_join : forall (m : mem) A (sl : list cell) (jp hb : list byte) (saved : list cell), cells_size sl = 32%nat ->
  rw_cells bsegs m A sl -> rw_cells bsegs m (A + 32) [CB 4 jp] -> rw_cells bsegs m (A + 36) [CB 4 hb] -> rw_cells bsegs m (A + 40) saved ->
  rw_cells bsegs m A (sl ++ CB 4 jp :: CB 4 hb :: saved).
Proof.
  intros m A sl jp hb saved SZ H1 H2 H3 H4.
  apply (proj2 (rw_cells_app m A sl (CB 4 jp :: CB 4 hb :: saved))). split; [exact H1|]. rewrite SZ. change (Z.of_nat 32) with 32.
  apply (proj2 (rw_cells_app m (A + 32) [CB 4 jp] (CB 4 hb :: saved))). split; [exact H2|].
  change (Z.of_nat (cells_size [CB 4 jp])) with 4. replace (A + 32 + 4) with (A + 36) by lia.
  apply (proj2 (rw_cells_app m (A + 36) [CB 4 hb] saved)). split; [exact H3|].
  change (Z.of_nat (cells_size [CB 4 hb])) with 4. replace (A + 36 + 4) with (A + 40) by lia. exact H4.
Qed.

(** what the walk needs of the state after the first-time step and the search *)
Lemma isy_sG_facts : forall s g, is_mode s <> SYNC ->
  is_mode (iset_have (sync_enter s) g) = SYNC
  /\ is_wbits (iset_have (sync_enter s) g) = is_wbits s
  /\ is_reqbits (iset_have (sync_enter s) g) = is_reqbits s
  /\ is_reqwrap (iset_have (sync_enter s) g) = is_reqwrap s
  /\ (forall pad, isT_cells (iset_have (sync_enter s) g) pad = isT_cells s pad)
  /\ is_flags (sync_enter s) = is_flags s.
Proof.
  intros s g NS. rewrite (sync_enter_form s NS). destruct (enter_hb (is_hold s) (is_bits s)) as [[h b] gg].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [intros pad; reflexivity| reflexivity].
Qed.

Lemma isy_rawB : forall (usp lo : Z) (L : ilay) (s : inflate_state) (d : list byte) (ni ai ti no ao to msg adler : Z) (p1 p2 p3 pad : list byte) (dt resv : word)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  HEAD <= is_mode s <= SYNC -> is_mode s <> SYNC -> 0 <= is_bits s < 40 -> 0 <= is_hold s < 2^64 ->
  0 <= is_flags s < 2^31 -> is_wbits s = is_reqbits s -> 0 < is_reqbits s < 2^31 -> 0 <= is_reqwrap s < 2^31 ->
  ai = Z.of_nat (length d) -> ai < 2^31 -> 0 < ni -> ni + ai < 2^47 -> 0 <= ti -> ti + ai < 2^63 -> 0 <= to < 2^64 ->
  stk bsegs m lo usp -> lo + 288 <= usp -> 0x7fff7f800000 <= lo -> usp + 16 <= 2^47 ->
  As + 7176 <= lo -> (usp <= S \/ S + 112 <= lo) ->
  (As + 7176 <= shad As \/ shad As + 897 <= As) -> (S + 112 <= shad As \/ shad As + 897 <= S) ->
  (ni + ai <= lo \/ usp <= ni) -> (ni + ai <= As \/ As + 7176 <= ni) ->
  (forall i, 0 <= i < ai -> shad (ni + i) < As \/ As + 7176 <= shad (ni + i)) ->
  (As + 7176 <= ISY_GOT_SHB \/ ISY_SHB_VAR + 8 <= As) -> (S + 112 <= ISY_GOT_SHB \/ ISY_SHB_VAR + 8 <= S) ->
  mem_inv bsegs m -> isy_shb_cells m ->
  bytes_at bsegs m ni d -> acc bsegs m ni ai ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) -> zsh bsegs m S 14 ->
  rw_cells bsegs m As (isA_cells haII L s) -> rw_cells bsegs m (As + 7160) (isT_cells s pad) -> zsh bsegs m As 897 ->
  evt bsegs (fun ms => exists (m' : mem),
      munch (isy_rstcWB L lo usp) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo usp
      /\ zsh bsegs m' S 14 /\ zsh bsegs m' As 897
      /\ ((ai = 0 /\ is_bits s < 8
           /\ rw_cells bsegs m' S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv)
           /\ rw_cells bsegs m' As (isA_cells haII L s) /\ rw_cells bsegs m' (As + 7160) (isT_cells s pad)
           /\ exists y12 y13 y14 y15 : word,
              ms = MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz (-5)) (wz (-5)) y12 y13 y14 y15 a6 a7
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (ret_pc ra) fc None m' (seg_rom bsegs))
          \/ (~ (ai = 0 /\ is_bits s < 8)
              /\ let sE := sync_enter s in
                 let got := fst (syncsearch_loop (bz8 d) (is_have sE) 0) in
                 let len := snd (syncsearch_loop (bz8 d) (is_have sE) 0) in
                 0 <= len <= ai
                 /\ ((got <> 4
                      /\ rw_cells bsegs m' S (zs_pub (ni + len) (ai - len) (ti + len) no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv)
                      /\ rw_cells bsegs m' As (isA_cells haII L (iset_have sE got))
                      /\ rw_cells bsegs m' (As + 7160) (isT_cells s pad)
                      /\ exists z5 z6 z7 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word,
                         ms = MS (mkR ra (wz usp) gp tp z5 z6 z7 s0 s1 (wz (-3)) (wz (-3)) z12 z13 z14 z15 z16 z17
                                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31)
                                 F (ret_pc ra) fc None m' (seg_rom bsegs))
                     \/ (got = 4
                      /\ rw_cells bsegs m' S (zs_pub (ni + len) (ai - len) (ti + len) no ao to p1 p2
                                               ++ irgb_priv0 L (if is_reqwrap s =? 0 then adler else Z.land (is_reqwrap s) 1) p3 resv)
                      /\ rw_cells bsegs m' As (isA_cells haII L (isy_rst_st (irg_keep (irg_s1 (iset_have sE got))) (is_flags s)))
                      /\ rw_cells bsegs m' (As + 7160) (isT_cells (irg_keep (irg_s1 (iset_have sE got))) pad)
                      /\ exists z5 z6 z7 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word,
                         ms = MS (mkR ra (wz usp) gp tp z5 z6 z7 s0 s1 (wz 0) (wz 0) z12 z13 z14 z15 z16 z17
                                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31)
                                 F (ret_pc ra) fc None m' (seg_rom bsegs))))))
    (MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ISY_ENTRY) fc None m (seg_rom bsegs)).
Proof.
  intros until m. cbv zeta.
  intros LAY MR NS BR HR FLR WB RBR RWR EAI AIR NI0 NIH TI0 TIH TOR ST LO288 LOS SPH AsLO SSP SAA SAS NIS NIA NSA GAs GS MI CC
         BY ACC CELLS ZS GA GT ZA.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & _). unfold apart in AP.
  assert (AI0 : 0 <= ai) by lia.
  unfold ISY_GOT_SHB, ISY_SHB_VAR in GAs, GS.
  (* the entry: the frame, the checks *)
  pose proof (isy_head usp lo L s ni ai ti no ao to msg adler p1 p2 p3 dt resv
                ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m) as HH.
  cbv zeta in HH.
  eapply evt_cut;
    [ apply HH; [exact LAY | exact MR | lia | lia | exact ST | lia | exact LOS | lia | exact AsLO | exact SSP | exact MI | exact CC
                | exact CELLS | exact ZS | exact GA | exact ZA] |].
  clear HH.
  intros ms1 (m1 & MU1 & WM1 & MI1 & CC1 & CELLS1 & ZS1 & GA1 & ZA1 & ALT1).
  assert (GT1 : rw_cells bsegs m1 (il_As L + 7160) (isT_cells s pad)).
  { eapply (rw_cells_transport bsegs _ m m1); [exact GT| exact MU1| exact WM1|].
    unfold isT_cells. cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (BY1 : bytes_at bsegs m1 ni d).
  { eapply (bytes_at_transport bsegs _ m m1); [exact BY | exact MU1 |]. cbn [disjoint_from]. lia. }
  assert (ACC1 : acc bsegs m1 ni ai).
  { apply (acc_munchB _ m m1 ni ai ACC MU1). intros i Hi.
    pose proof (shad_range (ni + i) ltac:(lia)) as SRi. unfold K_HIGH_SHADOW_hi in SRi.
    cbn [disjoint_from]. lia. }
  destruct ALT1 as [(NB & ST1 & (j0 & j8 & j16 & j24 & jp & b0 & b1 & b2 & b3 & FR) & y12 & y13 & ->)
                   |(Z1 & Z2 & ST1 & y12 & y13 & y14 & y15 & ->)].
  2:{ (* Z_BUF_ERROR *)
      apply evt_done. exists m1.
      split.
      { unfold isy_rstcWB. intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & _).
        rewrite (MU1 a); [reflexivity| cbn [outside]; repeat split; lia]. }
      split; [exact WM1|]. split; [exact MI1|]. split; [exact ST1|]. split; [exact ZS1|]. split; [exact ZA1|].
      left. split; [exact Z1|]. split; [exact Z2|]. split; [exact CELLS1|]. split; [exact GA1|]. split; [exact GT1|].
      do 4 eexists. reflexivity. }
  (* cut B: the frame's parts *)
  destruct (isy_frame_split m1 (usp + -144) j0 j8 j16 j24 jp b0 b1 b2 b3 _ FR) as (SL1 & PAD1 & (hb & BUF1) & SAV1).
  unfold isy_chk_regs. cbv zeta.
  (* the first-time step, the search, the commit *)
  pose proof (isy_midB (usp + -144) L s d hb ni ai ti no ao to msg adler p1 p2 p3 dt resv j0 j8 j16 j24
                ra gp tp t0 t1 t2 (wz (il_S L + 72)) s1 y12 y13 (wz 32) a6 a7 s2 s3 (wz (Z.shiftr (il_S L + 72) 3 + SHB))
                s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1) as HM.
  cbv zeta in HM.
  eapply evt_cut;
    [ apply HM; [exact LAY | exact MR | exact BR | exact HR | lia | exact NS | exact EAI | exact AIR | exact NI0 | exact NIH | exact TI0
                | exact TIH | exact TOR | lia | lia | lia | lia | exact SAA | exact SAS | lia | exact NIA | exact NSA | exact MI1
                | exact BY1 | exact ACC1 | exact CELLS1 | exact ZS1 | exact GA1 | exact ZA1 | exact BUF1 | exact SL1] |].
  clear HM.
  intros ms2 (m2 & hb' & MU2 & WM2 & MI2 & CELLS2 & ZS2 & ZA2 & GA2 & BUF2 & GR & LR & ALT2).
  unfold isy_midWB in MU2.
  assert (GT2 : rw_cells bsegs m2 (il_As L + 7160) (isT_cells s pad)).
  { eapply (rw_cells_transport bsegs _ m1 m2); [exact GT1| exact MU2| exact WM2|].
    unfold isT_cells. cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (PAD2 : rw_cells bsegs m2 (usp + -144 + 32) [CB 4 jp]).
  { eapply (rw_cells_transport bsegs _ m1 m2); [exact PAD1| exact MU2| exact WM2|]. cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (SAV2 : rw_cells bsegs m2 (usp + -144 + 40) (isy_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { eapply (rw_cells_transport bsegs _ m1 m2); [exact SAV1| exact MU2| exact WM2|].
    unfold isy_saved. cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (ST2 : stk bsegs m2 lo (usp + -144)).
  { eapply (stk_transport_disjoint bsegs _ m1 m2); [exact ST1 | exact MU2 | exact WM2 |]. cbn [disjoint_from]. lia. }
  assert (LO2 : lo <= usp - 144) by lia.
  assert (SPH2 : usp < 2^63) by lia.
  destruct (isy_sG_facts s (fst (syncsearch_loop (bz8 d) (is_have (sync_enter s)) 0)) NS) as (EMG & EWG & ERBG & ERWG & ETG & EFL).
  destruct ALT2 as [(E4 & SL2 & v5 & v6 & v7 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & v28 & v29 & v30 & v31 & ->)
                   |(N4 & SL2 & v5 & v6 & v7 & v9 & v12 & v13 & v14 & v15 & v16 & v17 & v18 & v19 & v23 & v25 & v26 & v28 & v29 & v30 & v31 & ->)].
  - (* have = 4: the reset, the restores, the exit *)
    assert (CC2 : isy_shb_cells m2).
    { destruct CC1 as (G1 & G2). unfold ISY_GOT_SHB, ISY_SHB_VAR in G1, G2. unfold isy_shb_cells, ISY_GOT_SHB, ISY_SHB_VAR. split.
      - eapply (ro_cells_transport bsegs _ m1 m2); [exact G1 | exact MU2 |]. cbn [cells_size csize Nat.add disjoint_from]. lia.
      - eapply (ro_cells_transport bsegs _ m1 m2); [exact G2 | exact MU2 |]. cbn [cells_size csize Nat.add disjoint_from]. lia. }
    assert (LAYG : ilay_okA haII L (iset_have (sync_enter s) (fst (syncsearch_loop (bz8 d) (is_have (sync_enter s)) 0)))).
    { destruct (sync_enter_keep s) as (_ & _ & _ & KB).
      assert (KG : is_window_blk (iset_have (sync_enter s) (fst (syncsearch_loop (bz8 d) (is_have (sync_enter s)) 0))) = is_window_blk s)
        by (rewrite <- KB; reflexivity).
      unfold ilay_okA in *. rewrite KG. exact LAY. }
    assert (FRA2 : rw_cells bsegs m2 (usp + -144) (isy_slots4r L ++ CB 4 jp :: CB 4 hb' :: isy_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      by (apply isy_frame_join; [reflexivity | exact SL2 | exact PAD2 | exact BUF2 | exact SAV2]).
    pose proof (isy_rstcB usp lo L (iset_have (sync_enter s) (fst (syncsearch_loop (bz8 d) (is_have (sync_enter s)) 0)))
                  (ni + snd (syncsearch_loop (bz8 d) (is_have (sync_enter s)) 0)) (ai - snd (syncsearch_loop (bz8 d) (is_have (sync_enter s)) 0))
                  (ti + snd (syncsearch_loop (bz8 d) (is_have (sync_enter s)) 0)) no ao to
                  (ti + snd (syncsearch_loop (bz8 d) (is_have (sync_enter s)) 0)) (is_flags (sync_enter s)) msg adler p1 p2 p3 pad jp hb' dt resv
                  ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  gp tp v5 v6 v7 (wz (il_S L + 72)) v11 v12 v13 v14 v15 v16 v17 (wz (Z.shiftr (il_S L + 72) 3 + SHB)) v28 v29 v30 v31 F fc m2) as HRC.
    cbv zeta in HRC.
    eapply evt_mono;
      [ apply HRC; [exact LAYG | rewrite EMG; unfold HEAD, SYNC; lia | rewrite EWG, ERBG; exact WB | rewrite ERBG; exact RBR
                  | rewrite ERWG; exact RWR | rewrite EFL; exact FLR | exact ST2 | lia | exact LOS | exact SPH | exact AsLO | exact SSP
                  | exact SAA | exact SAS | exact CC2 | exact MI2 | exact CELLS2 | exact ZS2 | exact GA2 | rewrite ETG; exact GT2 | exact ZA2
                  | exact FRA2] |].
    clear HRC.
    intros ms3 (m3 & MU3 & WM3 & MI3 & ST3 & CELLS3 & ZS3 & ZA3 & GA3 & GT3 & REGS).
    unfold isy_rstcWB in MU3. rewrite ERWG in CELLS3. rewrite EFL in GA3.
    exists m3.
    split.
    { unfold isy_rstcWB. intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & O2 & O3 & O4 & _).
      rewrite (MU3 a), (MU2 a), (MU1 a); [reflexivity| cbn [outside]; repeat split; lia..]. }
    split; [exact (wmono_trans bsegs m m2 m3 (wmono_trans bsegs m m1 m2 WM1 WM2) WM3)|].
    split; [exact MI3|]. split; [exact ST3|]. split; [exact ZS3|]. split; [exact ZA3|].
    right. split; [exact NB|]. split; [exact LR|]. right.
    split; [exact E4|]. split; [exact CELLS3|]. split; [exact GA3|]. split; [exact GT3| exact REGS].
  - (* have <> 4: Z_DATA_ERROR, the exit *)
    assert (FRJ : rw_cells bsegs m2 (usp + -144) (isy_slots4 j0 j8 j16 j24 ++ CB 4 jp :: CB 4 hb' :: isy_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      by (apply isy_frame_join; [reflexivity | exact SL2 | exact PAD2 | exact BUF2 | exact SAV2]).
    destruct (isy_frame_low m2 (usp + -144) (isy_slots4 j0 j8 j16 j24 ++ [CB 4 jp; CB 4 hb'])
                (isy_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) FRJ eq_refl) as (j & FR').
    eapply evt_mono;
      [ exact (isy_wX usp lo (-3) j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ gp tp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                      F fc m2 ST2 LO2 LOS SPH2 MI2 FR') |].
    intros ms3 (-> & ST3). exists m2.
    split.
    { unfold isy_rstcWB. intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & O2 & O3 & O4 & _).
      rewrite (MU2 a), (MU1 a); [reflexivity| cbn [outside]; repeat split; lia..]. }
    split; [exact (wmono_trans bsegs m m1 m2 WM1 WM2)|].
    split; [exact MI2|]. split; [exact ST3|]. split; [exact ZS2|]. split; [exact ZA2|].
    right. split; [exact NB|]. split; [exact LR|]. left.
    split; [exact N4|]. split; [exact CELLS2|]. split; [exact GA2|]. split; [exact GT2|].
    do 13 eexists. reflexivity.
Qed.
