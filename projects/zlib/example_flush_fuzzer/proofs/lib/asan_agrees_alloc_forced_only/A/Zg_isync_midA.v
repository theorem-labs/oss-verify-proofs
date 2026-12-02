(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateSync RefInflateSafeD RefInflateSafeS2 ZSyncStep ZSyncStep2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_isync_defsA Zg_isync_pureA Zg_isync_drnA Zg_isync_srchA Zg_isync_cmtA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** the search loop keeps got in 0..4 and advances at most over its input *)
Lemma ssl_range : forall l g n, 0 <= g <= 4 ->
  0 <= fst (syncsearch_loop l g n) <= 4 /\ n <= snd (syncsearch_loop l g n) <= n + Z.of_nat (length l).
Proof.
  induction l as [|b l IH]; intros g n Hg; cbn [syncsearch_loop length]; [cbn [fst snd Z.of_nat]; lia|].
  destruct (g <? 4) eqn:E; [|cbn [fst snd]; lia].
  apply Z.ltb_lt in E. cbv zeta.
  match goal with |- context [syncsearch_loop l ?g' (n + 1)] =>
    assert (Hg' : 0 <= g' <= 4) by (destruct (b =? _); [lia|]; destruct (negb (b =? 0)); lia);
    destruct (IH g' (n + 1) Hg') as [I1 I2] end.
  split; [exact I1|]. rewrite Nat2Z.inj_succ. lia.
Qed.

(** the write set of B -> the reset call: W2's (mode, hold / bits, have, buf) and W4's (have, the stream's first
    three words, the frame slots 24 .. 88) *)
Definition isy_midW (L : ilay) (Fr spb : Z) : list (Z * Z) :=
  [(il_As L + 8, il_As L + 12); (il_As L + 96, il_As L + 108); (il_As L + 156, il_As L + 160); (Fr + 32, Fr + 36);
   (il_S L, il_S L + 24); (spb + 24, spb + 96)].

Section ISYMID.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma isy_mid : forall (lo spb f Fr : Z) (k : nat) (L : ilay) (s : inflate_state) (d hb : list byte) (ni ai ti no ao to msg adler : Z) (p1 p2 p3 : list byte) (dt resv : word)
    (j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (x1 sp' gp tp x5 x6 x7 x8 x10 x12 x13 x14 x15 x17 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 : word) (Σ : rts RT) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  HEAD <= is_mode s <= SYNC -> 0 <= is_bits s < 40 -> 0 <= is_hold s < 2^64 -> - 2^31 <= is_flags s < 2^31 -> is_mode s <> SYNC ->
  ai = Z.of_nat (length d) -> ai < 2^31 -> 0 < ni -> ni + ai < 2^47 -> 0 <= ti -> ti + ai < 2^63 ->
  0x7fff7f800000 <= lo -> lo <= spb -> spb + 240 < 2^47 -> As + 7176 <= lo -> S + 112 <= lo ->
  0x61a000 <= Fr -> Fr mod 64 = 0 -> (Fr + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= Fr) -> Fr + 64 <= lo -> Fr + 64 < 2^47 ->
  apart Fr 64 As 7176 -> (As + 7176 <= shad Fr \/ shad Fr + 8 <= As) -> apart Fr 64 S 112 -> (S + 112 <= shad Fr \/ shad Fr + 8 <= S) ->
  (ni + ai <= Fr \/ Fr + 64 <= ni) -> (ni + ai <= As \/ As + 7176 <= ni) ->
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (As, 7176) (rt_live RT Σ) -> In (Fr, 0%nat) (rt_frames RT Σ) ->
  In (f, k) (rt_frames RT Σ) -> f <= S -> S + 112 <= f + fs_size k - 8 ->
  (exists q l, In (q, l) (rt_live RT Σ) /\ q <= ni /\ ni + ai <= q + l) ->
  bytes_at asegs m ni d ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) -> zsh asegs m S 14 ->
  rw_cells asegs m As (isA_cells haII L s) ->
  rw_cells asegs m (Fr + 32) [CB 4 hb] -> rw_cells asegs m (shad Fr) ifake_sh ->
  rw_cells asegs m (spb + 24) (isy_slots9 j24 j32 j40 j48 j56 j64 j72 j80 j88) ->
  evt asegs (fun ms => exists (m' : mem) (hb' : list byte),
      let sE := sync_enter s in
      let got := fst (syncsearch_loop (bz8 d) (is_have sE) 0) in
      let len := snd (syncsearch_loop (bz8 d) (is_have sE) 0) in
      munch (isy_midW L Fr spb) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' S (zs_pub (ni + len) (ai - len) (ti + len) no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv)
      /\ zsh asegs m' S 14
      /\ rw_cells asegs m' As (isA_cells haII L (iset_have sE got))
      /\ rw_cells asegs m' (Fr + 32) [CB 4 hb'] /\ rw_cells asegs m' (shad Fr) ifake_sh
      /\ 0 <= got <= 4 /\ 0 <= len <= ai
      /\ ((got = 4
           /\ rw_cells asegs m' (spb + 24)
                [C8 (wz (As + 28)); C8 (wz to); C8 (wz (S + 40)); C8 (wz (is_flags sE)); C8 (wz (Z.shiftr (As + 28) 3 + SHB));
                 C8 (wz (As + 8)); C8 (wz (Z.shiftr (As + 8) 3 + SHB)); C8 x10; C8 (wz As)]
           /\ exists y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word,
              ms = MS (mkR (wz ISY_RST_RA) sp' gp tp y5 y6 y7 x8 (wz spb) (wz S) y11 y12 y13 y14 y15 y16 y17
                           (wz S) x19 (wz (Z.shiftr (S + 16) 3 + SHB)) (wz (S + 16)) (wz (ti + len)) (wz (Z.shiftr (S + 40) 3 + SHB))
                           (wz Fr) x25 (wz SHB) x27 y28 y29 y30 y31)
                      F (wz ISY_IRESET) fc None m' (seg_rom asegs))
          \/ (got <> 4
           /\ exists y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y28 y29 y30 y31 : word,
              ms = MS (mkR y1 sp' gp tp y5 y6 y7 x8 (wz spb) x10 (wz (-3)) y12 y13 y14 y15 y16 y17
                           (wz S) x19 y20 y21 y22 y23 (wz Fr) x25 (wz SHB) x27 y28 y29 y30 y31)
                      F (wz ISY_X) fc None m' (seg_rom asegs))))
    (MS (mkR x1 sp' gp tp x5 x6 x7 x8 (wz spb) x10 (wz (S + 8)) x12 x13 x14 x15 (wz (Z.shiftr (S + 8) 3 + SHB)) x17
             (wz S) x19 x20 (wz As) x22 x23 (wz Fr) x25 (wz SHB) x27 x28 x29 x30 x31)
        F (wz ISY_B) fc None m (seg_rom asegs)).
Proof using AF.
  intros until m. cbv zeta.
  intros LAY MR BR HR FLR NS EAI AIR NI0 NIH TI0 TIH LOS LOB SPH AsLO SLO F0 F64 FHI FLO FH APA SHA APS SHS NIF NIA
         MI HA LOW IN INF INf fS Sf (q & l & INq & Q1 & Q2) BY CELLS ZS GA HBUF SHF SL.
  assert (HV : 0 <= is_have (sync_enter s) <= 4).
  { rewrite (sync_enter_form s NS). unfold enter_hb. cbv zeta. destruct (drain_hb _ _ _ []) as [[h b] buf].
    cbn [is_have iset_have]. unfold syncsearch. exact (proj1 (ssl_range buf 0 0 ltac:(lia))). }
  assert (EFL : is_flags (sync_enter s) = is_flags s).
  { rewrite (sync_enter_form s NS). destruct (enter_hb (is_hold s) (is_bits s)) as [[h b] g]. reflexivity. }
  assert (LAYE : ilay_okA haII L (sync_enter s)).
  { destruct (sync_enter_keep s) as (_ & _ & _ & KB). unfold ilay_okA in *. rewrite KB. exact LAY. }
  pose proof (ssl_range (bz8 d) (is_have (sync_enter s)) 0 HV) as [GR LR]. rewrite bz8_length in LR.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof (shad_range Fr ltac:(lia)) as SRF. unfold SHB, K_HIGH_SHADOW_hi in SRF.
  unfold apart in APA, APS.
  (* W2: the drain and the buf search *)
  eapply evt_cut.
  { exact (isy_wD RT AF lo Fr L s hb x1 sp' gp tp x5 x6 x7 x8 (wz spb) x10 (wz (il_S L + 8)) x12 x13 x14 x15
             (wz (Z.shiftr (il_S L + 8) 3 + SHB)) x17 (wz (il_S L)) x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 Σ F fc m
             LAY MR BR HR LOS AsLO SLO F0 F64 FHI FLO FH APA SHA MI HA LOW IN INF ZS GA HBUF SHF). }
  cbv beta. intros ms1 (m1 & hb' & y5 & y6 & y7 & y13 & y14 & y15 & y17 & y20 & y28 & y29 & y30 & y31 & -> & MU1 & WM1 & MI1 & ZS1 & GA1 & HBUF1 & SHF1).
  unfold isy_drnW in MU1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo HA LOW MU1 WM1).
    apply wclient_cons; [intros x Hx; right; right; left; exists (il_As L), 7176; split; [exact IN| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists (il_As L), 7176; split; [exact IN| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists (il_As L), 7176; split; [exact IN| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; right; left. exists Fr, 0%nat. split; [exact INF| change (fs_size 0) with 64; lia]. }
  assert (CELLS1 : rw_cells asegs m1 (il_S L) (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv)).
  { eapply (rw_cells_transport asegs _ m m1); [exact CELLS| exact MU1| exact WM1|].
    unfold zs_pub, izs_priv_cells. cbn [app cells_size csize Nat.add disjoint_from]. pose proof LAY as (_ & _ & AP & _). unfold apart in AP. lia. }
  assert (SL1 : rw_cells asegs m1 (spb + 24) (isy_slots9 j24 j32 j40 j48 j56 j64 j72 j80 j88)).
  { eapply (rw_cells_transport asegs _ m m1); [exact SL| exact MU1| exact WM1|].
    unfold isy_slots9. cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (BY1 : bytes_at asegs m1 ni d).
  { eapply (bytes_at_transport asegs _ m m1); try eassumption. cbn [disjoint_from]. lia. }
  pose proof (proj2 (af_acc_live RT AF Σ m1 q l ART1 INq)) as ACCq.
  pose proof (acc_sub asegs m1 q l ni ai ACCq Q1 Q2) as ACC1. clear ACCq.
  (* W3: the input search *)
  eapply evt_cut.
  { exact (isy_wE RT AF L (sync_enter s) d ni ai ti no ao to msg adler p1 p2 p3 dt resv
             (wz (Z.shiftr (il_As L + 8) 3 + SHB)) sp' gp tp y5 y6 y7 x8 (wz spb) x10 y13 y14 y15 y17 x19 y20 (wz (il_As L)) x22
             (wz (il_As L + 8)) (wz Fr) x25 x27 y28 y29 y30 y31 Σ F fc m1
             LAYE HV EAI AIR NI0 NIH BY1 ACC1 MI1 ART1 IN CELLS1 ZS1 GA1). }
  cbv beta. intros ms2 (z13 & z28 & z29 & z30 & z31 & ->).
  (* W4: commit, test have, set up the reset *)
  eapply evt_cut.
  { exact (isy_wG RT AF lo spb f k L (sync_enter s) ni ai ti no ao to msg adler
             (snd (syncsearch_loop (bz8 d) (is_have (sync_enter s)) 0)) (fst (syncsearch_loop (bz8 d) (is_have (sync_enter s)) 0))
             p1 p2 p3 dt resv j24 j32 j40 j48 j56 j64 j72 j80 j88
             (wz (Z.shiftr (il_As L + 8) 3 + SHB)) sp' gp tp (wz ai) x8 x10 (wz (il_S L + 8)) z13 x19 y20 x22 (wz (il_As L + 8)) (wz Fr) x25 x27
             z28 z29 z30 z31 Σ F fc m1
             LAYE ltac:(lia) ltac:(lia) GR NI0 NIH TI0 TIH ltac:(rewrite EFL; exact FLR) LOS LOB SPH SLO AsLO MI1 ART1 LOW IN INf fS Sf
             CELLS1 ZS1 GA1 SL1). }
  cbv beta. intros ms3 (m2 & MU2 & WM2 & MI2 & CELLS2 & ZS2 & GA2 & ALT).
  unfold isy_cmtW in MU2.
  apply evt_done. exists m2, hb'.
  split.
  { (* no tauto here: against this context (many disjunctions) it ran past the 300 s guard in build f34 *)
    unfold isy_midW. intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & O2 & O3 & O4 & O5 & O6 & _).
    rewrite (MU2 a), (MU1 a); [reflexivity| cbn [outside]; repeat split; assumption..]. }
  split; [exact (wmono_trans asegs m m1 m2 WM1 WM2)|]. split; [exact MI2|].
  split; [exact CELLS2|]. split; [exact ZS2|]. split; [exact GA2|].
  split.
  { eapply (rw_cells_transport asegs _ m1 m2); [exact HBUF1| exact MU2| exact WM2|]. cbn [cells_size csize Nat.add disjoint_from]. lia. }
  split.
  { eapply (rw_cells_transport asegs _ m1 m2); [exact SHF1| exact MU2| exact WM2|]. unfold ifake_sh. cbn [cells_size csize Nat.add disjoint_from]. lia. }
  split; [exact GR|]. split; [lia|].
  destruct ALT as [(E4 & SLF & v5 & v6 & v7 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & v28 & v29 & v30 & v31 & ->)
                  |(N4 & _ & v5 & v6 & v7 & v12 & v13 & v14 & v15 & v16 & v17 & v20 & v21 & v22 & v28 & v29 & v30 & v31 & ->)].
  - left. split; [exact E4|]. split; [exact SLF|]. do 14 eexists. reflexivity.
  - right. split; [exact N4|]. do 18 eexists. reflexivity.
Qed.

End ISYMID.
