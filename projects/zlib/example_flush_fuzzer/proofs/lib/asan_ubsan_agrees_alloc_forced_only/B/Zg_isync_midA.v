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
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dimgA Z_iimgA Zg_isync_defsA Zg_isync_drnA Zg_isync_srchA Zg_isync_cmtA Zg_isync_rstA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** the search loop keeps got in 0..4 and advances at most over its input
    (F's lemma in A/Zg_isync_midA.v, the same proof; model only; here so that no B text imports an A walk) *)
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

(** the input's shadow facts across writes that miss its shadow bytes *)
Lemma acc_munchB : forall W (m m' : mem) a n, acc bsegs m a n -> munch W m m' ->
  (forall i, 0 <= i < n -> disjoint_from W (shad (a + i)) 1) -> acc bsegs m' a n.
Proof.
  intros W m m' a n ACC MU D i Hi. destruct (ACC i Hi) as (b & SB & OK). exists b. split; [| exact OK].
  eapply bytes_at_transport; [exact SB | exact MU | exact (D i Hi)].
Qed.

(** the write set of B -> the reset call: the drain's (mode, hold / bits, have, buf) and the commit's (have, the
    stream's first three words, the frame slots 0 .. 31) *)
Definition isy_midWB (L : ilay) (spb : Z) : list (Z * Z) :=
  [(il_As L + 8, il_As L + 12); (il_As L + 96, il_As L + 108); (il_As L + 156, il_As L + 160); (spb + 36, spb + 40);
   (il_S L, il_S L + 24); (spb, spb + 32)].

Lemma isy_midB : forall (spb : Z) (L : ilay) (s : inflate_state) (d hb : list byte) (ni ai ti no ao to msg adler : Z) (p1 p2 p3 : list byte) (dt resv : word)
    (j0 j8 j16 j24 : list byte)
    (x1 gp tp x5 x6 x7 x8 x9 x12 x13 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  HEAD <= is_mode s <= SYNC -> 0 <= is_bits s < 40 -> 0 <= is_hold s < 2^64 -> - 2^31 <= is_flags s < 2^31 -> is_mode s <> SYNC ->
  ai = Z.of_nat (length d) -> ai < 2^31 -> 0 < ni -> ni + ai < 2^47 -> 0 <= ti -> ti + ai < 2^63 -> 0 <= to < 2^64 ->
  0x7fff7f800000 <= spb -> spb + 144 < 2^63 -> As + 7176 <= spb -> (spb + 144 <= S \/ S + 112 <= spb) ->
  (As + 7176 <= shad As \/ shad As + 897 <= As) -> (S + 112 <= shad As \/ shad As + 897 <= S) ->
  (ni + ai <= spb \/ spb + 144 <= ni) -> (ni + ai <= As \/ As + 7176 <= ni) ->
  (forall i, 0 <= i < ai -> shad (ni + i) < As \/ As + 7176 <= shad (ni + i)) ->
  mem_inv bsegs m ->
  bytes_at bsegs m ni d -> acc bsegs m ni ai ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) -> zsh bsegs m S 14 ->
  rw_cells bsegs m As (isA_cells haII L s) -> zsh bsegs m As 897 ->
  rw_cells bsegs m (spb + 36) [CB 4 hb] ->
  rw_cells bsegs m spb (isy_slots4 j0 j8 j16 j24) ->
  evt bsegs (fun ms => exists (m' : mem) (hb' : list byte),
      let sE := sync_enter s in
      let got := fst (syncsearch_loop (bz8 d) (is_have sE) 0) in
      let len := snd (syncsearch_loop (bz8 d) (is_have sE) 0) in
      munch (isy_midWB L spb) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' S (zs_pub (ni + len) (ai - len) (ti + len) no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv)
      /\ zsh bsegs m' S 14 /\ zsh bsegs m' As 897
      /\ rw_cells bsegs m' As (isA_cells haII L (iset_have sE got))
      /\ rw_cells bsegs m' (spb + 36) [CB 4 hb']
      /\ 0 <= got <= 4 /\ 0 <= len <= ai
      /\ ((got = 4
           /\ rw_cells bsegs m' spb (isy_slots4r L)
           /\ exists y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word,
              ms = MS (mkR (wz ISY_RST_RA) (wz spb) gp tp y5 y6 y7 x8 (wz (Z.shiftr (S + 40) 3 + SHB)) (wz S) y11 y12 y13 y14 y15 y16 y17
                           (wz (S + 16)) (wz S) (wz (S + 40)) (wz SHB) x22 (wz to) (wz (is_flags sE))
                           (wz (Z.shiftr (S + 16) 3 + SHB)) (wz (ti + len)) (wz (Z.shiftr (As + 28) 3 + SHB)) y28 y29 y30 y31)
                      F (wz ISY_IRESET) fc None m' (seg_rom bsegs))
          \/ (got <> 4
           /\ rw_cells bsegs m' spb (isy_slots4 j0 j8 j16 j24)
           /\ exists y5 y6 y7 y9 y12 y13 y14 y15 y16 y17 y18 y19 y23 y25 y26 y28 y29 y30 y31 : word,
              ms = MS (mkR x1 (wz spb) gp tp y5 y6 y7 x8 y9 (wz S) (wz (-3)) y12 y13 y14 y15 y16 y17
                           y18 y19 (wz As) (wz SHB) x22 y23 x24 y25 y26 x27 y28 y29 y30 y31)
                      F (wz ISY_X) fc None m' (seg_rom bsegs))))
    (MS (mkR x1 (wz spb) gp tp x5 x6 x7 x8 x9 (wz S) (wz (S + 8)) x12 x13 (wz (Z.shiftr (S + 8) 3 + SHB)) x15 x16 x17
             x18 x19 (wz As) (wz SHB) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ISY_B) fc None m (seg_rom bsegs)).
Proof.
  intros until m. cbv zeta.
  intros LAY MR BR HR FLR NS EAI AIR NI0 NIH TI0 TIH TOR LOS SPH AsLO SSP SAA SAS NIS NIA NSA MI BY ACC CELLS ZS GA ZA HBUF SL.
  assert (HV : 0 <= is_have (sync_enter s) <= 4).
  { rewrite (sync_enter_form s NS). unfold enter_hb. cbv zeta. destruct (drain_hb _ _ _ []) as [[h b] buf].
    cbn [is_have iset_have]. unfold syncsearch. exact (proj1 (ssl_range buf 0 0 ltac:(lia))). }
  assert (EFL : is_flags (sync_enter s) = is_flags s).
  { rewrite (sync_enter_form s NS). destruct (enter_hb (is_hold s) (is_bits s)) as [[h b] g]. reflexivity. }
  assert (LAYE : ilay_okA haII L (sync_enter s)).
  { destruct (sync_enter_keep s) as (_ & _ & _ & KB). unfold ilay_okA in *. rewrite KB. exact LAY. }
  pose proof (ssl_range (bz8 d) (is_have (sync_enter s)) 0 HV) as [GR LR]. rewrite bz8_length in LR.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & _). unfold apart in AP.
  assert (AI0 : 0 <= ai) by lia.
  (* the drain and the buf search *)
  eapply evt_cut.
  { exact (isy_wD spb L s hb x1 gp tp x5 x6 x7 x8 x9 (wz (il_S L)) (wz (il_S L + 8)) x12 x13 (wz (Z.shiftr (il_S L + 8) 3 + SHB)) x15 x16 x17
             x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m
             LAY MR BR HR LOS SPH AsLO SAA MI ZS ZA GA HBUF). }
  cbv beta. intros ms1 (m1 & hb' & y5 & y6 & y7 & y12 & y13 & y15 & y16 & y17 & -> & MU1 & WM1 & MI1 & ZS1 & ZA1 & GA1 & HBUF1).
  unfold isy_drnW in MU1.
  assert (CELLS1 : rw_cells bsegs m1 (il_S L) (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv)).
  { eapply (rw_cells_transport bsegs _ m m1); [exact CELLS| exact MU1| exact WM1|].
    unfold zs_pub, izs_priv_cells. cbn [app cells_size csize Nat.add disjoint_from]. lia. }
  assert (SL1 : rw_cells bsegs m1 spb (isy_slots4 j0 j8 j16 j24)).
  { eapply (rw_cells_transport bsegs _ m m1); [exact SL| exact MU1| exact WM1|].
    unfold isy_slots4. cbn [cells_size csize Nat.add disjoint_from]. lia. }
  assert (BY1 : bytes_at bsegs m1 ni d).
  { eapply (bytes_at_transport bsegs _ m m1); [exact BY | exact MU1 |]. cbn [disjoint_from]. lia. }
  assert (ACC1 : acc bsegs m1 ni ai).
  { apply (acc_munchB _ m m1 ni ai ACC MU1). intros i Hi.
    pose proof (NSA i Hi) as NSi.
    pose proof (shad_range (ni + i) ltac:(lia)) as SRi. unfold K_HIGH_SHADOW_hi in SRi.
    cbn [disjoint_from]. lia. }
  (* the input search *)
  eapply evt_cut.
  { exact (isy_wE L (sync_enter s) d ni ai ti no ao to msg adler p1 p2 p3 dt resv
             x1 (wz spb) gp tp y5 y6 y7 x8 x9 y12 y13 y15 y16 y17 x18 (wz (il_As L + 8)) x22 (wz (Z.shiftr (il_As L + 8) 3 + SHB))
             x24 x25 x26 x27 x28 x29 x30 x31 F fc m1
             LAYE ltac:(lia) ltac:(lia) NI0 NIH (eq_sym EAI) BY1 ACC1 MI1 CELLS1 ZS1 GA1 ZA1). }
  cbv beta. intros ms2 (z7 & z9 & z13 & z28 & z29 & z30 & z31 & ->).
  (* commit, test have, set up the reset *)
  eapply evt_cut.
  { exact (isy_wG spb L (sync_enter s) ni ai ti no ao to msg adler
             (snd (syncsearch_loop (bz8 d) (is_have (sync_enter s)) 0)) (fst (syncsearch_loop (bz8 d) (is_have (sync_enter s)) 0))
             p1 p2 p3 dt resv j0 j8 j16 j24
             x1 gp tp z7 x8 z9 z13 x18 (wz (il_As L + 8)) x22 (wz (Z.shiftr (il_As L + 8) 3 + SHB)) x24 x25 x26 x27 z28 z29 z30 z31 F fc m1
             LAYE ltac:(lia) ltac:(lia) GR NI0 NIH TI0 TIH ltac:(rewrite EFL; exact FLR) TOR LOS SPH AsLO SSP SAA SAS MI1
             CELLS1 ZS1 GA1 ZA1 SL1). }
  cbv beta. intros ms3 (m2 & MU2 & WM2 & MI2 & CELLS2 & ZS2 & ZA2 & GA2 & ALT).
  unfold isy_cmtW in MU2.
  apply evt_done. exists m2, hb'.
  split.
  { unfold isy_midWB. intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & O2 & O3 & O4 & O5 & O6 & _).
    rewrite (MU2 a), (MU1 a); [reflexivity| cbn [outside]; repeat split; assumption..]. }
  split; [exact (wmono_trans bsegs m m1 m2 WM1 WM2)|]. split; [exact MI2|].
  split; [exact CELLS2|]. split; [exact ZS2|]. split; [exact ZA2|]. split; [exact GA2|].
  split.
  { eapply (rw_cells_transport bsegs _ m1 m2); [exact HBUF1| exact MU2| exact WM2|]. cbn [cells_size csize Nat.add disjoint_from]. lia. }
  split; [exact GR|]. split; [lia|].
  destruct ALT as [(E4 & SLF & v5 & v6 & v7 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & ->)
                  |(N4 & SLF & v5 & v6 & v7 & v12 & v13 & v14 & v15 & v16 & v17 & v18 & v25 & v26 & ->)].
  - left. split; [exact E4|]. split; [exact SLF|]. do 14 eexists. reflexivity.
  - right. split; [exact N4|]. split; [exact SLF|]. do 19 eexists. reflexivity.
Qed.
