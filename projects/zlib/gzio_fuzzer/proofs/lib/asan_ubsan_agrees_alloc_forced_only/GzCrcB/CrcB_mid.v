(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool Btauto.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit X_atexit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_trkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require ZA_trrod.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzCrcB Require Import CrcB_kit CrcB_bytes CrcB_braid CrcB_last.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzCrcA Require Import CrcA_lanes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Local Ltac sl := zstep; if_false.
Local Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

(** the walk's multiply-high by 0xcccccccccccccccd and srli 4 is len / 20 *)
Lemma magic20 : forall x, 0 <= x < 2^64 ->
  Z.shiftr (Z.shiftr (x * 14757395258967641293) 64 mod 18446744073709551616) 4 = x / 20.
Proof.
  intros x Hx. rewrite !Z.shiftr_div_pow2 by lia.
  assert (Hd : 0 <= x * 14757395258967641293 / 2 ^ 64 < 2 ^ 64)
    by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  change 18446744073709551616 with (2 ^ 64). rewrite (Z.mod_small _ (2 ^ 64)) by exact Hd.
  rewrite Z.div_div by lia. change (2 ^ 64 * 2 ^ 4) with 295147905179352825856.
  pose proof (Z.div_mod x 20 ltac:(lia)) as E. pose proof (Z.mod_pos_bound x 20 ltac:(lia)) as Hr.
  set (q := x / 20) in *. set (r := x mod 20) in *.
  assert (Hq : 0 <= q) by (unfold q; apply Z.div_pos; lia).
  rewrite E.
  replace ((20 * q + r) * 14757395258967641293) with (q * 295147905179352825856 + (4 * q + r * 14757395258967641293)) by lia.
  rewrite Z.div_add_l by lia. rewrite (Z.div_small (4 * q + r * 14757395258967641293)) by lia. lia.
Qed.

Lemma bytes_map : forall d : list byte, CC.bytes (map (fun b : byte => bv_unsigned b) d).
Proof.
  intros d. unfold CC.bytes. apply Forall_map. apply Forall_forall. intros b _.
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

Lemma bytes_at_skipn : forall m P (e : list byte) k, (k <= length e)%nat -> bytes_at bsegs m P e ->
  bytes_at bsegs m (P + Z.of_nat k) (skipn k e).
Proof.
  intros m P e k Hk BY. rewrite <- (firstn_skipn k e) in BY.
  apply (proj1 (bytes_at_app bsegs m P (firstn k e) (skipn k e))) in BY. destruct BY as (_ & BY).
  rewrite length_firstn, Nat.min_l in BY by lia. exact BY.
Qed.

Lemma bytes_at_firstn : forall m P (e : list byte) k, bytes_at bsegs m P e -> bytes_at bsegs m P (firstn k e).
Proof.
  intros m P e k BY. rewrite <- (firstn_skipn k e) in BY.
  apply (proj1 (bytes_at_app bsegs m P (firstn k e) (skipn k e))) in BY. destruct BY as (BY & _). exact BY.
Qed.

(** UBSan's misalignment test [andi a0, x, 3] on a four-byte aligned address *)
Lemma land3_0 : forall x, x mod 4 = 0 -> Z.land x 3 = 0.
Proof. intros x H. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. exact H. Qed.

(** both image: the braided middle's entry, after the alignment loop (or [mv s6, a1] when already aligned) *)
Definition CRCA_MID : Z := 0x8964c.

Section MID.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma crcA_mid : forall (Σ : rts RT) (lo P c1 : Z) (e : list byte) (mE m : mem)
    (ra gp tp t0 t1 t2 s0 s1 a0 a3 a4 a6 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (spe ra_ s0_ s1_ s2_ s3_ s4_ s5_ s6_ s7_ s8_ s9_ s10_ s11_ : word) (j40 : list byte) (F : bvmap 5 word) (fc : bv 32),
  (forall m', munch [(lo, bv_unsigned spe)] mE m' -> wmono bsegs mE m' -> ART RT Σ m') ->
  shz_or RT Σ CRCA_CTAB 1024 -> shz_or RT Σ CRCA_BTAB 4096 ->
  munch [(lo, bv_unsigned spe)] mE m -> wmono bsegs mE m -> mem_inv bsegs m ->
  0x7fff7f800000 <= lo -> lo + 144 <= bv_unsigned spe -> bv_unsigned spe + 16 <= 2^47 ->
  (20 <= length e)%nat -> 0 < P -> P mod 4 = 0 -> P + Z.of_nat (length e) < 2^47 ->
  (P + Z.of_nat (length e) <= lo \/ bv_unsigned spe <= P) -> 0 <= c1 < 2^32 ->
  bytes_at bsegs m P e -> acc bsegs m P (Z.of_nat (length e)) ->
  rw_cells bsegs m (bv_unsigned spe + -144)
    [CB 40 j40; C8 s11_; C8 s10_; C8 s9_; C8 s8_; C8 s7_; C8 s6_; C8 s5_; C8 s4_; C8 s3_; C8 s2_; C8 s1_; C8 s0_; C8 ra_] ->
  stk bsegs m lo (bv_unsigned spe + -144) ->
  evt bsegs (fun ms' => exists (ra' t0' t1' t2' s0' s1' a0' a2' a3' a4' a6' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6' : word)
                               (j40' : list byte) (m' : mem),
      let blks := Z.of_nat (length e) / 20 in
      let bs1 := map (fun b : byte => bv_unsigned b) e in
      ms' = MS (mkR ra' (wz (bv_unsigned spe + -144)) gp tp t0' t1' t2' s0' s1' a0' (wz (P + 20 * blks)) a2' a3' a4'
                    (wz (CM.braid_last (CM.braid_state [c1; 0; 0; 0; 0] (Z.to_nat (blks - 1)) bs1) (CM.block (Z.to_nat (blks - 1)) bs1)))
                    a6' (wz SHB) (wz CRCA_CTAB) s3' s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6')
               F (wz CRCA_LBX) fc None m' (seg_rom bsegs)
      /\ bv_unsigned a2' = Z.of_nat (length e) - 20 * blks
      /\ munch [(lo, bv_unsigned spe)] mE m' /\ wmono bsegs mE m' /\ mem_inv bsegs m'
      /\ stk bsegs m' lo (bv_unsigned spe + -144)
      /\ rw_cells bsegs m' (bv_unsigned spe + -144)
           [CB 40 j40'; C8 s11_; C8 s10_; C8 s9_; C8 s8_; C8 s7_; C8 s6_; C8 s5_; C8 s4_; C8 s3_; C8 s2_; C8 s1_; C8 s0_; C8 ra_]
      /\ bytes_at bsegs m' (P + 20 * blks) (skipn (Z.to_nat (20 * blks)) e)
      /\ acc bsegs m' (P + 20 * blks) (Z.of_nat (length e) - 20 * blks))
    (MS (mkR ra (wz (bv_unsigned spe + -144)) gp tp t0 t1 t2 s0 s1 a0 (wz P) (wz (Z.of_nat (length e))) a3 a4
             (wz c1) a6 (wz SHB) (wz CRCA_CTAB) s3 s4 s5 (wz P) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz CRCA_MID) fc None m (seg_rom bsegs)).
Proof using AF.
  intros until fc. intros AM ORc ORb MU WM MI LOW LO TOP LEN PP P4 PH DJ RC BY ACC FR STK.
  assert (ESP : bv_unsigned (wz (bv_unsigned spe + -144)) = bv_unsigned spe + -144) by (apply unsigned_lit; lia).
  pose proof FR as FR0. destruct FR0 as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as (WF & _).
  pose proof (munch_refl [(bv_unsigned spe + -144, bv_unsigned spe)] m) as MUf.
  pose proof (land3_0 P P4) as L3P.
  unfold CRCA_MID, CRCA_LBX, CRCA_CTAB.
  (* blks = len / 20, kept at 0(sp) *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (magic20 (Z.of_nat (length e))) by lia.
  set (len := Z.of_nat (length e)) in *.
  set (blks := len / 20).
  assert (Rb : 1 <= blks /\ 20 * blks <= len < 20 * blks + 20) by (unfold blks; Z.div_mod_to_equations; lia).
  zstep. zs. zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
  -
    assert (B1 : blks = 1) by lia.
    zstep. zstep. zstep. zstep.
    zstep. rewrite L3P. sl.
    pose proof (acc_transport1 _ _ m _ P len ACC MUf ltac:(lia) ltac:(lia)
                  ltac:(unfold shad, SHB; Z.div_mod_to_equations; lia)) as ACC0.
    pose proof (acc_sub bsegs _ P len P 20 ACC0 ltac:(lia) ltac:(lia)) as ACC20.
    pose proof (AM _ MU WM) as HA.
    pose proof (bytes_at_firstn _ P e 20 BY) as BY20.
    eapply evt_cut;
      [ eapply (crcA_last RT AF Σ _ HA MI ORc P len blks (firstn 20 e) (wz c1) (wz 0) (wz 0) (wz 0) (wz 0) c1 0 0 0 0);
        [rewrite length_firstn; lia| lia| exact P4| lia| lia| lia| | | | | | rewrite ESP; exact FR| exact BY20| exact ACC20] |].
    1-5: unfold lane; rewrite wz_mod32; apply Z.mod_small; lia.
    cbv beta. intros ms1 (t1' & a0' & a2' & a3' & a4' & -> & A2).
    pose proof (rw_cells_merge bsegs _ _ [] [C8 _; CB 32 _] _ FR) as FRm.
    cbn [app cells_size csize Nat.add] in FRm.
    apply evt_done. cbv zeta.
    replace (Z.to_nat (blks - 1)) with 0%nat by lia.
    cbn [CM.braid_state CM.braid_run CM.blocks_of CM.block Nat.mul skipn]. rewrite <- firstn_map.
    rewrite B1.
    lazymatch type of FRm with rw_cells _ ?mm _ (CB _ ?jj :: _) => do 24 eexists; exists jj, mm end.
    split; [reflexivity|].
    split; [rewrite A2, B1; rewrite Z.mod_small by lia; lia|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|]. split; [exact FRm|].
    split.
    + replace (Z.to_nat (20 * 1)) with 20%nat by reflexivity. replace (P + 20 * 1) with (P + Z.of_nat 20) by lia.
      apply bytes_at_skipn; [lia| exact BY].
    + exact (acc_sub bsegs _ P len (P + 20 * 1) (len - 20 * 1) ACC0 ltac:(lia) ltac:(lia)).
  -
    zstep. zstep. zstep. zstep.
    zstep. rewrite L3P. zs.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zs.
    set (n := Z.to_nat (blks - 2)).
    set (k1 := (20 * S n)%nat).
    assert (Ek1 : Z.of_nat k1 = 20 * (blks - 1)) by (unfold k1, n; lia).
    pose proof (acc_transport1 _ _ m _ P len ACC MUf ltac:(lia) ltac:(lia)
                  ltac:(unfold shad, SHB; Z.div_mod_to_equations; lia)) as ACC0.
    pose proof (bytes_at_firstn _ _ _ 20 (bytes_at_skipn _ P e k1 ltac:(lia) BY)) as BYlast.
    pose proof (bytes_at_skipn _ P e (k1 + 20) ltac:(lia) BY) as BYrest.
    replace (blks + -1) with (Z.of_nat (S n)) by (unfold n; lia).
    eapply evt_cut;
      [ eapply (crcA_braid_loop RT AF Σ mE lo (bv_unsigned spe) AM ORb n P e (wz c1) (wz 0) (wz 0) (wz 0) (wz 0) c1 0 0 0 0) |].
    all: try (rewrite ESP).
    all: try lia.
    all: try (unfold lane; rewrite wz_mod32; apply Z.mod_small; lia).
    all: try eassumption.
    { rewrite !length_skipn. lia. }
    cbv beta. intros ms1 (L0' & L1' & L2' & L3' & L4' & ra' & t0' & t1' & s0' & s1' & a0' & a4' & s7' & s8' & s9' & s10' & s11'
                          & t3' & t5' & t6' & j24' & m1 & -> & MUs & WMs & MU1 & WM1 & MI1 & J24' & FR1 & LN).
    cbv zeta in LN. rewrite ?ESP in MUs. rewrite ?ESP in FR1.
    unfold CRCA_BRX, CRCA_CTAB, CRCA_BTAB.
    clear FR MU WM MI.
    pose proof (bytes_at_transport bsegs _ _ m1 _ _ BYlast MUs
                  ltac:(cbn [disjoint_from]; rewrite length_firstn, length_skipn; split; [lia| exact I])) as BYlast1.
    pose proof (bytes_at_transport bsegs _ _ m1 _ _ BYrest MUs
                  ltac:(cbn [disjoint_from]; rewrite length_skipn; split; [lia| exact I])) as BYrest1.
    clear BYlast BYrest. rename BYlast1 into BYlast. rename BYrest1 into BYrest.
    lazymatch type of MUs with munch _ ?ma ?mc => transport_after_call_fast bsegs ma mc MUs WMs end.
    pose proof (acc_transport1 _ _ _ m1 P len ACC0 MUs ltac:(lia) ltac:(lia)
                  ltac:(unfold shad, SHB; Z.div_mod_to_equations; lia)) as ACC1.
    destruct (CC.braid_state_ok (S n) [c1; 0; 0; 0; 0] c1 (map (fun b : byte => bv_unsigned b) e) (CC.lanes_ok_init c1 RC)
                (bytes_map e) ltac:(rewrite length_map; lia)) as (l0 & l1 & l2 & l3 & l4 & ECS & Rl0 & Rl1 & Rl2 & Rl3 & Rl4 & _).
    rewrite ECS in LN. cbn [nth] in LN. destruct LN as (HL0 & HL1 & HL2 & HL3 & HL4).
    pose proof (AM m1 MU1 WM1) as HA1.
    (* back from the loop: a1 = s6 (the last block's address) and its alignment test *)
    assert (LQ : Z.land (P + blks * 20 + -20) 3 = 0).
    { apply land3_0. replace (P + blks * 20 + -20) with (P + (5 * blks - 5) * 4) by lia.
      rewrite Z.mod_add by lia. exact P4. }
    zstep. zstep. rewrite LQ. zstep. brT.
    replace (P + blks * 20 + -20) with (P + Z.of_nat k1) by lia.
    assert (Q4 : (P + Z.of_nat k1) mod 4 = 0)
      by (rewrite Ek1; replace (P + 20 * (blks - 1)) with (P + (5 * (blks - 1)) * 4) by lia; rewrite Z.mod_add by lia; exact P4).
    pose proof (acc_sub bsegs m1 P len (P + Z.of_nat k1) 20 ACC1 ltac:(lia) ltac:(lia)) as ACCq.
    eapply evt_cut;
      [ eapply (crcA_last RT AF Σ m1 HA1 MI1 ORc (P + Z.of_nat k1) len blks (firstn 20 (skipn k1 e)) L0' L1' L2' L3' L4' l0 l1 l2 l3 l4);
        [rewrite length_firstn, length_skipn; lia| lia| exact Q4| lia| lia| lia| exact HL0| exact HL1| exact HL2| exact HL3| exact HL4
        | rewrite ESP; exact FR1| exact BYlast| exact ACCq] |].
    cbv beta. intros ms2 (t1'' & a0'' & a2'' & a3'' & a4'' & -> & A2).
    pose proof (rw_cells_merge bsegs m1 _ [] [C8 _; C8 _; C8 _; CB 16 _] _ FR1) as FRm.
    cbn [app cells_size csize Nat.add] in FRm.
    replace (P + Z.of_nat k1 + 20) with (P + 20 * blks) by lia.
    apply evt_done. cbv zeta.
    replace (Z.to_nat (blks - 1)) with (S n) by (unfold n; lia).
    rewrite ECS. rewrite <- firstn_map, <- skipn_map.
    lazymatch type of FRm with rw_cells _ _ _ (CB _ ?jj :: _) => do 24 eexists; exists jj, m1 end.
    split; [reflexivity|].
    split; [rewrite A2; rewrite Z.mod_small by lia; lia|].
    split; [exact MU1|]. split; [exact WM1|]. split; [exact MI1|]. split; [exact STK|]. split; [exact FRm|].
    split.
    + replace (Z.to_nat (20 * blks)) with (k1 + 20)%nat by (unfold k1, n; lia).
      replace (P + 20 * blks) with (P + Z.of_nat (k1 + 20)) by lia. exact BYrest.
    + exact (acc_sub bsegs m1 P len (P + 20 * blks) (len - 20 * blks) ACC1 ltac:(lia) ltac:(lia)).
Qed.
End MID.
