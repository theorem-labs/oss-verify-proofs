(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/U7Memset7176.v, SHA-256
   3cdfa69b08477fdd6b93be20394fd24e3b6951cf946e46427f759abdb9b18397; stated over the image's own segments in place of
   one run's; names of files that are joined now; a load of a file without a use (GcF01.v to GcF06.v, a loop over large
   arrays, are not taken from the older library); lemmas name the section variables that they use; comments added or
   reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/U7Memset7176.v, SHA-256
   9e926235da00296130f0840e779fe1f9cc84f067dc48b85d56981dd415ef3065; with the module paths and addresses of this target.
   *)
(* musl memset(d, 0, 7176): the UBSan build's inflateInit_ zeroes the whole inflate_state. The 32-byte loop is an
   induction, not unrolled. The final memory is wbytes mem d (zeros 7176) (ZStores.zstores_cover). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.World.TgtO_zlib_uncompress3_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanStartupPlanAndStates. Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupPlanAndStates.StartupTac.
  Require
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.U7Adler_codeAndU7_code_21000_21d00.
Import U7Adler_codeAndU7_code_21000_21d00.U7_code_21000_21d00.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.U7Memset.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasics.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance plain_halts_any_exit.PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.L10WalkAndFuzzMemBytes.
Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_StepTac.StepTac.chain_step
  ::= L10WalkAndFuzzMemBytes.L10Walk.l10_chain_step.
Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupPlanAndStates.StartupTac.ok_sub
  Hok ::=
  L10WalkAndFuzzMemBytes.L10Walk.l10_peel; StoreOkAnd2More.StoreOk.store_ok_peel; eapply
    StoreOkAnd2More.StoreOk.store_ok_sub; [ | exact Hok | | ];
  rewrite ?OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.length_N_to_le_bytes, ?OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupPlanAndStates.ZStores.length_zeros; OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupPlanAndStates.StartupTac.unorm; Stdlib.micromega.Lia.lia.

Abbreviation SEGS := TgtO_zlib_uncompress3_fuzzer_ubsan.M.loaded_segments.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* the branch conditions with symbolic counts *)
Ltac brc := gres; pin; unfold c_ltu, bv_ltu; unorm; first [apply Z.ltb_lt; lia | apply Z.ltb_ge; lia].
(* (the run file U7Memset7176RMachine defines gfin for its closed register values) *)

Lemma zstores_app : forall ws1 ws2 m d, zstores m d (ws1 ++ ws2) = zstores (zstores m d ws1) d ws2.
Proof. induction ws1 as [|[o n] ws1 IH]; intros ws2 m d; cbn [app zstores]; [reflexivity | apply IH]. Qed.

Lemma wb_join : forall m (X : Z) (bs1 bs2 : list byte), (0 <= X)%Z -> (X < 2^64)%Z ->
  wbytes (wbytes m (Z_to_bv 64 X) bs1) (Z_to_bv 64 (X + Z.of_nat (length bs1))) bs2 = wbytes m (Z_to_bv 64 X) (bs1 ++ bs2).
Proof. intros m X bs1 bs2 H1 H2. rewrite
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasics.RefMemcpyLib.wbytes_app.
  unfold at_. rewrite u_Z2bv by lia. reflexivity. Qed.

Lemma wb4 : forall m (X : Z), (0 <= X)%Z -> (X + 32 < 2^64)%Z ->
  wbytes (wbytes (wbytes (wbytes m (Z_to_bv 64 X) (zeros 8)) (Z_to_bv 64 (X + 8)) (zeros 8))
                 (Z_to_bv 64 (X + 16)) (zeros 8)) (Z_to_bv 64 (X + 24)) (zeros 8)
  = wbytes m (Z_to_bv 64 X) (zeros 32).
Proof.
  intros m X H1 H2.
  replace (X + 8)%Z with (X + Z.of_nat (length (zeros 8)))%Z by (rewrite length_zeros; lia).
  rewrite wb_join by lia.
  replace (X + 16)%Z with (X + Z.of_nat (length (zeros 8 ++ zeros 8)))%Z by (rewrite length_app, !length_zeros; lia).
  rewrite wb_join by lia.
  replace (X + 24)%Z with (X + Z.of_nat (length ((zeros 8 ++ zeros 8) ++ zeros 8)))%Z by (rewrite !length_app, !length_zeros; lia).
  rewrite wb_join by lia.
  reflexivity.
Qed.

Lemma wb4_more : forall m (X : Z) (j : nat), (0 <= X)%Z -> (X + 32 + 32 * Z.of_nat j < 2^64)%Z ->
  wbytes (wbytes (wbytes (wbytes (wbytes m (Z_to_bv 64 X) (zeros 8)) (Z_to_bv 64 (X + 8)) (zeros 8))
                 (Z_to_bv 64 (X + 16)) (zeros 8)) (Z_to_bv 64 (X + 24)) (zeros 8))
         (Z_to_bv 64 (X + 32)) (zeros (32 * j)%nat)
  = wbytes m (Z_to_bv 64 X) (zeros (32 * S j)%nat).
Proof.
  intros m X j H1 H2.
  rewrite wb4 by lia.
  replace (X + 32)%Z with (X + Z.of_nat (length (zeros 32)))%Z by (rewrite length_zeros; lia).
  rewrite wb_join by lia.
  unfold zeros. rewrite <- repeat_app. replace (32 + 32 * j)%nat with (32 * S j)%nat by lia. reflexivity.
Qed.

(* one pass of the 32-byte loop that branches back (k >= 2 passes left) *)
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma memset7176_iter  : forall (k : nat) regs (mem rom : word -> option byte) (d : word),
  (2 <= k)%nat -> (k <= 223)%nat ->
  getr regs 11 = Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k)) ->
  getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = Z_to_bv 64 31 ->
  getr regs 14 = Z_to_bv 64 (32 * Z.of_nat k + 16) ->
  (bv_unsigned d + 7176 < 2^64)%Z ->
  store_ok SEGS mem (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k))) 32 = true ->
  exists regs1 mem1,
    msteps SEGS (mkst regs (0x219e8 : word) mem rom) (mkst regs1 (0x219e8 : word) mem1 rom)
    /\ mem1 = wbytes (wbytes (wbytes (wbytes mem (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k))) (zeros 8))
                      (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k) + 8)) (zeros 8))
                      (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k) + 16)) (zeros 8))
                      (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k) + 24)) (zeros 8)
    /\ getr regs1 11 = Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat (k - 1)))
    /\ getr regs1 12 = Z_to_bv 64 0 /\ getr regs1 13 = Z_to_bv 64 31
    /\ getr regs1 14 = Z_to_bv 64 (32 * Z.of_nat (k - 1) + 16)
    /\ regs_agree (fun r => In r memset_clob) regs regs1.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]).
  intros k regs mem rom d Hk1 Hk2 H11 H12 H13 H14 Hnw Hok.
  pose proof (u64_range d) as Hdr.
  eexists. eexists. split; [|split; [|split; [|split; [|split; [|split]]]]].
  - stw F_21800 D_21800 (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k))) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    stw F_21804 D_21804 (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k) + 8)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    stw F_21808 D_21808 (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k) + 16)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    stw F_2180c D_2180c (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k) + 24)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    sv F_21810 D_21810 (Z_to_bv 64 (32 * Z.of_nat (k - 1) + 16)).
    sv F_21814 D_21814 (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat (k - 1)))).
    stepb_tk F_21818 D_21818 ltac:(brc).
    L10WalkAndFuzzMemBytes.L10Walk.l10_mst_refl.
  - reflexivity.
  - gres; pin; first [reflexivity | f_equal; lia].
  - gres; pin; first [reflexivity | f_equal; lia].
  - gres; pin; first [reflexivity | f_equal; lia].
  - gres; pin; first [reflexivity | f_equal; lia].
  - unfold memset_clob. solve_regs_agree.
Qed.
End FXG.

(* the last pass: falls through to the ret *)
Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma memset7176_last  : forall regs (mem rom : word -> option byte) (d ret : word),
  getr regs 1 = ret -> ret_ok ret ->
  getr regs 11 = Z_to_bv 64 (bv_unsigned d + 7128) ->
  getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = Z_to_bv 64 31 -> getr regs 14 = Z_to_bv 64 48 ->
  (bv_unsigned d + 7176 < 2^64)%Z ->
  store_ok SEGS mem (Z_to_bv 64 (bv_unsigned d + 7128)) 32 = true ->
  exists regs' mem',
    msteps SEGS (mkst regs (0x219e8 : word) mem rom) (mkst regs' ret mem' rom)
    /\ mem' = wbytes mem (Z_to_bv 64 (bv_unsigned d + 7128)) (zeros 32)
    /\ regs_agree (fun r => In r memset_clob) regs regs'.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]).
  intros regs mem rom d ret Hra Hret H11 H12 H13 H14 Hnw Hok.
  pose proof (u64_range d) as Hdr.
  eexists. eexists. split; [|split].
  - stw F_21800 D_21800 (Z_to_bv 64 (bv_unsigned d + 7128)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    stw F_21804 D_21804 (Z_to_bv 64 (bv_unsigned d + 7128 + 8)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    stw F_21808 D_21808 (Z_to_bv 64 (bv_unsigned d + 7128 + 16)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    stw F_2180c D_2180c (Z_to_bv 64 (bv_unsigned d + 7128 + 24)) (Z_to_bv 64 0) ltac:(ok_sub Hok).
    sv F_21810 D_21810 (Z_to_bv 64 16).
    sv F_21814 D_21814 (Z_to_bv 64 (bv_unsigned d + 7160)).
    stepb_ft F_21818 D_21818 ltac:(brc).
    stepret F_2181c D_2181c ret ltac:(pin; reflexivity).
    L10WalkAndFuzzMemBytes.L10Walk.l10_mst_refl.
  - apply wb4; lia.
  - unfold memset_clob. solve_regs_agree.
Qed.
End FXG.

Section FXG. Context {fx :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.FPState}.
Lemma memset7176_loop  : forall (k : nat) regs (mem rom : word -> option byte) (d ret : word),
  (1 <= k)%nat -> (k <= 223)%nat ->
  getr regs 1 = ret -> ret_ok ret ->
  getr regs 11 = Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k)) ->
  getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = Z_to_bv 64 31 ->
  getr regs 14 = Z_to_bv 64 (32 * Z.of_nat k + 16) ->
  (bv_unsigned d + 7176 < 2^64)%Z ->
  store_ok SEGS mem (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k))) (32 * k)%nat = true ->
  exists regs' mem',
    msteps SEGS (mkst regs (0x219e8 : word) mem rom) (mkst regs' ret mem' rom)
    /\ mem' = wbytes mem (Z_to_bv 64 (bv_unsigned d + (7160 - 32 * Z.of_nat k))) (zeros (32 * k)%nat)
    /\ regs_agree (fun r => In r memset_clob) regs regs'.
Proof using fx. ltac2:(ZArithSel.PinC.pin_clear [@fx]).
  induction k as [|k IH]; intros regs mem rom d ret Hk1 Hk2 Hra Hret H11 H12 H13 H14 Hnw Hok; [lia|].
  pose proof (u64_range d) as Hdr.
  destruct (Nat.eq_dec k 0) as [Ek|Hk0].
  - subst k.
    destruct (memset7176_last regs mem rom d ret Hra Hret) as (r' & m' & RUN & EQ & AG).
    { rewrite H11; f_equal; lia. }
    { exact H12. } { exact H13. } { rewrite H14; f_equal; lia. } { exact Hnw. }
    { ok_sub Hok. }
    exists r', m'. split; [exact RUN|]. split; [|exact AG].
    rewrite EQ. replace (bv_unsigned d + (7160 - 32 * Z.of_nat 1))%Z with (bv_unsigned d + 7128)%Z by lia.
    reflexivity.
  - destruct (memset7176_iter (S k) regs mem rom d ltac:(lia) Hk2 H11 H12 H13 H14 Hnw)
      as (r1 & m1 & RUN1 & EQ1 & G11 & G12 & G13 & G14 & AG1).
    { ok_sub Hok. }
    replace (S k - 1)%nat with k in * by lia.
    carry AG1 Hra (1:reg) Hra1.
    destruct (IH r1 m1 rom d ret ltac:(lia) ltac:(lia) Hra1 Hret G11 G12 G13 G14 Hnw) as (r2 & m2 & RUN2 & EQ2 & AG2).
    { subst m1. ok_sub Hok. }
    exists r2, m2. split; [eapply msteps_trans; eassumption|]. split; [| eapply regs_agree_trans; eassumption].
    rewrite EQ2, EQ1.
    replace (bv_unsigned d + (7160 - 32 * Z.of_nat k))%Z with (bv_unsigned d + (7160 - 32 * Z.of_nat (S k)) + 32)%Z by lia.
    apply wb4_more; lia.
Qed.
End FXG.
