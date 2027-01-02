(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_bt1G — U G copy of                  at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_bt1G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_bt1G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                   md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_tr_bt1G.v, source md5                                  *)
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_bt_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_pqG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_bt_midG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreeModel ubsan_halts.Z.BuildTreeModel
  ubsan_halts.Z.RefBuildTree1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.

Definition ubt1RG (L : dlay) (T E n mc stp : Z) (x30 x31 ra sp gp tp s0 s1 s2 s3 s4 s5 s7 s8 s11 : word) :=
  mkR ra sp gp tp (wz (ONES - (dl_As L + 3008))) (wz (dl_As L + 5308)) (wz (ONES - (dl_As L + 5308))) s0 s1 (wz stp) (wz E) (wz n) (wz n)
      (wz (dl_As L + 3008)) (wz (T + 4 * n + 2)) (wz (4 * n + 2)) (wz 573) s2 s3 s4 s5 (wz T) s7 s8 (wz (dl_As L + 5300)) (wz (dl_As L + 2047)) s11
      (wz 572) (wz mc) x30 x31.

(* [comment removed for export] *)
Notation ubt_f16G dsc t L T := ([C8 (wz dsc); C8 (wz 0); C8 (wz (sd_elems t)); C8 (wz (dl_As L + 5912)); C8 (wz (ONES - T)); C8 (wz (dl_As L))])%list (only parsing).

Notation Wbt1G L T N := [(T%Z, (T + 4 * N)%Z); (dl_As L + 3008, dl_As L + 5881)] (only parsing).

Definition ubt1_postG (L : dlay) (s : deflate_state) (t : tree_id) (T N stp : Z) (FC BC : arr) (HM OL SL MC : Z) (R : deflate_state * Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s7 s8 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x30 x31 DL' HP' HL' DP' mc' m',
    ms' = MS (ubt1RG L T (sd_elems t) (sd_elems t) mc' stp x30 x31 ra sp gp tp s0 s1 s2 s3 s4 s5 s7 s8 s11) F (wz BT_L1XG) fc None m' (seg_rom usegs)
    /\ munch (Wbt1G L T N) m0 m' /\ wmono usegs m0 m' /\ mem_inv usegs m'
    /\ u8arr usegs m' T (u16s (avct FC DL' N)) /\ u32arr usegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr usegs m' (dl_As L + 5308) (av8 DP' 573)
    /\ rw_cells usegs m' (dl_As L + 5300) [C4 (wz HL'); C4 (wz HM)]
    /\ R = (bt_upd s t FC DL' HP' HL' HM DP' BC OL SL MC, mc')
    /\ arr_len DL' = N /\ arr_len HP' = 573 /\ arr_len DP' = 573 /\ 0 <= HL' <= sd_elems t /\ -1 <= mc' < sd_elems t.

Lemma ubt_loop1G : forall (f : nat) (L : dlay) (WS HS LB : Z) (s : deflate_state) (t : tree_id) (T N stp dsc : Z) (FC BC : arr) (HM OL SL MC : Z) (R : deflate_state * Z) (m0 : mem)
    (DL HP : arr) (HL : Z) (DP : arr) (n mc : Z)
    (x30 x31 ra sp gp tp s0 s1 s2 s3 s4 s5 s7 s8 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  u8arr usegs m T (u16s (avct FC DL N)) -> u32arr usegs m (dl_As L + 3008) (av32 HP 573) -> u8arr usegs m (dl_As L + 5308) (av8 DP 573) ->
  rw_cells usegs m (dl_As L + 5300) [C4 (wz HL); C4 (wz HM)] ->
  rw_cells usegs m (bv_unsigned sp + 16) (ubt_f16G dsc t L T) ->
  mem_inv usegs m -> dlayR L WS HS LB -> munch (Wbt1G L T N) m0 m -> wmono usegs m0 m ->
  dl_As L + 5968 <= bv_unsigned sp -> bv_unsigned sp + 208 < 2 ^ 63 ->
  T mod 4 = 0 -> dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> sd_elems t < N -> arr_len FC = N -> arr_len DL = N -> arr_len HP = 573 -> arr_len DP = 573 ->
  (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) ->
  0 <= HL <= n -> 0 <= n -> Z.of_nat (S f) = sd_elems t - n -> -1 <= mc < sd_elems t ->
  R = L1 t (bt_upd s t FC DL HP HL HM DP BC OL SL MC) n mc ->
  evt usegs (ubt1_postG L s t T N stp FC BC HM OL SL MC R ra sp gp tp s0 s1 s2 s3 s4 s5 s7 s8 s11 F fc m0)
      (MS (ubt1RG L T (sd_elems t) n mc stp x30 x31 ra sp gp tp s0 s1 s2 s3 s4 s5 s7 s8 s11) F (wz BT_L1G) fc None m (seg_rom usegs)).
Proof.
  induction f as [|f IH]; intros until m; intros ARR HPA DPA GC F16 MI LAY MU WM Bsp Rsp AL4 RT1 RT2 REN LFC LDL LHP LDP RFC RHL Rn Ef Rmc ER.
  all: pose proof (RefBuildTree1.elems_range t) as RE.
  all: lay_openR LAY.
  all: rewrite RefBuildTree1.L1_step in ER by lia.
  all: pose proof (RFC n ltac:(lia)) as Rf.
  all: pose proof (u16arr_read usegs m T (avct FC DL N) (2 * n) _ (wa (T + 4 * n + 2 + -2)) ARR (avct_nth_fc FC DL N n ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDf.
  all: pose proof (avct_zlength FC DL N ltac:(lia)) as LCT; pose proof (av32_zlength HP 573 ltac:(lia)) as L32; pose proof (av8_zlength DP 573 ltac:(lia)) as L8.
  all: unfold ubt1RG, BT_L1G; zs2; reg_as (mc + 0) mc; zs2; reg_as (4 * n + 2 + -2) (n * 4); zs2; ustep BT_TRAPG; zs2; ustep BT_TRAPG.
  all: zs2; rewrite zx16_small by lia; zstep; br_cases_s K.
  - (* [comment removed for export] *)
    rewrite (proj2 (Z.eqb_eq _ _) K) in ER. cbn [negb] in ER.
    ct_store_dl ARR FC DL N T n (wrap16 0) ltac:(reflexivity).
    zs2. reg_as (mc + 0) mc. zs2. zs2. zs2. zs2. reg_as (T + 4 * n + 6) (T + 4 * (n + 1) + 2). reg_as (4 * n + 6) (4 * (n + 1) + 2).
    zstep. br_cases_s K2; [|exfalso; lia].
    replace (n + 1) with (sd_elems t) in * by lia. rewrite RefBuildTree1.L1_end in ER.
    apply evt_done. unfold ubt1_postG, ubt1RG, BT_L1XG. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR|]. split; [exact HPA|]. split; [exact DPA|]. split; [exact GC|].
    split; [exact ER|]. rewrite ?arr_len_set. repeat split; lia.
  - (* [comment removed for export] *)
    rewrite (proj2 (Z.eqb_neq _ _) K) in ER. cbn [negb] in ER.
    zs2. zs2. ustep BT_TRAPG. zstep. ustep BT_TRAPG. zs2. shl_norm. ustep BT_TRAPG. zs2. shl_norm. zs2.
    h32_storeG HPA HP 573 (dl_As L + 3008) (HL + 1) n ltac:(reflexivity).
    ustep BT_TRAPG. ustep BT_TRAPG. zs2.
    pb_store DPA DP 573 (dl_As L + 5308) n (wrap8 0) ltac:(reflexivity).
    zs2. reg_as (n + 0) n. zs2. zs2. zs2. zs2. reg_as (T + 4 * n + 6) (T + 4 * (n + 1) + 2). reg_as (4 * n + 6) (4 * (n + 1) + 2).
    zstep. br_cases_s K2; [exfalso; lia|].
    replace (n + 1) with (sd_elems t) in * by lia. rewrite RefBuildTree1.L1_end in ER.
    apply evt_done. unfold ubt1_postG, ubt1RG, BT_L1XG. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ARR|]. split; [exact HPA|]. split; [exact DPA|]. split; [eassumption|].
    split; [exact ER|]. rewrite ?arr_len_set. repeat split; lia.
  - (* [comment removed for export] *)
    rewrite (proj2 (Z.eqb_eq _ _) K) in ER. cbn [negb] in ER.
    ct_store_dl ARR FC DL N T n (wrap16 0) ltac:(reflexivity).
    zs2. reg_as (mc + 0) mc. zs2. zs2. zs2. zs2. reg_as (T + 4 * n + 6) (T + 4 * (n + 1) + 2). reg_as (4 * n + 6) (4 * (n + 1) + 2).
    zstep. br_cases_s K2; [exfalso; lia|].
    eapply (IH L WS HS LB s t T N stp dsc FC BC HM OL SL MC R m0 (arr_set DL n (wrap16 0)) HP HL DP (n + 1) mc);
      [exact ARR| exact HPA| exact DPA| exact GC| eassumption| eassumption| exact LAY| exact MU| exact WM| exact Bsp| exact Rsp| exact AL4| exact RT1| exact RT2| exact REN| exact LFC
      | rewrite arr_len_set; exact LDL| exact LHP| exact LDP| exact RFC| lia| lia| lia| exact Rmc| exact ER].
  - (* [comment removed for export] *)
    rewrite (proj2 (Z.eqb_neq _ _) K) in ER. cbn [negb] in ER.
    zs2. zs2. ustep BT_TRAPG. zstep. ustep BT_TRAPG. zs2. shl_norm. ustep BT_TRAPG. zs2. shl_norm. zs2.
    h32_storeG HPA HP 573 (dl_As L + 3008) (HL + 1) n ltac:(reflexivity).
    ustep BT_TRAPG. ustep BT_TRAPG. zs2.
    pb_store DPA DP 573 (dl_As L + 5308) n (wrap8 0) ltac:(reflexivity).
    zs2. reg_as (n + 0) n. zs2. zs2. zs2. zs2. reg_as (T + 4 * n + 6) (T + 4 * (n + 1) + 2). reg_as (4 * n + 6) (4 * (n + 1) + 2).
    zstep. br_cases_s K2; [|exfalso; lia].
    eapply (IH L WS HS LB s t T N stp dsc FC BC HM OL SL MC R m0 DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0)) (n + 1) n);
      [exact ARR| exact HPA| exact DPA| eassumption| eassumption| eassumption| exact LAY| exact MU| exact WM| exact Bsp| exact Rsp| exact AL4| exact RT1| exact RT2| exact REN| exact LFC| exact LDL
      | rewrite arr_len_set; exact LHP| rewrite arr_len_set; exact LDP| exact RFC| lia| lia| lia| lia| exact ER].
Qed.
