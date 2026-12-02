(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ZBridge SysStep Walk RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_aefDenyA.

Local Ltac ifF_lit :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.

Section DenyA.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Lemma aef_alloc_deny_specA : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (bits n : Z) (ext : list Z) (rest : list byte),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.PAEF_BLOCK [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 1)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.PAEF_BLOCK + 4) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 bits); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 n)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.PAEF_BLOCK + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength ext))] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.PAEF_EXT [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 4096 (map (Z_to_bv 8) ext ++ rest)] ->
  0 <= bits < 2^32 -> 0 <= n < 2^32 -> Forall (fun e => 0 <= e < 256) ext ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_aefDenyA.aef_deny_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc bits n ext m)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.paef_deny_entry) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
Proof.
  intros until rest. intros AR NC EL EXT HB HN HE MI RIMG.
  unfold paef_deny_entry, PAEF_BLOCK, PAEF_EXT in *.
  match type of NC with rw_cells _ _ ?A _ => replace A with AddrAUS.d_tramp_bits32 in NC by reflexivity end.
  match type of EL with rw_cells _ _ ?A _ => replace A with AddrAUS.d_tramp_ext_len in EL by reflexivity end.
  pose proof (munch_refl [(AddrAUS.d_tramp_armed + 8, AddrAUS.d_tramp_armed + 12)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.

  assert (BX : (0 <= AddrAUS.d_tramp_ext /\ AddrAUS.d_tramp_ext + Z.of_nat 4096 <= 2^64)%Z) by lia.
  assert (LX : length (map (Z_to_bv 8) ext ++ rest) = 4096%nat) by (pose proof (cells_at_wf _ _ _ _ (proj1 EXT)) as W; cbn in W; tauto).
  rewrite length_app, length_map in LX.

  assert (NCX : forall m', rw_cells psegsAUS m' AddrAUS.d_tramp_bits32
                            [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 n)) + 1))] ->
                          rw_cells psegsAUS m' (AddrAUS.d_tramp_armed + 4) [C4 (Z_to_bv 64 bits); C4 (Z_to_bv 64 (DslBytes.m32 (n + 1)))]).
  { intros m' H. apply (rw_cells_C4_eq psegsAUS m' _ [C4 (Z_to_bv 64 bits)] (Z_to_bv 64 (bv_unsigned (sx32 (Z_to_bv 64 n)) + 1))); [| exact H].
    unfold sx32. rewrite (unsigned_lit n) by lia. rewrite !Z_to_bv_unsigned, DslBytes.m32_mod. unfold DslBytes.two32, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.

    clear - HN. ZBridge.mlia. }
  zstep. zstep. zstep. zstep. ifF_lit.
  zstep. zstep. zstep. zstep.
  zstep. if_cases K; zify_cond K.
  -
    apply (proj1 (sx32_u32_gt31A n HN)) in K.
    zstep. zstep. zstep. rewrite (aef_kexprA n) by lia.
    set (k := (n - 32) / 8) in *. assert (HK : 0 <= k < 2^29) by (subst k; ZBridge.mlia).
    assert (ABIT : DslState.aef_bit bits ext n = if (Z.to_N k <? DslBytes.lengthN ext)%N then Z.testbit (DslBytes.nthN (Z.to_N k) ext 0) (n mod 8) else false).
    { unfold DslState.aef_bit. replace (n <? 32) with false by (symmetry; apply Z.ltb_ge; lia). cbv zeta. fold k.
      replace ((n - 32) mod 8) with (n mod 8) by ZBridge.mlia. reflexivity. }
    zstep. if_cases K2; zify_cond K2.
    +
      change 18446744073709551615 with (Z.ones 64) in K2. rewrite !Z.land_ones in K2 by lia. unfold zlength in K2. rewrite !Z.mod_small in K2 by lia.
      zstep. zstep.
      rewrite KitFacts.lengthN_length in ABIT. replace (Z.to_N k <? N.of_nat (length ext))%N with false in ABIT by (symmetry; apply N.ltb_ge; lia).
      unfold aef_deny_postA, PAEF_BLOCK. rewrite ABIT. cbn [Z.b2z]. finish2. all: try eassumption. apply NCX; assumption.
    +
      change 18446744073709551615 with (Z.ones 64) in K2. rewrite !Z.land_ones in K2 by lia. unfold zlength in K2. rewrite !Z.mod_small in K2 by lia.
      zstep. zstep.
      replace (Z_to_bv 64 (AddrAUS.d_tramp_ext + k) : word) with (wa (AddrAUS.d_tramp_ext + k)) by reflexivity.
      pose proof (rw_cells_bytes_at _ _ _ _ EXT) as BA. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
      assert (RD : ov_read_bytes psegsAUS m0 (wa (AddrAUS.d_tramp_ext + k)) 1 = Some [Z_to_bv 8 (znth ext k)]).
      { rewrite (bytes_at_read psegsAUS m0 AddrAUS.d_tramp_ext _ k 1 BA) by (rewrite ?length_app, ?length_map; lia).
        f_equal. rewrite skipn_app. rewrite skipn_map. rewrite firstn_app. rewrite length_map, length_skipn, length_map.
        replace (1 - (length ext - Z.to_nat k))%nat with 0%nat by lia. cbn [firstn]. rewrite app_nil_r.
        unfold znth. destruct (Z.ltb_spec k 0); [lia|].
        destruct (skipn (Z.to_nat k) ext) as [|c tl] eqn:E.
        - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. cbn in E. lia.
        - cbn [firstn map]. f_equal. f_equal. rewrite <- (Nat.add_0_r (Z.to_nat k)), <- (nth_skipn _ ext 0 0%Z), E. reflexivity. }
      assert (CR : 0 <= znth ext k < 256).
      { unfold znth. destruct (Z.ltb_spec k 0); [lia|]. apply (proj1 (List.Forall_forall _ _) HE). apply nth_In. lia. }
      zstep. zstep. zstep. zstep. zstep. zstep.
      rewrite (aef_val_hiA (znth ext k) n CR HN).
      rewrite KitFacts.lengthN_length, KitFacts.nthN_nth in ABIT.
      replace (Z.to_N k <? N.of_nat (length ext))%N with true in ABIT by (symmetry; apply N.ltb_lt; lia).
      replace (nth (N.to_nat (Z.to_N k)) ext 0) with (znth ext k) in ABIT by (unfold znth; destruct (Z.ltb_spec k 0); [lia|]; rewrite Z_N_nat; reflexivity).
      unfold aef_deny_postA, PAEF_BLOCK. rewrite ABIT. finish2. all: try eassumption. apply NCX; assumption.
  -
    assert (K' : n < 32) by (destruct (Z.lt_ge_cases n 32) as [L|L]; [exact L | exfalso; pose proof (proj2 (sx32_u32_gt31A n HN) L); lia]).
    zstep. zstep. zstep. zstep. zstep.
    rewrite (aef_val_loA bits n HB ltac:(lia)).
    unfold aef_deny_postA, PAEF_BLOCK. unfold DslState.aef_bit. replace (n <? 32) with true by (symmetry; apply Z.ltb_lt; lia).
    finish2. all: try eassumption. apply NCX; assumption.
Qed.

End DenyA.
