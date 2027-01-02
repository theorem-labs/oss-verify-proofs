(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what the symbolic walks of printf_core use of its common text, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_common.v (release
   lines 32-33, 37-43, 48-49, 51-59, 62, 64-67, 69-70, 73-98, 100-101, 104-127, 129-161, 164-165, 167-173, 175-193,
   195-239, 241-252, 254-283, 285-286, 288-297, 301-334, 337-346, 348-349, 351-365, 367-372, 375-427, 429-449,
   451-456, 458-466, 468-479, 481-482, 485-492, 496-498, 505-537, 539-542, 544-546, 564-568, 570-574, 576-586,
   588-589, 591-594, 596-607, 609-626, 628-630, 632-636, 638-646, 648-659, 661-681, 714-721, 723-747, 749-756,
   758-765, 767, 769, 771-772, 777, 780-797, 799-833, 835-860, 862-921, 923-964, 966-1003, 1005-1011, 1013-1050,
   1052-1085, 1087-1093, 1095-1119, 1122-1128, 1131-1144, 1146-1164, 1166-1183, 1185-1202, 1204-1221, 1223-1240,
   1242-1261, 1263-1277, 1279-1298, 1301-1314, 1316-1333, 1335-1361, 1363-1366, 1368-1392, 1394-1396, 1398-1411,
   1413-1437, 1439-1449, 1451-1461, 1463-1473, 1475-1485, 1487-1497, 1499-1510, 1512-1538, 1540-1565, 1567-1587,
   1589-1614, 1616-1640, 1642-1670, 1672-1694, 1696-1715, 1717-1742, 1744-1777, 1779-1805, 1807-1813, 1815-1827,
   1829-1841, 1843-1860, with new proofs at 86-93, 468-479, 573-574, 634-635, 653-659, 667-671, 677-681, 780-797,
   838-860); the declarations at these lines keep their statements (names with the suffix _g, notations with the
   prefix p2_) and, except at the lines of new proofs, their proofs (but for zbl, below); the new proofs work over
   symbolic addresses (a walk for each block of code); the facts on addresses and code, the callee hypotheses and the
   step tactics are new; in the step tactics mseq and p2_mk_tinv, a goal of numerals alone is closed by a boolean
   computation (zbl, new; a goal that keeps a variable or an evar goes to lia), not lia; the Ltacs show_hyp, show_goal
   and dlia (release lines 34-36) are removed. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify, PreOmega
   and Lia, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc0.v, sha256
   242b6d28f71b0cde0af59542474592b44de1162dd7dd5199c1cd3a1928e28e9b,
   under a new name and without the instruction list, which is now in zshared/PrintfCoreCode.v; the walk's monadic goal
   with its laws for return and for unreachable code, its facts on shadow memory, the lowest stack bound and the address
   between the constant strings and the writable data are now fields of a new class p2env and no longer the ASan
   contracts' own; the memset hypothesis is stated at one footprint; mseq is one global tactic, which runs lia only on
   equations in Z, N or nat and on goals that are not equations; the bodies of p2_ienter and p2_ord are the global
   tactics p2_ienter_of and p2_ord_of, which take the section's fact as an argument; the local tactic p2_ileave no
   longer turns an implF goal back into the monadic goal; the local tactics jump, jumpM and p2_ord, which nothing here
   used, are removed; 4 comments are new. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/PrintfCoreKit.v,
   SHA-256 12fc5ce5776c6f7704480d67c5aa2922aed3bd05af7660c6e140998af670d535; items without data of
   zshared/PrintfCoreKit.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: items that other files hold now left out; loads and names of other files brought
   up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/PrintfCoreKit_general.v, SHA-256
   95de492c735d491e0e93947fef8caa0f190f462b764e283c949fb30463e13e12; with the module paths of this target. *)
(* 3 modules: definitions, lemmas and tactics that hold no data of the program, from PrintfCoreKit (PCore, PCore_2,
   PCore_3). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require F_fmt_fp_lib
  STRW_memsetAndRunDraw FmtFpAnd2More StrFun SFW1_lemmasAnd2More Printf_model PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More
  MachineSteps_MStateAndPropExec Cells RegsEquivAnd2More LiaTuning MachineStepsAndNumberGoals StoreFast Tac ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Printf_zfacts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SFModel_generalAndF_memset_general
  BothRuntimeState_general2And3More SymAmoAddAnd5More.

Module PCore.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu SFModel_generalAndF_memset_general.SFModel_general.SFModel Prelim F_fmt_fp_lib
    StepFAndExecF.ExecF ZifyLit
  asan_agrees_alloc_forced_only.Lib.LiaTuning asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Set Suggest Proof Using.
Import Arr FmtFpAnd2More.SoftFloat RegsEquivAnd2More.Frame MachineStepsAndNumberGoals.Step
  MachineSteps_MStateAndPropExec.MState
  MemAnd3More.Mem SFW1_lemmasAnd2More.SFW1_lemmas Printf_model AsanW.Printf_zfacts.
Local Ltac Lia.lia ::= lia_tuned.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Ltac hyp_cells :=
  lazymatch goal with |- rw_cells _ ?m ?A ?cs =>
    match goal with H : rw_cells _ m A ?cs' |- _ =>
      replace cs with cs' by (repeat (reflexivity || lazymatch goal with |- @eq Z _ _ => fail | _ => f_equal end); lia); exact H end
  end.
Ltac fix_stk := lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) =>
  match goal with H : stk _ m _ _ |- _ => let n := fresh "ST" in rename H into n end end.
Ltac fixK K := try (rewrite ?swrap32_small in K by lia); try (rewrite ?signed_of_Z in K by lia); try (rewrite ?Z.add_0_r in K).
Ltac brf K := if_cases K; zify_cond K; fixK K.
Ltac br K := brf K; try (exfalso; lia).
Ltac fixr := try (rewrite !swrap32_small by lia); try (rewrite !Z.add_0_r).
Lemma zb_length : forall l, length (zb l) = length l.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros. unfold
  zb. apply length_map. Qed.
Lemma zb_app : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros. unfold
  zb. apply map_app. Qed.
Lemma nth_error_zb : forall l i c, nth_error l i = Some c -> nth_error (zb l) i = Some (Z_to_bv 8 c).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros l i c
  H. unfold zb. rewrite nth_error_map, H. reflexivity. Qed.
Lemma znth_nth_error : forall l i, (0 <= i < zlength l)%Z -> nth_error l (Z.to_nat i) = Some (znth l i).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros l i Hi. unfold znth. destruct (Z.ltb_spec0 i 0); [lia|].
  destruct (nth_error l (Z.to_nat i)) as [c|] eqn:E.
  - rewrite (nth_error_nth _ _ _ E). reflexivity.
  - apply nth_error_None in E. unfold zlength in Hi. lia.
Qed.
Lemma Forall_znth : forall (P : Z -> Prop) l i, Forall P l -> (0 <= i < zlength l)%Z -> P (znth l i).
Proof using . ltac2:(PinC.pin_clear [@HF; @ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros P l i HF Hi. apply (proj1 (Forall_forall P l) HF). unfold znth. destruct (Z.ltb_spec0 i 0); [lia|].
  apply nth_In. unfold zlength in Hi. lia.
Qed.
Lemma land_lxor_distr : forall a b m, Z.land (Z.lxor a b) m = Z.lxor (Z.land a m) (Z.land b m).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros. apply
  Z.bits_inj'. intros n Hn. rewrite !Z.land_spec, !Z.lxor_spec, !Z.land_spec. destruct (Z.testbit a n), (Z.testbit b n),
  (Z.testbit m n); reflexivity. Qed.
Lemma lit_run_firstn : forall s, lit_run s = firstn (length (lit_run s)) s.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). induction s
    as [|c s IH]; cbn; [reflexivity|]. destruct ((c =? 0) || (c =? 37))%Z; cbn; [reflexivity|]. f_equal. exact IH. Qed.
Lemma lit_run_length : forall s, (length (lit_run s) <= length s)%nat.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). induction s
    as [|c s IH]; cbn; [lia|]. destruct ((c =? 0) || (c =? 37))%Z; cbn; lia. Qed.
Lemma lit_run_in : forall s j c, nth_error (lit_run s) j = Some c -> c <> 0%Z /\ c <> 37%Z.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    induction s as [|c s IH]; intros j c' H; cbn in H. { destruct j; discriminate. }
    destruct (Z.eqb_spec c 0); [destruct j; discriminate|]. destruct (Z.eqb_spec c 37); [destruct j; discriminate|]. cbn in H.
    destruct j as [|j]; cbn in H. { injection H as <-. lia. } eapply IH. exact H.
  Qed.
Lemma lit_run_stop : forall s c s', skipn (length (lit_run s)) s = c :: s' -> c = 0%Z \/ c = 37%Z.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    induction s as [|c s IH]; intros c' s' H; cbn in H; [discriminate|].
    destruct (Z.eqb_spec c 0); [cbn in H; injection H as <- _; lia|]. destruct (Z.eqb_spec c 37); [cbn in H; injection H as <- _; lia|].
    cbn in H. eapply IH. exact H.
  Qed.
Lemma land_M64_id : forall x, (0 <= x < 2^64)%Z -> Z.land x 18446744073709551615 = x.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros x Hx.
  change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma landM64_zero : forall p, (-2^63 <= p < 2^63)%Z -> (Z.land p 18446744073709551615 = 0 <-> p = 0)%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros p Hp. change 18446744073709551615%Z with (Z.ones 64). rewrite Z.land_ones by lia.
  split; intros H; [|subst p; reflexivity]. Z.div_mod_to_equations. nia.
Qed.
Lemma if_false_Z : forall a b : Z, (if false then a else b) = b. Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO;
  @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity. Qed.
Lemma if_true_Z : forall a b : Z, (if true then a else b) = a. Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO;
  @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity. Qed.
Lemma lor48_digit : forall d, (0 <= d < 10)%Z -> Z.lor d 48 = (48 + d)%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros d Hd.
  assert (H : (d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/ d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9)%Z) by lia.
  destruct H as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]; reflexivity.
Qed.
Lemma le1_small : forall v, (0 <= v < 256)%Z -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros v Hv.
  unfold le1. rewrite unsigned_lit by lia. cbn [Z_to_le_bytes]. reflexivity. Qed.
Lemma digits_aux_S : forall f b d y acc,
  digits_aux (S f) b d y acc = if y =? 0 then acc else digits_aux f b d (y / b) (d (y mod b) :: acc).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity.
  Qed.
Lemma digits_aux_acc : forall f b d y acc, digits_aux f b d y acc = digits_aux f b d y [] ++ acc.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  induction f as [|f IH]; intros b d y acc; [reflexivity|]. rewrite !digits_aux_S.
  destruct (y =? 0)%Z; [reflexivity|]. rewrite (IH _ _ _ (d (y mod b)%Z :: acc)), (IH _ _ _ [d (y mod b)%Z]). rewrite <- app_assoc. reflexivity.
Qed.
Lemma digits_aux_fuel : forall b f d y acc, (1 < b)%Z -> (0 <= y < b ^ Z.of_nat f)%Z ->
  digits_aux f b d y acc = digits_aux (S f) b d y acc.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros b. induction f as [|f IH]; intros d y acc Hb Hy.
  - rewrite digits_aux_S. rewrite Z.pow_0_r in Hy. replace y with 0%Z by lia. reflexivity.
  - rewrite !digits_aux_S. destruct (Z.eqb_spec y 0); [reflexivity|].
    apply IH; [lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hy by lia. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. rewrite Z.mul_comm. lia.
Qed.
Lemma dec_digits_0 : dec_digits 0 = [].
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity.
  Qed.
Lemma dec_digits_small : forall x, (1 <= x <= 9)%Z -> dec_digits x = [48 + x]%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros x Hx. unfold dec_digits. change 20%nat with (S (S 18)). rewrite !digits_aux_S.
  destruct (Z.eqb_spec x 0); [lia|]. rewrite Z.div_small by lia. cbn [Z.eqb]. rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma dec_digits_step : forall x, (10 <= x < 2^64)%Z -> dec_digits x = dec_digits (x / 10) ++ [48 + x mod 10]%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros x Hx. unfold dec_digits at 1. change 20%nat with (S 19). rewrite digits_aux_S.
  destruct (Z.eqb_spec x 0); [lia|]. rewrite digits_aux_acc. apply (f_equal2 (@app Z)); [|reflexivity]. unfold dec_digits. apply digits_aux_fuel; [lia|].
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  apply Z.lt_trans with (2^64)%Z; [lia|]. vm_compute. reflexivity.
Qed.
Lemma digits_aux_length : forall f b d y acc, (length (digits_aux f b d y acc) <= f + length acc)%nat.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  induction f as [|f IH]; intros b d y acc; [cbn; lia|]. rewrite digits_aux_S.
  destruct (y =? 0)%Z; [cbn; lia|]. specialize (IH b d (y / b)%Z (d (y mod b)%Z :: acc)). cbn [length] in IH. lia.
Qed.
Lemma dec_digits_length : forall x, (length (dec_digits x) <= 20)%nat.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros x.
  unfold dec_digits. pose proof (digits_aux_length 20 10 (fun v => 48 + v)%Z x []) as L. cbn [length Nat.add] in L.
  exact L. Qed.
Lemma dec_digits_range : forall x, Forall (fun c => 48 <= c < 58)%Z (dec_digits x).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros x. unfold dec_digits.
  assert (G : forall f y acc, Forall (fun c => 48 <= c < 58)%Z acc -> Forall (fun c => 48 <= c < 58)%Z (digits_aux f 10 (fun v => 48 + v)%Z y acc)).
  { induction f as [|f IH]; intros y acc Ha; [exact Ha|]. rewrite digits_aux_S.
    destruct (Z.eqb_spec y 0); [exact Ha|]. apply IH. constructor; [|exact Ha]. pose proof (Z.mod_pos_bound y 10 ltac:(lia)). lia. }
  apply G. constructor.
Qed.
Lemma upd_firstn_part : forall {X} (l : list X) i x n, (n <= i < length l)%nat -> firstn n (upd l i x) = firstn n l.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros X l i x n H. rewrite upd_firstn_skipn by lia. rewrite firstn_app, firstn_firstn, length_firstn.
  replace (Nat.min n i) with n by lia. replace (n - Nat.min i (length l))%nat with 0%nat by lia. cbn. apply app_nil_r.
Qed.
Lemma upd_skipn_at : forall {X} (l : list X) i x, (i < length l)%nat -> skipn i (upd l i x) = x :: skipn (S i) l.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros X l i x H. rewrite upd_firstn_skipn by lia. rewrite skipn_app, length_firstn.
  replace (Nat.min i (length l)) with i by lia. rewrite Nat.sub_diag, skipn_all2 by (rewrite length_firstn; lia). reflexivity.
Qed.
Lemma hex_digits_0 : forall l, hex_digits l 0 = [].
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity.
  Qed.
Lemma hex_digits_step : forall l x, (0 < x < 2^64)%Z ->
  hex_digits l x = hex_digits l (x / 16) ++ [Z.lor (znth XDIGITS (x mod 16)) l].
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros l x Hx. unfold hex_digits at 1. change 16%nat with (S 15). rewrite digits_aux_S.
  destruct (Z.eqb_spec x 0); [lia|]. rewrite digits_aux_acc. apply (f_equal2 (@app Z)); [|reflexivity]. unfold hex_digits. apply digits_aux_fuel; [lia|].
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  change (16 * 16 ^ Z.of_nat 15)%Z with (2^64)%Z. lia.
Qed.
Lemma hex_digits_length : forall l x, (length (hex_digits l x) <= 16)%nat.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros l x.
  unfold hex_digits. pose proof (digits_aux_length 16 16 (fun v => Z.lor (znth XDIGITS v) l) x []) as L. cbn [length
  Nat.add] in L. exact L. Qed.
Lemma hexchar_ok0 : forall n, (0 <= n < 0 + Z.of_nat 16)%Z -> ((48 <=? Z.lor (znth XDIGITS n) 0) && (Z.lor (znth XDIGITS n) 0 <? 103))%Z = true.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). apply
  Zrange_forallb. vm_compute. reflexivity. Qed.
Lemma hexchar_ok32 : forall n, (0 <= n < 0 + Z.of_nat 16)%Z -> ((48 <=? Z.lor (znth XDIGITS n) 32) && (Z.lor (znth XDIGITS n) 32 <? 103))%Z = true.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). apply
  Zrange_forallb. vm_compute. reflexivity. Qed.
Lemma hexchar_range : forall l v, (l = 0 \/ l = 32)%Z -> (0 <= v < 16)%Z -> (48 <= Z.lor (znth XDIGITS v) l < 103)%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros l v [-> | ->] Hv.
  - pose proof (hexchar_ok0 v ltac:(cbn; lia)) as E. apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
  - pose proof (hexchar_ok32 v ltac:(cbn; lia)) as E. apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
Qed.
Lemma hex_digits_range : forall l x, (l = 0 \/ l = 32)%Z -> Forall (fun c => 48 <= c < 103)%Z (hex_digits l x).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros l x Hl. unfold hex_digits.
  assert (G : forall f y acc, Forall (fun c => 48 <= c < 103)%Z acc -> Forall (fun c => 48 <= c < 103)%Z (digits_aux f 16 (fun v => Z.lor (znth XDIGITS v) l) y acc)).
  { induction f as [|f IH]; intros y acc Ha; [exact Ha|]. rewrite digits_aux_S.
    destruct (Z.eqb_spec y 0); [exact Ha|]. apply IH. constructor; [|exact Ha]. apply hexchar_range; [exact Hl|]. pose proof (Z.mod_pos_bound y 16 ltac:(lia)). lia. }
  apply G. constructor.
Qed.
Lemma ift : forall (X : Type) (a b : X), (if true then a else b) = a. Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO;
  @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity. Qed.
Lemma iff : forall (X : Type) (a b : X), (if false then a else b) = b. Proof using . ltac2:(PinC.pin_clear [@ra; @A;
  @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). reflexivity. Qed.
Lemma lo64_range : forall y, (0 <= lo64 y < 2^64)%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros y.
  unfold lo64. rewrite wrap64_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma hi64_range : forall y, (0 <= hi64 y < 2^64)%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros y.
  unfold hi64. rewrite wrap64_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma lo64_hi64 : forall y, (0 <= y < 2^128)%Z -> (lo64 y + 2^64 * hi64 y)%Z = y.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros y Hy. unfold lo64, hi64. rewrite !wrap64_mod. rewrite Z.shiftr_div_pow2 by lia.
  rewrite (Z.mod_small (y / 2^64)) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; [lia|]; change (2^64 * 2^64)%Z with (2^128)%Z; lia]).
  pose proof (Z.div_mod y (2^64) ltac:(lia)). lia.
Qed.
Section CANSEC2.
Context {segs : list Segment}.
Lemma zbytes_read_g : forall m A l i a,
  bytes_at segs m A (zb l) -> (0 <= i < zlength l)%Z -> a = wa (A + i) ->
  ov_read_bytes segs m a 1 = Some [Z_to_bv 8 (znth l i)].
Proof using . ltac2:(PinC.pin_clear [@A; @ra; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros m A l i a HB Hi ->.
  eapply (u8ro_read segs m A (zb l) i); [exact HB | | lia | reflexivity].
  apply nth_error_zb. apply znth_nth_error. exact Hi.
Qed.
Variable fmt : list Z.
Definition p2_sfx (k : Z) : list Z := skipn (Z.to_nat k) fmt.
Lemma sfx_cons_g : forall k, (0 <= k < zlength fmt)%Z -> p2_sfx k = znth fmt k :: p2_sfx (k + 1).
  Proof using fmt. ltac2:(PinC.pin_clear [@fmt; @ra; @A; @LO; @GLO; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    intros k Hk. unfold p2_sfx. rewrite Z2Nat.inj_add, Nat.add_1_r by lia.
    pose proof (znth_nth_error fmt k Hk) as E.
    destruct (nth_error_split fmt (Z.to_nat k) _ E) as (pre & post & Efmt & Hlen).
    rewrite Efmt at 1 2. rewrite skipn_app, skipn_all2, Hlen, Nat.sub_diag by lia. cbn [skipn app].
    rewrite <- Efmt. f_equal. rewrite Efmt at 1. change (pre ++ znth fmt k :: post) with (pre ++ ([znth fmt k] ++ post)).
    rewrite app_assoc, skipn_app, skipn_all2 by (rewrite length_app; cbn; lia). rewrite length_app. cbn [length].
    replace (S (Z.to_nat k) - (length pre + 1))%nat with 0%nat by lia. reflexivity.
  Qed.
End CANSEC2.
Local Open Scope Z_scope.
Lemma mk128_range : forall hi lo, 0 <= hi < 2^64 -> 0 <= lo < 2^64 -> 0 <= mk128 hi lo < 2^128.
  Proof using . ltac2:(PinC.pin_clear [@lo; @ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @m0; @rfmt; @q; @AP]).
    intros hi lo Hh Hl. unfold mk128. apply MemAnd3More.Bytes.lor_lt_pow2; [|lia].
    rewrite Z.shiftl_mul_pow2 by lia. change (2^128) with (2^64 * 2^64). nia.
  Qed.
Lemma shr64_range64 : forall a k, 0 <= a < 2^64 -> 0 <= k -> 0 <= Z.shiftr a k < 2^64.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros.
    apply PropExec.Z_shiftr_range; lia. Qed.
Lemma sra63_range : forall x, 0 <= sra63 x < 2^64.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros x.
    unfold sra63, ONES64. destruct (is_neg64 x); cbn; lia. Qed.
End PCore.

Module PCore_2.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu F_fmt_fp_lib ZifyLit asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Set Suggest Proof Using.
Import StrFun Cells MachineStepsAndNumberGoals.Step MachineSteps_MStateAndPropExec.MState
  MemAnd3More.Mem.
Local Ltac Lia.lia ::= lia_tuned.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Lemma land_land_same : forall a m, Z.land (Z.land a m) m = Z.land a m.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros.
  rewrite <- Z.land_assoc, Z.land_diag. reflexivity. Qed.
Lemma le8_of_bytes : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros bs HL. unfold le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 8))%Z with (2^64)%Z in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply Z_to_le_bytes_to_Z.
Qed.
Section CANSEC2.
Context {segs : list Segment}.
Lemma cb8_c8_in_g : forall m A pre post bs, rw_cells segs m A (pre ++ CB 8 bs :: post) -> rw_cells segs m A (pre ++ C8
  (le_bytes_to_word bs) :: post).
Proof using . ltac2:(PinC.pin_clear [@A; @ra; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite le8_of_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.
End CANSEC2.
End PCore_2.

Module PCore_3.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Prelim StdioAnd5More.Monad F_fmt_fp_lib ATypes StepFAndExecF.StepF StepFAndExecF.ExecF
    ZifyLit
  asan_agrees_alloc_forced_only.Lib.LiaTuning asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Set Suggest Proof Using.
Import Arr FmtFpAnd2More.FmtFp RegsEquivAnd2More.Frame MachineStepsAndNumberGoals.Step MemAnd3More.Mem
  asan_agrees_alloc_forced_only.Lib.Tac Printf_model AsanW.Printf_zfacts.
Local Ltac Lia.lia ::= lia_tuned.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Import PCore.
(** What the walk takes from the build's family: the monadic goal, the facts on shadow memory (none in the plain and
    UBSan builds), the lowest bound of the stack and the address between the constant strings and the writable
    data. *)
Class p2env (segs : list Segment) (St : Type) := {
  p2_implAM : forall {A : Type}, footprint -> StdioAnd5More.Monad.M St A -> St -> (A -> St -> machine_state -> Prop) ->
    machine_state
    ->
    Prop;
  p2_rclean : (word -> option byte) -> region -> Prop;
  p2_shclean : (word -> option byte) -> Z -> Z -> Z -> Z -> Prop;
  p2_khi : Z;
  p2_split : Z;
  p2_law_ret : forall {A : Type} RNG (a : A) s (Q : A -> St -> machine_state -> Prop) ms,
    evtF segs RNG (Q a s) ms -> p2_implAM RNG (mret a) s Q ms;
  p2_law_unr : forall {A : Type} RNG s (Q : A -> St -> machine_state -> Prop) ms, p2_implAM RNG munr s Q ms }.
(** On a monadic goal: go on with the machine's goal, by [H], the section's law [implAM_from_evt]. *)
Ltac p2_ienter_of H := lazymatch goal with |- p2_implAM _ _ _ _ _ => apply H | _ => idtac end.
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
Lemma In_firstn_w : forall {A} (x : A) n l, In x (firstn n l) -> In x l.
Proof using . ltac2:(PinC.pin_clear [@A; @ra; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros A x n
  l. revert n. induction l as [|y l IH]; intros [|n] H; cbn in H; try contradiction. destruct H as [->|H]; [left;
  reflexivity | right; eapply IH; exact H]. Qed.
Lemma In_skipn_w : forall {A} (x : A) n l, In x (skipn n l) -> In x l.
Proof using . ltac2:(PinC.pin_clear [@A; @ra; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros A x n
  l. revert n. induction l as [|y l IH]; intros [|n] H; cbn in H; try contradiction; [exact H|]. right. eapply IH. exact
  H. Qed.
Lemma Forall_sub : forall {A} (P : A -> Prop) (l : list A) n k, Forall P l -> Forall P (firstn n (skipn k l)).
Proof using . ltac2:(PinC.pin_clear [@A; @ra; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros A P l n k H. apply Forall_forall. intros x Hx. apply (proj1 (Forall_forall P l) H).
  eapply In_skipn_w. eapply In_firstn_w. exact Hx.
Qed.
Lemma zb_firstn : forall n l, zb (firstn n l) = firstn n (zb l).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros. unfold
  zb. rewrite firstn_map. reflexivity. Qed.
Lemma zb_skipn : forall n l, zb (skipn n l) = skipn n (zb l).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros. unfold
  zb. rewrite skipn_map. reflexivity. Qed.
Lemma parse_dir_conv_type : forall s d rest, parse_dir s = Some (d, rest) -> conv_type (d_t d) = Some (d_ty d).
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros s d rest PD. destruct (parse_dir_shape _ _ _ PD) as (_ & SH). destruct (parse_flags s 0) as [fl0 s1'].
  destruct SH as (_ & c1 & s1b & _ & _ & s2 & _ & c2 & s2b & _ & PX).
  destruct PX as [(_ & _ & _ & Ht & _ & CT) | (_ & _ & c3 & s3b & _ & _ & s3 & _ & _ & CT)]; [rewrite Ht|]; exact CT.
Qed.
Lemma parse_dir_xp : forall s d rest, parse_dir s = Some (d, rest) ->
  ((d_xp d = false /\ d_p d = -1) \/ (d_xp d = true /\ 0 <= d_p d <= INT_MAX))%Z.
Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
  intros s d rest PD. destruct (parse_dir_shape _ _ _ PD) as (_ & SH). destruct (parse_flags s 0) as [fl0 s1'].
  destruct SH as (_ & c1 & s1b & _ & _ & s2 & _ & c2 & s2b & _ & PX).
  destruct PX as [(_ & Hp & Hx & _) | (_ & Hx & c3 & s3b & _ & _ & s3 & G & _)].
  - left. split; [exact Hx | exact Hp].
  - right. split; [exact Hx|]. eapply getint_some_range; [|exact G]. unfold INT_MAX. lia.
Qed.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac acc_enrich_of_PCore_3 :=
    repeat match goal with
    | H : nth_error ?l ?k = Some ?x |- _ =>
        lazymatch goal with _ : (k < length l)%nat |- _ => fail | _ => pose proof (nth_error_some_bound l k x H) end
    end;
    rewrite ?u32s_length, ?u64s_length, ?length_app, ?repeat_length, ?zb_length in *; cbn [length] in *; unfold zlength in *.
Lemma land_bound'_g : forall a m, (0 <= a)%Z -> (0 <= m)%Z -> (0 <= Z.land a m <= a)%Z.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros a m Ha Hm. split; [apply Z.land_nonneg; left; exact Ha|].
    pose proof (Z.sub_land_same_l a m) as E.
    assert (0 <= Z.land a (Z.lnot m))%Z by (apply Z.land_nonneg; left; exact Ha). lia.
  Qed.
Section PrintfCore.
Context {segs : list Segment}.
Context {St : Type}.
Context {PE0 : p2env segs St}.
Local Notation implAM := (p2_implAM (segs:=segs) (St:=St)).
Local Notation sink_frame_stmt := (SymAmoAddAnd5More.printf_core_c_general.S_PRO.sink_frame_stmt segs).
Variables (Fp B BS : Z) (SINK : (word -> option byte) -> St -> Prop).
Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
Variables (RNG : footprint).
Variables (fmt : list Z).
Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
Lemma fmt_rng_g : forall i, (0 <= i < zlength fmt)%Z -> (0 <= znth fmt i < 256)%Z.
  Proof using fmt HF. clear SFR. intros i Hi. exact (Forall_znth _
    fmt i HF Hi). Qed.
Lemma implAM_eq_ms_g : forall {X} (c : M St X) s Q ms ms', ms = ms' -> implAM RNG c s Q ms' -> implAM RNG c s Q ms.
  Proof using St RNG. intros X c s Q ms ms' -> H. exact H. Qed.
Lemma sink_store_g : forall m st a (bs : list byte),
    SINK m st -> (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
    (a + Z.of_nat (length bs) <= Fp \/ Fp + 232 <= a)%Z -> (a + Z.of_nat (length bs) <= B \/ B + BS <= a)%Z ->
    SINK (write_to_mem m (wa a) bs) st.
  Proof using Fp B BS SINK SFR. clear HF.
    intros m st a bs HS Ha Hb D1 D2.
    apply (SFR [(a, a + Z.of_nat (length bs))]%Z m _ st HS).
    - apply munch_write; [apply munch_refl | lia | lia | cbn; lia].
    - apply wmono_write. apply wmono_refl.
    - constructor; [cbn; lia | constructor].
    - constructor; [cbn; lia | constructor].
  Qed.
Lemma sink_call_g : forall Wc m m' st,
    SINK m st -> munch Wc m m' -> wmono segs m m' ->
    Forall (fun iv => snd iv <= Fp \/ Fp + 232 <= fst iv)%Z Wc ->
    Forall (fun iv => snd iv <= B \/ B + BS <= fst iv)%Z Wc ->
    SINK m' st.
  Proof using Fp B BS SINK SFR. clear HF. intros Wc m m' st HS MU
    WM D1 D2. exact (SFR Wc m m' st HS MU WM D1 D2). Qed.
End PrintfCore.
Ltac transport_chunks_of_PCore_3 segs St Fp B BS SINK SFR segs m a bs :=
    repeat match goal with
    | H : bytes_at segs m ?A2 ?bs2 |- _ =>
        first [ apply (bytes_at_write_other segs m a bs A2 bs2) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_write segs m A2 n2 (wa a) bs) in H
    | H : rw_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (rw_cells_frame segs m A2 cs2 a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : ro_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (ro_cells_frame segs m A2 cs2 a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : u8arr segs m ?A2 ?xs |- _ =>
        first [ apply (u8arr_frame segs m A2 xs a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : u8ro segs m ?A2 ?xs |- _ =>
        first [ apply (u8ro_frame segs m A2 xs a bs) in H;
                [ | lia | simpl_sizes; slia | simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from store):" H; clear H ]
    | H : SINK m ?st |- _ =>
        first [ apply ((sink_store_g (segs:=segs) (St:=St) Fp B BS SINK SFR) m st a bs) in H; [ | lia | simpl_sizes;
          slia | simpl_sizes; slia | simpl_sizes; slia
          ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from store):" H; clear H ]
    end.
Ltac transport_after_call_of_PCore_3 segs St Fp B BS SINK SFR segs m m' MU WM :=
    let p2_W := lazymatch type of MU with munch ?p2_W _ _ => p2_W end in
    repeat match goal with
    | H : bytes_at segs m ?A2 ?bs2 |- _ =>
        first [ apply (bytes_at_transport segs p2_W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes;
          slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
    | H : rw_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (rw_cells_transport segs p2_W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from];
          simpl_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : ro_cells segs m ?A2 ?cs2 |- _ =>
        first [ apply (ro_cells_transport segs p2_W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes;
          slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : u8arr segs m ?A2 ?xs |- _ =>
        first [ apply (u8arr_transport segs p2_W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from];
          simpl_sizes; simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : u8ro segs m ?A2 ?xs |- _ =>
        first [ apply (u8ro_transport segs p2_W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes;
          simpl_arr_sizes; slia ]
              | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : SINK m ?st |- _ =>
        first [ eapply ((sink_call_g (segs:=segs) (St:=St) Fp B BS SINK SFR) p2_W m m' st) in H;
                [ | exact MU | exact WM
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil
                | repeat (apply Forall_cons; [ cbn [fst snd]; slia | ]); apply Forall_nil ]
              | idtac "note: dropping SINK hypothesis (not provably disjoint from callee footprint):" H; clear H ]
    | H : stk segs m ?loq ?hiq |- _ =>
        first [ apply (stk_transport_disjoint segs p2_W m m' loq hiq) in H; [ | exact MU | exact WM | cbn
          [disjoint_from]; slia ]
              | clear H ]
    | H : munch ?Wq ?mq m |- _ =>
        first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken p2_W Wq m m'); [ unfold sub_fp; cbn
          [outside]; intros; slia | exact MU ] ]
              | fail 100 "callee footprint not inside caller footprint" ]
    | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
    end.
Ltac len_norm := unfold zlength, zrepeat; rewrite ?repeat_length, ?zb_length, ?length_map, ?length_firstn,
    ?length_skipn, ?length_app; cbn [length]; try rewrite !Z2Nat.id by lia.
Ltac inreg_side := solve [ unfold inreg in *; len_norm; unfold zlength in *; lia ].
Ltac rng_side :=
    lazymatch goal with |- rng ?RNG0 ?lo' ?len' =>
      first [ assumption
            | match goal with H : rng RNG0 ?lo ?len |- _ => apply (rng_sub' RNG0 lo len lo' len' H); solve [len_norm; unfold zlength in *; lia] end ]
    end.
End PCore_3.
