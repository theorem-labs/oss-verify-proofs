(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit; a comment that says nothing about the proof is taken out. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.SysStep asan_agrees_alloc_forced_only.Lib.ITree
  asan_agrees_alloc_forced_only.Lib.Nodes asan_agrees_alloc_forced_only.Lib.Decode asan_agrees_alloc_forced_only.Lib.Arr
  asan_agrees_alloc_forced_only.Lib.FP asan_agrees_alloc_forced_only.Lib.MonadX.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMalloc_iface RCalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Target
  asan_agrees_alloc_forced_only.Spec.Driver asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD ZHarnessD ZTargetD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Exit Printf_lib Printf_stdio_iface Zlib_iface Driver_iface Drv_kit Zh_kit Zd_stderr Zd_h_iface Zd_h_ikit Zd_h_arith.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inflate HarnessSmall
  ZApiInst ZApiInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := Image.usegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac nm n t := first [t | fail 100 "premise" n].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Lemma Z_to_le_bytes_add : forall (a b : nat) z, Z_to_le_bytes (a + b) z = Z_to_le_bytes a z ++ Z_to_le_bytes b (Z.shiftr z (8 * Z.of_nat a)).
Proof.
  induction a as [|a IH]; intros b z; cbn [Z_to_le_bytes Nat.add app].
  - rewrite Z.shiftr_0_r. reflexivity.
  - rewrite IH. rewrite Z.shiftr_shiftr by lia. do 4 f_equal. lia.
Qed.

Lemma le8_small_split : forall k, 0 <= k < 2^32 -> le8 (Z_to_bv 64 k) = le4 (Z_to_bv 64 k) ++ le4 (Z_to_bv 64 0).
Proof.
  intros k Hk. unfold le8, le4, word_to_le_bytes. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite !Z.mod_small by lia. change 8%nat with (4 + 4)%nat at 1. rewrite Z_to_le_bytes_add. f_equal.
  rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_small by (cbn; lia). reflexivity.
Qed.

Definition zdx_okb (a : Z) : bool :=
  match seg_rom usegs (wa a), wview usegs (fun _ => None) (wa a) with Some _, Some _ => true | _, _ => false end.
Lemma zdx_okb_all : forallb zdx_okb (zrange ZDH_STATICS 16) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zdx_stk : forall m, stk usegs m ZDH_STATICS (ZDH_STATICS + 16).
Proof.
  intros m. unfold ZDH_STATICS. split; [lia|]. split; [lia|]. intros a Ha.
  assert (IN : In a (zrange ZDH_STATICS 16)) by (apply zrange_in; unfold ZDH_STATICS; lia).
  pose proof (proj1 (forallb_forall _ _) zdx_okb_all a IN) as OK. unfold zdx_okb in OK.
  destruct (seg_rom usegs (wa a)) as [br|] eqn:ER; [| discriminate].
  destruct (wview usegs (fun _ => None) (wa a)) as [bw|] eqn:EW; [| discriminate].
  unfold mrd, wview in *. destruct (m (wa a)) as [b|] eqn:EM.
  - split; [congruence| exists b; reflexivity].
  - split; [rewrite EW; congruence| exists br; exact ER].
Qed.

Lemma zdx_cells_any : forall m, exists v1 v2 : word, rw_cells usegs m ZDH_STATICS [C8 v1; C8 v2].
Proof.
  intros m. destruct (stk_carve usegs m ZDH_STATICS (ZDH_STATICS + 16) 16 (zdx_stk m) ltac:(lia)) as [_ (junk & RW)].
  replace (ZDH_STATICS + 16 - Z.of_nat 16) with ZDH_STATICS in RW by lia.
  pose proof RW as [[WF _] _]. cbn [cells_wf cell_wf] in WF. destruct WF as [LJ _].
  destruct (le8_of_bytes (firstn 8 junk) ltac:(rewrite length_firstn; lia)) as (z1 & _ & E1).
  destruct (le8_of_bytes (skipn 8 junk) ltac:(rewrite length_skipn; lia)) as (z2 & _ & E2).
  exists (Z_to_bv 64 z1), (Z_to_bv 64 z2). eapply rw_cells_recast; [exact RW| cbn; tauto|].
  cbn [cells_bytes cbytes app]. rewrite E1, E2, !app_nil_r. apply firstn_skipn.
Qed.

Lemma zext8_small : forall p, 0 <= p < 256 -> bv_unsigned (Z_to_bv 8 p) = p.
Proof. intros p Hp. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. apply Z.mod_small. exact Hp. Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.
Notation zd := the_zapiD.
#[local] Transparent the_zapi the_zapiD.

Lemma lx_env_munch_zd : forall W m m' s OW LB (sp sp' tp : word) B lo errv canary,
  RHEAP_frame_stmt ->
  lx_env m s OW LB sp tp B lo errv canary -> munch W m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  stk usegs m' lo (bv_unsigned sp') -> bv_unsigned sp' <= B ->
  Forall (rclient_write_ok (OW ++ LB)) W ->
  (forall a, B <= a \/ (0x2c000 <= a < 0x5f000 /\ ~ stderr_addr a /\ ~ (ZDH_STATICS <= a < ZDH_STATICS + 32)) -> outside W a) ->
  stderr_wfile0 m' -> (exists v1 v2 : word, rw_cells usegs m' ZH_STATICS [C8 v1; C8 v2]) ->
  lx_env m' s OW LB sp' tp B lo errv canary.
Proof.
  intros W m m' s OW LB sp sp' tp B lo errv canary HFRAME (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI) MU WM MI' ST' SPB' WOK OUT SEW' ZHC'.
  pose proof (agree_on_of_munch _ _ _ MU WM) as AG.
  assert (IMG : forall a, 0x2c000 <= a < 0x5f000 -> ~ stderr_addr a -> ~ (ZDH_STATICS <= a < ZDH_STATICS + 32) -> outside W a) by (intros a Ha Hs Hz; apply OUT; right; auto).
  unfold lx_env. split; [eapply HFRAME; eassumption|].
  split. { eapply lx_statics_agree; [exact AG| | exact LXS]. intros a Ha. apply IMG; unfold lxs_addr, stderr_addr, LX_GOT_STDERR, LX_STDERR_PTR, ZDH_STATICS in *; lia. }
  split. { destruct ZLS as (N1 & N2 & _ & MRP). unfold zl_statics.
           assert (TR : forall a : word, outside W (bv_unsigned a) -> m a = None -> m' a = None).
           { intros a Po E. pose proof (bv_unsigned_in_range 64 a) as Ra. change (bv_modulus 64) with (2^64) in Ra.
             destruct (AG (bv_unsigned a) Ra Po) as [E' _]. unfold wa in E'. rewrite Z_to_bv_bv_unsigned in E'. congruence. }
           split; [intros a Ha; apply TR; [apply IMG; unfold stderr_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZDH_STATICS in *; lia| apply N1; exact Ha]|].
           split; [intros a Ha; apply TR; [apply IMG; unfold stderr_addr, ZL_GOT_LO, ZL_GOT_HI, ZDH_STATICS in *; lia| apply N2; exact Ha]|].
           split; [exact ZHC'|]. eapply rw_cells_agree; [exact AG| exact MRP|]. intros a Ha. cbn in Ha. apply IMG; unfold stderr_addr, ZL_MREPL, ZDH_STATICS in *; lia. }
  split; [exact SEW'|].
  split. { eapply ssp_cells_agree; [exact AG| | exact SSP]. intros a Ha. apply IMG; unfold ssp_addr, stderr_addr, got_ssp, ssp_guard, ZDH_STATICS in *; lia. }
  split. { eapply rauxv_ok_agree; [exact AG| | | exact AUX]; intros a Ha; [apply OUT; left; exact Ha| apply IMG; unfold RAUXV_CELL, stderr_addr, ZDH_STATICS in *; lia]. }
  split; [exact SPB'|]. split; [exact B63|]. split; [exact ST'|]. split; [exact LOC|]. split; [exact LOG|].
  split. { eapply rw_cells_agree; [exact AG| exact ERR|]. intros a Ha. rewrite TP in Ha. unfold OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RATP in Ha. unfold wz in Ha. rewrite unsigned_lit in Ha by lia.
           change (Z.of_nat (cells_size [C4 errv])) with 4 in Ha. apply IMG; unfold stderr_addr, ZDH_STATICS; lia. }
  split; [exact TP| exact MI'].
Qed.

Section FZ.
  Hypothesis FREE : rfree_stmt.
  Hypothesis TDEF : rtest_dict_deflate_stmt.
  Hypothesis TINF : rtest_dict_inflate_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.

  Lemma dictD_len : forall d, Forall (fun c => 0 <= c < 256) d -> zlength (dictD (norm8 d)) = dictlen (pbyte d) (zlength d).
  Proof.
    intros d DR. rewrite (norm8_id d DR). pose proof (pbyte_range d DR) as PB.
    unfold dictD, dictlen, Prelim.ztake. cbv beta delta [ZIface.zlength Prelim.zlength] in *. rewrite length_firstn.
    destruct (Z.ltb_spec (Z.of_nat (length d)) (pbyte d)); lia.
  Qed.

  Lemma statics_to_zd : forall m D d (vI : word), Forall (fun c => 0 <= c < 256) d ->
    rw_cells usegs m ZDH_STATICS [C8 (wz D); C8 (wz (dictlen (pbyte d) (zlength d))); C8 (wz (zlength d)); C8 vI] ->
    zd_statics m D d (bv_unsigned vI).
  Proof.
    intros m D d vI DR ZH. pose proof (pbyte_range d DR) as PB.
    assert (DICN : 0 <= dictlen (pbyte d) (zlength d) < 256) by (unfold dictlen; pose proof (zlength_nonneg d); destruct (Z.ltb_spec (zlength d) (pbyte d)); lia).
    unfold zd_statics. rewrite (dictD_len d DR). unfold wz. rewrite Z_to_bv_bv_unsigned.
    eapply rw_cells_recast; [exact ZH| cbn; tauto|].
    unfold wz. cbn [cells_bytes cbytes app]. rewrite (le8_small_split (dictlen (pbyte d) (zlength d))) by lia. reflexivity.
  Qed.

  Lemma size_testD : forall n, 0 <= n < 2^30 ->
    (Z.land (n + -102401) 18446744073709551615 < 18446744073709449216 <-> n < 1 \/ 102400 < n).
  Proof.
    intros n Hn. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    destruct (Z.le_gt_cases 102401 n) as [G|G].
    - rewrite Z.mod_small by lia. lia.
    - replace ((n + -102401) mod 2^64) with (n + -102401 + 2^64) by (apply (Z.mod_unique_pos _ _ (-1)); lia). lia.
  Qed.

  Lemma fz_ret : forall (ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (scs : list cell) (lo : Z) (Q : machine_state -> Prop),
    rw_cells usegs m (bv_unsigned sp + -32) scs -> cells_size scs = 24%nat -> rw_cells usegs m (bv_unsigned sp + -8) [C8 ra] ->
    stk usegs m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp + -32 -> mem_inv usegs m -> bv_unsigned sp < 2^63 -> 32 <= bv_unsigned sp ->
    (forall t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6', stk usegs m lo (bv_unsigned sp) ->
       Q (MS (mkR ra sp gp tp t0' t1' t2' S0 S1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m (seg_rom usegs))) ->
    evt usegs Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 S0 S1 a0 a1 a2 a3 a4 a5 a6 a7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                    F (Z_to_bv 64 0x1644c) fc None m (seg_rom usegs)).
  Proof.
    intros until Q. intros FRL SZ FRH ST LO MI SPH SPL KK.
    zstep. zstep.
    assert (FALL : rw_cells usegs m (bv_unsigned sp + -32) (scs ++ [C8 ra])).
    { apply (proj2 (rw_cells_app usegs _ _ _ _)). split; [exact FRL|]. rewrite SZ. eapply rw_cells_addr_eq; [exact FRH| cbn; lia]. }
    eapply stk_release in FALL; [| exact ST| lia]. rewrite cells_size_app, SZ in FALL. cbn [cells_size csize Nat.add] in FALL.
    replace (bv_unsigned sp + -32 + Z.of_nat 32) with (bv_unsigned sp) in FALL by lia.
    zstep. zstep. apply evt_done. apply KK. exact FALL.
  Qed.

  Lemma fz_exit : forall (ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) (s0 s : PState) (LB LK : list block) (D : Z) (d : list Z) (scs : list cell) (lo B : Z) (errv canary : word),
    lx_env m s LK LB (Z_to_bv 64 (bv_unsigned sp + -32)) tp B lo errv canary ->
    rw_cells usegs m (bv_unsigned sp + -32) scs -> cells_size scs = 24%nat -> rw_cells usegs m (bv_unsigned sp + -8) [C8 ra] ->
    lx_pres LB (bv_unsigned sp) [LXW_ZD; LXW_STDERR] m0 m -> ps_so s = ps_so s0 -> ps_fa s = ps_fa s0 -> frm0 fc ->
    (length LK <= 8)%nat -> payload_ok m LB D d ->
    bv_unsigned sp <= B -> lo <= bv_unsigned sp - ZDH_FUZZ_STACK ->
    evt usegs (rfuzz_oneD_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s0 LB D d lo B canary m0 0 s)
        (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 S0 S1 a0 a1 a2 a3 a4 a5 a6 a7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
            F (Z_to_bv 64 0x1644c) fc None m (seg_rom usegs)).
  Proof.
    intros until canary. intros ENV FRL SZ FRH PRES ESO EFA FRM LKL POK SPB LOSP.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof ENV as (_ & _ & _ & _ & _ & _ & _ & B63 & ST & LOC & _ & _ & _ & MI).
    unfold ZDH_FUZZ_STACK, ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK in LOSP.
    rewrite unsigned_lit in ST by lia.
    eapply fz_ret; [exact FRL| exact SZ| exact FRH| exact ST| lia| exact MI| lia| lia|]. intros. unfold rfuzz_oneD_post.
    do 15 eexists. exists F, fc, m, LK. split; [reflexivity|].
    split; [| split; [exact LKL| split; [reflexivity| split; [reflexivity| exact POK]]]].
    unfold lx_post_env. split; [exists errv; eapply lx_env_sp; [exact ENV| assumption| exact SPB]|].
    split; [exact FRM|]. split; [exact PRES|]. split; [exact ESO| exact EFA].
  Qed.

  Theorem fz_main : rfuzz_oneD_stmt.
  Proof.
    unfold rfuzz_oneD_stmt. intros until canary.
    intros HP0 LXS0 ZLS0 SEW0 SSP0 AUX0 SPB B63 ST0 LOC LOG LOSP ERR0 TP MI0 SP16 POK0 FRM -> ->.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof LOSP as LOSP0. unfold ZDH_FUZZ_STACK, ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    pose proof POK0 as (DBY0 & DR & D0 & D63 & D30 & PIN0).
    assert (DL0 : 0 <= zlength d) by (unfold zlength; lia).
    assert (ENV0 : lx_env m s [] LB sp tp B lo errv canary).
    { unfold lx_env. cbn [app]. unfold GLOBALS_TOP. repeat (split; [eassumption|]). eassumption. }

    change (@Prelim.zlength Z) with (@ZIface.zlength Z) in D63, D30, PIN0.
    assert (PAYR : forall a, D <= a < D + zlength d -> a < lo /\ (a < 0x10000 \/ 0x5f000 <= a) /\ in_block LB a).
    { intros a Ha. destruct PIN0 as [EP|(bd & Hbd & B1 & B2)]; [rewrite EP in Ha; unfold zlength in Ha; cbn in Ha; lia|].
      pose proof (HBR _ _ _ _ HP0 Hbd) as (_ & _ & _ & BC & BI). split; [lia|]. split; [lia|]. exists bd. split; [exact Hbd| lia]. }

    destruct (zdx_cells_any m) as (vD & vL & ZHlo). pose proof ZLS0 as (_ & _ & (vN & vI & ZHhi) & _).
    assert (ZHC : rw_cells usegs m ZDH_STATICS [C8 vD; C8 vL; C8 vN; C8 vI]).
    { apply (proj2 (rw_cells_app usegs _ _ [_;_] _)). split; [exact ZHlo|]. unfold ZDH_STATICS, ZH_STATICS in *. cbn [cells_size csize Nat.add]. exact ZHhi. }
    clear ZHlo ZHhi. unfold ZDH_STATICS in ZHC.
    unfold fuzz_oneD. cbn [bind ret lops Target.ops lib_malloc lib_free].
    change (@Prelim.zlength Z) with (@ZIface.zlength Z).
    unfold ZDH_FUZZ. cbv beta delta [MallocRep.wz].
    pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp); (ZDH_STATICS, ZDH_STATICS + 24)] m) as MU. pose proof (wmono_refl usegs m) as WM. unfold ZDH_STATICS in MU.
    assert (LD : Z.of_nat (length (to_bytes d)) = zlength d) by (rewrite to_bytes_len; reflexivity).
    unfold implM. iprefix.
    zstep. carve_frame 32%nat ST0.
    apply (rw_cells_split_CB usegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.

    zstep. zstep. zstep. zstep. zs.

    assert (OWN : forall mm (w1 w2 w3 : word), munch [(bv_unsigned sp + -32, bv_unsigned sp); (252608, 252608 + 24)] m mm -> wmono usegs m mm -> mem_inv usegs mm ->
                    stk usegs mm lo (bv_unsigned sp + -32) -> rw_cells usegs mm 252608 [C8 w1; C8 w2; C8 w3; C8 vI] ->
                    lx_env mm s [] LB (Z_to_bv 64 (bv_unsigned sp + -32)) tp B lo errv canary
                    /\ lx_pres LB (bv_unsigned sp) [LXW_ZD; LXW_STDERR] m mm /\ payload_ok mm LB D d).
    { intros mm w1 w2 w3 MUm WMm MIm STm ZHm.
      split; [| split].
      - eapply (lx_env_munch_zd _ m mm); [exact HFRAME| exact ENV0| exact MUm| exact WMm| exact MIm| rewrite unsigned_lit by lia; exact STm| rewrite unsigned_lit by lia; lia| | | | ].
        + constructor; [left; cbn [fst]; lia|]. constructor; [| constructor]. right; left. cbn [fst snd].
          unfold OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RCTX, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RGOT_SSP. lia.
        + intros a Ha. cbn [outside]. unfold ZDH_STATICS, stderr_addr in Ha. lia.
        + eapply stderr_wfile0_agree; [exact (agree_on_of_munch _ _ _ MUm WMm)| | exact SEW0]. intros a Ha. cbn [outside]. unfold stderr_addr in Ha. lia.
        + exists w3, vI. apply (proj1 (rw_cells_app usegs _ _ [_;_] _)) in ZHm. destruct ZHm as [_ ZHm]. unfold ZH_STATICS. exact ZHm.
      - eapply lx_pres_of_munch; [exact MUm| exact WMm|]. intros a [HX [Ha|[(b & Hb & Hr)|[Ha _]]]]; cbn [outside].
        + lia.
        + pose proof (HBR _ _ _ _ HP0 Hb) as (_ & _ & _ & BC & BI). lia.
        + split; [lia|]. split; [| exact I]. intros Hz. apply HX. cbn [rin_ivs]. left. unfold LXW_ZD, ZDH_STATICS. cbn [fst snd]. lia.
      - eapply payload_ok_agree; [exact (agree_on_of_munch _ _ _ MUm WMm)| exact POK0|]. intros a Ha. destruct (PAYR a Ha) as (P1 & P2 & _). cbn [outside]. lia. }
    zstep. if_cases KSZ; zify_cond KSZ.
    {
      apply (size_testD (zlength d) ltac:(lia)) in KSZ.
      replace ((zlength d <? 1) || (ZD_MAX <? zlength d)) with true by (symmetry; apply orb_true_iff; unfold ZD_MAX; destruct KSZ; [left; apply Z.ltb_lt| right; apply Z.ltb_lt]; lia).
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => destruct (OWN mx vD vL vN MU WM MI0 ST0 ZHC) as (ENV1 & PRES1 & POK1) end.
      pose proof FR as FR'. apply (proj1 (rw_cells_app usegs _ _ [_;_;_] _)) in FR'. destruct FR' as [FRL1 FRH1]. cbn [cells_size csize Nat.add] in FRH1.
      replace (bv_unsigned sp + -32 + Z.of_nat 24) with (bv_unsigned sp + -8) in FRH1 by lia.
      eapply evt_mono; [eapply fz_exit with (m0 := m) (s0 := s) (LK := []) (LB := LB) (D := D) (d := d);
        [exact ENV1| exact FRL1| reflexivity| exact FRH1| exact PRES1| reflexivity| reflexivity| exact FRM| cbn; lia| exact POK1| exact SPB| exact LOSP0]|].
      intros ms' H'. apply impl_ret_ok. apply evt_done. exact H'. }
    assert (SZ : 1 <= zlength d <= ZD_MAX).
    { unfold ZD_MAX. pose proof (size_testD (zlength d) ltac:(lia)) as [_ STT].
      destruct (Z.lt_ge_cases (zlength d) 1) as [X|X]; [exfalso; pose proof (STT (or_introl X)); lia|].
      destruct (Z.lt_ge_cases 102400 (zlength d)) as [Y|Y]; [exfalso; pose proof (STT (or_intror Y)); lia| lia]. }
    replace ((zlength d <? 1) || (ZD_MAX <? zlength d)) with false by (symmetry; apply orb_false_iff; split; [apply Z.ltb_ge| apply Z.ltb_ge]; lia).
    unfold ZD_MAX in SZ.
    destruct PIN0 as [EP|(bd & INBD & BD1 & BD2)]; [exfalso; rewrite EP in SZ; unfold zlength in SZ; cbn in SZ; lia|].
    pose proof (HBR _ _ _ _ HP0 INBD) as (_ & _ & _ & BDC & BDI).

    zstep. zstep. zs. zs.
    zstep. if_cases KN; zify_cond KN; [exfalso; rewrite ?unsigned_lit in KN by lia; lia|].

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      lazymatch goal with MIx : mem_inv _ mx, STx : stk _ mx _ _ |- _ =>
        destruct (OWN mx _ _ _ MU WM MIx STx ZHC) as (_ & _ & (DBYa & _)) end;
      assert (PBY : ov_read_bytes usegs mx (Z_to_bv 64 D) 1 = Some [Z_to_bv 8 (pbyte d)])
        by (eapply (u8ro_read usegs mx D (to_bytes d) 0); [exact DBYa| destruct d as [|b t]; [unfold zlength in SZ; cbn in SZ; lia| reflexivity]| lia| f_equal; lia]);
      clear DBYa
    end.
    pose proof (pbyte_range d DR) as PB.
    zstep.
    cbv beta. rewrite (zext8_small (pbyte d) PB).

    assert (DICN : 0 <= dictlen (pbyte d) (zlength d) <= zlength d /\ dictlen (pbyte d) (zlength d) < 256) by (clear - PB SZ; unfold dictlen; destruct (Z.ltb_spec (zlength d) (pbyte d)); lia).
    assert (STEP2 : forall Q mm (x1 x8 x12 x13 : word),
              evt usegs Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 x8 s1 (Z_to_bv 64 (pbyte d)) (Z_to_bv 64 (dictlen (pbyte d) (zlength d))) x12 x13 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (Z_to_bv 64 0x16428) fc None mm (seg_rom usegs)) ->
              evt usegs Q (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 x8 s1 (Z_to_bv 64 (pbyte d)) (Z_to_bv 64 (zlength d)) x12 x13 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (Z_to_bv 64 0x16420) fc None mm (seg_rom usegs))).
    { intros Q mm x1 x8 x12 x13 KK. unfold dictlen in *.
      zstep. if_cases KD; zify_cond KD.
      - assert (E : (zlength d <? pbyte d) = true) by (apply Z.ltb_lt; lia). rewrite E in KK. exact KK.
      - assert (E : (zlength d <? pbyte d) = false) by (apply Z.ltb_ge; lia). rewrite E in KK. zstep. exact KK. }
    apply STEP2. clear STEP2.

    zs. zstep. zstep. zstep.
    try rename m1 into m1_old.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1 end.
    lazymatch goal with MIx : mem_inv _ m1, STx : stk _ m1 _ _ |- _ =>
      destruct (OWN m1 _ _ _ MU WM MIx STx ZHC) as (ENV1 & PRES1 & POK1); rename STx into ST1 end.
    assert (E32 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    assert (SPM : (bv_unsigned sp + -32) mod 16 = 0) by (clear - SP16; Z.div_mod_to_equations; lia).
    assert (ZST1 : zd_statics m1 D d (bv_unsigned vI)) by (apply statics_to_zd; [exact DR| unfold ZDH_STATICS; cbv beta delta [MallocRep.wz]; exact ZHC]).

    pose proof FR as FR'. apply (proj1 (rw_cells_app usegs _ _ [_;_;_] _)) in FR'. destruct FR' as [FRL1 FRH1]. cbn [cells_size csize Nat.add] in FRH1.
    replace (bv_unsigned sp + -32 + Z.of_nat 24) with (bv_unsigned sp + -8) in FRH1 by lia.
    pose proof FRL1 as FRL1'. apply (proj1 (rw_cells_app usegs _ _ [_] _)) in FRL1'. destruct FRL1' as [FRP1 FRC1]. cbn [cells_size csize Nat.add] in FRC1.
    replace (bv_unsigned sp + -32 + Z.of_nat 8) with (bv_unsigned sp + -24) in FRC1 by lia.
    pose proof FRC1 as [[WFL _] _]. cbn [cells_wf cell_wf] in WFL. destruct WFL as (LJ0 & _).
    destruct (le8_of_bytes _ LJ0) as (zc0 & _ & Ezc0).
    assert (PCC1 : rw_cells usegs m1 (bv_unsigned sp + -24) [C8 (Z_to_bv 64 zc0); C8 (Z_to_bv 64 0)]).
    { eapply rw_cells_recast; [exact FRC1| cbn; tauto| cbn [cells_bytes cbytes app]; rewrite Ezc0; reflexivity]. }
    clear FR FRC1 OWN.
    set (RP := rfuzz_oneD_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB D d lo B canary m).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s RP msx) end.
    eapply implM_bind.
    { eapply (TDEF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 s LB (bv_unsigned sp + -24) D (bv_unsigned vI) d _ _ lo B errv canary);
        rewrite ?E32; unfold ZDH_MAX, ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK;
        [ exact ENV1 | exact ZST1 | exact POK1 | exact SZ | exact PCC1 | lia | lia | clear - SP16; Z.div_mod_to_equations; lia
        | lia | exact SPM | exact FRM | f_equal; lia | f_equal; lia ]. }
    cbv beta. intros r ss2 ms2 PO. unfold rtest_dict_deflate_post in PO.
    destruct PO as (z0 & z1 & z2 & g0 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & z3 & z4 & z5 & z6 & F2 & fc2 & m2 & C & LK & -> & ((errv2 & ENV2) & FRM2 & LXP2 & ESO2 & EFA2) & LKL & PCC2 & CARR2 & CCL2 & CLR2 & ZST2 & DID2).
    replace (ret_pc (Z_to_bv 64 0x16438)) with (Z_to_bv 64 0x16438) by (symmetry; rpc).
    rewrite E32 in LXP2. pose proof (agree_of_lx_pres _ _ _ _ _ LXP2) as AG2.
    destruct r as [cp cl comprc dictId]. cbn [tdd_cp tdd_cl tdd_comprc tdd_dictId] in *.
    pose proof ENV2 as (HP2 & _ & _ & _ & _ & AUX2 & _ & _ & ST2 & _ & _ & ERR2 & _ & MI2). rewrite E32 in ST2.
    unfold ZDB_MAX in CLR2.
    assert (FRH2 : rw_cells usegs m2 (bv_unsigned sp + -8) [C8 ra]).
    { eapply rw_cells_agree; [exact AG2| exact FRH1|]. intros a Ha. cbn in Ha. apply stack_client; [lia|]. cbn [rin_ivs fst snd]. unfold LXW_ZD, LXW_STDERR, ZDH_STATICS, LX_STDERR_FILE. cbn [fst snd]. lia. }
    assert (FRP2 : rw_cells usegs m2 (bv_unsigned sp + -32) [CB 8 (take 8 junk)]).
    { eapply rw_cells_agree; [exact AG2| exact FRP1|]. intros a Ha. cbn in Ha. apply stack_client; [lia|]. cbn [rin_ivs fst snd]. unfold LXW_ZD, LXW_STDERR, ZDH_STATICS, LX_STDERR_FILE. cbn [fst snd]. lia. }
    assert (POK2 : payload_ok m2 LB D d).
    { eapply payload_ok_agree; [exact AG2| exact POK1|]. intros a Ha. destruct (PAYR a Ha) as (P1 & P2 & (b & Hb & Hr)).
      eapply block_client; [exact Hb| exact Hr|]. cbn [rin_ivs fst snd]. unfold LXW_ZD, LXW_STDERR, ZDH_STATICS, LX_STDERR_FILE. cbn [fst snd]. lia. }
    assert (PRES2 : lx_pres LB (bv_unsigned sp) [LXW_ZD; LXW_STDERR] m m2).
    { eapply lx_pres_trans; [exact PRES1|]. eapply lx_pres_sub; [exact LXP2|]. intros a [HX Hc]. split.
      - cbn [rin_ivs fst snd]. intros [Hi|Hr]; [| apply HX; exact Hr].
        destruct Hc as [Hc|[(b & Hb & Hr)|[Hc _]]]; [lia| pose proof (HBR _ _ _ _ HP0 Hb) as (_ & _ & _ & BC & _); lia| lia].
      - destruct Hc as [Hc|[Hc|Hc]]; [left; lia| right; left; exact Hc| right; right; exact Hc]. }
    set (LB2 := (LK ++ [(cp, C, cl)]) ++ LB) in *.
    assert (ENV2' : lx_env m2 ss2 [] LB2 (Z_to_bv 64 (bv_unsigned sp + -32)) tp B lo errv2 canary) by (eapply lx_env_blocks; [exact ENV2| cbn [app]; exact HP2]).
    assert (INC : In (cp, C, cl) LB2) by (unfold LB2; apply in_or_app; left; apply in_or_app; right; left; reflexivity).
    assert (DC : D + zlength d <= C \/ C + cl <= D).
    { pose proof (heap_sep _ _ _ _ (cp, C, cl) bd HND HBD HP2 ltac:(apply in_or_app; right; left; reflexivity) INBD) as XX. cbn [blk_addr blk_size fst snd] in XX. lia. }

    unfold implM. iprefix. zstep. zstep. zstep.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss2 RP msx) end.
    eapply implM_bind.
    { eapply (TINF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F2 fc2 m2 ss2 LB2 D C cl d comprc cp dictId lo B errv2 canary);
        rewrite ?E32; unfold ZDH_MAX, ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK;
        [ exact ENV2' | exact ZST2 | eapply payload_ok_mono; [exact POK2| intros b Hb; unfold LB2; apply in_or_app; right; exact Hb] | exact SZ | exact DID2
        | exact INC | exact CARR2 | exact CCL2 | lia | exact DC | lia | exact SPM | exact FRM2 | reflexivity | reflexivity ]. }
    cbv beta. intros [] ss3 ms3 PO. unfold rtest_dict_inflate_post in PO.
    destruct PO as (k0 & k1 & k2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & k3 & k4 & k5 & k6 & F3 & fc3 & m3 & LK3 & -> & ((errv3 & ENV3) & FRM3 & LXP3 & ESO3 & EFA3) & LKL3).
    replace (ret_pc (Z_to_bv 64 0x16444)) with (Z_to_bv 64 0x16444) by (symmetry; rpc).
    rewrite E32 in LXP3. pose proof (agree_of_lx_pres _ _ _ _ _ LXP3) as AG3.
    pose proof ENV3 as (HP3 & _ & _ & _ & _ & AUX3 & _ & _ & ST3 & _ & _ & ERR3 & _ & MI3). rewrite E32 in ST3.
    assert (FRH3 : rw_cells usegs m3 (bv_unsigned sp + -8) [C8 ra]).
    { eapply rw_cells_agree; [exact AG3| exact FRH2|]. intros a Ha. cbn in Ha. apply stack_client; [lia|]. cbn [rin_ivs fst snd]. unfold LXW_STDERR, LX_STDERR_FILE. cbn [fst snd]. lia. }
    assert (FRP3 : rw_cells usegs m3 (bv_unsigned sp + -32) [CB 8 (take 8 junk)]).
    { eapply rw_cells_agree; [exact AG3| exact FRP2|]. intros a Ha. cbn in Ha. apply stack_client; [lia|]. cbn [rin_ivs fst snd]. unfold LXW_STDERR, LX_STDERR_FILE. cbn [fst snd]. lia. }
    assert (PCC3 : rw_cells usegs m3 (bv_unsigned sp + -24) [C8 (Z_to_bv 64 C); C8 (Z_to_bv 64 cl)]).
    { eapply rw_cells_agree; [exact AG3| exact PCC2|]. intros a Ha. cbn in Ha. apply stack_client; [lia|]. cbn [rin_ivs fst snd]. unfold LXW_STDERR, LX_STDERR_FILE. cbn [fst snd]. lia. }
    assert (POK3 : payload_ok m3 LB D d).
    { eapply payload_ok_agree; [exact AG3| exact POK2|]. intros a Ha. destruct (PAYR a Ha) as (P1 & P2 & (b & Hb & Hr)).
      eapply block_client; [unfold LB2; apply in_or_app; right; exact Hb| exact Hr|]. cbn [rin_ivs fst snd]. unfold LXW_STDERR, LX_STDERR_FILE. cbn [fst snd]. lia. }
    assert (ZST3 : zd_statics m3 D d dictId).
    { unfold zd_statics, ZDH_STATICS in *. eapply rw_cells_agree; [exact AG3| exact ZST2|]. intros a Ha. cbn in Ha. split.
      - cbn [rin_ivs fst snd]. unfold LXW_STDERR, LX_STDERR_FILE. cbn [fst snd]. lia.
      - right; right. unfold ralloc_static, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RCTX, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RGOT_SSP. lia. }
    assert (PRES3 : lx_pres LB (bv_unsigned sp) [LXW_ZD; LXW_STDERR] m m3).
    { eapply lx_pres_trans; [exact PRES2|]. eapply lx_pres_sub; [exact LXP3|]. intros a [HX Hc]. split.
      - cbn [rin_ivs fst snd]. intros [Hi|[]]. apply HX. cbn [rin_ivs fst snd]. right; left. exact Hi.
      - destruct Hc as [Hc|[(b & Hb & Hr)|Hc]]; [left; lia| right; left; exists b; split; [unfold LB2; apply in_or_app; right; exact Hb| exact Hr]| right; right; exact Hc]. }

    assert (HP3' : RHEAP ss3 ((cp, C, cl) :: LK3 ++ LK ++ LB) m3).
    { eapply RHEAP_perm; [exact HP3|]. unfold LB2. rewrite <- !app_assoc. cbn [app].
      rewrite !app_assoc. apply Permutation_sym. apply Permutation_middle. }
    unfold implM. iprefix. zstep. zstep.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm ss3 RP msx) end.
    eapply implM_bind.
    { eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F3 fc3 m3 ss3 _ cp C cl lo B errv3);
        rewrite ?E32; unfold RFREE_STACK;
        [ exact HP3' | left; reflexivity | exact AUX3 | lia | exact ST3 | exact LOC | lia | exact ERR3 | exact MI3 | exact TP | reflexivity ]. }
    cbv beta. intros [] ss4 ms4 PO.
    destruct PO as (n0 & n1 & n2 & i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & n3 & n4 & n5 & n6 & m4 & -> & MI4 & ST4 & ERR4 & AUX4 & HPR4 & EFA4 & ESO4 & HP4).
    replace (ret_pc (Z_to_bv 64 0x1644c)) with (Z_to_bv 64 0x1644c) by (symmetry; rpc).
    rewrite (lb_remove_head cp C cl _ (HND _ _ _ HP3')) in HPR4, HP4. rewrite E32 in HPR4.
    pose proof (agree_of_heap_pres _ _ _ _ HPR4) as AG4.
    rewrite E32 in ST4.
    assert (HP3'' : RHEAP ss3 (((cp, C, cl) :: LK3 ++ LK) ++ LB) m3) by (rewrite app_assoc in HP3'; exact HP3').
    assert (ENV4 : lx_env m4 ss4 (LK3 ++ LK) LB (Z_to_bv 64 (bv_unsigned sp + -32)) tp B lo errv3 canary).
    { eapply (lx_env_heap m3 m4 ss3 ss4); rewrite ?E32; [eapply lx_env_blocks; [exact ENV3| exact HP3'']| | rewrite app_assoc in HP4; exact HP4| exact MI4| exact ST4| exact ERR4| exact AUX4].
      eapply rheap_pres_weaken; [exact HPR4| lia|]. intros b Hb. apply in_or_app. right. apply in_or_app. right. exact Hb. }
    assert (SUBLB : forall b, In b LB -> In b (LK3 ++ LK ++ LB)) by (intros b Hb; apply in_or_app; right; apply in_or_app; right; exact Hb).
    apply implM_ret.
    assert (FRL4 : rw_cells usegs m4 (bv_unsigned sp + -32) ([CB 8 (take 8 junk)] ++ [C8 (Z_to_bv 64 C); C8 (Z_to_bv 64 cl)])).
    { apply (proj2 (rw_cells_app usegs _ _ _ _)). cbn [cells_size csize Nat.add]. replace (bv_unsigned sp + -32 + Z.of_nat 8) with (bv_unsigned sp + -24) by lia.
      split; [eapply rw_cells_agree; [exact AG4| exact FRP3|]| eapply rw_cells_agree; [exact AG4| exact PCC3|]]; intros a Ha; cbn in Ha; left; lia. }
    eapply fz_exit with (m0 := m) (s0 := s) (LK := LK3 ++ LK) (scs := [CB 8 (take 8 junk)] ++ [C8 (Z_to_bv 64 C); C8 (Z_to_bv 64 cl)]);
      [ exact ENV4
      | exact FRL4
      | reflexivity
      | eapply rw_cells_agree; [exact AG4| exact FRH3|]; intros a Ha; cbn in Ha; left; lia
      | eapply lx_pres_trans; [exact PRES3|]; eapply lx_pres_weaken; [apply (lx_pres_of_heap_pres _ _ [LXW_ZD; LXW_STDERR]); exact HPR4| lia| exact SUBLB| auto]
      | rewrite ESO4, ESO3; exact ESO2 | rewrite EFA4, EFA3; exact EFA2 | exact FRM3
      | rewrite length_app; clear - LKL LKL3; unfold block in *; lia
      | eapply payload_ok_agree; [exact AG4| exact POK3|]; intros a Ha; destruct (PAYR a Ha) as (P1 & P2 & (b & Hb & Hr)); right; right; exists b; split; [apply SUBLB; exact Hb| exact Hr]
      | exact SPB | exact LOSP0 ].
  Qed.
End FZ.

End WithCeiling0.
