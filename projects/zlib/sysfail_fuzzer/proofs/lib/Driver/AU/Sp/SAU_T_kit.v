(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_cstrWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma stk_cbSAU : forall (m : word -> option byte) lo hi a (k : nat),
  stk psegsAUS m lo hi -> lo <= a -> a + Z.of_nat k <= hi ->
  exists bs : list byte, rw_cells psegsAUS m a [CB k bs].
Proof.
  intros m lo hi a k ST L H.
  destruct (stk_split psegsAUS m lo (a + Z.of_nat k) hi ST ltac:(lia)) as [S1 _].
  destruct (stk_carve psegsAUS m lo (a + Z.of_nat k) k S1 ltac:(lia)) as [_ [junk C]].
  replace (a + Z.of_nat k - Z.of_nat k) with a in C by lia.
  exists junk. exact C.
Qed.

 
Lemma stk_wordSAU : forall (m : word -> option byte) lo hi a,
  stk psegsAUS m lo hi -> lo <= a -> a + 8 <= hi -> exists w : word, rw_cells psegsAUS m a [C8 w].
Proof.
  intros m lo hi a ST L H.
  destruct (stk_cbSAU m lo hi a 8%nat ST L ltac:(change (Z.of_nat 8) with 8; lia)) as [junk C].
  eexists. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_cstrWA.rw_cells_CB8_C8A _ _ _ C).
Qed.

 
Lemma stk_wordsSAU : forall (n : nat) (m : word -> option byte) lo hi a,
  stk psegsAUS m lo hi -> lo <= a -> a + 8 * Z.of_nat (S n) <= hi ->
  exists ws : list word, length ws = S n /\ rw_cells psegsAUS m a (map C8 ws).
Proof.
  induction n as [|n IH]; intros m lo hi a ST L H.
  - destruct (stk_wordSAU m lo hi a ST L ltac:(lia)) as [w C].
    exists [w]. split; [reflexivity| exact C].
  - destruct (stk_wordSAU m lo hi a ST L ltac:(lia)) as [w C].
    destruct (IH m lo hi (a + 8) ST ltac:(lia) ltac:(lia)) as (ws & LW & CS).
    exists (w :: ws). split; [cbn [length]; rewrite LW; reflexivity|].
    change (map C8 (w :: ws)) with ([C8 w] ++ map C8 ws).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app. split; [exact C|].
    change (Z.of_nat (cells_size [C8 w])) with 8. exact CS.
Qed.

 
Lemma stk_wmonoSAU : forall (m m' : word -> option byte) lo hi,
  stk psegsAUS m lo hi -> AddrAUS.img_hi <= lo -> wmono psegsAUS m m' -> stk psegsAUS m' lo hi.
Proof.
  intros m m' lo hi (S0 & S1 & S2) HI WM. split; [exact S0|]. split; [exact S1|].
  intros a Ha. destruct (S2 a Ha) as (WV & _).
  pose proof (WM _ WV) as WV'. split; [exact WV'|].
  rewrite ref_wview_overlay in WV' by (rewrite wa_unsigned by lia; lia).
  rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
  destruct (m' (wa a)) as [b'|]; [eexists; reflexivity| contradiction].
Qed.
