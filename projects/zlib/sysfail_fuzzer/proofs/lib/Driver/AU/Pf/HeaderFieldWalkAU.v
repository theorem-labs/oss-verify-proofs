(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderReadWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require HeaderAllocWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A18_walk SA_A18_wkitz SA_A18_wkit.
Definition capacity := SA_A18_wkit.max18A.
Ltac shadow_offset x c base eqbase :=
  let k := eval vm_compute in (c/8) in let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x+c) 3) with (Z.shiftr x 3+k) by (rewrite <- (SA_A18_wkitz.shr3_off18 x k r) by lia; reflexivity);
  replace (Z.shiftr x 3+k+SHB) with (base+k) by (unfold id in eqbase;lia).
Ltac unpoisoned :=
 let B0 := fresh "branch" in first [brF_f B0;try clear B0
       |lazymatch goal with |- evtF ?s ?r ?q (MS ?x ?fr (if ?c then ?off else ?pc) ?fc ?exc ?m ?rom) =>
           change (evtF s r q (MS x fr pc fc exc m rom)) end|idtac].
Ltac mask :=
 repeat match goal with |- context [Z.land ((Z.b2z (?p <? 1) + -1) mod ?M) ?v] =>
   rewrite (SA_A18_walk.mask18A M p v eq_refl) by lia end.
Section Write.
Context {rc:runConstT}.
  Lemma guarded_stores : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 hb pe pn pc em nm cm : Z)
      (j24 j36 j40 j48 j56 j64 w72 : word) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x15 x16 x17 x18 x19 x20 x23 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 ->
    0 <= hb -> hb + 80 <= 2^64 -> hb mod 8 = 0 -> mem_inv psegsAUS m ->
    0 <= pe < 2^64 -> 0 <= pn < 2^64 -> 0 <= pc < 2^64 -> 0 <= em < 2^31 -> 0 <= nm < 2^31 -> 0 <= cm < 2^31 ->
    shz0 psegsAUS m hb 80 -> 0 <= shadow_of hb -> shadow_of hb + 10 <= 2^64 ->
    (shadow_of hb + 10 <= hb \/ hb + 80 <= shadow_of hb) ->
    (shadow_of hb + 10 <= S1 \/ S1 + 120 <= shadow_of hb) ->
    (hb + 80 <= S1 \/ S1 + 120 <= hb) ->
    rw_cells psegsAUS m (hb + 24) [C8 j24] -> rw_cells psegsAUS m (hb + 36) [C4 j36] -> rw_cells psegsAUS m (hb + 40) [C8 j40] ->
    rw_cells psegsAUS m (hb + 48) [C4 j48] -> rw_cells psegsAUS m (hb + 56) [C8 j56] -> rw_cells psegsAUS m (hb + 64) [C4 j64] ->
    rw_cells psegsAUS m (S1 + 72) [C8 w72] -> rw_cells psegsAUS m (S1 + 80) [C8 (wz pn)] ->
    rng RNG hb 80 -> rng RNG (shadow_of hb) 10 -> rng RNG (S1 + 72) 16 ->
    (forall m', munch [(hb + 24, hb + 32); (hb + 36, hb + 40); (hb + 40, hb + 48); (hb + 48, hb + 52);
                       (hb + 56, hb + 64); (hb + 64, hb + 68); (S1 + 72, S1 + 80)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (hb + 24) [C8 (wz pe)] -> rw_cells psegsAUS m' (hb + 36) [C4 (wz (capacity pe em))] ->
       rw_cells psegsAUS m' (hb + 40) [C8 (wz pn)] -> rw_cells psegsAUS m' (hb + 48) [C4 (wz (capacity pn nm))] ->
       rw_cells psegsAUS m' (hb + 56) [C8 (wz pc)] -> rw_cells psegsAUS m' (hb + 64) [C4 (wz (capacity pc cm))] ->
       rw_cells psegsAUS m' (S1 + 72) [C8 (wz pe)] -> rw_cells psegsAUS m' (S1 + 80) [C8 (wz pn)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz HeaderReadWalkAU.header_ret) x2 x3 x4 x5 x6 x7 x8 (wz S1) x23 (wz hb) x12 (wz pn) (wz pc) x15 x16 x17
                                 x18 x19 x20 (wz cm) (wz hb) (wz pc) (wz (capacity pe em)) (wz (capacity pc cm))
                                 (wz SHB) (wz (capacity pn nm)) x28 x29 x30 x31)
                            FR (wz AddrAUS.f_inflateGetHeader) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 (wz pc) x15 x16 x17
                              x18 x19 x20 (wz cm) (wz hb) x23 (wz em) (wz pe) (wz SHB) (wz nm) x28 x29 x30 x31)
                         FR (wz HeaderAllocWalkAU.fields) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31.
    intros S0 SB S8 H0 HB H8 MI PER PNR PCR EMR NMR CMR SZ HS0 HS1 D1 D2 D3 C24 C36 C40 C48 C56 C64 CS72 CS80 RH RHS RS K.
    unfold HeaderAllocWalkAU.fields, HeaderReadWalkAU.header_ret in *.
    pose proof (munch_refl [(hb + 24, hb + 32); (hb + 36, hb + 40); (hb + 40, hb + 48); (hb + 48, hb + 52);
                            (hb + 56, hb + 64); (hb + 64, hb + 68); (S1 + 72, S1 + 80)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    assert (N10: nshz hb 80=10%nat) by exact (SA_A18_walk.nshz80_18 hb H0 H8).
    unfold shz0 in SZ. rewrite N10 in SZ. unfold shadow_of in *.
    assert (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 10)) = 10) by (rewrite repeat_length; reflexivity).
    set (SV := Z.shiftr hb 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr hb 3 + SHB)) by reflexivity. clearbody SV.
    assert (aligned:Z.land hb 7=0) by (change (Z.land hb (Z.ones 3)=0);rewrite Z.land_ones by lia;exact H8).
    zstep. rewrite ?aligned. zstep. unpoisoned.
    do 3 zstep.
    shadow_offset hb 24 SV ESV. shz_rd SZ 3.
    do 3 zstep. unpoisoned.
    do 4 zstep.
    shadow_offset hb 36 SV ESV. shz_rd SZ 4.
    do 2 zstep. unpoisoned.
    do 4 zstep. mask.
    do 4 zstep.
    shadow_offset hb 40 SV ESV. shz_rd SZ 5.
    do 2 zstep. unpoisoned.
    do 4 zstep.
    shadow_offset hb 48 SV ESV. shz_rd SZ 6.
    do 2 zstep. unpoisoned.
    do 4 zstep. mask.
    do 4 zstep.
    shadow_offset hb 56 SV ESV. shz_rd SZ 7.
    do 2 zstep. unpoisoned.
    do 5 zstep.
    shadow_offset hb 64 SV ESV. shz_rd SZ 8.
    do 2 zstep. unpoisoned.
    do 3 zstep. mask.
    do 6 zstep.
    assert (cast:forall p n, 0<=n<2^31 ->
        bv_swrap 32 (SA_A18_wkit.max18A p n mod 18446744073709551616+0) = capacity p n).
    { intros p n range. pose proof (SA_A18_wkit.max18A_range p n range) as wn.
      rewrite Z.mod_small by lia. now apply SA_A18_walk.swrap32_18. }
    rewrite !(cast pe em EMR),!(cast pn nm NMR),!(cast pc cm CMR) in *.
    eapply K; eassumption.
  Qed.
End Write.
