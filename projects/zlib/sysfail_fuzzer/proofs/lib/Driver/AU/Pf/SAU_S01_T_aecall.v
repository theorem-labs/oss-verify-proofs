(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_aefF A_aefXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T5z_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma bytes_at_skipnAE : forall m A bs k, bytes_at psegsAUS m A bs -> (k <= length bs)%nat ->
  bytes_at psegsAUS m (A + Z.of_nat k) (skipn k bs).
Proof.
  intros m A bs k H Hk. rewrite <- (firstn_skipn k bs) in H. apply (proj1 (bytes_at_app psegsAUS m A _ _)) in H.
  destruct H as [_ H]. rewrite length_firstn, Nat.min_l in H by exact Hk. exact H.
Qed.
Lemma bytes_at_firstnAE : forall m A bs n, bytes_at psegsAUS m A bs -> bytes_at psegsAUS m A (firstn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app psegsAUS m A _ _)) in H.
  destruct H as [H _]. exact H.
Qed.
Lemma sched_ext_firstn_skipnAE : forall cfg : list Z, (2 <= length cfg)%nat ->
  sched_ext cfg = firstn 4096 (skipn 2 cfg).
Proof.
  intros cfg H. destruct cfg as [|a [|b e]]; cbn in H; try lia. unfold sched_ext. rewrite ltakeN_firstn. reflexivity.
Qed.
Lemma sched_ext_shortAE : forall cfg : list Z, (length cfg <= 2)%nat -> sched_ext cfg = [].
Proof. intros cfg H. destruct cfg as [|a [|b [|c e]]]; cbn in H; try lia; try reflexivity. Qed.
Lemma firstn_min_lenAE : forall {A} (n : nat) (l : list A), firstn n l = firstn (Nat.min n (length l)) l.
Proof.
  intros A n l. destruct (Nat.le_gt_cases n (length l)) as [LE|GT].
  - rewrite Nat.min_l by exact LE. reflexivity.
  - rewrite Nat.min_r by lia. rewrite firstn_all, firstn_all2 by lia; reflexivity.
Qed.

 
Definition ae_wrSAU (SP : Z) : list (Z * Z) :=
  [(SP - AEF_EXT_STK, SP); (shadow_of (SP - AEF_EXT_STK), shadow_of SP);
   (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)].

 
Definition ae_postSAU (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (SP lo : Z) (config : list Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
    ms' = MS (mkR (Z_to_bv 64 SAU_T_AE_RA) (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (Z_to_bv 64 SAU_T_AE_RA) fc None m' (seg_rom psegsAUS)
    /\ munch (ae_wrSAU SP) m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'
    /\ stk psegsAUS m' lo SP /\ stk_shz0 psegsAUS m' SP AEF_EXT_STK
    /\ rw_cells psegsAUS m' (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))]
    /\ (exists rest : list byte, length rest = (4096 - length (sched_ext config))%nat
          /\ rw_cells psegsAUS m' PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]).

Section TrAE.
Context {rc : runConstT}.

Lemma SAU_tr_AEspec : forall (RNG : ExecF.footprint)
    (gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (SP lo cfgA Lc : Z) (config : list Z)
    (el : word) (ext : list byte),
  0 <= Lc -> length config = Z.to_nat Lc -> length ext = 4096%nat -> 0 <= SP <= 2^47 ->
  stk psegsAUS m lo SP -> lo <= SP - AEF_EXT_STK -> AddrAUS.img_hi <= lo ->
  rw_cells psegsAUS m (PAEF_BLOCK + 16) [C8 el] -> rw_cells psegsAUS m PAEF_EXT [CB 4096 ext] ->
  mem_inv psegsAUS m -> stk_shz0 psegsAUS m SP AEF_EXT_STK ->
  shadow_of SP + 1 <= SP - AEF_EXT_STK ->
  ExecF.rng RNG lo (SP - lo) -> ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  bytes_at psegsAUS m cfgA (map (Z_to_bv 8) config) ->
  (3 <= Lc ->
     HIGHMEM_LO <= lo /\ SP mod 16 = 0 /\ AddrAUS.img_hi <= cfgA + 2 /\ cfgA + 2 + Z.min (Lc - 2) 4096 <= lo
     /\ (cfgA + 2 + Z.min (Lc - 2) 4096 <= shadow_of (SP - AEF_EXT_STK) \/ shadow_of SP + 1 <= cfgA + 2)
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m
     /\ shz psegsAUS m (cfgA + 2) (Z.min (Lc - 2) 4096)
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (cfgA + 2) (Z.min (Lc - 2) 4096)
     /\ shz psegsAUS m PAEF_EXT (Z.min (Lc - 2) 4096)
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m PAEF_EXT (Z.min (Lc - 2) 4096)
     /\ cfgA + Lc < 2^64
     /\ ExecF.rng RNG (cfgA + 2) (Z.min (Lc - 2) 4096)
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG (cfgA + 2) (Z.min (Lc - 2) 4096)
     /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG PAEF_EXT (Z.min (Lc - 2) 4096)) ->
  ExecF.evtF psegsAUS RNG (ae_postSAU gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc SP lo config m)
    (MS (mkR (Z_to_bv 64 SAU_T_AE_RA) (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1
             (Z_to_bv 64 (if Lc <? 3 then 0 else cfgA + 2)) (Z_to_bv 64 (if Lc <? 3 then 0 else Lc - 2))
             a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        FR (Z_to_bv 64 SAU_AE) fc None m (seg_rom psegsAUS)).
Proof.
  intros until ext. intros L0 CLEN LEXT SPR ST LO LIMG EL EXT MI SZS SHS RSTK RIMG CFGB GEN.
  assert (US : bv_unsigned (Z_to_bv 64 SP) = SP)
    by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit; lia).
  change (Z_to_bv 64 SAU_AE) with (Z_to_bv 64 paef_extend_entry).
  destruct (Z.ltb_spec Lc 3) as [LT3|GE3].
  - eapply ExecF.evtF_mono.
    + eapply (A_aef_extend_null_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m lo el ext);
        rewrite ?US;
        [exact ST| exact LO| exact LIMG| exact EL| exact EXT| exact MI| exact SZS| exact SHS| reflexivity
        | reflexivity| exact RSTK| exact RIMG].
    + intros ms5 PO. unfold A_aef_extend_post in PO. rewrite ?US in PO.
      destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m5
                      & -> & MU5 & WM5 & MI5 & ST5 & SZ5 & LC5 & EX5).
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even SAU_T_AE_RA);
        [| unfold SAU_T_AE_RA; lia| reflexivity].
      exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m5.
      split; [reflexivity|]. split; [exact MU5|]. split; [exact WM5|]. split; [exact MI5|]. split; [exact ST5|].
      split; [exact SZ5|].
      rewrite (sched_ext_shortAE config) by lia.
      cbn [zlength length map app Z.of_nat]. split; [exact LC5|].
      exists ext. split; [rewrite LEXT; reflexivity| exact EX5].
  - destruct (GEN GE3) as (HM & S16 & PI & PLO & PSH & RTC & RTI & SZP & AWP & SZX & AWX & P64 & RP & WSP & WSX).
    assert (SRC : bytes_at psegsAUS m (cfgA + 2)
                    (firstn (Z.to_nat (Z.min (Lc - 2) 4096)) (map (Z_to_bv 8) (skipn 2 config)))).
    { apply bytes_at_firstnAE. rewrite <- skipn_map. replace (cfgA + 2) with (cfgA + Z.of_nat 2) by lia.
      apply bytes_at_skipnAE; [exact CFGB| rewrite length_map, CLEN; lia]. }
    eapply ExecF.evtF_mono.
    + eapply (A_aef_extend_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m lo el ext _
                (cfgA + 2) (Lc - 2)); rewrite ?US.
      1: exact ST.
      1: exact LO.
      1: exact HM.
      1: lia.
      1: exact S16.
      1: exact EL.
      1: exact EXT.
      1: exact SRC.
      1: rewrite length_firstn, length_map, length_skipn, CLEN; clear - GE3; lia.
      1: exact PI.
      1: exact PLO.
      1: exact PSH.
      1: exact MI.
      1: exact RTC.
      1: exact RTI.
      1: exact SZS.
      1: exact SZP.
      1: exact AWP.
      1: exact SZX.
      1: exact AWX.
      1: reflexivity.
      1: reflexivity.
      1: lia.
      1: lia.
      1: exact RIMG.
      1: exact RSTK.
      1: exact RP.
      1: exact WSP.
      1: exact WSX.
    + intros ms5 PO. unfold A_aef_extend_post in PO. rewrite ?US in PO.
      destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m5
                      & -> & MU5 & WM5 & MI5 & ST5 & SZ5 & LC5 & EX5).
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even SAU_T_AE_RA);
        [| unfold SAU_T_AE_RA; lia| reflexivity].
      exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m5.
      split; [reflexivity|]. split; [exact MU5|]. split; [exact WM5|]. split; [exact MI5|]. split; [exact ST5|].
      split; [exact SZ5|].
      assert (ES : sched_ext config = firstn 4096 (skipn 2 config))
        by (apply sched_ext_firstn_skipnAE; lia).
      assert (ELN : zlength (sched_ext config) = Z.min (Lc - 2) 4096)
        by (rewrite ES; unfold zlength; rewrite length_firstn, length_skipn, CLEN; clear - GE3; lia).
      rewrite ELN. split; [exact LC5|].
      exists (skipn (Z.to_nat (Z.min (Lc - 2) 4096)) ext).
      split; [rewrite length_skipn, LEXT; f_equal; clear - ELN GE3; unfold zlength in ELN; lia|].
      rewrite ES.
      replace (map (Z_to_bv 8) (firstn 4096 (skipn 2 config)))
        with (firstn (Z.to_nat (Z.min (Lc - 2) 4096)) (map (Z_to_bv 8) (skipn 2 config))); [exact EX5|].
      rewrite <- firstn_map. rewrite (firstn_min_lenAE 4096%nat).
      f_equal. rewrite length_map, length_skipn, CLEN.
      change 4096%nat with (Z.to_nat 4096). clear - GE3. lia.
Qed.
End TrAE.
