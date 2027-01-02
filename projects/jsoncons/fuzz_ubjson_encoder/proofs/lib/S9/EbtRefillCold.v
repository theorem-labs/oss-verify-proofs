(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.CatExec S8.CatSim S8.SeqExec S8.StepTac S8.StoreOk S8.Hoare S8.WalkTac S8.MmapSim S8.As0StepLib.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import As0Tables.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.ArtMem S8.ArtRegs S8.ArtAtomics S8.ArtTac S9.EbtAllocG S9.EbtRefill1 S9.EbtRefill2 S9.EbtRefill3 S9.EbtInitCache.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import Eb0_code_r41498_42984.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Require OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.L5FastLia. Require OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.L5FastLiaT. Local Ltac lia := L5FastLiaT.plia2.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation ASEGS := AsanUbsan.M.loaded_segments.
#[local] Abbreviation cellA := (cell AsanUbsan.M.loaded_segments).
#[local] Abbreviation wrA := (wr AsanUbsan.M.loaded_segments).
#[local] Abbreviation wokA := (wok AsanUbsan.M.loaded_segments).
#[local] Notation "'U' r" := (bv_unsigned r) (at level 10, r at level 9).
Set Printing Depth 1000080. Set Printing Width 10000.
Ltac showst := lazymatch goal with |- msteps _ (mkst ?R ?P ?MM _) _ => idtac "REGS" R; idtac "PC" P; idtac "MEM" MM | |- ?G => idtac "GOAL" G end; fail "SHOWST".

Definition art_refill_cold_rA (regs : bvmap 5 word) (sp ca c ia n : Z) : bvmap 5 word :=
  (regupd (regupd (regupd (regupd (regupd (regupd (regupd (regupd (regupd regs 1 (0x584dc : bv 64)%bv) 2 (Z_to_bv 64 (sp - 32))) 8 (Z_to_bv 64 (ca + 80 * c))) 9 (Z_to_bv 64 n)) 10 (Z_to_bv 64 ia)) 11 (Z_to_bv 64 (ca + 2560))) 12 (Z_to_bv 64 c)) 13 (Z_to_bv 64 (ca + 80 * c + 16))) 14 (Z_to_bv 64 n)).
Definition art_refill_cold_mem (M : word -> option byte) (sp : Z) (raw : word) (regs : bvmap 5 word) (ca c ia r nf na : Z) (ws : list Z) : word -> option byte :=
  let n := Z.of_nat (length ws) in
  let M3 := Wn 8 (Wn 8 (Wn 8 M (sp - 8) (bv_unsigned raw)) (sp - 16) (bv_unsigned (getr regs 8))) (sp - 24) (bv_unsigned (getr regs 9)) in
  Wn 4 (art_gfa_mem (art_ic_mem M3 ca 31) (sp - 32) (0x584dc : bv 64)%bv (art_refill_cold_rA regs sp ca c ia n) r (ca + 80 * c + 16) nf na ws) (ca + 80 * c) n.

Section FPX. Context {fx : PropExec.FPState}.

#[using="Type"] Lemma art_refill_a_cold : forall regs (M rom : word -> option byte) (raw : word) (sp ca c ia : Z),
  getr regs 1 = raw -> getr regs 2 = Z_to_bv 64 sp -> getr regs 10 = Z_to_bv 64 ca -> getr regs 11 = Z_to_bv 64 (ca + 80 * c) -> getr regs 12 = Z_to_bv 64 ia -> getr regs 13 = Z_to_bv 64 c ->
  32 <= sp -> sp < 2 ^ 64 -> 0x69c000 + 32 <= sp -> 4096 <= ca -> ca + 4096 < 2 ^ 64 -> 1 <= c <= 31 -> 0 <= ia < 2 ^ 64 ->
  apart (sp - 32) 32 ca 4096 ->
  wrA M (sp - 32) 32 -> wrA M ca 2592 -> cellA M (ca + 80 * c + 4) 4 0 ->
  exists rA,
    msteps ASEGS (mkst regs (0x5849c : word) M rom)
      (mkst rA (0x5859c : word) (art_ic_mem (Wn 8 (Wn 8 (Wn 8 M (sp - 8) (U raw)) (sp - 16) (U (getr regs 8))) (sp - 24) (U (getr regs 9))) ca 31) rom)
    /\ getr rA 1 = (0x584dc : bv 64)%bv /\ getr rA 2 = Z_to_bv 64 (sp - 32) /\ getr rA 8 = Z_to_bv 64 (ca + 80 * c) /\ getr rA 9 = Z_to_bv 64 (art_ic_mc c / 2)
    /\ getr rA 10 = Z_to_bv 64 ia /\ getr rA 11 = Z_to_bv 64 (ca + 2560) /\ getr rA 12 = Z_to_bv 64 c /\ getr rA 13 = Z_to_bv 64 (ca + 80 * c + 16) /\ getr rA 14 = Z_to_bv 64 (art_ic_mc c / 2)
    /\ (forall r : reg, In r [3; 4; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> getr rA r = getr regs r).
Proof.
  intros regs M rom raw sp ca c ia H1 H2 H10 H11 H12 H13 Hsp Hsp' IMG Hca Hca' Hc Hia A W Wca Cmc.
  pose proof (art_ic_mc_range c Hc) as Hmc.

  assert (RUN1 : exists r1 M1, msteps ASEGS (mkst regs (0x5849c : word) M rom) (mkst r1 (0x58540 : word) M1 rom)
            /\ M1 = Wn 8 (Wn 8 (Wn 8 M (sp - 8) (U raw)) (sp - 16) (U (getr regs 8))) (sp - 24) (U (getr regs 9))
            /\ getr r1 11 = Z_to_bv 64 (ca + 88) /\ getr r1 13 = Z_to_bv 64 32 /\ getr r1 15 = Z_to_bv 64 18446744073709551601
            /\ getr r1 16 = Z_to_bv 64 15 /\ getr r1 17 = Z_to_bv 64 1024 /\ getr r1 5 = Z_to_bv 64 16 /\ getr r1 6 = Z_to_bv 64 17 /\ getr r1 7 = Z_to_bv 64 512
            /\ getr r1 2 = Z_to_bv 64 (sp - 32) /\ getr r1 8 = Z_to_bv 64 (ca + 80 * c) /\ getr r1 10 = Z_to_bv 64 ca /\ getr r1 12 = Z_to_bv 64 ia /\ getr r1 14 = Z_to_bv 64 c
            /\ (forall r : reg, In r [3; 4; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> getr r1 r = getr regs r)).
  { eexists. eexists. split.
    - zstep F_5844c D_5844c.
      zsd F_58450 D_58450 (sp - 8) (U raw) ltac:(rewok W). zsd F_58454 D_58454 (sp - 16) (U (getr regs 8)) ltac:(rewok W). zsd F_58458 D_58458 (sp - 24) (U (getr regs 9)) ltac:(rewok W).
      zstep F_5845c D_5845c. zstep F_58460 D_58460.
      match goal with |- msteps _ (mkst _ _ ?X _) _ => assert (Cmc' : cellA X (ca + 80 * c + 4) 4 0) by (unfold apart in A; zcell) end.
      zlw F_58464 D_58464 (ca + 80 * c + 4) Cmc'.
      zbtk F_58468 D_58468.
      zstep F_584a8 D_584a8. zstep F_584ac D_584ac. zstep F_584b0 D_584b0. zstep F_584b4 D_584b4. zstep F_584b8 D_584b8. zstep F_584bc D_584bc.
      zstep F_584c0 D_584c0. zstep F_584c4 D_584c4.
      stepn F_584c8 D_584c8.
      first [apply mst_refl | apply art_msteps_of_eq; apply art_mkst_eq; [reflexivity | zval | reflexivity]].
    - split; [reflexivity|]. repeat (split; [kept_solve|]).
      intros r Hr. cbn [In] in Hr. repeat match type of Hr with _ \/ _ => destruct Hr as [<-|Hr] | False => destruct Hr end; kept_solve. }
  destruct RUN1 as (r1 & M1 & RUN1 & EM1 & A11 & A13 & A15 & A16 & A17 & A5 & A6 & A7 & B2 & B8 & B10 & B12 & B14 & K1).
  assert (W1 : wrA M1 ca 2592). { rewrite EM1. do 3 apply wr_Wn. exact Wca. }
  destruct (art_ic_loop r1 M1 rom ca A11 A13 A15 A16 A17 A5 A6 A7 Hca Hca' W1) as (r2 & RUN2 & K2).
  #[local] Ltac ick := unfold art_ic_kept; repeat split; intros E; discriminate E.
  assert (C2 : cellA (art_ic_mem M1 ca 31) (ca + 80 * c + 4) 4 (art_ic_mc c)). { apply cell_ic_mc; [lia|lia|lia|cbn; lia]. }
  assert (P2 : getr r2 2 = Z_to_bv 64 (sp - 32)) by (rewrite (K2 2%bv) by ick; exact B2).
  assert (P8 : getr r2 8 = Z_to_bv 64 (ca + 80 * c)) by (rewrite (K2 8%bv) by ick; exact B8).
  assert (P10 : getr r2 10 = Z_to_bv 64 ca) by (rewrite (K2 10%bv) by ick; exact B10).
  assert (P12 : getr r2 12 = Z_to_bv 64 ia) by (rewrite (K2 12%bv) by ick; exact B12).
  assert (P14 : getr r2 14 = Z_to_bv 64 c) by (rewrite (K2 14%bv) by ick; exact B14).
  assert (RUN3 : exists rA, msteps ASEGS (mkst r2 (0x58594 : word) (art_ic_mem M1 ca 31) rom) (mkst rA (0x5859c : word) (art_ic_mem M1 ca 31) rom)
    /\ getr rA 1 = (0x584dc : bv 64)%bv /\ getr rA 2 = Z_to_bv 64 (sp - 32) /\ getr rA 8 = Z_to_bv 64 (ca + 80 * c) /\ getr rA 9 = Z_to_bv 64 (art_ic_mc c / 2)
    /\ getr rA 10 = Z_to_bv 64 ia /\ getr rA 11 = Z_to_bv 64 (ca + 2560) /\ getr rA 12 = Z_to_bv 64 c /\ getr rA 13 = Z_to_bv 64 (ca + 80 * c + 16) /\ getr rA 14 = Z_to_bv 64 (art_ic_mc c / 2)
    /\ (forall r : reg, In r [3; 4; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> getr rA r = getr r2 r)).
  { eexists. split.
    - zlw F_58544 D_58544 (ca + 80 * c + 4) C2.
      stepn F_58548 D_58548.
      stepn F_5846c D_5846c. rwH. rewrite art_srliw_small by lia. change (2 ^ 1) with 2.
      zstep F_58470 D_58470. zstep F_58474 D_58474. zstep F_58478 D_58478. zstep F_5847c D_5847c. zstep F_58480 D_58480. zstep F_58484 D_58484.
      stepn F_58488 D_58488.
      first [apply mst_refl | apply art_msteps_of_eq; apply art_mkst_eq; [reflexivity | zval | reflexivity]].
    - split; [gres; rwH; zval|]. repeat (split; [kept_solve|]).
      intros r Hr. cbn [In] in Hr. repeat match type of Hr with _ \/ _ => destruct Hr as [<-|Hr] | False => destruct Hr end; kept_solve. }
  destruct RUN3 as (rA & RUN3 & Q1 & Q2 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & K3).
  exists rA. split.
  { eapply msteps_trans; [exact RUN1|]. eapply msteps_trans; [exact RUN2|]. rewrite <- EM1. exact RUN3. }
  repeat (split; [assumption|]).
  intros r Hr. rewrite (K3 r Hr). pose proof Hr as Hr'. cbn [In] in Hr.
  repeat match type of Hr with _ \/ _ => destruct Hr as [<-|Hr] | False => destruct Hr end; (rewrite K2 by ick; apply K1; cbn; tauto).
Qed.

#[using="Type"] Lemma art_gfa_frame_ext : forall M sp raw (r1 r2 : bvmap 5 word),
  (forall r : reg, In r [8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> getr r1 r = getr r2 r) ->
  art_gfa_frame M sp raw r1 = art_gfa_frame M sp raw r2.
Proof.
  intros M sp raw r1 r2 H. unfold art_gfa_frame.
  rewrite (H 8%bv), (H 9%bv), (H 18%bv), (H 19%bv), (H 20%bv), (H 21%bv), (H 22%bv), (H 23%bv), (H 24%bv), (H 25%bv), (H 26%bv), (H 27%bv) by (cbn; tauto).
  reflexivity.
Qed.
#[using="Type"] Lemma art_gfa_mem_ext : forall M sp raw (r1 r2 : bvmap 5 word) r chp nf na ws,
  (forall x : reg, In x [8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> getr r1 x = getr r2 x) ->
  art_gfa_mem M sp raw r1 r chp nf na ws = art_gfa_mem M sp raw r2 r chp nf na ws.
Proof. intros. unfold art_gfa_mem. rewrite (art_gfa_frame_ext M sp raw r1 r2) by assumption. reflexivity. Qed.

End FPX.
