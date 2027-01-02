(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflA_Head3a InflA_Head3b.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflGzHdA2.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

 
Definition IA_MOD31 : Z := AddrAS.a_inflate_5.    
Definition MOD31_MAGICA : Z := 595056260442243601.
Lemma ia_mod31_chk : chk_rom s6a_segs IA_MOD31 (tab64_byte (fun _ => MOD31_MAGICA)) (8 * 1) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ia_mod31_cell : forall mem, IbCtx6a.roda_clear mem -> cell s6a_segs mem IA_MOD31 8 MOD31_MAGICA.
Proof.
  intros mem HM.
  pose proof (tab_cell8 s6a_segs mem IA_MOD31 (fun _ => MOD31_MAGICA) 1 0 ia_mod31_chk) as C.
  rewrite Z.mul_0_r, Z.add_0_r in C. apply C; try (unfold IA_MOD31; lia).
  intros x Hx. apply HM. unfold IA_MOD31, IbCtx6a.RODA_LO, IbCtx6a.RODA_HI in *. cbn in *. lia.
Qed.

 
Lemma ihd_m31 : forall hold, 0 <= hold < 2 ^ 64 ->
  ((((hold * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + hold / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64 < 595056260442243601
   <-> InflA_Head3a.InflA_Head1.hx hold mod 31 = 0).
Proof.
  intros hold Hh. rewrite (InflA_Head3b.InflA_Head2.hx_exec hold ltac:(lia)).
  change (-38083600668303590433) with InflA_Head3b.InflA_Head2.INV31X. rewrite InflA_Head3b.InflA_Head2.inv31_exec.
  assert (Bx : 0 <= InflA_Head3a.InflA_Head1.hx hold < 2 ^ 64).
  { unfold InflA_Head3a.InflA_Head1.hx. pose proof (Z.mod_pos_bound hold (2 ^ 8) ltac:(lia)).
    assert (0 <= hold / 2 ^ 8 < 2 ^ 56) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]). lia. }
  pose proof (InflA_Head3b.InflA_Head2.mod31_magic _ Bx) as Mg.
  change InflRod6.MOD31_MAGIC with 595056260442243601 in Mg.
  destruct (Z.ltb_spec ((InflA_Head3a.InflA_Head1.hx hold * InflA_Head3b.InflA_Head2.INV31) mod 2 ^ 64) 595056260442243601);
    destruct (Z.eqb_spec (InflA_Head3a.InflA_Head1.hx hold mod 31) 0); try discriminate Mg; split; intros; try assumption; lia.
Qed.

Local Ltac rom_rd C := exists (Z_to_le_bytes 8 595056260442243601); split; [exact C| vm_compute; reflexivity].

Definition ihd_BH : Z := (addr! (AddrAS.f_inflate + 0x1ea4)).
Definition ihd_M : Z := (addr! (AddrAS.f_inflate + 0x2d58)).
Definition ihdBH_C : cfg := CFG [] [] [] [ihd_BH] [].
Definition ihdM_C : cfg := CFG [] [] [] [ihd_M] [].

Section Z1.
  Variables (M : word -> option byte) (R : bvmap 5 word) (wrap hold : Z).
  Hypothesis H12 : getr R 12 = zw wrap.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis Hw : 0 < wrap < 8.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Mrod : IbCtx6a.roda_clear M.
  Variable RNG : footprint.
  Hypothesis FpI : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo).    

   
  Lemma ihd_z1_w : Z.land wrap 1 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_Z1) M s6a_rom) (mkst R' (zw ihd_BH) M s6a_rom)
      /\ (forall q, reg_in q [12]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H1. assert (W1 : wrap mod 2 ^ 1 = 0) by (rewrite <- Z.land_ones by lia; exact H1). unfold ihd_Z1, ihd_BH.
    symexF s6a_segs ihdBH_C 20%nat [true] (@nil (option expr)) [(12, EVar 32%nat); (20, EVar 33%nat)]
      [(32%nat, 8); (33%nat, 2^64)] NoRegions [wrap; hold] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x1e6c))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z1W" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-Z1W" T end; fail]|].
    fr_done Hfr.
  Qed.

  Local Ltac pre :=
    pose proof (ia_mod31_cell M Mrod) as Crod; unfold IA_MOD31, MOD31_MAGICA in Crod;
    pose proof (InflA_Head3b.InflA_Head2.hx_exec hold ltac:(lia)) as Ex.

   
  Lemma ihd_z1_ok : Z.land wrap 1 <> 0 -> InflA_Head3a.InflA_Head1.hx hold mod 31 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_Z1) M s6a_rom) (mkst R' (zw ihd_M) M s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13; 14]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H1 Hd. assert (W1 : wrap mod 2 ^ 1 <> 0) by (rewrite <- Z.land_ones by lia; exact H1). pre. unfold ihd_Z1, ihd_M.
    symexF s6a_segs ihdM_C 30%nat [false; true] [RVal (ELit 595056260442243601)]
      [(12, EVar 32%nat); (20, EVar 33%nat)]
      [(32%nat, 8); (33%nat, 2^64)] NoRegions [wrap; hold] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x1e6c))) M s6a_rom) R' HR Hfr Hms.
    all: try rom_rd Crod.
    all: try (apply (proj2 (ihd_m31 hold ltac:(lia))); exact Hd).
    all: try (let X := fresh in intro X; apply (proj1 (ihd_m31 hold ltac:(lia))) in X; contradiction).
    all: try (apply Z.nlt_ge; let X := fresh in intro X; apply (proj1 (ihd_m31 hold ltac:(lia))) in X; contradiction).
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z1OK" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-Z1OK" T end; fail]|].
    fr_done Hfr.
  Qed.

   
  Lemma ihd_z1_bad : Z.land wrap 1 <> 0 -> InflA_Head3a.InflA_Head1.hx hold mod 31 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_Z1) M s6a_rom) (mkst R' (zw ihd_BH) M s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13; 14]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H1 Hd. assert (W1 : wrap mod 2 ^ 1 <> 0) by (rewrite <- Z.land_ones by lia; exact H1). pre. unfold ihd_Z1, ihd_BH.
    symexF s6a_segs ihdBH_C 30%nat [false; false] [RVal (ELit 595056260442243601)]
      [(12, EVar 32%nat); (20, EVar 33%nat)]
      [(32%nat, 8); (33%nat, 2^64)] NoRegions [wrap; hold] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAS.f_inflate + 0x1e6c))) M s6a_rom) R' HR Hfr Hms.
    all: try rom_rd Crod.
    all: try (apply (proj2 (ihd_m31 hold ltac:(lia))); exact Hd).
    all: try (let X := fresh in intro X; apply (proj1 (ihd_m31 hold ltac:(lia))) in X; contradiction).
    all: try (apply Z.nlt_ge; let X := fresh in intro X; apply (proj1 (ihd_m31 hold ltac:(lia))) in X; contradiction).
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z1BAD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-Z1BAD" T end; fail]|].
    fr_done Hfr.
  Qed.
End Z1.
End FXG.
