(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6B Require Import IbCtx6 IbA_DistS IbA_DistCopy1.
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

Definition dcM_C : cfg := CFG [] [] [] [(addr! (AddrUS.f_inflateBack + 0x1040))] [].
Definition dc614_C : cfg := CFG [] [] [] [pcb_disp] [].

 
Lemma dc_byte_more : forall (M : word -> option byte) (R : bvmap 5 word) (P dp dn n byte : Z),
  getr R 11 = zw (dp - dn) -> getr R 12 = zw n -> getr R 13 = zw P -> getr R 26 = zw P -> getr R 9 = zw 2 ->
  2 <= n < 2 ^ 31 -> 1 <= P -> P + 1 < 2 ^ 63 -> 0 <= dp < 2 ^ 31 -> 0 <= dn < 2 ^ 31 ->
  1 <= P + (dp - dn) -> P + (dp - dn) + 1 < 2 ^ 63 ->
  0 <= byte < 256 -> cell s6u_segs M (P + (dp - dn)) 1 byte ->
  (forall x : word, P <= bv_unsigned x < P + 1 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dc_L) M s6u_rom)
                (mkst R' (zw dc_L) (wbytes M (zw P) (Z_to_le_bytes 1 byte)) s6u_rom)
    /\ getr R' 12 = zw (n - 1) /\ getr R' 13 = zw (P + 1) /\ getr R' 26 = zw (P + 1) /\ getr R' 24 = zw (P + 1)
    /\ (forall q, reg_in q [12; 13; 14; 26; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R P dp dn n byte H11 H12 H13 H23 H9 Hn HP HP1 Hdp Hdn Hd Hd1 Hby Cby WP.
  unfold dc_L. symex_pc_lit.
  symex s6u_segs dcL_C 20%nat [false; false; true] [RVal (EVar 36%nat)]
    [(11, ESub (EVar 32%nat) (EVar 33%nat)); (12, EVar 34%nat); (13, EVar 35%nat); (26, EVar 35%nat); (9, ELit 2)]
    [(32%nat, 2^31); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 256)]
    NoRegions [dp; dn; n; P; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrUS.f_inflateBack + 0x10fc))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DBM" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; f_equal; rewrite szwrap32_small by lia; lia|].
  split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (24%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma dc_byte_last : forall (M : word -> option byte) (R : bvmap 5 word) (P dp dn byte : Z),
  getr R 11 = zw (dp - dn) -> getr R 12 = zw 1 -> getr R 13 = zw P -> getr R 26 = zw P -> getr R 9 = zw 2 ->
  1 <= P -> P + 1 < 2 ^ 63 -> 0 <= dp < 2 ^ 31 -> 0 <= dn < 2 ^ 31 ->
  1 <= P + (dp - dn) -> P + (dp - dn) + 1 < 2 ^ 63 ->
  0 <= byte < 256 -> cell s6u_segs M (P + (dp - dn)) 1 byte ->
  (forall x : word, P <= bv_unsigned x < P + 1 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw dc_L) M s6u_rom)
                (mkst R' (zw dc_E) (wbytes M (zw P) (Z_to_le_bytes 1 byte)) s6u_rom)
    /\ getr R' 12 = zw 0 /\ getr R' 13 = zw (P + 1) /\ getr R' 26 = zw (P + 1) /\ getr R' 24 = zw (P + 1)
    /\ (forall q, reg_in q [12; 13; 14; 26; 24]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R P dp dn byte H11 H12 H13 H23 H9 HP HP1 Hdp Hdn Hd Hd1 Hby Cby WP.
  unfold dc_L, dc_E. symex_pc_lit.
  symex s6u_segs dcE_C 20%nat [false; false; false] [RVal (EVar 35%nat)]
    [(11, ESub (EVar 32%nat) (EVar 33%nat)); (12, ELit 1); (13, EVar 34%nat); (26, EVar 34%nat); (9, ELit 2)]
    [(32%nat, 2^31); (33%nat, 2^31); (34%nat, 2^63); (35%nat, 256)]
    NoRegions [dp; dn; P; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrUS.f_inflateBack + 0x10fc))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DBL" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (26%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (24%bv : reg) as Q; rewrite Q; f_equal; rewrite ?Z.mod_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma dc_end_more : forall (M : word -> option byte) (R : bvmap 5 word) (S len : Z),
  getr R 19 = zw S -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < len < 2 ^ 31 ->
  cell s6u_segs M (S + 108) 4 len ->
  exists R', msteps s6u_segs (mkst R (zw dc_E) M s6u_rom) (mkst R' (zw dist_M) M s6u_rom)
    /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S len H26 HS HS2 HSa Hl Cl.
  unfold dc_E, dist_M. symex_pc_lit.
  symex s6u_segs dcM_C 5%nat [true] [RVal (EVar 33%nat)] [(19, EVar 32%nat)] [(32%nat, 2^63); (33%nat, 2^31)]
    NoRegions [S; len] NoVals F0 F0' (mkst R (zw (addr! (AddrUS.f_inflateBack + 0x112c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DEM" G end.
  exists R'. split; [exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

 
Lemma dc_end_done : forall (M : word -> option byte) (R : bvmap 5 word) (S mode : Z),
  getr R 19 = zw S -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 <= mode < 2 ^ 31 ->
  cell s6u_segs M (S + 108) 4 0 -> cell s6u_segs M (S + 8) 4 mode ->
  exists R', msteps s6u_segs (mkst R (zw dc_E) M s6u_rom) (mkst R' (zw pcb_disp) M s6u_rom)
    /\ getr R' 11 = zw mode /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S mode H26 HS HS2 HSa Hm Cl Cm.
  unfold dc_E, pcb_disp. symex_pc_lit.
  symex s6u_segs dc614_C 8%nat [false] [RVal (ELit 0); RVal (EVar 33%nat)] [(19, EVar 32%nat)]
    [(32%nat, 2^63); (33%nat, 2^31)]
    NoRegions [S; mode] NoVals F0 F0' (mkst R (zw (addr! (AddrUS.f_inflateBack + 0x112c))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DED" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
