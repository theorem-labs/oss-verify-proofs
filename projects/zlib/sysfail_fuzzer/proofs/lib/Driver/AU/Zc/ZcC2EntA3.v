(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import ZcKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import ZcC2EntA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import ZcC2EntA2.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.



Definition pcz_amset : Z := AddrAUS.f___asan_memset.
Definition pcz_c2ms_ret : Z := (addr! (AddrAUS.f_compress2_z + 0x1b0)).
Definition pcz_dinit_ : Z := AddrAUS.f_deflateInit_.
Definition pcz_c2di_ret : Z := (addr! (AddrAUS.f_compress2_z + 0x1c8)).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition c2A2_C : cfg := CFG [] [] [] [pcz_amset] [].
Definition c2A3_C : cfg := CFG [] [] [] [pcz_dinit_] [].

 
Lemma c2_ea2 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF dlc dlen dst : Z),
  getr R 9 = zw FA -> getr R 26 = zw NF -> getr R 19 = zw dlc -> getr R 27 = zw (dlc / 2 ^ 3 + 2147450880) ->
  getr R 24 = zw dst -> 0 < dst < 2 ^ 47 ->
  AddrAUS.img_hi <= FA -> FA + 56 <= 2 ^ 47 -> AddrAUS.img_hi <= NF -> NF + 192 <= 2 ^ 47 ->
  AddrAUS.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 -> 0 <= dlen < 2 ^ 63 ->
  (FA + 56 <= dlc \/ dlc + 8 <= FA + 24) ->
  (FA + 32 <= dlc / 2 ^ 3 + 2147450880 \/ dlc / 2 ^ 3 + 2147450880 + 1 <= FA + 24) ->
  cell s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M dlc 8 dlen ->
  (forall x : word, FA + 24 <= bv_unsigned x < FA + 32 -> M x <> None) ->
  (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> M x <> None) ->
  rng RNG FA 56 -> rng RNG dlc 8 -> rng RNG (dlc / 2 ^ 3 + 2147450880) 1 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_c2a1) M s6a_rom) (mkst R' (zw pcz_amset) M' s6a_rom)
    /\ getr R' 1 = zw pcz_c2ms_ret /\ getr R' 10 = zw (NF + 32 + 64) /\ getr R' 11 = zw 0 /\ getr R' 12 = zw 24
    /\ getr R' 21 = zw dlen /\ getr R' 24 = zw (NF + 32)
    /\ (forall q, reg_in q [1; 10; 11; 12; 21; 24]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (FA + 24) 8 dst /\ cell s6a_segs M' dlc 8 0
    /\ agree_out [(FA + 24, 8); (dlc, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R FA NF dlc dlen dst H9 H26 H19 H27 H24 Hdst HFA HFA2 HNF HNF2 Hd Hd2 Hd8 Hdl DfD DfS CSd Cd WF WD Rf Rd Rds.
  assert (Ei2 : AddrAUS.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold pcz_c2a1, pcz_amset. symex_pc_lit.
  symexF s6a_segs c2A2_C 40%nat [false; true; false] [RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0)]
    [(9, EVar 32%nat); (26, EVar 33%nat); (19, EVar 34%nat); (27, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880));
     (24, EVar 36%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 47); (35%nat, 2 ^ 63); (36%nat, 2 ^ 47)]
    NoRegions [FA; NF; dlc; dlen; dst] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_compress2_z + 0x178))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read1]; [eassumption | lia | first [reflexivity | lia]]).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-C2A2" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  do 6 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | match goal with |- ?G => idtac "REG-C2A2" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|].
  split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

 
Lemma c2_ea3 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (NF : Z),
  getr R 24 = zw (NF + 32) -> 0 <= NF + 32 < 2 ^ 47 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcz_c2ms_ret) M s6a_rom) (mkst R' (zw pcz_dinit_) M s6a_rom)
    /\ getr R' 1 = zw pcz_c2di_ret /\ getr R' 10 = zw (NF + 32) /\ getr R' 11 = getr R 23
    /\ getr R' 12 = zw AddrAUS.d_compress____str /\ getr R' 13 = zw 112
    /\ (forall q, reg_in q [1; 10; 11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R NF H24 HNF.
  unfold pcz_c2ms_ret, pcz_dinit_. symex_pc_lit.
  symexF s6a_segs c2A3_C 20%nat (@nil bool) (@nil (option expr))
    [(24, EVar 32%nat)] [(32%nat, 2 ^ 47)]
    NoRegions [NF + 32] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_compress2_z + 0x1b0))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-C2A3" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  do 5 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | match goal with |- ?G => idtac "REG-C2A3" k G end; fail ]
                 end|]).
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
