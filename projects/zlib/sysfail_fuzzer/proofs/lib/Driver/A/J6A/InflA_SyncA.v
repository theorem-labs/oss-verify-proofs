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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflCtx6a.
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

Definition iaDS_C : cfg := CFG [] [] [] [pca_ret] [].

 
Lemma ia_disp_sync : forall (RNG : footprint) (R : bvmap 5 word) (M : word -> option byte) (FA S nx : Z),
  getr R 9 = zw FA -> getr R 1 = zw (S + 8) -> getr R 30 = zw (shadow_of (S + 8)) ->
  0 < FA < 2 ^ 61 -> FA mod 32 = 0 -> 0 < S < 2 ^ 61 -> S mod 16 = 0 -> 0 <= nx < 2 ^ 63 ->
  (S + 12 <= FA + 440 \/ FA + 448 <= S + 8) ->
  cell s6a_segs M (shadow_of (S + 8)) 1 0 -> cell s6a_segs M (S + 8) 4 SYNC -> cell s6a_segs M (FA + 440) 8 (- HEAD) ->
  cell s6a_segs M (FA + 496) 8 nx ->
  rng RNG FA 512 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pca_disp) M s6a_rom) (mkst R' (zw pca_ret) M s6a_rom)
    /\ getr R' 26 = zw nx /\ getr R' 23 = zw Z_STREAM_ERROR
    /\ (forall q, reg_in q [11; 12; 26; 23]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG R M FA S nx H9 H7 H22 HFA HFAa HS HSa Hnx D1 Csh Cm C464 C496 Rf Rs Rsh.
  pose proof (cell_neg8 M _ HEAD C464 ltac:(unfold HEAD; lia)) as C464'.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as Hsh. unfold SHB in Hsh.
  unfold SYNC in Cm.
  unfold pca_disp, pca_ret. symex_pc_lit.
  symexF s6a_segs iaDS_C 20%nat [true; false]
    [RVal (ELit 0); RVal (ELit 16211); RVal (ELit (2 ^ 64 - HEAD)); RVal (EVar 35%nat)]
    [(9, EVar 32%nat); (1, EVar 33%nat); (30, EVar 34%nat)]
    [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62); (35%nat, 2 ^ 63)]
    NoRegions [FA; S + 8; shadow_of (S + 8); nx] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_inflate + 0x46c))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPS" G end.
  all: exists R'; split; [symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  all: split; [symex_reg HR (23%bv : reg) as A; rewrite A; apply bv_eq; vm_compute; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
