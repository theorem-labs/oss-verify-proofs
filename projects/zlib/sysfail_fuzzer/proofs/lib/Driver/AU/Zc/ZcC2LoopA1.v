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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import ZcKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import ZcC2EntA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import ZcC2EntA2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import ZcC2EpiA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.



Definition pcz_c2di_r : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_compress2_z + 0x1c8)).
Definition pcz_c2out : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_compress2_z + 0x20c)).
 
Definition C2MAXZ : Z := 4294967295.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition c2F_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcC2EpiA.pcz_c2rel] [].
Definition c2S_C : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.CFG [] [] [] [pcz_c2out] [].

 
Lemma c2_fail : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (rc : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw rc -> 0 <= rc < 2 ^ 64 -> rc <> 0 ->
  exists R', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pcz_c2di_r) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcC2EpiA.pcz_c2rel) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q).
Proof.
  intros RNG M R rc H10 Hrc Hnz.
  unfold pcz_c2di_r, pcz_c2rel. symex_pc_lit.
  symexF s6a_segs c2F_C 4%nat [true] (@nil (option expr))
    [(10, EVar 32%nat)] [(32%nat, 2 ^ 64)]
    NoRegions [rc] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_compress2_z + 0x1c8))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: try (rewrite bv_eqb_lit0_ne; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-C2FAIL" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. apply Hfr. reflexivity.
Qed.

 
Lemma c2_setup : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S src dst : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw src ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= FA -> FA + 32 <= 2 ^ 47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 ->
  0 <= src < 2 ^ 64 -> 0 <= dst < 2 ^ 64 ->
  (S + 40 <= FA + 24 \/ FA + 32 <= S) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 24) 8 dst ->
  (forall x : word, S <= bv_unsigned x < S + 40 -> M x <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (FA + 24) 8 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG S 40 ->
  exists R' M', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pcz_c2di_r) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pcz_c2out) M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw C2MAXZ
    /\ (forall q, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in q [11; 22]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' q = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R q)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' S 8 src /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 8) 4 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 24) 8 dst
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 32) 4 0
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(S, 12); (S + 24, 12)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R FA S src dst H10 H9 H24 H22 HFA HFA2 HS HS2 HS8 Hsrc Hdst DFS CS WS Rf Rs.
  assert (Ei2 : AddrAUS.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  unfold pcz_c2di_r, pcz_c2out. symex_pc_lit.
  symexF s6a_segs c2S_C 16%nat [false; true] [RVal (EVar 35%nat)]
    [(10, ELit 0); (9, EVar 32%nat); (24, EVar 33%nat); (22, EVar 34%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 64); (35%nat, 2 ^ 64)]
    NoRegions [FA; S; src; dst] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAUS.f_compress2_z + 0x1c8))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-C2SETUP" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  split; [lazymatch goal with |- getr _ ?k = _ =>
             symex_reg HR (k : reg) as A; rewrite A;
             first [ reflexivity | f_equal; lia | match goal with |- ?G => idtac "REG-C2SETUP" k G end; fail ]
           end|].
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|].
  split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.
