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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require Import ZcKitA ZcC2EntA2 ZcU2EpiA.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.



Definition pcz_u2ii_r : Z := (addr! (AddrAS.f_uncompress2_z + 0x1d4)).
Definition pcz_u2out : Z := (addr! (AddrAS.f_uncompress2_z + 0x3b0)).
 
Definition U2MAXZ : Z := 4294967295.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition u2F_C : cfg := CFG [] [] [] [pcz_u2rel] [].
Definition u2S_C : cfg := CFG [] [] [] [pcz_u2out] [].

 
Lemma u2_fail : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (rc : Z),
  getr R 10 = zw rc -> 0 <= rc < 2 ^ 64 -> rc <> 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcz_u2ii_r) M s6a_rom) (mkst R' (zw pcz_u2rel) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R rc H10 Hrc Hnz.
  unfold pcz_u2ii_r, pcz_u2rel. symex_pc_lit.
  symexF s6a_segs u2F_C 4%nat [false] (@nil (option expr))
    [(10, EVar 32%nat)] [(32%nat, 2 ^ 64)]
    NoRegions [rc] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_uncompress2_z + 0x1d4))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: try (rewrite bv_eqb_lit0_ne; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2FAIL" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. apply Hfr. reflexivity.
Qed.

 
Lemma u2_setup : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S out FA lf : Z),
  getr R 10 = zw 0 -> getr R 23 = zw S -> getr R 26 = zw SHB -> getr R 9 = zw FA -> getr R 19 = zw lf ->
  AddrAS.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> 0 < out < 2 ^ 47 ->
  AddrAS.img_hi <= FA -> FA + 32 <= 2 ^ 47 -> 0 <= lf < 2 ^ 63 ->
  (S + 36 <= FA + 24 \/ FA + 32 <= S + 24) ->
  cell s6a_segs M ((S + 24) / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M (FA + 24) 8 out ->
  (forall x : word, S + 24 <= bv_unsigned x < S + 36 -> M x <> None) ->
  rng RNG (S + 24) 12 -> rng RNG ((S + 24) / 2 ^ 3 + 2147450880) 1 -> rng RNG (FA + 24) 8 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_u2ii_r) M s6a_rom) (mkst R' (zw pcz_u2out) M' s6a_rom)
    /\ getr R' 22 = zw U2MAXZ
    /\ (forall q, reg_in q [10; 11; 22]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (S + 24) 8 out /\ cell s6a_segs M' (S + 32) 4 0
    /\ agree_out [(S + 24, 12)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S out FA lf H10 H23 H26 H9 H19 HS HS2 HS8 Hout HFA HFA2 Hlf DSF CSH CFA WS Rs Rsh Rfa.
  let eiw := eval vm_compute in (AddrAS.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrAS.img_hi) by (vm_compute; reflexivity).
  assert (Ei2 : AddrAS.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  assert (SD : 0 <= (S + 24) / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold SHB in H26.
  unfold pcz_u2ii_r, pcz_u2out. symex_pc_lit.
  symexF s6a_segs u2S_C 20%nat [true; true; false; true] [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 33%nat)]
    [(10, ELit 0); (23, EVar 32%nat); (26, ELit 2147450880); (9, EVar 34%nat); (19, EVar 35%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 47); (35%nat, 2 ^ 63)]
    NoRegions [S; out; FA; lf] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_uncompress2_z + 0x1d4))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read1]; [eassumption | lia | first [reflexivity | lia]]).
   
  all: try (lazymatch goal with |- Z.lor _ _ <> 0 => idtac end; intro HX; apply Z.lor_eq_0_iff in HX; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2SETUP" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  split; [lazymatch goal with |- getr _ ?k = _ =>
             symex_reg HR (k : reg) as A; rewrite A;
             first [ reflexivity | f_equal; lia | apply bv_eq; vm_compute; reflexivity
                   | match goal with |- ?G => idtac "REG-U2SETUP" k G end; fail ]
           end|].
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|].
  split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.
