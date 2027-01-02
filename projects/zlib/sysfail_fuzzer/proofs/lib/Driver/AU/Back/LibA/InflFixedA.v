(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Fixed Require Contract.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac rest := lazymatch goal with |- @ex _ _ => idtac | |- _ => first [brc | mlia | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Lemma fx_cell_read8 : forall mem a v e, cell s6a_segs mem a 8 v -> 0 <= v < 2 ^ 64 -> e = v ->
  exists bs, rdn s6a_segs mem (zw a) 8 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a v e C Hv ->. unfold cell in C. eexists. split; [exact C|].
  rewrite bytes_le_Z_to_le by lia. apply Z.mod_small. change (8 * Z.of_nat 8) with 64. lia.
Qed.
Local Lemma fx_shadow_range : forall x, 0 <= x < 2 ^ 62 -> SHB <= shadow_of x < 2 ^ 60.
Proof.
  intros x Hx. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  pose proof (Z.div_pos x 8 ltac:(lia) ltac:(lia)) as P.
  pose proof (Z.div_lt_upper_bound x 8 (2 ^ 59) ltac:(lia) ltac:(lia)) as Q.
  unfold SHB. lia.
Qed.
Definition infl_fixed_mem (M : word -> option byte) (sp : Z) (ra : word) (S : Z) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes M (zw (sp - 8)) (Z_to_le_bytes 8 (bv_unsigned ra)))
                                  (zw (S + 120)) (Z_to_le_bytes 8 AddrAUS.d_lenfix))
                          (zw (S + 136)) (Z_to_le_bytes 4 9))
                  (zw (S + 128)) (Z_to_le_bytes 8 AddrAUS.d_distfix))
          (zw (S + 140)) (Z_to_le_bytes 4 5).
Local Lemma inflate_fixed_machine : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (sp S : Z) (ra : word),
  getr R 10 = zw S -> getr R 1 = ra -> ret_ok ra -> getr R 2 = zw sp ->
  0 < S -> S mod 8 = 0 -> S + 7176 < 2 ^ 59 ->
  AddrAUS.img_hi + 16 <= sp < 2 ^ 59 -> sp mod 16 = 0 ->
  cell s6a_segs M A_SHGOT 8 A_SHVAR -> cell s6a_segs M A_SHVAR 8 SHB ->
  cell s6a_segs M (shadow_of (S + 120)) 1 0 -> cell s6a_segs M (shadow_of (S + 128)) 1 0 ->
  cell s6a_segs M (shadow_of (S + 136)) 1 0 ->
  (sp <= S + 120 \/ S + 144 <= sp - 8) ->
  (shadow_of (S + 144) <= sp - 8 \/ sp <= shadow_of (S + 120)) ->
  (shadow_of (S + 144) <= S + 120 \/ S + 144 <= shadow_of (S + 120)) ->
  (forall x : word, sp - 8 <= bv_unsigned x < sp -> M x <> None) ->
  (forall x : word, S + 120 <= bv_unsigned x < S + 144 -> M x <> None) ->
  rng RNG (sp - 16) 16 -> rng RNG (S + 120) 24 -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  rng RNG ((S + 120) / 2 ^ 3 + 2147450880) 3 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw AddrAUS.f_inflate_fixed) M s6a_rom)
                    (mkst R' ra (infl_fixed_mem M sp ra S) s6a_rom)
    /\ (forall k, reg_in k [10; 11; 12; 13; 14]%bv = false -> getr R' k = getr R k).
Proof.
  intros RNG M R sp S ra H10 H1 HRA H2 HS0 HSa HS1 Hsp Hspa CG CV Z120 Z128 Z136 D1 D2 D3 WS WF Rsp RS Rimg Rsh.
  subst ra. symex_pc_lit.
  pose proof (fx_shadow_range (S + 120) ltac:(lia)) as R120. pose proof (fx_shadow_range (S + 144) ltac:(lia)) as R144.
  assert (E128 : (S + 128) / 2 ^ 3 = (S + 120) / 2 ^ 3 + 1) by (Z.div_mod_to_equations; lia).
  assert (E136 : (S + 136) / 2 ^ 3 = (S + 120) / 2 ^ 3 + 2) by (Z.div_mod_to_equations; lia).
  assert (E140 : (S + 140) / 2 ^ 3 = (S + 120) / 2 ^ 3 + 2) by (Z.div_mod_to_equations; lia).
  assert (E144 : (S + 144) / 2 ^ 3 = (S + 120) / 2 ^ 3 + 3) by (Z.div_mod_to_equations; lia).
  assert (Z140 : cell s6a_segs M ((S + 140) / 2 ^ 3 + 2147450880) 1 0).
  { rewrite E140, <- E136. rewrite shadow_of_div in Z136. exact Z136. }
  repeat rewrite shadow_of_div in R120. repeat rewrite shadow_of_div in R144.
  repeat rewrite shadow_of_div in Z120. repeat rewrite shadow_of_div in Z128. repeat rewrite shadow_of_div in Z136.
  repeat rewrite shadow_of_div in D2. repeat rewrite shadow_of_div in D3.
  rewrite E144 in R144, D2, D3.
  unfold A_SHGOT, A_SHVAR, SHB in *.
  assert (D2' : (S + 140) / 2 ^ 3 + 2147450881 <= sp + -8 \/ sp <= (S + 140) / 2 ^ 3 + 2147450880).
  { rewrite E140. destruct D2 as [D|D]; [left | right]; lia. }
  assert (D3' : (S + 140) / 2 ^ 3 + 2147450881 <= S + 120 \/ S + 144 <= (S + 140) / 2 ^ 3 + 2147450880).
  { rewrite E140. destruct D3 as [D|D]; [left | right]; lia. }
  symexF s6a_segs (CFG [] [] [EVar 1%nat] [] []) 60%nat [false; false; false; false; false; false]
    [RVal (ELit AddrAUS.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
     RVal (EVar 1%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat)] [(32%nat, 2^59); (33%nat, 2^59)]
    NoRegions [sp; S] NoVals F0 F0' RNG
    (mkst R (zw AddrAUS.f_inflate_fixed) M s6a_rom) R' HR Hfr Hms.
  all: try sh_rd. all: try side. all: rest.
  all: try (rewrite Z.add_0_l; eapply fx_cell_read8; [eassumption | lia | reflexivity]).
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT_FIX" G end.
  exists R'. split; [unfold infl_fixed_mem; first [exact Hms | match type of Hms with ?T => idtac "HMS_FIX" T end; fail]|].
  first [fr_weak Hfr | match type of Hfr with ?T => idtac "HFR_FIX" T end; fail].
Qed.

Definition fixed_layout sp ra S := Fixed.Store.bind S AddrAUS.d_lenfix AddrAUS.d_distfix
  (Fixed.Store.callee s6a_segs sp ra shadow_of).
Definition fixed_trace RNG M R ra (n : word -> option byte) :=
  exists R', mstepsF s6a_segs RNG (mkst R (zw AddrAUS.f_inflate_fixed) M s6a_rom)
                    (mkst R' ra n s6a_rom)
    /\ (forall k, reg_in k [10; 11; 12; 13; 14]%bv = false -> getr R' k = getr R k).

Lemma inflate_fixed_contract : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (sp S : Z) (ra : word),
  getr R 10 = zw S -> getr R 1 = ra -> ret_ok ra -> getr R 2 = zw sp ->
  0 < S -> S mod 8 = 0 -> S + 7176 < 2 ^ 59 ->
  AddrAUS.img_hi + 16 <= sp < 2 ^ 59 -> sp mod 16 = 0 ->
  cell s6a_segs M A_SHGOT 8 A_SHVAR -> cell s6a_segs M A_SHVAR 8 SHB ->
  (shadow_of (S + 144) <= sp - 8 \/ sp <= shadow_of (S + 120)) ->
  (shadow_of (S + 144) <= S + 120 \/ S + 144 <= shadow_of (S + 120)) ->
  rng RNG (sp - 16) 16 -> rng RNG (S + 120) 24 -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  rng RNG ((S + 120) / 2 ^ 3 + 2147450880) 3 ->
  Fixed.Contract.contract (fixed_layout sp ra S) M (fixed_trace RNG M R ra).
Proof.
  intros RNG M R sp S ra H10 H1 HRA H2 HS0 HSa HS1 Hsp Hspa CG CV D2 D3 Rsp RS Rimg Rsh.
  assert (Fits : Fixed.Store.fits (fixed_layout sp ra S))
    by (unfold Fixed.Store.fits, fixed_layout; cbn; lia).
  apply Fixed.Contract.lift; [exact Fits|].
  - intro Ready. pose proof (Fixed.Contract.side_disjoint _ _ _ _ _ _ _ _ Fits Ready) as D1.
    destruct Ready as [[_ [Table Stack]] [A [B C]]].
    apply (inflate_fixed_machine RNG M R sp S ra H10 H1 HRA H2 HS0 HSa HS1 Hsp Hspa CG CV A B C D1).
    + exact D2.
    + exact D3.
    + intros x X. apply Stack. cbn. lia.
    + exact Table.
    + exact Rsp.
    + exact RS.
    + exact Rimg.
    + exact Rsh.
Qed.

Lemma inflate_fixed_run : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (sp S : Z) (ra : word),
  getr R 10 = zw S -> getr R 1 = ra -> ret_ok ra -> getr R 2 = zw sp ->
  0 < S -> S mod 8 = 0 -> S + 7176 < 2 ^ 59 ->
  AddrAUS.img_hi + 16 <= sp < 2 ^ 59 -> sp mod 16 = 0 ->
  cell s6a_segs M A_SHGOT 8 A_SHVAR -> cell s6a_segs M A_SHVAR 8 SHB ->
  cell s6a_segs M (shadow_of (S + 120)) 1 0 -> cell s6a_segs M (shadow_of (S + 128)) 1 0 ->
  cell s6a_segs M (shadow_of (S + 136)) 1 0 ->
  (sp <= S + 120 \/ S + 144 <= sp - 8) ->
  (shadow_of (S + 144) <= sp - 8 \/ sp <= shadow_of (S + 120)) ->
  (shadow_of (S + 144) <= S + 120 \/ S + 144 <= shadow_of (S + 120)) ->
  (forall x : word, sp - 8 <= bv_unsigned x < sp -> M x <> None) ->
  (forall x : word, S + 120 <= bv_unsigned x < S + 144 -> M x <> None) ->
  rng RNG (sp - 16) 16 -> rng RNG (S + 120) 24 -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  rng RNG ((S + 120) / 2 ^ 3 + 2147450880) 3 ->
  let n := infl_fixed_mem M sp ra S in
  fixed_trace RNG M R ra n /\
  Spatial.modifies (Spatial.support (Fixed.Store.payload (fixed_layout sp ra S))) M n /\
  mem_grows M n.
Proof.
  intros RNG M R sp S ra H10 H1 HRA H2 HS0 HSa HS1 Hsp Hspa CG CV Z120 Z128 Z136 D1 D2 D3 WS WF Rsp RS Rimg Rsh.
  exact (Fixed.Contract.framed _ _ _
    (inflate_fixed_contract RNG M R sp S ra H10 H1 HRA H2 HS0 HSa HS1 Hsp Hspa CG CV D2 D3 Rsp RS Rimg Rsh)
    (Fixed.Contract.callee_ready _ _ _ _ _ _ _ _ D1 WS WF Z120 Z128 Z136)).
Qed.
End FXG.
