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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S Require S_It0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import It6a_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import It6a_7. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.I6AF Require Import It6a_8.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition itC11a : cfg := CFG [] [] [EVar 1%nat] [(addr! (AddrAUS.f_inflate_table + 0x8dc))] [].
Definition itC11b : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAUS.f_inflate_table + 0x8dc)); (addr! (AddrAUS.f_inflate_table + 0x8f0))] [].
Definition itC11c : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAUS.f_inflate_table + 0x9cc)); (addr! (AddrAUS.f_inflate_table + 0xbf8))] [].
Definition itC11d : cfg := CFG [] [] [EVar 1%nat]
  [(addr! (AddrAUS.f_inflate_table + 0x728)); (addr! (AddrAUS.f_inflate_table + 0x9e4))] [].

 
Lemma lowv_cmp : forall a l, 0 <= a < 2 ^ 31 -> (l = 4294967295 \/ 0 <= l < 2 ^ 32) ->
  (a =? lowv l mod 2 ^ 64) = (a =? l).
Proof.
  intros a l Ha Hl. unfold lowv. destruct (Z.eqb_spec l 4294967295) as [->|Hne].
  - change (-1 mod 2 ^ 64) with 18446744073709551615. destruct (Z.eqb_spec a 18446744073709551615); [exfalso; lia|].
    destruct (Z.eqb_spec a 4294967295); [exfalso; lia | reflexivity].
  - rewrite Z.mod_small by lia. reflexivity.
Qed.

Section Walk.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {root mx nx bt : Z} {v8 v18 v26 v3 v4 : word}.
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KM := (KMb spb s1 pb S lo F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U.Callee6i.cty6 ty) root mx v8 v18 v26 v3 v4).
Local Notation SVm st := (SVM S F root ty (t_used st) (lowv (t_low st)) (t_curr st) (t_sym st)).
Local Notation NXT := (S + 1384 + 4 * nx).
Local Notation X := (itm_ctx ty lens lo nx root mx).
Let HS := ib_S _ _ _ _ _ _ _ _ B. Let HF := ib_F _ _ _ _ _ _ _ _ B. Let Hs1 := ib_s1 _ _ _ _ _ _ _ _ B.
Let Hpb := ib_pb _ _ _ _ _ _ _ _ B. Let Hlo := ib_lo _ _ _ _ _ _ _ _ B.
Let HdSF := ib_dSF _ _ _ _ _ _ _ _ B. Let HdSs := ib_dSs _ _ _ _ _ _ _ _ B. Let HdFs := ib_dFs _ _ _ _ _ _ _ _ B.
Let Hblens := ib_blens _ _ _ _ _ _ _ _ B.
 
Context {RNG : footprint} {FPI : itfp RNG S F s1}.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac zrw :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; rewrite ?szwrap64_small by lia;
  rewrite ?zaluw_srl_small by lia; rewrite ?zaluw_sll_small by lia.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; apply zw_eqm; mlia end ]
  end.
Local Ltac brc :=
  rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac guards := lazymatch goal with |- @ex _ _ => idtac | |- _ => first [brc | mlia | unfold szwrap; mlia | idtac] end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac rg HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; f_equal; first [lia | brc | mlia].
Local Ltac rgm HR q := let A := fresh "A" in symex_reg HR q as A; rewrite A; apply zw_eqm; zrw; mlia.
Local Ltac cell_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m ?b n ?x |- _ =>
          replace a with b by lia; eapply (cell_read_at sg m b n x v H);
          rewrite ?Z.mod_small by lia; first [reflexivity | lia]
      end
  end.
Local Ltac km_destr HK :=
  destruct HK as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K27 & K14 & K15 & K13 & K8 & K18 & K26 & K3 & K4).
Local Ltac ms_destr HS := destruct HS as (S10 & S12 & S6 & S5 & S29 & S1).
Local Ltac keep Hfr H := match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity; exact H end.

 
Lemma blk_IB0 : forall regs m len,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw len -> 1 <= len <= 15 ->
  exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x8c8)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x8dc)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (2 ^ (len - 1))
   /\ (forall r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [10; 11]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof.
  fpi_facts FPI.
  intros regs m len H15 Hl.
  assert (P : 1 <= 2 ^ (len - 1) <= 2 ^ 14) by (split; [change 1 with (2 ^ 0) |]; apply Z.pow_le_mono_r; lia). assert (Ep : len + -1 = len - 1) by lia.
  symexF s6a_segs itC11a 10%nat [false] NoReads [(6, EVar 32%nat)] [(32%nat, 16)] NoRegions [len] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x8c8)) : word) m s6a_rom) R HR Hfr Hms.
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "IB0-LEFT" G end.
  exists R. split; [exact Hms|]. split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; apply zw_eqm; rewrite Ep; zrw; mlia|]. fr_weak Hfr.
Qed.

 
Lemma blk_IBT : forall regs m c h,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 29 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw h -> 0 <= c < 2 ^ 15 -> 0 <= h < 2 ^ 16 ->
  exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x8dc)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (if Z.land h c =? 0 then ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x8f0)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x8dc)) : word)) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw c /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (c / 2)
   /\ (forall r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof.
  fpi_facts FPI.
  intros regs m c h H10 H24 Hc Hh.
  assert (L1 : 0 <= Z.land c h <= c) by (split; [apply Z.land_nonneg; left; lia | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.land_le_l; lia]).
  assert (Ec : Z.land c h = Z.land h c) by apply Z.land_comm.
  destruct (Z.eqb_spec (Z.land h c) 0) as [E0|E0];
    [ symexF s6a_segs itC11b 10%nat [false] NoReads [(10, EVar 32%nat); (29, EVar 33%nat)] [(32%nat, 2^15); (33%nat, 2^16)]
        NoRegions [c; h] NoVals F0 F0' RNG (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x8dc)) : word) m s6a_rom) R HR Hfr Hms
    | symexF s6a_segs itC11b 10%nat [true] NoReads [(10, EVar 32%nat); (29, EVar 33%nat)] [(32%nat, 2^15); (33%nat, 2^16)]
        NoRegions [c; h] NoVals F0 F0' RNG (mkst regs ((waddr! (AddrAUS.f_inflate_table + 0x8dc)) : word) m s6a_rom) R HR Hfr Hms ].
  all: try side. all: guards.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "IBT-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [rg HR (11%bv : reg)|]; split; [rgm HR (10%bv : reg) | fr_weak Hfr].
Qed.

 
Lemma ib_loop : forall k regs m c h n,
  0 <= c < 2 ^ Z.of_nat k -> Z.of_nat k < n -> c < 2 ^ 15 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw c -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 29 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw h -> 0 <= h < 2 ^ 16 ->
  exists R, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x8dc)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate_table + 0x8f0)) : word) m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 11 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.loopZ n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.incr_body h) c)
   /\ (forall r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Tac.reg_in r [10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof.
  fpi_facts FPI.
  induction k as [|k IH]; intros regs m c h n Hc Hn Hc15 H10 H24 Hh.
  - change (2 ^ Z.of_nat 0) with 1 in Hc. assert (c = 0) by lia. subst c.
    destruct (blk_IBT regs m 0 h H10 H24 ltac:(lia) Hh) as (R & Hms & A11 & _ & Hfr).
    rewrite Z.land_0_r in Hms. cbn [Z.eqb] in Hms.
    exists R. split; [exact Hms|]. split; [|exact Hfr].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.incr_last by (rewrite ?Z.land_0_r; lia). exact A11.
  - destruct (blk_IBT regs m c h H10 H24 ltac:(lia) Hh) as (R1 & Hms1 & A11 & A10 & Hfr1).
    destruct (Z.eqb_spec (Z.land h c) 0) as [E0|E0].
    + exists R1. split; [exact Hms1|]. split; [|exact Hfr1]. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.incr_last by lia. exact A11.
    + assert (Hk : 0 <= c / 2 < 2 ^ Z.of_nat k).
      { rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hc by lia. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
      destruct (IH R1 m (c / 2) h (n - 1) Hk ltac:(lia) ltac:(apply Z.div_lt_upper_bound; lia) A10
                  ltac:(rewrite (Hfr1 29%bv) by reflexivity; exact H24) Hh)
        as (R2 & Hms2 & B11 & Hfr2).
      exists R2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [|intros r Hr; rewrite (Hfr2 r Hr); exact (Hfr1 r Hr)].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S.S_It0.incr_more by lia. rewrite Z.shiftr_div_pow2 by lia. exact B11.
Qed.
End Walk.
End FXG.
