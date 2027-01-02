(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInflateStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcInfWEA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InflMem6a.
Import ListNotations.
Local Open Scope Z_scope.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

 
Definition hidC (P : Prop) : Prop := P.
Ltac hide_disjC := repeat match goal with H : ?A \/ ?B |- _ => change (hidC (A \/ B)) in H end.



Lemma sh_belowC : forall P len X, 0 <= P -> 0 <= len -> P + len + 8 <= X ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of X.
Proof.
  intros P len X HP Hl HX. unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (A1 : (P + len - 1) / 8 - P / 8 + 1 >= 0) by (Z.div_mod_to_equations; lia).
  rewrite Z2Nat.id by lia. Z.div_mod_to_equations. lia.
Qed.

Lemma sh_aboveC : forall X P, 0 <= X -> X mod 8 = 0 -> X + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK <= P ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of X + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz X OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P.
Proof.
  intros X P HX H8 HP. unfold shadow_of, nshz, IA_CSTK in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (E : (X + 16384 - 1) / 8 - X / 8 + 1 = 2048) by (Z.div_mod_to_equations; lia).
  rewrite E. change (Z.of_nat (Z.to_nat 2048)) with 2048. Z.div_mod_to_equations. lia.
Qed.

Lemma sh_byte_belowC : forall a X, 0 <= a -> a + 64 <= X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of X.
Proof.
  intros a X Ha HX. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  Z.div_mod_to_equations. lia.
Qed.

Section CtxA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

  Lemma ent_ctxA : forall (R0 : bvmap 5 word) (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout)
      (SP lo pv S inp n outp ocap W WN flush TOT0 F : Z),
    bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 1) mod 2 = 0 ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= lo -> lo + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INFW_STACK_A <= SP -> SP <= 2 ^ 47 -> SP mod 16 = 0 ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk F (F + 64) -> F mod 64 = 0 ->
     
    0 < pv -> pv mod 8 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= pv -> (pv + 112 <= lo \/ SP <= pv) ->
    (pv + 112 <= F \/ F + 64 <= pv) ->
     
    S mod 16 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176 -> (S + 7176 <= lo \/ SP <= S) ->
    (S + 7176 <= F \/ F + 64 <= S) ->
     
    (WN = 0 /\ W = 0
     \/ 0 < WN <= 2 ^ 23 /\ WN mod 8 = 0 /\ 0 < W /\ W mod 16 = 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= W /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng W WN
        /\ (W + WN <= lo \/ SP <= W) /\ (W + WN <= F \/ F + 64 <= W)) ->
     
    0 <= n -> n + 4 < 2 ^ 31 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= inp - 4 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (inp - 4) (n + 4) ->
    (inp + n <= lo \/ SP <= inp - 4) -> (inp + n <= F \/ F + 64 <= inp - 4) ->
     
    0 < outp -> 0 <= ocap < 2 ^ 31 -> outp + ocap < 2 ^ 63 -> GzipOutputLayoutAU.location outp ocap ->
    (outp + ocap <= lo \/ SP <= outp) ->
    (0 < ocap -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng outp ocap /\ (outp + ocap <= F \/ F + 64 <= outp)) ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep pv 112 S 7176 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep pv 112 (inp - 4) (n + 4) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep pv 112 outp ocap -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep pv 112 W WN ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep S 7176 (inp - 4) (n + 4) -> (0 < ocap -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep S 7176 outp ocap) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep S 7176 W WN ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep (inp - 4) (n + 4) outp ocap -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep (inp - 4) (n + 4) W WN -> (0 < ocap -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep outp ocap W WN) ->
    0 <= flush <= 6 -> 0 <= TOT0 < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcInfWEA.infw_cvZA R0 SP pv S inp outp W n ocap WN flush TOT0 F L).
  Proof using.
    intros R0 L SP lo pv S inp n outp ocap W WN flush TOT0 F RAm AL HL LS SP47 SPm ABK F64
      PV0 PVm PVA PVI PVL PVF Sm SI SAM SL SF WIN N0 N31 II IA IL IF OP0 OC OP63 OPI OL OPOS
      DZS DZI DZO DZW DSI DSO DSW DIO DIW DOW FL TOT.
    hide_disjC.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    pose proof (fa_ofA_bounds SP) as (Fa1 & Fa2). unfold IA_SAVE in Fa1.
    unfold A_infwStmt.INFW_STACK_A in LS.
    assert (Ei : AddrAUS.img_hi = AddrAUS.img_hi) by reflexivity.
     
    assert (FB : AddrAUS.img_hi <= F /\ F + 64 <= lo).
    { unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, HIGHMEM_LO in ABK, HL. lia. }
    assert (FAM : amem_rng F 64).
    { unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in ABK. unfold amem_rng, SHB, HIGHMEM_LO. lia. }
    assert (F47 : F + 64 <= 2 ^ 47).
    { unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in ABK. lia. }
     
    assert (IMG : forall a k, 0 <= a -> a + k <= AddrAUS.img_hi -> 0 <= k -> amem_rng a k).
    { intros a k H0 H1 H2. unfold amem_rng, SHB. left. lia. }
    assert (BLF : 0 <= IA_LENFIX /\ IA_LENFIX + 2048 + 8 <= AddrAUS.img_hi) by (split; vm_compute; congruence).
    assert (BDF : 0 <= IA_DISTFIX /\ IA_DISTFIX + 128 + 8 <= AddrAUS.img_hi) by (split; vm_compute; congruence).
    assert (BOR : 0 <= IA_ORDER /\ IA_ORDER + 38 + 8 <= AddrAUS.img_hi) by (split; vm_compute; congruence).
    assert (BSG : 0 <= A_SHGOT /\ A_SHGOT + 8 <= AddrAUS.img_hi) by (split; vm_compute; congruence).
    assert (BSV : 0 <= A_SHVAR /\ A_SHVAR + 8 <= AddrAUS.img_hi) by (split; vm_compute; congruence).
    set (FA := fa_ofA SP) in *.
    assert (CS0 : HIGHMEM_LO <= FA - IA_CSTK) by (unfold IA_CSTK; lia).
    assert (CSlo : lo + 8 <= FA - IA_CSTK) by (unfold IA_CSTK; lia).
    assert (CS8 : (FA - IA_CSTK) mod 8 = 0) by (clear - Fa2; unfold IA_CSTK; Z.div_mod_to_equations; lia).
    assert (FA16 : FA mod 16 = 0) by (clear - Fa2; Z.div_mod_to_equations; lia).
     
    assert (SHX : forall P len, 0 <= P -> 0 <= len -> (P + len <= lo \/ SP <= P) ->
              shadow_of (FA - IA_CSTK) + Z.of_nat (nshz (FA - IA_CSTK) IA_CSTK) <= shadow_of P
              \/ shadow_of P + Z.of_nat (nshz P len) <= shadow_of (FA - IA_CSTK)).
    { intros P len HP Hl [H | H].
      - right. apply sh_belowC; lia.
      - left. apply sh_aboveC; [unfold IA_CSTK; lia | exact CS8 | unfold IA_CSTK; lia]. }
     
    assert (WW : 0 <= W /\ W + WN < 2 ^ 63 /\ (W + WN) mod 8 = 0 /\ (0 < WN -> AddrAUS.img_hi <= W /\ amem_rng W WN)
                 /\ (WN = 0 \/ (W + WN <= lo \/ SP <= W)) /\ (WN = 0 \/ (W + WN <= F \/ F + 64 <= W))
                 /\ (WN = 0 /\ W = 0 \/ 0 < WN <= 2 ^ 23 /\ 0 < W /\ W mod 16 = 0)).
    { unfold hidC in WIN. destruct WIN as [(E1 & E2) | ((W1 & W2) & W3 & W4 & W5 & W6 & W7 & W8 & W9)].
      - subst W WN. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [left; reflexivity|].
        split; [left; reflexivity|]. left; split; reflexivity.
      - pose proof W7 as W7'. unfold amem_rng, SHB, HIGHMEM_LO in W7'.
        split; [lia|]. split; [lia|]. split; [rewrite Z.add_mod by lia; rewrite W3; replace (W mod 8) with 0 by
          (clear - W5; Z.div_mod_to_equations; lia); reflexivity|].
        split; [intros _; split; [exact W6| exact W7]|].
        split; [right; exact W8|]. split; [right; exact W9|]. right; lia. }
    destruct WW as (W0 & W63 & W8m & WIM & WL & WF & WC). clear WIN.
    assert (WSL : W + WN <= lo \/ SP <= W) by (clear - WL WC AL ALo; lia).
    assert (WN0 : 0 <= WN) by (clear - WC; lia).
    assert (ISL : inp - 4 + (n + 4) <= lo \/ SP <= inp - 4) by (unfold hidC in IL; lia).
    hide_disjC.
    constructor; unfold ZcInfWEA.infw_cvZA;
      cbn [ca_sp ca_R0 ca_ZP ca_S ca_I0 ca_P0 ca_WB ca_NI ca_NO ca_WN ca_flush ca_TOT0 ca_fa ca_ff ca_opq ca_NF ca_CSP
           ca_FK]; fold FA; try unfold IA_SAVE; try unfold IA_NFR; try unfold IA_CSTK in *.
    - exact RAm.
    - lia.
    - split; [lia|]. split; [lia|]. clear - F64. Z.div_mod_to_equations. lia.
    - split; [lia|]. split; [lia| exact FA16].
    - unfold amem_rng, SHB, HIGHMEM_LO in PVA. lia.
    - unfold amem_rng, SHB, HIGHMEM_LO in SAM. lia.
    - unfold amem_rng, SHB, HIGHMEM_LO in IA. lia.
    - lia.
    - unfold hidC in WC. lia.
    - exact FL.
    - exact TOT.
    - vm_compute. repeat split; congruence.
    - left; lia.
    - left; lia.
    - left; lia.
    - intros x Hx. unfold hidC in PVL, PVF. lia.
    - intros x Hx. unfold hidC in SL, SF. lia.
    - intros x Hx. unfold hidC in IL, IF. lia.
    - intros x Hx. unfold hidC in OL. destruct (Z_lt_le_dec 0 ocap) as [Hp|Hp]; [|lia].
      destruct (OPOS Hp) as (_ & OF). unfold hidC in OF. lia.
    - intros x Hx. unfold hidC in WL, WF. lia.
    - exact DZS.
    - exact DZI.
    - exact DZO.
    - exact DZW.
    - intros _. exact DSI.
    - exact DSO.
    - exact DSW.
    - exact DIO.
    - intros _. exact DIW.
    - exact DOW.
    - exact PVI.
    - exact SI.
    - intros _. exact II.
    - intros _. exact OPI.
    - intros H. exact (proj1 (WIM H)).
    - split; [unfold amem_rng; right; lia|].
      split; [unfold amem_rng; right; lia|].
      split; [exact FAM|]. split; [exact PVA|]. split; [exact SAM|]. split; [exact IA|].
      split; [intros H; exact (proj1 (OPOS H))|]. split; [intros H; exact (proj2 (WIM H))|].
      split; [apply IMG; lia|]. split; [apply IMG; lia|]. split; [apply IMG; lia|].
      split; [apply IMG; lia| apply IMG; lia].
    - right. apply sh_byte_belowC; lia.
    - intros P len HPl.
      repeat destruct HPl as [HPl | HPl]; injection HPl as E1 E2; subst P len; apply SHX; try lia;
        first [ exact PVL | exact SL | exact ISL | exact OL | exact WSL | (left; lia) ].
    - lia.
    - exact W8m.
    - lia.
  Qed.
End CtxA.
