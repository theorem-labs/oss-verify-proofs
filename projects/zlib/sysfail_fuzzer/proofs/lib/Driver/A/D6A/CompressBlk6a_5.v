(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab CompressModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import CompressBlkFactsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a DS6a TreesApi6a TrApi6a ShadowE1 ShadowSym TrSmall6a TreesRod6a TreesRodA6a TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require TrAlign6a CompressBlk6a_1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import BuildTreeLib.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition cbCA : cfg :=
  CFG FBc [] [EVar 1%nat]
      [(addr! (AddrAS.f_compress_block + 0xc8)); (addr! (AddrAS.f_compress_block + 0x9ec));
       (addr! (AddrAS.f_compress_block + 0x26c)); (addr! (AddrAS.f_compress_block + 0x148));
       (addr! (AddrAS.f_compress_block + 0x740)); (addr! (AddrAS.f_compress_block + 0x384));
       (addr! (AddrAS.f_compress_block + 0x4c8)); (addr! (AddrAS.f_compress_block + 0x4dc));
       (addr! (AddrAS.f_compress_block + 0x60c))] [].

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (LT DT : Z) (lfc ldl dfc ddl : arr) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation LB := (ds_lit_bufsize ds).
Local Abbreviation sn := (ds_sym_next ds).
Local Abbreviation SP := (sp - 128).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).

Hypothesis HH : CompressBlk6a_1.CBHa F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG.

Let HLb : BRH F S p PBL := CompressBlk6a_1.cba_L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HCF : call_frame F mem S PB PBL sp CB_FRAME6a := CompressBlk6a_1.cba_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HT := CompressBlk6a_1.cba_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT : 0 <= LT /\ LT + 1144 <= 2 ^ 63 := CompressBlk6a_1.cba_LT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT : 0 <= DT /\ DT + 120 <= 2 ^ 63 := CompressBlk6a_1.cba_DT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsn : 0 <= sn /\ sn + 3 < 2 ^ 31 := CompressBlk6a_1.cba_sn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLBr : 0 <= LB < 2 ^ 32 := CompressBlk6a_1.cba_LB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := CompressBlk6a_1.cba_PBL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := CompressBlk6a_1.cba_al _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPB0 : 0 < PB := CompressBlk6a_1.cba_pb0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT0 : 0 < LT /\ LT mod 2 = 0 := CompressBlk6a_1.cba_lt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT0 : 0 < DT /\ DT mod 2 = 0 := CompressBlk6a_1.cba_dt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlfc15 : forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 2 ^ 15 :=
  CompressBlk6a_1.cba_lfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdfc15 : forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 2 ^ 15 :=
  CompressBlk6a_1.cba_dfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSPH : HIGHMEM_LO + CB_FRAME6a <= sp := CompressBlk6a_1.cba_SPH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSP47 : sp <= 2 ^ 47 := CompressBlk6a_1.cba_SP47 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := CompressBlk6a_1.cba_AS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAP : amem_rng PB PBL := CompressBlk6a_1.cba_AP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HALT : amem_rng LT 1144 := CompressBlk6a_1.cba_ALT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HADT : amem_rng DT 120 := CompressBlk6a_1.cba_ADT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRI : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) := CompressBlk6a_1.cba_RI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - CB_FRAME6a) CB_FRAME6a := CompressBlk6a_1.cba_RF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := CompressBlk6a_1.cba_RS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) := CompressBlk6a_1.cba_RSs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRP : rng RNG PB PBL := CompressBlk6a_1.cba_RP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRPs : rng RNG (shadow_of PB) (Z.of_nat (nshz PB PBL)) := CompressBlk6a_1.cba_RPs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRTAB : rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO) := CompressBlk6a_1.cba_RTAB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRLTs : rng RNG (shadow_of LT) (Z.of_nat (nshz LT 1144)) := CompressBlk6a_1.cba_RLTs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRDTs : rng RNG (shadow_of DT) (Z.of_nat (nshz DT 120)) := CompressBlk6a_1.cba_RDTs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRLT : rng RNG LT 1144 := CompressBlk6a_1.cba_RLT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRDT : rng RNG DT 120 := CompressBlk6a_1.cba_RDT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation PURE := (CompressBlk6a_1.PURE PBL ds).
Local Abbreviation GI := (CompressBlk6a_1.GI S p PBL).
Local Abbreviation GIF := (CompressBlk6a_1.GIF S p PBL sp).
Local Abbreviation CI := (CompressBlk6a_1.CI F mem0 S p PBL ds).
Local Abbreviation KREGSA := (CompressBlk6a_1.KREGSA S sp LT DT).
Local Abbreviation SHM := (CompressBlk6a_1.SHM S p PBL LT DT).
Local Abbreviation cbF := (CompressBlkFactsS.cbF lfc ldl dfc ddl).
Local Abbreviation SHM_of := (CompressBlk6a_1.SHM_of F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation agree_GIF_GI := (CompressBlk6a_1.agree_GIF_GI F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation PURE_send := (CompressBlk6a_1.PURE_send F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).

Lemma HRF' : rng RNG (sp - 128) 128.
Proof. exact HRF. Qed.
Lemma HRS' : rng RNG S 5968.
Proof. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRSs]. Qed.
Lemma HRPd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof. pose proof HLb as (_ & HPB & _). apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRPs]. Qed.
Lemma HRLTd : rng RNG (LT / 2 ^ 3 + 2147450880) ((LT + 1144 - 1) / 2 ^ 3 - LT / 2 ^ 3 + 1).
Proof. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRLTs]. Qed.
Lemma HRDTd : rng RNG (DT / 2 ^ 3 + 2147450880) ((DT + 120 - 1) / 2 ^ 3 - DT / 2 ^ 3 + 1).
Proof. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRDTs]. Qed.
Lemma HRTABd : rng RNG (addr! (shadow_of AddrAS.d__dist_code)) 425.
Proof. exact HRTAB. Qed.
Lemma HAS5 : amem_rng S 5968.
Proof. exact HAS. Qed.

Lemma HAF : amem_rng (sp - 128) 128.
Proof. pose proof HSPH. pose proof HSP47. unfold amem_rng, SHB, HIGHMEM_LO, CB_FRAME6a in *. lia. Qed.

Lemma HATAB : amem_rng AddrAS.d__dist_code 3392.
Proof. unfold amem_rng, SHB, HIGHMEM_LO. lia. Qed.

Lemma div2_as_div8 : forall X, X / 2 ^ 1 = (X * 4) / 2 ^ 3.
Proof. intros X. change (2 ^ 1) with 2. change (2 ^ 3) with (2 * 4). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.
Lemma div4_as_div8 : forall X, X / 2 ^ 2 = (X * 2) / 2 ^ 3.
Proof. intros X. change (2 ^ 2) with 4. change (2 ^ 3) with (4 * 2). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.

Local Ltac nf := cbn [CompressBlkFactsS.cbF].

Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
Local Ltac symexF_acc_hook0 ::=
  nf; rewrite ?div2_as_div8, ?div4_as_div8; lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => acc_div HRPd
      | context [LT] => acc_div HRLTd
      | context [DT] => acc_div HRDTd
      | context [S] => acc_div HRSd
      | _ => nf; acc_div HRTABd
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
      | context [p_pending_buf p] => acc_by HRP
      | context [LT] => acc_by HRLT
      | context [DT] => acc_by HRDT
      | context [S] => acc_by HRS'
      | _ => nf; acc_by HRI
      end
  end.

Local Ltac umod1 := first [ rewrite zmod64_neg by lia; lia | rewrite Z.mod_small by lia; lia ].
Local Ltac umod := first [ umod1 | match goal with Hc : _ \/ _ = _ |- _ => destruct Hc; umod1 end
                         | match goal with Hc : _ < _ \/ _ |- _ => destruct Hc; umod1 end ].
Local Ltac zc :=
  change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *;
  repeat (rewrite (szwrap_small 32) by lia);
  rewrite ?srlw_not_zero by lia; rewrite ?srlw_not_zero_mod by lia;
  first [ lazymatch goal with
          | |- _ mod _ = 0 => keep_mod_facts; Z.to_euclidean_division_equations; lia
          end
        | zcond_close
        | umod ].

Local Ltac sepA :=
  first [ apply (sh_apart_sub S 5968 S 5968 _ _ _ HAS5 HAS5); lia
        | apply (sh_apart_sub (p_pending_buf p) PBL S 5968 _ _ _ HAP HAS5); lia
        | apply (sh_apart_sub S 5968 (p_pending_buf p) PBL _ _ _ HAS5 HAP); lia
        | apply (sh_apart_sub (p_pending_buf p) PBL (p_pending_buf p) PBL _ _ _ HAP HAP); lia
        | apply (sh_apart_sub LT 1144 S 5968 _ _ _ HALT HAS5); lia
        | apply (sh_apart_sub LT 1144 (p_pending_buf p) PBL _ _ _ HALT HAP); lia
        | apply (sh_apart_sub DT 120 S 5968 _ _ _ HADT HAS5); lia
        | apply (sh_apart_sub DT 120 (p_pending_buf p) PBL _ _ _ HADT HAP); lia
        | apply (sh_apart_sub AddrAS.d__dist_code 3392 S 5968 _ _ _ HATAB HAS5); lia
        | apply (sh_apart_sub AddrAS.d__dist_code 3392 (p_pending_buf p) PBL _ _ _ HATAB HAP); lia
        | apply (sh_apart_sub S 5968 (sp - 128) 128 _ _ _ HAS5 HAF); lia ].

Local Ltac side_closer :=
  try solve [ lazymatch goal with
    | |- acc_in _ _ => symexF_acc
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 3 + 2147450880)) 1 = Some bs /\ _ => nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 1 + 2147450880)) 1 = Some bs /\ _ => rewrite div2_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 2 + 2147450880)) 1 = Some bs /\ _ => rewrite div4_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ _ _ = Some bs /\ _ => first [ nf; cb_read | nf; symex_read_auto ]
    | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?rs ?r = zw _ =>
        match goal with H : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr rs r = zw _ |- _ =>
          rewrite H; first [ reflexivity | f_equal; nf; lia
                           | lazymatch goal with |- zw ?a = zw ?b =>
                               lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                 apply bv_eq; vm_compute; reflexivity end end end ] end
    | |- _ / 2 ^ 3 + 2147450881 <= _ \/ _ => sepA
    | |- _ <= _ / 2 ^ 3 + 2147450880 \/ _ => sh_sep
    | |- context [_ / 2 ^ 3] => nf; first [ lia | div_lia0 ]
    | |- context [_ / 2 ^ 1] => nf; first [ lia | div_lia0 ]
    | |- context [_ / 2 ^ 2] => nf; first [ lia | div_lia0 ]
    | |- _ => first [ assumption
                    | nf; first [ assumption | lia
                                | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
                    | nf; symex_store_auto
                    | nf; symex_sok_auto
                    | nf; zc
                    | intros; nf; tab_range ]
    end ].

Local Ltac run fuel dirs rds pins pv A :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs cbCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (cbF A) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symex_dbg s6a_segs cbCA fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6a_rom)
  end.

Local Ltac open_br HB HRC HP HAG HAG0 :=
  let P1 := fresh "Ppb" in let P2 := fresh "Pbinv" in let P3 := fresh "Pfc" in let P4 := fresh "Pdl" in
  let P5 := fresh "PLB" in let P6 := fresh "Psn" in let P7 := fresh "Plen" in
  pose proof HP as HP'; destruct HP' as (P1 & P2 & P3 & P4 & P5 & P6 & P7); unfold PBB in P1;
  let Hbv := fresh "Hbv" in let Hbb := fresh "Hbb" in let Hpd := fresh "Hpd" in
  pose proof P2 as HBI'; destruct HBI' as (Hbv & Hbb & Hpd);
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let Csn := fresh "Csn" in let Csb := fresh "Csb" in
  pose proof (dsl_sym_next _ _ _ _ _ _ _ _ Hsc) as Csn; pose proof (dsl_sym_buf _ _ _ _ _ _ _ _ Hsc) as Csb;
  dsred in Csn; dsred in Csb; try rewrite P6 in Csn; try rewrite P5 in Csb; clear Hsc;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5936; dsred in C5940; dsred in Cpb;
  unfold cell in Csn, Csb, C40, C16, C5936, C5940;
  let TL1 := fresh "TL1" in let TL2 := fresh "TL2" in let TD1 := fresh "TD1" in let TD2 := fresh "TD2" in
  destruct (HT _ _ HB P3 P4 HRC) as (TL1 & TL2 & TD1 & TD2);
  let HLT' := fresh "HLT'" in pose proof HLT as HLT';
  let HDT' := fresh "HDT'" in pose proof HDT as HDT';
  let Tlc := fresh "Tlc" in let Tdc := fresh "Tdc" in let Txl := fresh "Txl" in let Tbl := fresh "Tbl" in
  let Txd := fresh "Txd" in let Tbd := fresh "Tbd" in
  pose proof (length_code_cellsA _ _ trodA_ok6a HRC) as Tlc; pose proof (dist_code_cellsA _ _ trodA_ok6a HRC) as Tdc;
  pose proof (extra_lbits_cellsA _ _ trodA_ok6a HRC) as Txl; pose proof (base_length_cellsA _ _ trodA_ok6a HRC) as Tbl;
  pose proof (extra_dbits_cellsA _ _ trodA_ok6a HRC) as Txd; pose proof (base_dist_cellsA _ _ trodA_ok6a HRC) as Tbd;
  cbn [tr_length_code tr_dist_code tr_extra_lbits tr_base_length tr_extra_dbits tr_base_dist R6a] in Tlc, Tdc, Txl, Tbl, Txd, Tbd;
  let SH := fresh "SH" in pose proof (SHM_of _ (agree_GIF_GI _ _ HAG0 HAG)) as SH;
  let S1 := fresh "SH" in let S2 := fresh "SH" in let S3 := fresh "SH" in let S4 := fresh "SH" in
  let S5 := fresh "SH" in let S6 := fresh "SH" in let S7 := fresh "SH" in let S8 := fresh "SH" in
  let S9 := fresh "SH" in let S10 := fresh "SH" in let S11 := fresh "SH" in
  destruct SH as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11).

Local Ltac wr_tower MS MP :=
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in
              intros x Hx; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [ apply MS; lia | apply MP; lia ]
            | lia | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn; lia
            | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; unfold CompressBlk6a_1.GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold CompressBlk6a_1.KREGSA, CompressBlk6a_1.EREGS; repeat split;
  lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A;
            first [ reflexivity | f_equal; lia
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] ]
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | f_equal; lia | f_equal; f_equal; lia | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia ].
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia ].
Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply srl_eq64'; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].

Local Ltac st_flushA :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ nf; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; eapply nb_eqm2; [lia | rbm | nf; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; eapply nb_eqm2; [lia | rbm | nf; vcongr] ]
  | lia
  | nf; rewrite (szwrap_small 32 (0 - ds_bi_valid _ + 16)) by lia; apply srl_eq64'; [vrange | vwrap | lia]
  | nf; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia ].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

Local Ltac site_fin Hms HR Hfr HB HRC HP HAG MS MP tst tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clearA_wr _ _ HRC); wr_tower MS MP
                                 | split; [pure_fin HP | ag_tower HAG] ] ]
                 | tregs ]
      end
  end.

Definition CLOBP : list reg := 2%bv :: CompressBlk6a_1.CLOBI.

Definition VBP : bounds := VB ++ [(59%nat, 2 ^ 64); (60%nat, 2 ^ 64)].
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac sxF_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sxF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sxF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_acc := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac lia_ndE := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_bandE := repeat match goal with H : _ \/ _ |- _ => lazymatch type of H with context [17594333495296] => fail | _ => clear H end end; lia.
Local Ltac sh_rd_pkE :=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      match goal with
      | H : shz0 segs m ?P ?len |- _ =>
          lazymatch x with context [P] => idtac end; apply (sh0_rd segs m P len x H); lia_ndE
      end
  end.
Local Ltac sh_rd_pkbE :=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      match goal with
      | H : shz0 segs m ?P ?len |- _ =>
          lazymatch x with context [P] => idtac end; apply (sh0_rd segs m P len x H); lia_bandE
      end
  end.
Local Ltac rg_tailE := match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => side_closer end.
Local Ltac acc_oneE := symex_cbn; try symexF_acc; rg_tailE.
Local Ltac sok_preE := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac sok_oneE :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto; rg_tailE.
Local Ltac sto_fastE :=
  apply symex_store_ok;
  [ lia | lia | lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx; match goal with W : forall y, _ -> ?mm y <> None |- _ => apply W; clear - Hx; lia end ].
Local Ltac sto_bandE :=
  apply symex_store_ok;
  [ lia | lia | lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx; match goal with W : forall y, _ -> ?mm y <> None |- _ => apply W; lia_bandE end ].
Local Ltac sok_stoE :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]);
  first [ solve [sto_fastE] | solve [sto_bandE] | (symex_auto; rg_tailE) ].
Local Ltac fb_preE := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac fb_oneE := try exact I; try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto; rg_tailE.
Local Ltac vb_preE := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac vb_oneE := try exact I; symex_auto; rg_tailE.
Local Ltac scgE := symex_cbn; symex_auto; rg_tailE.
Local Ltac runp fuel dirs rds pins pv A :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBP in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs cbCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (cbF A) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac runp_open fuel dirs rds pins pv A :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBP in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs cbCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (cbF A) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

Local Ltac oth HFf :=
  rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold dsl_SIZE in *; lia | eapply sub_franges_mono; [exact HFf | lia | lia] ].
Local Ltac br_fwdF HB M HFf :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes ?M1 (zw ?a) ?bs =>
      br_fwdF HB M1 HFf;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          pose proof (BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a bs H1) as H2;
          specialize (H2 ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf)); clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.
Local Ltac br_stepF Hm HFf :=
  lazymatch type of Hm with
  | mstepsF _ _ _ (mkst _ _ ?M _) =>
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL ?M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          lazymatch M with
          | context [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.wbytes M1 (zw ?a) ?bs] =>
              let H2 := fresh "HBR" in
              pose proof (BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a bs H1) as H2;
              specialize (H2 ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf)); clear H1
          end
      end
  end.
Local Ltac wr_towerF MS MP MF :=
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in
              intros x Hx; rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [ apply MF; lia | apply MS; lia | apply MP; lia ]
            | lia | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
Local Ltac agF_tower :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; cbn; lia
            | rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatExec.length_Z_to_le_bytes; unfold CompressBlk6a_1.GIF;
              apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia ]);
  apply agree_out_refl.
Local Ltac eregs HR Hfr :=
  unfold CompressBlk6a_1.EREGS; repeat split;
  lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A; first [ reflexivity | f_equal; lia ] ]
  end.

Local Abbreviation FRMA := (CompressBlk6a_1.FRMA S sp).
Local Abbreviation EREGS := (CompressBlk6a_1.EREGS S sp LT).
Local Abbreviation PURE0 := (CompressBlk6a_1.PURE0 F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).

Let HB0 : BRm mem ds := CompressBlk6a_1.cba_br _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clearA mem := CompressBlk6a_1.cba_rod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSB : shbase_ok s6a_segs mem := CompressBlk6a_1.cba_SB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSS : shz0 s6a_segs mem S dsl_SIZE := CompressBlk6a_1.cba_SS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hret : ret_ok ra := CompressBlk6a_1.cba_ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.

Lemma pro_blkA_z : forall regs,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = zw S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = zw LT -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 12 = zw DT -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = zw sp -> sn = 0 ->
  exists R m1,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f_compress_block) : word) mem s6a_rom)
           (mkst R (if sn =? 0 then ((waddr! (AddrAS.f_compress_block + 0x9ec)) : word)
                    else ((waddr! (AddrAS.f_compress_block + 0xc8)) : word)) m1 s6a_rom)
    /\ CI m1 m1 ds /\ agree_out GIF mem m1 /\ FRMA m1 regs
    /\ (sn <> 0 -> KREGSA R 0) /\ EREGS R
    /\ (forall r : reg, reg_in r CLOBP = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof.
  intros regs P10 P11 P12 P2 SNZ.
  pose proof PURE0 as HP0. pose proof HB0 as HB. pose proof HRC0 as HRC.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  pose proof (dsl_sym_next _ _ _ _ _ _ _ _ Hsc) as Csn. dsred in Csn. unfold cell in Csn.
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP). unfold mapped, CB_FRAME6a in Hmapf, Hk, HsubF, HdS, HdP.
  unfold dsl_SIZE in HdS.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HAS5) as BS.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  assert (HSS' : shz0 s6a_segs mem S 5968) by exact HSS.
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + AddrAS.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAS.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + AddrAS.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof Hsn as Hsn'.
  pose proof (u64_range (getr regs 1)) as U1.
  pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19.
  pose proof (u64_range (getr regs 20)) as U20. pose proof (u64_range (getr regs 21)) as U21.
  pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24. pose proof (u64_range (getr regs 25)) as U25.
  pose proof (u64_range (getr regs 26)) as U26. pose proof (u64_range (getr regs 27)) as U27.
  assert (Q1 : getr regs 1 = zw (bv_unsigned (getr regs 1))) by (symmetry; apply zw_u).
  assert (Q8 : getr regs 8 = zw (bv_unsigned (getr regs 8))) by (symmetry; apply zw_u).
  assert (Q9 : getr regs 9 = zw (bv_unsigned (getr regs 9))) by (symmetry; apply zw_u).
  assert (Q18 : getr regs 18 = zw (bv_unsigned (getr regs 18))) by (symmetry; apply zw_u).
  assert (Q19 : getr regs 19 = zw (bv_unsigned (getr regs 19))) by (symmetry; apply zw_u).
  assert (Q20 : getr regs 20 = zw (bv_unsigned (getr regs 20))) by (symmetry; apply zw_u).
  assert (Q21 : getr regs 21 = zw (bv_unsigned (getr regs 21))) by (symmetry; apply zw_u).
  assert (Q22 : getr regs 22 = zw (bv_unsigned (getr regs 22))) by (symmetry; apply zw_u).
  assert (Q23 : getr regs 23 = zw (bv_unsigned (getr regs 23))) by (symmetry; apply zw_u).
  assert (Q24 : getr regs 24 = zw (bv_unsigned (getr regs 24))) by (symmetry; apply zw_u).
  assert (Q25 : getr regs 25 = zw (bv_unsigned (getr regs 25))) by (symmetry; apply zw_u).
  assert (Q26 : getr regs 26 = zw (bv_unsigned (getr regs 26))) by (symmetry; apply zw_u).
  assert (Q27 : getr regs 27 = zw (bv_unsigned (getr regs 27))) by (symmetry; apply zw_u).
  assert (P2' : getr regs 2 = zw (SP + 128)) by (rewrite P2; f_equal; lia).
  destruct (Z.eqb_spec sn 0) as [CZ|CZ].
  - Time runp_open 60%nat [false; true] [RVal (ELit AddrAS.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 42)]
        [(10, EVar 32); (11, EVar 37); (12, EVar 38); (2, EAdd (EVar 44) (ELit 128));
         (1, EVar 48); (8, EVar 49); (9, EVar 50); (18, EVar 51); (19, EVar 52); (20, EVar 53); (21, EVar 54);
         (22, EVar 55); (23, EVar 56); (24, EVar 57); (25, EVar 58); (26, EVar 59); (27, EVar 60)]
        [S; PB; 0; LB; 0; LT; DT; 0; 0; 0; sn; 0; SP; 0; 0; 0;
         bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9);
         bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20);
         bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23);
         bv_unsigned (getr regs 24); bv_unsigned (getr regs 25); bv_unsigned (getr regs 26);
         bv_unsigned (getr regs 27)] (ds_pending_buf ds).
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
    15-23: acc_oneE.
    6-14: acc_oneE.
    5: sok_preE.
    13-22: sok_oneE.
    5-12: sok_oneE.
    4: fb_preE.
    13-15: fb_oneE.
    11-12: fb_oneE.
    9-10: fb_oneE.
    7-8: fb_oneE.
    5-6: fb_oneE.
    4: fb_oneE.
    3: (sxF_vb; rg_tailE).
    2: (sxF_pins; rg_tailE).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    8-9: scgE.
    7: (symex_cbn; first [ solve [(lazymatch goal with |- ?G => symex_arith_prop G end); lia] | (symex_auto; rg_tailE) ]).
    5-6: scgE.
    4: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    2-3: scgE.
    1: (symex_cbn; first [ solve [(lazymatch goal with |- ?G => symex_arith_prop G end); lia] | (symex_auto; rg_tailE) ]).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    let H := fresh "HBR" in pose proof HB as H.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    lazymatch type of Hms with
    | mstepsF _ _ _ (mkst ?R _ ?M _) =>
        lazymatch goal with
        | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
            exists R, M; split; [exact Hms|]; clear Hms;
            split; [ split; [exact HB2 | split; [ | split; [exact HP0 | apply agree_out_refl]]] |]
        end
    end.
    1: apply (trees_rod_clearA_wr _ _ HRC); wr_towerF MS MP Hmapf.
    split; [agF_tower|].
    split.
    1: unfold CompressBlk6a_1.FRMA; repeat split.
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    split; [intros HH'; exfalso; exact (HH' CZ)|].
    split; [eregs HR Hfr | fr_weak Hfr].
  - exfalso. exact (CZ SNZ).
Qed.

Lemma pro_blkA_n : forall regs,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = zw S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = zw LT -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 12 = zw DT -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = zw sp -> sn <> 0 ->
  exists R m1,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f_compress_block) : word) mem s6a_rom)
           (mkst R (if sn =? 0 then ((waddr! (AddrAS.f_compress_block + 0x9ec)) : word)
                    else ((waddr! (AddrAS.f_compress_block + 0xc8)) : word)) m1 s6a_rom)
    /\ CI m1 m1 ds /\ agree_out GIF mem m1 /\ FRMA m1 regs
    /\ (sn <> 0 -> KREGSA R 0) /\ EREGS R
    /\ (forall r : reg, reg_in r CLOBP = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof.
  intros regs P10 P11 P12 P2 SNZ.
  pose proof PURE0 as HP0. pose proof HB0 as HB. pose proof HRC0 as HRC.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  pose proof (dsl_sym_next _ _ _ _ _ _ _ _ Hsc) as Csn. dsred in Csn. unfold cell in Csn.
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP). unfold mapped, CB_FRAME6a in Hmapf, Hk, HsubF, HdS, HdP.
  unfold dsl_SIZE in HdS.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HAS5) as BS.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  assert (HSS' : shz0 s6a_segs mem S 5968) by exact HSS.
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + AddrAS.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAS.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + AddrAS.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof Hsn as Hsn'.
  pose proof (u64_range (getr regs 1)) as U1.
  pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19.
  pose proof (u64_range (getr regs 20)) as U20. pose proof (u64_range (getr regs 21)) as U21.
  pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24. pose proof (u64_range (getr regs 25)) as U25.
  pose proof (u64_range (getr regs 26)) as U26. pose proof (u64_range (getr regs 27)) as U27.
  assert (Q1 : getr regs 1 = zw (bv_unsigned (getr regs 1))) by (symmetry; apply zw_u).
  assert (Q8 : getr regs 8 = zw (bv_unsigned (getr regs 8))) by (symmetry; apply zw_u).
  assert (Q9 : getr regs 9 = zw (bv_unsigned (getr regs 9))) by (symmetry; apply zw_u).
  assert (Q18 : getr regs 18 = zw (bv_unsigned (getr regs 18))) by (symmetry; apply zw_u).
  assert (Q19 : getr regs 19 = zw (bv_unsigned (getr regs 19))) by (symmetry; apply zw_u).
  assert (Q20 : getr regs 20 = zw (bv_unsigned (getr regs 20))) by (symmetry; apply zw_u).
  assert (Q21 : getr regs 21 = zw (bv_unsigned (getr regs 21))) by (symmetry; apply zw_u).
  assert (Q22 : getr regs 22 = zw (bv_unsigned (getr regs 22))) by (symmetry; apply zw_u).
  assert (Q23 : getr regs 23 = zw (bv_unsigned (getr regs 23))) by (symmetry; apply zw_u).
  assert (Q24 : getr regs 24 = zw (bv_unsigned (getr regs 24))) by (symmetry; apply zw_u).
  assert (Q25 : getr regs 25 = zw (bv_unsigned (getr regs 25))) by (symmetry; apply zw_u).
  assert (Q26 : getr regs 26 = zw (bv_unsigned (getr regs 26))) by (symmetry; apply zw_u).
  assert (Q27 : getr regs 27 = zw (bv_unsigned (getr regs 27))) by (symmetry; apply zw_u).
  assert (P2' : getr regs 2 = zw (SP + 128)) by (rewrite P2; f_equal; lia).
  destruct (Z.eqb_spec sn 0) as [CZ|CZ].
  - exfalso. exact (SNZ CZ).
  - Time runp_open 60%nat [false; false] [RVal (ELit AddrAS.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 42)]
        [(10, EVar 32); (11, EVar 37); (12, EVar 38); (2, EAdd (EVar 44) (ELit 128));
         (1, EVar 48); (8, EVar 49); (9, EVar 50); (18, EVar 51); (19, EVar 52); (20, EVar 53); (21, EVar 54);
         (22, EVar 55); (23, EVar 56); (24, EVar 57); (25, EVar 58); (26, EVar 59); (27, EVar 60)]
        [S; PB; 0; LB; 0; LT; DT; 0; 0; 0; sn; 0; SP; 0; 0; 0;
         bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9);
         bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20);
         bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23);
         bv_unsigned (getr regs 24); bv_unsigned (getr regs 25); bv_unsigned (getr regs 26);
         bv_unsigned (getr regs 27)] (ds_pending_buf ds).
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
    6-24: acc_oneE.
    5: sok_preE.
    14-23: sok_oneE.
    5-13: sok_oneE.
    4: fb_preE.
    13-15: fb_oneE.
    11-12: fb_oneE.
    9-10: fb_oneE.
    7-8: fb_oneE.
    5-6: fb_oneE.
    4: fb_oneE.
    3: (sxF_vb; rg_tailE).
    2: (sxF_pins; rg_tailE).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    5-9: scgE.
    4: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    1-3: scgE.
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    let H := fresh "HBR" in pose proof HB as H.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    br_stepF Hms HsubF.
    lazymatch type of Hms with
    | mstepsF _ _ _ (mkst ?R _ ?M _) =>
        lazymatch goal with
        | HB2 : BR _ _ _ _ _ _ _ _ _ M _ |- _ =>
            exists R, M; split; [exact Hms|]; clear Hms;
            split; [ split; [exact HB2 | split; [ | split; [exact HP0 | apply agree_out_refl]]] |]
        end
    end.
    1: apply (trees_rod_clearA_wr _ _ HRC); wr_towerF MS MP Hmapf.
    split; [agF_tower|].
    split.
    1: unfold CompressBlk6a_1.FRMA; repeat split.
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    try (lazymatch goal with |- cell _ _ _ _ _ => frame_cells end).
    split; [intros _; kregs HR Hfr|].
    split; [eregs HR Hfr | fr_weak Hfr].
Qed.

Lemma pro_blkA : forall regs,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 10 = zw S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 11 = zw LT -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 12 = zw DT -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs 2 = zw sp ->
  exists R m1,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f_compress_block) : word) mem s6a_rom)
           (mkst R (if sn =? 0 then ((waddr! (AddrAS.f_compress_block + 0x9ec)) : word)
                    else ((waddr! (AddrAS.f_compress_block + 0xc8)) : word)) m1 s6a_rom)
    /\ CI m1 m1 ds /\ agree_out GIF mem m1 /\ FRMA m1 regs
    /\ (sn <> 0 -> KREGSA R 0) /\ EREGS R
    /\ (forall r : reg, reg_in r CLOBP = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof.
  intros regs P10 P11 P12 P2.
  destruct (Z.eq_dec sn 0) as [CZ|CZ];
    [exact (pro_blkA_z regs P10 P11 P12 P2 CZ) | exact (pro_blkA_n regs P10 P11 P12 P2 CZ)].
Qed.

Local Ltac csave HR :=
  lazymatch goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; first [apply zw_u | f_equal; lia] end.
Local Ltac end_fin Hms HR Hfr HB HRC MS MP tst :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>

          let ER := fresh "ER" in
          assert (ER : zw (Z.land (bv_unsigned ra) (-2)) = ra)
            by (transitivity (v_jalr ra 0); [unfold v_jalr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.jalr_tgtZ; rewrite Z.add_0_r; reflexivity | exact Hret]);
          exists R, M; split; [rewrite <- ER; exact Hms|]; clear Hms;
          split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst|];
          split; [apply (trees_rod_clearA_wr _ _ HRC); wr_tower MS MP|];
          repeat split; first [ fr_weak Hfr | csave HR ]
      end
  end.

Lemma end_blkA_f : forall regs m1 m s regs0,
  CI m1 m s -> agree_out GIF mem m1 -> FRMA m regs0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 1 = ra ->
  sb_room PBL s (arr_get ldl 256) -> 0 <= arr_get ldl 256 <= 15 ->
  EREGS regs -> 16 - arr_get ldl 256 < ds_bi_valid s ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_compress_block + 0x9ec)) : word) m s6a_rom) (mkst R ra m' s6a_rom)
    /\ BRm m' (send_bits s (arr_get lfc 256) (arr_get ldl 256))
    /\ trees_rod_clearA m'
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = ra /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 8 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 9 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 18
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 19 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 20 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 21
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 22 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 23 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 24
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 25 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 26 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 27
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = zw sp
    /\ (forall r : reg, reg_in r CLOBP = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof.
  intros regs m1 m s regs0 (HB & HRC & HP & HAG) HAG0 HF P1 Hroom Vdl HE CF0.
  open_br HB HRC HP HAG HAG0.
  destruct HE as (P11 & P10 & P15 & P13 & P16 & P28 & P2).
  destruct HF as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27 & F16).
  rewrite P1 in F1.
  unfold cell in F1, F8, F9, F18, F19, F20, F21, F22, F23, F24, F25, F26, F27, F16.
  assert (Edl : pb ldl 256 = arr_get ldl 256) by (apply pb_small; lia).
  pose proof (Hlfc15 256 ltac:(lia)) as Vfc.
  assert (Efc : pb lfc 256 = arr_get lfc 256) by (apply pb_small; lia).
  pose proof HLT0 as (HLTa & HLTb). pose proof HPB0 as HPB0'.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HAS5) as BS. pose proof (CompressBlk6a_1.amem_bnd _ _ HAP) as BP.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HALT) as BL.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  pose proof HCF as (_ & _ & _ & HdS & HdP). unfold CB_FRAME6a, dsl_SIZE in HdS, HdP.
  pose proof (u64_range ra) as U1.
  pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  pose proof (u64_range (getr regs0 20)) as U20. pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25.
  pose proof (u64_range (getr regs0 26)) as U26. pose proof (u64_range (getr regs0 27)) as U27.
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - arr_get ldl 256) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - Time runp_open 200%nat [false; false; false; false; false; false; false; false; false; false; false; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 2 (ELit 256)); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0);
         RVal (EApp1 1 (ELit 256)); RVal (EVar 47);

         RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (EVar 32); RVal (EVar 33); RVal (ELit 0); RVal (ELit 0);
         RVal (EVar 48); RVal (EVar 49); RVal (EVar 50); RVal (EVar 51); RVal (EVar 52); RVal (EVar 53);
         RVal (EVar 54); RVal (EVar 55); RVal (EVar 56); RVal (EVar 57); RVal (EVar 58); RVal (EVar 59);
         RVal (EVar 60)]
        [(11, EVar 37); (10, EAdd (EVar 32) (ELit 5940)); (15, EAdd (EVar 32) (ELit 5936));
         (13, EAdd (EVar 32) (ELit 16)); (16, EAdd (EVar 32) (ELit 40)); (28, ELit 2147450880); (2, EVar 44)]
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; 0; 0; sn; 0; SP; 0; 0; ds_bi_buf s;
         bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9);
         bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20);
         bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23);
         bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26);
         bv_unsigned (getr regs0 27)] (ds_pending_buf s).
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
    34-47: acc_oneE.
    31-33: acc_oneE.
    28-30: acc_oneE.
    24-27: acc_oneE.
    22-23: acc_oneE.
    17-21: acc_oneE.
    16: acc_oneE.
    12-15: acc_oneE.
    10-11: acc_oneE.
    8-9: acc_oneE.
    7: acc_oneE.
    6: acc_oneE.
    5: sok_preE.
    17-21: sok_oneE.
    16: sok_stoE.
    15: sok_oneE.
    14: sok_stoE.
    13: sok_oneE.
    12: sok_stoE.
    11: sok_stoE.
    10: sok_stoE.
    9: sok_oneE.
    8: sok_stoE.
    7: sok_oneE.
    6: sok_stoE.
    5: sok_stoE.
    4: fb_preE.
    14-15: fb_oneE.
    13: fb_oneE.
    12: fb_oneE.
    11: fb_oneE.
    10: fb_oneE.
    9: fb_oneE.
    8: fb_oneE.
    7: fb_oneE.
    6: fb_oneE.
    5: fb_oneE.
    4: fb_oneE.
    3: (sxF_vb; rg_tailE).
    2: (sxF_pins; rg_tailE).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    40-52: scgE.
    39: (symex_cbn; first [ solve [(lazymatch goal with |- ?G => symex_arith_prop G end); lia] | (symex_auto; rg_tailE) ]).
    37-38: scgE.
    36: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    35: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    34: scgE.
    33: (symex_cbn; first [ solve [sh_rd_pkE] | solve [symex_read_auto] | (symex_auto; rg_tailE) ]).
    32: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    31: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    30: (symex_cbn; first [ solve [(lazymatch goal with |- ?G => symex_arith_prop G end); lia] | (symex_auto; rg_tailE) ]).
    29: scgE.
    28: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    27: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    26: scgE.
    25: (symex_cbn; first [ solve [sh_rd_pkE] | solve [symex_read_auto] | (symex_auto; rg_tailE) ]).
    24: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    19-23: scgE.
    18: (symex_cbn; first [ solve [sh_rd_pkE] | solve [symex_read_auto] | (symex_auto; rg_tailE) ]).
    17: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    16: scgE.
    15: (symex_cbn; first [ solve [sh_rd_pkE] | solve [symex_read_auto] | (symex_auto; rg_tailE) ]).
    14: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    13: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    11-12: scgE.
    10: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    9: (symex_cbn; first [ solve [sh_rd_pkE] | solve [symex_read_auto] | (symex_auto; rg_tailE) ]).
    7-8: scgE.
    6: (symex_cbn; first [ solve [sh_rd_pkE] | solve [symex_read_auto] | (symex_auto; rg_tailE) ]).
    5: scgE.
    4: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    3: (symex_cbn; first [ solve [sh_rd_pkE] | solve [symex_read_auto] | (symex_auto; rg_tailE) ]).
    2: scgE.
    1: (symex_cbn; first [ solve [sh_rd_pkE] | solve [symex_read_auto] | (symex_auto; rg_tailE) ]).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    end_fin Hms HR Hfr HB HRC MS MP ltac:(st_flushA).
  - exfalso. clear - CF CF0. lia.
Qed.

Lemma end_blkA_k : forall regs m1 m s regs0,
  CI m1 m s -> agree_out GIF mem m1 -> FRMA m regs0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 1 = ra ->
  sb_room PBL s (arr_get ldl 256) -> 0 <= arr_get ldl 256 <= 15 ->
  EREGS regs -> ds_bi_valid s <= 16 - arr_get ldl 256 ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_compress_block + 0x9ec)) : word) m s6a_rom) (mkst R ra m' s6a_rom)
    /\ BRm m' (send_bits s (arr_get lfc 256) (arr_get ldl 256))
    /\ trees_rod_clearA m'
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = ra /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 8 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 9 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 18
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 19 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 20 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 21
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 22 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 23 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 24
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 25 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 26 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 27
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = zw sp
    /\ (forall r : reg, reg_in r CLOBP = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof.
  intros regs m1 m s regs0 (HB & HRC & HP & HAG) HAG0 HF P1 Hroom Vdl HE CF0.
  open_br HB HRC HP HAG HAG0.
  destruct HE as (P11 & P10 & P15 & P13 & P16 & P28 & P2).
  destruct HF as (F1 & F8 & F9 & F18 & F19 & F20 & F21 & F22 & F23 & F24 & F25 & F26 & F27 & F16).
  rewrite P1 in F1.
  unfold cell in F1, F8, F9, F18, F19, F20, F21, F22, F23, F24, F25, F26, F27, F16.
  assert (Edl : pb ldl 256 = arr_get ldl 256) by (apply pb_small; lia).
  pose proof (Hlfc15 256 ltac:(lia)) as Vfc.
  assert (Efc : pb lfc 256 = arr_get lfc 256) by (apply pb_small; lia).
  pose proof HLT0 as (HLTa & HLTb). pose proof HPB0 as HPB0'.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HAS5) as BS. pose proof (CompressBlk6a_1.amem_bnd _ _ HAP) as BP.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HALT) as BL.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  pose proof HCF as (_ & _ & _ & HdS & HdP). unfold CB_FRAME6a, dsl_SIZE in HdS, HdP.
  pose proof (u64_range ra) as U1.
  pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  pose proof (u64_range (getr regs0 20)) as U20. pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25.
  pose proof (u64_range (getr regs0 26)) as U26. pose proof (u64_range (getr regs0 27)) as U27.
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - arr_get ldl 256) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - exfalso. clear - CF CF0. lia.
  - Time runp_open 200%nat [false; false; false; false; true; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 2 (ELit 256)); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0);
         RVal (EApp1 1 (ELit 256)); RVal (EVar 47);
         RVal (EVar 48); RVal (EVar 49); RVal (EVar 50); RVal (EVar 51); RVal (EVar 52); RVal (EVar 53);
         RVal (EVar 54); RVal (EVar 55); RVal (EVar 56); RVal (EVar 57); RVal (EVar 58); RVal (EVar 59);
         RVal (EVar 60)]
        [(11, EVar 37); (10, EAdd (EVar 32) (ELit 5940)); (15, EAdd (EVar 32) (ELit 5936));
         (13, EAdd (EVar 32) (ELit 16)); (16, EAdd (EVar 32) (ELit 40)); (28, ELit 2147450880); (2, EVar 44)]
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; 0; 0; sn; 0; SP; 0; 0; ds_bi_buf s;
         bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9);
         bv_unsigned (getr regs0 18); bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20);
         bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23);
         bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26);
         bv_unsigned (getr regs0 27)] (ds_pending_buf s).
    6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota).
    16-29: acc_oneE.
    12-15: acc_oneE.
    10-11: acc_oneE.
    8-9: acc_oneE.
    7: acc_oneE.
    6: acc_oneE.
    5: sok_preE.
    11-13: sok_oneE.
    10: sok_stoE.
    9: sok_oneE.
    8: sok_stoE.
    7: sok_oneE.
    6: sok_stoE.
    5: sok_stoE.
    4: fb_preE.
    14-15: fb_oneE.
    13: fb_oneE.
    12: fb_oneE.
    11: fb_oneE.
    10: fb_oneE.
    9: fb_oneE.
    8: fb_oneE.
    7: fb_oneE.
    6: fb_oneE.
    5: fb_oneE.
    4: fb_oneE.
    3: (sxF_vb; rg_tailE).
    2: (sxF_pins; rg_tailE).
    1: (unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]).
    17-29: scgE.
    16: (symex_cbn; first [ solve [(lazymatch goal with |- ?G => symex_arith_prop G end); lia] | (symex_auto; rg_tailE) ]).
    15: scgE.
    14: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    13: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    11-12: scgE.
    10: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    9: (symex_cbn; first [ solve [sh_rd_pkE] | solve [symex_read_auto] | (symex_auto; rg_tailE) ]).
    7-8: scgE.
    6: (symex_cbn; first [ solve [sh_rd_pkE] | solve [symex_read_auto] | (symex_auto; rg_tailE) ]).
    5: scgE.
    4: (symex_cbn; first [ solve [side_closer] | (symex_auto; rg_tailE) ]).
    3: (symex_cbn; first [ solve [sh_rd_pkE] | solve [symex_read_auto] | (symex_auto; rg_tailE) ]).
    2: scgE.
    1: (symex_cbn; first [ solve [sh_rd_pkE] | solve [symex_read_auto] | (symex_auto; rg_tailE) ]).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    end_fin Hms HR Hfr HB HRC MS MP ltac:(st_keep nf).
Qed.

Lemma end_blkA : forall regs m1 m s regs0,
  CI m1 m s -> agree_out GIF mem m1 -> FRMA m regs0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 1 = ra ->
  sb_room PBL s (arr_get ldl 256) -> 0 <= arr_get ldl 256 <= 15 ->
  EREGS regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAS.f_compress_block + 0x9ec)) : word) m s6a_rom) (mkst R ra m' s6a_rom)
    /\ BRm m' (send_bits s (arr_get lfc 256) (arr_get ldl 256))
    /\ trees_rod_clearA m'
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = ra /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 8 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 9 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 18
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 19 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 20 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 20 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 21
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 22 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 22 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 23 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 24
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 25 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 25 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 26 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs0 27
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = zw sp
    /\ (forall r : reg, reg_in r CLOBP = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr regs r).
Proof.
  intros regs m1 m s regs0 HCI HAG0 HF P1 Hroom Vdl HE.
  destruct (Z_lt_le_dec (16 - arr_get ldl 256) (ds_bi_valid s)) as [CF|CF];
    [exact (end_blkA_f regs m1 m s regs0 HCI HAG0 HF P1 Hroom Vdl HE CF)
    | exact (end_blkA_k regs m1 m s regs0 HCI HAG0 HF P1 Hroom Vdl HE CF)].
Qed.

End Walk.
End FXG.
