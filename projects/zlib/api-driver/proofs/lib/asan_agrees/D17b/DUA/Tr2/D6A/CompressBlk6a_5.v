(* reloc14 bd8ac506e81a26f7b94b721e3ee4a7d3 *)
(* assembled by                *)
(* unit-d            (ASan trees.c): compress_block on the dsl ASan image, part 5: the prologue and END_BLOCK's send with the epilogue.
   r1 (unit-d, S17): the shadow base's GOT slot / variable through AddrA's names (the same numerals at set 16), not
   typed. REPLACE on df1edb87. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import CompressBlk6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a TreesApi6a TrApi6a ShadowE1 ShadowSym TrSmall6a TreesRod6a TreesRodA6a TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TrAlign6a CompressBlk6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import BuildTreeLib.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*      step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* the sites' stops: the loop head, END_BLOCK, the literal and match entries, after each bi_valid store, and the
   distance code's table index *)
Definition cbCA : cfg :=
  CFG FBc [] [EVar 1%nat]
      [(addr! (AddrA.f_compress_block + 0xc8)); (addr! (AddrA.f_compress_block + 0x9ec));
       (addr! (AddrA.f_compress_block + 0x26c)); (addr! (AddrA.f_compress_block + 0x148));
       (addr! (AddrA.f_compress_block + 0x740)); (addr! (AddrA.f_compress_block + 0x384));
       (addr! (AddrA.f_compress_block + 0x4c8)); (addr! (AddrA.f_compress_block + 0x4dc));
       (addr! (AddrA.f_compress_block + 0x60c))] [].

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
Let HRI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) := CompressBlk6a_1.cba_RI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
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
Local Abbreviation cbF := (CompressBlk6u_1.cbF lfc ldl dfc ddl).
Local Abbreviation SHM_of := (CompressBlk6a_1.SHM_of F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation agree_GIF_GI := (CompressBlk6a_1.agree_GIF_GI F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation PURE_send := (CompressBlk6a_1.PURE_send F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).

(* the footprint: each object, and each object's shadow in the division form the checks compute *)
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
Lemma HRTABd : rng RNG (addr! (shadow_of AddrA.d__dist_code)) 425.
Proof. exact HRTAB. Qed.
Lemma HAS5 : amem_rng S 5968.
Proof. exact HAS. Qed.
(* the frame, in high memory *)
Lemma HAF : amem_rng (sp - 128) 128.
Proof. pose proof HSPH. pose proof HSP47. unfold amem_rng, SHB, HIGHMEM_LO, CB_FRAME6a in *. lia. Qed.
(* the static tables, _dist_code through base_dist's redzone *)
Lemma HATAB : amem_rng AddrA.d__dist_code 3392.
Proof. unfold amem_rng, SHB, HIGHMEM_LO. lia. Qed.
(* symex folds a table's shadow address (A + 4 i) / 8 into (A / 4 + i) / 2: back to the division by 8 *)
Lemma div2_as_div8 : forall X, X / 2 ^ 1 = (X * 4) / 2 ^ 3.
Proof. intros X. change (2 ^ 1) with 2. change (2 ^ 3) with (2 * 4). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.
Lemma div4_as_div8 : forall X, X / 2 ^ 2 = (X * 2) / 2 ^ 3.
Proof. intros X. change (2 ^ 2) with 4. change (2 ^ 3) with (4 * 2). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.

Local Ltac nf := cbn [CompressBlk6u_1.cbF].
(*          (    , proof only; the keep_arith idea of            's                ): keep only the Z-arithmetic
   facts before a whole-context Z.div_mod_to_equations. The 11-15 tactics stay as the fallback of each first [..]. *)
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

(* a shadow byte of one object apart from a store into another (sh_sep's match cannot take one range twice) *)
Local Ltac sepA :=
  first [ apply (sh_apart_sub S 5968 S 5968 _ _ _ HAS5 HAS5); lia
        | apply (sh_apart_sub (p_pending_buf p) PBL S 5968 _ _ _ HAP HAS5); lia
        | apply (sh_apart_sub S 5968 (p_pending_buf p) PBL _ _ _ HAS5 HAP); lia
        | apply (sh_apart_sub (p_pending_buf p) PBL (p_pending_buf p) PBL _ _ _ HAP HAP); lia
        | apply (sh_apart_sub LT 1144 S 5968 _ _ _ HALT HAS5); lia
        | apply (sh_apart_sub LT 1144 (p_pending_buf p) PBL _ _ _ HALT HAP); lia
        | apply (sh_apart_sub DT 120 S 5968 _ _ _ HADT HAS5); lia
        | apply (sh_apart_sub DT 120 (p_pending_buf p) PBL _ _ _ HADT HAP); lia
        | apply (sh_apart_sub AddrA.d__dist_code 3392 S 5968 _ _ _ HATAB HAS5); lia
        | apply (sh_apart_sub AddrA.d__dist_code 3392 (p_pending_buf p) PBL _ _ _ HATAB HAP); lia
        | apply (sh_apart_sub S 5968 (sp - 128) 128 _ _ _ HAS5 HAF); lia ].

(* by the goal's shape: an access, a shadow read, a cell read, a pin, a shadow byte apart from a store, a bound *)
Local Ltac side_closer :=
  try solve [ lazymatch goal with
    | |- acc_in _ _ => symexF_acc
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 3 + 2147450880)) 1 = Some bs /\ _ => nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 1 + 2147450880)) 1 = Some bs /\ _ => rewrite div2_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 2 + 2147450880)) 1 = Some bs /\ _ => rewrite div4_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ _ _ = Some bs /\ _ => first [ nf; cb_read | nf; symex_read_auto ]
    | |- getr ?rs ?r = zw _ =>
        match goal with H : getr rs r = zw _ |- _ =>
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

(* U's open_br, with the shadow facts (SHM) and every cell in rdn form (the read hook is sh_rd) *)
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
              intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [ apply MS; lia | apply MP; lia ]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold CompressBlk6a_1.GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold CompressBlk6a_1.KREGSA, CompressBlk6a_1.EREGS; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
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
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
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
(* the ASan forms: subw's shift amount is sign-extended (szwrap 32), so strip it before srl_eq64' (apply would otherwise
   unfold szwrap trying to match 0 - bv + 16) *)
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

(* the prologue and the epilogue also move sp *)
Definition CLOBP : list reg := 2%bv :: CompressBlk6a_1.CLOBI.
(* the bounds with the thirteen saved registers' slots (48 - 60) *)
Definition VBP : bounds := VB ++ [(59%nat, 2 ^ 64); (60%nat, 2 ^ 64)].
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

(* U's br_fwdF: BR across stores outside the state and the pending buffer (the frame) *)
Local Ltac oth HFf :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold dsl_SIZE in *; lia | eapply sub_franges_mono; [exact HFf | lia | lia] ].
Local Ltac br_fwdF HB M HFf :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      br_fwdF HB M1 HFf;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          pose proof (BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a bs H1) as H2;
          specialize (H2 ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf)); clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.
Local Ltac wr_towerF MS MP MF :=
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in
              intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [ apply MS; lia | apply MP; lia | apply MF; lia ]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
Local Ltac agF_tower :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold CompressBlk6a_1.GIF;
              apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia ]);
  apply agree_out_refl.
Local Ltac eregs HR Hfr :=
  unfold CompressBlk6a_1.EREGS; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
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

(* ---- the prologue: the frame (ra, s0 - s11 and S), the shadow base, sym_next's shadow check and load; to the loop
   head (+0xc8) with the loop's registers, or to END_BLOCK's send (+0x9ec) when sym_next = 0 ---- *)
Lemma pro_blkA : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw LT -> getr regs 12 = zw DT -> getr regs 2 = zw sp ->
  exists R m1,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_compress_block) : word) mem s6a_rom)
           (mkst R (if sn =? 0 then ((waddr! (AddrA.f_compress_block + 0x9ec)) : word)
                    else ((waddr! (AddrA.f_compress_block + 0xc8)) : word)) m1 s6a_rom)
    /\ CI m1 m1 ds /\ agree_out GIF mem m1 /\ FRMA m1 regs
    /\ (sn <> 0 -> KREGSA R 0) /\ EREGS R
    /\ (forall r : reg, reg_in r CLOBP = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P11 P12 P2.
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
  assert (G1' : rdn s6a_segs mem (zw (0 + AddrA.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrA.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + AddrA.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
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
  - Time runp 60%nat [false; true] [RVal (ELit AddrA.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 42)]
        [(10, EVar 32); (11, EVar 37); (12, EVar 38); (2, EAdd (EVar 44) (ELit 128));
         (1, EVar 48); (8, EVar 49); (9, EVar 50); (18, EVar 51); (19, EVar 52); (20, EVar 53); (21, EVar 54);
         (22, EVar 55); (23, EVar 56); (24, EVar 57); (25, EVar 58); (26, EVar 59); (27, EVar 60)]
        [S; PB; 0; LB; 0; LT; DT; 0; 0; 0; sn; 0; SP; 0; 0; 0;
         bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9);
         bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20);
         bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23);
         bv_unsigned (getr regs 24); bv_unsigned (getr regs 25); bv_unsigned (getr regs 26);
         bv_unsigned (getr regs 27)] (ds_pending_buf ds).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    lazymatch type of Hms with
    | mstepsF _ _ _ (mkst ?R _ ?M _) => br_fwdF HB M HsubF
    end.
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
  - Time runp 60%nat [false; false] [RVal (ELit AddrA.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 42)]
        [(10, EVar 32); (11, EVar 37); (12, EVar 38); (2, EAdd (EVar 44) (ELit 128));
         (1, EVar 48); (8, EVar 49); (9, EVar 50); (18, EVar 51); (19, EVar 52); (20, EVar 53); (21, EVar 54);
         (22, EVar 55); (23, EVar 56); (24, EVar 57); (25, EVar 58); (26, EVar 59); (27, EVar 60)]
        [S; PB; 0; LB; 0; LT; DT; 0; 0; 0; sn; 0; SP; 0; 0; 0;
         bv_unsigned (getr regs 1); bv_unsigned (getr regs 8); bv_unsigned (getr regs 9);
         bv_unsigned (getr regs 18); bv_unsigned (getr regs 19); bv_unsigned (getr regs 20);
         bv_unsigned (getr regs 21); bv_unsigned (getr regs 22); bv_unsigned (getr regs 23);
         bv_unsigned (getr regs 24); bv_unsigned (getr regs 25); bv_unsigned (getr regs 26);
         bv_unsigned (getr regs 27)] (ds_pending_buf ds).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    lazymatch type of Hms with
    | mstepsF _ _ _ (mkst ?R _ ?M _) => br_fwdF HB M HsubF
    end.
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

Local Ltac csave HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; first [apply zw_u | f_equal; lia] end.
Local Ltac end_fin Hms HR Hfr HB HRC MS MP tst :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          (* ret masks bit 0: ret_ok says that leaves ra *)
          let ER := fresh "ER" in
          assert (ER : zw (Z.land (bv_unsigned ra) (-2)) = ra)
            by (transitivity (v_jalr ra 0); [unfold v_jalr, jalr_tgtZ; rewrite Z.add_0_r; reflexivity | exact Hret]);
          exists R, M; split; [rewrite <- ER; exact Hms|]; clear Hms;
          split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst|];
          split; [apply (trees_rod_clearA_wr _ _ HRC); wr_tower MS MP|];
          repeat split; first [ fr_weak Hfr | csave HR ]
      end
  end.

(* ---- END_BLOCK's send (lfc[256], ldl[256]) at +0x9ec, then the epilogue: the thirteen saves reloaded, ret ---- *)
Lemma end_blkA : forall regs m1 m s regs0,
  CI m1 m s -> agree_out GIF mem m1 -> FRMA m regs0 -> getr regs0 1 = ra ->
  sb_room PBL s (arr_get ldl 256) -> 0 <= arr_get ldl 256 <= 15 ->
  EREGS regs ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_compress_block + 0x9ec)) : word) m s6a_rom) (mkst R ra m' s6a_rom)
    /\ BRm m' (send_bits s (arr_get lfc 256) (arr_get ldl 256))
    /\ trees_rod_clearA m'
    /\ getr R 1 = ra /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18
    /\ getr R 19 = getr regs0 19 /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21
    /\ getr R 22 = getr regs0 22 /\ getr R 23 = getr regs0 23 /\ getr R 24 = getr regs0 24
    /\ getr R 25 = getr regs0 25 /\ getr R 26 = getr regs0 26 /\ getr R 27 = getr regs0 27
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r CLOBP = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m s regs0 (HB & HRC & HP & HAG) HAG0 HF P1 Hroom Vdl HE.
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
  - Time runp 200%nat [false; false; false; false; false; false; false; false; false; false; false; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 2 (ELit 256)); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0);
         RVal (EApp1 1 (ELit 256)); RVal (EVar 47);
         (* a re-read of a cell the run already read is forwarded: S + 16, bi_valid and the two shadow bytes *)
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
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    end_fin Hms HR Hfr HB HRC MS MP ltac:(st_flushA).
  - Time runp 200%nat [false; false; false; false; true; false]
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
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    end_fin Hms HR Hfr HB HRC MS MP ltac:(st_keep nf).
Qed.

End Walk.
End FXG.
