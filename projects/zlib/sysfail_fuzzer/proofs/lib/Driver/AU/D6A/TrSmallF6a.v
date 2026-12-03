(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require CalleeKits6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrSmall6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TrSmallApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TrAlign6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.J6A Require SymSplitF6a.    
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).    
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section WalkFBF.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation pend := (ds_pending ds).
Local Abbreviation bv := (ds_bi_valid ds).
Local Abbreviation bb := (ds_bi_buf ds).

Hypothesis Hret : ret_ok ra.
Hypothesis HLb : BRH F S p PBL.
Hypothesis HBR0 : BR6a F mem0 S p PBL mem ds.
Hypothesis Hbinv : BINV PBL ds.
Hypothesis Hroom : ds_pending (tr_flush_bits ds) <= PBL.
Hypothesis HUB : UBT S p.
Hypothesis HSB : shbase_ok s6a_segs mem.
Hypothesis HSS : shz0 s6a_segs mem S dsl_SIZE.
Hypothesis HSP : shz0 s6a_segs mem PB PBL.
Hypothesis HAS : amem_rng S dsl_SIZE.
Hypothesis HAP : amem_rng PB PBL.
Hypothesis HPBL : 0 < PBL.
Hypothesis HCF : call_frame F mem S PB PBL sp FB_FRAME6a.
Hypothesis HSPH : HIGHMEM_LO + FB_FRAME6a <= sp.
Hypothesis HSP47 : sp <= 2 ^ 47.
Hypothesis HRI : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).
Hypothesis HRF : rng RNG (sp - FB_FRAME6a) FB_FRAME6a.
Hypothesis HRS : rng RNG S dsl_SIZE.
Hypothesis HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)).
Hypothesis HRP : rng RNG PB PBL.
Hypothesis HRPs : rng RNG (shadow_of PB) (Z.of_nat (nshz PB PBL)).

Lemma HRF' : rng RNG (sp - 16) 16.
Proof. exact HRF. Qed.
Lemma HRS' : rng RNG S 5968.
Proof. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRSs]. Qed.
Lemma HRPd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof. pose proof HLb as (_ & HPB' & _). apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRPs]. Qed.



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
  first [ (keep_arith; repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ HRPd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ HRSd); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
      | context [p_pending_buf p] => acc_by HRP
      | context [S] => acc_by HRS'
      | _ => acc_by HRI
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc ].

Local Ltac run fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBA in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs bCA fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.



Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_open fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VBA in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    SymSplitF6a.symF_open s6a_segs bCA fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

 
Local Ltac br_fwdA HB M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes ?w ?v) =>
      br_fwdA HB M1;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          lazymatch a with
          | S + 40 => pose proof (BR_st_pending sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5936 => pose proof (BR_st_bi_buf sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5940 => pose proof (BR_st_bi_valid sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | _ + -8 =>
              pose proof (BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a (Z_to_le_bytes w v) H1
                            ltac:(lia) ltac:(rewrite length_Z_to_le_bytes; lia)
                            ltac:(rewrite length_Z_to_le_bytes; unfold dsl_SIZE in *; lia)
                            ltac:(rewrite length_Z_to_le_bytes; lia)
                            ltac:(rewrite length_Z_to_le_bytes; intros x Hx;
                                  match goal with Hs : sub_franges F _ 16 |- _ => apply Hs end; lia)) as H2
          | _ =>
              let Hi := fresh in
              let ty := constr:(0 <= a - p_pending_buf p < PBL) in
              assert (Hi : ty) by lia;
              pose proof (BR_st_pb sg AL AD AB F mem0 S p PBL HL M1 s1 a (a - p_pending_buf p) v H1 ltac:(lia) Hi) as H2;
              clear Hi
          end;
          clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.

Local Ltac br_finishA Hms P1 Hfr :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwdA HBR0 M;
      lazymatch goal with
      | HB : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [rewrite <- P1; exact Hms|];
          split; [eapply BR_eqst; [exact HB|] | ]
      end
  end.

Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end ]).
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

Theorem tr_flush_bits_runAF : forall regs,
  getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAUS.f__tr_flush_bits) : word) mem s6a_rom) (mkst R ra m' s6a_rom)
    /\ BR6a F mem0 S p PBL m' (tr_flush_bits ds)
    /\ (forall r : reg, reg_in r FB_CLOB6a = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P1 P2.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  pose proof Hbinv as (Hbv & Hbb & Hpend).
  open_ubt HUB.
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HBR0) as (_ & _ & _ & _ & _ & MS & MP & _). unfold mapped, dsl_SIZE in MS, MP.
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HBR0) as (C40 & C16 & C5936 & C5940 & Cpb).
  pose proof (cell2_hi_a _ _ _ _ C5936 ltac:(lia) ltac:(lia) ltac:(lia)) as Rhi.
  replace (S + 5936 + 1) with (S + 5937) in Rhi by lia.
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP). unfold mapped, FB_FRAME6a in Hmapf, Hk, HsubF, HdS, HdP.
  unfold FB_FRAME6a in HSPH.
  pose proof HAS as HAS'. pose proof HAP as HAP'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS', HAP', HSPH.
  assert (HSS' : shz0 s6a_segs mem S 5968) by exact HSS.
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + AddrAUS.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAUS.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + AddrAUS.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof C40 as R40. pose proof C16 as R16. pose proof C5936 as R5936. pose proof C5940 as R5940.
  unfold cell in R40, R16, R5936, R5940. unfold dsl_SIZE in HdS.
  assert (Hlo : 0 <= bb mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (Hhi : 0 <= bb / 256 < 256) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  unfold tr_flush_bits in *.
  destruct (Z.eq_dec bv 16) as [C1|C1].
  - pose proof Hroom as HR'. rewrite bi_flush_eq16 in HR' |- * by lia. unfold upd4 in HR'. cbn in HR'.
    run_open 120%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                 false; false; false; false; false; false]
        [RVal (ELit AddrAUS.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0); RVal (ELit 0);
         RVal (ELit 0); RVal (EVar 34); RVal (EVar 33); RVal (EVar 35); RVal (ELit 0); RFresh; RVal (ELit 0)]
        [(10, EVar 32); (2, EVar 37)] [S; PB; pend; bb; bv; sp] [bb / 256].
     
    

    6: SymSplitF6a.symF_cut_acc.
    5: SymSplitF6a.symF_cut_sok.
    4: (SymSplitF6a.symF_ob_fb; scm).
    3: (SymSplitF6a.symF_ob_vb; scm).
    2: (SymSplitF6a.symF_ob_pins; scm).
    1: SymSplitF6a.symF_cut_sc.
     
    93-99: (SymSplitF6a.symF_go; scm).
    86-92: (SymSplitF6a.symF_go; scm).
    79-85: (SymSplitF6a.symF_go; scm).
    72-78: (SymSplitF6a.symF_go; scm).
    66-71: (SymSplitF6a.symF_go; scm).
    61-65: (SymSplitF6a.symF_go; scm).
    56-60: (SymSplitF6a.symF_go; scm).
    48-55: (SymSplitF6a.symF_go; scm).
    40-47: (SymSplitF6a.symF_go; scm).
    32-39: (SymSplitF6a.symF_go; scm).
    24-31: (SymSplitF6a.symF_go; scm).
    16-23: (SymSplitF6a.symF_go; scm).
    8-15: (SymSplitF6a.symF_go; scm).
    1-7: (SymSplitF6a.symF_go; scm).
    symex_reg HR (2%bv : reg) as E2.
    br_finishA Hms P1 Hfr; [st_eq | reg_frame].
    + f_equal; [f_equal; [lia | symmetry; apply w8_land255_a] | lia | symmetry; apply w8_hi16_a; lia].
    + lia.
    + reflexivity.
    + reflexivity.
  - destruct (Z_le_gt_dec 8 bv) as [C2|C2].
    + pose proof Hroom as HR'. rewrite bi_flush_eq8 in HR' |- * by lia. unfold upd4 in HR'. cbn in HR'.
      run_open 120%nat [false; false; false; true; false; false; false; false; false; false; false; false; false; false;
                   false; false]
          [RVal (ELit AddrAUS.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0); RVal (ELit 0);
           RVal (ELit 0); RVal (EVar 34); RVal (EVar 33); RVal (EVar 35); RVal (ELit 0); RFresh]
          [(10, EVar 32); (2, EVar 37)] [S; PB; pend; bb; bv; sp] [bb / 256].
       
       
      6: (SymSplitF6a.symF_ob_acc; scm).
      5: SymSplitF6a.symF_cut_sok.
      4: (SymSplitF6a.symF_ob_fb; scm).
      3: (SymSplitF6a.symF_ob_vb; scm).
      2: (SymSplitF6a.symF_ob_pins; scm).
      1: SymSplitF6a.symF_cut_sc.
       
      51-57: (SymSplitF6a.symF_go; scm).
      44-50: (SymSplitF6a.symF_go; scm).
      36-43: (SymSplitF6a.symF_go; scm).
      28-35: (SymSplitF6a.symF_go; scm).
      20-27: (SymSplitF6a.symF_go; scm).
      12-19: (SymSplitF6a.symF_go; scm).
      6-11: (SymSplitF6a.symF_go; scm).
      1-5: (SymSplitF6a.symF_go; scm).
      symex_reg HR (2%bv : reg) as E2.
      br_finishA Hms P1 Hfr; [st_eq | reg_frame].
      * f_equal. lia.
      * reflexivity.
      * rewrite shr8_div_a by lia. apply Z.mod_small. lia.
      * rewrite szwrap_small by lia. lia.
    + rewrite bi_flush_eq0 by lia. rewrite upd4_self.
      run 120%nat [false; false; false; true; true]
          [RVal (ELit AddrAUS.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 36)]
          [(10, EVar 32); (2, EVar 37)] [S; 0; pend; bb; bv; sp] NoVals.
      symex_reg HR (2%bv : reg) as E2.
      br_finishA Hms P1 Hfr; [reflexivity | reg_frame].
Qed.

End WalkFBF.

Theorem tr_flush_bits_run6aF_ok : tr_flush_bits_run6aF.
Proof.
  unfold tr_flush_bits_run6aF, A6A_TR_FLUSH_BITS. intros.
  replace (zw AddrAUS.f__tr_flush_bits) with ((waddr! AddrAUS.f__tr_flush_bits) : word) by (apply bv_eq; reflexivity).
  eapply tr_flush_bits_runAF; eassumption.
Qed.

End FXG.
