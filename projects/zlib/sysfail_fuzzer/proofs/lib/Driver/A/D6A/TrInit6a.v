(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Tree Require Result.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require CalleeKits6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrSmall6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import TrInitApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require TrAlign6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DKBase6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require InitBlk6a.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require TrSmall6u.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section WalkTI.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).

Hypothesis Hret : ret_ok ra.
Hypothesis HLb : BRH F S p PBL.
Hypothesis HFS : sub_franges F S dsl_SIZE.
Hypothesis HUB : UBT S p.
Hypothesis HBI : BRi6a F mem0 S p PBL mem ds.
Hypothesis HSB : shbase_ok s6a_segs mem.
Hypothesis HSS : shz0 s6a_segs mem S dsl_SIZE.
Hypothesis HAS : amem_rng S dsl_SIZE.
Hypothesis HCF : call_frame F mem S PB PBL sp TI_FRAME6a.
Hypothesis HSPH : HIGHMEM_LO + TI_FRAME6a <= sp.
Hypothesis HSP47 : sp <= 2 ^ 47.
Hypothesis HRI : rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo).
Hypothesis HRF : rng RNG (sp - TI_FRAME6a) TI_FRAME6a.
Hypothesis HRS : rng RNG S dsl_SIZE.
Hypothesis HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)).

Lemma HRF' : rng RNG (sp - 16) 16.
Proof. exact HRF. Qed.
Lemma HRS' : rng RNG S 5968.
Proof. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRSs]. Qed.

 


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
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) => eapply (rng_acc_litZ _ _ _ _ _ _ HRSd); [reflexivity | lia | div_lia0]
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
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

Definition tiC : cfg := CFG [] [] [EVar 1%nat] [(addr! AddrAS.f_init_block)] [].
Definition tiVB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63)].

Local Ltac run fuel dirs rds pins pv rv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in tiVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs tiC fuel dirs rdv pinsv vbv NoRegions pv rv F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.


 
Local Ltac kof o :=
  lazymatch o with
  | 2904 => constr:(37%nat) | 2920 => constr:(39%nat) | 2928 => constr:(40%nat)
  | 2944 => constr:(42%nat) | 2952 => constr:(43%nat) | 2968 => constr:(45%nat)
  | 5936 => constr:(56%nat) | 5940 => constr:(57%nat)
  end.
Local Ltac fw_tower Hf M :=
  lazymatch M with
  | wbytes ?M1 (zw (S + 5944)) (Z_to_le_bytes ?w ?v) =>
       
      fw_tower Hf M1;
      lazymatch goal with
      | H1 : fields s6a_segs M1 S dsl_layout ?vs |- _ =>
          let H2 := fresh "HF" in
          pose proof (DSLayout.fields_write_gap s6a_segs M1 S dsl_layout vs dsl_SIZE 5944 (Z_to_le_bytes w v) H1
                        dsl_layout_within ltac:(vm_compute; reflexivity) ltac:(lia) ltac:(unfold dsl_SIZE; lia) ltac:(lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; lia)) as H2;
          clear H1
      end
  | wbytes ?M1 (zw (S + ?o)) (Z_to_le_bytes ?w ?v) =>
      fw_tower Hf M1;
      lazymatch goal with
      | H1 : fields s6a_segs M1 S dsl_layout ?vs |- _ =>
          let k := kof o in
          let H2 := fresh "HF" in
          pose proof (fields_write_field s6a_segs M1 S dsl_layout vs dsl_SIZE k o w v H1 eq_refl
                        ltac:(vm_compute; reflexivity) dsl_layout_within ltac:(lia) ltac:(unfold dsl_SIZE; lia)) as H2;
          clear H1
      end
  | wbytes ?M1 (zw ?a) ?bs =>
      fw_tower Hf M1;
      lazymatch goal with
      | H1 : fields s6a_segs M1 S dsl_layout ?vs |- _ =>
          let H2 := fresh "HF" in
          pose proof (fields_write_other s6a_segs M1 S dsl_layout vs dsl_SIZE a bs H1 dsl_layout_within
                        ltac:(lia) ltac:(unfold dsl_SIZE; lia) ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HF" in pose proof Hf as H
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
Local Ltac lreg HR :=
  let A := fresh "A" in
  lazymatch goal with |- getr ?R ?r = _ =>
    symex_reg HR r as A; rewrite A;
    first [reflexivity | assumption | f_equal; lia | rewrite zw_u; reflexivity | rewrite zw_u; assumption]
  end.

 
Lemma ti_proA : forall regs,
  getr regs 10 = zw S -> getr regs 1 = ra -> getr regs 2 = zw sp ->
  exists R m1,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAS.f__tr_init) : word) mem s6a_rom)
            (mkst R ((waddr! AddrAS.f_init_block) : word) m1 s6a_rom)
    /\ BR6a F mem0 S p PBL m1 (set_bi_valid (set_bi_buf ds 0) 0)
    /\ getr R 10 = zw S /\ getr R 1 = ra /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r TreesApiF6a.IB_CLOB6a = false -> getr R r = getr regs r)
    /\ agree_out [(S, 5968); (sp - 16, 16)] mem m1 /\ (forall x, mem x <> None -> m1 x <> None).
Proof.
  intros regs P10 P1 P2.
  pose proof HLb as HL'. destruct HL' as (HS' & HPB & HD & _). unfold dsl_SIZE in HS', HD.
  open_ubt HUB.
  destruct HBI as ((d & Hf) & Harr & HLn & Cpb & Hlen & Hag & HmS & HmP & Hgr).
  pose proof HmS as MS. unfold mapped, dsl_SIZE in MS.
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP). unfold mapped, TI_FRAME6a in Hmapf, Hk, HsubF, HdS, HdP.
  unfold TI_FRAME6a in HSPH. unfold dsl_SIZE in HdS.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS', HSPH.
  assert (HSS' : shz0 s6a_segs mem S 5968) by exact HSS.
  destruct (shbase_cells s6a_segs mem HSB) as (G1 & G2). unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  assert (G1' : rdn s6a_segs mem (zw (0 + AddrAS.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 AddrAS.d___asan_shadow_memory_dynamic_address)) by exact G1.
  assert (G2' : rdn s6a_segs mem (zw (0 + AddrAS.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  

  run 84%nat [false; false; false; false; false; false; false; false; false]
      [RVal (ELit AddrAS.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
       RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)]
      [(10, EVar 32); (2, EVar 33)] [S; sp] NoVals.
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      assert (Q10 : getr R 10 = zw S) by lreg HR;
      assert (Q1 : getr R 1 = ra) by lreg HR;
      assert (Q2 : getr R 2 = zw sp) by lreg HR;
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [| split; [exact Q10 | split; [exact Q1 | split; [exact Q2 | split; [reg_frame | split]]]]];
      [fw_tower Hf M | |]
  end;
  [ | repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; lia
                                     | first [apply sub_franges_here; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; lia
                                             | apply sub_franges_later; apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]]);
      apply agree_out_refl
    | intros x Hx; repeat apply wbytes_grows; exact Hx ].
  lazymatch goal with H1 : fields s6a_segs ?M S dsl_layout ?vs |- BR _ _ _ _ _ _ _ _ _ ?M2 ?s1 =>
    assert (Ev : vs = dsR_vals6a s1 p S)
      by (destruct d as [[[[[d1 d2] d3] d4] d5] d6]; unfold dvals6a, Tree.Result.initial_values, dsl_vals; cbn [list_upd]; dsred; reflexivity);
    rewrite Ev in H1
  end.
  unfold BR. split; [eassumption|].
  split.
  { change (dsl_arrays s6a_segs ?M S (set_bi_valid (set_bi_buf ds 0) 0)) with (dsl_arrays s6a_segs M S ds).
    repeat (apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; [| lia | lia | lia | cbn; lia | cbn; lia]).
    exact Harr. }
  split; [unfold tree_lens in *; dsred; exact HLn|].
  split.
  { dsred. repeat (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]).
    exact Cpb. }
  split; [dsred; exact Hlen|].
  split.
  { repeat (apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes;
            [| lia | cbn; lia | intros x Hx; first [apply HFS; unfold dsl_SIZE; cbn in Hx; lia | apply HsubF; cbn in Hx; lia]]).
    exact Hag. }
  split; [repeat apply mapped_wbytes; exact HmS|]. split; [repeat apply mapped_wbytes; exact HmP|].
  intros x Hx. repeat apply wbytes_grows. exact (Hgr x Hx).
Qed.

End WalkTI.



Theorem tr_init_run6aF_ok : TreesApiF6a.tr_init_run6aF.
Proof.
  unfold TreesApiF6a.tr_init_run6aF.
  intros RNG F mem0 mem S p PBL ds ra regs sp AMEMSET HLb HFS Hret HBI HUB HSB HSS HAS HRWS HNI HCF HSPH HSP47
         HRT HMI HSTK P10 P1 P2 HRI HRF HRS HRSs HWSR.
  unfold A6A_TR_INIT. replace (zw AddrAS.f__tr_init) with ((waddr! AddrAS.f__tr_init) : word) by (apply bv_eq; reflexivity).
  pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'.
  pose proof HCF as (Hk & HsubF & Hmapf & HdS & HdP).
  unfold mapped, IB_FRAME6a, Callee6a.AM_STK, dsl_SIZE in Hk, HsubF, Hmapf, HdS, HdP.
  pose proof HSPH as HSPH'. unfold IB_FRAME6a, Callee6a.AM_STK, HIGHMEM_LO in HSPH'.
  pose proof HAS as HAS'. unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in HAS'.
   
  assert (HCF16 : call_frame F mem S (p_pending_buf p) PBL sp TI_FRAME6a).
  { unfold call_frame, TI_FRAME6a. split; [lia|]. split; [intros x Hx; apply HsubF; lia|].
    split; [intros x Hx; apply Hmapf; lia|]. unfold dsl_SIZE. split; lia. }
  assert (HSPH16 : HIGHMEM_LO + TI_FRAME6a <= sp) by (unfold TI_FRAME6a, HIGHMEM_LO; lia).
  assert (HRF16 : rng RNG (sp - TI_FRAME6a) TI_FRAME6a).
  { eapply rng_sub; [exact HRF | unfold TI_FRAME6a, IB_FRAME6a, Callee6a.AM_STK; lia | unfold TI_FRAME6a, IB_FRAME6a, Callee6a.AM_STK; lia]. }
  edestruct (ti_proA F mem0 mem S p PBL ds ra sp RNG) with (regs := regs)
    as (R1 & m1 & Hms1 & HB1 & Q10 & Q1 & Q2 & HF1 & Hag & HGR); try eassumption.
   
  assert (GAPP : forall x, in_franges [(S, 5968); (sp - 16, 16)] x -> x < SHB \/ HIGHMEM_LO <= x).
  { intros x [H|[H|[]]]; unfold SHB, HIGHMEM_LO; lia. }
  assert (GIMG : forall x, in_franges [(S, 5968); (sp - 16, 16)] x -> ~ (DKBase6a.IMG6A_LO <= x < DKBase6a.IMG6A_HI)).
  { intros x [H|[H|[]]]; [apply HNI; unfold dsl_SIZE; lia | unfold DKBase6a.IMG6A_LO, DKBase6a.IMG6A_HI; lia]. }
  destruct HBI as (_ & _ & _ & _ & _ & _ & HMS0 & _ & _).
  assert (GMAP : forall x : word, in_franges [(S, 5968); (sp - 16, 16)] (bv_unsigned x) -> mem x <> None).
  { intros x [H|[H|[]]]; [apply HMS0; unfold dsl_SIZE; lia | apply Hmapf; lia]. }
  pose proof (DeflKitA6a.rt_cellsA_agree _ mem m1 HRT Hag GIMG) as RT1.
  pose proof (InitBlk6a.mem_inv_agreeA _ mem m1 HMI Hag GMAP) as MI1.
  assert (STK1 : StackA.stk_shz0 s6a_segs m1 (sp - 16) Callee6a.AM_STK).
  { eapply (stk_shz0_agree s6a_segs _ mem m1); [exact Hag | | exact HSTK].
    apply DeflKitA6a.nogap_apart_shadow; [exact GAPP | unfold Callee6a.AM_STK; lia..]. }
  assert (SS1 : shz0 s6a_segs m1 S dsl_SIZE).
  { eapply (shz0_agree s6a_segs _ mem m1); [exact Hag | | exact HSS].
    apply DeflKitA6a.nogap_apart_shadow; [exact GAPP | unfold dsl_SIZE; lia..]. }
  pose proof (DeflKitA6a.rwin_agree _ mem m1 S dsl_SIZE HRWS Hag GAPP) as RW1.
  assert (HCF1 : call_frame F m1 S (p_pending_buf p) PBL sp IB_FRAME6a).
  { pose proof HCF as (A1 & A2 & _ & A4 & A5). split; [exact A1|]. split; [exact A2|].
    split; [intros x Hx; apply HGR; apply Hmapf; unfold IB_FRAME6a, Callee6a.AM_STK in Hx; lia|]. split; assumption. }
  destruct (InitBlk6a.init_block_run6aF_ok RNG F mem0 m1 S p PBL (set_bi_valid (set_bi_buf ds 0) 0) ra R1 sp AMEMSET
              HLb HFS Hret HB1 HUB (proj1 RT1) SS1 HAS RW1 HNI HCF1 HSPH HSP47 RT1 MI1 STK1 Q10 Q1 Q2
              HRI HRF HRS HRSs HWSR) as (R2 & m2 & Hms2 & HB2 & HST2 & HF2).
  unfold A6A_INIT_BLOCK in Hms2. replace (zw AddrAS.f_init_block) with ((waddr! AddrAS.f_init_block) : word) in Hms2
    by (apply bv_eq; reflexivity).
  exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
  split; [rewrite TrSmall6u.tr_init_eq6; exact HB2|]. split; [exact HST2|].
  intros r Hr. rewrite (HF2 r Hr). exact (HF1 r Hr).
Qed.
End FXG.
