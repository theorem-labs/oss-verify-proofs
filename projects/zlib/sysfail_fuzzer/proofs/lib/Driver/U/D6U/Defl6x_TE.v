(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate Defl6x_TE to the zlib scripted driver library. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_5b_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflateHdr3
  RefDeflateHdr4 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateSetters DslModelEq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import CalleeKits6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TreesRod6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TreesApi6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TrApi6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflBlkApi6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflKit6u DeflKit6uE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FlushPend6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflSlow6u_8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflSlow6u_9. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6uApi. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_1 Defl6u_1E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_4b. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6g_M. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_calls Defl6u_callsE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TrAlign6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6h_M. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6w_1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6w_2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6w_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6u_E8M Defl6u_E8ME Defl6x_1 Defl6x_1E Defl6x_2 Defl6x_2E Defl6x_3 Defl6x_3E Defl6x_H Defl6x_HE Defl6x_M Defl6x_ME Defl6xApi Defl6xApiE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6x_G. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6x_B.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6x_T0 Defl6x_T0E.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6x_T.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
 
 

Local Ltac rcin := cbn; repeat (first [left; reflexivity | right]).

 
Lemma rcells_bndE : forall o w, In (o, w) Defl6x_1E.gzx_rcellsE -> 0 <= o /\ o + w <= 72.
Proof.
  intros o w H. unfold Defl6x_1E.gzx_rcellsE in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [injection H as H1 H2; subst; lia|]). destruct H.
Qed.

Lemma gzx_cells_agreeE : forall F m m' G E N C h,
  agree_out F m m' -> (forall o w, In (o, w) Defl6x_1E.gzx_rcellsE -> disj_franges F (G + o) w) -> (E <> 0 -> disj_franges F E (Z.land (gzh_extra_len h) 65535)) ->
  (forall l, gzh_name h = Some l -> disj_franges F N (Z.of_nat (Defl6x_1E.nul_lenE l) + 1)) ->
  (forall l, gzh_comment h = Some l -> disj_franges F C (Z.of_nat (Defl6x_1E.nul_lenE l) + 1)) ->
  Defl6x_1E.gzx_cellsE m G E N C h -> Defl6x_1E.gzx_cellsE m' G E N C h.
Proof.
  intros F m m' G E N C h Hag DG DE DN DC
    (G0 & G1 & G8 & Ct & Rt & Cti & Rti & Cos & Ce & Re & Cel & Rel & Cn & Rn & Cc & Rc & Chc & Rhc & Bx & Sn & Sc).
  assert (CA : forall a o (w : nat) v, In (o, Z.of_nat w) Defl6x_1E.gzx_rcellsE -> a = G + o ->
                 cell s6u_segs m a w v -> cell s6u_segs m' a w v).
  { intros a o w v Hin -> Hc. pose proof (rcells_bndE o (Z.of_nat w) Hin) as Hb.
    apply (cell_agree_out s6u_segs F m m' (G + o) w v Hag); [| lia | lia | exact Hc].
    eapply Defl6x_1E.disj_subE; [exact (DG o (Z.of_nat w) Hin) | lia | lia]. }
  unfold Defl6x_1E.gzx_cellsE.
  refine (conj G0 (conj G1 (conj G8 (conj (CA G 0 4%nat _ ltac:(rcin) ltac:(lia) Ct) (conj Rt
          (conj (CA (G + 8) 8 8%nat _ ltac:(rcin) ltac:(lia) Cti) (conj Rti
          (conj (CA (G + 20) 20 4%nat _ ltac:(rcin) ltac:(lia) Cos)
          (conj (CA (G + 24) 24 8%nat _ ltac:(rcin) ltac:(lia) Ce) (conj Re
          (conj (CA (G + 32) 32 4%nat _ ltac:(rcin) ltac:(lia) Cel) (conj Rel
          (conj (CA (G + 40) 40 8%nat _ ltac:(rcin) ltac:(lia) Cn) (conj Rn
          (conj (CA (G + 56) 56 8%nat _ ltac:(rcin) ltac:(lia) Cc) (conj Rc
          (conj (CA (G + 68) 68 4%nat _ ltac:(rcin) ltac:(lia) Chc) (conj Rhc
          (conj _ (conj _ _)))))))))) )))))))))).
  - unfold Defl6x_1E.gzx_bufE in *. destruct (gzh_extra h) as [l|]; [|exact Bx].
    destruct Bx as (E0 & E1 & Ec & Eb). refine (conj E0 (conj E1 (conj _ Eb))).
    apply (cells_agree_out s6u_segs F m m' E 1 1 (Z.land (gzh_extra_len h) 65535) (buf_get l) Hag);
      [| lia | lia | lia | exact Ec].
    replace (1 * Z.land (gzh_extra_len h) 65535) with (Z.land (gzh_extra_len h) 65535) by lia. apply DE. lia.
  - unfold Defl6x_1E.gzx_strE in *. destruct (gzh_name h) as [l|] eqn:El; [|exact Sn].
    destruct Sn as (N0 & N1 & Nc & Nb). refine (conj N0 (conj N1 (conj _ Nb))).
    apply (cells_agree_out s6u_segs F m m' N 1 1 (Z.of_nat (Defl6x_1E.nul_lenE l) + 1) (buf_get l) Hag);
      [| lia | lia | lia | exact Nc].
    replace (1 * (Z.of_nat (Defl6x_1E.nul_lenE l) + 1)) with (Z.of_nat (Defl6x_1E.nul_lenE l) + 1) by lia. exact (DN l eq_refl).
  - unfold Defl6x_1E.gzx_strE in *. destruct (gzh_comment h) as [l|] eqn:El; [|exact Sc].
    destruct Sc as (C0 & C1 & Cc' & Cb). refine (conj C0 (conj C1 (conj _ Cb))).
    apply (cells_agree_out s6u_segs F m m' C 1 1 (Z.of_nat (Defl6x_1E.nul_lenE l) + 1) (buf_get l) Hag);
      [| lia | lia | lia | exact Cc'].
    replace (1 * (Z.of_nat (Defl6x_1E.nul_lenE l) + 1)) with (Z.of_nat (Defl6x_1E.nul_lenE l) + 1) by lia. exact (DC l eq_refl).
Qed.

 
 
 

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation strm := (p_strm p).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Hypothesis HF : DFHE ROM mem S p zp ds flush ra sp.
Let HH : DKHE ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_KE _ _ _ _ _ _ _ _ _ HF.
Let HWF : DWF ds := dsh_wfE _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DIE := (DeflKit6uE.DIE ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation HREGSE := (Defl6u_1E.HREGSE S p flush sp).
Local Abbreviation REACHE := (Defl6u_E8ME.REACHE ROM mem S p zp ds sp).
Local Abbreviation KEEPE := Defl6u_E8ME.KEEPE.
Local Abbreviation STEPE := (Defl6x_HE.STEPE ROM mem S p zp ds flush sp).

Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.
Variables (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop).
Hypothesis AST : lz_arm6uE ROM AddrUS.f_deflate_stored deflate_stored STS.
Hypothesis AFA : lz_arm6uE ROM AddrUS.f_deflate_fast deflate_fast FAS.
Hypothesis ASL : lz_arm6uE ROM AddrUS.f_deflate_slow deflate_slow SLS.
Hypothesis AHU : lz_arm6uE ROM AddrUS.f_deflate_huff deflate_huff HUS.
Hypothesis ARL : lz_arm6uE ROM AddrUS.f_deflate_rle deflate_rle RLS.
Local Abbreviation SSAFE := (strat_safe STS FAS SLS HUS RLS).
Hypothesis MEMSET : memset_run6u.
Hypothesis TSB : tr_stored_block_run6u.
Hypothesis TALIGN : tr_align_run6u.

 
Variables (gzh : gz_header) (E N C : Z).
Local Abbreviation G := (ds_gzhead ds).
Hypothesis GC : Defl6x_1E.gzx_cellsE mem G E N C gzh.
Hypothesis GA6 : Defl6xApiE.gzx_apart6uE S p zp ds sp G E N C gzh.
 
Hypothesis HS : dsafe6x SSAFE gzh ds flush.
Hypothesis HPRE : hpreE gzh ds flush.

Lemma HPL31E : PBL < 2 ^ 31.
Proof. pose proof (wf_lbs _ HWF) as W. lia. Qed.

Lemma regions_subE : forall x, in_franges (Defl6x_1E.gzx_regionsE S p zp ds sp) x -> in_franges (Defl6xApi.gzx_regions6u S p zp ds sp) x.
Proof.
  intros x Hx. unfold Defl6x_1E.gzx_regionsE, Defl6xApi.gzx_regions6u in *. cbn [in_franges] in Hx |- *.
  unfold DEFL_K6u, DEFL_FR6u, ds6_SIZE, ds6u_SIZE in *. lia.
Qed.

Lemma GAaE : Defl6x_1E.gzx_apartE S p zp ds sp G E N C gzh.
Proof.
  destruct GA6 as (A1 & A2 & A3 & A4). unfold Defl6x_1E.gzx_apartE.
  split; [intros o w Hin; exact (disj_franges_weaken _ _ _ _ (A1 o w Hin) regions_subE)|].
  split; [intros H; exact (disj_franges_weaken _ _ _ _ (A2 H) regions_subE)|].
  split; [intros l H; exact (disj_franges_weaken _ _ _ _ (A3 l H) regions_subE)|].
  intros l H; exact (disj_franges_weaken _ _ _ _ (A4 l H) regions_subE).
Qed.

 
Lemma cells_frameE : forall M, agree_out [(sp - 64, 64)] mem M -> Defl6x_1E.gzx_cellsE M G E N C gzh.
Proof.
  intros M Hag. destruct GA6 as (A1 & A2 & A3 & A4).
  assert (Hs : forall x, in_franges [(sp - 64, 64)] x -> in_franges (Defl6xApi.gzx_regions6u S p zp ds sp) x).
  { intros x Hx. unfold Defl6xApi.gzx_regions6u. cbn [in_franges] in Hx |- *. unfold DEFL_K6u. lia. }
  apply (gzx_cells_agreeE [(sp - 64, 64)] mem M G E N C gzh Hag (fun o w Hin => disj_franges_weaken _ _ _ _ (A1 o w Hin) Hs)
           (fun H => disj_franges_weaken _ _ _ _ (A2 H) Hs) (fun l H => disj_franges_weaken _ _ _ _ (A3 l H) Hs)
           (fun l H => disj_franges_weaken _ _ _ _ (A4 l H) Hs) GC).
Qed.

 
Definition RECFE (m1 : word -> option byte) (X : deflate_state) : Prop :=
  ds_gzhead X = G /\ Defl6x_1E.gzx_cellsE m1 G E N C gzh.
Definition PGE (m1 : word -> option byte) (X : deflate_state) : Prop :=
  RECFE m1 X /\ (0 <= ds_level X <= 9) /\ (0 <= ds_strategy X <= 4) /\ ds_pending X = 0 /\ 12 <= PBL.
Definition PEE (m1 : word -> option byte) (X : deflate_state) : Prop :=
  RECFE m1 X /\ Defl6x_2E.SIE ds X (ds_pending X) /\ hext_okx gzh (ds_gzindex X).
Definition PNE (m1 : word -> option byte) (X : deflate_state) : Prop :=
  RECFE m1 X /\ Defl6x_2E.SIE ds X (ds_pending X) /\ hstr_okxE (gzh_name gzh) (ds_gzindex X).
Definition PCE (m1 : word -> option byte) (X : deflate_state) : Prop :=
  RECFE m1 X /\ Defl6x_2E.SIE ds X (ds_pending X) /\ hstr_okxE (gzh_comment gzh) (ds_gzindex X).
Definition PHE (m1 : word -> option byte) (X : deflate_state) : Prop :=
  RECFE m1 X /\ Defl6x_2E.SIE ds X (ds_pending X).

 
 
Lemma gzx_extra_stE : forall h X, snd (Defl6x_3E.gzx_extraE h X) = false ->
  ds_status (fst (Defl6x_3E.gzx_extraE h X)) = NAME_STATE.
Proof.
  intros h X Hb. unfold Defl6x_3E.gzx_extraE in *.
  destruct (gzh_extra h) as [l|]; [|apply status_set_status_x].
  cbv zeta in *.
  lazymatch goal with |- context [Defl6x_3E.extra_loopmE ?n ?a ?b ?c ?d] =>
    destruct (Defl6x_3E.extra_loopmE n a b c d) as [[[s1 beg1] lft1]|x] end;
    cbn [fst snd] in Hb |- *; [apply status_set_status_x | discriminate Hb].
Qed.

Lemma SE_okE : STEPE ((waddr! (AddrUS.f_deflate + 0x864)) : word) ((waddr! (AddrUS.f_deflate + 0xa9c)) : word)
  (Defl6x_3E.gzx_extraE gzh) PEE PNE EXTRA_STATE.
Proof.
  intros regs m1 m X HDI HRG Hst ((EG & GC1) & HSI & Hgz).
  destruct (Defl6x_3E.extra_blkE ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS regs m1 m X G E N C gzh
              HDI HRG EG GC1 GAaE HSI HPL31E
              ltac:(intros Hn; unfold hext_okx in Hgz; destruct (gzh_extra gzh); [exact Hgz | exfalso; exact (Hn eq_refl)]))
    as (R & M & Hms & HDI' & HRG' & Hpo & Hfr).
  exists R, M. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|]. split.
  - intros Hb. destruct (Hpo Hb) as (HSI' & EG' & Egi). refine (conj (conj EG' GC1) (conj HSI' _)).
    rewrite Egi. unfold hext_okx, hstr_okxE in *.
    destruct (gzh_extra gzh); [destruct (gzh_name gzh); lia | rewrite Hgz; destruct (gzh_name gzh); lia].
  - intros r Hr. apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

Lemma SG_okE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 13 = zw 57 -> getr regs 10 = zw strm -> PGE m1 X ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x260)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0x864)) : word) M s6u_rom)
    /\ DIE m1 M (Defl6x_1E.gzx_stE gzh X) /\ HREGSE R
    /\ (forall r : reg, reg_in r (1%bv :: 19%bv :: c_clob) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P13 P10 ((EG & GC1) & Hlv & Hst & Hp0 & H20).
  exact (Defl6x_1E.gzx_hdr_blkE ROM mem S p zp ds flush ra sp HF regs m1 m X G E N C gzh HDI HRG P13 P10 EG GC1 GAaE
           Hlv Hst Hp0 H20).
Qed.

Lemma SN_okE : STEPE ((waddr! (AddrUS.f_deflate + 0xa9c)) : word) ((waddr! (AddrUS.f_deflate + 0xc04)) : word)
  (Defl6x_2E.gzx_nameE gzh) PNE PCE NAME_STATE.
Proof.
  intros regs m1 m X HDI HRG Hst ((EG & GC1) & HSI & Hgz).
  destruct (Defl6x_2E.name_blkE ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS regs m1 m X G E N C gzh
              HDI HRG EG GC1 GAaE HSI HPL31E
              ltac:(intros l El; unfold hstr_okxE in Hgz; rewrite El in Hgz; exact Hgz))
    as (R & M & Hms & HDI' & HRG' & Hpo & Hfr).
  exists R, M. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|]. split.
  - intros Hb. destruct (Hpo Hb) as (HSI' & EG' & Egi). refine (conj (conj EG' GC1) (conj HSI' _)).
    rewrite Egi. unfold hstr_okxE in *.
    destruct (gzh_name gzh); [destruct (gzh_comment gzh); lia | rewrite Hgz; destruct (gzh_comment gzh); lia].
  - intros r Hr. apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

Lemma SC_okE : STEPE ((waddr! (AddrUS.f_deflate + 0xc04)) : word) ((waddr! (AddrUS.f_deflate + 0xd50)) : word)
  (Defl6x_2E.gzx_commentE gzh) PCE PHE COMMENT_STATE.
Proof.
  intros regs m1 m X HDI HRG Hst ((EG & GC1) & HSI & Hgz).
  destruct (Defl6x_2E.comment_blkE ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS regs m1 m X G E N C gzh
              HDI HRG EG GC1 GAaE HSI HPL31E
              ltac:(intros l El; unfold hstr_okxE in Hgz; rewrite El in Hgz; exact Hgz))
    as (R & M & Hms & HDI' & HRG' & Hpo & Hfr).
  exists R, M. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|]. split.
  - intros Hb. destruct (Hpo Hb) as (HSI' & EG'). exact (conj (conj EG' GC1) HSI').
  - intros r Hr. apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

Lemma SH_okE : STEPE ((waddr! (AddrUS.f_deflate + 0xd50)) : word) ((waddr! (AddrUS.f_deflate + 0xe2c)) : word)
  (Defl6x_2E.gzx_hcrcE gzh) PHE (fun _ _ => True) HCRC_STATE.
Proof.
  intros regs m1 m X HDI HRG Hst ((EG & GC1) & HSI).
  pose proof HSI as (HI & Hb & Hp & Hs & Ha & _ & _).
  destruct (Defl6x_2E.hcrc_blkE ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS regs m1 m X G E N C gzh
              HDI HRG EG GC1 GAaE HI ltac:(lia) Hs HPL31E Ha)
    as (R & M & Hms & HDI' & HRG' & Hfr).
  exists R, M. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|]. split.
  - intros _. exact I.
  - intros r Hr. apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

 
Definition RECME (M0 : word -> option byte) : Prop :=
  G3 ds flush -> Defl6x_HE.HOKE gzh PGE PEE PNE PCE PHE M0 (X3 ds flush).

Lemma RECM_proE : forall M, agree_out [(sp - 64, 64)] mem M -> RECME M.
Proof.
  intros M Hag HG3. destruct (HPRE HG3) as (H20 & HSI & HEx & HNm & HCm).
  assert (RF : forall Y, ds_gzhead Y = G -> RECFE M Y) by (intros Y EY; exact (conj EY (cells_frameE M Hag))).
  pose proof (gzhead_X3 ds flush) as EG3.
  unfold Defl6x_HE.HOKE. split; [|split; [|split; [|split]]].
  - intros E57. pose proof HS as (HL & Hf2 & _). pose proof HL as (_ & _ & _ & _ & _ & _ & _ & Hlv & Hstg & _).
     
    pose proof (pend_X3 _ ds flush HG3 (fun Hq => proj1 (Hf2 Hq))) as Hp3.
    pose proof (X3_keeps ds flush) as (_ & _ & _ & _ & El3 & Es3 & _).
    split.
    + refine (conj (RF _ EG3) _). rewrite El3, Es3. split; [exact Hlv|]. split; [exact Hstg|]. split; [exact Hp3 | exact H20].
    + refine (conj (RF _ ltac:(rewrite gzhead_gzx_stE; exact EG3)) _). split.
      * rewrite Hp3 in HSI. exact (SI_gzx_stE ds gzh (X3 ds flush) HSI Hp3 ltac:(lia)).
      * rewrite gzindex_gzx_stE. unfold hext_okx. destruct (gzh_extra gzh); [|reflexivity].
        split; [lia|]. apply Z.land_nonneg. right. lia.
  - intros Ex. exact (conj (RF _ EG3) (conj HSI (HEx Ex))).
  - intros Ex. exact (conj (RF _ EG3) (conj HSI (HNm Ex))).
  - intros Ex. exact (conj (RF _ EG3) (conj HSI (HCm Ex))).
  - intros _. exact (conj (RF _ EG3) HSI).
Qed.

Lemma HCH_okE : forall regs0 R M0 M X,
  G3 ds flush -> DIE M0 M X -> X = X3 ds flush ->
  HREGSE R -> KEEPE regs0 R -> getr R 13 = zw (ds_status ds) -> getr R 10 = zw strm -> getr R 11 = zw flush ->
  rom_clear M0 AddrUS.img_lo AddrUS.a___init_ssp_1 -> RECME M0 ->
  REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0x150)) : word) M M0 (Defl6x_ME.HXRE ds flush gzh).
Proof.
  intros regs0 R M0 M X HG3 HDI EX HRG HK P13 P10 P11 HR0 HRC. subst X.
  pose proof HS as (HL & _ & Hbs & _). pose proof HL as (_ & Hst & _ & _ & _ & _ & (_ & Hgz) & _).
  rewrite <- (status_X3 ds flush) in P13, Hst.
  exact (Defl6x_HE.reach_hdrE ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS STS FAS SLS HUS RLS AST AFA ASL AHU ARL
           MEMSET TSB TALIGN gzh (Defl6x_3E.gzx_extraE gzh) (Defl6x_2E.gzx_nameE gzh) (Defl6x_2E.gzx_commentE gzh)
           (Defl6x_2E.gzx_hcrcE gzh)
           (Defl6x_3E.gzx_extra_eqE gzh) (Defl6x_2E.gzx_name_eqE gzh) (Defl6x_2E.gzx_comment_eqE gzh) (Defl6x_2E.gzx_hcrc_eqE gzh)
           (fun X _ => gzx_extra_stE gzh X) (fun X _ => gzx_name_stE gzh X) (fun X _ => gzx_comment_stE gzh X)
           PGE PEE PNE PCE PHE SG_okE SE_okE SN_okE SC_okE SH_okE
           regs0 R M0 M (X3 ds flush) HDI HRG HK P13 P10 Hst
           (fun _ => ltac:(rewrite gzhead_X3; exact Hgz)) (HRC HG3) Hbs HR0).
Qed.

 
Theorem deflate_run_hdrE : forall regs,
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_deflate) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ ZR6u m' S p zp (fst (deflate_core_g gzh ds flush))
    /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush))))))) mem m'
    /\ rod6u m' /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_core_g gzh ds flush))
    /\ getr R 1 = ra.
Proof.
  intros regs P10 P11 P2 P1.
  exact (Defl6x_ME.deflate_runxE ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS STS FAS SLS HUS RLS gzh
           RECME RECM_proE HCH_okE regs HS P10 P11 P2 P1).
Qed.

End Walk.

 
 
 



Definition SAFEGxE (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop) (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  DWF ds
  /\ (hcase ds -> dsafe6x (strat_safe STS FAS SLS HUS RLS) gzh ds f /\ hpreE gzh ds f)
  /\ (~ hcase ds -> Defl6u_E8M.dsafe6uh (strat_safe STS FAS SLS HUS RLS) ds f).

Section Top.
 
Hypothesis NULLG : CORE_NULL.

Theorem deflate_run6u_okgxE :
  forall (ROM : (word -> option byte) -> Prop) (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop),
    memcpy_run6u -> tr_flush_bits_run6u -> adler32_null_run6u ->
    lz_arm6uE ROM AddrUS.f_deflate_stored deflate_stored STS ->
    lz_arm6uE ROM AddrUS.f_deflate_fast deflate_fast FAS ->
    lz_arm6uE ROM AddrUS.f_deflate_slow deflate_slow SLS ->
    lz_arm6uE ROM AddrUS.f_deflate_huff deflate_huff HUS ->
    lz_arm6uE ROM AddrUS.f_deflate_rle deflate_rle RLS ->
    rom_local6u ROM ->
    memset_run6u -> tr_stored_block_run6u -> tr_align_run6u ->
    Defl6xApiE.deflate_run6ugE ROM (SAFEGxE STS FAS SLS HUS RLS).
Proof.
  intros ROM STS FAS SLS HUS RLS MEMCPY TFBITS ADLN AST AFA ASL AHU ARL HRL MEMSET TSB TALIGN.
  unfold Defl6xApiE.deflate_run6ugE.
  intros mem S p zp ds flush ra sp regs gzh E N C HL HROMC HP HI Hret HZR HROM HREC [HWF [HH HN]] P10 P11 P2 P1.
  destruct (hcase_dec ds) as [Hc|Hc].
  - destruct (HH Hc) as [HS HPRE].
    pose proof HS as (HLv & _). pose proof HLv as (_ & _ & _ & _ & _ & _ & (_ & Hgz) & _).
    destruct (HREC Hgz) as [GC GA].
    assert (Hfl : 0 <= flush <= 5) by (destruct HS as ((Hf & _) & _); lia).
    assert (HK6 : 0 <= DEFL_FR6u <= DEFL_K6u) by (unfold DEFL_K6u, DEFL_FR6u; lia).
    pose (HF := {| dfh_KE := {| dsh_LE := HL; dsh_retE := Hret; dsh_zrE := HZR; dsh_flushE := Hfl; dsh_wfE := HWF;
                               dsh_romE := HROM; dsh_romlE := HRL; dsh_KE := HK6 |};
                   dfh_PE := HP; dfh_IE := HI; dfh_imgE := HROMC |}).
    destruct (deflate_run_hdrE ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS STS FAS SLS HUS RLS AST AFA ASL AHU ARL
                MEMSET TSB TALIGN gzh E N C GC GA HS HPRE regs P10 P11 P2 P1)
      as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk & Hra).
    exists R, m'. unfold A6U_DEFLATE.
    replace (zw AddrUS.f_deflate) with ((waddr! AddrUS.f_deflate) : word) by (apply bv_eq; reflexivity).
    split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
    split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|]. split; [exact Hk | exact Hra].
  - rewrite (core_g_nohdr NULLG gzh ds flush Hc).
    exact (Defl6u_E8ME.deflate_run6u_okhE ROM STS FAS SLS HUS RLS MEMCPY TFBITS ADLN AST AFA ASL AHU ARL HRL MEMSET TSB
             TALIGN mem S p zp ds flush ra sp regs HL HROMC HP HI Hret HZR HROM (conj HWF (HN Hc)) P10 P11 P2 P1).
Qed.

End Top.
End FXG.
