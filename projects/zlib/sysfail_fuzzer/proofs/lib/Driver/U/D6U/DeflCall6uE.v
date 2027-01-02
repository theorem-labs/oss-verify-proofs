(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflCall6uE to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/DeflSlow6u_8.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
(* Modified by Theorem Labs, 2026-12. Use the shared deflate window contract. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateWindow Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBlock Require Spec.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem FillWinMemE TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TreesRod6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TreesApi6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TrApi6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Lmatch6u_run. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FillWin6uA FillWin6uAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FillWin6uD FillWin6uDE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflBlkApi6u DeflBlkApi6uE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflKit6u DeflKit6uE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflSlow6u_8.
 
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflCall6u.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - FR).
Hypothesis HH : DKHE ROM mem S p zp ds flush ra sp K FR.
 
Hypothesis HKF : FR + 336 <= K.
Hypothesis HFR0 : 0 < FR.
 
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Hypothesis TFBITS : tr_flush_bits_run6u.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis TFB : tr_flush_block_run6u FBSAFE.
Local Abbreviation DIE := (DeflKit6uE.DIE ROM mem S p zp ds sp K FR).
Local Abbreviation BRm := (BR s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc (DeflKit6uE.FdE S p zp ds sp K) mem S p PBL).
Local Abbreviation RZE := (DeflKit6uE.RZE ROM mem S p zp ds sp K FR).
Local Abbreviation GDE := (DeflKit6uE.GDE S p zp ds sp K FR).
Local Abbreviation GDoE := (DeflKit6uE.GDoE S p zp ds sp K FR).
Local Abbreviation DI_eqstE := (DeflKit6uE.DI_eqstE ROM mem S p zp ds sp K FR).

Let HL : ZRH6uE K mem S sp p zp ds := dsh_LE _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wfE _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_romlE _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac apartFE i j H :=
  pose proof (apart_ijE _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, ZRF in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE in H.

Let GDI : forall x, in_franges GDE x -> IMG6U_LO <= x < IMG6U_HI -> False := GD_imgE _ _ _ _ _ _ _ _ _ _ _ HH.
Let GDoI : forall st x, in_franges (GDoE st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 -> IMG6U_LO <= x < IMG6U_HI -> False
  := GDo_imgE _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac mappedFE i H :=
  pose proof (mapped_iE _ _ _ _ _ _ _ _ _ _ _ HH i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Abbreviation FdE := (DeflKit6uE.FdE S p zp ds sp K).
Local Abbreviation RZ_agreeE := (DeflKit6uE.RZ_agreeE ROM mem S p zp ds flush ra sp K FR HH).
Local Abbreviation in_GDoE := (DeflKit6uE.in_GDoE S p zp ds sp K FR).
Local Abbreviation in_FdE := (DeflKit6uE.in_FdE S p zp ds sp K).
Local Abbreviation in_GDE := (DeflKit6uE.in_GDE S p zp ds sp K FR).

 
Lemma UBT_dsE : UBT S p.
Proof.
  constructor; [exact (zrh_S8E _ _ _ _ _ _ _ HL) | exact (zrh_S1E _ _ _ _ _ _ _ HL) | exact (zrh_PB1E _ _ _ _ _ _ _ HL)
              | exact (zrh_WE _ _ _ _ _ _ _ HL) | exact (zrh_strm1E _ _ _ _ _ _ _ HL) | exact (zrh_strm8E _ _ _ _ _ _ _ HL)].
Qed.

Lemma UBP_dsE : ub_pre S p zp.
Proof.
  constructor; [exact (zrh_S8E _ _ _ _ _ _ _ HL) | exact (zrh_S1E _ _ _ _ _ _ _ HL) | exact (zrh_strm1E _ _ _ _ _ _ _ HL)
              | exact (zrh_strm8E _ _ _ _ _ _ _ HL) | exact (zrh_HD2E _ _ _ _ _ _ _ HL) | exact (zrh_PV2E _ _ _ _ _ _ _ HL) | exact (zrh_I0E _ _ _ _ _ _ _ HL)].
Qed.

 
 
 

 
Lemma call_lmE : forall regs m1 m X cur (ra' : word),
  DIE m1 m X -> ret_ok ra' ->
  (forall i, 0 <= i < 2 * ws -> 0 <= arr_get (ds_window X) i < 256) ->
  (forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev X) i < 65536) ->
  0 <= ds_strstart X -> ds_strstart X + 258 < 2 * ws ->
  ds_w_mask X = ws - 1 -> 0 <= ds_prev_length X <= 258 -> 0 <= ds_nice_match X <= 258 ->
  0 <= ds_lookahead X < 2 ^ 31 -> 0 <= ds_good_match X < 2 ^ 31 -> 0 <= ds_max_chain_length X < 2 ^ 31 ->
  0 <= (if ds_good_match X <=? ds_prev_length X then Z.shiftr (ds_max_chain_length X) 2 else ds_max_chain_length X) ->
  1 <= cur < 2 ^ 31 -> Forall (fun c => 0 <= c < ds_strstart X) (lm_visited X cur) ->
  getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw S -> getr regs 11 = zw cur ->
  exists R m' ms,
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_longest_match) : word) m s6u_rom) (mkst R ra' m' s6u_rom)
    /\ fst (longest_match X cur) = set_match_start X ms
    /\ DIE m1 m' (set_match_start X ms)
    /\ getr R 10 = zw (snd (longest_match X cur)) /\ getr R 2 = zw SP
    /\ getr R 8 = getr regs 8 /\ getr R 9 = getr regs 9 /\ getr R 18 = getr regs 18
    /\ getr R 19 = getr regs 19 /\ getr R 20 = getr regs 20 /\ getr R 21 = getr regs 21 /\ getr R 22 = getr regs 22
    /\ getr R 23 = getr regs 23 /\ getr R 24 = getr regs 24 /\ getr R 25 = getr regs 25 /\ getr R 26 = getr regs 26 /\ getr R 27 = getr regs 27
    /\ (forall r : reg, reg_in r lmatch_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X cur ra' HDI Hret Hwb Hpb Hs0 Hs258 Hwm Hpl Hnice Hlook Hgood Hchain Hch1 Hcur Hvis P1 P2 P10 P11.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold dsl_pendA in Hpend. rewrite Epbl in Hpend.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). idtac.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  apartFE 0%nat 1%nat A01. apartFE 0%nat 2%nat A02. apartFE 0%nat 3%nat A03. apartFE 1%nat 2%nat A12. apartFE 1%nat 3%nat A13.
  destruct (longest_match_ms X cur) as [ms Ems].
  destruct (DeflateWindow.Spec.find (longest_match_correct m S SP p X ra' Hret Hsc
              ltac:(unfold ds6u_windowA; exact Cw) ltac:(unfold ds6u_prevA; exact Cp)
              ltac:(rewrite Lw; exact Hwb) ltac:(rewrite Lp; exact Hpb)
              ltac:(unfold ds6u_SIZE, dsl_SIZE; lia_min) ltac:(rewrite Lw; pose proof (zrh_WE _ _ _ _ _ _ _ HL); lia_min) ltac:(rewrite Lp; pose proof (zrh_PVE _ _ _ _ _ _ _ HL); lia_min)
              (zrh_S8E _ _ _ _ _ _ _ HL) (zrh_PV2E _ _ _ _ _ _ _ HL) ltac:(lia_min)
              ltac:(unfold ds6u_SIZE, dsl_SIZE; lia_min) ltac:(rewrite Lw; lia_min) ltac:(rewrite Lp; lia_min) ltac:(unfold ds6u_SIZE, dsl_SIZE; rewrite Lw; lia_min) ltac:(unfold ds6u_SIZE, dsl_SIZE; rewrite Lp; lia_min)
              ltac:(intros x Hx; apply MF; lia_min) ltac:(unfold ds6u_SIZE; exact MS)
              ltac:(rewrite Lw; lia_min) ltac:(rewrite Lp, Hwm; lia_min) Hpl Hnice Hlook Hgood Hchain ltac:(lia_min)
              regs cur P1 P2 P10 P11 Hch1 Hcur Hvis))
    as (R & m' & Hms & R10 & R2 & R8 & R9 & R18 & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27 & Hfr & Hsc' & Outside & HGR').
  pose proof (DeflateBlock.Spec.outside Outside) as Hag.
  exists R, m', ms. split; [exact Hms|]. split; [exact Ems|].
  rewrite Ems in Hsc'.
  assert (HFG : forall x, in_franges [(SP - 112, 112); (S + 176, 4)] x -> in_franges (GDoE (ds_strm X)) x).
  { intros x Hx. apply in_GDoE. idtac. cbn in Hx. lia_min. }
  assert (HFM : forall x : word, in_franges [(SP - 112, 112); (S + 176, 4)] (bv_unsigned x) -> m x <> None).
  { intros x Hx. cbn in Hx. destruct Hx as [Hx|[Hx|[]]]; [apply MF; lia_min | apply MS; unfold ds6_SIZE, dsl_SIZE; lia_min]. }
  split.
  { split.
    {  
      unfold BR. split; [exact Hsc'|].
      split; [unfold ds6u_arrays in *; dsred; eapply DeflSlow6u_8.arrays_agree_out6u; [exact Har | exact Hag | intros x Hx; cbn in Hx; lia_min | lia_min | lia_min]|].
      split; [exact Hlens|].
      split; [dsred; eapply cells_agree_out; [exact Hag | intros x Hx Hin; cbn in Hin; apartFE 1%nat 5%nat A15; apartFE 0%nat 5%nat A05; lia_min | cbn; lia_min | lia_min | lia_min | exact Hpend]|].
      split; [dsred; exact Epbl|].
      split; [eapply agree_out_trans; [exact HagF | eapply agree_out_weaken; [exact Hag | intros x Hx; apply in_FdE; idtac; cbn in Hx; lia_min]]|].
      split; [intros x Hx; apply HGR'; apply MS; exact Hx|]. split; [intros x Hx; apply HGR'; apply MP; exact Hx|].
      intros x Hx. apply HGR'. apply HGR0. exact Hx. }
    split; [| dsred; exact (conj Ews (conj Ehs Elbs))].
    dsred. eapply (RZ_agreeE m1 m m' _ _ _ _ [(SP - 112, 112); (S + 176, 4)] HR Hag HFG HFM); try exact HGR'.
    - intros x Hx Hin; cbn in Hin; lia_min.
    - intros x Hx Hin; cbn in Hin; lia_min.
    - apartFE 0%nat 4%nat A04. apartFE 1%nat 4%nat A14. intros x Hx Hin; cbn in Hin; lia_min.
    - apartFE 0%nat 6%nat A06. apartFE 1%nat 6%nat A16. intros x Hx Hin; cbn in Hin; lia_min.
    - apartFE 0%nat 7%nat A07. apartFE 1%nat 7%nat A17. intros x Hx Hin; cbn in Hin; lia_min. }
  split; [exact R10|]. split; [exact R2|]. split; [exact R8|]. split; [exact R9|]. split; [exact R18|].
  split; [exact R19|]. split; [exact R20|]. split; [exact R21|]. split; [exact R22|].
  split; [exact R23|]. split; [exact R24|]. split; [exact R25|]. split; [exact R26|]. split; [exact R27|]. exact Hfr.
Qed.



 
 
 

Definition FbitsE : franges := [(S, ds6_SIZE); (PB, PBL)].
Definition FfbE : franges := [(S, ds6_SIZE); (PB, PBL); (SP - TFB_FRAME6u, TFB_FRAME6u); (strm + 88, 4)].

Lemma call_fbE : forall regs m1 m X (ra' : word) (buf : option Z) (bufp len last : Z),
  DIE m1 m X -> ret_ok ra' ->
  FBSAFE X buf len last -> BINV PBL X ->
  0 <= last <= 1 -> 0 <= len < 2 ^ 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  match buf with
  | None => bufp = 0
  | Some off => bufp = W + off /\ 0 <= off < 2 ^ 32 /\ (len <> 0 -> off + len <= 2 * ws)
  end ->
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw SP -> getr regs 1 = ra' ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f__tr_flush_block) : word) m s6u_rom) (mkst R ra' m' s6u_rom)
    /\ DIE m1 m' (tr_flush_block X buf len last)
    /\ (forall a w v, cell s6u_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6u_segs m' a w v)
    /\ (forall r : reg, reg_in r TFB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X ra' buf bufp len last HDI Hret Hsafe HBI Hlast Hlen Hwb Hbuf P10 P11 P12 P13 P2 P1.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). idtac.
  pose proof (BRH_dE _ _ _ _ _ _ _ _ _ _ _ HH) as (BA1 & BA2 & BA3 & _). pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_lbs _ HWF) as Wlbs.
  apartFE 0%nat 1%nat A01. apartFE 0%nat 5%nat A05. apartFE 0%nat 6%nat A06. apartFE 1%nat 6%nat A16. apartFE 5%nat 6%nat A56. apartFE 1%nat 5%nat A15.
  mappedFE 6%nat M6.
  assert (HBRH : BRH FfbE S p PBL).
  { unfold BRH, FfbE, ds6_SIZE, dsl_SIZE, TFB_FRAME6u. split; [lia_min|]. split; [lia_min|]. split; [lia_min|].
    split; [intros x Hx; cbn; lia_min|]. split; [intros x Hx; cbn; lia_min|]. split; [intros x Hx; cbn; lia_min|]. intros x Hx; cbn; lia_min. }
  assert (HFS : sub_franges FfbE S dsl_SIZE) by (unfold FfbE, ds6_SIZE, dsl_SIZE; intros x Hx; cbn; lia_min).
  assert (Hcf : call_frame FfbE m S PB PBL SP TFB_FRAME6u).
  { unfold call_frame, FfbE, TFB_FRAME6u, ds6_SIZE, dsl_SIZE. split; [lia_min|]. split; [intros x Hx; cbn; lia_min|].
    split; [intros x Hx; apply MF; lia_min|]. split; lia_min. }
  assert (Hsrc : fb_src6u FfbE m p X buf bufp len).
  { unfold fb_src6u. destruct buf as [off|]; [|exact Hbuf]. destruct Hbuf as (Hbp & Ho & Hrest).
    split; [exact Hbp|]. split; [lia_min|]. intros Hnz. pose proof (Hrest Hnz) as Hol'.
    split; [lia_min|]. split; [lia_min|]. split; [exact Cw|]. split; [intros j Hj; apply Hwb; lia_min|].
    split; [lia_min|]. split; [lia_min|]. rewrite Lw.
    apartFE 1%nat 2%nat A12. apartFE 2%nat 5%nat A25. apartFE 0%nat 2%nat A02. apartFE 2%nat 6%nat A26.
    unfold FfbE, TFB_FRAME6u, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; lia_min. }
  assert (Hstrm' : fb_strm6u FfbE m S p PBL SP X).
  { unfold fb_strm6u, FfbE, TFB_FRAME6u, ds6_SIZE, dsl_SIZE. split; [exact (zsl_data_type s6u_segs _ _ _ _ _ Zs)|].
    split; [lia_min|]. split; [lia_min|]. split; [intros x Hx; cbn; lia_min|].
    split; [intros x Hx; apply HGR; apply M6; lia_min|]. split; [lia_min|]. split; lia_min. }
  destruct (TFB FfbE m m S p PBL X ra' regs SP buf bufp len last MEMSET MEMCPY
              HBRH HFS Hret (BR_self s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc _ FfbE _ _ _ _ _ _ HB) HBI (proj1 HRC) Hsafe Hlast Hlen Hcf Hsrc Hstrm' UBT_dsE P10 P11 P12 P13 P2 P1)
    as (R & m' & Hms & HB' & Cdt' & Hrod' & Hfr). unfold A6U_TR_FLUSH_BLOCK in Hms. symex_pc_lit_in Hms.
  destruct (BR_back s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc FdE FfbE mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold FfbE, TFB_FRAME6u, ds6_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[Hx|[]]]]]; cbn in Hx; apply in_FdE; idtac; lia_min. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  exists R, m'. split; [exact Hms|].
  assert (HFM : forall x : word, in_franges FfbE (bv_unsigned x) -> m x <> None).
  { unfold FfbE, TFB_FRAME6u, ds6_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[Hx|[]]]]]; cbn in Hx;
      [apply MS; exact Hx | apply MP; exact Hx | apply MF; lia_min | apply HGR; apply M6; lia_min]. }
  split.
  { split; [exact HB2|].
    pose proof (tfb_sizes X buf len last) as Esz. unfold ds_sizes in Esz. injection Esz as Esz1 Esz2 Esz3.
    split; [| rewrite Esz1, Esz2, Esz3; exact (conj Ews (conj Ehs Elbs))].
    rewrite tfb_window, tfb_prev, tfb_head.
    pose proof (tfb_io X buf len last) as EIO. unfold ds_io, cs_io in EIO. injection EIO as Ein' Eni' Eai' Eor' Eao' Eti' Eto' Emsg' Eadl'.
    unfold DeflKit6uE.RZE.
    split; [eapply cells_agree_out; [exact Hag | rewrite Lw | cbn; lia_min | lia_min | rewrite Lw; lia_min | exact Cw];
           apartFE 1%nat 2%nat A12; apartFE 2%nat 5%nat A25; apartFE 0%nat 2%nat A02; apartFE 2%nat 6%nat A26;
           unfold FfbE, TFB_FRAME6u, ds6_SIZE, dsl_SIZE; intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; lia_min|].
    split; [eapply cells_agree_out; [exact Hag | rewrite Lp | cbn; lia_min | lia_min | rewrite Lp; lia_min | exact Cp];
           apartFE 1%nat 3%nat A13; apartFE 3%nat 5%nat A35; apartFE 0%nat 3%nat A03; apartFE 3%nat 6%nat A36;
           unfold FfbE, TFB_FRAME6u, ds6_SIZE, dsl_SIZE; intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; lia_min|].
    split; [eapply cells_agree_out; [exact Hag | rewrite Lh | cbn; lia_min | lia_min | rewrite Lh; lia_min | exact Ch];
           apartFE 1%nat 4%nat A14; apartFE 4%nat 5%nat A45; apartFE 0%nat 4%nat A04; apartFE 4%nat 6%nat A46;
           unfold FfbE, TFB_FRAME6u, ds6_SIZE, dsl_SIZE; intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; lia_min|].
    split.
    { rewrite tfb_strm_eq. unfold zsl_scalars. rewrite <- zsl_vals_data_type.
      eapply (fields_agree_field s6u_segs FfbE m m' strm zsl_layout (zsl_vals zp S (ds_strm X)) zsl_SIZE 11 88 4%nat);
        [exact Zs | reflexivity | vm_compute; reflexivity | exact zsl_layout_within | exact Hag | | exact Cdt' | lia_min | unfold zsl_SIZE; lia_min].
      unfold FfbE, TFB_FRAME6u, ds6_SIZE, dsl_SIZE, zsl_SIZE. intros x [Hin|[Hin|[Hin|[Hin|[]]]]] Hx; cbn in Hin; lia_min. }
    split; [unfold zsl_input in *; rewrite Ein', Ein in *; apply cells_lenE; exact (zrh_ilenE _ _ _ _ _ _ _ HL)|].
    split; [unfold zsl_outA6u, cs_output in *; rewrite Eor'; eapply cells_agree_out; [exact Hag | | cbn; lia_min | lia_min | lia_min | exact Zo];
           apartFE 1%nat 7%nat A17; apartFE 5%nat 7%nat A57; apartFE 0%nat 7%nat A07; apartFE 6%nat 7%nat A67;
           unfold FfbE, TFB_FRAME6u, ds6_SIZE, dsl_SIZE; intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; lia_min|].
    split.
    { unfold DeflKit6uE.RZmiscE. split; [split; [exact (trees_rod_clear_agree R6u FfbE m m' (proj1 HRC) Hag HFM) | exact (got_agree6u FfbE m m' (proj2 HRC) Hag HFM)]|].
      split; [refine (rom_agree6u ROM FfbE m m' HRL HRD Hag _); unfold FfbE, TFB_FRAME6u, ds6_SIZE, dsl_SIZE; intros x [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; apply GDI; apply in_GDE; idtac; lia_min|].
      split; [unfold DeflKit6uE.GDoE; rewrite Eor'; eapply agree_out_trans; [exact HAG | eapply agree_out_weaken; [exact Hag |]];
             unfold FfbE, TFB_FRAME6u, ds6_SIZE, dsl_SIZE; intros x [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; apply (in_GDoE (ds_strm X)); idtac; lia_min|].
      split; [intros x Hx; apply HGR'; apply MF; exact Hx|].
      intros x Hx. apply HGR'. apply HGR. exact Hx. }
    unfold DeflKit6uE.CSTE. rewrite Ein', Eor', Eao'. exact HC. }
  split; [| exact Hfr].
  intros a w v Hc Ha1 Ha2. unfold TFB_FRAME6u, ds6_SIZE, dsl_SIZE in *.
  apply (cell_agree_out s6u_segs FfbE m m' a w v Hag); [| lia_min | lia_min | exact Hc].
  unfold FfbE, TFB_FRAME6u, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; lia_min.
Qed.


 
 
 

Local Abbreviation LFW X := (FillWin6uAE.LFE S SP p X).

Lemma call_fwE : forall regs m1 m X (ra' : word),
  DIE m1 m X -> ret_ok ra' -> BSI X ->
  fw_wf ws hs X -> ds_lookahead X < MIN_LOOKAHEAD -> rb_wrap (ds_wrap X) ->
  getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw S ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_fill_window) : word) m s6u_rom) (mkst R ra' m' s6u_rom)
    /\ DIE m1 m' (fill_window X)
    /\ fw_wf ws hs (fill_window X) /\ BSI (fill_window X)
    /\ getr R 2 = zw SP
    /\ (forall a w v, cell s6u_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6u_segs m' a w v)
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X ra' HDI Hret HBS HWFX Hlook Hwrap P1 P2 P10.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold dsl_pendA in Hpend. rewrite Epbl in Hpend.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). idtac.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs. pose proof (wf_lbs _ HWF) as Wlbs.
  mappedFE 2%nat M2. mappedFE 3%nat M3. mappedFE 4%nat M4. mappedFE 6%nat M6.
   
  assert (HFW : fw_preE s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc 272 m S SP p zp X).
  { constructor.
    - unfold zst. split; [exact Hsc|]. split; [exact Cw|]. split; [exact Cp|]. split; [exact Ch|].
      split; [exact Zs | exact Zi].
    - rewrite Ews, Ehs. exact HWFX.
    - exact Hlook.
    - intros x Hx. apply MF. lia_min.
    - intros x Hx. apply MS. unfold ds6_SIZE, dsl_SIZE in *. lia_min.
    - rewrite Ews. intros x Hx. apply HGR. apply M2. lia_min.
    - rewrite Ews. intros x Hx. apply HGR. apply M3. lia_min.
    - rewrite Ehs. intros x Hx. apply HGR. apply M4. lia_min.
    - intros x Hx. apply HGR. apply M6. unfold zsl_SIZE in Hx. lia_min.
    - lia_min.
    - unfold dsl_SIZE. lia_min.
    - rewrite Ews. lia_min.
    - rewrite Ews. lia_min.
    - rewrite Ehs. lia_min.
    - unfold zsl_SIZE. lia_min.
    - exact (proj1 HIN).
    - rewrite Ein. exact (proj2 HIN).
    - unfold fw_regionsE. rewrite Ews, Ehs. unfold dsl_SIZE, zsl_SIZE. cbn [apart_all apart_from].
      repeat split; unfold apart; cbn [fst snd];
      [ apartFE 0%nat 1%nat A; lia_min | apartFE 0%nat 2%nat A; lia_min | apartFE 0%nat 3%nat A; lia_min | apartFE 0%nat 4%nat A; lia_min
      | apartFE 0%nat 6%nat A; lia_min
      | apartFE 1%nat 2%nat A; lia_min | apartFE 1%nat 3%nat A; lia_min | apartFE 1%nat 4%nat A; lia_min | apartFE 1%nat 6%nat A; lia_min
      | apartFE 2%nat 3%nat A; lia_min | apartFE 2%nat 4%nat A; lia_min | apartFE 2%nat 6%nat A; lia_min
      | apartFE 3%nat 4%nat A; lia_min | apartFE 3%nat 6%nat A; lia_min
      | apartFE 4%nat 6%nat A; lia_min ]. }
  assert (HLFI : forall x, in_franges (LFW X) x -> IMG6U_LO <= x < IMG6U_HI -> False).
  { intros x Hx. apply GDI. apply in_GDE. idtac. unfold FillWin6uAE.LFE in Hx. rewrite Ews, Ehs in Hx. cbn in Hx.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]];
      first [ solve [clear - Hx; lia] | solve [clear - Hx HKF HFR0; lia] | lia_min ]. }
  destruct (DeflateWindow.Spec.invoke (fill_window_correctE m S SP p zp X ra' regs ROM Hret HFW (zrh_HDE _ _ _ _ _ _ _ HL) (zrh_PVE _ _ _ _ _ _ _ HL)
              HRD HRL MEMCPY MEMSET UBP_dsE HLFI P1 P2 P10 HBS))
    as (R & m' & Hms & R2 & Hfr & Hzst & HWF' & HK & HBS' & Outside & HGR' & HROM').
  pose proof (DeflateBlock.Spec.outside Outside) as Hag.
  exists R, m'. split; [exact Hms|].
  set (X' := fill_window X) in *.
  pose proof (fw_rest_fill_window X) as EK. fold X' in EK. unfold fw_rest in EK.
  injection EK as Kstatus Kpending_buf Kpending_buf_size Kpending_out Kpending Kwrap Kgzhead Kgzindex Kmethod Klast_flush Kw_size Kw_bits Kw_mask Kwindow_size Khash_size Khash_bits Khash_mask Khash_shift Kmatch_length Kprev_match Kmatch_available Kprev_length Kmax_chain_length Kmax_lazy_match Klevel Kstrategy Kgood_match Knice_match Kdyn_ltree_fc Kdyn_ltree_dl Kdyn_dtree_fc Kdyn_dtree_dl Kbl_tree_fc Kbl_tree_dl Kl_max_code Kd_max_code Kbl_max_code Kbl_count Kheap Kheap_len Kheap_max Kdepth Klit_bufsize Ksym_next Ksym_end Kopt_len Kstatic_len Kmatches Kbi_buf Kbi_valid Kinput Kout_rev Kavail_out Ktotal_out Kmsg Kdata_type.
  destruct HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  destruct Hzst as (Hsc' & Cw' & Cp' & Ch' & Zs' & Zi').
  assert (HFG : forall x, in_franges (LFW X) x -> in_franges (GDoE (ds_strm X)) x).
  { intros x Hx. apply in_GDoE. idtac. unfold FillWin6uAE.LFE in Hx. rewrite Ews, Ehs in Hx. cbn in Hx.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]];
      first [ solve [clear - Hx; lia] | solve [clear - Hx HKF HFR0; lia] | lia_min ]. }
  assert (HFM : forall x : word, in_franges (LFW X) (bv_unsigned x) -> m x <> None).
  { intros x Hx. unfold FillWin6uAE.LFE in Hx. rewrite Ews, Ehs in Hx. cbn in Hx.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]];
      first [ apply MF; solve [clear - Hx HKF HFR0; lia] | apply MS; unfold ds6_SIZE, dsl_SIZE; solve [clear - Hx; lia]
            | apply HGR; first [apply M2; solve [clear - Hx; lia] | apply M3; solve [clear - Hx; lia] | apply M4; solve [clear - Hx; lia] | apply M6; solve [clear - Hx; lia]]
            | apply MF; lia_min | apply MS; unfold ds6_SIZE, dsl_SIZE; lia_min | apply HGR; first [apply M2; lia_min | apply M3; lia_min | apply M4; lia_min | apply M6; lia_min] ]. }
  split.
  { split.
    { unfold BR. split; [exact Hsc'|].
      split.
      { unfold ds6u_arrays, dsl_arrays in *. rewrite Kdyn_ltree_fc, Kdyn_ltree_dl, Kdyn_dtree_fc, Kdyn_dtree_dl, Kbl_tree_fc, Kbl_tree_dl, Kbl_count, Kheap, Kdepth.
        eapply (DeflSlow6u_8.arrays_agree_out6u (LFW X) m m'); [exact Har | exact Hag | | lia_min | lia_min].
        intros x Hx. unfold FillWin6uAE.LFE in Hx. rewrite Ews, Ehs in Hx. cbn in Hx.
        apartFE 1%nat 2%nat A12. apartFE 1%nat 3%nat A13. apartFE 1%nat 4%nat A14. apartFE 1%nat 6%nat A16. apartFE 0%nat 1%nat A01.
        destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]];
          first [ solve [clear - Hx; lia] | solve [clear - Hx A12; lia] | solve [clear - Hx A13; lia] | solve [clear - Hx A14; lia]
                | solve [clear - Hx A16; lia] | solve [clear - Hx A01 HKF HFR0; lia] | lia_min ]. }
      split; [unfold tree_lens in *; rewrite Kdyn_ltree_fc, Kdyn_ltree_dl, Kdyn_dtree_fc, Kdyn_dtree_dl, Kbl_tree_fc, Kbl_tree_dl, Kbl_count, Kheap, Kdepth; exact Hlens|].
      split.
      { rewrite Kpending_buf. eapply cells_agree_out; [exact Hag | | cbn; lia_min | lia_min | lia_min | exact Hpend].
        intros x Hx Hin. unfold FillWin6uAE.LFE in Hin. rewrite Ews, Ehs in Hin. cbn in Hin.
        apartFE 1%nat 5%nat A15. apartFE 2%nat 5%nat A25. apartFE 3%nat 5%nat A35. apartFE 4%nat 5%nat A45. apartFE 5%nat 6%nat A56. apartFE 0%nat 5%nat A05.
        destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]]]]]]];
          first [ solve [clear - Hx Hin A15; lia] | solve [clear - Hx Hin A25; lia] | solve [clear - Hx Hin A35; lia]
                | solve [clear - Hx Hin A45; lia] | solve [clear - Hx Hin A56; lia] | solve [clear - Hx Hin A05 HKF HFR0; lia] | lia_min ]. }
      split; [rewrite Kpending_buf; exact Epbl|].
      split; [eapply agree_out_trans; [exact HagF | eapply agree_out_weaken; [exact Hag |]];
             intros x Hx; apply in_FdE; idtac; unfold FillWin6uAE.LFE in Hx; rewrite Ews, Ehs in Hx; cbn in Hx;
             destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]];
             first [ solve [clear - Hx; lia] | solve [clear - Hx HKF HFR0; lia] | lia_min ]|].
      split; [intros x Hx; apply HGR'; apply MS; exact Hx|]. split; [intros x Hx; apply HGR'; apply MP; exact Hx|].
      intros x Hx. apply HGR'. apply HGR0. exact Hx. }
    split; [| rewrite Kw_size, Khash_size, Klit_bufsize; exact (conj Ews (conj Ehs Elbs))].
    unfold DeflKit6uE.RZE.
    split; [exact Cw'|]. split; [exact Cp'|]. split; [exact Ch'|]. split; [exact Zs'|]. split; [exact Zi'|].
    split.
    { unfold zsl_outA6u, cs_output in *. rewrite Kout_rev. eapply cells_agree_out; [exact Hag | | cbn; lia_min | lia_min | lia_min | exact Zo].
      intros x Hx Hin. unfold FillWin6uAE.LFE in Hin. rewrite Ews, Ehs in Hin. cbn in Hin.
      apartFE 1%nat 7%nat A17. apartFE 2%nat 7%nat A27. apartFE 3%nat 7%nat A37. apartFE 4%nat 7%nat A47. apartFE 6%nat 7%nat A67. apartFE 0%nat 7%nat A07.
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]]]]]]];
        first [ solve [clear - Hx Hin A17 Eout Hao Hol; lia] | solve [clear - Hx Hin A27 Eout Hao Hol; lia]
              | solve [clear - Hx Hin A37 Eout Hao Hol; lia] | solve [clear - Hx Hin A47 Eout Hao Hol; lia]
              | solve [clear - Hx Hin A67 Eout Hao Hol; lia] | solve [clear - Hx Hin A07 Eout Hao Hol HKF HFR0; lia] | lia_min ]. }
    split.
    { unfold DeflKit6uE.RZmiscE. split; [split; [exact (trees_rod_clear_agree R6u _ m m' (proj1 HRC) Hag HFM) | exact (got_agree6u _ m m' (proj2 HRC) Hag HFM)]|].
      split; [exact HROM'|].
      split; [unfold DeflKit6uE.GDoE; rewrite Kout_rev; eapply agree_out_trans; [exact HAG | eapply agree_out_weaken; [exact Hag | exact HFG]]|].
      split; [intros x Hx; apply HGR'; apply MF; exact Hx|].
      intros x Hx. apply HGR'. apply HGR. exact Hx. }
    unfold DeflKit6uE.CSTE. rewrite Kwl, Kpl, Khl, Kin, Kout_rev, Kavail_out, Ews, Ehs. repeat split; first [reflexivity | assumption | lia_min]. }
  split; [rewrite <- Ews, <- Ehs; exact HWF'|]. split; [exact HBS'|]. split; [exact R2|]. split; [| exact Hfr].
  intros a w v Hc Ha1 Ha2.
  apply (cell_agree_out s6u_segs (LFW X) m m' a w v Hag); [| lia_min | lia_min | exact Hc].
  intros x Hx Hin. unfold FillWin6uAE.LFE in Hin. rewrite Ews, Ehs in Hin. cbn in Hin.
  apartFE 0%nat 1%nat A01. apartFE 0%nat 2%nat A02. apartFE 0%nat 3%nat A03. apartFE 0%nat 4%nat A04. apartFE 0%nat 6%nat A06.
  destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]]]]]]].
    first [ solve [clear - Hx Hin Ha1 Ha2; lia] | solve [clear - Hx Hin Ha1 Ha2 A01; lia] | solve [clear - Hx Hin Ha1 Ha2 A02; lia]
          | solve [clear - Hx Hin Ha1 Ha2 A03; lia] | solve [clear - Hx Hin Ha1 Ha2 A04; lia] | solve [clear - Hx Hin Ha1 Ha2 A06; lia] | lia_min ].
    first [ solve [clear - Hx Hin Ha1 Ha2; lia] | solve [clear - Hx Hin Ha1 Ha2 A01; lia] | solve [clear - Hx Hin Ha1 Ha2 A02; lia]
          | solve [clear - Hx Hin Ha1 Ha2 A03; lia] | solve [clear - Hx Hin Ha1 Ha2 A04; lia] | solve [clear - Hx Hin Ha1 Ha2 A06; lia] | lia_min ].
    first [ solve [clear - Hx Hin Ha1 Ha2; lia] | solve [clear - Hx Hin Ha1 Ha2 A01; lia] | solve [clear - Hx Hin Ha1 Ha2 A02; lia]
          | solve [clear - Hx Hin Ha1 Ha2 A03; lia] | solve [clear - Hx Hin Ha1 Ha2 A04; lia] | solve [clear - Hx Hin Ha1 Ha2 A06; lia] | lia_min ].
    first [ solve [clear - Hx Hin Ha1 Ha2; lia] | solve [clear - Hx Hin Ha1 Ha2 A01; lia] | solve [clear - Hx Hin Ha1 Ha2 A02; lia]
          | solve [clear - Hx Hin Ha1 Ha2 A03; lia] | solve [clear - Hx Hin Ha1 Ha2 A04; lia] | solve [clear - Hx Hin Ha1 Ha2 A06; lia] | lia_min ].
    first [ solve [clear - Hx Hin Ha1 Ha2; lia] | solve [clear - Hx Hin Ha1 Ha2 A01; lia] | solve [clear - Hx Hin Ha1 Ha2 A02; lia]
          | solve [clear - Hx Hin Ha1 Ha2 A03; lia] | solve [clear - Hx Hin Ha1 Ha2 A04; lia] | solve [clear - Hx Hin Ha1 Ha2 A06; lia] | lia_min ].
    first [ solve [clear - Hx Hin Ha1 Ha2; lia] | solve [clear - Hx Hin Ha1 Ha2 A01; lia] | solve [clear - Hx Hin Ha1 Ha2 A02; lia]
          | solve [clear - Hx Hin Ha1 Ha2 A03; lia] | solve [clear - Hx Hin Ha1 Ha2 A04; lia] | solve [clear - Hx Hin Ha1 Ha2 A06; lia] | lia_min ].
    first [ solve [clear - Hx Hin Ha1 Ha2; lia] | solve [clear - Hx Hin Ha1 Ha2 A01; lia] | solve [clear - Hx Hin Ha1 Ha2 A02; lia]
          | solve [clear - Hx Hin Ha1 Ha2 A03; lia] | solve [clear - Hx Hin Ha1 Ha2 A04; lia] | solve [clear - Hx Hin Ha1 Ha2 A06; lia] | lia_min ].
    first [ solve [clear - Hx Hin Ha1 Ha2; lia] | solve [clear - Hx Hin Ha1 Ha2 A01; lia] | solve [clear - Hx Hin Ha1 Ha2 A02; lia]
          | solve [clear - Hx Hin Ha1 Ha2 A03; lia] | solve [clear - Hx Hin Ha1 Ha2 A04; lia] | solve [clear - Hx Hin Ha1 Ha2 A06; lia] | lia_min ].
    first [ solve [clear - Hx Hin Ha1 Ha2; lia] | solve [clear - Hx Hin Ha1 Ha2 A01; lia] | solve [clear - Hx Hin Ha1 Ha2 A02; lia]
          | solve [clear - Hx Hin Ha1 Ha2 A03; lia] | solve [clear - Hx Hin Ha1 Ha2 A04; lia] | solve [clear - Hx Hin Ha1 Ha2 A06; lia] | lia_min ].
    first [ solve [clear - Hx Hin Ha1 Ha2; lia] | solve [clear - Hx Hin Ha1 Ha2 A01; lia] | solve [clear - Hx Hin Ha1 Ha2 A02; lia]
          | solve [clear - Hx Hin Ha1 Ha2 A03; lia] | solve [clear - Hx Hin Ha1 Ha2 A04; lia] | solve [clear - Hx Hin Ha1 Ha2 A06; lia] | lia_min ].
    first [ solve [clear - Hx Hin Ha1 Ha2; lia] | solve [clear - Hx Hin Ha1 Ha2 A01; lia] | solve [clear - Hx Hin Ha1 Ha2 A02; lia]
          | solve [clear - Hx Hin Ha1 Ha2 A03; lia] | solve [clear - Hx Hin Ha1 Ha2 A04; lia] | solve [clear - Hx Hin Ha1 Ha2 A06; lia] | lia_min ].
Qed.


End Walk.
End FXG.
