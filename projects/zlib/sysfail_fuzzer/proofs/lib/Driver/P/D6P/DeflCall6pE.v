(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflCall6pE to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/DeflSlow6_4.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
(* Modified by Theorem Labs, 2026-12. Use the shared deflate window contract. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateWindow Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBlock Require Spec.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Callee6p TreesRod6p TreesApi6p DeflBlkApi6p Lmatch6_runp FillWin6ApE FillWin6DpE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflBlkApi6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflSlow6_1pE DeflSlow6_4pE.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflKit6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import FillWinMemE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.    
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Local Ltac lia_split H := first [ destruct H as [H|H]; [lia_min | lia_split H] | lia_min ].    
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
 
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis MEMCPY : memcpy_run6p.
Hypothesis MEMSET : memset_run6p.
Hypothesis ADLER : adler32_run6p ROM.
Hypothesis TFBITS : tr_flush_bits_run6p.
Hypothesis TFB : tr_flush_block_run6p FBSAFE.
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
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp K FR.
 
Hypothesis HKF : FR + 208 <= K.
Hypothesis HFR0 : 0 < FR.
Local Abbreviation DI := (DeflKit6pE.DI ROM mem S p zp ds sp K FR).
Local Abbreviation Fd := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.Fd S p zp ds sp K).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.GD S p zp ds sp K FR).
Local Abbreviation GDo := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.GDo S p zp ds sp K FR).
Local Abbreviation BRm := (BR DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.Fd S p zp ds sp K) mem S p PBL).
Local Abbreviation RZ := (DeflKit6pE.RZ ROM mem S p zp ds sp K FR).
Local Abbreviation RZmisc := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.RZmisc ROM mem S p zp ds sp K FR).
Local Abbreviation CST := (DeflKit6pE.CST ds).

Let HL : ZRH6p K mem S sp p (zin0 zp) ds := ZRH6pE_L _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HI0 : arr_len (cs_input (ds_strm ds)) = 0 := ZRH6pE_I0 _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HIN64 : 0 <= zp_in zp < 2 ^ 64 := ZRH6pE_IN _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

Let GDI : forall x, in_franges OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflCall6pE.FXG.Walk.GD x -> IMG6P_LO <= x < IMG6P_HI -> False := GD_img _ _ _ _ _ _ _ _ _ _ _ HH.
Let GDoI : forall st x, in_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflCall6pE.FXG.Walk.GDo st) x -> Z.of_nat (length (cs_out_rev st)) <= OLEN0 + AV0 -> IMG6P_LO <= x < IMG6P_HI -> False
  := GDo_img _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd zin0 zp_in zp_out] in H; unfold ds6p_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Ltac mappedF i H :=
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, dsl_SIZE, zsl_SIZE in H.

 
 
 

 
Lemma RZ_agree : forall m1 m m' w pv hd st (Fc : franges),
  RZ m1 m w pv hd st -> agree_out Fc m m' ->
  (forall x, in_franges Fc x -> in_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflCall6pE.FXG.Walk.GDo st) x) ->
  (forall x : word, in_franges Fc (bv_unsigned x) -> m x <> None) ->
  disj_franges Fc W (2 * ws) -> disj_franges Fc PV (2 * ws) -> disj_franges Fc HD (2 * hs) ->
  disj_franges Fc strm 112 -> disj_franges Fc INP ILEN -> disj_franges Fc OUTB (OLEN0 + AV0) ->
  (forall x, m x <> None -> m' x <> None) ->
  RZ m1 m' w pv hd st.
Proof using GDoI HRL HI0.
  intros m1 m m' w pv hd st Fc HR Hag HG HM DW DP DH DS DI DO HGR'.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  unfold DeflKit6pE.RZ.
  split; [eapply cells_agree_out; [exact Hag | rewrite Lw; intros x Hx; apply DW; lia | cbn; lia | lia | rewrite Lw; lia | exact Cw]|].
  split; [eapply cells_agree_out; [exact Hag | rewrite Lp; exact DP | cbn; lia | lia | rewrite Lp; lia | exact Cp]|].
  split; [eapply cells_agree_out; [exact Hag | rewrite Lh; exact DH | cbn; lia | lia | rewrite Lh; lia | exact Ch]|].
  split; [eapply zsl_scalars_agree; [exact Zs | exact Hag | unfold zsl_SIZE; exact DS | lia | unfold zsl_SIZE; lia]|].
  split; [apply zsl_input_nil; rewrite Ein; exact HI0|].
  split.
  { unfold zsl_outA in *. eapply cells_agree_out; [exact Hag | intros x Hx; apply DO; lia | cbn; lia | lia | lia | exact Zo]. }
  split; [| exact HC].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.RZmisc. split; [split; [exact (trees_rod_clear_agree R6p Fc m m' (proj1 HRC) Hag HM) | exact (got_agree Fc m m' (proj2 HRC) Hag HM)]|].
  split; [exact (rom_agree ROM Fc m m' HRL HRD Hag ltac:(intros x Hx; exact (GDoI st x (HG x Hx) ltac:(lia))))|].
  split; [eapply agree_out_trans; [exact HAG | eapply agree_out_weaken; [exact Hag | exact HG]]|].
  split; [intros x Hx; apply HGR'; apply MF; exact Hx|].
  intros x Hx. apply HGR'. apply HGR. exact Hx.
Qed.

 
 
 

 
Lemma call_lm : forall regs m1 m X cur (ra' : word),
  DI m1 m X -> ret_ok ra' ->
  (forall i, 0 <= i < 2 * ws -> 0 <= arr_get (ds_window X) i < 256) ->
  (forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev X) i < 65536) ->
  0 <= ds_strstart X -> ds_strstart X + 258 < 2 * ws ->
  ds_w_mask X = ws - 1 -> 0 <= ds_prev_length X <= 258 -> 0 <= ds_nice_match X <= 258 ->
  0 <= ds_lookahead X < 2 ^ 31 -> 0 <= ds_good_match X < 2 ^ 31 -> 0 <= ds_max_chain_length X < 2 ^ 31 ->
  0 <= (if ds_good_match X <=? ds_prev_length X then Z.shiftr (ds_max_chain_length X) 2 else ds_max_chain_length X) ->
  1 <= cur < 2 ^ 31 -> Forall (fun c => 0 <= c < ds_strstart X) (lm_visited X cur) ->
  getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw S -> getr regs 11 = zw cur ->
  exists R m' ms,
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f_longest_match) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ fst (longest_match X cur) = set_match_start X ms
    /\ DI m1 m' (set_match_start X ms)
    /\ getr R 10 = zw (snd (longest_match X cur)) /\ getr R 2 = zw SP
    /\ getr R 8 = getr regs 8 /\ getr R 9 = getr regs 9 /\ getr R 18 = getr regs 18
    /\ getr R 19 = getr regs 19 /\ getr R 20 = getr regs 20 /\ getr R 21 = getr regs 21 /\ getr R 22 = getr regs 22
    /\ (forall r : reg, reg_in r lmatch_clob = false -> getr R r = getr regs r).
Proof using GDoI HFR0 HKF HRL HWF HI0.
  intros regs m1 m X cur ra' HDI Hret Hwb Hpb Hs0 Hs258 Hwm Hpl Hnice Hlook Hgood Hchain Hch1 Hcur Hvis P1 P2 P10 P11.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold dsl_pendA in Hpend. rewrite Epbl in Hpend.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_wsz _ HWF) as Wws.
  apartF 0%nat 1%nat A01. apartF 0%nat 2%nat A02. apartF 0%nat 3%nat A03. apartF 1%nat 2%nat A12. apartF 1%nat 3%nat A13.
  destruct (longest_match_ms X cur) as [ms Ems].
  destruct (DeflateWindow.Spec.find (longest_match_correct m S SP p X ra' Hret Hsc
              ltac:(unfold ds6p_windowA; exact Cw) ltac:(unfold ds6p_prevA; exact Cp)
              ltac:(rewrite Lw; exact Hwb) ltac:(rewrite Lp; exact Hpb)
              ltac:(unfold ds6p_SIZE, dsl_SIZE; lia) ltac:(rewrite Lw; lia) ltac:(rewrite Lp; lia) ltac:(lia)
              ltac:(unfold ds6p_SIZE, dsl_SIZE; lia) ltac:(rewrite Lw; lia) ltac:(rewrite Lp; lia) ltac:(unfold ds6p_SIZE, dsl_SIZE; rewrite Lw; lia) ltac:(unfold ds6p_SIZE, dsl_SIZE; rewrite Lp; lia)
              ltac:(intros x Hx; apply MF; lia) MS
              ltac:(rewrite Lw; lia) ltac:(rewrite Lp, Hwm; lia) Hpl Hnice Hlook Hgood Hchain ltac:(lia)
              regs cur P1 P2 P10 P11 Hch1 Hcur Hvis))
    as (R & m' & Hms & R10 & R2 & R8 & R9 & R18 & R19 & R20 & R21 & R22 & Hfr & Hsc' & Outside & HGR').
  pose proof (DeflateBlock.Spec.outside Outside) as Hag.
  exists R, m', ms. split; [exact Hms|]. split; [exact Ems|].
  rewrite Ems in Hsc'.
  assert (HFG : forall x, in_franges [(SP - 64, 64); (S + 176, 4)] x -> in_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflCall6pE.FXG.Walk.GDo (ds_strm X)) x).
  { intros x Hx. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.in_GDo. cbn in Hx. first [ destruct Hx as [Hx|[Hx|[]]]; [first [left; lia | lia] | first [right; left; lia | lia]] | lia ]. }
  assert (HFM : forall x : word, in_franges [(SP - 64, 64); (S + 176, 4)] (bv_unsigned x) -> m x <> None).
  { intros x Hx. cbn in Hx. destruct Hx as [Hx|[Hx|[]]]; [apply MF; lia | apply MS; unfold ds6p_SIZE, dsl_SIZE; lia]. }
  split.
  { split.
    {  
      unfold BR. split; [exact Hsc'|].
      split; [unfold ds6p_arrays in *; dsred; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflSlow6_4pE.arrays_agree_out; [exact Har | exact Hag | intros x Hx; cbn in Hx; lia | lia | lia]|].
      split; [exact Hlens|].
      split; [dsred; eapply cells_agree_out; [exact Hag | intros x Hx Hin; cbn in Hin; apartF 1%nat 5%nat A15; apartF 0%nat 5%nat A05; lia | cbn; lia | lia | lia | exact Hpend]|].
      split; [dsred; exact Epbl|].
      split; [eapply agree_out_trans; [exact HagF | eapply agree_out_weaken; [exact Hag | intros x Hx; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.in_Fd; cbn in Hx; first [ destruct Hx as [Hx|[Hx|[]]]; [first [left; lia | lia] | first [right; left; lia | lia]] | lia ]]]|].
      split; [intros x Hx; apply HGR'; apply MS; exact Hx|]. split; [intros x Hx; apply HGR'; apply MP; exact Hx|].
      intros x Hx. apply HGR'. apply HGR0. exact Hx. }
    split; [| dsred; exact (conj Ews (conj Ehs Elbs))].
    dsred. eapply (RZ_agree m1 m m' _ _ _ _ [(SP - 64, 64); (S + 176, 4)] HR Hag HFG HFM); try exact HGR'.
    - intros x Hx Hin; cbn in Hin; lia.
    - intros x Hx Hin; cbn in Hin; lia.
    - apartF 0%nat 4%nat A04. apartF 1%nat 4%nat A14. intros x Hx Hin; cbn in Hin; lia.
    - apartF 0%nat 6%nat A06. apartF 1%nat 6%nat A16. intros x Hx Hin; cbn in Hin; lia.
    - intros x Hx. exfalso. pose proof HI0. lia.
    - apartF 0%nat 7%nat A07. apartF 1%nat 7%nat A17. intros x Hx Hin; cbn in Hin; lia. }
  split; [exact R10|]. split; [exact R2|]. split; [exact R8|]. split; [exact R9|]. split; [exact R18|].
  split; [exact R19|]. split; [exact R20|]. split; [exact R21|]. split; [exact R22|]. exact Hfr.
Qed.


 
 
 

Definition Ffb : franges := [(S, ds6p_SIZE); (PB, PBL); (SP - TFB_FRAME, TFB_FRAME); (strm + 88, 4)].

Lemma call_fb : forall regs m1 m X (ra' : word) (buf : option Z) (bufp len last : Z),
  DI m1 m X -> ret_ok ra' ->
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
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f__tr_flush_block) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ DI m1 m' (tr_flush_block X buf len last)
    /\ (forall a w v, cell DPSImg.psegsS m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell DPSImg.psegsS m' a w v)
    /\ (forall r : reg, reg_in r TFB_CLOB = false -> getr R r = getr regs r).
Proof using GDI HFR0 HKF HRL HWF MEMCPY MEMSET TFB HI0.
  intros regs m1 m X ra' buf bufp len last HDI Hret Hsafe HBI Hlast Hlen Hwb Hbuf P10 P11 P12 P13 P2 P1.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (BA1 & BA2 & BA3 & _). pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_lbs _ HWF) as Wlbs.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. apartF 0%nat 6%nat A06. apartF 1%nat 6%nat A16. apartF 5%nat 6%nat A56. apartF 1%nat 5%nat A15.
  mappedF 6%nat M6.
  assert (HBRH : BRH Ffb S p PBL).
  { unfold BRH, Ffb, ds6p_SIZE, dsl_SIZE, TFB_FRAME. split; [lia_min|]. split; [lia_min|]. split; [lia_min|].
    split; [intros x Hx; cbn; lia_min|]. split; [intros x Hx; cbn; lia_min|]. split; [intros x Hx; cbn; lia_min|]. intros x Hx; cbn; lia_min. }
  assert (HFS : sub_franges Ffb S dsl_SIZE) by (unfold Ffb, ds6p_SIZE, dsl_SIZE; intros x Hx; cbn; lia_min).
  assert (Hcf : call_frame Ffb m S PB PBL SP TFB_FRAME).
  { unfold call_frame, Ffb, TFB_FRAME, ds6p_SIZE, dsl_SIZE. split; [lia_min|]. split; [intros x Hx; cbn; lia_min|].
    split; [intros x Hx; apply MF; lia_min|]. split; lia_min. }
  assert (Hsrc : fb_src Ffb m p X buf bufp len).
  { unfold fb_src. destruct buf as [off|]; [|exact Hbuf]. destruct Hbuf as (Hbp & Ho & Hrest).
    split; [exact Hbp|]. split; [lia_min|]. intros Hnz. pose proof (Hrest Hnz) as Hol'.
    split; [lia_min|]. split; [lia_min|]. split; [exact Cw|]. split; [intros j Hj; apply Hwb; lia_min|].
    split; [lia_min|]. split; [lia_min|]. rewrite Lw.
    apartF 1%nat 2%nat A12. apartF 2%nat 5%nat A25. apartF 0%nat 2%nat A02. apartF 2%nat 6%nat A26.
    unfold Ffb, TFB_FRAME, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; lia_min. }
  assert (Hstrm' : fb_strm Ffb m S p PBL SP X).
  { unfold fb_strm, Ffb, TFB_FRAME, ds6p_SIZE, dsl_SIZE. split; [exact (zsl_data_type DPSImg.psegsS _ _ _ _ _ Zs)|].
    split; [lia_min|]. split; [lia_min|]. split; [intros x Hx; cbn; lia_min|].
    split; [intros x Hx; apply HGR; apply M6; lia_min|]. split; [lia_min|]. split; lia_min. }
  destruct (TFB Ffb m m S p PBL X ra' regs SP buf bufp len last MEMSET MEMCPY
              HBRH HFS Hret (BR_self DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc _ Ffb _ _ _ _ _ _ HB) HBI (proj1 HRC) Hsafe Hlast Hlen Hcf Hsrc Hstrm' P10 P11 P12 P13 P2 P1)
    as (R & m' & Hms & HB' & Cdt' & Hrod' & Hfr). unfold A6P_TR_FLUSH_BLOCK in Hms. symex_pc_lit_in Hms.
  destruct (BR_back DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflCall6pE.FXG.Walk.Fd Ffb mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold Ffb, TFB_FRAME, ds6p_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[Hx|[]]]]]; cbn in Hx; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.in_Fd; lia_min. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  exists R, m'. split; [exact Hms|].
  assert (HFM : forall x : word, in_franges Ffb (bv_unsigned x) -> m x <> None).
  { unfold Ffb, TFB_FRAME, ds6p_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[Hx|[]]]]]; cbn in Hx;
      [apply MS; exact Hx | apply MP; exact Hx | apply MF; lia_min | apply HGR; apply M6; lia_min]. }
  split.
  { split; [exact HB2|].
    pose proof (tfb_sizes X buf len last) as Esz. unfold ds_sizes in Esz. injection Esz as Esz1 Esz2 Esz3.
    split; [| rewrite Esz1, Esz2, Esz3; exact (conj Ews (conj Ehs Elbs))].
    rewrite tfb_window, tfb_prev, tfb_head.
    pose proof (tfb_io X buf len last) as EIO. unfold ds_io, cs_io in EIO. injection EIO as Ein' Eni' Eai' Eor' Eao' Eti' Eto' Emsg' Eadl'.
    unfold DeflKit6pE.RZ.
    split; [eapply cells_agree_out; [exact Hag | rewrite Lw | cbn; lia_min | lia_min | rewrite Lw; lia_min | exact Cw];
           apartF 1%nat 2%nat A12; apartF 2%nat 5%nat A25; apartF 0%nat 2%nat A02; apartF 2%nat 6%nat A26;
           unfold Ffb, TFB_FRAME, ds6p_SIZE, dsl_SIZE; intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; lia_min|].
    split; [eapply cells_agree_out; [exact Hag | rewrite Lp | cbn; lia_min | lia_min | rewrite Lp; lia_min | exact Cp];
           apartF 1%nat 3%nat A13; apartF 3%nat 5%nat A35; apartF 0%nat 3%nat A03; apartF 3%nat 6%nat A36;
           unfold Ffb, TFB_FRAME, ds6p_SIZE, dsl_SIZE; intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; lia_min|].
    split; [eapply cells_agree_out; [exact Hag | rewrite Lh | cbn; lia_min | lia_min | rewrite Lh; lia_min | exact Ch];
           apartF 1%nat 4%nat A14; apartF 4%nat 5%nat A45; apartF 0%nat 4%nat A04; apartF 4%nat 6%nat A46;
           unfold Ffb, TFB_FRAME, ds6p_SIZE, dsl_SIZE; intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; lia_min|].
    split.
    { rewrite tfb_strm_eq. unfold zsl_scalars. rewrite <- zsl_vals_data_type.
      eapply (fields_agree_field DPSImg.psegsS Ffb m m' strm zsl_layout (zsl_vals zp S (ds_strm X)) zsl_SIZE 11 88 4%nat);
        [exact Zs | reflexivity | vm_compute; reflexivity | exact zsl_layout_within | exact Hag | | exact Cdt' | lia_min | unfold zsl_SIZE; lia_min].
      unfold Ffb, TFB_FRAME, ds6p_SIZE, dsl_SIZE, zsl_SIZE. intros x [Hin|[Hin|[Hin|[Hin|[]]]]] Hx; cbn in Hin; lia_min. }
    split; [apply zsl_input_nil; rewrite Ein', Ein; exact HI0|].
    split; [unfold zsl_outA, cs_output in *; rewrite Eor'; eapply cells_agree_out; [exact Hag | | cbn; lia_min | lia_min | lia_min | exact Zo];
           apartF 1%nat 7%nat A17; apartF 5%nat 7%nat A57; apartF 0%nat 7%nat A07; apartF 6%nat 7%nat A67;
           unfold Ffb, TFB_FRAME, ds6p_SIZE, dsl_SIZE; intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; lia_min|].
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.RZmisc. split; [split; [exact (trees_rod_clear_agree R6p Ffb m m' (proj1 HRC) Hag HFM) | exact (got_agree Ffb m m' (proj2 HRC) Hag HFM)]|].
      split; [refine (rom_agree ROM Ffb m m' HRL HRD Hag _); unfold Ffb, TFB_FRAME, ds6p_SIZE, dsl_SIZE; intros x [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; apply GDI; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.in_GD; lia_min|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.GDo; rewrite Eor'; eapply agree_out_trans; [exact HAG | eapply agree_out_weaken; [exact Hag |]];
             unfold Ffb, TFB_FRAME, ds6p_SIZE, dsl_SIZE; intros x [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.in_GDo _ _ _ _ _ _ _ (ds_strm X)); lia_min|].
      split; [intros x Hx; apply HGR'; apply MF; exact Hx|].
      intros x Hx. apply HGR'. apply HGR. exact Hx. }
    unfold DeflKit6pE.CST. rewrite Ein', Eor', Eao'. exact HC. }
  split; [| exact Hfr].
  intros a w v Hc Ha1 Ha2. unfold TFB_FRAME, ds6p_SIZE, dsl_SIZE in *.
  apply (cell_agree_out DPSImg.psegsS Ffb m m' a w v Hag); [| lia_min | lia_min | exact Hc].
  unfold Ffb, TFB_FRAME, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[Hin|[]]]]]; cbn in Hin; lia_min.
Qed.


 
 
 

Local Abbreviation LFW X := (FillWin6ApE.LF S SP p X).

Lemma call_fw : forall regs m1 m X (ra' : word),
  DI m1 m X -> ret_ok ra' ->
  fw_wf ws hs X -> ds_lookahead X < MIN_LOOKAHEAD -> rb_wrap (ds_wrap X) ->
  getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw S ->
  exists R m',
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f_fill_window) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ DI m1 m' (fill_window X)
    /\ fw_wf ws hs (fill_window X)
    /\ getr R 2 = zw SP
    /\ (forall a w v, cell DPSImg.psegsS m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell DPSImg.psegsS m' a w v)
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof using ADLER GDI HFR0 HKF HL HRL HWF MEMCPY MEMSET HI0 HIN64.
  intros regs m1 m X ra' HDI Hret HWFX Hlook Hwrap P1 P2 P10.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold dsl_pendA in Hpend. rewrite Epbl in Hpend.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs. pose proof (wf_lbs _ HWF) as Wlbs.
  mappedF 2%nat M2. mappedF 3%nat M3. mappedF 4%nat M4. mappedF 6%nat M6.
  assert (HFW : fw_preE DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc 192 m S SP p zp X).
  { constructor.
    - unfold zst. split; [exact Hsc|]. split; [exact Cw|]. split; [exact Cp|]. split; [exact Ch|].
      split; [exact Zs | exact Zi].
    - rewrite Ews, Ehs. exact HWFX.
    - exact Hlook.
    - intros x Hx. apply MF. lia_min.
    - intros x Hx. apply MS. unfold ds6p_SIZE, dsl_SIZE in *. lia_min.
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
    - exact HIN64.
    - rewrite Ein. exact HI0.
    - unfold fw_regionsE. rewrite Ews, Ehs. unfold dsl_SIZE, zsl_SIZE. cbn [apart_all apart_from].
      repeat split; unfold apart; cbn [fst snd];
      [ apartF 0%nat 1%nat A; lia_min | apartF 0%nat 2%nat A; lia_min | apartF 0%nat 3%nat A; lia_min | apartF 0%nat 4%nat A; lia_min
      | apartF 0%nat 6%nat A; lia_min
      | apartF 1%nat 2%nat A; lia_min | apartF 1%nat 3%nat A; lia_min | apartF 1%nat 4%nat A; lia_min | apartF 1%nat 6%nat A; lia_min
      | apartF 2%nat 3%nat A; lia_min | apartF 2%nat 4%nat A; lia_min | apartF 2%nat 6%nat A; lia_min
      | apartF 3%nat 4%nat A; lia_min | apartF 3%nat 6%nat A; lia_min
      | apartF 4%nat 6%nat A; lia_min ]. }
  assert (HLFI : forall x, in_franges (LFW X) x -> IMG6P_LO <= x < IMG6P_HI -> False).
  { intros x Hx. apply GDI. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.in_GD. unfold FillWin6ApE.LF in Hx. rewrite Ews, Ehs in Hx. cbn in Hx. lia_min. }
  destruct (DeflateWindow.Spec.invoke (fill_window_correct m S SP p zp X ra' regs ROM Hret HFW Hwrap (zrh_HD _ _ _ _ _ _ _ HL) (zrh_PV _ _ _ _ _ _ _ HL)
              HRD HRL MEMCPY MEMSET ADLER HLFI P1 P2 P10))
    as (R & m' & Hms & R2 & Hfr & Hzst & HWF' & HK & Outside & HGR' & HROM').
  pose proof (DeflateBlock.Spec.outside Outside) as Hag.
  exists R, m'. split; [exact Hms|].
  set (X' := fill_window X) in *.
  pose proof (fw_rest_fill_window X) as EK. fold X' in EK. unfold fw_rest in EK.
  injection EK as Kstatus Kpending_buf Kpending_buf_size Kpending_out Kpending Kwrap Kgzhead Kgzindex Kmethod Klast_flush Kw_size Kw_bits Kw_mask Kwindow_size Khash_size Khash_bits Khash_mask Khash_shift Kmatch_length Kprev_match Kmatch_available Kprev_length Kmax_chain_length Kmax_lazy_match Klevel Kstrategy Kgood_match Knice_match Kdyn_ltree_fc Kdyn_ltree_dl Kdyn_dtree_fc Kdyn_dtree_dl Kbl_tree_fc Kbl_tree_dl Kl_max_code Kd_max_code Kbl_max_code Kbl_count Kheap Kheap_len Kheap_max Kdepth Klit_bufsize Ksym_next Ksym_end Kopt_len Kstatic_len Kmatches Kbi_buf Kbi_valid Kinput Kout_rev Kavail_out Ktotal_out Kmsg Kdata_type.
  destruct HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  destruct Hzst as (Hsc' & Cw' & Cp' & Ch' & Zs' & Zi').
  assert (HFG : forall x, in_franges (LFW X) x -> in_franges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflCall6pE.FXG.Walk.GDo (ds_strm X)) x).
  { intros x Hx. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.in_GDo. unfold FillWin6ApE.LF in Hx. rewrite Ews, Ehs in Hx. cbn in Hx.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]].
    11: lia_min. 10: lia_min. 9: lia_min. 8: lia_min.
    7: lia_min. 6: lia_min. 5: lia_min. 4: lia_min.
    3: lia_min. 2: lia_min. 1: left; lia_min. }
  assert (HFM : forall x : word, in_franges (LFW X) (bv_unsigned x) -> m x <> None).
  { intros x Hx. unfold FillWin6ApE.LF in Hx. rewrite Ews, Ehs in Hx. cbn in Hx.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]].
    11: first [ apply MF; lia_min | apply MS; unfold ds6p_SIZE, dsl_SIZE; lia_min | apply HGR; first [apply M2; lia_min | apply M3; lia_min | apply M4; lia_min | apply M6; lia_min] ].
    10: first [ apply MF; lia_min | apply MS; unfold ds6p_SIZE, dsl_SIZE; lia_min | apply HGR; first [apply M2; lia_min | apply M3; lia_min | apply M4; lia_min | apply M6; lia_min] ].
    9: first [ apply MF; lia_min | apply MS; unfold ds6p_SIZE, dsl_SIZE; lia_min | apply HGR; first [apply M2; lia_min | apply M3; lia_min | apply M4; lia_min | apply M6; lia_min] ].
    8: first [ apply MF; lia_min | apply MS; unfold ds6p_SIZE, dsl_SIZE; lia_min | apply HGR; first [apply M2; lia_min | apply M3; lia_min | apply M4; lia_min | apply M6; lia_min] ].
    7: first [ apply MF; lia_min | apply MS; unfold ds6p_SIZE, dsl_SIZE; lia_min | apply HGR; first [apply M2; lia_min | apply M3; lia_min | apply M4; lia_min | apply M6; lia_min] ].
    6: first [ apply MF; lia_min | apply MS; unfold ds6p_SIZE, dsl_SIZE; lia_min | apply HGR; first [apply M2; lia_min | apply M3; lia_min | apply M4; lia_min | apply M6; lia_min] ].
    5: first [ apply MF; lia_min | apply MS; unfold ds6p_SIZE, dsl_SIZE; lia_min | apply HGR; first [apply M2; lia_min | apply M3; lia_min | apply M4; lia_min | apply M6; lia_min] ].
    4: first [ apply MF; lia_min | apply MS; unfold ds6p_SIZE, dsl_SIZE; lia_min | apply HGR; first [apply M2; lia_min | apply M3; lia_min | apply M4; lia_min | apply M6; lia_min] ].
    3: first [ apply MF; lia_min | apply MS; unfold ds6p_SIZE, dsl_SIZE; lia_min | apply HGR; first [apply M2; lia_min | apply M3; lia_min | apply M4; lia_min | apply M6; lia_min] ].
    2: first [ apply MF; lia_min | apply MS; unfold ds6p_SIZE, dsl_SIZE; lia_min | apply HGR; first [apply M2; lia_min | apply M3; lia_min | apply M4; lia_min | apply M6; lia_min] ].
    1: first [ apply MF; lia_min | apply MS; unfold ds6p_SIZE, dsl_SIZE; lia_min | apply HGR; first [apply M2; lia_min | apply M3; lia_min | apply M4; lia_min | apply M6; lia_min] ]. }
  split.
  { split.
    { unfold BR. split; [exact Hsc'|].
      split.
      { unfold ds6p_arrays, dsl_arrays in *. rewrite Kdyn_ltree_fc, Kdyn_ltree_dl, Kdyn_dtree_fc, Kdyn_dtree_dl, Kbl_tree_fc, Kbl_tree_dl, Kbl_count, Kheap, Kdepth.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflSlow6_4pE.arrays_agree_out (LFW X) m m'); [exact Har | exact Hag | | lia_min | lia_min].
        intros x Hx. unfold FillWin6ApE.LF in Hx. rewrite Ews, Ehs in Hx. cbn in Hx.
        apartF 1%nat 2%nat A12. apartF 1%nat 3%nat A13. apartF 1%nat 4%nat A14. apartF 1%nat 6%nat A16. apartF 0%nat 1%nat A01.
        destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]].
        11: lia_min. 10: lia_min. 9: lia_min. 8: lia_min.
        7: lia_min. 6: lia_min. 5: lia_min. 4: lia_min.
        3: lia_min. 2: lia_min. 1: lia_min. }
      split; [unfold tree_lens in *; rewrite Kdyn_ltree_fc, Kdyn_ltree_dl, Kdyn_dtree_fc, Kdyn_dtree_dl, Kbl_tree_fc, Kbl_tree_dl, Kbl_count, Kheap, Kdepth; exact Hlens|].
      split.
      { rewrite Kpending_buf. eapply cells_agree_out; [exact Hag | | cbn; lia_min | lia_min | lia_min | exact Hpend].
        intros x Hx Hin. unfold FillWin6ApE.LF in Hin. rewrite Ews, Ehs in Hin. cbn in Hin.
        apartF 1%nat 5%nat A15. apartF 2%nat 5%nat A25. apartF 3%nat 5%nat A35. apartF 4%nat 5%nat A45. apartF 5%nat 6%nat A56. apartF 0%nat 5%nat A05. lia_split Hin. }
      split; [rewrite Kpending_buf; exact Epbl|].
      split.
      { eapply agree_out_trans; [exact HagF | eapply agree_out_weaken; [exact Hag |]].
        intros x Hx; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.in_Fd; unfold FillWin6ApE.LF in Hx; rewrite Ews, Ehs in Hx; cbn in Hx.
        destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]]]]].
        11: lia_min. 10: lia_min. 9: lia_min. 8: lia_min.
        7: lia_min. 6: lia_min. 5: lia_min. 4: lia_min.
        3: lia_min. 2: lia_min. 1: left; lia_min. }
      split; [intros x Hx; apply HGR'; apply MS; exact Hx|]. split; [intros x Hx; apply HGR'; apply MP; exact Hx|].
      intros x Hx. apply HGR'. apply HGR0. exact Hx. }
    split; [| rewrite Kw_size, Khash_size, Klit_bufsize; exact (conj Ews (conj Ehs Elbs))].
    unfold DeflKit6pE.RZ.
    split; [exact Cw'|]. split; [exact Cp'|]. split; [exact Ch'|]. split; [exact Zs'|]. split; [exact Zi'|].
    split.
    { unfold zsl_outA, cs_output in *. rewrite Kout_rev. eapply cells_agree_out; [exact Hag | | cbn; lia_min | lia_min | lia_min | exact Zo].
      intros x Hx Hin. unfold FillWin6ApE.LF in Hin. rewrite Ews, Ehs in Hin. cbn in Hin.
      apartF 1%nat 7%nat A17. apartF 2%nat 7%nat A27. apartF 3%nat 7%nat A37. apartF 4%nat 7%nat A47. apartF 6%nat 7%nat A67. apartF 0%nat 7%nat A07. lia_split Hin. }
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.RZmisc. split; [split; [exact (trees_rod_clear_agree R6p _ m m' (proj1 HRC) Hag HFM) | exact (got_agree _ m m' (proj2 HRC) Hag HFM)]|].
      split; [exact HROM'|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.GDo; rewrite Kout_rev; eapply agree_out_trans; [exact HAG | eapply agree_out_weaken; [exact Hag | exact HFG]]|].
      split; [intros x Hx; apply HGR'; apply MF; exact Hx|].
      intros x Hx. apply HGR'. apply HGR. exact Hx. }
    unfold DeflKit6pE.CST. rewrite Kwl, Kpl, Khl, Kin, Kout_rev, Kavail_out, Ews, Ehs. repeat split; first [reflexivity | assumption | lia_min]. }
  split; [rewrite <- Ews, <- Ehs; exact HWF'|]. split; [exact R2|]. split; [| exact Hfr].
  intros a w v Hc Ha1 Ha2.
  apply (cell_agree_out DPSImg.psegsS (LFW X) m m' a w v Hag); [| lia_min | lia_min | exact Hc].
  intros x Hx Hin. unfold FillWin6ApE.LF in Hin. rewrite Ews, Ehs in Hin. cbn in Hin.
  apartF 0%nat 1%nat A01. apartF 0%nat 2%nat A02. apartF 0%nat 3%nat A03. apartF 0%nat 4%nat A04. apartF 0%nat 6%nat A06. lia_split Hin.
Qed.


 
 
 

End Walk.
End FXG.
