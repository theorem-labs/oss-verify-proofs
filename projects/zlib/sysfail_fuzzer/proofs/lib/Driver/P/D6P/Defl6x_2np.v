(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate Defl6x_2np to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/Defl6_4.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateSetters RefDeflateHdr4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Crc6p Defl6w_4p Defl6x_1p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.    
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

 

 
Definition HI (X : deflate_state) : Prop :=
  0 <= ds_bi_valid X < 8 /\ 0 <= ds_bi_buf X < 2 ^ 16 /\ ds_pending_out X = 0
  /\ 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 /\ 0 <= cs_total_out (ds_strm X) < 2 ^ 64.

Lemma tfb_id : forall X, 0 <= ds_bi_valid X < 8 -> tr_flush_bits X = X.
Proof.
  intros X H. unfold tr_flush_bits, bi_flush.
  rewrite (proj2 (Z.eqb_neq (ds_bi_valid X) 16) ltac:(lia)), (proj2 (Z.leb_gt 8 (ds_bi_valid X)) ltac:(lia)).
  reflexivity.
Qed.

Lemma HI_put_byte : forall X c, HI X -> HI (put_byte X c).
Proof.
  intros X c (B1 & B2 & Po & Av & Tt). unfold HI.
  rewrite DeflateSetters.bi_valid_put_byte, DeflateSetters.bi_buf_put_byte, DeflateSetters.pending_out_put_byte,
          DeflateSetters.strm_put_byte. repeat split; lia.
Qed.

Lemma HI_adler : forall X v, HI X -> HI (set_strm X (cset_adler (ds_strm X) v)).
Proof.
  intros X v (B1 & B2 & Po & Av & Tt). unfold HI.
  rewrite DeflateSetters.bi_valid_set_strm, DeflateSetters.bi_buf_set_strm, DeflateSetters.pending_out_set_strm,
          DeflateSetters.strm_set_strm. revert Av Tt. destruct (ds_strm X). cbn. intros. repeat split; lia.
Qed.

Lemma HI_status : forall X v, HI X -> HI (set_status X v).
Proof. intros X v H. destruct X. exact H. Qed.

Lemma HI_gzindex : forall X v, HI X -> HI (set_gzindex X v).
Proof. intros X v H. destruct X. exact H. Qed.

Lemma HI_flush : forall X, HI X -> 0 <= ds_pending X < 2 ^ 31 -> ds_pending (flush_pending X) = 0 -> HI (flush_pending X).
Proof.
  intros X HX Hp. pose proof HX as (B1 & B2 & Po & Av & Tt).
  unfold flush_pending. rewrite (tfb_id X B1). cbv zeta. rewrite wrap32_mod, (Z.mod_small (ds_pending X)) by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [L|L];
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [Z0|Z0] end;
     [intros _; exact HX|]);
    dsred;
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [P0|P0] end;
     intros H0; [| dsred in H0; lia]);
    unfold HI; dsred; cbn [cs_avail_out cs_total_out cset_avail_out cset_total_out];
    rewrite ?DeflateSetters.cs_avail_out_cs_emit, ?DeflateSetters.cs_total_out_cs_emit; repeat split;
    rewrite ?wrap64_mod; try lia;
    apply Z.mod_pos_bound; lia.
Qed.

Lemma fp_counts : forall X, HI X -> 0 <= ds_pending X < 2 ^ 31 ->
  0 <= ds_pending (flush_pending X) <= ds_pending X /\ cs_adler (ds_strm (flush_pending X)) = cs_adler (ds_strm X).
Proof.
  intros X HX Hp. pose proof HX as (B1 & B2 & Po & Av & Tt).
  unfold flush_pending. rewrite (tfb_id X B1). cbv zeta. rewrite wrap32_mod, (Z.mod_small (ds_pending X)) by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [L|L];
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [Z0|Z0] end;
     [split; [lia | reflexivity]|]);
    dsred;
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [P0|P0] end);
    dsred; cbn [cs_adler cset_avail_out cset_total_out]; rewrite ?DeflateSetters.cs_adler_cs_emit; split; lia.
Qed.

Lemma fp_keeps : forall X, HI X ->
  ds_pending_buf_size (flush_pending X) = ds_pending_buf_size X /\ ds_pending_buf (flush_pending X) = ds_pending_buf X
  /\ ds_gzhead (flush_pending X) = ds_gzhead X /\ ds_gzindex (flush_pending X) = ds_gzindex X.
Proof.
  intros X (B1 & _). unfold flush_pending. rewrite (tfb_id X B1). cbv zeta.
  repeat (match goal with |- context [if ?a then _ else _] => destruct a end); dsred; repeat split; reflexivity.
Qed.

Fixpoint str_loopm (fuel : nat) (gzh : gz_header) (str : list Z) (s : deflate_state) (beg : Z)
  : (deflate_state * Z) + deflate_state :=
  match fuel with
  | O => inl (s, beg)
  | Datatypes.S f =>
      let '(s1, beg1, stop) :=
        if ds_pending s =? ds_pending_buf_size s then
          let x := flush_pending (hcrc_update gzh s beg) in
          if negb (ds_pending x =? 0) then (x, beg, true) else (x, 0, false)
        else (s, beg, false) in
      if stop then inr s1
      else
        let val := buf_get str (ds_gzindex s1) in
        let s2 := put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) val in
        if val =? 0 then inl (s2, beg1) else str_loopm f gzh str s2 beg1
  end.

Lemma str_loopm_eq : forall n gzh str s beg,
  str_loop n gzh str s beg
  = match str_loopm n gzh str s beg with inl p => inl p | inr x => inr (set_last_flush x (-1)) end.
Proof.
  induction n as [|n IH]; intros gzh str s beg; [reflexivity|].
  cbn [str_loop str_loopm].
  destruct (ds_pending s =? ds_pending_buf_size s);
    [destruct (negb (ds_pending (flush_pending (hcrc_update gzh s beg)) =? 0)) |];
    cbv beta iota zeta; try reflexivity;
    match goal with |- context [if (buf_get ?a ?b =? 0) then _ else _] => destruct (buf_get a b =? 0) end;
    [reflexivity | apply IH | reflexivity | apply IH].
Qed.

Definition gzx_name (h : gz_header) (X : deflate_state) : deflate_state * bool :=
  match gzh_name h with
  | None => (set_status X COMMENT_STATE, false)
  | Some l =>
      match str_loopm (Datatypes.S (length l)) h l X (ds_pending X) with
      | inl (s1, beg1) => (set_status (set_gzindex (hcrc_update h s1 beg1) 0) COMMENT_STATE, false)
      | inr x => (x, true)
      end
  end.

Lemma gzx_name_eq : forall h X, ds_status X = NAME_STATE ->
  deflate_name_state h X = let '(st, b) := gzx_name h X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Proof.
  intros h X Hs. unfold deflate_name_state, gzx_name. rewrite Hs, Z.eqb_refl. cbv [negb].
  destruct (gzh_name h) as [l|]; [|reflexivity]. cbn [gz_str]. rewrite str_loopm_eq.
  destruct (str_loopm _ h l X (ds_pending X)) as [[s1 beg1]|x]; reflexivity.
Qed.

Lemma adler_crc_pending : forall X beg,
  cs_adler (ds_strm (crc_pending X beg))
  = crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) beg (ds_pending X - beg)).
Proof. intros X beg. unfold crc_pending. dsred. destruct (ds_strm X). reflexivity. Qed.

 
Lemma nul_len_zero : forall l, buf_get l (Z.of_nat (Defl6x_1p.nul_len l)) = 0.
Proof.
  induction l as [|b l IH]; [reflexivity|]. cbn [Defl6x_1p.nul_len]. destruct (Z.eqb_spec b 0) as [->|Nb]; [reflexivity|].
  unfold buf_get in *. rewrite Nat2Z.id in *. cbn [nth]. exact IH.
Qed.

Lemma buf_nz_lt : forall l i, 0 <= i <= Z.of_nat (Defl6x_1p.nul_len l) -> buf_get l i <> 0 -> i < Z.of_nat (Defl6x_1p.nul_len l).
Proof.
  intros l i Hi Hn. destruct (Z.eq_dec i (Z.of_nat (Defl6x_1p.nul_len l))) as [->|Ne]; [|lia].
  exfalso. apply Hn. apply nul_len_zero.
Qed.

Lemma nul_len_le : forall l, (Defl6x_1p.nul_len l <= length l)%nat.
Proof. induction l as [|b l IH]; [reflexivity|]. cbn [Defl6x_1p.nul_len length]. destruct (b =? 0); lia. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6_1p.HREGS S p flush sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.

 

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hfr); reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6p_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6p in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof (frame_img _ _ _ _ _ _ _ _ _ HF) as FRI.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DEFL_K6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  pose proof HRG as (P8 & P2 & P9 & P20).

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); first [reflexivity | assumption | symmetry; assumption] end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | symmetry; assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem DPSImg.psegsS _ _ _ _ _ Zs) as C.
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).



Definition dfCx2np : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrPS.f_deflate + 0x97c)); (addr! (AddrPS.f_deflate + 0x990)); (addr! (AddrPS.f_deflate + 0x9c0));
       (addr! (AddrPS.f_deflate + 0x9f0)); (addr! (AddrPS.f_deflate + 0x9fc)); (addr! (AddrPS.f_deflate + 0xa08));
       (addr! (AddrPS.f_deflate + 0xa30)); (addr! (AddrPS.f_deflate + 0xa94)); (addr! (AddrPS.f_deflate + 0xabc));
       (addr! (AddrPS.f_deflate + 0xad4)); (addr! (AddrPS.f_deflate + 0xd98));
       AddrPS.f_crc32; AddrPS.f_crc32_z; AddrPS.f__tr_flush_bits; AddrPS.f_memcpy; AddrPS.f_flush_pending] [].

Local Ltac runn pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPSImg.psegsS dfCx2np fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Abbreviation DI_put_byte := (Defl6w_4p.DI_put_byte ROM mem S p zp ds flush ra sp HF).
Local Ltac run_side :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac stA cf pins fuel dirs rds vbx pvx :=
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let segs := constr:(DPSImg.psegsS) in let C := constr:(cf) in let decl := constr:(NoRegions) in
  let rvals := constr:(NoVals) in
  symex_closed C; symex_closed dirs; symex_closed rdv; symex_closed pinsv; symex_closed vb; symex_closed decl;
  lazymatch goal with |- context [mkst ?regs ?pcw ?mem s6p_rom] =>
    let rom := constr:(s6p_rom) in
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pv in
    let sok := symex_decl2 segs C fuel dirs rdv pinsv vb decl nv pcz in
    let ss0 := constr:(entry_state pcz pinsv vb nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rdv ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let EE := constr:(mkE regs (pv ++ rvals) F0 F0') in
      let scsr := eval vm_compute in (rev scs) in
      assert (W5sc : scs_denot segs mem EE scsr);
      [ unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ] | ]
    end
  end.
Local Ltac stB := lazymatch goal with |- @ex _ _ => idtac | |- _ => symex_cbn; symex_auto end.
Local Ltac stC cf pins fuel dirs rds vbx pvx :=
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let segs := constr:(DPSImg.psegsS) in let C := constr:(cf) in let decl := constr:(NoRegions) in
  let rvals := constr:(NoVals) in
  symex_closed C; symex_closed dirs; symex_closed rdv; symex_closed pinsv; symex_closed vb; symex_closed decl;
  lazymatch goal with |- context [mkst ?regs ?pcw ?mem s6p_rom] =>
    let rom := constr:(s6p_rom) in
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pv in
    let sok := symex_decl2 segs C fuel dirs rdv pinsv vb decl nv pcz in
    let ss0 := constr:(entry_state pcz pinsv vb nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rdv ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let EE := constr:(mkE regs (pv ++ rvals) F0 F0') in
      let Hsc0 := fresh "Hsc0" in
      lazymatch goal with Hw : scs_denot _ _ _ _ |- _ =>
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hw |- *; apply Forall_of_rev; exact Hw);
        clear Hw
      end;
      assert (W5pins : pins_ok EE regs pinsv);
      [ cbn [pins_ok];
        repeat match goal with
               | |- context [reg_of_nat (Z.to_nat ?z)] =>
                   let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
                   change (reg_of_nat (Z.to_nat z)) with n
               end;
        symex_cbn;
        repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto
      | assert (W5vb : vb_goals EE vb);
        [ cbn [vb_goals]; symex_cbn;
          repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto
        | let fbv := eval vm_compute in (c_fb C) in
          assert (W5fb : fb_goals EE fbv);
          [ cbn [fb_goals]; symex_cbn;
            repeat match goal with |- _ /\ _ => split end; try exact I;
            try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto
          | ] ] ]
    end
  end.
Local Ltac stD1 cf pins fuel dirs rds vbx pvx :=
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let segs := constr:(DPSImg.psegsS) in let C := constr:(cf) in let decl := constr:(NoRegions) in
  let rvals := constr:(NoVals) in
  symex_closed C; symex_closed dirs; symex_closed rdv; symex_closed pinsv; symex_closed vb; symex_closed decl;
  lazymatch goal with |- context [mkst ?regs ?pcw ?mem s6p_rom] =>
    let rom := constr:(s6p_rom) in
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pv in
    let sok := symex_decl2 segs C fuel dirs rdv pinsv vb decl nv pcz in
    let ss0 := constr:(entry_state pcz pinsv vb nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rdv ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let EE := constr:(mkE regs (pv ++ rvals) F0 F0') in
      assert (W5sok : rg_goals segs mem EE sok);
      [ cbn [rg_goals];
        repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I
      | ]
    end
  end.
Local Ltac stE :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ =>
    unfold rg_goal; cbn [fst snd]; symex_cbn;
    repeat match goal with
           | |- context [Z.to_nat ?e] =>
               let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
           end;
    try (split; [lia|]); try (split; [lia|]); symex_auto
  end.
Local Ltac stEp :=
  lazymatch goal with
  | |- rg_goal _ _ _ _ =>
    unfold rg_goal; cbn [fst snd]; symex_cbn;
    repeat match goal with
           | |- context [Z.to_nat ?e] =>
               let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
           end;
    try (split; [lia|]); try (split; [lia|])
  | |- _ => idtac
  end.
Local Ltac stEs :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- rg_goal _ _ _ _ => idtac
  | |- _ => first [ apply symex_store_ok | idtac ]
  end.
Local Ltac stF :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- rg_goal _ _ _ _ => idtac
  | |- _ =>
    first [ lia
          | let x := fresh "x" in let Hx := fresh "Hx" in
            intros x Hx;
            match goal with
            | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; lia
            | W : _ |- _ => apply W; lia
            end
          | symex_auto ]
  end.
Local Ltac stD2 cf pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let Hinv := fresh "Hinv" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let segs := constr:(DPSImg.psegsS) in let C := constr:(cf) in let decl := constr:(NoRegions) in
  let rvals := constr:(NoVals) in
  symex_closed C; symex_closed dirs; symex_closed rdv; symex_closed pinsv; symex_closed vb; symex_closed decl;
  lazymatch goal with |- context [mkst ?regs ?pcw ?mem s6p_rom] =>
    let rom := constr:(s6p_rom) in
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pv in
    let sok := symex_decl2 segs C fuel dirs rdv pinsv vb decl nv pcz in
    let ss0 := constr:(entry_state pcz pinsv vb nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rdv ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let EE := constr:(mkE regs (pv ++ rvals) F0 F0') in
      lazymatch goal with
      | H1 : scs_denot _ _ _ _, H2 : pins_ok _ _ _, H3 : vb_goals _ _, H4 : fb_goals _ _, H5 : rg_goals _ _ _ _ |- _ =>
        destruct (symex_sound segs C fuel dirs rdv pinsv vb sok regs pv rvals F0 F0' pcz pcw mem rom
                    ss1 scs
                    ltac:(vm_compute; reflexivity)
                    ltac:(reflexivity)
                    ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                    H1 H2 H3 H4 H5)
          as (R & HR & Hfr & Hinv & Hms);
        clear H1 H2 H3 H4 H5
      end;
      let ch := eval vm_compute in (changed (sr_pins pinsv sr_id) (s_regs ss1)) in
      change (changed (sr_pins pinsv sr_id) (s_regs ss1)) with ch in Hfr;
      cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
      symex_cbn_in Hms; symex_pc_lit_in Hms
    end
  end.
Local Abbreviation DI_st_status := (Defl6_1p.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adler := (Defl6_1p.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_gzindex := (Defl6x_1p.DI_st_gzindex ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_scratch6p := (Defl6x_1p.DI_scratch6p ROM mem S p zp ds flush ra sp HF).
Local Abbreviation gzx_cell_m := (Defl6x_1p.gzx_cell_m ROM mem S p zp ds sp).
Local Abbreviation gzx_apart := (Defl6x_1p.gzx_apart S p zp ds sp).
Local Abbreviation gzx_regions := (Defl6x_1p.gzx_regions S p zp ds sp).
Local Abbreviation gzx_apart3 := (Defl6x_1p.gzx_apart3 S p zp ds sp).
Local Abbreviation gzx_cell_ap := (Defl6x_1p.gzx_cell_ap S p zp ds sp).
Local Abbreviation gzx_apart_hull := (Defl6x_1p.gzx_apart_hull ROM mem S p zp ds flush ra sp HF).
Local Ltac rcin := cbn; repeat (first [left; reflexivity | right]).



Definition NM_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 21; 28; 29; 30; 31]%bv.

Local Ltac gx2sc :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm; lia
        | rewrite ?Z.shiftr_div_pow2 by lia; rewrite Defl6x_1p.land255_mod; reflexivity
        | match goal with |- ?g => fail 100 "SIDE" g end ].
Local Ltac gx2scd := first [ reflexivity | lia | dsred; lia | dsred; reflexivity | gx2sc ].

 

Definition SI (Y : deflate_state) (beg : Z) : Prop :=
  HI Y /\ 0 <= beg <= ds_pending Y /\ ds_pending Y <= PBL /\ ds_pending_buf_size Y = PBL
  /\ 0 <= cs_adler (ds_strm Y) < 2 ^ 64
  /\ (forall i, 0 <= i < ds_pending Y -> 0 <= arr_get (ds_pending_buf Y) i < 256)
  /\ arr_len (ds_pending_buf Y) = PBL.

Lemma SI_copy : forall Y beg g v, SI Y beg -> ds_pending Y < PBL -> SI (put_byte (set_gzindex Y g) v) beg.
Proof using .
  intros Y beg g v (HY & Hb & Hp & Hpbs & Had & Hby & Hlen) Hlt.
  assert (E1 : ds_pending (set_gzindex Y g) = ds_pending Y) by (dsred; reflexivity).
  assert (E2 : ds_pending_buf (set_gzindex Y g) = ds_pending_buf Y) by (dsred; reflexivity).
  unfold SI. split; [apply HI_put_byte, HI_gzindex; exact HY|].
  rewrite DeflateSetters.pending_put_byte, E1. split; [lia|]. split; [lia|].
  split; [unfold put_byte; dsred; exact Hpbs|].
  split; [rewrite DeflateSetters.strm_put_byte; dsred; exact Had|].
  split; [| rewrite Defl6x_1p.pblen_put, E2; exact Hlen].
  intros i Hi. apply Defl6x_1p.pb_put; [rewrite E1, E2; exact Hby | rewrite E1, E2; lia |].
  rewrite DeflateSetters.pending_put_byte, E1. lia.
Qed.

Lemma SI_adler : forall Y beg v, SI Y beg -> 0 <= v < 2 ^ 64 -> SI (set_strm Y (cset_adler (ds_strm Y) v)) beg.
Proof using .
  intros Y beg v (HY & Hb & Hp & Hpbs & Had & Hby & Hlen) Hv. unfold SI.
  assert (Ea : cs_adler (cset_adler (ds_strm Y) v) = v) by (destruct (ds_strm Y); reflexivity).
  split; [apply HI_adler; exact HY|]. dsred. try rewrite Ea.
  repeat match goal with |- _ /\ _ => split end; try lia; try assumption; intros i Hi; apply Hby; lia.
Qed.

Lemma SI_flush0 : forall Y beg, SI Y beg -> PBL < 2 ^ 31 -> ds_pending (flush_pending Y) = 0 -> SI (flush_pending Y) 0.
Proof using .
  intros Y beg (HY & Hb & Hp & Hpbs & Had & Hby & Hlen) HPL H0.
  pose proof (fp_keeps Y HY) as (K1 & K2 & _ & _). pose proof (fp_counts Y HY ltac:(lia)) as (_ & Ka).
  unfold SI. split; [apply HI_flush; [exact HY | lia | exact H0]|].
  rewrite H0, K1, K2, Ka. repeat match goal with |- _ /\ _ => split end; try lia; try assumption. all: intros i Hi; lia.
Qed.

Lemma SI_s : forall Y beg v, SI Y beg -> SI (set_status Y v) (ds_pending (set_status Y v)).
Proof using .
  intros Y beg v (HY & Hb & Hp & Hpbs & Had & Hby & Hlen). unfold SI.
  split; [apply HI_status; exact HY|]. dsred.
  repeat match goal with |- _ /\ _ => split end; try lia; try assumption.
Qed.

Lemma SI_sg : forall Y beg v w, SI Y beg -> SI (set_status (set_gzindex Y w) v) (ds_pending (set_status (set_gzindex Y w) v)).
Proof using .
  intros Y beg v w (HY & Hb & Hp & Hpbs & Had & Hby & Hlen). unfold SI.
  split; [apply HI_status, HI_gzindex; exact HY|]. dsred.
  repeat match goal with |- _ /\ _ => split end; try lia; try assumption.
Qed.

 

 
Definition fp_pre6 (X : deflate_state) : Prop :=
  let X1 := tr_flush_bits X in
  BINV PBL X /\ 0 <= ds_pending X1 <= PBL /\ ds_pending X1 < 2 ^ 31 /\ 0 <= ds_pending_out X1 /\ ds_pending_out X1 + fp_len X1 <= PBL
  /\ 0 <= cs_avail_out (ds_strm X1) < 2 ^ 32 /\ 0 <= cs_total_out (ds_strm X1) < 2 ^ 64.

Lemma fp_pre_HI : forall X, HI X -> 0 <= ds_pending X <= PBL -> PBL < 2 ^ 31 -> fp_pre6 X.
Proof using .
  intros X (B1 & B2 & Po & Av & Tt) Hp HPb. unfold fp_pre6. cbv zeta. rewrite (tfb_id X B1).
  destruct (fp_len_eq X ltac:(lia) ltac:(lia)) as (_ & F1 & _).
  unfold BINV. repeat split; lia.
Qed.

 
Lemma nfa_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 10 = zw strm ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x9fc)) : word) m s6p_rom)
                       (mkst R ((waddr! AddrPS.f__tr_flush_bits) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 18 = zw S /\ getr R 1 = ((waddr! (AddrPS.f_deflate + 0xa08)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 18]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P10. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_state) Z56.
  runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat)] 20%nat
    (@nil bool) [RVal (EVar 32)] NoBounds (@nil Z).
  all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
  (fr_weak Hfr).
Qed.



Lemma nfc_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 18 = zw S ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0xa08)) : word) m s6p_rom)
                       (mkst R (fpa_pc X ((waddr! (AddrPS.f_deflate + 0x97c)) : word) ((waddr! AddrPS.f_memcpy) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R /\ getr R 18 = zw S
    /\ (fp_len X = 0 -> getr R 10 = zw strm)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 19 = zw (fp_len X)
        /\ getr R 1 = ((waddr! (AddrPS.f_deflate + 0xa30)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19; 21]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X HDI HRG P18 Hpd Hav Hpo. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24.
  destruct (fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold fpa_pc.
  Local Ltac nfc_fin R Hms HRG HR Hfr :=
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; reg1 HR Hfr]|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - assert (EM : fp_len X = ds_pending X) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [true; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      nfc_fin R Hms HRG HR Hfr.
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [true; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      nfc_fin R Hms HRG HR Hfr.
  - assert (EM : fp_len X = cs_avail_out (ds_strm X)) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [false; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      nfc_fin R Hms HRG HR Hfr.
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      nfc_fin R Hms HRG HR Hfr.
Qed.



Lemma nfd_blk : forall regs m1 M0 X len,
  DI m1 M0 X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 18 = zw S -> getr regs 19 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0xa30)) : word) M0 s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x97c)) : word) (fp_tower S p zp M0 X len) s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 M0 X len HDI HRG Q18 Q19 Hlen Hpd Hav Hpo0 Hpo1 Htot. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32. sc_cell Hsc ds6p_pending_buf C16.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24. zs_cell Zs (@zsl_total_out) Z40.
  apartF 1%nat 6%nat A16.
  unfold fp_tower.
  Local Ltac nfd_fin R Hms HRG HR Hfr :=
    rewrite ?le_bytes_sx32 in Hms;
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat); (19, EVar 36%nat)] 30%nat [false]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. nfd_fin R Hms HRG HR Hfr.
  - runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat); (19, EVar 36%nat)] 30%nat [true]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. nfd_fin R Hms HRG HR Hfr.
Qed.

 
Lemma nm_flushp : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> fp_pre6 X ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x9fc)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x97c)) : word) M s6p_rom)
    /\ DI m1 M (flush_pending X) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r NM_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X HDI HRG P10 (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6p in Hsp.
  pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (nfa_blk regs m1 m X HDI HRG P10) as (R1 & Hms1 & HRG1 & A10 & A18 & A1 & Hfr1).
  destruct (call_bits _ _ _ _ _ _ _ _ _ _ _ TFBITS HH R1 m1 m X ((waddr! (AddrPS.f_deflate + 0xa08)) : word) HDI
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) A10 A1) as (R2 & M2 & Hms2 & HDI2 & Hfr2 & Hag2).
  set (X1 := tr_flush_bits X) in *.
  assert (HRG2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R2) by (hregs_via HRG1 Hfr2).
  assert (B18 : getr R2 18 = zw S) by (rewrite (Hfr2 18%bv eq_refl); exact A18).
  pose proof (fp_len_eq X1 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  destruct (nfc_blk R2 m1 M2 X1 HDI2 HRG2 B18 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & Hms3 & HRG3 & C18 & Hz3 & Hnz3 & Hfr3).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold fpa_pc in Hms3.
  destruct (fp_len X1 =? 0) eqn:Efl.
  - apply Z.eqb_eq in Efl.
    exists R3, M2. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI2|]. split; [exact HRG3|]. split; [exact (Hz3 Efl)|].
    intros r Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - apply Z.eqb_neq in Efl. destruct (Hnz3 Efl) as (B10 & B11 & B12 & B19 & B1).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    destruct (call_mc _ _ _ _ _ _ _ _ _ _ _ MEMCPY HH R3 m1 M2 X1 n ((waddr! (AddrPS.f_deflate + 0xa30)) : word) HDI2
                ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) B1 B10 B11 B12) as (R4 & Hms4 & D10 & Hfr4).
    set (M3 := wbytes M2 _ _) in Hms4.
    assert (HDI3 : DI M3 M3 X1).
    { subst M3. apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 _ HDI2). rewrite fbytes_length. lia. }
    assert (HRG4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R4) by (hregs_via HRG3 Hfr4).
    destruct (nfd_blk R4 M3 M3 X1 (Z.of_nat n) HDI3 HRG4 ltac:(rewrite (Hfr4 18%bv eq_refl); exact C18)
                ltac:(rewrite (Hfr4 19%bv eq_refl); exact B19)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & HRG5 & E10 & Hfr5).
    assert (HDI5 : DI m1 (fp_tower S p zp M3 X1 (Z.of_nat n)) (fp_tail X1 (Z.of_nat n))).
    { pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 n (cs_total_out (ds_strm X1) + Z.of_nat n) HDI2
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
      cbv zeta in HD6. subst M3. unfold fp_tower. cbv zeta. exact HD6. }
    exists R5, (fp_tower S p zp M3 X1 (Z.of_nat n)).
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
            eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact E10|].
    intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

 

Definition ret_pc (b : bool) (pc0 : word) : word := if b then ((waddr! (AddrPS.f_deflate + 0xd98)) : word) else pc0.

Definition pend_pc (X : deflate_state) (pc0 : word) : word :=
  if ds_pending X =? 0 then pc0 else ((waddr! (AddrPS.f_deflate + 0xd98)) : word).

 
Local Ltac gz_ptr_cell GC GA HDI m1 m X CP which :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let AG := fresh "AG" in
  pose proof GC as (G0 & G1 & G8 & _);
  pose proof GA as (AG & _);
  lazymatch which with
  | 40 => pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CP & _)
  | 56 => pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CP & _)
  end;
  apply (gzx_cell_m m1 m X) in CP; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ which 8); [exact GA | rcin | lia] | lia | cbn; lia].

 
Local Ltac hcrc_cell GC GA HDI m1 m X h Chc hc32 Ehc32 Rhc32 :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let Rhc := fresh "Rhc" in
  let AG := fresh "AG" in
  pose proof GC as (G0 & G1 & G8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Chc & Rhc & _);
  pose proof GA as (AG & _);
  apply (gzx_cell_m m1 m X) in Chc; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 68 4); [exact GA | rcin | lia] | lia | cbn; lia];
  pose proof (Z.mod_pos_bound (gzh_hcrc h) (2 ^ 32) ltac:(lia)) as Rhc32;
  remember (gzh_hcrc h mod 2 ^ 32) as hc32 eqn:Ehc32.

 
Definition nm_entry_pc (h : gz_header) : word :=
  match gzh_name h with None => ((waddr! (AddrPS.f_deflate + 0xad4)) : word) | Some _ => ((waddr! (AddrPS.f_deflate + 0x9c0)) : word) end.

Lemma nm_entryp : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= ds_pending X < 2 ^ 62 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x968)) : word) m s6p_rom) (mkst R (nm_entry_pc h) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R
    /\ (gzh_name h = None -> DI m1 M (set_status X COMMENT_STATE))
    /\ (gzh_name h <> None -> M = m /\ getr R 12 = zw (ds_pending X))
    /\ (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X G E N C h HDI HRG EG GC GA Hp.
  gz_ptr_cell GC GA HDI m1 m X CN 40.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RN & _ & _ & _ & _ & _ & SN & _).
  pose proof (Defl6x_1p.gzx_str_nz _ _ _ SN ltac:(lia)) as NZN.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6p_pending C40.
  unfold nm_entry_pc. destruct (gzh_name h) as [l|] eqn:EN.
  - apply Z.ltb_lt in NZN.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 64); (38%nat, 2 ^ 62)] [G; N; ds_pending X].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; discriminate Hc|]. split; [intros _; split; [reflexivity | (reg1 HR Hfr)]|].
    (fr_weak Hfr).
  - apply Z.ltb_ge in NZN. replace N with 0 in * by lia.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; eapply DI_st_status; [exact HDI | reflexivity]|].
    split; [intros Hc; exfalso; exact (Hc eq_refl)|]. (fr_weak Hfr).
Qed.



Definition nm_head_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if ds_pending Y =? ds_pending_buf_size Y then
    (if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) then ((waddr! AddrPS.f_crc32_z) : word)
     else ((waddr! (AddrPS.f_deflate + 0x9fc)) : word))
  else ((waddr! (AddrPS.f_deflate + 0x990)) : word).

Lemma nm_headp : forall regs m1 m Y beg G E N C h,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 12 = zw beg -> getr regs 10 = zw strm ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x9c0)) : word) m s6p_rom) (mkst R (nm_head_pc h Y beg) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R
    /\ (ds_pending Y <> ds_pending_buf_size Y ->
        getr R 11 = zw G /\ getr R 12 = zw beg /\ getr R 13 = zw (ds_pending Y) /\ getr R 10 = zw strm)
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = true ->
        getr R 1 = ((waddr! (AddrPS.f_deflate + 0x9f0)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = false ->
        getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y beg G E N C h HDI HRG P12 P10 EG GC GA Hb Hp Hpb Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6p_pending C40. pose proof (fields_nth DPSImg.psegsS m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6p_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  unfold nm_head_pc. destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
         [true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
         [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
         [ds_pending_buf_size Y; ds_pending Y; G; beg].
       all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
       clear_aparts.
       eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
       split; [intros _; repeat split; (reg1 HR Hfr)|].
       split; [intros Hc; lia|]. split; [intros Hc; lia|]. (fr_weak Hfr). }
  destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
      [false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (ELit 0)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
      [ds_pending_buf_size Y; ds_pending Y; G; beg].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; lia|]. split; [intros _ Hc; discriminate Hc|].
    split; [intros _ _; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y)) as [Lb|Lb].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
        [false; false; false]
        [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [ds_pending_buf_size Y; ds_pending Y; G; beg; hc32; PB; cs_adler (ds_strm Y)].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; lia|]. split; [intros _ _; repeat split; (reg1 HR Hfr)|].
      split; [intros _ Hc; discriminate Hc|]. (fr_weak Hfr).
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
        [false; false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 40)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32)]
        [ds_pending_buf_size Y; ds_pending Y; G; beg; hc32].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; lia|]. split; [intros _ Hc; discriminate Hc|].
      split; [intros _ _; (reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.




Lemma call_crc_pbop : forall regs m1 m X beg (ra' : word),
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 1 = ra' -> ret_ok ra' -> 0 < PB ->
  getr regs 10 = zw (cs_adler (ds_strm X)) -> getr regs 11 = zw (PB + beg) -> getr regs 12 = zw (ds_pending X - beg) ->
  0 <= beg < ds_pending X -> ds_pending X <= PBL -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  (forall i, 0 <= i < ds_pending X -> 0 <= arr_get (ds_pending_buf X) i < 256) ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f_crc32_z) : word) m s6p_rom) (mkst R ra' M s6p_rom)
    /\ DI m1 M X /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R
    /\ getr R 10 = zw (cs_adler (ds_strm (crc_pending X beg)))
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r)
    /\ 0 <= cs_adler (ds_strm (crc_pending X beg)) < 2 ^ 32.
Proof using HWF.
  intros regs m1 m X beg ra' HDI HRG P1 Hret UPB1 P10 P11 P12 Hb Hp Had Hby. pose proof HRG as (P8 & P2 & P9 & P20).
  rewrite adler_crc_pending.
  set (k := Z.to_nat (ds_pending X - beg)).
  assert (Esl : arr_slice (ds_pending_buf X) beg (ds_pending X - beg)
                = map (fun b : byte => bv_unsigned b) (fbytes (arr_get (ds_pending_buf X)) beg k)).
  { unfold arr_slice. symmetry. subst k. apply bZ_fbytes_slice. intros i Hi. apply Hby. lia. }
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DEFL_K6p, DEFL_FR6p in Hsp, MF.
  apartF 0%nat 5%nat A05.
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (Hrd : rdn DPSImg.psegsS m (zw (PB + beg)) (length (fbytes (arr_get (ds_pending_buf X)) beg k))
                = Some (fbytes (arr_get (ds_pending_buf X)) beg k)).
  { rewrite fbytes_length. apply (cells_rdn DPSImg.psegsS m PB PBL); [exact Hpb | lia | subst k; rewrite Z2Nat.id by lia; lia | lia | lia]. }
  destruct (Defl6x_1p.Crc6pZ.crc32z_run6p_rl ROM (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m regs (cs_adler (ds_strm X)) (PB + beg)
              (fbytes (arr_get (ds_pending_buf X)) beg k) SP ra'
              Hrd Had ltac:(lia) ltac:(rewrite fbytes_length; subst k; rewrite Z2Nat.id by lia; lia)
              ltac:(rewrite fbytes_length; subst k; rewrite Z2Nat.id by lia; lia) ltac:(unfold Crc6p.CRC_FR6P; lia) ltac:(lia)
              ltac:(unfold Crc6p.CRC_FR6P; intros x Hx; apply MF; lia)
              ltac:(rewrite fbytes_length; subst k; rewrite Z2Nat.id by lia; unfold Crc6p.CRC_FR6P; intros _; lia)
              HRD Hret P1 P2 P10 P11 ltac:(rewrite fbytes_length; subst k; rewrite Z2Nat.id by lia; exact P12))
    as (R & M & Hms & A10 & A2 & Hfr & Hag & HGR').
  exists R, M. symex_pc_lit_in Hms. split; [exact Hms|].
  split; [eapply (DI_scratch6p m1 m M X _ HDI Hag); [| exact HGR']; unfold Crc6p.CRC_FR6P, DEFL_K6p; intros x Hx; cbn in Hx; lia|].
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6_1p.HREGS. rewrite (Hfr 8%bv eq_refl), (Hfr 9%bv eq_refl), (Hfr 22%bv eq_refl). repeat split; assumption. }
  split; [change (reg_get R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) beg (ds_pending X - beg))));
          rewrite A10, Esl; reflexivity|].
  split; [exact Hfr|].
  rewrite Esl. apply crc32_upd_range. intros b Hb'. apply in_map_iff in Hb' as (x & <- & _).
  pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx. cbn in Rx. lia.
Qed.

 
Lemma nm_crcretp : forall regs m1 m Y v,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x9f0)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x9fc)) : word) M s6p_rom)
    /\ DI m1 M (set_strm Y (cset_adler (ds_strm Y) v)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.



Lemma nm_fretp : forall regs m1 m Y G,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> ds_gzhead Y = G -> 0 < G < 2 ^ 64 - 79 -> 0 <= ds_pending Y < 2 ^ 62 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x97c)) : word) m s6p_rom)
                       (mkst R (pend_pc Y ((waddr! (AddrPS.f_deflate + 0x990)) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R /\ (ds_pending Y = 0 -> getr R 11 = zw G /\ getr R 12 = zw 0 /\ getr R 13 = zw 0)
    /\ (forall r : reg, reg_in r [11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y G HDI HRG EG HG Hp.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending C40.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  unfold pend_pc. destruct (Z.eqb_spec (ds_pending Y) 0) as [Hz|Hz].
  - rewrite Hz in C40.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [false] [RVal (ELit 0); RVal (EVar 36)] [(36%nat, 2 ^ 64 - 79)] [G].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; repeat split; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [true] [RVal (EVar 36)] [(36%nat, 2 ^ 62)] [ds_pending Y].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; lia|]. (fr_weak Hfr).
Qed.

 
Lemma gz_str_byte : forall m1 m Y P l i,
  DI m1 m Y -> Defl6x_1p.gzx_str (Some l) P m1 -> disj_franges gzx_regions P (Z.of_nat (Defl6x_1p.nul_len l) + 1) ->
  0 <= i <= Z.of_nat (Defl6x_1p.nul_len l) ->
  cell DPSImg.psegsS m (P + i) 1 (buf_get l i) /\ 0 <= buf_get l i < 256 /\ 0 < P /\ P + i < 2 ^ 64.
Proof using .
  intros m1 m Y P l i HDI (P0 & P1 & Cs & Bs) Hd Hi.
  pose proof (Cs i ltac:(lia)) as Ci. rewrite Z.mul_1_l in Ci.
  split; [| split; [apply Bs; lia | lia]].
  apply (gzx_cell_m m1 m Y) in Ci; [exact Ci | exact HDI | eapply Defl6x_1p.disj_sub; [exact Hd | lia | cbn; lia] | lia | cbn; lia].
Qed.



Definition nm_copy_pc (l : list Z) (Y : deflate_state) : word :=
  if buf_get l (ds_gzindex Y) =? 0 then ((waddr! (AddrPS.f_deflate + 0xa94)) : word)
  else ((waddr! (AddrPS.f_deflate + 0x9c0)) : word).

Lemma nm_copyp : forall regs m1 m Y beg G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 11 = zw G -> getr regs 12 = zw beg -> getr regs 13 = zw (ds_pending Y) ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_name h = Some l ->
  0 <= ds_gzindex Y <= Z.of_nat (Defl6x_1p.nul_len l) -> 0 <= ds_pending Y -> ds_pending Y + 1 <= PBL ->
  0 <= beg < 2 ^ 31 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x990)) : word) m s6p_rom) (mkst R (nm_copy_pc l Y) M s6p_rom)
    /\ DI m1 M (put_byte (set_gzindex Y (ds_gzindex Y + 1)) (buf_get l (ds_gzindex Y)))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R /\ getr R 12 = zw beg
    /\ (forall r : reg, reg_in r [11; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y beg G E N C h l HDI HRG P11 P12 P13 EG GC GA EN Hgz Hp0 Hp1 Hb.
  gz_ptr_cell GC GA HDI m1 m Y CN 40.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RN & _ & _ & _ & _ & _ & SN & _).
  pose proof GA as (_ & _ & AN & _). rewrite EN in SN.
  destruct (gz_str_byte m1 m Y N l (ds_gzindex Y) HDI SN (AN l EN) Hgz) as (Cb & Rb & N0 & N1).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  pose proof (gzx_apart3 N (Z.of_nat (Defl6x_1p.nul_len l) + 1) (AN l EN) ltac:(lia) ltac:(lia))
    as (ANS & ANP & ANZ). unfold ds6p_SIZE, zsl_SIZE in ANS, ANZ.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_buf C16.
  apartF 1%nat 5%nat A15.
  unfold nm_copy_pc. destruct (Z.eqb_spec (buf_get l (ds_gzindex Y)) 0) as [Z0|Z0].
  - stA dfCx2np [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 36%nat); (12, EVar 37%nat);
          (13, EVar 38%nat)] 200%nat
      [true]
      [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 62); (39%nat, 2 ^ 64 - 1); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63);
       (42%nat, 2 ^ 8)]
      [G; beg; ds_pending Y; ds_gzindex Y; N; PB; buf_get l (ds_gzindex Y)].
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    stC dfCx2np [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 36%nat); (12, EVar 37%nat);
          (13, EVar 38%nat)] 200%nat
      [true]
      [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 62); (39%nat, 2 ^ 64 - 1); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63);
       (42%nat, 2 ^ 8)]
      [G; beg; ds_pending Y; ds_gzindex Y; N; PB; buf_get l (ds_gzindex Y)].
    stD1 dfCx2np [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 36%nat); (12, EVar 37%nat);
          (13, EVar 38%nat)] 200%nat
      [true]
      [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 62); (39%nat, 2 ^ 64 - 1); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63);
       (42%nat, 2 ^ 8)]
      [G; beg; ds_pending Y; ds_gzindex Y; N; PB; buf_get l (ds_gzindex Y)].
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    stD2 dfCx2np [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 36%nat); (12, EVar 37%nat);
          (13, EVar 38%nat)] 200%nat
      [true]
      [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 62); (39%nat, 2 ^ 64 - 1); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63);
       (42%nat, 2 ^ 8)]
      [G; beg; ds_pending Y; ds_gzindex Y; N; PB; buf_get l (ds_gzindex Y)].
    all: run_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [eapply DI_put_byte; [eapply DI_st_gzindex; [exact HDI | reflexivity] | gx2scd | gx2scd | gx2scd | gx2scd | gx2scd]|].
    split; [(hregs_via HRG Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
  - stA dfCx2np [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 36%nat); (12, EVar 37%nat);
          (13, EVar 38%nat)] 200%nat
      [false]
      [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 62); (39%nat, 2 ^ 64 - 1); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63);
       (42%nat, 2 ^ 8)]
      [G; beg; ds_pending Y; ds_gzindex Y; N; PB; buf_get l (ds_gzindex Y)].
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    stC dfCx2np [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 36%nat); (12, EVar 37%nat);
          (13, EVar 38%nat)] 200%nat
      [false]
      [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 62); (39%nat, 2 ^ 64 - 1); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63);
       (42%nat, 2 ^ 8)]
      [G; beg; ds_pending Y; ds_gzindex Y; N; PB; buf_get l (ds_gzindex Y)].
    stD1 dfCx2np [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 36%nat); (12, EVar 37%nat);
          (13, EVar 38%nat)] 200%nat
      [false]
      [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 62); (39%nat, 2 ^ 64 - 1); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63);
       (42%nat, 2 ^ 8)]
      [G; beg; ds_pending Y; ds_gzindex Y; N; PB; buf_get l (ds_gzindex Y)].
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    stD2 dfCx2np [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 36%nat); (12, EVar 37%nat);
          (13, EVar 38%nat)] 200%nat
      [false]
      [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 62); (39%nat, 2 ^ 64 - 1); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63);
       (42%nat, 2 ^ 8)]
      [G; beg; ds_pending Y; ds_gzindex Y; N; PB; buf_get l (ds_gzindex Y)].
    all: run_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [eapply DI_put_byte; [eapply DI_st_gzindex; [exact HDI | reflexivity] | gx2scd | gx2scd | gx2scd | gx2scd | gx2scd]|].
    split; [(hregs_via HRG Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.



Definition nm_end_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) then ((waddr! AddrPS.f_crc32_z) : word)
  else ((waddr! (AddrPS.f_deflate + 0xad4)) : word).

Lemma nm_endp : forall regs m1 m Y beg G E N C h,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 12 = zw beg -> getr regs 10 = zw strm ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0xa94)) : word) m s6p_rom) (mkst R (nm_end_pc h Y beg) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = false ->
        DI m1 M (set_status (set_gzindex Y 0) COMMENT_STATE) /\ getr R 10 = zw strm)
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = true ->
        M = m /\ getr R 1 = ((waddr! (AddrPS.f_deflate + 0xabc)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y beg G E N C h HDI HRG P12 P10 EG GC GA Hb Hp Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 6%nat A16.
  unfold nm_end_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 37%nat); (10, EVar 35%nat)] 100%nat
      [true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31)] [G; beg].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; split; [eapply DI_st_status; [eapply DI_st_gzindex; [exact HDI | reflexivity] | reflexivity]
                             | (reg1 HR Hfr)]|].
    split; [intros Hc; discriminate Hc|]. (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y)) as [Lb|Lb].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 37%nat); (10, EVar 35%nat)] 100%nat
        [false; false]
        [RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
        [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 32); (39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 64)]
        [G; beg; hc32; ds_pending Y; PB; cs_adler (ds_strm Y)].
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; discriminate Hc|].
      split; [intros _; split; [reflexivity|]; repeat split; (reg1 HR Hfr)|]. (fr_weak Hfr).
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 37%nat); (10, EVar 35%nat)] 100%nat
        [false; true] [RVal (EVar 36); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 32); (39%nat, 2 ^ 31)]
        [G; beg; hc32; ds_pending Y].
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [eapply DI_st_status; [eapply DI_st_gzindex; [exact HDI | reflexivity] | reflexivity]
                               | (reg1 HR Hfr)]|].
      split; [intros Hc; discriminate Hc|]. (fr_weak Hfr).
Qed.



Lemma nm_end2p : forall regs m1 m Y v,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0xabc)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0xad4)) : word) M s6p_rom)
    /\ DI m1 M (set_status (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) 0) COMMENT_STATE) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R
    /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [eapply DI_st_gzindex; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity] | reflexivity]|].
  split; [(hregs_via HRG Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

 

Definition str_res_pc (r : (deflate_state * Z) + deflate_state) : word :=
  match r with inl _ => ((waddr! (AddrPS.f_deflate + 0xa94)) : word) | inr _ => ((waddr! (AddrPS.f_deflate + 0xd98)) : word) end.
Definition str_res_st (r : (deflate_state * Z) + deflate_state) : deflate_state :=
  match r with inl (s1, _) => s1 | inr x => x end.

Lemma nm_loopp : forall n regs m1 m Y beg G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 12 = zw beg -> getr regs 10 = zw strm ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_name h = Some l ->
  SI Y beg -> PBL < 2 ^ 31 -> 0 < PB ->
  0 <= ds_gzindex Y <= Z.of_nat (Defl6x_1p.nul_len l) -> Z.of_nat (Defl6x_1p.nul_len l) - ds_gzindex Y < Z.of_nat n ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x9c0)) : word) m s6p_rom)
                       (mkst R (str_res_pc (str_loopm n h l Y beg)) M s6p_rom)
    /\ DI m1 M (str_res_st (str_loopm n h l Y beg))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R
    /\ match str_loopm n h l Y beg with
       | inl (s1, beg1) => getr R 12 = zw beg1 /\ getr R 10 = zw strm /\ SI s1 beg1 /\ ds_gzhead s1 = G
       | inr _ => True
       end
    /\ (forall r : reg, reg_in r NM_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  induction n as [|n IH]; intros regs m1 m Y beg G E N C h l HDI HRG P12 P10 EG GC GA EN HSI HPL UPB Hgz Hfu.
  { cbn in Hfu. lia. }
  pose proof GC as (G0 & G1 & _).
   
  assert (CP : forall regs' m' Y' beg', DI m1 m' Y' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS regs' -> getr regs' 11 = zw G -> getr regs' 12 = zw beg' ->
                 getr regs' 13 = zw (ds_pending Y') -> getr regs' 10 = zw strm -> ds_gzhead Y' = G -> SI Y' beg' ->
                 ds_pending Y' < PBL -> 0 <= ds_gzindex Y' <= Z.of_nat (Defl6x_1p.nul_len l) ->
                 Z.of_nat (Defl6x_1p.nul_len l) - ds_gzindex Y' < Z.of_nat (Datatypes.S n) ->
                 let r := (let val := buf_get l (ds_gzindex Y') in
                           let s2 := put_byte (set_gzindex Y' (ds_gzindex Y' + 1)) val in
                           if val =? 0 then inl (s2, beg') else str_loopm n h l s2 beg') in
                 exists R M,
                   msteps DPSImg.psegsS (mkst regs' ((waddr! (AddrPS.f_deflate + 0x990)) : word) m' s6p_rom)
                                      (mkst R (str_res_pc r) M s6p_rom)
                   /\ DI m1 M (str_res_st r) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R
                   /\ match r with
                      | inl (s1, beg1) => getr R 12 = zw beg1 /\ getr R 10 = zw strm /\ SI s1 beg1 /\ ds_gzhead s1 = G
                      | inr _ => True
                      end
                   /\ (forall r0 : reg, reg_in r0 NM_CLOB = false -> getr R r0 = getr regs' r0)).
  { intros regs' m' Y' beg' HDI' HRG' Q11 Q12 Q13 Q10 EG' HSI' Hlt Hgz' Hfu' r.
    pose proof HSI' as (HY' & Hb' & Hp' & Hpbs' & Had' & Hby' & Hlen').
    destruct (nm_copyp regs' m1 m' Y' beg' G E N C h l HDI' HRG' Q11 Q12 Q13 EG' GC GA EN Hgz' ltac:(lia) ltac:(lia) ltac:(lia))
      as (R1 & M1 & Hms1 & HDI1 & HRG1 & A12 & Hfr1).
    assert (A10 : getr R1 10 = zw strm) by (rewrite (Hfr1 10%bv eq_refl); exact Q10).
    set (s2 := put_byte (set_gzindex Y' (ds_gzindex Y' + 1)) (buf_get l (ds_gzindex Y'))) in *.
    assert (SI2 : SI s2 beg') by (subst s2; apply SI_copy; [exact HSI' | lia]).
    assert (EG2 : ds_gzhead s2 = G) by (subst s2; rewrite DeflateSetters.gzhead_put_byte; dsred; exact EG').
    assert (Gz2 : ds_gzindex s2 = ds_gzindex Y' + 1) by (subst s2; unfold put_byte; dsred; reflexivity).
    unfold nm_copy_pc in Hms1. subst r. cbv zeta.
    destruct (Z.eqb_spec (buf_get l (ds_gzindex Y')) 0) as [Z0|Z0].
    - exists R1, M1. cbn [str_res_pc str_res_st]. split; [exact Hms1|]. split; [exact HDI1|]. split; [exact HRG1|].
      split; [split; [exact A12 | split; [exact A10 | split; [exact SI2 | exact EG2]]]|].
      intros r0 Hr. frx Hfr1. reflexivity.
    - pose proof (buf_nz_lt l (ds_gzindex Y') Hgz' Z0) as Hlt'.
      destruct (IH R1 m1 M1 s2 beg' G E N C h l HDI1 HRG1 A12 A10 EG2 GC GA EN SI2 HPL UPB ltac:(lia) ltac:(lia))
        as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
      exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
      split; [exact Hpost|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  change (str_loopm (Datatypes.S n) h l Y beg) with
    (let '(s1, beg1, stop) :=
       if ds_pending Y =? ds_pending_buf_size Y then
         let x := flush_pending (hcrc_update h Y beg) in
         if negb (ds_pending x =? 0) then (x, beg, true) else (x, 0, false)
       else (Y, beg, false) in
     if stop then inr s1
     else
       let val := buf_get l (ds_gzindex s1) in
       let s2 := put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) val in
       if val =? 0 then inl (s2, beg1) else str_loopm n h l s2 beg1).
  destruct (nm_headp regs m1 m Y beg G E N C h HDI HRG P12 P10 EG GC GA Hb ltac:(lia) ltac:(lia) Had)
    as (R1 & Hms1 & HRG1 & Hne & Hcr & Hfl & Hfr1).
  unfold nm_head_pc in Hms1.
  destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { destruct (Hne Ne) as (A11 & A12 & A13 & A10).
       cbv beta iota zeta.
       destruct (CP R1 m Y beg HDI HRG1 A11 A12 A13 A10 EG HSI ltac:(lia) Hgz ltac:(lia))
         as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
       exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
       split; [exact Hpost|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
   
  assert (FL : exists R3 M3,
             msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x9c0)) : word) m s6p_rom)
                                (mkst R3 ((waddr! (AddrPS.f_deflate + 0x97c)) : word) M3 s6p_rom)
             /\ DI m1 M3 (flush_pending (hcrc_update h Y beg)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R3 /\ getr R3 10 = zw strm
             /\ SI (hcrc_update h Y beg) beg
             /\ ds_gzhead (hcrc_update h Y beg) = G /\ ds_gzindex (hcrc_update h Y beg) = ds_gzindex Y
             /\ (forall r0 : reg, reg_in r0 NM_CLOB = false -> getr R3 r0 = getr regs r0)).
  { unfold hcrc_update. destruct (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y)) eqn:Ec.
    - destruct (Hcr Eq eq_refl) as (A1 & A10 & A11 & A12).
      apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
      destruct (call_crc_pbop R1 m1 m Y beg _ HDI HRG1 A1 ltac:(apply ret_ok_even; reflexivity) UPB A10 A11 A12
                  ltac:(lia) ltac:(lia) Had Hby)
        as (R2 & M2 & Hms2 & HDI2 & HRG2 & B10 & Hfr2 & Rcr).
      destruct (nm_crcretp R2 m1 M2 Y _ HDI2 HRG2 B10 ltac:(lia)) as (R3 & M3 & Hms3 & HDI3 & HRG3 & C10 & Hfr3).
      assert (Ecp : set_strm Y (cset_adler (ds_strm Y) (cs_adler (ds_strm (crc_pending Y beg)))) = crc_pending Y beg).
      { unfold crc_pending. dsred. destruct (ds_strm Y). reflexivity. }
      rewrite Ecp in HDI3.
      assert (SIc : SI (crc_pending Y beg) beg) by (rewrite <- Ecp; apply SI_adler; [exact HSI | lia]).
      pose proof SIc as (HYc & Hbc & Hpc & _).
      destruct (nm_flushp R3 m1 M3 (crc_pending Y beg) HDI3 HRG3 C10 (fp_pre_HI _ HYc ltac:(lia) HPL))
        as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4).
      exists R4, M4.
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
              eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      split; [exact HDI4|]. split; [exact HRG4|]. split; [exact D10|]. split; [exact SIc|].
      split; [unfold crc_pending; dsred; exact EG|]. split; [unfold crc_pending; dsred; reflexivity|].
      intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
    - pose proof (Hfl Eq eq_refl) as A10.
      destruct (nm_flushp R1 m1 m Y HDI HRG1 A10 (fp_pre_HI _ HY ltac:(lia) HPL))
        as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4).
      exists R4, M4. split; [eapply msteps_trans; [exact Hms1 | exact Hms4]|].
      split; [exact HDI4|]. split; [exact HRG4|]. split; [exact D10|]. split; [exact HSI|]. split; [exact EG|].
      split; [reflexivity|].
      intros r0 Hr. frx Hfr4. frx Hfr1. reflexivity. }
  destruct FL as (R3 & M3 & Hms3 & HDI3 & HRG3 & F10 & SIu & EGu & Gzu & Hfr3).
  set (u := hcrc_update h Y beg) in *.
  pose proof SIu as (HYu & Hbu & Hpu & _).
  pose proof (fp_counts u HYu ltac:(lia)) as (Fp & _).
  pose proof (fp_keeps u HYu) as (_ & _ & Kg & Kz).
  destruct (nm_fretp R3 m1 M3 (flush_pending u) G HDI3 HRG3 ltac:(rewrite Kg; exact EGu) ltac:(lia) ltac:(lia))
    as (R4 & Hms4 & HRG4 & Hz & Hfr4).
  assert (G10 : getr R4 10 = zw strm) by (rewrite (Hfr4 10%bv eq_refl); exact F10).
  unfold pend_pc in Hms4. cbv beta iota zeta.
  destruct (Z.eqb_spec (ds_pending (flush_pending u)) 0) as [Z0|Z0]; cbn [negb].
  - destruct (Hz Z0) as (A11 & A12 & A13).
    pose proof (SI_flush0 u beg SIu HPL Z0) as SIx.
    pose proof (wf_lbs _ HWF) as Wlbs0.
    destruct (CP R4 M3 (flush_pending u) 0 HDI3 HRG4 A11 A12 ltac:(rewrite Z0; exact A13) G10 ltac:(rewrite Kg; exact EGu) SIx
                ltac:(lia) ltac:(rewrite Kz, Gzu; exact Hgz) ltac:(rewrite Kz, Gzu; lia))
      as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hpost & Hfr5).
    exists R5, M5. split; [eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact Hpost|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. reflexivity.
  - exists R4, M3. cbn [str_res_pc str_res_st].
    split; [eapply msteps_trans; [exact Hms3 | exact Hms4]|]. split; [exact HDI3|]. split; [exact HRG4|].
    split; [exact I|]. intros r0 Hr. frx Hfr4. frx Hfr3. reflexivity.
Qed.

 

 
Lemma name_blkp : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h ->
  gzx_apart G E N C h -> SI X (ds_pending X) -> PBL < 2 ^ 31 -> 0 < PB ->
  (forall l, gzh_name h = Some l -> 0 <= ds_gzindex X <= Z.of_nat (Defl6x_1p.nul_len l)) ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x968)) : word) m s6p_rom)
                       (mkst R (ret_pc (snd (gzx_name h X)) ((waddr! (AddrPS.f_deflate + 0xad4)) : word)) M s6p_rom)
    /\ DI m1 M (fst (gzx_name h X)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_2np.FXG.Walk.HREGS R
    /\ (snd (gzx_name h X) = false ->
        SI (fst (gzx_name h X)) (ds_pending (fst (gzx_name h X))) /\ ds_gzhead (fst (gzx_name h X)) = G
        /\ ds_gzindex (fst (gzx_name h X)) = match gzh_name h with Some _ => 0 | None => ds_gzindex X end
        /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r NM_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X G E N C h HDI HRG P10 EG GC GA HSI HPL UPB Hgz.
  pose proof HSI as (HX & Hb & Hp & Hpbs & Had & Hby & Hlen).
  destruct (nm_entryp regs m1 m X G E N C h HDI HRG EG GC GA ltac:(lia)) as (R1 & M1 & Hms1 & HRG1 & Hno & Hso & Hfr1).
  assert (A10 : getr R1 10 = zw strm) by (rewrite (Hfr1 10%bv eq_refl); exact P10).
  unfold gzx_name, nm_entry_pc in *. destruct (gzh_name h) as [l|] eqn:EN.
  2: { exists R1, M1. cbn [fst snd ret_pc]. split; [exact Hms1|]. split; [exact (Hno eq_refl)|]. split; [exact HRG1|].
       split; [intros _; split; [eapply SI_s; exact HSI|]; split; [dsred; exact EG|]; split; [dsred; reflexivity | exact A10]|].
       intros r0 Hr. frx Hfr1. reflexivity. }
  destruct (Hso ltac:(discriminate)) as (EM & P12). subst M1.
  pose proof (Hgz l eq_refl) as Hgz0. pose proof (nul_len_le l) as Hnl.
  destruct (nm_loopp (Datatypes.S (length l)) R1 m1 m X (ds_pending X) G E N C h l HDI HRG1 P12 A10 EG GC GA EN HSI HPL UPB
              Hgz0 ltac:(lia)) as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
  destruct (str_loopm (Datatypes.S (length l)) h l X (ds_pending X)) as [[s1 beg1]|x] eqn:Er.
  2: { exists R2, M2. cbn [fst snd ret_pc str_res_pc str_res_st] in Hms2, HDI2 |- *.
       split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|].
       split; [exact HRG2|]. split; [intros Hc; discriminate Hc|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  destruct Hpost as (Q12 & Q10 & SI1 & EG1).
  pose proof SI1 as (HY1 & Hb1 & Hp1 & Hpbs1 & Had1 & Hby1 & Hlen1).
  cbn [fst snd ret_pc str_res_pc str_res_st] in Hms2, HDI2 |- *.
  destruct (nm_endp R2 m1 M2 s1 beg1 G E N C h HDI2 HRG2 Q12 Q10 EG1 GC GA Hb1 ltac:(lia) Had1)
    as (R3 & M3 & Hms3 & HRG3 & Hnc & Hc & Hfr3).
  unfold nm_end_pc, hcrc_update in *.
  destruct (negb (gzh_hcrc h =? 0) && (beg1 <? ds_pending s1)) eqn:Ec.
  - destruct (Hc eq_refl) as (EM & C1 & C10 & C11 & C12). subst M3.
    apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
    destruct (call_crc_pbop R3 m1 M2 s1 beg1 _ HDI2 HRG3 C1 ltac:(apply ret_ok_even; reflexivity) UPB C10 C11 C12
                ltac:(lia) ltac:(lia) Had1 Hby1)
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4 & Rcr).
    destruct (nm_end2p R4 m1 M4 s1 _ HDI4 HRG4 D10 ltac:(lia)) as (R5 & M5 & Hms5 & HDI5 & HRG5 & E10 & Hfr5).
    assert (Ecp : set_strm s1 (cset_adler (ds_strm s1) (cs_adler (ds_strm (crc_pending s1 beg1)))) = crc_pending s1 beg1).
    { unfold crc_pending. dsred. destruct (ds_strm s1). reflexivity. }
    rewrite Ecp in HDI5.
    assert (SIc : SI (crc_pending s1 beg1) beg1) by (rewrite <- Ecp; apply SI_adler; [exact SI1 | lia]).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|].
    split; [intros _; split; [eapply SI_sg; exact SIc|]; split; [unfold crc_pending; dsred; exact EG1|];
            split; [dsred; reflexivity | exact E10]|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - destruct (Hnc eq_refl) as (HDI3 & F10). exists R3, M3.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|].
    split; [intros _; split; [eapply SI_sg; exact SI1|]; split; [dsred; exact EG1|]; split; [dsred; reflexivity | exact F10]|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

End Walk.
End FXG.
