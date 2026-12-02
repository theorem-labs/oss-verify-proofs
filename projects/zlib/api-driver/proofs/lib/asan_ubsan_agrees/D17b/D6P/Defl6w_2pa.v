(*                     ,     FILE SPLIT of G01's D17b/D6P/Defl6w_2p.v (r2a         ;                     ): this file,
   Defl6w_2pa, holds the definitions, hw0S2 .. hw0G6 and hdr_blk_w0. Statements unchanged apart from the HREGS abbreviation's own module path; the
   definitions zfl / zhv / hdr_st_w / pbput / hdr_st_wd live in Defl6w_2pa (moved,    ). Below: the r2a text's head. *)
(*                      (E9d-P part 1,          ): the zlib header at status 42 on the dsl plain image for every
   window size 9..15, every level / strategy, with or without a preset dictionary (the twin of        's             
   header run). Generalizes Defl6p_calls.hdr_blk_g (15 window bits, no dictionary). The walk kit is        's
   D6P/Defl6_6p (lines 9..282, verbatim) via                  NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.
Variable SSAFE : deflate_state -> Z -> Prop.
Hypothesis SLOW : deflate_slow_run6p ROM SSAFE.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation FRM := (Defl6_1p.FRM sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hfr); reflexivity.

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

(* [comment removed for export] *)
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfC fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run fuel dirs rds vbx pvx := run_gen HPINS fuel dirs rds vbx pvx.

(* [comment removed for export] *)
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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof (frame_img _ _ _ _ _ _ _ _ _ HF) as FRI.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DEFL_K6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  pose proof HRG as (P8 & P2 & P9 & P20).

Local Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Local Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

(* [comment removed for export] *)
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6p.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KLastFlush => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_last_flush _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStatus => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_status _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KWrap => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_wrap _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KAdler => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_adler _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia) ltac:(lia)) as H2 end
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6p; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DEFL_FR6p; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

(* [comment removed for export] *)
Local Ltac di_top HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_top HDI M1;
      lazymatch goal with
      | H1 : DeflKit6p.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6p; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

(* [comment removed for export] *)
Local Ltac di_fwd_ms HDI Hms ks := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_fwd HDI M ks end.
Local Ltac di_top_ms HDI Hms := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_top HDI M end.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

(* [comment removed for export] *)
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem DPImg.psegs _ _ _ _ _ Zs) as C.

(* [comment removed for export] *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* [comment removed for export] *)
Local Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Local Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Local Ltac st_close extra := dsred; st_peel extra.

(* [comment removed for export] *)
Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : forall x : reg, reg_in x _ = true -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end
    | lazymatch goal with |- _ = getr ?RB ?r => match goal with H : getr RB r = _ |- _ => rewrite H end end ]).
(* [comment removed for export] *)
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

(* [comment removed for export] *)
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* [comment removed for export] *)
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dp_strm _ _ _ HP) as Pstrm.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)


(* zhdr's level flags and the header word with them (RefDeflateHdr3.zhdr: FCHECK added) *)
Definition zfl (X : deflate_state) : Z :=
  if (2 <=? ds_strategy X) || (ds_level X <? 2) then 0 else if ds_level X <? 6 then 1 else if ds_level X =? 6 then 2 else 3.
Definition zhv (w fl d : Z) : Z := let h := (8 + (w - 8) * 16) * 256 + fl * 64 + d * 32 in h + (31 - h mod 31).

Lemma zhdr_zhv : forall X, 9 <= ds_w_bits X <= 15 ->
  zhdr X = zhv (ds_w_bits X) (zfl X) (if ds_strstart X =? 0 then 0 else 1).
Proof.
  intros X Hw. unfold zhdr, zhdr0, zhv, zfl, Z_DEFLATED, PRESET_DICT, Z_HUFFMAN_ONLY. cbv zeta.
  assert (W : ds_w_bits X = 9 \/ ds_w_bits X = 10 \/ ds_w_bits X = 11 \/ ds_w_bits X = 12 \/ ds_w_bits X = 13
              \/ ds_w_bits X = 14 \/ ds_w_bits X = 15) by lia.
  destruct ((2 <=? ds_strategy X) || (ds_level X <? 2)); [|destruct (ds_level X <? 6); [|destruct (ds_level X =? 6)]];
    destruct (ds_strstart X =? 0); cbn [negb];
    destruct W as [W|[W|[W|[W|[W|[W|W]]]]]]; rewrite W; vm_compute; reflexivity.
Qed.

Local Ltac zfl_case :=
  unfold zfl;
  repeat match goal with
         | |- context [?a <=? ?b] => destruct (Z.leb_spec a b)
         | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
         | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
         end;
  cbn [orb]; first [reflexivity | lia].

(* the header block's state: the two header bytes, adler := 1, status := 113 (the shape of Defl6p_calls.hdr_st_g) *)
Definition hdr_st_w (X : deflate_state) : deflate_state :=
  set_status (set_strm
    (set_pending_buf (set_pending (set_pending_buf (set_pending X 1) (arr_set (ds_pending_buf X) 0 (wrap8 (zhdr X / 2 ^ 8)))) 2)
                     (arr_set (arr_set (ds_pending_buf X) 0 (wrap8 (zhdr X / 2 ^ 8))) 1 (wrap8 (zhdr X))))
    (cset_adler (ds_strm X) 1)) 113.

(* one inlined putByte at pending index i, in the walk's store order (pending first, then the byte) *)
Definition pbput (X : deflate_state) (i v : Z) : deflate_state :=
  set_pending_buf (set_pending X (i + 1)) (arr_set (ds_pending_buf X) i (wrap8 v)).

(* with a dictionary: the header, the dictionary's adler (four bytes), adler := 1, status := 113 *)
Definition hdr_st_wd (X : deflate_state) : deflate_state :=
  let a := cs_adler (ds_strm X) in
  set_status (set_strm
    (pbput (pbput (pbput (pbput (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)) 2 (a / 2 ^ 24)) 3 (a / 2 ^ 16)) 4 (a / 2 ^ 8)) 5 a)
    (cset_adler (ds_strm X) 1)) 113.

Lemma hw0S2 : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pa.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw 0 ->
  ds_pending X = 0 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> ds_strstart X = 0 -> 2 <= PBL ->
  2 <= ds_strategy X ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (hdr_st_w X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pa.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl S2.
  pose proof (zhdr_zhv X Hwb) as EZ. rewrite Hss in EZ. cbn [Z.eqb] in EZ.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_w_bits C84. sc_cell Hsc ds6p_strategy C200.
  sc_cell Hsc ds6p_level C196. sc_cell Hsc ds6p_strstart C172. rewrite Hss in C172.
  sc_cell Hsc ds6p_pending_buf C16.
  apartF 1%nat 5%nat A15. apartF 1%nat 6%nat A16.
  assert (W : ds_w_bits X = 9 \/ ds_w_bits X = 10 \/ ds_w_bits X = 11 \/ ds_w_bits X = 12 \/ ds_w_bits X = 13
              \/ ds_w_bits X = 14 \/ ds_w_bits X = 15) by lia.
  assert (F : zfl X = 0) by zfl_case.
  destruct W as [W|[W|[W|[W|[W|[W|W]]]]]]; rewrite W in C84.
  { (* S2, w_bits 9 *)
    assert (Ez : zhdr X = 6169) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [true; true; true; true] [RVal (ELit 9); RVal (EVar 37); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 24; KPending; KPb 1 6169; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* S2, w_bits 10 *)
    assert (Ez : zhdr X = 10261) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [true; true; true; true] [RVal (ELit 10); RVal (EVar 37); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 40; KPending; KPb 1 10261; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* S2, w_bits 11 *)
    assert (Ez : zhdr X = 14353) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [true; true; true; true] [RVal (ELit 11); RVal (EVar 37); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 56; KPending; KPb 1 14353; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* S2, w_bits 12 *)
    assert (Ez : zhdr X = 18445) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [true; true; true; true] [RVal (ELit 12); RVal (EVar 37); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 72; KPending; KPb 1 18445; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* S2, w_bits 13 *)
    assert (Ez : zhdr X = 22537) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [true; true; true; true] [RVal (ELit 13); RVal (EVar 37); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 88; KPending; KPb 1 22537; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* S2, w_bits 14 *)
    assert (Ez : zhdr X = 26629) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [true; true; true; true] [RVal (ELit 14); RVal (EVar 37); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 104; KPending; KPb 1 26629; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* S2, w_bits 15 *)
    assert (Ez : zhdr X = 30721) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [true; true; true; true] [RVal (ELit 15); RVal (EVar 37); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 120; KPending; KPb 1 30721; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
Qed.

Lemma hw0L2 : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pa.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw 0 ->
  ds_pending X = 0 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> ds_strstart X = 0 -> 2 <= PBL ->
  ds_strategy X < 2 -> ds_level X < 2 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (hdr_st_w X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pa.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl S2 L2.
  pose proof (zhdr_zhv X Hwb) as EZ. rewrite Hss in EZ. cbn [Z.eqb] in EZ.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_w_bits C84. sc_cell Hsc ds6p_strategy C200.
  sc_cell Hsc ds6p_level C196. sc_cell Hsc ds6p_strstart C172. rewrite Hss in C172.
  sc_cell Hsc ds6p_pending_buf C16.
  apartF 1%nat 5%nat A15. apartF 1%nat 6%nat A16.
  assert (W : ds_w_bits X = 9 \/ ds_w_bits X = 10 \/ ds_w_bits X = 11 \/ ds_w_bits X = 12 \/ ds_w_bits X = 13
              \/ ds_w_bits X = 14 \/ ds_w_bits X = 15) by lia.
  assert (F : zfl X = 0) by zfl_case.
  destruct W as [W|[W|[W|[W|[W|[W|W]]]]]]; rewrite W in C84.
  { (* L2, w_bits 9 *)
    assert (Ez : zhdr X = 6169) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; false; true; true; true] [RVal (ELit 9); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 24; KPending; KPb 1 6169; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* L2, w_bits 10 *)
    assert (Ez : zhdr X = 10261) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; false; true; true; true] [RVal (ELit 10); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 40; KPending; KPb 1 10261; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* L2, w_bits 11 *)
    assert (Ez : zhdr X = 14353) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; false; true; true; true] [RVal (ELit 11); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 56; KPending; KPb 1 14353; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* L2, w_bits 12 *)
    assert (Ez : zhdr X = 18445) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; false; true; true; true] [RVal (ELit 12); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 72; KPending; KPb 1 18445; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* L2, w_bits 13 *)
    assert (Ez : zhdr X = 22537) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; false; true; true; true] [RVal (ELit 13); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 88; KPending; KPb 1 22537; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* L2, w_bits 14 *)
    assert (Ez : zhdr X = 26629) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; false; true; true; true] [RVal (ELit 14); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 104; KPending; KPb 1 26629; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* L2, w_bits 15 *)
    assert (Ez : zhdr X = 30721) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; false; true; true; true] [RVal (ELit 15); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 120; KPending; KPb 1 30721; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
Qed.

Lemma hw0L6 : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pa.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw 0 ->
  ds_pending X = 0 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> ds_strstart X = 0 -> 2 <= PBL ->
  ds_strategy X < 2 -> 2 <= ds_level X -> ds_level X < 6 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (hdr_st_w X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pa.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl S2 L2 L6.
  pose proof (zhdr_zhv X Hwb) as EZ. rewrite Hss in EZ. cbn [Z.eqb] in EZ.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_w_bits C84. sc_cell Hsc ds6p_strategy C200.
  sc_cell Hsc ds6p_level C196. sc_cell Hsc ds6p_strstart C172. rewrite Hss in C172.
  sc_cell Hsc ds6p_pending_buf C16.
  apartF 1%nat 5%nat A15. apartF 1%nat 6%nat A16.
  assert (W : ds_w_bits X = 9 \/ ds_w_bits X = 10 \/ ds_w_bits X = 11 \/ ds_w_bits X = 12 \/ ds_w_bits X = 13
              \/ ds_w_bits X = 14 \/ ds_w_bits X = 15) by lia.
  assert (F : zfl X = 1) by zfl_case.
  destruct W as [W|[W|[W|[W|[W|[W|W]]]]]]; rewrite W in C84.
  { (* L6, w_bits 9 *)
    assert (Ez : zhdr X = 6231) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; false; true; true; true] [RVal (ELit 9); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 24; KPending; KPb 1 6231; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* L6, w_bits 10 *)
    assert (Ez : zhdr X = 10323) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; false; true; true; true] [RVal (ELit 10); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 40; KPending; KPb 1 10323; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* L6, w_bits 11 *)
    assert (Ez : zhdr X = 14415) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; false; true; true; true] [RVal (ELit 11); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 56; KPending; KPb 1 14415; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* L6, w_bits 12 *)
    assert (Ez : zhdr X = 18507) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; false; true; true; true] [RVal (ELit 12); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 72; KPending; KPb 1 18507; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* L6, w_bits 13 *)
    assert (Ez : zhdr X = 22599) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; false; true; true; true] [RVal (ELit 13); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 88; KPending; KPb 1 22599; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* L6, w_bits 14 *)
    assert (Ez : zhdr X = 26691) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; false; true; true; true] [RVal (ELit 14); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 104; KPending; KPb 1 26691; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* L6, w_bits 15 *)
    assert (Ez : zhdr X = 30814) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; false; true; true; true] [RVal (ELit 15); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 120; KPending; KPb 1 30814; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
Qed.

Lemma hw0E6 : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pa.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw 0 ->
  ds_pending X = 0 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> ds_strstart X = 0 -> 2 <= PBL ->
  ds_strategy X < 2 -> 2 <= ds_level X -> 6 <= ds_level X -> ds_level X = 6 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (hdr_st_w X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pa.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl S2 L2 L6 E6.
  pose proof (zhdr_zhv X Hwb) as EZ. rewrite Hss in EZ. cbn [Z.eqb] in EZ.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_w_bits C84. sc_cell Hsc ds6p_strategy C200.
  sc_cell Hsc ds6p_level C196. sc_cell Hsc ds6p_strstart C172. rewrite Hss in C172.
  sc_cell Hsc ds6p_pending_buf C16.
  apartF 1%nat 5%nat A15. apartF 1%nat 6%nat A16.
  assert (W : ds_w_bits X = 9 \/ ds_w_bits X = 10 \/ ds_w_bits X = 11 \/ ds_w_bits X = 12 \/ ds_w_bits X = 13
              \/ ds_w_bits X = 14 \/ ds_w_bits X = 15) by lia.
  assert (F : zfl X = 2) by zfl_case.
  destruct W as [W|[W|[W|[W|[W|[W|W]]]]]]; rewrite W in C84.
  { (* E6, w_bits 9 *)
    assert (Ez : zhdr X = 6293) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; true; true; true; true; true] [RVal (ELit 9); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 24; KPending; KPb 1 6293; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* E6, w_bits 10 *)
    assert (Ez : zhdr X = 10385) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; true; true; true; true; true] [RVal (ELit 10); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 40; KPending; KPb 1 10385; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* E6, w_bits 11 *)
    assert (Ez : zhdr X = 14477) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; true; true; true; true; true] [RVal (ELit 11); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 56; KPending; KPb 1 14477; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* E6, w_bits 12 *)
    assert (Ez : zhdr X = 18569) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; true; true; true; true; true] [RVal (ELit 12); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 72; KPending; KPb 1 18569; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* E6, w_bits 13 *)
    assert (Ez : zhdr X = 22661) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; true; true; true; true; true] [RVal (ELit 13); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 88; KPending; KPb 1 22661; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* E6, w_bits 14 *)
    assert (Ez : zhdr X = 26753) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; true; true; true; true; true] [RVal (ELit 14); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 104; KPending; KPb 1 26753; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* E6, w_bits 15 *)
    assert (Ez : zhdr X = 30876) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; true; true; true; true; true] [RVal (ELit 15); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 120; KPending; KPb 1 30876; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
Qed.

Lemma hw0G6 : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pa.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw 0 ->
  ds_pending X = 0 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> ds_strstart X = 0 -> 2 <= PBL ->
  ds_strategy X < 2 -> 2 <= ds_level X -> 6 <= ds_level X -> ds_level X <> 6 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (hdr_st_w X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pa.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl S2 L2 L6 E6.
  pose proof (zhdr_zhv X Hwb) as EZ. rewrite Hss in EZ. cbn [Z.eqb] in EZ.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_w_bits C84. sc_cell Hsc ds6p_strategy C200.
  sc_cell Hsc ds6p_level C196. sc_cell Hsc ds6p_strstart C172. rewrite Hss in C172.
  sc_cell Hsc ds6p_pending_buf C16.
  apartF 1%nat 5%nat A15. apartF 1%nat 6%nat A16.
  assert (W : ds_w_bits X = 9 \/ ds_w_bits X = 10 \/ ds_w_bits X = 11 \/ ds_w_bits X = 12 \/ ds_w_bits X = 13
              \/ ds_w_bits X = 14 \/ ds_w_bits X = 15) by lia.
  assert (F : zfl X = 3) by zfl_case.
  destruct W as [W|[W|[W|[W|[W|[W|W]]]]]]; rewrite W in C84.
  { (* G6, w_bits 9 *)
    assert (Ez : zhdr X = 6355) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; true; false; true; true; true] [RVal (ELit 9); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 24; KPending; KPb 1 6355; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* G6, w_bits 10 *)
    assert (Ez : zhdr X = 10447) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; true; false; true; true; true] [RVal (ELit 10); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 40; KPending; KPb 1 10447; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* G6, w_bits 11 *)
    assert (Ez : zhdr X = 14539) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; true; false; true; true; true] [RVal (ELit 11); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 56; KPending; KPb 1 14539; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* G6, w_bits 12 *)
    assert (Ez : zhdr X = 18631) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; true; false; true; true; true] [RVal (ELit 12); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 72; KPending; KPb 1 18631; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* G6, w_bits 13 *)
    assert (Ez : zhdr X = 22723) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; true; false; true; true; true] [RVal (ELit 13); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 88; KPending; KPb 1 22723; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* G6, w_bits 14 *)
    assert (Ez : zhdr X = 26846) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; true; false; true; true; true] [RVal (ELit 14); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 104; KPending; KPb 1 26846; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
  { (* G6, w_bits 15 *)
    assert (Ez : zhdr X = 30938) by (rewrite EZ, W, F; vm_compute; reflexivity).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [false; true; true; false; true; true; true] [RVal (ELit 15); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 120; KPending; KPb 1 30938; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_w;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  }
Qed.

(* ===== the zlib header at status 42, any window size, no dictionary: +0x1dc -> flush_pending ===== *)
Lemma hdr_blk_w0 : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pa.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw 0 ->
  ds_pending X = 0 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> ds_strstart X = 0 -> 2 <= PBL ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (hdr_st_w X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pa.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl.
  destruct (Z.leb_spec 2 (ds_strategy X)) as [S2|S2]; [exact (hw0S2 regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl S2)|].
  destruct (Z.ltb_spec (ds_level X) 2) as [L2|L2]; [exact (hw0L2 regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl S2 L2)|].
  destruct (Z.ltb_spec (ds_level X) 6) as [L6|L6]; [exact (hw0L6 regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl S2 L2 L6)|].
  destruct (Z.eqb_spec (ds_level X) 6) as [E6|E6]; [exact (hw0E6 regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl S2 L2 L6 E6) | exact (hw0G6 regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl S2 L2 L6 E6)].
Qed.

End Walk.
End FXG.
