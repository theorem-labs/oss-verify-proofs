(*                     ,      ENGINE fix (                    ), SPEED ONLY, supersedes my split text                                   hw1L6 and hw1E6
   now run ONE header walk each with w_bits symbolic (deflate+0x1cc .. +0x27c, Defl6w_2pt.dfC27), split on w_bits after it,
   and finish through the shared tail Defl6w_2pt.hw1_tail (+0x27c .. flush_pending, walked once, NEW file). Each run's five
   side conditions are proved in separate sentences (symex_open, copied from          's Ifw1         ,    ). Statements
   unchanged. *)
(*                     ,     FILE SPLIT of G01's D17b/D6P/Defl6w_2p.v (r2a         ;                     ): this file,
   Defl6w_2pc, holds hw1L6 and hw1E6. Statements unchanged apart from the HREGS abbreviation's own module path; the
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Defl6w_2pa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Defl6w_2pt.   (*                 the shared tail *)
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
Local Ltac zfl_case :=
  unfold zfl;
  repeat match goal with
         | |- context [?a <=? ?b] => destruct (Z.leb_spec a b)
         | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
         | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
         end;
  cbn [orb]; first [reflexivity | lia].

(* =====                ENGINE fix (                  ): ONE header run per lemma (w_bits symbolic), stopped at
   deflate+0x27c (Defl6w_2pt.dfC27), then the shared tail Defl6w_2pt.hw1_tail (through the wrapper hw1_tailL) ===== *)
(*      (         , ENGINE rows): symex_open and ob_sc .. ob_sok are copied word for word (   , same names) from          's
   D17b/J6B/Ifw1.v (        ): SymEx2Tac.symex with its five side-condition assertions left OPEN as goals 1-5 (scs, pins, vb,
   fb, sok); the main branch is finished in the same sentence. A caller proves them in separate sentences, last goal first.
   The engine (SymEx2Tac) is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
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
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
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
          | assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
(* run_gen / run_genC with symex_open: the five side goals stay open (goals 1-5, the walk's goal 6); side_left is run_gen's
   closer for a goal left after them (any goal without the run's regs_ok fact) *)
Local Ltac run_genO cfgx pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let cv := eval vm_compute in cfgx in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex_open DPImg.psegs cv fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end.
Local Ltac side_left :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run_genC cfgx pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let cv := eval vm_compute in cfgx in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs cv fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* a stored byte whose value is a CLOSED term (the header byte once w_bits and strstart's test are literals) is replaced by its
   value, so di_fwd's byte check compares literals *)
Local Ltac closed_bytes H :=
  repeat match type of H with context [Z_to_le_bytes 1 ?e] =>
    lazymatch isZcst e with true => fail | _ => idtac end;
    let v := eval vm_compute in e in
    lazymatch isZcst v with true => change e with v in H end
  end.

(* Defl6w_2pt.hw1_tail restated in this Section (its own Section arguments found by eapply / eassumption) *)
Lemma hw1_tailL : forall regs m1 m Y,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pc.FXG.Walk.HREGS regs -> getr regs 10 = zw strm ->
  ds_pending Y = 2 -> 0 < ds_strstart Y < 2 ^ 31 -> 6 <= PBL -> 0 <= cs_adler (ds_strm Y) < 2 ^ 32 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x27c)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (tl_st Y)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pc.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof. intros. eapply hw1_tail; eassumption. Qed.

Lemma hw1L6 : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pc.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw 0 ->
  ds_pending X = 0 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> 0 < ds_strstart X < 2 ^ 31 ->
  6 <= PBL -> 0 <= cs_adler (ds_strm X) < 2 ^ 32 ->
  ds_strategy X < 2 -> 2 <= ds_level X -> ds_level X < 6 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (hdr_st_wd X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pc.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl Had S2 L2 L6.
  assert (Hsp : 0 < ds_strstart X) by lia.
  pose proof (zhdr_zhv X Hwb) as EZ. rewrite (proj2 (Z.eqb_neq (ds_strstart X) 0) ltac:(lia)) in EZ.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_w_bits C84. sc_cell Hsc ds6p_strategy C200.
  sc_cell Hsc ds6p_level C196. sc_cell Hsc ds6p_strstart C172.
  sc_cell Hsc ds6p_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 5%nat A15. apartF 1%nat 6%nat A16. apartF 5%nat 6%nat A56.
  assert (W : ds_w_bits X = 9 \/ ds_w_bits X = 10 \/ ds_w_bits X = 11 \/ ds_w_bits X = 12 \/ ds_w_bits X = 13
              \/ ds_w_bits X = 14 \/ ds_w_bits X = 15) by lia.
  assert (F : zfl X = 1) by zfl_case.
  (* ONE header run with w_bits symbolic (              ): +0x1cc .. +0x27c; then the w_bits split *)
  run_genO dfC27 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 160%nat
    [false; true; false] [RVal (EVar 41); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (EVar 39)]
    [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32); (41%nat, 16)] [PB; ds_strategy X; ds_level X; ds_strstart X; cs_adler (ds_strm X); ds_w_bits X].
  5: ob_sok_a.
  9: ob_sok_b.
  8: ob_sok_b.
  7: ob_sok_b.
  6: ob_sok_b.
  5: ob_sok_b.
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: ob_sc.
  all: side_left.
  rewrite (proj2 (Z.ltb_lt 0 (ds_strstart X)) Hsp) in Hms.
  destruct W as [W|[W|[W|[W|[W|[W|W]]]]]]; rewrite W in Hms.
  { (* L6, w_bits 9 *)
    assert (Ez : zhdr X = 6262) by (rewrite EZ, W, F; vm_compute; reflexivity).
    closed_bytes Hms.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KPending; KPb 0 24; KPending; KPb 1 6262].
    lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ ?M1 _ |- _ =>
      assert (HM : DI m1 M1 (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)))
        by (eapply DI_eqst; [exact H|]; unfold pbput; rewrite Ez; st_close idtac) end.
    destruct (hw1_tailL R m1 _ _ HM ltac:(hregs_via HRG Hfr) ltac:(reg1 HR Hfr)
                ltac:(unfold pbput; dsred; lia) ltac:(unfold pbput; dsred; lia) Hpbl ltac:(unfold pbput; dsred; lia))
      as (R2 & M2 & Hms2 & HD2 & HR2 & B10 & B1 & B18 & Hfr2).
    exists R2, M2. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps_trans; [exact Hms | exact Hms2]|].
    split; [rewrite hdr_st_wd_tl; exact HD2|].
    split; [exact HR2|]. split; [exact B10|]. split; [exact B1|]. split; [exact B18|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
  }
  { (* L6, w_bits 10 *)
    assert (Ez : zhdr X = 10354) by (rewrite EZ, W, F; vm_compute; reflexivity).
    closed_bytes Hms.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KPending; KPb 0 40; KPending; KPb 1 10354].
    lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ ?M1 _ |- _ =>
      assert (HM : DI m1 M1 (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)))
        by (eapply DI_eqst; [exact H|]; unfold pbput; rewrite Ez; st_close idtac) end.
    destruct (hw1_tailL R m1 _ _ HM ltac:(hregs_via HRG Hfr) ltac:(reg1 HR Hfr)
                ltac:(unfold pbput; dsred; lia) ltac:(unfold pbput; dsred; lia) Hpbl ltac:(unfold pbput; dsred; lia))
      as (R2 & M2 & Hms2 & HD2 & HR2 & B10 & B1 & B18 & Hfr2).
    exists R2, M2. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps_trans; [exact Hms | exact Hms2]|].
    split; [rewrite hdr_st_wd_tl; exact HD2|].
    split; [exact HR2|]. split; [exact B10|]. split; [exact B1|]. split; [exact B18|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
  }
  { (* L6, w_bits 11 *)
    assert (Ez : zhdr X = 14446) by (rewrite EZ, W, F; vm_compute; reflexivity).
    closed_bytes Hms.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KPending; KPb 0 56; KPending; KPb 1 14446].
    lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ ?M1 _ |- _ =>
      assert (HM : DI m1 M1 (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)))
        by (eapply DI_eqst; [exact H|]; unfold pbput; rewrite Ez; st_close idtac) end.
    destruct (hw1_tailL R m1 _ _ HM ltac:(hregs_via HRG Hfr) ltac:(reg1 HR Hfr)
                ltac:(unfold pbput; dsred; lia) ltac:(unfold pbput; dsred; lia) Hpbl ltac:(unfold pbput; dsred; lia))
      as (R2 & M2 & Hms2 & HD2 & HR2 & B10 & B1 & B18 & Hfr2).
    exists R2, M2. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps_trans; [exact Hms | exact Hms2]|].
    split; [rewrite hdr_st_wd_tl; exact HD2|].
    split; [exact HR2|]. split; [exact B10|]. split; [exact B1|]. split; [exact B18|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
  }
  { (* L6, w_bits 12 *)
    assert (Ez : zhdr X = 18538) by (rewrite EZ, W, F; vm_compute; reflexivity).
    closed_bytes Hms.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KPending; KPb 0 72; KPending; KPb 1 18538].
    lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ ?M1 _ |- _ =>
      assert (HM : DI m1 M1 (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)))
        by (eapply DI_eqst; [exact H|]; unfold pbput; rewrite Ez; st_close idtac) end.
    destruct (hw1_tailL R m1 _ _ HM ltac:(hregs_via HRG Hfr) ltac:(reg1 HR Hfr)
                ltac:(unfold pbput; dsred; lia) ltac:(unfold pbput; dsred; lia) Hpbl ltac:(unfold pbput; dsred; lia))
      as (R2 & M2 & Hms2 & HD2 & HR2 & B10 & B1 & B18 & Hfr2).
    exists R2, M2. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps_trans; [exact Hms | exact Hms2]|].
    split; [rewrite hdr_st_wd_tl; exact HD2|].
    split; [exact HR2|]. split; [exact B10|]. split; [exact B1|]. split; [exact B18|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
  }
  { (* L6, w_bits 13 *)
    assert (Ez : zhdr X = 22630) by (rewrite EZ, W, F; vm_compute; reflexivity).
    closed_bytes Hms.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KPending; KPb 0 88; KPending; KPb 1 22630].
    lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ ?M1 _ |- _ =>
      assert (HM : DI m1 M1 (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)))
        by (eapply DI_eqst; [exact H|]; unfold pbput; rewrite Ez; st_close idtac) end.
    destruct (hw1_tailL R m1 _ _ HM ltac:(hregs_via HRG Hfr) ltac:(reg1 HR Hfr)
                ltac:(unfold pbput; dsred; lia) ltac:(unfold pbput; dsred; lia) Hpbl ltac:(unfold pbput; dsred; lia))
      as (R2 & M2 & Hms2 & HD2 & HR2 & B10 & B1 & B18 & Hfr2).
    exists R2, M2. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps_trans; [exact Hms | exact Hms2]|].
    split; [rewrite hdr_st_wd_tl; exact HD2|].
    split; [exact HR2|]. split; [exact B10|]. split; [exact B1|]. split; [exact B18|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
  }
  { (* L6, w_bits 14 *)
    assert (Ez : zhdr X = 26722) by (rewrite EZ, W, F; vm_compute; reflexivity).
    closed_bytes Hms.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KPending; KPb 0 104; KPending; KPb 1 26722].
    lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ ?M1 _ |- _ =>
      assert (HM : DI m1 M1 (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)))
        by (eapply DI_eqst; [exact H|]; unfold pbput; rewrite Ez; st_close idtac) end.
    destruct (hw1_tailL R m1 _ _ HM ltac:(hregs_via HRG Hfr) ltac:(reg1 HR Hfr)
                ltac:(unfold pbput; dsred; lia) ltac:(unfold pbput; dsred; lia) Hpbl ltac:(unfold pbput; dsred; lia))
      as (R2 & M2 & Hms2 & HD2 & HR2 & B10 & B1 & B18 & Hfr2).
    exists R2, M2. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps_trans; [exact Hms | exact Hms2]|].
    split; [rewrite hdr_st_wd_tl; exact HD2|].
    split; [exact HR2|]. split; [exact B10|]. split; [exact B1|]. split; [exact B18|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
  }
  { (* L6, w_bits 15 *)
    assert (Ez : zhdr X = 30845) by (rewrite EZ, W, F; vm_compute; reflexivity).
    closed_bytes Hms.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KPending; KPb 0 120; KPending; KPb 1 30845].
    lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ ?M1 _ |- _ =>
      assert (HM : DI m1 M1 (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)))
        by (eapply DI_eqst; [exact H|]; unfold pbput; rewrite Ez; st_close idtac) end.
    destruct (hw1_tailL R m1 _ _ HM ltac:(hregs_via HRG Hfr) ltac:(reg1 HR Hfr)
                ltac:(unfold pbput; dsred; lia) ltac:(unfold pbput; dsred; lia) Hpbl ltac:(unfold pbput; dsred; lia))
      as (R2 & M2 & Hms2 & HD2 & HR2 & B10 & B1 & B18 & Hfr2).
    exists R2, M2. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps_trans; [exact Hms | exact Hms2]|].
    split; [rewrite hdr_st_wd_tl; exact HD2|].
    split; [exact HR2|]. split; [exact B10|]. split; [exact B1|]. split; [exact B18|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
  }
Qed.

Lemma hw1E6 : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pc.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw 0 ->
  ds_pending X = 0 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> 0 < ds_strstart X < 2 ^ 31 ->
  6 <= PBL -> 0 <= cs_adler (ds_strm X) < 2 ^ 32 ->
  ds_strategy X < 2 -> 2 <= ds_level X -> 6 <= ds_level X -> ds_level X = 6 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (hdr_st_wd X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6w_2pc.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl Had S2 L2 L6 E6.
  assert (Hsp : 0 < ds_strstart X) by lia.
  pose proof (zhdr_zhv X Hwb) as EZ. rewrite (proj2 (Z.eqb_neq (ds_strstart X) 0) ltac:(lia)) in EZ.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_w_bits C84. sc_cell Hsc ds6p_strategy C200.
  sc_cell Hsc ds6p_level C196. sc_cell Hsc ds6p_strstart C172.
  sc_cell Hsc ds6p_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 5%nat A15. apartF 1%nat 6%nat A16. apartF 5%nat 6%nat A56.
  assert (W : ds_w_bits X = 9 \/ ds_w_bits X = 10 \/ ds_w_bits X = 11 \/ ds_w_bits X = 12 \/ ds_w_bits X = 13
              \/ ds_w_bits X = 14 \/ ds_w_bits X = 15) by lia.
  assert (F : zfl X = 2) by zfl_case.
  (* ONE header run with w_bits symbolic (              ): +0x1cc .. +0x27c; then the w_bits split *)
  run_genO dfC27 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 160%nat
    [false; true; true; true] [RVal (EVar 41); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (EVar 39)]
    [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32); (41%nat, 16)] [PB; ds_strategy X; ds_level X; ds_strstart X; cs_adler (ds_strm X); ds_w_bits X].
  5: ob_sok_a.
  9: ob_sok_b.
  8: ob_sok_b.
  7: ob_sok_b.
  6: ob_sok_b.
  5: ob_sok_b.
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: ob_sc.
  all: side_left.
  rewrite (proj2 (Z.ltb_lt 0 (ds_strstart X)) Hsp) in Hms.
  destruct W as [W|[W|[W|[W|[W|[W|W]]]]]]; rewrite W in Hms.
  { (* E6, w_bits 9 *)
    assert (Ez : zhdr X = 6324) by (rewrite EZ, W, F; vm_compute; reflexivity).
    closed_bytes Hms.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KPending; KPb 0 24; KPending; KPb 1 6324].
    lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ ?M1 _ |- _ =>
      assert (HM : DI m1 M1 (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)))
        by (eapply DI_eqst; [exact H|]; unfold pbput; rewrite Ez; st_close idtac) end.
    destruct (hw1_tailL R m1 _ _ HM ltac:(hregs_via HRG Hfr) ltac:(reg1 HR Hfr)
                ltac:(unfold pbput; dsred; lia) ltac:(unfold pbput; dsred; lia) Hpbl ltac:(unfold pbput; dsred; lia))
      as (R2 & M2 & Hms2 & HD2 & HR2 & B10 & B1 & B18 & Hfr2).
    exists R2, M2. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps_trans; [exact Hms | exact Hms2]|].
    split; [rewrite hdr_st_wd_tl; exact HD2|].
    split; [exact HR2|]. split; [exact B10|]. split; [exact B1|]. split; [exact B18|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
  }
  { (* E6, w_bits 10 *)
    assert (Ez : zhdr X = 10416) by (rewrite EZ, W, F; vm_compute; reflexivity).
    closed_bytes Hms.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KPending; KPb 0 40; KPending; KPb 1 10416].
    lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ ?M1 _ |- _ =>
      assert (HM : DI m1 M1 (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)))
        by (eapply DI_eqst; [exact H|]; unfold pbput; rewrite Ez; st_close idtac) end.
    destruct (hw1_tailL R m1 _ _ HM ltac:(hregs_via HRG Hfr) ltac:(reg1 HR Hfr)
                ltac:(unfold pbput; dsred; lia) ltac:(unfold pbput; dsred; lia) Hpbl ltac:(unfold pbput; dsred; lia))
      as (R2 & M2 & Hms2 & HD2 & HR2 & B10 & B1 & B18 & Hfr2).
    exists R2, M2. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps_trans; [exact Hms | exact Hms2]|].
    split; [rewrite hdr_st_wd_tl; exact HD2|].
    split; [exact HR2|]. split; [exact B10|]. split; [exact B1|]. split; [exact B18|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
  }
  { (* E6, w_bits 11 *)
    assert (Ez : zhdr X = 14508) by (rewrite EZ, W, F; vm_compute; reflexivity).
    closed_bytes Hms.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KPending; KPb 0 56; KPending; KPb 1 14508].
    lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ ?M1 _ |- _ =>
      assert (HM : DI m1 M1 (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)))
        by (eapply DI_eqst; [exact H|]; unfold pbput; rewrite Ez; st_close idtac) end.
    destruct (hw1_tailL R m1 _ _ HM ltac:(hregs_via HRG Hfr) ltac:(reg1 HR Hfr)
                ltac:(unfold pbput; dsred; lia) ltac:(unfold pbput; dsred; lia) Hpbl ltac:(unfold pbput; dsred; lia))
      as (R2 & M2 & Hms2 & HD2 & HR2 & B10 & B1 & B18 & Hfr2).
    exists R2, M2. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps_trans; [exact Hms | exact Hms2]|].
    split; [rewrite hdr_st_wd_tl; exact HD2|].
    split; [exact HR2|]. split; [exact B10|]. split; [exact B1|]. split; [exact B18|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
  }
  { (* E6, w_bits 12 *)
    assert (Ez : zhdr X = 18600) by (rewrite EZ, W, F; vm_compute; reflexivity).
    closed_bytes Hms.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KPending; KPb 0 72; KPending; KPb 1 18600].
    lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ ?M1 _ |- _ =>
      assert (HM : DI m1 M1 (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)))
        by (eapply DI_eqst; [exact H|]; unfold pbput; rewrite Ez; st_close idtac) end.
    destruct (hw1_tailL R m1 _ _ HM ltac:(hregs_via HRG Hfr) ltac:(reg1 HR Hfr)
                ltac:(unfold pbput; dsred; lia) ltac:(unfold pbput; dsred; lia) Hpbl ltac:(unfold pbput; dsred; lia))
      as (R2 & M2 & Hms2 & HD2 & HR2 & B10 & B1 & B18 & Hfr2).
    exists R2, M2. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps_trans; [exact Hms | exact Hms2]|].
    split; [rewrite hdr_st_wd_tl; exact HD2|].
    split; [exact HR2|]. split; [exact B10|]. split; [exact B1|]. split; [exact B18|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
  }
  { (* E6, w_bits 13 *)
    assert (Ez : zhdr X = 22692) by (rewrite EZ, W, F; vm_compute; reflexivity).
    closed_bytes Hms.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KPending; KPb 0 88; KPending; KPb 1 22692].
    lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ ?M1 _ |- _ =>
      assert (HM : DI m1 M1 (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)))
        by (eapply DI_eqst; [exact H|]; unfold pbput; rewrite Ez; st_close idtac) end.
    destruct (hw1_tailL R m1 _ _ HM ltac:(hregs_via HRG Hfr) ltac:(reg1 HR Hfr)
                ltac:(unfold pbput; dsred; lia) ltac:(unfold pbput; dsred; lia) Hpbl ltac:(unfold pbput; dsred; lia))
      as (R2 & M2 & Hms2 & HD2 & HR2 & B10 & B1 & B18 & Hfr2).
    exists R2, M2. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps_trans; [exact Hms | exact Hms2]|].
    split; [rewrite hdr_st_wd_tl; exact HD2|].
    split; [exact HR2|]. split; [exact B10|]. split; [exact B1|]. split; [exact B18|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
  }
  { (* E6, w_bits 14 *)
    assert (Ez : zhdr X = 26815) by (rewrite EZ, W, F; vm_compute; reflexivity).
    closed_bytes Hms.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KPending; KPb 0 104; KPending; KPb 1 26815].
    lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ ?M1 _ |- _ =>
      assert (HM : DI m1 M1 (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)))
        by (eapply DI_eqst; [exact H|]; unfold pbput; rewrite Ez; st_close idtac) end.
    destruct (hw1_tailL R m1 _ _ HM ltac:(hregs_via HRG Hfr) ltac:(reg1 HR Hfr)
                ltac:(unfold pbput; dsred; lia) ltac:(unfold pbput; dsred; lia) Hpbl ltac:(unfold pbput; dsred; lia))
      as (R2 & M2 & Hms2 & HD2 & HR2 & B10 & B1 & B18 & Hfr2).
    exists R2, M2. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps_trans; [exact Hms | exact Hms2]|].
    split; [rewrite hdr_st_wd_tl; exact HD2|].
    split; [exact HR2|]. split; [exact B10|]. split; [exact B1|]. split; [exact B18|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
  }
  { (* E6, w_bits 15 *)
    assert (Ez : zhdr X = 30907) by (rewrite EZ, W, F; vm_compute; reflexivity).
    closed_bytes Hms.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KPending; KPb 0 120; KPending; KPb 1 30907].
    lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ ?M1 _ |- _ =>
      assert (HM : DI m1 M1 (pbput (pbput X 0 (zhdr X / 2 ^ 8)) 1 (zhdr X)))
        by (eapply DI_eqst; [exact H|]; unfold pbput; rewrite Ez; st_close idtac) end.
    destruct (hw1_tailL R m1 _ _ HM ltac:(hregs_via HRG Hfr) ltac:(reg1 HR Hfr)
                ltac:(unfold pbput; dsred; lia) ltac:(unfold pbput; dsred; lia) Hpbl ltac:(unfold pbput; dsred; lia))
      as (R2 & M2 & Hms2 & HD2 & HR2 & B10 & B1 & B18 & Hfr2).
    exists R2, M2. split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps_trans; [exact Hms | exact Hms2]|].
    split; [rewrite hdr_st_wd_tl; exact HD2|].
    split; [exact HR2|]. split; [exact B10|]. split; [exact B1|]. split; [exact B18|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
  }
Qed.

End Walk.
End FXG.
