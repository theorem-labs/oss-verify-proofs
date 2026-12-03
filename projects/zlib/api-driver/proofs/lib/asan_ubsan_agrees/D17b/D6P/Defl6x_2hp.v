(*         (Part D, unit E, E15 HCRC_STATE,           ): the P twin of        's                       on the dsl PLAIN image (D6P):
   deflate()'s HCRC_STATE (status 103), the model's HCRC_STATE in stages (hc_room .. hc_f, [hcf]):
   - [hc1p_blk] +0xc88 -> +0xd04 (no hcrc) / flush_pending (ra := +0xca8) / +0xcb8; [hc2p_blk] +0xca8 -> +0xcb8 or
     the early return +0xdf8; [hc3p_blk] +0xcb8 -> +0xd04 (the two put_byte, crc32(0, NULL, 0) walked through: crc32_z
     returns 0 before any frame, adler := 0); [hc5p_blk] +0xd04 -> flush_pending (status := 113, ra := +0xd14);
     [hc6p_blk] +0xd14 -> the block test +0xd24 (a0 = strm, a1 = flush) or the early return +0xdf8.
   - [hcrc_blkp]: all of it, to hc_pc (snd (hcf h X)) with DI at fst (hcf h X). It takes gzhead's hcrc cell in the current memory (W1's P record facts give it).
   Kit from Defl6w_4p (D6P/Defl6w_2p's). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6_1p Defl6_4p Defl6w_4p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters RefDeflateHdr4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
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



(* ===== deflate()'s entry at status 57 (GZIP_STATE) ===== *)

Local Ltac agree_tower :=
  lazymatch goal with
  | |- agree_out ?F ?m (wbytes ?M (zw ?b) ?bs) =>
      apply agree_out_wbytes;
      [ agree_tower | lia
      | rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia
      | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia ]
  | |- agree_out ?F ?m ?m => apply agree_out_refl
  end.

Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.

(* ===== the model's HCRC_STATE in stages ===== *)

(* hcrc set and no room for the two crc bytes: the state is flushed first *)
Definition hc_room (h : gz_header) (X : deflate_state) : bool :=
  negb (gzh_hcrc h =? 0) && (ds_pending_buf_size X <? ds_pending X + 2).
Definition hc_x1 (h : gz_header) (X : deflate_state) : deflate_state := if hc_room h X then flush_pending X else X.
(* the two crc bytes, then adler := crc32(0, NULL, 0) *)
Definition hc_cr (Y : deflate_state) : deflate_state :=
  let a := cs_adler (ds_strm Y) in
  let s := put_byte (put_byte Y (Z.land a 255)) (Z.land (Z.shiftr a 8) 255) in
  set_strm s (cset_adler (ds_strm s) crc32_init).
Definition hc_y (h : gz_header) (X : deflate_state) : deflate_state := if gzh_hcrc h =? 0 then X else hc_cr (hc_x1 h X).
(* status := BUSY_STATE, then flush_pending *)
Definition hc_f (h : gz_header) (X : deflate_state) : deflate_state := flush_pending (set_status (hc_y h X) BUSY_STATE).

(* ===== E14's P walks this file reuses ===== *)
Local Abbreviation DI_put_byte := (Defl6w_4p.DI_put_byte ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_status := (Defl6_1p.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adler := (Defl6_1p.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_fpn := (Defl6_4p.call_fpn ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS).
Lemma land255_mod : forall x, Z.land x 255 mod 2 ^ 8 = x mod 2 ^ 8.
Proof using . intros x. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_mod. lia. Qed.

(* the stops of this file's runs: the two HCRC joins, the block test, the early return and flush_pending (crc32(0,
   NULL, 0) is walked through: crc32_z returns 0 before any frame) *)
Definition dfCx2hp : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrP.f_deflate + 0xc58)); (addr! (AddrP.f_deflate + 0xca4)); (addr! (AddrP.f_deflate + 0xcc4));
       (addr! (AddrP.f_deflate + 0xd98)); AddrP.f_flush_pending] [].

Local Ltac runh pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfCx2hp fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* ===== +0xc88: gzhead's hcrc; with it, room for two bytes or a flush first (a0 = strm on entry) ===== *)

Definition hc1p_pc (h : gz_header) (X : deflate_state) : word :=
  if gzh_hcrc h =? 0 then ((waddr! (AddrP.f_deflate + 0xca4)) : word)
  else if ds_pending_buf_size X <? ds_pending X + 2 then ((waddr! AddrP.f_flush_pending) : word)
  else ((waddr! (AddrP.f_deflate + 0xc58)) : word).

Lemma hc1p_blk : forall regs m1 m X G h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> ds_gzhead X = G -> 0 < G -> G + 72 <= 2 ^ 64 ->
  cell DPImg.psegs m (G + 68) 4 (gzh_hcrc h mod 2 ^ 32) -> -2 ^ 31 <= gzh_hcrc h < 2 ^ 31 ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= ds_pending_buf_size X < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc28)) : word) m s6p_rom) (mkst R (hc1p_pc h X) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (gzh_hcrc h <> 0 -> ds_pending_buf_size X < ds_pending X + 2 -> getr R 1 = ((waddr! (AddrP.f_deflate + 0xc48)) : word))
    /\ (gzh_hcrc h <> 0 -> ds_pending X + 2 <= ds_pending_buf_size X -> getr R 11 = zw (ds_pending X))
    /\ (forall r : reg, reg_in r [1; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X G h HDI HRG P10 EG G0 G1 Chc Rhc Hp Hsz.
  pose proof (Z.mod_pos_bound (gzh_hcrc h) (2 ^ 32) ltac:(lia)) as Rhc32.
  remember (gzh_hcrc h mod 2 ^ 32) as hc32 eqn:Ehc32.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending C40.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth DPImg.psegs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  unfold hc1p_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runh [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat)] 20%nat
      [true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 71)] [G].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|].
    split; [intros Hc; exfalso; exact (Hc H0)|]. split; [intros Hc; exfalso; exact (Hc H0)|]. fr_weak Hfr.
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz0 : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec (ds_pending_buf_size X) (ds_pending X + 2)) as [Hr|Hr].
    + runh [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat)] 20%nat
        [false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 64 - 71); (37%nat, 2 ^ 32); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31)]
        [G; hc32; ds_pending X; ds_pending_buf_size X].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|].
      split; [intros _ _; reg1 HR Hfr|]. split; [intros _ Hc; exfalso; lia|]. fr_weak Hfr.
    + runh [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat)] 20%nat
        [false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 64 - 71); (37%nat, 2 ^ 32); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31)]
        [G; hc32; ds_pending X; ds_pending_buf_size X].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|].
      split; [intros _ Hc; exfalso; lia|]. split; [intros _ _; reg1 HR Hfr|]. fr_weak Hfr.
Qed.

(* ===== +0xca8 (flush_pending returned): pending left -> the early return, else the crc bytes at +0xcb8 ===== *)

Definition hc2p_pc (X : deflate_state) : word :=
  if ds_pending X =? 0 then ((waddr! (AddrP.f_deflate + 0xc58)) : word) else ((waddr! (AddrP.f_deflate + 0xd98)) : word).

Lemma hc2p_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS regs -> 0 <= ds_pending X < 2 ^ 63 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc48)) : word) m s6p_rom) (mkst R (hc2p_pc X) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R /\ (ds_pending X = 0 -> getr R 11 = zw 0 /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG Hpd. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending C40.
  unfold hc2p_pc. destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
  - rewrite Hz in C40.
    runh [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 8%nat
      [false] [RVal (ELit 0)] NoBounds (@nil Z).
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros _; split; reg1 HR Hfr | fr_weak Hfr].
  - runh [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 8%nat
      [true] [RVal (EVar 36)] [(36%nat, 2 ^ 63)] [ds_pending X].
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros Hc; exfalso; lia | fr_weak Hfr].
Qed.

(* ===== +0xcb8: the two crc bytes, crc32(0, NULL, 0) walked through, adler := 0, on to +0xd04 ===== *)

Local Ltac hcsc :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte; lia
        | rewrite land255_mod; reflexivity
        | rewrite ?Z.shiftr_div_pow2 by lia; rewrite land255_mod; reflexivity
        | match goal with |- ?g => fail 100 "SIDE" g end ].

Lemma hc3p_blk : forall regs m1 m Y,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS regs -> getr regs 11 = zw (ds_pending Y) -> getr regs 10 = zw strm ->
  0 <= ds_pending Y -> ds_pending Y + 2 <= PBL -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc58)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xca4)) : word) M s6p_rom)
    /\ DI m1 M (hc_cr Y) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r (1%bv :: c_clob) = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y HDI HRG P11 P10 Hp0 Hp2 Had.
  open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_buf C16.
  zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 5%nat A15. apartF 1%nat 6%nat A16. apartF 5%nat 6%nat A56.
  runh [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (11, EVar 37%nat)] 60%nat
    [true] [RVal (EVar 36); RVal (EVar 38)]
    [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64)] [PB; ds_pending Y; cs_adler (ds_strm Y)].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  ex2. split; [exact Hms|].
  split.
  { unfold hc_cr. cbv zeta.
    eapply DI_st_adler; [| reflexivity | unfold crc32_init; lia].
    eapply DI_put_byte; [| hcsc | hcsc | hcsc | hcsc | hcsc].
    eapply DI_put_byte; [exact HDI | hcsc | hcsc | hcsc | hcsc | hcsc]. }
  split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

(* ===== +0xd04: status := BUSY_STATE, flush_pending(strm) (ra := +0xd14) ===== *)

Lemma hc5p_blk : forall regs m1 m Z0,
  DI m1 m Z0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS regs ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xca4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (set_status Z0 BUSY_STATE) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xcb4)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Z0 HDI HRG. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_status C8.
  runh [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 8%nat
    (@nil bool) NoReads NoBounds (@nil Z).
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  ex2. split; [exact Hms|]. split; [eapply DI_st_status; [exact HDI | reflexivity]|].
  split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ===== +0xd14 (flush_pending returned): pending left -> the early return, else the block test (a0 = strm, a1 = flush) ===== *)

Definition hc6p_pc (X : deflate_state) : word :=
  if ds_pending X =? 0 then ((waddr! (AddrP.f_deflate + 0xcc4)) : word) else ((waddr! (AddrP.f_deflate + 0xd98)) : word).

Lemma hc6p_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS regs -> 0 <= ds_pending X < 2 ^ 63 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcb4)) : word) m s6p_rom) (mkst R (hc6p_pc X) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG Hpd. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending C40.
  unfold hc6p_pc. destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
  - rewrite Hz in C40.
    runh [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 8%nat
      [false] [RVal (ELit 0)] NoBounds (@nil Z).
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - runh [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 8%nat
      [true] [RVal (EVar 36)] [(36%nat, 2 ^ 63)] [ds_pending X].
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ===== HCRC_STATE, the body +0xc88 to the block test +0xd24 or the early return +0xdf8 ===== *)

(* the model's HCRC_STATE as the walk runs it: (the state at the stop, returned with pending output?). It is        's
   D6U/Defl6x_2.gzx_hcrc (Defl6x_Tp.gzx_hcrc_hcf), whose gzx_hcrc_eq ties it to DeflateGz.deflate_hcrc_state *)
Definition hcf (h : gz_header) (X : deflate_state) : deflate_state * bool :=
  if hc_room h X && negb (ds_pending (flush_pending X) =? 0) then (flush_pending X, true)
  else (hc_f h X, negb (ds_pending (hc_f h X) =? 0)).

Definition hc_pc (b : bool) (pc0 : word) : word := if b then ((waddr! (AddrP.f_deflate + 0xd98)) : word) else pc0.

Lemma hcrc_blkp : forall regs m1 m X G h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> ds_gzhead X = G -> 0 < G ->
  G + 72 <= 2 ^ 64 -> cell DPImg.psegs m (G + 68) 4 (gzh_hcrc h mod 2 ^ 32) -> -2 ^ 31 <= gzh_hcrc h < 2 ^ 31 ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= ds_pending_buf_size X < 2 ^ 31 ->
  (hc_room h X = true -> Defl6_M_free.fp_pre6 PBL X /\ 0 <= ds_pending (flush_pending X) < 2 ^ 63) ->
  (gzh_hcrc h <> 0 -> (hc_room h X = true -> ds_pending (flush_pending X) = 0) ->
     0 <= ds_pending (hc_x1 h X) /\ ds_pending (hc_x1 h X) + 2 <= PBL /\ 0 <= cs_adler (ds_strm (hc_x1 h X)) < 2 ^ 64) ->
  ((hc_room h X = true -> ds_pending (flush_pending X) = 0) ->
     Defl6_M_free.fp_pre6 PBL (set_status (hc_y h X) BUSY_STATE) /\ 0 <= ds_pending (hc_f h X) < 2 ^ 63) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc28)) : word) m s6p_rom)
                       (mkst R (hc_pc (snd (hcf h X)) ((waddr! (AddrP.f_deflate + 0xcc4)) : word)) M s6p_rom)
    /\ DI m1 M (fst (hcf h X)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R
    /\ (snd (hcf h X) = false -> getr R 10 = zw strm /\ getr R 11 = zw flush)
    /\ (forall r : reg, reg_in r (1%bv :: c_clob) = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X G h HDI HRG P10 EG G0 G1 Chc Rhc Hp Hsz Hfp1 Hcr Hfp2.
  destruct (hc1p_blk regs m1 m X G h HDI HRG P10 EG G0 G1 Chc Rhc Hp Hsz) as (R1 & Hms1 & HRG1 & A10 & Anr & Ar & Hfr1).
  unfold hc1p_pc in Hms1.
  (* the tail from +0xd04: status := BUSY_STATE, flush_pending, then the block test or the early return *)
  assert (TAIL : forall R M Z0,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc28)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xca4)) : word) M s6p_rom) ->
    DI m1 M Z0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R -> Z0 = hc_y h X ->
    (forall r : reg, reg_in r (1%bv :: c_clob) = false -> getr R r = getr regs r) ->
    (hc_room h X = true -> ds_pending (flush_pending X) = 0) ->
    exists R' M',
      msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc28)) : word) m s6p_rom)
                         (mkst R' (hc_pc (snd (hcf h X)) ((waddr! (AddrP.f_deflate + 0xcc4)) : word)) M' s6p_rom)
      /\ DI m1 M' (fst (hcf h X)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R'
      /\ (snd (hcf h X) = false -> getr R' 10 = zw strm /\ getr R' 11 = zw flush)
      /\ (forall r : reg, reg_in r (1%bv :: c_clob) = false -> getr R' r = getr regs r)).
  { intros R M Z0 Hms HDIz HRGz EZ Hfrz Hnr.
    destruct (Hfp2 Hnr) as (Hfpz & Hpz).
    assert (E1 : hc_room h X && negb (ds_pending (flush_pending X) =? 0) = false).
    { destruct (hc_room h X) eqn:Er; [|reflexivity]. rewrite (Hnr eq_refl). reflexivity. }
    unfold hcf. rewrite E1. cbn [fst snd].
    destruct (hc5p_blk R m1 M Z0 HDIz HRGz) as (R5 & M5 & Hms5 & HDI5 & HRG5 & B10 & B1 & Hfr5).
    rewrite EZ in HDI5.
    destruct (call_fpn R5 m1 M5 (set_status (hc_y h X) BUSY_STATE) ((waddr! (AddrP.f_deflate + 0xcb4)) : word)
                HDI5 HRG5 B10 B1 ltac:(apply ret_ok_even; reflexivity) Hfpz) as (R6 & M6 & Hms6 & HDI6 & HRG6 & C1 & Hfr6).
    change (flush_pending (set_status (hc_y h X) BUSY_STATE)) with (hc_f h X) in HDI6.
    destruct (hc6p_blk R6 m1 M6 (hc_f h X) HDI6 HRG6 Hpz) as (R7 & Hms7 & HRG7 & G10 & G11 & Hfr7).
    unfold hc6p_pc in Hms7.
    exists R7, M6.
    split; [| split; [exact HDI6|]; split; [exact HRG7|]; split; [intros _; exact (conj G10 G11)|];
              intros r Hr; rewrite (Hfr7 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
                                   (Hfr6 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
                                   (Hfr5 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)); exact (Hfrz r Hr)].
    destruct (Z.eqb_spec (ds_pending (hc_f h X)) 0) as [Hq|Hq]; cbv iota beta delta [negb hc_pc];
      (eapply msteps_trans; [exact Hms|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6 | exact Hms7]). }
  destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0].
  - (* no header crc: on to +0xd04 at once *)
    assert (Er : hc_room h X = false) by (unfold hc_room; rewrite (proj2 (Z.eqb_eq _ _) H0); reflexivity).
    apply (TAIL R1 m X Hms1 HDI HRG1 ltac:(unfold hc_y; rewrite (proj2 (Z.eqb_eq _ _) H0); reflexivity)
             ltac:(intros r Hr; apply Hfr1; eapply reg_in_sub; [| exact Hr]; reflexivity)
             ltac:(intros Hc; rewrite Er in Hc; discriminate Hc)).
  - (* the two crc bytes from Y (X, or flush_pending X when there was no room), then +0xd04 *)
    assert (CRB : forall R M Y,
      msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc28)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xc58)) : word) M s6p_rom) ->
      DI m1 M Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R -> getr R 11 = zw (ds_pending Y) -> getr R 10 = zw strm -> Y = hc_x1 h X ->
      (forall r : reg, reg_in r (1%bv :: c_clob) = false -> getr R r = getr regs r) ->
      (hc_room h X = true -> ds_pending (flush_pending X) = 0) ->
      exists R' M',
        msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc28)) : word) m s6p_rom) (mkst R' ((waddr! (AddrP.f_deflate + 0xca4)) : word) M' s6p_rom)
        /\ DI m1 M' (hc_y h X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2hp.FXG.Walk.HREGS R'
        /\ (forall r : reg, reg_in r (1%bv :: c_clob) = false -> getr R' r = getr regs r)).
    { intros R M Y Hms HDIy HRGy P11 P10' EY Hfry Hnr.
      destruct (Hcr H0 Hnr) as (Hy0 & Hy2 & Hya). rewrite <- EY in Hy0, Hy2, Hya.
      destruct (hc3p_blk R m1 M Y HDIy HRGy P11 P10' Hy0 Hy2 Hya) as (R3 & M3 & Hms3 & HDI3 & HRG3 & Hfr3).
      exists R3, M3. split; [eapply msteps_trans; [exact Hms | exact Hms3]|].
      split; [replace (hc_y h X) with (hc_cr Y) by (unfold hc_y; rewrite (proj2 (Z.eqb_neq _ _) H0), EY; reflexivity); exact HDI3|].
      split; [exact HRG3|].
      intros r Hr; rewrite (Hfr3 r Hr); exact (Hfry r Hr). }
    destruct (Z.ltb_spec (ds_pending_buf_size X) (ds_pending X + 2)) as [Hr|Hr].
    + (* no room: flush_pending first *)
      assert (Er : hc_room h X = true)
        by (unfold hc_room; rewrite (proj2 (Z.eqb_neq _ _) H0), (proj2 (Z.ltb_lt _ _) Hr); reflexivity).
      destruct (Hfp1 Er) as (Hfpx & Hpx).
      pose proof (Anr H0 Hr) as B1.
      destruct (call_fpn R1 m1 m X ((waddr! (AddrP.f_deflate + 0xc48)) : word) HDI HRG1 A10 B1
                  ltac:(apply ret_ok_even; reflexivity) Hfpx) as (R2 & M2 & Hms2 & HDI2 & HRG2 & C1 & Hfr2).
      replace (ds_pending_buf_size X <? ds_pending X + 2) with true in Hms1 by (symmetry; apply Z.ltb_lt; exact Hr).
      try rewrite (proj2 (Z.eqb_neq _ _) H0) in Hms1. cbv iota in Hms1.
      destruct (hc2p_blk R2 m1 M2 (flush_pending X) HDI2 HRG2 Hpx) as (R3 & Hms3 & HRG3 & D0 & Hfr3).
      unfold hc2p_pc in Hms3.
      destruct (Z.eqb_spec (ds_pending (flush_pending X)) 0) as [Hq|Hq].
      * destruct (D0 Hq) as (D11 & D10).
        destruct (CRB R3 M2 (flush_pending X) ltac:(eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3])
                    HDI2 HRG3 ltac:(rewrite Hq; exact D11) D10 ltac:(unfold hc_x1; rewrite Er; reflexivity)
                    ltac:(intros r Hr'; rewrite (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr']; reflexivity)),
                                                (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr']; reflexivity));
                          apply Hfr1; eapply reg_in_sub; [| exact Hr']; reflexivity)
                    ltac:(intros _; exact Hq))
          as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hfr5).
        exact (TAIL R5 M5 (hc_y h X) Hms5 HDI5 HRG5 eq_refl Hfr5 (fun _ => Hq)).
      * (* pending output left: the early return with flush_pending X *)
        assert (E1 : hc_room h X && negb (ds_pending (flush_pending X) =? 0) = true)
          by (rewrite Er, (proj2 (Z.eqb_neq _ _) Hq); reflexivity).
        unfold hcf. rewrite E1. cbn [fst snd].
        exists R3, M2.
        split; [unfold hc_pc; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
        split; [exact HDI2|]. split; [exact HRG3|]. split; [intros Hf; discriminate Hf|].
        intros r Hr'; rewrite (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr']; reflexivity)),
                              (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr']; reflexivity));
          apply Hfr1; eapply reg_in_sub; [| exact Hr']; reflexivity.
    + (* room for the two bytes *)
      assert (Er : hc_room h X = false)
        by (unfold hc_room; rewrite (proj2 (Z.eqb_neq _ _) H0), (proj2 (Z.ltb_ge _ _) Hr); reflexivity).
      replace (ds_pending_buf_size X <? ds_pending X + 2) with false in Hms1 by (symmetry; apply Z.ltb_ge; exact Hr).
      try rewrite (proj2 (Z.eqb_neq _ _) H0) in Hms1. cbv iota in Hms1.
      destruct (CRB R1 m X Hms1 HDI HRG1 (Ar H0 Hr) A10 ltac:(unfold hc_x1; rewrite Er; reflexivity)
                  ltac:(intros r Hr'; apply Hfr1; eapply reg_in_sub; [| exact Hr']; reflexivity)
                  ltac:(intros Hc; rewrite Er in Hc; discriminate Hc))
        as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hfr5).
      exact (TAIL R5 M5 (hc_y h X) Hms5 HDI5 HRG5 eq_refl Hfr5 ltac:(intros Hc; rewrite Er in Hc; discriminate Hc)).
Qed.

End Walk.
End FXG.
