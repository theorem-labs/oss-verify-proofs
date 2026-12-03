(*         (Part D, the plain twins, E8a / E8b-P,           ): the blocks of deflate() for every flush on the dsl PLAIN
   image (D6P), as D6U/Defl6u_E8: the post-block branches for Z_PARTIAL_FLUSH (_tr_align), Z_SYNC_FLUSH
   (_tr_stored_block without CLEAR_HASH) and Z_BLOCK (straight to flush_pending), the Z_OK return for any flush but
   Z_FINISH, the DI-level _tr_align call (TrAlign6p's contract); and the prologue for any flush 0..5: the entry checks
   (prob_blkh), the RANK test when it lets the call go on (pend0h_blk) and its Z_BUF_ERROR return (rerr_blk). Kit:
   Defl6_5bp's section, copied up to its cfg (               ). NEW. *)
(* [comment removed for export] *)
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout MemFill FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_4p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p Defl6_4p Defl6_5p TrStored6p Memset6_runp Defl6_5bp TrAlign6p.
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
(* [comment removed for export] *)
Hypothesis MEMSET : memset_run6p.
Hypothesis TSB : tr_stored_block_run6p.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.FRM sp).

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
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6p; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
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
Hypothesis TALIGN : tr_align_run6p.

(* Defl6_5bp's cfg with _tr_align as one more stop *)
Definition dfC8p : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrP.f_deflate + 0x70)); (addr! (AddrP.f_deflate + 0xe4)); (addr! (AddrP.f_deflate + 0xf0)); (addr! (AddrP.f_deflate + 0x11c)); (addr! (AddrP.f_deflate + 0x170)); (addr! (AddrP.f_deflate + 0x1a0)); (addr! (AddrP.f_deflate + 0x1cc)); (addr! (AddrP.f_deflate + 0x320));
       (addr! (AddrP.f_deflate + 0xcc4)); (addr! (AddrP.f_deflate + 0xccc)); (addr! (AddrP.f_deflate + 0xcd4)); (addr! (AddrP.f_deflate + 0xd44)); (addr! (AddrP.f_deflate + 0xd98)); (addr! (AddrP.f_deflate + 0xd9c)); (addr! (AddrP.f_deflate + 0xda4)); (addr! (AddrP.f_deflate + 0xe4c)); (addr! (AddrP.f_deflate + 0xe54)); (addr! (AddrP.f_deflate + 0xf50)); (addr! (AddrP.f_deflate + 0xfcc));
       AddrP.f_flush_pending; (addr! (AddrP.f_flush_pending + 0x24)); (addr! (AddrP.f_flush_pending + 0x4c)); (addr! (AddrP.f_flush_pending + 0x9c));
       AddrP.f__tr_flush_bits; AddrP.f_memcpy; AddrP.f_deflate_slow; AddrP.f__tr_stored_block; AddrP.f_memset;
       AddrP.f__tr_align] [].
Local Ltac run8 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfC8p fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* ------------------------------------------------------------------ *)
(* +0xda4 (the block function returned block_done), by flush           *)
(* ------------------------------------------------------------------ *)

(* Z_BLOCK: no marker block, straight to flush_pending *)
Lemma bd5_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS regs -> getr regs 10 = zw (bs_code block_done) -> flush = 5 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd44)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xe3c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hf5. open_di HDI. open_hregs HRG. cbn [bs_code] in P10.
  rewrite Hf5 in P20.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, ELit 5); (10, ELit 1)] 20%nat
    [true; false; false; true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* Z_PARTIAL_FLUSH: _tr_align *)
Lemma bd1_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS regs -> getr regs 10 = zw (bs_code block_done) -> flush = 1 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd44)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_align) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xd8c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hf1. open_di HDI. open_hregs HRG. cbn [bs_code] in P10.
  rewrite Hf1 in P20.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, ELit 1); (10, ELit 1)] 20%nat
    [true; false; false; false; false] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* after _tr_align: on to flush_pending *)
Lemma bd1b_blk : forall regs m,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS regs ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd8c)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xe3c)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG. open_min. open_hregs HRG.
  run8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HPINS 8%nat NoDirs NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* Z_SYNC_FLUSH: the empty stored block, as Defl6_5bp.bd_a for Z_FULL_FLUSH *)
Lemma bd2_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS regs -> getr regs 10 = zw (bs_code block_done) -> flush = 2 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd44)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_stored_block) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw 0
    /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xde4)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hf2. open_di HDI. open_hregs HRG. cbn [bs_code] in P10.
  rewrite Hf2 in P20.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, ELit 2); (10, ELit 1)] 20%nat
    [true; false; false; false; true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* after _tr_stored_block, Z_SYNC_FLUSH: no CLEAR_HASH, on to flush_pending *)
Lemma bd2b_blk : forall regs m,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS regs -> flush = 2 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xde4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xe3c)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG Hf2. open_min. open_hregs HRG. rewrite Hf2 in P20.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, ELit 2)] 10%nat [true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* +0xeac for any flush but Z_FINISH: on to the Z_OK return +0xeb4 (Defl6_5bp.bd_e for Z_FULL_FLUSH) *)
Lemma bd_e8 : forall regs m,
  getr regs 2 = zw SP -> getr regs 11 = zw flush -> 0 <= flush <= 5 -> flush <> 4 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe4c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xe54)) : word) m s6p_rom)
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m P2 P11 Hfl Hf4. open_min.
  run8 [(2, EVar 33%nat); (11, EVar 34%nat)] 4%nat [false] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* the _tr_align call at the DI level (as Defl6_5bp.call_tsb; a leaf, no frame) *)
(* ------------------------------------------------------------------ *)

Lemma ta_keeps : forall X,
  ds_window (tr_align X) = ds_window X /\ ds_prev (tr_align X) = ds_prev X /\ ds_head (tr_align X) = ds_head X
  /\ ds_strm (tr_align X) = ds_strm X /\ ds_w_size (tr_align X) = ds_w_size X /\ ds_hash_size (tr_align X) = ds_hash_size X
  /\ ds_lit_bufsize (tr_align X) = ds_lit_bufsize X.
Proof.
  intros X. rewrite TrAlign6p.tr_align_eq.
  assert (K : forall s v l, ds_window (send_bits s v l) = ds_window s /\ ds_prev (send_bits s v l) = ds_prev s
                /\ ds_head (send_bits s v l) = ds_head s /\ ds_strm (send_bits s v l) = ds_strm s
                /\ ds_w_size (send_bits s v l) = ds_w_size s /\ ds_hash_size (send_bits s v l) = ds_hash_size s
                /\ ds_lit_bufsize (send_bits s v l) = ds_lit_bufsize s).
  { intros s v l. destruct (Z.ltb_spec (Buf_size - l) (ds_bi_valid s)) as [T|T];
      [rewrite send_bits_flush_eq by exact T | rewrite send_bits_keep_eq by lia]; repeat split; reflexivity. }
  assert (KB : forall s, ds_window (bi_flush s) = ds_window s /\ ds_prev (bi_flush s) = ds_prev s
                /\ ds_head (bi_flush s) = ds_head s /\ ds_strm (bi_flush s) = ds_strm s
                /\ ds_w_size (bi_flush s) = ds_w_size s /\ ds_hash_size (bi_flush s) = ds_hash_size s
                /\ ds_lit_bufsize (bi_flush s) = ds_lit_bufsize s).
  { intros s. unfold bi_flush, put_short, put_byte. cbv zeta.
    destruct (ds_bi_valid s =? 16); [|destruct (8 <=? ds_bi_valid s)]; repeat split; reflexivity. }
  destruct (KB (send_bits (send_bits X 2 3) 0 7)) as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
  destruct (K (send_bits X 2 3) 0 7) as (C1 & C2 & C3 & C4 & C5 & C6 & C7).
  destruct (K X 2 3) as (D1 & D2 & D3 & D4 & D5 & D6 & D7).
  repeat split; congruence.
Qed.

Definition Fta : franges := [(S, ds6p_SIZE); (PB, PBL)].

Lemma call_ta : forall regs m1 m X (ra' : word),
  DI m1 m X -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_align X) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra' ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_align) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ DI m1 m' (tr_align X)
    /\ (forall a w v, cell DPImg.psegs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell DPImg.psegs m' a w v)
    /\ (forall r : reg, reg_in r TA_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X ra' HDI Hret HBI Hroom P10 P1.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6p in Hsp.
  unfold mapped, DEFL_K6p, DEFL_FR6p in MF.
  pose proof (DeflKit6p.BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (BA1 & BA2 & BA3 & _). pose proof (wf_lbs _ HWF) as Wlbs.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. apartF 1%nat 5%nat A15.
  assert (HBRH : BRH Fta S p PBL).
  { unfold BRH, Fta, ds6p_SIZE, dsl_SIZE. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. intros x Hx; cbn; lia. }
  destruct (TALIGN Fta m m S p PBL X ra' regs HBRH Hret (BR_self DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc _ Fta _ _ _ _ _ _ HB)
              HBI Hroom P10 P1)
    as (R & m' & Hms & HB' & Hfr). unfold A6P_TR_ALIGN in Hms. symex_pc_lit_in Hms.
  destruct (BR_back DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) Fta mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold Fta, ds6p_SIZE, dsl_SIZE. intros x [Hx|[Hx|[]]]; cbn in Hx; apply DeflKit6p.in_Fd; unfold DEFL_K6p; lia. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  exists R, m'. split; [exact Hms|].
  assert (HFM : forall x : word, in_franges Fta (bv_unsigned x) -> m x <> None).
  { unfold Fta, ds6p_SIZE, dsl_SIZE. intros x [Hx|[Hx|[]]]; cbn in Hx; [apply MS; exact Hx | apply MP; exact Hx]. }
  destruct (ta_keeps X) as (Kw & Kp & Kh & Ks & Kws & Khs & Klb).
  split.
  { split; [exact HB2|].
    split; [| rewrite Kws, Khs, Klb; exact (conj Ews (conj Ehs Elbs))].
    rewrite Kw, Kp, Kh, Ks.
    eapply (DeflKit6p.RZ_agree _ _ _ _ _ _ _ _ _ _ _ HH m1 m m' _ _ _ _ Fta HR Hag); try exact HGR'; try exact HFM.
    - unfold Fta, ds6p_SIZE, dsl_SIZE. intros x [Hx|[Hx|[]]]; cbn in Hx; apply DeflKit6p.in_GDo; unfold DEFL_K6p, DEFL_FR6p; lia.
    - apartF 1%nat 2%nat A12. apartF 2%nat 5%nat A25. unfold Fta, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartF 1%nat 3%nat A13. apartF 3%nat 5%nat A35. unfold Fta, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartF 1%nat 4%nat A14. apartF 4%nat 5%nat A45. unfold Fta, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartF 1%nat 6%nat A16. apartF 5%nat 6%nat A56. unfold Fta, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartF 1%nat 8%nat A18. apartF 5%nat 8%nat A58. unfold Fta, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartF 1%nat 7%nat A17. apartF 5%nat 7%nat A57. unfold Fta, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia. }
  split; [| exact Hfr].
  intros a w v Hc Ha1 Ha2.
  apply (cell_agree_out DPImg.psegs Fta m m' a w v Hag); [| lia | lia | exact Hc].
  unfold Fta, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* the prologue's checks (+0x78) for any flush 0..5 and no input        *)
(* (Defl6_2p.pro_b, which asks flush in {0, 3, 4} and no input -> FINISH) *)
(* ------------------------------------------------------------------ *)

Lemma sx32_of_modp : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> szwrap 32 (x mod 2 ^ 32) = x.
Proof. intros x Hx. rewrite szwrap_mod by lia. apply szwrap_small; lia. Qed.

(* as Defl6_2p.pro_b, and a5 holds the old last_flush (lw 76(s0)) for the RANK test *)
Lemma prob_blkh : forall regs m1 m X,
  DI m1 m X ->
  getr regs 8 = zw S -> getr regs 2 = zw SP -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  getr regs 13 = zw (ds_status X) ->
  0 <= flush <= 5 -> (flush <> 4 -> ds_status X <> 666) ->
  0 <= ds_status X < 2 ^ 31 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 31 -> 0 < cs_avail_out (ds_strm X) < 2 ^ 31 -> 0 <= ds_pending X < 2 ^ 63 ->
  0 <= cs_next_in (ds_strm X) -> INP + cs_next_in (ds_strm X) < 2 ^ 63 ->
  (cs_avail_in (ds_strm X) <> 0 -> 0 < INP) ->
  - 2 ^ 31 <= ds_last_flush X < 2 ^ 31 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x70)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xe4)) : word) M s6p_rom)
    /\ DI m1 M (set_last_flush X flush)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 12 = zw (ds_pending X) /\ getr R 13 = zw (ds_status X)
    /\ getr R 10 = zw strm /\ getr R 11 = zw flush /\ getr R 14 = zw (cs_avail_in (ds_strm X))
    /\ getr R 15 = zw (ds_last_flush X)
    /\ (forall r : reg, reg_in r [9; 12; 14; 15; 22]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI P8 P2 P10 P11 P13 Hf Hf0 Hst Hai Hao Hpd Hni0 Hni1 HIN0 Hlf. open_di HDI. assert (UINP1 : cs_avail_in (ds_strm X) = 0 \/ 0 < INP) by (destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [UZ|UZ]; [left; exact UZ | right; exact (HIN0 UZ)]).
  zs_cell Zs (@zsl_next_out) C24. zs_cell Zs (@zsl_avail_in) C8. zs_cell Zs (@zsl_next_in) C0z. rewrite Z.add_0_r in C0z.
  zs_cell Zs (@zsl_avail_out) C32.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_last_flush C76.
  assert (RD76 : exists bs, rdn DPImg.psegs m (zw (S + 76)) 4 = Some bs /\ bytes_le_to_Z bs = ds_last_flush X mod 2 ^ 32)
    by exact (cell_read_at DPImg.psegs m (S + 76) 4 _ _ C76 eq_refl).
  pose proof (Z.mod_pos_bound (ds_last_flush X) (2 ^ 32) ltac:(lia)) as Hlfm.
  pose proof (sx32_of_modp (ds_last_flush X) Hlf) as Hsx.
  pose proof (zrh_O _ _ _ _ _ _ _ HL) as HO.
  apartF 1%nat 6%nat A16.
  Local Ltac pro_bh_fin Hms HDI HR Hfr Hsx :=
    clear_aparts; rewrite ?le_bytes_sx32 in Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KLastFlush];
    ex2; split; [exact Hms|]; split; [the_DI|];
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS; repeat split; reg1 HR Hfr|];
    do 5 (split; [reg1 HR Hfr|]);
    split; [first [reg1 HR Hfr | let A := fresh "A" in symex_reg HR (15%bv : reg) as A; rewrite A; rewrite Hsx; reflexivity]|];
    fr_weak Hfr.
  destruct (Z.eq_dec flush 4) as [Ef|Ef4].
  - (* FINISH: the 666 test is skipped *)
    destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [Hz|Hnz]; [rewrite Hz in *|].
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 30%nat
        [false; false; true; true; false]
        [RVal (EVar 37); RVal (ELit 0); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); 0; 0; cs_avail_out (ds_strm X); ds_pending X; ds_last_flush X mod 2 ^ 32].
      pro_bh_fin Hms HDI HR Hfr Hsx.
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 30%nat
        [false; false; false; false; true; false]
        [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31); (39%nat, 2 ^ 63); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_in (ds_strm X); INP + cs_next_in (ds_strm X);
         cs_avail_out (ds_strm X); ds_pending X; ds_last_flush X mod 2 ^ 32].
      pro_bh_fin Hms HDI HR Hfr Hsx.
  - (* not FINISH: status <> 666 *)
    pose proof (Hf0 Ef4) as Hs6.
    destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [Hz|Hnz]; [rewrite Hz in *|].
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 30%nat
        [false; false; true; false; true; false]
        [RVal (EVar 37); RVal (ELit 0); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); 0; 0; cs_avail_out (ds_strm X); ds_pending X; ds_last_flush X mod 2 ^ 32].
      pro_bh_fin Hms HDI HR Hfr Hsx.
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 30%nat
        [false; false; false; false; false; true; false]
        [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31); (39%nat, 2 ^ 63); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_in (ds_strm X); INP + cs_next_in (ds_strm X);
         cs_avail_out (ds_strm X); ds_pending X; ds_last_flush X mod 2 ^ 32].
      pro_bh_fin Hms HDI HR Hfr Hsx.
Qed.

(* ------------------------------------------------------------------ *)
(* +0xec (pending = 0): the RANK test (+0x4c4) when it lets the call go on *)
(* (Defl6_2p.pend0_blk, which asks no input -> FINISH)                  *)
(* ------------------------------------------------------------------ *)

Lemma szwrap_congrp : forall k a b, 0 < k -> (exists q, a = b + q * 2 ^ k) -> szwrap k a = szwrap k b.
Proof.
  intros k a b Hk [q ->]. apply szwrap_of_mod; [exact Hk|]. apply Z.mod_add. lia.
Qed.

(* the code's RANK of the old flush (a5: sll / slti / and -9 / addw) and of the new one (the compiler knows flush <= 5) *)
Lemma rank_code_lfp : forall lf, - 2 ^ 30 <= lf < 2 ^ 30 ->
  szwrap 64 (szwrap 32 (Z.land ((if szwrap 64 (lf mod 2 ^ 64) <? 5 then 1 else 0) + -1) (-9) + lf mod 2 ^ 64 * 2 ^ 1)) = RANK lf.
Proof.
  intros lf H. rewrite szwrap_mod by lia. rewrite (szwrap64_small lf) by lia.
  set (c := Z.land ((if lf <? 5 then 1 else 0) + -1) (-9)).
  assert (Hc : (lf < 5 /\ c = 0) \/ (5 <= lf /\ c = -9)) by (subst c; destruct (Z.ltb_spec lf 5); [left | right]; split; first [lia | reflexivity]).
  rewrite (szwrap_congrp 32 (c + lf mod 2 ^ 64 * 2 ^ 1) (c + lf * 2)) by
    (try lia; exists (- (lf / 2 ^ 64) * 2 ^ 33); pose proof (Z.div_mod lf (2 ^ 64) ltac:(lia)); nia).
  rewrite szwrap32_small by lia. rewrite szwrap64_small by lia.
  unfold RANK. destruct (Z.ltb_spec 4 lf); lia.
Qed.

Lemma rank_code_fp : forall f, 0 <= f <= 5 ->
  szwrap 64 (szwrap 32 (Z.land ((if 0 <? (f + -5) mod 2 ^ 64 then 1 else 0) + -1) (-9) + f * 2 ^ 1)) = RANK f.
Proof.
  intros f H. assert (E : f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5) by lia.
  destruct E as [-> | [-> | [-> | [-> | [-> | ->]]]]]; reflexivity.
Qed.

(* lf is the old last_flush (prob_blkh's a5) *)
Lemma pend0h_blk : forall regs m1 m X lf,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS regs -> getr regs 12 = zw 0 -> getr regs 11 = zw flush ->
  getr regs 14 = zw (cs_avail_in (ds_strm X)) -> getr regs 15 = zw lf ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 31 -> - 2 ^ 30 <= lf < 2 ^ 30 ->
  (cs_avail_in (ds_strm X) = 0 -> flush <> 4 -> RANK lf < RANK flush) ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe4)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x1a0)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 12 = zw 0 /\ getr R 11 = zw flush /\ getr R 10 = getr regs 10 /\ getr R 13 = getr regs 13
    /\ (forall r : reg, reg_in r [12; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X lf HDI HRG P12 P11 P14 P15 Hai Hlf Hrk. open_di HDI. open_hregs HRG.
  destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [Hz|Hnz].
  - rewrite Hz in P14.
    destruct (Z.eq_dec flush 4) as [Ef|Ef4].
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 34%nat); (12, ELit 0); (14, ELit 0)] 12%nat
        [true; true; true] NoReads NoBounds (@nil Z).
      ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
    + pose proof (Hrk Hz Ef4) as Hr.
      rewrite <- zw_mod in P15.
      pose proof (Z.mod_pos_bound lf (2 ^ 64) ltac:(lia)) as Hlb.
      run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 34%nat); (12, ELit 0); (14, ELit 0);
               (15, EVar 36%nat)] 24%nat
        [true; true; false; true] NoReads [(36%nat, 2 ^ 64)] [lf mod 2 ^ 64].
      1: rewrite (rank_code_lfp _ Hlf), (rank_code_fp _ Hfl); exact Hr.
      ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 34%nat); (12, ELit 0); (14, EVar 36%nat)] 12%nat
      [true; false] NoReads [(36%nat, 2 ^ 31)] [cs_avail_in (ds_strm X)].
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* the RANK test's Z_BUF_ERROR: strm->msg = z_errmsg[7], return -5      *)
(* ------------------------------------------------------------------ *)

(* the GOT slot deflate loads z_errmsg's address from, and z_errmsg[2 - Z_BUF_ERROR] ("buffer error") *)
Lemma got_errmsg_cell : forall m, rom_clear m AddrP.img_lo AddrP.a___init_ssp_1 -> cell DPImg.psegs m (0 + AddrP.a_deflate_2) 8 AddrP.d_z_errmsg.
Proof.
  intros m HR. unfold cell.
  rewrite (rdn_ext DPImg.psegs 8 m (fun _ => None) (zw (0 + AddrP.a_deflate_2))); [| rewrite u_zw_small by lia; lia |].
  - etransitivity; [vm_compute; reflexivity|]. f_equal. apply bytes_eq_of_unsigned'. vm_compute. reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. apply HR. lia.
Qed.

Lemma errmsg7_cell : forall m, rom_clear m AddrP.img_lo AddrP.a___init_ssp_1 -> cell DPImg.psegs m (0 + (AddrP.d_z_errmsg + 56)) 8 AddrP.d_lit_zerr_buffer_error.
Proof.
  intros m HR. unfold cell.
  rewrite (rdn_ext DPImg.psegs 8 m (fun _ => None) (zw (0 + (AddrP.d_z_errmsg + 56)))); [| rewrite u_zw_small by lia; lia |].
  - etransitivity; [vm_compute; reflexivity|]. f_equal. apply bytes_eq_of_unsigned'. vm_compute. reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. apply HR. lia.
Qed.

Lemma zsl_upd_msg : forall mem' strm' p' S' st v,
  zsl_scalars DPImg.psegs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars DPImg.psegs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof.
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field DPImg.psegs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_io : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msg : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_io (ds_strm X) v) as (E1 & E2 & E3).
  apply (DeflKit6p.DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msg m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

(* +0xec with pending = 0, no input, flush <> FINISH and RANK(flush) <= RANK(old flush): ERR_RETURN(strm, Z_BUF_ERROR),
   straight to the epilogue (+0xda4) *)
Lemma rerr_blk : forall regs m1 m X lf,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS regs -> getr regs 12 = zw 0 -> getr regs 14 = zw 0 -> getr regs 15 = zw lf -> getr regs 11 = zw flush ->
  getr regs 10 = zw strm ->
  flush <> 4 -> - 2 ^ 30 <= lf < 2 ^ 30 -> RANK flush <= RANK lf ->
  rom_clear m AddrP.img_lo AddrP.a___init_ssp_1 -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrP.d_lit_zerr_buffer_error ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe4)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xda4)) : word) M s6p_rom)
    /\ DI m1 M (set_strm X (cset_msg (ds_strm X) (MSG_ERR Z_BUF_ERROR)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_E8.FXG.Walk.HREGS R /\ getr R 12 = zw Z_BUF_ERROR /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [11; 12; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X lf HDI HRG P12 P14 P15 P11 P10 Hf4 Hlf Hrk HR0 HMSG. open_di HDI. open_hregs HRG.
  pose proof (got_errmsg_cell m HR0) as CG. pose proof (errmsg7_cell m HR0) as CE.
  (* the symex reads at a literal address: fold the table sum *)
  let a' := eval vm_compute in (AddrP.d_z_errmsg + 56) in
  change (cell DPImg.psegs m (0 + a') 8 AddrP.d_lit_zerr_buffer_error) in CE.
  rewrite <- zw_mod in P15.
  pose proof (Z.mod_pos_bound lf (2 ^ 64) ltac:(lia)) as Hlb.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0);
           (14, ELit 0); (15, EVar 36%nat)] 32%nat
    [true; true; false; false] [RVal (ELit AddrP.d_z_errmsg); RVal (ELit AddrP.d_lit_zerr_buffer_error)]
    [(36%nat, 2 ^ 64)] [lf mod 2 ^ 64].
  1: rewrite (rank_code_lfp _ Hlf), (rank_code_fp _ Hfl); lia.
  lazymatch type of Hms with
  | msteps _ _ (mkst _ _ (wbytes ?M0 (zw ?a) _) _) =>
      pose proof (DI_st_msg m1 M0 X (MSG_ERR Z_BUF_ERROR) a HDI ltac:(lia)) as HD1
  end.
  rewrite HMSG in HD1.
  ex2. split; [exact Hms|]. split; [exact HD1|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

End Walk.
End FXG.
