(*                      (P deflate() dispatch,          ): the plain-image twin of                   deflate+0xd34 ..
   +0xda4 picks the block function the way run_compress_func does:
     level = 0      -> jal deflate_stored, returns to +0xd64, then j +0xda4;
     strategy = 3   -> jal deflate_rle,    returns to +0xd84, then j +0xda4;
     strategy = 2   -> jal deflate_huff,   returns to +0xd58, then j +0xda4;
     otherwise      -> jalr configuration_table[level].func (fast at 1-3, slow at 4-9), returns to +0xda4.
   The plain build has no bounds check before the table call (the UBSan build's +0x1250 trap), and the table call
   keeps a1 = flush from s4. Here: the four call blocks, the three hops, the generic callee step call_lzp (any
   lz_contract6p whose frame fits deflate's callee area: Defl6_5p.call_slow made generic) and call_stratp. The section
   preamble (variables and walk tactics) is        's D6P/Defl6_5p's (                   ). NEW. *)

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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* The dispatch's stops: the entry, the three hop sources, the join, the five block functions, and the status-42
   header block's stops (its entry, flush_pending, the return). *)
Definition dfCs : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrP.f_deflate + 0xcd4)); (addr! (AddrP.f_deflate + 0xcf8)); (addr! (AddrP.f_deflate + 0xd04));
       (addr! (AddrP.f_deflate + 0xd24)); (addr! (AddrP.f_deflate + 0xd44));
       AddrP.f_deflate_stored; AddrP.f_deflate_huff; AddrP.f_deflate_rle; AddrP.f_deflate_fast; AddrP.f_deflate_slow;
       (addr! (AddrP.f_deflate + 0x1cc)); (addr! (AddrP.f_deflate + 0x320)); AddrP.f_flush_pending] [].

(* configuration_table[L].func: the binary's table (deflate.c), levels 0..9. *)
Definition cfg6p_fn (L : Z) : Z :=
  if L =? 0 then AddrP.f_deflate_stored else if L <=? 3 then AddrP.f_deflate_fast else AddrP.f_deflate_slow.

Lemma cfg6p_fn_cell : forall m L a v, 0 <= L <= 9 -> a = AddrP.d_configuration_table + 16 * L + 8 -> v = cfg6p_fn L ->
  rom_clear m AddrP.img_lo AddrP.a___init_ssp_1 -> cell DPImg.psegs m (0 + a) 8 v.
Proof using .
  intros m L a v HL -> -> HR. unfold cell.
  rewrite (rdn_ext DPImg.psegs 8 m (fun _ => None) (zw (0 + (AddrP.d_configuration_table + 16 * L + 8)))); [| rewrite u_zw_small by lia; lia |].
  - assert (L = 0 \/ L = 1 \/ L = 2 \/ L = 3 \/ L = 4 \/ L = 5 \/ L = 6 \/ L = 7 \/ L = 8 \/ L = 9) as HL' by lia.
    destruct HL' as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]];
      (etransitivity; [vm_compute; reflexivity|]); f_equal; apply bytes_eq_of_unsigned'; vm_compute; reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. apply HR. lia.
Qed.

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
    symex DPImg.psegs dfCs fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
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

(* [comment removed for export] *)

(* ===== the four call blocks, from +0xd34 ===== *)

Lemma call_blk_stored : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS regs -> getr regs 11 = zw flush -> ds_level X = 0 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcd4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_deflate_stored) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xd04)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P11 Hlv. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_level C196. rewrite Hlv in C196.
  run_gen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HPINS ++ [(11, EVar 34%nat)]) 8%nat [true] [RVal (ELit 0)] NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma call_blk_huff : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS regs -> getr regs 11 = zw flush -> 0 < ds_level X < 2 ^ 31 -> ds_strategy X = 2 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcd4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_deflate_huff) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xcf8)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P11 Hlv Hstr. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_level C196. sc_cell Hsc ds6p_strategy C200. rewrite Hstr in C200.
  pose proof (sx32_u64_nz (ds_level X) ltac:(lia)) as Hsx.
  run_gen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HPINS ++ [(11, EVar 34%nat)]) 12%nat [false; false; false] [RVal (EVar 36); RVal (ELit 2)] [(36%nat, 2 ^ 31)] [ds_level X].
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma call_blk_rle : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS regs -> getr regs 11 = zw flush -> 0 < ds_level X < 2 ^ 31 -> ds_strategy X = 3 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcd4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_deflate_rle) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xd24)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P11 Hlv Hstr. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_level C196. sc_cell Hsc ds6p_strategy C200. rewrite Hstr in C200.
  pose proof (sx32_u64_nz (ds_level X) ltac:(lia)) as Hsx.
  run_gen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HPINS ++ [(11, EVar 34%nat)]) 12%nat [false; true] [RVal (EVar 36); RVal (ELit 3)] [(36%nat, 2 ^ 31)] [ds_level X].
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* The table arm: one symex run per level 1..9 (the table read needs a literal address). a1 keeps flush from s4. *)
Local Ltac cfg_case HRc X L :=
  let a := eval vm_compute in (AddrP.d_configuration_table + 16 * L + 8) in
  let v := eval vm_compute in (cfg6p_fn L) in
  let CF := fresh "CF" in
  pose proof (cfg6p_fn_cell _ L a v ltac:(lia) ltac:(reflexivity) ltac:(reflexivity) HRc) as CF;
  run_gen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HPINS ++ [(11, EVar 34%nat)]) 16%nat [false; false; true] [RVal (ELit L); RVal (EVar 36); RVal (ELit v)]
    [(36%nat, 2 ^ 31)] [ds_strategy X].

Lemma call_blk_cfg : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS regs -> getr regs 11 = zw flush -> 1 <= ds_level X <= 9 ->
  0 <= ds_strategy X < 2 ^ 31 -> ds_strategy X <> 2 -> ds_strategy X <> 3 ->
  rom_clear m1 AddrP.img_lo AddrP.a___init_ssp_1 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcd4)) : word) m s6p_rom) (mkst R (zw (cfg6p_fn (ds_level X))) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xd44)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P11 Hlv Hsb Hn2 Hn3 HR1. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_level C196. sc_cell Hsc ds6p_strategy C200.
  pose proof (img_DI _ _ _ _ _ _ _ _ _ HF m1 m X _ _ HDI HR1 ltac:(lia) ltac:(lia)) as HRc.
  assert (ds_level X = 1 \/ ds_level X = 2 \/ ds_level X = 3 \/ ds_level X = 4 \/ ds_level X = 5 \/ ds_level X = 6 \/
          ds_level X = 7 \/ ds_level X = 8 \/ ds_level X = 9) as HL' by lia.
  destruct HL' as [E | [E | [E | [E | [E | [E | [E | [E | E]]]]]]]]; rewrite E in C196 |- *; unfold cfg6p_fn; cbn [Z.eqb Z.leb Z.compare Pos.compare Pos.compare_cont];
    symex_pc_lit;
    [ cfg_case HRc X 1 | cfg_case HRc X 2 | cfg_case HRc X 3 | cfg_case HRc X 4 | cfg_case HRc X 5 | cfg_case HRc X 6
    | cfg_case HRc X 7 | cfg_case HRc X 8 | cfg_case HRc X 9 ];
    (ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr).
Qed.

(* ===== the hops back to the join +0xda4 ===== *)

Local Ltac hop_tac :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfCs 1%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) NoBounds NoRegions (@nil Z) NoVals F0 F0'
          (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R; split; [exact H|] end;
  lazymatch goal with H : forall r : reg, reg_in r _ = false -> getr _ r = getr _ r |- _ => fr_weak H end.

Lemma hop_d58 : forall regs m,
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcf8)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xd44)) : word) m s6p_rom)
    /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using . intros regs m. hop_tac. Qed.

Lemma hop_d64 : forall regs m,
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd04)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xd44)) : word) m s6p_rom)
    /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using . intros regs m. hop_tac. Qed.

Lemma hop_d84 : forall regs m,
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd24)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xd44)) : word) m s6p_rom)
    /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using . intros regs m. hop_tac. Qed.

(* ===== the callee step: any lz contract whose frame fits deflate's callee area (Defl6_5p.call_slow, generic) ===== *)

(* Defl6_5p's two frame-shrink lemmas (restated: this file does not import Defl6_5p). *)
Lemma apart_from_shrink : forall a n a' n' l,
  apart_from (a, n) l -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> apart_from (a', n') l.
Proof.
  intros a n a' n' l. induction l as [|[b k] l IH]; intros H H1 H2 H3; [exact I|].
  destruct H as [A B]. split; [| exact (IH B H1 H2 H3)]. unfold apart in *. cbn [fst snd] in *. lia.
Qed.

Lemma apart_all_shrink0 : forall a n a' n' l,
  apart_all ((a, n) :: l) -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> apart_all ((a', n') :: l).
Proof. intros a n a' n' l [A B] H1 H2 H3. split; [exact (apart_from_shrink a n a' n' l A H1 H2 H3) | exact B]. Qed.

Lemma call_lzp : forall (entry K : Z) (f : deflate_state -> Z -> deflate_state * block_state) (SAFE : deflate_state -> Z -> Prop) (ra' : word),
  lz_contract6p ROM entry K f SAFE -> 0 <= K <= DEFL_K6p - DEFL_FR6p -> ret_ok ra' ->
  forall regs m1 m X,
  DI m1 m X -> SAFE X flush ->
  getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw SP -> getr regs 1 = ra' ->
  exists R m',
    msteps DPImg.psegs (mkst regs (zw entry) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ DI m1 m' (fst (f X flush))
    /\ getr R 10 = zw (bs_code (snd (f X flush))) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r).
Proof using HL.
  intros entry K f SAFE ra' LZ HK Hra regs m1 m X HDI HSAFE P10 P11 P2 P1. unfold DEFL_K6p, DEFL_FR6p in HK.
  pose proof HDI as (HB & HR & HS3). pose proof HS3 as (Ews & Ehs & Elbs).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6p in Hsp.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl. unfold DEFL_K6p in MF.
  assert (HL' : ZRH6p K m S SP p zp X).
  { constructor.
    - lia.
    - unfold zr_regions. rewrite Ews, Ehs, Elbs, Eout, Ein.
      pose proof (zrh_rng _ _ _ _ _ _ _ HL) as HRG0. unfold zr_regions, DEFL_K6p in HRG0.
      apply Forall_cons_iff in HRG0 as [_ HRG0]. constructor; [cbn [fst snd]; lia | exact HRG0].
    - rewrite Ein. exact (zrh_in _ _ _ _ _ _ _ HL).
    - exact (zrh_W _ _ _ _ _ _ _ HL).
    - exact (zrh_HD _ _ _ _ _ _ _ HL).
    - exact (zrh_PV _ _ _ _ _ _ _ HL).
    - unfold ZRF. rewrite Ews, Ehs, Elbs, Eout.
      pose proof (zrh_map _ _ _ _ _ _ _ HL) as HM0. unfold ZRF, DEFL_K6p in HM0. apply Forall_cons_iff in HM0 as [_ HM0].
      constructor; [cbn [fst snd]; intros x Hx; apply MF; lia|].
      eapply Forall_impl; [| exact HM0]. intros [b k] Hb x Hx. apply HGR. exact (Hb x Hx).
    - unfold zr_regions. rewrite Ews, Ehs, Elbs, Eout, Ein.
      pose proof (zrh_apart _ _ _ _ _ _ _ HL) as HA0. unfold zr_regions, DEFL_K6p in HA0.
      apply (apart_all_shrink0 (sp - 416) 416); [exact HA0 | lia | lia | lia].
    - exact HRC.
    - intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
      unfold ZRF, DEFL_K6p in *. rewrite Ews, Ehs, Elbs, Eout in Hx. cbn [in_franges] in Hx |- *. lia.
    - exact (zrh_O _ _ _ _ _ _ _ HL). }
  assert (HZ : ZR6p m S p zp X).
  { unfold ZR6p, ds6p_windowA, ds6p_prevA, ds6p_headA, ds6p_arrays, ds6p_pendA. rewrite Epbl.
    repeat (split; [assumption|]). exact Zo. }
  destruct (LZ m S p zp X flush ra' SP regs HL' Hra HZ HRD HSAFE Hfl P10 P11 P2 P1)
    as (R & m' & Hms & HZ' & A10 & A2 & Hfr & Hag & Hrod & Hrom & Hgr & Hk).
  exists R, m'. split; [exact Hms|]. split; [| split; [exact A10 | split; [exact A2 | exact Hfr]]].
  set (X' := fst (f X flush)) in *.
  destruct Hk as (Kws & Khs & Klbs & Kwl & Kpl & Khl & Kbl & Kin & Kout & Kao & Kol).
  rewrite Ews in Kws, Kwl, Kpl. rewrite Ehs in Khs, Khl. rewrite Elbs in Klbs, Kbl. rewrite Ein in Kin. rewrite Eout in Kout.
  destruct HZ' as (Zsc & Zar & Ztl & ZwA & ZpA & ZhA & ZbA & Zzs & Zzi & Zzo).
  assert (HFG : forall x, in_franges (ZRFo K S SP p zp X (Z.of_nat (length (cs_out_rev (ds_strm X'))))) x ->
                          in_franges (DeflKit6p.GDo S p zp ds sp DEFL_K6p DEFL_FR6p (ds_strm X')) x).
  { intros x Hx. unfold DeflKit6p.GDo. unfold ZRFo, DEFL_K6p, DEFL_FR6p, ds6p_SIZE, zsl_SIZE in Hx |- *. rewrite Ews, Ehs, Elbs in Hx.
    cbn [in_franges] in Hx |- *. lia. }
  assert (HFF : forall x, in_franges (ZRFo K S SP p zp X (Z.of_nat (length (cs_out_rev (ds_strm X'))))) x ->
                          in_franges (DeflKit6p.Fd S p zp ds sp DEFL_K6p) x).
  { intros x Hx. apply (GD_Fd _ _ _ _ _ _ _ _ _ _ _ HH). apply (GDo_GD _ _ _ _ _ _ _ (ds_strm X')); [exact (HFG x Hx) | lia]. }
  split; [| split; [| exact (conj Kws (conj Khs Klbs))]].
  - unfold BR. unfold ds6p_pendA in ZbA. rewrite Kbl in ZbA.
    split; [exact Zsc|]. split; [exact Zar|]. split; [exact Ztl|]. split; [exact ZbA|]. split; [exact Kbl|].
    split; [eapply agree_out_trans; [exact HagF | eapply agree_out_weaken; [exact Hag | exact HFF]]|].
    split; [intros x Hx; apply Hgr; exact (MS x Hx)|]. split; [intros x Hx; apply Hgr; exact (MP x Hx)|].
    intros x Hx. apply Hgr. exact (HGR0 x Hx).
  - unfold DeflKit6p.RZ. unfold ds6p_windowA, ds6p_prevA, ds6p_headA in *.
    split; [exact ZwA|]. split; [exact ZpA|]. split; [exact ZhA|]. split; [exact Zzs|]. split; [exact Zzi|]. split; [exact Zzo|].
    split.
    + unfold DeflKit6p.RZmisc. split; [exact Hrod|]. split; [exact Hrom|].
      split; [eapply agree_out_trans; [eapply agree_out_weaken; [exact HAG | intros x Hx; eapply GDo_mono; [exact Hx | lia]]
                                    | eapply agree_out_weaken; [exact Hag | exact HFG]]|].
      split; [unfold DEFL_K6p; intros x Hx; apply Hgr; apply MF; exact Hx|].
      intros x Hx. apply Hgr. exact (HGR x Hx).
    + unfold DeflKit6p.CST. rewrite Kin. repeat (split; [first [assumption | reflexivity | lia]|]). lia.
Qed.

(* ===== the five block functions as deflate's callees ===== *)

(* A block function's lz contract at some frame that fits deflate's callee area. *)
Definition lz_arm6p (RM : (word -> option byte) -> Prop) (entry : Z) (f : deflate_state -> Z -> deflate_state * block_state)
           (SAFE : deflate_state -> Z -> Prop) : Prop :=
  exists K, 0 <= K <= DEFL_K6p - DEFL_FR6p /\ lz_contract6p RM entry K f SAFE.

Lemma lz_arm6p_slow : forall RM SAFE, deflate_slow_run6p RM SAFE -> lz_arm6p RM AddrP.f_deflate_slow deflate_slow SAFE.
Proof using . intros RM SAFE H. exists DSLOW_FRAME6. split; [unfold DSLOW_FRAME6, DEFL_K6p, DEFL_FR6p; lia | exact H]. Qed.

(* The callee step, its hop to +0xda4, and the frame from the call block's start. *)
Local Ltac lz_hop LZC hop Hms1 Hfr1 HRG regs0 :=
  let R := fresh "R" in let m' := fresh "m'" in let Hms := fresh "Hms" in let HDI' := fresh "HDI'" in
  let A10 := fresh "A10" in let A2 := fresh "A2" in let Hfr := fresh "Hfr" in
  let R' := fresh "R'" in let Hms' := fresh "Hms'" in let Hfr' := fresh "Hfr'" in let Hall := fresh "Hall" in
  destruct LZC as (R & m' & Hms & HDI' & A10 & A2 & Hfr);
  symex_pc_lit_in Hms;
  destruct (hop R m') as (R' & Hms' & Hfr');
  assert (Hall : forall r : reg, reg_in r LZ_CLOB = false -> getr R' r = getr regs0 r)
    by (let r := fresh "r" in let Hr := fresh "Hr" in
        intros r Hr; rewrite Hfr' by reflexivity; rewrite (Hfr r Hr); apply Hfr1; eapply reg_in_sub; [| exact Hr]; reflexivity);
  exists R', m'; split; [exact (msteps_trans _ _ _ _ Hms1 (msteps_trans _ _ _ _ Hms Hms'))|];
  split; [exact HDI'|];
  split; [rewrite Hfr' by reflexivity; exact A10|];
  split; [apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hall); reflexivity | exact Hall].

(* deflate+0xd34 .. +0xda4 for whichever block function the model's run_compress_func picks. *)
Lemma call_stratp : forall STS FAS SLS HUS RLS regs m1 m X,
  lz_arm6p ROM AddrP.f_deflate_stored deflate_stored STS ->
  lz_arm6p ROM AddrP.f_deflate_fast deflate_fast FAS ->
  lz_arm6p ROM AddrP.f_deflate_slow deflate_slow SLS ->
  lz_arm6p ROM AddrP.f_deflate_huff deflate_huff HUS ->
  lz_arm6p ROM AddrP.f_deflate_rle deflate_rle RLS ->
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS regs -> getr regs 11 = zw flush ->
  0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> strat_safe STS FAS SLS HUS RLS X flush ->
  rom_clear m1 AddrP.img_lo AddrP.a___init_ssp_1 ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xcd4)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xd44)) : word) m' s6p_rom)
    /\ DI m1 m' (fst (run_compress_func X flush))
    /\ getr R 10 = zw (bs_code (snd (run_compress_func X flush)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r).
Proof using HL HP.
  intros STS FAS SLS HUS RLS regs m1 m X AST AFA ASL AHU ARL HDI HRG P11 Hlv Hsg HCS HR1.
  unfold strat_safe, Z_HUFFMAN_ONLY, Z_RLE in HCS. unfold run_compress_func, Z_HUFFMAN_ONLY, Z_RLE.
  revert HCS. destruct (Z.eqb_spec (ds_level X) 0) as [L0|L0]; cbv iota; intros HCS.
  - destruct (call_blk_stored regs m1 m X HDI HRG P11 L0) as (R1 & Hms1 & HRG1 & A10 & A11 & A2 & A1 & Hfr1).
    destruct AST as (K & HK & HC).
    lz_hop (call_lzp _ K _ _ ((waddr! (AddrP.f_deflate + 0xd04)) : word) HC HK ltac:(apply ret_ok_even; reflexivity)
              R1 m1 m X HDI HCS A10 A11 A2 A1) hop_d64 Hms1 Hfr1 HRG regs.
  - revert HCS. destruct (Z.eqb_spec (ds_strategy X) 2) as [S2|S2]; cbv iota; intros HCS.
    + destruct (call_blk_huff regs m1 m X HDI HRG P11 ltac:(lia) S2) as (R1 & Hms1 & HRG1 & A10 & A11 & A2 & A1 & Hfr1).
      destruct AHU as (K & HK & HC).
      lz_hop (call_lzp _ K _ _ ((waddr! (AddrP.f_deflate + 0xcf8)) : word) HC HK ltac:(apply ret_ok_even; reflexivity)
                R1 m1 m X HDI HCS A10 A11 A2 A1) hop_d58 Hms1 Hfr1 HRG regs.
    + revert HCS. destruct (Z.eqb_spec (ds_strategy X) 3) as [S3|S3]; cbv iota; intros HCS.
      * destruct (call_blk_rle regs m1 m X HDI HRG P11 ltac:(lia) S3) as (R1 & Hms1 & HRG1 & A10 & A11 & A2 & A1 & Hfr1).
        destruct ARL as (K & HK & HC).
        lz_hop (call_lzp _ K _ _ ((waddr! (AddrP.f_deflate + 0xd24)) : word) HC HK ltac:(apply ret_ok_even; reflexivity)
                  R1 m1 m X HDI HCS A10 A11 A2 A1) hop_d84 Hms1 Hfr1 HRG regs.
      * destruct (call_blk_cfg regs m1 m X HDI HRG P11 ltac:(lia) ltac:(lia) S2 S3 HR1) as (R1 & Hms1 & HRG1 & A10 & A11 & A2 & A1 & Hfr1).
        assert (Hall : forall (R2 : bvmap 5 word), (forall r : reg, reg_in r LZ_CLOB = false -> getr R2 r = getr R1 r) ->
                       forall r : reg, reg_in r LZ_CLOB = false -> getr R2 r = getr regs r).
        { intros R2 Hfr2 r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity. }
        unfold cfg6p_fn in Hms1. rewrite (proj2 (Z.eqb_neq _ _) L0) in Hms1. cbv iota in Hms1.
        revert HCS Hms1. destruct (Z.leb_spec (ds_level X) 3) as [L3|L3]; cbv iota; intros HCS Hms1.
        -- destruct AFA as (K & HK & HC).
           destruct (call_lzp _ K _ _ ((waddr! (AddrP.f_deflate + 0xd44)) : word) HC HK ltac:(apply ret_ok_even; reflexivity)
                       R1 m1 m X HDI HCS A10 A11 A2 A1) as (R2 & m2 & Hms2 & HDI2 & B10 & B2 & Hfr2).
           exists R2, m2. split; [exact (msteps_trans _ _ _ _ Hms1 Hms2)|]. split; [exact HDI2|]. split; [exact B10|].
           split; [apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG (Hall R2 Hfr2)); reflexivity | exact (Hall R2 Hfr2)].
        -- destruct ASL as (K & HK & HC).
           destruct (call_lzp _ K _ _ ((waddr! (AddrP.f_deflate + 0xd44)) : word) HC HK ltac:(apply ret_ok_even; reflexivity)
                       R1 m1 m X HDI HCS A10 A11 A2 A1) as (R2 & m2 & Hms2 & HDI2 & B10 & B2 & Hfr2).
           exists R2, m2. split; [exact (msteps_trans _ _ _ _ Hms1 Hms2)|]. split; [exact HDI2|]. split; [exact B10|].
           split; [apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG (Hall R2 Hfr2)); reflexivity | exact (Hall R2 Hfr2)].
Qed.

(* ===== the zlib header at status 42 for any level / strategy (Defl6_3p.hdr_blk is the level 6 / strategy 0 case) =====
   The plain build inlines putShortMSB: the two header bytes are stored at +0x1dc .. +0x2f0, then adler := adler32(0,
   NULL, 0) (a real call), status := 113, and flush_pending. The level flags: strategy > 1 or level < 2 -> 0 (+0x208);
   else +0x674: level < 6 -> 64, level = 6 -> 128, else 192. *)

Definition hdr_st_g (X : deflate_state) : deflate_state :=
  set_status (set_strm
    (set_pending_buf (set_pending (set_pending_buf (set_pending X 1) (arr_set (ds_pending_buf X) 0 (wrap8 120))) 2)
                     (arr_set (arr_set (ds_pending_buf X) 0 (wrap8 120)) 1 (wrap8 (zhdr X))))
    (cset_adler (ds_strm X) 1)) 113.

Local Ltac zhdr_case Hwb Hss :=
  rewrite (zhdr15_val _ Hwb Hss);
  repeat match goal with
         | |- context [?a <=? ?b] => destruct (Z.leb_spec a b)
         | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
         | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
         end;
  cbn [orb]; first [reflexivity | lia].

Lemma hdr_blk_g : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw 0 ->
  ds_pending X = 0 -> ds_w_bits X = 15 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_level X <= 9 -> ds_strstart X = 0 -> 2 <= PBL ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x1cc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (hdr_st_g X)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6p_calls.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0x320)) : word) /\ getr R 18 = zw strm
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P10 P12 Hp0 Hwb Hstr Hlv Hss Hpbl. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_w_bits C84. rewrite Hwb in C84. sc_cell Hsc ds6p_strategy C200.
  sc_cell Hsc ds6p_level C196. sc_cell Hsc ds6p_strstart C172. rewrite Hss in C172.
  sc_cell Hsc ds6p_pending_buf C16.
  apartF 1%nat 5%nat A15. apartF 1%nat 6%nat A16.
  destruct (Z.leb_spec 2 (ds_strategy X)) as [S2|S2].
  - (* strategy >= 2: level flags 0, the level is not read *)
    assert (Ez : zhdr X = 30721) by (zhdr_case Hwb Hss).
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
      [true; true; true; true] [RVal (ELit 15); RVal (EVar 37); RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPending; KPb 0 120; KPending; KPb 1 30721; KAdler; KStatus].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_g;
            rewrite Ez; st_close idtac|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - destruct (Z.ltb_spec (ds_level X) 2) as [L2|L2].
    + assert (Ez : zhdr X = 30721) by (zhdr_case Hwb Hss).
      run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
        [false; false; true; true; true] [RVal (ELit 15); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
      clear_aparts.
      di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
        [KPending; KPb 0 120; KPending; KPb 1 30721; KAdler; KStatus].
      ex2. split; [exact Hms|].
      split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_g;
              rewrite Ez; st_close idtac|].
      split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
    + destruct (Z.ltb_spec (ds_level X) 6) as [L6|L6].
      * assert (Ez : zhdr X = 30814) by (zhdr_case Hwb Hss).
        run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
          [false; true; false; true; true; true] [RVal (ELit 15); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
        clear_aparts.
        di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
          [KPending; KPb 0 120; KPending; KPb 1 30814; KAdler; KStatus].
        ex2. split; [exact Hms|].
        split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_g;
                rewrite Ez; st_close idtac|].
        split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
      * destruct (Z.eqb_spec (ds_level X) 6) as [E6|E6].
        -- assert (Ez : zhdr X = 30876) by (zhdr_case Hwb Hss).
           run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
             [false; true; true; true; true; true; true] [RVal (ELit 15); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
           clear_aparts.
           di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
             [KPending; KPb 0 120; KPending; KPb 1 30876; KAdler; KStatus].
           ex2. split; [exact Hms|].
           split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_g;
                   rewrite Ez; st_close idtac|].
           split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
        -- assert (Ez : zhdr X = 30938) by (zhdr_case Hwb Hss).
           run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (12, ELit 0)] 120%nat
             [false; true; true; false; true; true; true] [RVal (ELit 15); RVal (EVar 37); RVal (EVar 38); RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [PB; ds_strategy X; ds_level X].
           clear_aparts.
           di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
             [KPending; KPb 0 120; KPending; KPb 1 30938; KAdler; KStatus].
           ex2. split; [exact Hms|].
           split; [lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold hdr_st_g;
                   rewrite Ez; st_close idtac|].
           split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* The block's state is the model's header stage (Defl6g_M.hdr_stg = zl_s3 X (zhdr X)) at 15 window bits and no
   dictionary: zhdr's high byte is 0x78. *)
Lemma hdr_stg_eqp : forall X, ds_pending X = 0 -> ds_w_bits X = 15 -> ds_strstart X = 0 -> hdr_st_g X = hdr_stg X.
Proof using .
  intros X Hp Hw Hs. unfold hdr_st_g, hdr_stg, zl_s3, zl_s2, zl_s1. rewrite (zhdr15_hi X Hw Hs), Hs. cbn [Z.eqb negb].
  unfold put_byte, adler32_init, BUSY_STATE. cbv zeta. dsred. rewrite Hp.
  remember (zhdr X) as h eqn:Eh. clear Eh. destruct X. reflexivity.
Qed.

End Walk.
End FXG.
