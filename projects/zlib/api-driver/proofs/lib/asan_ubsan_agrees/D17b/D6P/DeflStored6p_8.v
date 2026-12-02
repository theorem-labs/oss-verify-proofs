(*         (Part D, the plain twins,           ): deflate_stored on the dsl PLAIN image (D6P), the model's
   deflate_stored_fin after high_water: +0x608 -> {return 0, +0x69c -> _tr_stored_block(s, window + block_start, len,
   last) -> +0x6e0 (block_start += len) -> the INLINED flush_pending (_tr_flush_bits, +0x6fc, memcpy, +0x728) -> +0x770
   (return last ? 2 : 0)}, as D6U/DeflStored6u_7. have = MIN(pending_buf_size - (bi_valid + 42) / 8, 65535), min_block
   = MIN(have, w_size), left = strstart - block_start. The cfg [dsCp8] adds three stops (+0x638, +0x650: the two
   min_block joins; +0x65c: the no-block tests). From +0x69c s1 holds last; the inlined flush_pending's copy uses s0 for
   its length, so from +0x6fc on only [HREGSF] (sp, s8, s9) holds (the epilogue restores s0). Kit from DeflStored6p_1
   (                  ). NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import DeflSlow6_1p DeflSlow6_2p DeflSlow6_3p DeflSlow6_4p DeflSlow6_5p DeflSlow6_5bp DeflSlow6_6p DeflSlow6_7p DeflSlow6_Mp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p TrStored6p TrFlushBits6p
  DeflBlkApi6p DeflKit6p DeflStored6p_1 DeflStoredCall6p DeflStored6p_4.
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
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 160).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DSTORED_FRAME6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation GDo := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GDo S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).

Let HL : ZRH6p DSTORED_FRAME6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* ------------------------------------------------------------------ *)
(* Register and frame invariants (set by the prologue) *)
(* ------------------------------------------------------------------ *)

Local Abbreviation USEDX := (szwrap 32 (cs_avail_in (ds_strm ds))).
Local Abbreviation MINB := (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))).
Local Abbreviation NZF := (if flush =? 0 then 0 else 1).  (* 1.4: SP+32 = (flush <> Z_NO_FLUSH) *)
Local Abbreviation F4 := (if flush =? 4 then 1 else 0).  (* 1.4: SP+48 = (flush == Z_FINISH) *)
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_1.HREGS S sp).
Local Abbreviation HREGS_via3 := (DeflStored6p_1.HREGS_via S sp).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_1.FRM ds flush sp).
Local Abbreviation FRM_keep := (DeflStored6p_1.FRM_keep ROM mem S p zp ds flush ra sp HH).
Hypothesis HMB : 0 <= MINB < 32769.
Lemma NZF_rng : 0 <= NZF < 2.
Proof using HMB. destruct (flush =? 0); lia. Qed.
Lemma F4_rng : 0 <= F4 < 2.
Proof using HMB. destruct (flush =? 4); lia. Qed.

Local Ltac unhide H := unfold hidden in H.
Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6p]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6p]; lia]
  end.

Local Ltac head_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = pb ?t ?i =>
      match goal with H : cells sg m ?P 2 2%nat ?len (arr_get t) |- _ =>
        eapply (pb_read2 sg m P len t i a H); [lia | arr_range_auto | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                          rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | apply even_plus_shl1; [assumption | lia | nf; lia]
            | nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; head_read
            | nf; symex_read_auto
            | nf; rod_read
            | nf; symex_sok_auto
            | nf; symex_store_auto
            | intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia] ].

Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dsVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dsCp fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.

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
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6p_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6p DPImg.psegs _ S 5968 trod_ok6p HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6p DPImg.psegs _ (p_pending_buf p) PBL trod_ok6p HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let UO := fresh "UO" in pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DSTORED_FRAME6p in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DSTORED_FRAME6p, DSTORED_FR6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in
  pose proof HRG as (P8 & P2 & P23 & P24 & P25 & P26);
  pose proof NZF_rng; pose proof F4_rng.

(* the frame cells in m, from FRM on the DI base *)
Local Ltac open_frm HDI HF :=
  let F := fresh "F" in pose proof (FRM_keep _ _ _ _ HDI HF) as F;
  let F8 := fresh "F8" in let F16 := fresh "F16" in let F24 := fresh "F24" in
  let F32 := fresh "F32" in let F40 := fresh "F40" in let F48 := fresh "F48" in
  destruct F as (F8 & F16 & F24 & F32 & F40 & F48).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6p.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

Lemma szw_add_l : forall a b, szwrap 32 (szwrap 32 a + b) = szwrap 32 (a + b).
Proof using HMB. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zplus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zplus_mod. reflexivity. Qed.
Lemma szw_add_r : forall a b, szwrap 32 (a + szwrap 32 b) = szwrap 32 (a + b).
Proof using HMB. intros a b. rewrite (Z.add_comm a), szw_add_l, Z.add_comm. reflexivity. Qed.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite ?szw_add_l, ?szw_add_r; f_equal; f_equal; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.
Local Ltac zs_cell Zs lem C := pose proof (lem DPImg.psegs _ _ _ _ _ Zs) as C.

(* the cfg with three more stops: +0x670 / +0x688 (the two min_block joins), +0x694 (the no-block tests);           
   (          , zlib 1.4): the inlined flush_pending's tower is at +0x744, the last test at +0x78c *)
Definition dsCp8 : cfg :=
  CFG dfFB [] [EVar 1%nat]
      [(addr! (AddrP.f_deflate_stored + 0x644)); (addr! (AddrP.f_deflate_stored + 0x670)); (addr! (AddrP.f_deflate_stored + 0x688));
       (addr! (AddrP.f_deflate_stored + 0x694)); (addr! (AddrP.f_deflate_stored + 0x6c4)); (addr! (AddrP.f_deflate_stored + 0x704));
       (addr! (AddrP.f_deflate_stored + 0x720)); (addr! (AddrP.f_deflate_stored + 0x744)); (addr! (AddrP.f_deflate_stored + 0x78c));
       (addr! (AddrP.f_deflate_stored + 0x7a4));
       AddrP.f__tr_stored_block; AddrP.f__tr_flush_bits; AddrP.f_memcpy] [].

Local Ltac run8_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dsVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dsCp8 fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run8 fuel dirs rds pinsx vbx pvx X := run8_gen HPINS fuel dirs rds pinsx vbx pvx X.

(* from +0x720 on: s0 is the copy length of the inlined flush_pending; sp, s7, s8, s9, s10 stay (1.4: s7 = S + 5928 is
   the base of the bi_used store at +0x798) *)
Definition HPINSF : list (Z * expr) :=
  [(2, EVar 33%nat); (23, EAdd (EVar 32%nat) (ELit 5928)); (24, ELit 65535); (25, ELit 65534); (26, EAdd (EVar 32%nat) (ELit 5928))].
Local Ltac run8F fuel dirs rds pinsx vbx pvx X := run8_gen HPINSF fuel dirs rds pinsx vbx pvx X.

Definition HREGSF (R : bvmap 5 word) : Prop :=
  getr R 2 = zw SP /\ getr R 23 = zw (S + 5928) /\ getr R 24 = zw 65535 /\ getr R 25 = zw 65534 /\ getr R 26 = zw (S + 5928).

Lemma HREGSF_via : forall R R' L,
  HREGSF R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [2; 23; 24; 25; 26]%bv = true ->
  HREGSF R'.
Proof using .
  intros R R' L (A2 & A23 & A24 & A25 & A26) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X2 & X23 & X24 & X25 & X26 & _).
  unfold HREGSF. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

Lemma HREGS_F : forall R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.HREGS R -> HREGSF R.
Proof using . intros R (A8 & A2 & A23 & A24 & A25 & A26). repeat split; assumption. Qed.

Local Ltac open_hregsF HRG :=
  let Q2 := fresh "Q2" in let Q23 := fresh "Q23" in let Q24 := fresh "Q24" in let Q25 := fresh "Q25" in
  let Q26 := fresh "Q26" in pose proof HRG as (Q2 & Q23 & Q24 & Q25 & Q26).
Local Ltac hregsF_fin HR Hfr := unfold HREGSF; repeat (split; [reg1 HR Hfr|]); reg1 HR Hfr.

Ltac di_fwd8_rec M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes _ ?v) =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd8_rec M1 rest;
          lazymatch goal with
          | H1 : DeflKit6p.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | DeflStored6p_4.S4BlockStart => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              end;
              clear H1
          end
      | _ => idtac
      end
  | _ => idtac
  end.
Ltac di_fwd8 M ks := let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd8_rec M ksr.
Local Ltac fwd8 ks := lazymatch goal with H : msteps _ _ (mkst _ _ ?M _) |- _ => di_fwd8 M ks end.

Local Ltac av_side :=
  first [ lazymatch goal with |- szwrap 32 ?a mod _ <> 0 =>
            let E := fresh in intro E; apply (proj1 (szwrap32_u64_zero a ltac:(lia))) in E; lia end
        | lazymatch goal with |- szwrap 32 ?a mod _ = 0 => apply (proj2 (szwrap32_u64_zero a ltac:(lia))); lia end ].

(* flush - 4 (the frame cell, mod 2^64) is 0 exactly when flush is Z_FINISH *)
Lemma f4v_eqb : 0 <= flush <= 5 -> ((flush - 4) mod 2 ^ 64 <? 1) = (flush =? 4).
Proof using HMB.
  intros Hf. assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity.
Qed.

Lemma lxor_eqb : forall a b, 0 <= a -> 0 <= b -> (0 <? Z.lxor a b) = negb (a =? b).
Proof using HMB.
  intros a b Ha Hb. assert (H0 : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; split; intros; lia).
  destruct (Z.eqb_spec a b) as [E|E].
  - subst b. rewrite Z.lxor_nilpotent. reflexivity.
  - apply Z.ltb_lt. destruct (Z.eq_dec (Z.lxor a b) 0) as [Z0|Z0]; [apply (proj1 (Z.lxor_eq_0_iff _ _)) in Z0; lia | lia].
Qed.

Lemma lxor_lt31 : forall a b, 0 <= a < 2 ^ 31 -> 0 <= b < 2 ^ 31 -> 0 <= Z.lxor a b < 2 ^ 31.
Proof using HMB.
  intros a b Ha Hb. split; [apply Z.lxor_nonneg; split; intros; lia|].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [E|E]; [lia|].
  apply Z.log2_lt_pow2; [pose proof (Z.lxor_nonneg a b); lia|].
  eapply Z.le_lt_trans; [apply Z.log2_lxor; lia|].
  apply Z.max_lub_lt; (destruct (Z.eq_dec a 0) as [->|Ha0]; [cbn; lia | apply Z.log2_lt_pow2; lia]) ||
    (destruct (Z.eq_dec b 0) as [->|Hb0]; [cbn; lia | apply Z.log2_lt_pow2; lia]).
Qed.

Local Ltac f_side :=
  first [ lia
        | av_side
        | change (2 ^ 3) with 8; rewrite ?Z.mod_small by lia; lia
        | rewrite ?Z.mod_small by lia; lia
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia ].

(* ------------------------------------------------------------------ *)
(* +0x608: have = MIN(pending_buf_size - (bi_valid + 42) / 8, 65535); w_size < have ? +0x638 : +0x650 *)
(* ------------------------------------------------------------------ *)

Definition m6_hh (X : deflate_state) : Z := Z.shiftr (ds_bi_valid X + 42) 3.
Definition m6_h (X : deflate_state) : Z := MIN (ds_pending_buf_size X - m6_hh X) MAX_STORED.

Definition f1_pc (X : deflate_state) : word :=
  if ws <? m6_h X then ((waddr! (AddrP.f_deflate_stored + 0x670)) : word) else ((waddr! (AddrP.f_deflate_stored + 0x688)) : word).

Lemma f1_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.HREGS regs -> 0 <= ds_bi_valid X <= 64 -> 14 <= ds_pending_buf_size X < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x644)) : word) m s6p_rom) (mkst R (f1_pc X) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.HREGS R /\ getr R 13 = zw (m6_h X) /\ (ws < m6_h X -> getr R 10 = zw ws)
    /\ (forall r : reg, reg_in r [10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG Hbv Hpbs. open_di HDI. open_hregs HRG.
  pose proof (DeflStored6p_1.ds6p_bi_valid _ _ _ _ Hsc) as C5940. pose proof (DeflStored6p_1.ds6p_pbs _ _ _ _ Hsc) as C24.
  pose proof (ds6p_w_size _ _ _ _ Hsc) as C80. pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  assert (Hhh : m6_hh X = (ds_bi_valid X + 42) / 8) by (unfold m6_hh; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (Hhb : 5 <= (ds_bi_valid X + 42) / 8 <= 14) by (split; [apply Z.div_le_lower_bound | apply Z.div_le_upper_bound]; lia).
  unfold f1_pc, m6_h, MIN, MAX_STORED. rewrite Hhh.
  Local Ltac f1_run dirs X :=
    run8 14%nat dirs [RVal (EVar 34); RVal (EVar 35); RVal (EVar 36)] NoPins [(34%nat, 65); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31)]
      [ds_bi_valid X; ds_pending_buf_size X; ws] X.
  Local Ltac f1_fin HRG Hms HR Hfr :=
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|];
                    split; [first [intros Hc; exfalso; lia | intros _; reg1 HR Hfr] | fr_weak Hfr] ]
          | match goal with |- ?g => idtac "FIN-F1" g end; fail ].
  destruct (Z.ltb_spec (ds_pending_buf_size X - (ds_bi_valid X + 42) / 8) 65535) as [T|T].
  - replace (if 65535 <? ds_pending_buf_size X - (ds_bi_valid X + 42) / 8 then 65535 else ds_pending_buf_size X - (ds_bi_valid X + 42) / 8)
      with (ds_pending_buf_size X - (ds_bi_valid X + 42) / 8) by (destruct (Z.ltb_spec 65535 (ds_pending_buf_size X - (ds_bi_valid X + 42) / 8)); lia).
    destruct (Z.ltb_spec ws (ds_pending_buf_size X - (ds_bi_valid X + 42) / 8)) as [T2|T2].
    + f1_run [true; true] X.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f_side | idtac "SIDE-F1A" g; fail] end.
      f1_fin HRG Hms HR Hfr.
    + f1_run [true; false] X.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f_side | idtac "SIDE-F1B" g; fail] end.
      f1_fin HRG Hms HR Hfr.
  - replace (if 65535 <? ds_pending_buf_size X - (ds_bi_valid X + 42) / 8 then 65535 else ds_pending_buf_size X - (ds_bi_valid X + 42) / 8)
      with 65535 by (destruct (Z.ltb_spec 65535 (ds_pending_buf_size X - (ds_bi_valid X + 42) / 8)); lia).
    replace (ws <? 65535) with true by (symmetry; apply Z.ltb_lt; lia).
    f1_run [false; false] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f_side | idtac "SIDE-F1C" g; fail] end.
    f1_fin HRG Hms HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x638 (min_block = w_size in a0) / +0x650 (min_block = have in a3): left = strstart - block_start;
   left < min_block ? +0x65c : +0x69c *)
(* ------------------------------------------------------------------ *)

Definition f2_pc (mb left : Z) : word :=
  if left <? mb then ((waddr! (AddrP.f_deflate_stored + 0x694)) : word) else ((waddr! (AddrP.f_deflate_stored + 0x6c4)) : word).

Lemma f2a_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.HREGS regs -> getr regs 10 = zw ws -> getr regs 11 = zw (ds_strstart X) ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x670)) : word) m s6p_rom)
           (mkst R (f2_pc ws (ds_strstart X - ds_block_start X)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.HREGS R /\ getr R 12 = zw (ds_block_start X) /\ getr R 14 = zw (ds_strstart X - ds_block_start X)
    /\ (forall r : reg, reg_in r [12; 14]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG P10 P11 Hbs Hss. open_di HDI. open_hregs HRG.
  pose proof (ds6p_block_start _ _ _ _ Hsc) as C152. pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  unfold f2_pc. destruct (Z.ltb_spec (ds_strstart X - ds_block_start X) ws) as [T|T].
  - run8 6%nat [true] [RVal (EVar 36)] [(10, EVar 34%nat); (11, EVar 35%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31)]
      [ws; ds_strstart X; ds_block_start X] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f_side | idtac "SIDE-F2A" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-F2A" g end; fail ].
  - run8 6%nat [false] [RVal (EVar 36)] [(10, EVar 34%nat); (11, EVar 35%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31)]
      [ws; ds_strstart X; ds_block_start X] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f_side | idtac "SIDE-F2B" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-F2B" g end; fail ].
Qed.

Lemma f2b_blk : forall regs m1 m X h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.HREGS regs -> getr regs 13 = zw h -> getr regs 11 = zw (ds_strstart X) -> 0 <= h < 2 ^ 31 ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x688)) : word) m s6p_rom)
           (mkst R (f2_pc h (ds_strstart X - ds_block_start X)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.HREGS R /\ getr R 12 = zw (ds_block_start X) /\ getr R 14 = zw (ds_strstart X - ds_block_start X)
    /\ (forall r : reg, reg_in r [12; 14]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X h HDI HRG P13 P11 Hh Hbs Hss. open_di HDI. open_hregs HRG.
  pose proof (ds6p_block_start _ _ _ _ Hsc) as C152.
  unfold f2_pc. destruct (Z.ltb_spec (ds_strstart X - ds_block_start X) h) as [T|T].
  - run8 6%nat [false] [RVal (EVar 36)] [(13, EVar 34%nat); (11, EVar 35%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31)]
      [h; ds_strstart X; ds_block_start X] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f_side | idtac "SIDE-F2C" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-F2C" g end; fail ].
  - run8 6%nat [true] [RVal (EVar 36)] [(13, EVar 34%nat); (11, EVar 35%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31)]
      [h; ds_strstart X; ds_block_start X] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f_side | idtac "SIDE-F2D" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-F2D" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x694 (1.4; flush in a6, from the mid part's end): flush == 0, or (flush != 4 && left == 0), or avail_in != 0:
   return 0 (+0x7a4, through +0x7a0 for the last); else +0x6c4 *)
(* ------------------------------------------------------------------ *)

Definition f3_go (X : deflate_state) (left : Z) : bool :=
  negb (flush =? 0) && ((flush =? 4) || negb (left =? 0)) && (cs_avail_in (ds_strm X) =? 0).
Definition f3_pc (X : deflate_state) (left : Z) : word :=
  if f3_go X left then ((waddr! (AddrP.f_deflate_stored + 0x6c4)) : word) else ((waddr! (AddrP.f_deflate_stored + 0x7a4)) : word).

Local Ltac f3_side :=
  first [ f_side
        | rewrite ?lxor_eqb by lia;
          repeat (rewrite (szwrap_small 32) by lia); rewrite ?lxor_eqb by lia;
          repeat match goal with |- context [?a =? ?b] => destruct (Z.eqb_spec a b) end; cbn; first [lia | discriminate | reflexivity] ].

Lemma f3_blk : forall regs m1 m X ln,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.HREGS regs -> getr regs 11 = zw (ds_strstart X) -> getr regs 12 = zw (ds_block_start X) ->
  getr regs 16 = zw flush ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x694)) : word) m s6p_rom)
           (mkst R (f3_pc X (ds_strstart X - ds_block_start X)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.HREGS R /\ (f3_go X (ds_strstart X - ds_block_start X) = false -> getr R 10 = zw 0)
    /\ (forall r : reg, reg_in r [10; 11; 15]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln HDI HFR HRG P11 P12 P16 Hbs Hss Hai. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in DPImg.psegs _ _ _ _ _ Zs) as C8.
  unfold f3_pc, f3_go.
  (* 1.4 loads: F4 (SP+48), then strm and avail_in; flush is a6 *)
  Local Ltac f3_run fuel dirs rds X :=
    run8 fuel dirs rds [(11, EVar 34%nat); (12, EVar 35%nat); (16, EVar 36%nat)]
      [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 6); (37%nat, 2); (38%nat, 2 ^ 63); (39%nat, 2 ^ 32)]
      [ds_strstart X; ds_block_start X; flush; F4; strm; cs_avail_in (ds_strm X)] X.
  Local Ltac f3_fin HRG Hms HR Hfr :=
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [first [intros Hc; discriminate Hc | intros _; reg1 HR Hfr]|];
                    fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-F3" g end; fail ].
  Local Ltac case_eqb a b :=
    let H := fresh "Hq" in
    destruct (Z.eq_dec a b) as [H|H]; [rewrite (proj2 (Z.eqb_eq a b) H) | rewrite (proj2 (Z.eqb_neq a b) H)].
  case_eqb flush 0; cbn [negb andb].
  - f3_run 6%nat [true] NoReads X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f3_side | idtac "SIDE-F3A" g; fail] end.
    f3_fin HRG Hms HR Hfr.
  - case_eqb flush 4; case_eqb (ds_strstart X - ds_block_start X) 0; cbn [negb orb andb].
    all: try (case_eqb (cs_avail_in (ds_strm X)) 0; cbn [andb]).
    (*             speed (G01): the 7 goals (k6        avail_in = 0 / other, per flush and strstart case) one sentence
       each, last first so the earlier goal numbers stay; the same first [..] in each (6.5 s u in p1 as one `all:`) *)
    7: first
      [ lazymatch goal with Hq : flush <> 4, Hq' : ds_strstart _ - ds_block_start _ = 0 |- _ =>
          f3_run 14%nat [false; true] [RVal (EVar 37)] X end
      | lazymatch goal with Hq : cs_avail_in (ds_strm _) = 0 |- _ =>
          f3_run 20%nat [false; false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] X end
      | f3_run 20%nat [false; false; true] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] X ].
    6: first
      [ lazymatch goal with Hq : flush <> 4, Hq' : ds_strstart _ - ds_block_start _ = 0 |- _ =>
          f3_run 14%nat [false; true] [RVal (EVar 37)] X end
      | lazymatch goal with Hq : cs_avail_in (ds_strm _) = 0 |- _ =>
          f3_run 20%nat [false; false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] X end
      | f3_run 20%nat [false; false; true] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] X ].
    5: first
      [ lazymatch goal with Hq : flush <> 4, Hq' : ds_strstart _ - ds_block_start _ = 0 |- _ =>
          f3_run 14%nat [false; true] [RVal (EVar 37)] X end
      | lazymatch goal with Hq : cs_avail_in (ds_strm _) = 0 |- _ =>
          f3_run 20%nat [false; false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] X end
      | f3_run 20%nat [false; false; true] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] X ].
    4: first
      [ lazymatch goal with Hq : flush <> 4, Hq' : ds_strstart _ - ds_block_start _ = 0 |- _ =>
          f3_run 14%nat [false; true] [RVal (EVar 37)] X end
      | lazymatch goal with Hq : cs_avail_in (ds_strm _) = 0 |- _ =>
          f3_run 20%nat [false; false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] X end
      | f3_run 20%nat [false; false; true] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] X ].
    3: first
      [ lazymatch goal with Hq : flush <> 4, Hq' : ds_strstart _ - ds_block_start _ = 0 |- _ =>
          f3_run 14%nat [false; true] [RVal (EVar 37)] X end
      | lazymatch goal with Hq : cs_avail_in (ds_strm _) = 0 |- _ =>
          f3_run 20%nat [false; false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] X end
      | f3_run 20%nat [false; false; true] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] X ].
    2: first
      [ lazymatch goal with Hq : flush <> 4, Hq' : ds_strstart _ - ds_block_start _ = 0 |- _ =>
          f3_run 14%nat [false; true] [RVal (EVar 37)] X end
      | lazymatch goal with Hq : cs_avail_in (ds_strm _) = 0 |- _ =>
          f3_run 20%nat [false; false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] X end
      | f3_run 20%nat [false; false; true] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] X ].
    1: first
      [ lazymatch goal with Hq : flush <> 4, Hq' : ds_strstart _ - ds_block_start _ = 0 |- _ =>
          f3_run 14%nat [false; true] [RVal (EVar 37)] X end
      | lazymatch goal with Hq : cs_avail_in (ds_strm _) = 0 |- _ =>
          f3_run 20%nat [false; false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] X end
      | f3_run 20%nat [false; false; true] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] X ].
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f3_side | idtac "SIDE-F3B" g; fail] end.
    all: f3_fin HRG Hms HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x6c4 (1.4): len = MIN(left, have) (s3), last = (flush == 4 && avail_in == 0 && len == left) (+0x7e0: !(have <
   left)) in s1, _tr_stored_block(s, window + block_start, len, last) ret +0x704; flush is a6 *)
(* ------------------------------------------------------------------ *)

Local Ltac lastreg HR r :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  repeat (rewrite (szwrap_small 32) by lia);
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  repeat match goal with |- context [?a =? ?b] => destruct (Z.eqb_spec a b) end;
  first [reflexivity | lia | vm_compute; reflexivity].
Local Ltac reg1L HR Hfr := first [ reg1 HR Hfr | lazymatch goal with |- getr _ ?r = _ => lastreg HR r end ].

Definition f4_len (h left : Z) : Z := MIN left h.
Definition f4_last (X : deflate_state) (h left : Z) : Z :=
  if (flush =? 4) && (cs_avail_in (ds_strm X) =? 0) && (f4_len h left =? left) then 1 else 0.

Lemma f4_blk : forall regs m1 m X ln h left,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.HREGS regs -> getr regs 12 = zw (ds_block_start X) -> getr regs 13 = zw h -> getr regs 14 = zw left ->
  getr regs 16 = zw flush ->
  0 <= h < 2 ^ 31 -> 0 <= left < 2 ^ 31 -> 0 <= ds_block_start X -> ds_block_start X + left <= 2 * ws ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x6c4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_stored_block) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.HREGS R /\ getr R 9 = zw (f4_last X h left) /\ getr R 19 = zw (f4_len h left)
    /\ getr R 10 = zw S /\ getr R 11 = zw (W + ds_block_start X) /\ getr R 12 = zw (f4_len h left) /\ getr R 13 = zw (f4_last X h left)
    /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x704)) : word)
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 13; 19]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln h left HDI HFR HRG P12 P13 P14 P16 Hh Hl Hbs Hbl Hai. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in DPImg.psegs _ _ _ _ _ Zs) as C8.
  pose proof (ds6p_window _ _ _ _ Hsc) as C96. pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  unfold f4_last, f4_len, MIN.
  Local Ltac f4_run dirs rds X h left :=
    run8 24%nat dirs rds [(12, EVar 34%nat); (13, EVar 35%nat); (14, EVar 36%nat); (16, EVar 37%nat)]
      [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 6); (38%nat, 2 ^ 63); (39%nat, 2 ^ 32); (40%nat, 2 ^ 63)]
      [ds_block_start X; h; left; flush; strm; cs_avail_in (ds_strm X); W] X.
  Local Ltac f4_fin HRG Hms HR Hfr :=
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1L HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-F4" g end; fail ].
  Local Ltac case_eqb4 a b :=
    let H := fresh "Hq" in
    destruct (Z.eq_dec a b) as [H|H]; [rewrite (proj2 (Z.eqb_eq a b) H) | rewrite (proj2 (Z.eqb_neq a b) H)].
  destruct (Z.ltb_spec left h) as [L|L].
  - (* left < have: len = left, and len == left *)
    replace (if h <? left then h else left) with left by (destruct (Z.ltb_spec h left); lia).
    rewrite Z.eqb_refl, Bool.andb_true_r.
    case_eqb4 flush 4; cbn [andb].
    + case_eqb4 (cs_avail_in (ds_strm X)) 0; cbn [andb].
      * f4_run [true; false; true] [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)] X h left.
        all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f_side | idtac "SIDE-F4A" g; fail] end.
        f4_fin HRG Hms HR Hfr.
      * f4_run [true; false; false] [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)] X h left.
        all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f_side | idtac "SIDE-F4B" g; fail] end.
        f4_fin HRG Hms HR Hfr.
    + f4_run [true; true] [RVal (EVar 40)] X h left.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f_side | idtac "SIDE-F4C" g; fail] end.
      f4_fin HRG Hms HR Hfr.
  - (* have <= left: len = have *)
    replace (if h <? left then h else left) with h by (destruct (Z.ltb_spec h left); lia).
    case_eqb4 flush 4; cbn [andb].
    + case_eqb4 (cs_avail_in (ds_strm X)) 0; cbn [andb].
      * f4_run [false; false; true] [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)] X h left.
        all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f_side | idtac "SIDE-F4D" g; fail] end.
        f4_fin HRG Hms HR Hfr.
      * f4_run [false; false; false] [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)] X h left.
        all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f_side | idtac "SIDE-F4E" g; fail] end.
        f4_fin HRG Hms HR Hfr.
    + f4_run [false; true] [RVal (EVar 40)] X h left.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f_side | idtac "SIDE-F4F" g; fail] end.
      f4_fin HRG Hms HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x704 (_tr_stored_block returned): s4 = strm, s2 = strm->state, block_start += len, _tr_flush_bits(s) ret +0x720 *)
(* ------------------------------------------------------------------ *)

Lemma f5_blk : forall regs m1 m X len,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.HREGS regs -> getr regs 19 = zw len -> 0 <= len < 2 ^ 31 -> 0 <= ds_block_start X < 2 ^ 31 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x704)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_flush_bits) : word) M s6p_rom)
    /\ DI m1 M (set_block_start X (ds_block_start X + len)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.HREGS R /\ DeflSlow6_6p.FPR S p 20%bv 18%bv R
    /\ getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x720)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 18; 20]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X len HDI HRG P19 Hlen Hbs. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (ds6p_block_start _ _ _ _ Hsc) as C152.
  zs_cell Zs (@zsl_state) C56.
  run8 10%nat NoDirs [RVal (EVar 35); RVal (EVar 36); RVal (EVar 32)] [(19, EVar 34%nat)]
    [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 2 ^ 31)] [len; strm; ds_block_start X] X.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [f_side | idtac "SIDE-F5" g; fail] end.
  clear_aparts. fwd8 [DeflStored6p_4.S4BlockStart].
  first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|];
                  split; [unfold DeflSlow6_6p.FPR; split; reg1 HR Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-F5" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x720 (1.4; _tr_flush_bits returned): the inlined flush_pending's head: s0 = pending (ld) or avail_out (lwu) if that
   is not larger; s0 == 0 ? +0x78c : memcpy(next_out, pending_out, s0) ret +0x744. On s4 / s2 *)
(* ------------------------------------------------------------------ *)

Lemma f6_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.FXG.Walk.HREGS regs -> DeflSlow6_6p.FPR S p 20%bv 18%bv regs ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x720)) : word) m s6p_rom)
           (mkst R (DeflSlow6_6p.fpa_pc X ((waddr! (AddrP.f_deflate_stored + 0x78c)) : word) ((waddr! AddrP.f_memcpy) : word)) m s6p_rom)
    /\ HREGSF R /\ DeflSlow6_6p.FPR S p 20%bv 18%bv R
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 8 = zw (fp_len X)
        /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x744)) : word))
    /\ (forall r : reg, reg_in r [1; 8; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG (F20 & F18) Hpd Hav Hpo. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6p_pending _ _ _ _ Hsc) as C40. pose proof (ds6p_pending_out _ _ _ _ Hsc) as C32.
  pose proof (zsl_avail_out DPImg.psegs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out DPImg.psegs _ _ _ _ _ Zs) as Z24.
  destruct (DeflSlow6_6p.fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold DeflSlow6_6p.fpa_pc. rewrite Efl.
  Local Ltac f6_fin R Hms HRG HR Hfr :=
    exists R; split; [exact Hms|]; split; [apply (HREGSF_via _ _ _ (HREGS_F _ HRG) Hfr); reflexivity|];
    split; [unfold DeflSlow6_6p.FPR; split; reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  Local Ltac f6_run dirs X :=
    run8 16%nat dirs [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
      [(20, EVar 34%nat); (18, EVar 32%nat)]
      [(34%nat, 2 ^ 63); (35%nat, 2 ^ 31); (36%nat, 2 ^ 32); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64)]
      [strm; ds_pending X; cs_avail_out (ds_strm X); zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X] X.
  (* bltu s0 (pending), a0 (avail_out) is taken iff pending < avail_out; else s0 := avail_out *)
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - replace (if cs_avail_out (ds_strm X) <? ds_pending X then cs_avail_out (ds_strm X) else ds_pending X)
      with (ds_pending X) by (destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + f6_run [true; true] X. f6_fin R Hms HRG HR Hfr.
    + f6_run [true; false] X. f6_fin R Hms HRG HR Hfr.
  - replace (if cs_avail_out (ds_strm X) <? ds_pending X then cs_avail_out (ds_strm X) else ds_pending X)
      with (cs_avail_out (ds_strm X)) by (destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + f6_run [false; true] X. f6_fin R Hms HRG HR Hfr.
    + f6_run [false; false] X. f6_fin R Hms HRG HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x744 (1.4; memcpy returned): next_out / avail_out / total_out / pending_out / pending moved by len (s0),
   pending == len ? pending_out := pending_buf; on to +0x78c (on s4 / s2) *)
(* ------------------------------------------------------------------ *)

Lemma f7_blk : forall regs m1 M0 X len,
  DI m1 M0 X -> HREGSF regs -> DeflSlow6_6p.FPR S p 20%bv 18%bv regs -> getr regs 8 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x744)) : word) M0 s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x78c)) : word) (DeflSlow6_6p.fp_tower S p zp M0 X len) s6p_rom)
    /\ HREGSF R /\ DeflSlow6_6p.FPR S p 20%bv 18%bv R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 M0 X len HDI HRG (F20 & F18) Q8 Hlen Hpd Hav Hpo0 Hpo1 Htot. open_di HDI. open_hregsF HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6p_pending _ _ _ _ Hsc) as C40. pose proof (ds6p_pending_out _ _ _ _ Hsc) as C32. pose proof (ds6p_pending_buf _ _ _ _ Hsc) as C16.
  pose proof (zsl_avail_out DPImg.psegs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out DPImg.psegs _ _ _ _ _ Zs) as Z24.
  pose proof (zsl_total_out DPImg.psegs _ _ _ _ _ Zs) as Z40.
  apartF 1%nat 6%nat A16.
  unfold DeflSlow6_6p.fp_tower.
  Local Ltac f7_fin R Hms HRG HR Hfr :=
    rewrite ?le_bytes_sx32 in Hms;
    exists R; split; [exact Hms|]; split; [apply (HREGSF_via _ _ _ HRG Hfr); reflexivity|];
    split; [unfold DeflSlow6_6p.FPR; split; reg1 HR Hfr | fr_weak Hfr].
  (* 1.4 load order: next_out, avail_out, total_out, pending_out, pending (, pending_buf) *)
  Local Ltac f7_run dirs X len :=
    run8F 24%nat dirs [RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (EVar 37); RVal (EVar 40); RVal (EVar 41)]
      [(20, EVar 34%nat); (18, EVar 32%nat); (8, EVar 35%nat)]
      [(34%nat, 2 ^ 63); (35%nat, 2 ^ 31); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 32); (39%nat, 2 ^ 64); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63)]
      [strm; len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB] X.
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - f7_run [false] X len. f7_fin R Hms HRG HR Hfr.
  - f7_run [true] X len. f7_fin R Hms HRG HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x78c (1.4): last (s1) == 0 ? +0x7a0: a0 := 0 (need_more) : a0 := 2 (finish_started), bi_used := 8 (+0x794); on
   to the epilogue +0x7a4 *)
(* ------------------------------------------------------------------ *)

Lemma f8_blk : forall regs m1 m X lst,
  DI m1 m X -> HREGSF regs -> getr regs 9 = zw lst -> 0 <= lst <= 1 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x78c)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x7a4)) : word) M s6p_rom)
    /\ DI m1 M X /\ HREGSF R /\ getr R 10 = zw (2 * lst)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X lst HDI HRG P9 Hlst. pose proof HDI as HDI0. open_di HDI. open_hregsF HRG.
  destruct (Z.eqb_spec lst 0) as [L0|L0].
  - run8F 4%nat [true] NoReads [(9, EVar 34%nat)] [(34%nat, 2)] [lst] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-F8A" g; fail end.
    first [ solve [ ex2; split; [exact Hms|]; split; [exact HDI0|]; split; [hregsF_fin HR Hfr|]; split; [reg1 HR Hfr|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-F8A" g end; fail ].
  - run8F 8%nat [false] NoReads [(9, EVar 34%nat)] [(34%nat, 2)] [lst] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-F8B" g; fail end.
    lazymatch type of Hms with msteps _ _ (mkst ?R _ (wbytes ?M0 (zw ?a) (Z_to_le_bytes 4 ?v)) _) =>
      assert (Ea : a = S + 5944) by lia;
      exists R, (wbytes M0 (zw a) (Z_to_le_bytes 4 v)); split; [exact Hms|];
      split; [try rewrite Ea; apply (DeflStored6p_4.DI_st_bi_used ROM mem S p zp ds flush ra sp HH HMB); exact HDI0|] end.
    first [ solve [ split; [hregsF_fin HR Hfr|]; split; [reg1 HR Hfr|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-F8B" g end; fail ].
Qed.

End Walk.
End FXG.
