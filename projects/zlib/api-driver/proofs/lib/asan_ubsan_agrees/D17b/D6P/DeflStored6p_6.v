(*         (Part D, the plain twins,           ): deflate_stored on the dsl PLAIN image (D6P), the mid part's blocks
   +0x484 -> +0x608: have = window_size - strstart, the slide when have < avail_in and block_start >= w_size
   (block_start / strstart -= w_size, memcpy(window, window + w_size, strstart), matches, have += w_size, insert),
   have = MIN(have, avail_in), and read_buf(strm, window + strstart, have) INLINED (avail_in -= have, memcpy into the
   window, adler32 when wrap == 1, adler, next_in / total_in += have), strstart += have, insert += ..., high_water.
   One lemma per straight-line block, as D6U/DeflStored6u_6 (whose read_buf is a call). Kit from DeflStored6p_1
   (                  ). NEW.
              (          , zlib 1.4): the blocks build on the 1.4 code as they are, but the last one: m5_blk also loads
   flush into a6 (SP+24) for the final part, so it takes the frame (FRM). *)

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
  DeflBlkApi6p DeflKit6p DeflStored6p_1 DeflStoredCall6p DeflStored6p_2b DeflStored6p_4.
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
Local Abbreviation e3_st := DeflStored6p_4.e3_st.
Local Abbreviation e9_st := DeflStored6p_4.e9_st.
Local Abbreviation e5_ins := (DeflStored6p_4.e5_ins ds).
Local Ltac zs_cell Zs lem C := pose proof (lem DPImg.psegs _ _ _ _ _ Zs) as C.

(* DeflStored6p_4's scalar-store forwarding; it stops when the kinds run out (the inner stores are forwarded by hand) *)
Ltac di_fwd6_rec M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes _ ?v) =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd6_rec M1 rest;
          lazymatch goal with
          | H1 : DeflKit6p.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | DeflStored6p_4.S4Strstart => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | DeflStored6p_4.S4Insert => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | DeflStored6p_4.S4BlockStart => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | DeflStored6p_4.S4Matches => pose proof (DeflStoredCall6p.DI_st_matches ROM mem S p zp ds flush ra sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | DeflStored6p_4.S4HighWater => pose proof (DeflStoredCall6p.DI_st_high_water ROM mem S p zp ds flush ra sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              end;
              clear H1
          end
      | _ => idtac
      end
  | _ => idtac
  end.
Ltac di_fwd6 M ks := let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd6_rec M ksr.
Local Ltac fwd6 ks := lazymatch goal with H : msteps _ _ (mkst _ _ ?M _) |- _ => di_fwd6 M ks end.

(* the lw-loaded avail_in (sign-extended) against an unsigned 32-bit value h < 2^31 *)
Lemma sx_ge_u : forall h a, 0 <= h < 2 ^ 31 -> 0 <= a < 2 ^ 32 -> (h <? a) = false -> szwrap 32 a mod 2 ^ 64 <= h.
Proof using HMB.
  intros h a Hh Ha E. apply Z.ltb_ge in E. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia. destruct (Z.ltb_spec a (2 ^ 31)); lia.
Qed.
Lemma sx_lt_u : forall h a, 0 <= h < 2 ^ 31 -> 0 <= a < 2 ^ 32 -> h < a -> h < szwrap 32 a mod 2 ^ 64.
Proof using HMB. intros h a Hh Ha E. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia. destruct (Z.ltb_spec a (2 ^ 31)); lia. Qed.

Local Ltac m_side :=
  first [ apply sx_lt_u; lia
        | apply sx_ge_u; [lia | lia | apply Z.ltb_ge; lia]
        | match goal with |- szwrap 32 ?a mod _ < szwrap 32 ?b mod _ =>
            rewrite (szwrap_small 32 a) by lia; rewrite (Z.mod_small a) by lia; apply sx_lt_u; lia end
        | match goal with |- szwrap 32 ?b mod _ <= szwrap 32 ?a mod _ =>
            rewrite (szwrap_small 32 a) by lia; rewrite (Z.mod_small a) by lia; apply sx_ge_u; [lia | lia | apply Z.ltb_ge; lia] end
        | lazymatch goal with |- szwrap 32 ?a mod _ <> 0 =>
            let E := fresh in intro E; apply (proj1 (szwrap32_u64_zero a ltac:(lia))) in E; lia end
        | lazymatch goal with |- szwrap 32 ?a mod _ = 0 => apply (proj2 (szwrap32_u64_zero a ltac:(lia))); lia end
        | rewrite ?Z.mod_small by lia; lia ].

(* ------------------------------------------------------------------ *)
(* +0x484: have = window_size - strstart; have < avail_in && block_start >= w_size ? the slide : +0x4f4 *)
(* ------------------------------------------------------------------ *)

Definition mhave (X : deflate_state) : Z := wrap32 (ds_window_size X - ds_strstart X).
Definition m1_slide (X : deflate_state) : bool := (mhave X <? cs_avail_in (ds_strm X)) && (ws <=? ds_block_start X).

Lemma m1_noslide : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 11 = zw (ds_strstart X) ->
  0 <= ds_strstart X <= ds_window_size X -> ds_window_size X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= ds_block_start X < 2 ^ 63 -> m1_slide X = false ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x4f8)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x568)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 18 = zw (mhave X) /\ getr R 11 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [10; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG P11 Hss Hwsz Hai Hbs Hsl. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in DPImg.psegs _ _ _ _ _ Zs) as C8.
  pose proof (DeflStored6p_1.ds6p_window_size _ _ _ _ Hsc) as C104. apply cell_low4 in C104; [| lia | lia].
  pose proof (ds6p_block_start _ _ _ _ Hsc) as C152. pose proof (ds6p_w_size _ _ _ _ Hsc) as C80.
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  assert (Emh : mhave X = ds_window_size X - ds_strstart X)
    by (unfold mhave; rewrite wrap32_mod, Z.mod_small by lia; reflexivity).
  unfold m1_slide in Hsl. rewrite Emh in Hsl |- *.
  revert Hsl. destruct (Z.ltb_spec (ds_window_size X - ds_strstart X) (cs_avail_in (ds_strm X))) as [T|T]; cbn [andb]; intros Hsl.
  - apply Z.leb_gt in Hsl.
    run 12%nat [false; true] [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
      [(11, EVar 34%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 63); (39%nat, 2 ^ 31)]
      [ds_strstart X; strm; ds_window_size X; cs_avail_in (ds_strm X); ds_block_start X; ws] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M1A" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M1A" g end; fail ].
  - run 8%nat [true] [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37)]
      [(11, EVar 34%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
      [ds_strstart X; strm; ds_window_size X; cs_avail_in (ds_strm X)] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M1B" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M1B" g end; fail ].
Qed.

Lemma m1_slide_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 11 = zw (ds_strstart X) ->
  ws <= ds_strstart X <= ds_window_size X -> ds_window_size X <= 2 * ws -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  ds_block_start X < 2 ^ 63 -> m1_slide X = true ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x4f8)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_memcpy) : word) M s6p_rom)
    /\ DI m1 M (set_strstart (set_block_start X (ds_block_start X - ws)) (ds_strstart X - ws))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 18 = zw (mhave X) /\ getr R 10 = zw W /\ getr R 11 = zw (W + ws) /\ getr R 12 = zw (ds_strstart X - ws)
    /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x53c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG P11 Hss Hwsz Hai Hbs Hsl. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in DPImg.psegs _ _ _ _ _ Zs) as C8.
  pose proof (DeflStored6p_1.ds6p_window_size _ _ _ _ Hsc) as C104. apply cell_low4 in C104; [| lia | lia].
  pose proof (ds6p_block_start _ _ _ _ Hsc) as C152. pose proof (ds6p_w_size _ _ _ _ Hsc) as C80.
  pose proof (ds6p_window _ _ _ _ Hsc) as C96. pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  assert (Emh : mhave X = ds_window_size X - ds_strstart X)
    by (unfold mhave; rewrite wrap32_mod, Z.mod_small by lia; reflexivity).
  unfold m1_slide in Hsl. rewrite Emh in Hsl |- *.
  apply andb_prop in Hsl. destruct Hsl as [Hs1 Hs2]. apply Z.ltb_lt in Hs1. apply Z.leb_le in Hs2.
  run 20%nat [false; false] [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
    [(11, EVar 34%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 63); (39%nat, 2 ^ 31); (40%nat, 2 ^ 63)]
    [ds_strstart X; strm; ds_window_size X; cs_avail_in (ds_strm X); ds_block_start X; ws; W] X.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M1C" g; fail] end.
  clear_aparts. fwd6 [DeflStored6p_4.S4BlockStart; DeflStored6p_4.S4Strstart].
  first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-M1C" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x4c8 (the slide's memcpy returned): matches < 2 ? matches++; have += w_size; strstart < insert ? insert := strstart *)
(* ------------------------------------------------------------------ *)

Lemma m2_blk : forall regs m1 m X h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 18 = zw h -> 0 <= h -> h + ws < 2 ^ 31 ->
  0 <= ds_matches X < 2 ^ 31 -> 0 <= ds_insert X < 2 ^ 31 -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x53c)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x568)) : word) M s6p_rom)
    /\ DI m1 M (e3_st X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 18 = zw (h + ws) /\ getr R 11 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 18]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X h HDI HRG P18 Hh0 Hh1 Hmt Hin Hss. open_di HDI. open_hregs HRG.
  pose proof (DeflStored6p_1.ds6p_matches _ _ _ _ Hsc) as C5928. pose proof (ds6p_insert _ _ _ _ Hsc) as C5932.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172. pose proof (ds6p_w_size _ _ _ _ Hsc) as C80.
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  unfold DeflStored6p_4.e3_st. cbv zeta.
  Local Ltac m2_run d1 d2 h X :=
    run 16%nat [d1; d2] [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)] [(18, EVar 34%nat)]
      [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31)] [h; ds_matches X; ws; ds_insert X; ds_strstart X] X.
  Local Ltac m2_fin HRG Hms HR Hfr :=
    first [ solve [ ex2; split; [exact Hms|]; split; [first [the_DI | eq_DI; st_close idtac]|]; split; [hregs_via HRG Hfr|];
                    repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M2" g end; fail ].
  destruct (Z.ltb_spec (ds_matches X) 2) as [M2|M2].
  - assert (Ess : ds_strstart (set_matches X (ds_matches X + 1)) = ds_strstart X) by reflexivity.
    assert (Ein' : ds_insert (set_matches X (ds_matches X + 1)) = ds_insert X) by reflexivity.
    rewrite Ess, Ein'. destruct (Z.ltb_spec (ds_strstart X) (ds_insert X)) as [I1|I1].
    + m2_run false false h X.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M2A" g; fail end.
      clear_aparts. fwd6 [DeflStored6p_4.S4Matches; DeflStored6p_4.S4Insert]. m2_fin HRG Hms HR Hfr.
    + m2_run false true h X.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M2B" g; fail end.
      clear_aparts. fwd6 [DeflStored6p_4.S4Matches]. m2_fin HRG Hms HR Hfr.
  - destruct (Z.ltb_spec (ds_strstart X) (ds_insert X)) as [I1|I1].
    + m2_run true false h X.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M2C" g; fail end.
      clear_aparts. fwd6 [DeflStored6p_4.S4Insert]. m2_fin HRG Hms HR Hfr.
    + m2_run true true h X.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M2D" g; fail end.
      m2_fin HRG Hms HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x4f4: have = MIN(have, avail_in); have == 0 ? +0x5f4 : the inlined read_buf: avail_in -= have,
   memcpy(window + strstart, next_in, have) ret +0x538 (s1 = strm, s2 = have, s3 = have (zext), s4 = window + strstart) *)
(* ------------------------------------------------------------------ *)

Definition m3_have (X : deflate_state) (h : Z) : Z := if cs_avail_in (ds_strm X) <? h then cs_avail_in (ds_strm X) else h.

Lemma m3_zero : forall regs m1 m X h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 18 = zw h -> 0 <= h < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> m3_have X h = 0 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x568)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x62c)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ (forall r : reg, reg_in r [9; 10; 12; 18]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X h HDI HRG P18 Hh Hai Hz. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in DPImg.psegs _ _ _ _ _ Zs) as C8.
  Local Ltac m3z_run dirs h X :=
    run 8%nat dirs [RVal (EVar 35); RVal (EVar 36)] [(18, EVar 34%nat)]
      [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 2 ^ 32)] [h; strm; cs_avail_in (ds_strm X)] X.
  Local Ltac m3z_fin HRG Hms HR Hfr :=
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M3Z" g end; fail ].
  destruct (Z.ltb_spec h (cs_avail_in (ds_strm X))) as [T|T].
  - (* h < avail_in: have = h = 0 *)
    replace (m3_have X h) with h in Hz by (unfold m3_have; destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) h); lia).
    m3z_run [true; true] h X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M3A" g; fail] end.
    m3z_fin HRG Hms HR Hfr.
  - (* avail_in <= h: have = avail_in = 0 *)
    replace (m3_have X h) with (cs_avail_in (ds_strm X)) in Hz by (unfold m3_have; destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) h); lia).
    m3z_run [false; true] h X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M3B" g; fail] end.
    m3z_fin HRG Hms HR Hfr.
Qed.

Lemma m3_rd : forall regs m1 m X h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 18 = zw h -> getr regs 11 = zw (ds_strstart X) -> 0 <= h < 2 ^ 31 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> 0 <= ds_strstart X < 2 ^ 31 -> ds_strstart X + m3_have X h <= 2 * ws ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + m3_have X h <= arr_len (cs_input (ds_strm X)) ->
  m3_have X h <> 0 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x568)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_memcpy) : word) M s6p_rom)
    /\ DI m1 M (set_strm X (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - m3_have X h)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 9 = zw strm /\ getr R 18 = zw (m3_have X h) /\ getr R 19 = zw (m3_have X h)
    /\ getr R 20 = zw (W + ds_strstart X) /\ getr R 10 = zw (W + ds_strstart X)
    /\ getr R 11 = zw (INP + cs_next_in (ds_strm X)) /\ getr R 12 = zw (m3_have X h)
    /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x5ac)) : word)
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 13; 18; 19; 20]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X h HDI HRG P18 P11 Hh Hai Hss Hsh Hni Hnl Hz. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  zs_cell Zs (@zsl_avail_in) C8. zs_cell Zs (@zsl_next_in) C0n. rewrite Z.add_0_r in C0n.
  pose proof (ds6p_window _ _ _ _ Hsc) as C96. pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  rewrite Ein in Hnl. apartF 1%nat 6%nat A16.
  Local Ltac m3r_run dirs h X :=
    run 20%nat dirs [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] [(18, EVar 34%nat); (11, EVar 35%nat)]
      [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 32); (38%nat, 2 ^ 63); (39%nat, 2 ^ 63)]
      [h; ds_strstart X; strm; cs_avail_in (ds_strm X); W; INP + cs_next_in (ds_strm X)] X.
  Local Ltac m3r_fin HRG Hms HR Hfr :=
    first [ solve [ ex2; split; [exact Hms|]; split; [first [the_DI | eq_DI; f_equal; f_equal; lia]|]; split; [hregs_via HRG Hfr|];
                    repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M3R" g end; fail ].
  destruct (Z.ltb_spec h (cs_avail_in (ds_strm X))) as [T|T].
  - (* h < avail_in: have = h *)
    replace (m3_have X h) with h in * by (unfold m3_have; destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) h); lia).
    m3r_run [true; false] h X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M3C" g; fail] end.
    rewrite ?DeflSlow6_2p.le_bytes_sx32 in Hms. clear_aparts.
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes _ _ (Z_to_le_bytes 4 ?v)) _) =>
      try (rewrite (DeflStored6p_2b.le4_eqm v (cs_avail_in (ds_strm X) - h)) in Hms
             by (rewrite ?szwrap_mod; rewrite ?Zminus_mod_idemp_l; rewrite <- ?Zminus_mod; try reflexivity;
                 apply szwrap_eqm'; lia))
    end.
    pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X
                  (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - h)) 8 4%nat (cs_avail_in (ds_strm X) - h) HDI
                  (zsl_upd_avail_in DPImg.psegs m strm zp S (ds_strm X) (cs_avail_in (ds_strm X) - h) Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                  ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDIa.
    m3r_fin HRG Hms HR Hfr.
  - (* avail_in <= h: have = avail_in *)
    replace (m3_have X h) with (cs_avail_in (ds_strm X)) in * by (unfold m3_have; destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) h); lia).
    m3r_run [false; false] h X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M3D" g; fail] end.
    rewrite ?DeflSlow6_2p.le_bytes_sx32 in Hms. clear_aparts.
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes _ _ (Z_to_le_bytes 4 ?v)) _) =>
      first [ pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X
                            (cset_avail_in (ds_strm X) v) 8 4%nat v HDI
                            (zsl_upd_avail_in DPImg.psegs m strm zp S (ds_strm X) v Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                            ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDIa
            | idtac "STORE-M3D" v; fail ]
    end.
    m3r_fin HRG Hms HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x538 (the window copy returned): wrap (state->wrap) == 1 ? adler32(strm->adler, window + strstart, have) ret +0x560
   : +0x5b4 (wrap 0; wrap 2, the crc32 branch +0x5a0, is outside the walk) *)
(* ------------------------------------------------------------------ *)

Definition m6_pc (X : deflate_state) : word :=
  if ds_wrap X =? 1 then ((waddr! AddrP.f_adler32) : word)
  else if ds_wrap X =? 2 then ((waddr! (AddrP.f_deflate_stored + 0x5d8)) : word)
  else ((waddr! (AddrP.f_deflate_stored + 0x5ec)) : word).

(*         (E14c-P): and wrap 2: `beq wrap, 2` taken, to the crc32 branch at +0x5a0 (a stop of dsCp) *)
Lemma m6_blk : forall regs m1 m X buf n,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 9 = zw strm -> getr regs 20 = zw buf -> getr regs 18 = zw n ->
  0 <= ds_wrap X <= 2 -> 0 <= buf < 2 ^ 63 -> 0 < n < 2 ^ 31 -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x5ac)) : word) m s6p_rom) (mkst R (m6_pc X) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 9 = zw strm /\ getr R 20 = zw buf /\ getr R 18 = zw n
    /\ (ds_wrap X = 1 ->
        getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw buf /\ getr R 12 = zw n
        /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x5d4)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X buf n HDI HRG P9 P20 P18 Hw Hbuf Hn Had. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_state) C56. zs_cell Zs (@zsl_adler) C96a. pose proof (ds6p_wrap _ _ _ _ Hsc) as C48.
  unfold m6_pc.
  Local Ltac m6_run dirs rds buf n X :=
    run 12%nat dirs rds [(9, EVar 34%nat); (20, EVar 35%nat); (18, EVar 36%nat)]
      [(34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 3); (38%nat, 2 ^ 64)]
      [strm; buf; n; ds_wrap X; cs_adler (ds_strm X)] X.
  Local Ltac m6_fin HRG Hms HR Hfr :=
    ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]);
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_wrap X) 1) as [T|T]; [|destruct (Z.eqb_spec (ds_wrap X) 2) as [T2|T2]].
  - m6_run [false; false] [RVal (EVar 32); RVal (EVar 37); RVal (EVar 38)] buf n X. m6_fin HRG Hms HR Hfr.
  - m6_run [true] [RVal (EVar 32); RVal (EVar 37)] buf n X. m6_fin HRG Hms HR Hfr.
  - m6_run [false; true] [RVal (EVar 32); RVal (EVar 37)] buf n X. m6_fin HRG Hms HR Hfr.
Qed.

(*         (E14c-P): +0x5a0: a0 := strm->adler, a1 := window + strstart, a2 := have, jal crc32 (ra := +0x5b0) *)
Lemma m6c_blk : forall regs m1 m X buf n,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 9 = zw strm -> getr regs 20 = zw buf -> getr regs 18 = zw n ->
  0 <= buf < 2 ^ 63 -> 0 < n < 2 ^ 31 -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x5d8)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_crc32) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 9 = zw strm /\ getr R 20 = zw buf /\ getr R 18 = zw n
    /\ getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw buf /\ getr R 12 = zw n
    /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x5e8)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X buf n HDI HRG P9 P20 P18 Hbuf Hn Had. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) C96a.
  run 6%nat NoDirs [RVal (EVar 37)] [(9, EVar 34%nat); (20, EVar 35%nat); (18, EVar 36%nat)]
    [(34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 64)]
    [strm; buf; n; cs_adler (ds_strm X)] X.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x560 (adler32 returned): j +0x5b0; +0x5b0: strm->adler := a0; on to +0x5b4 *)
(* ------------------------------------------------------------------ *)

Lemma m7_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x5d4)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x5e8)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG. open_di HDI. open_hregs HRG.
  run 3%nat NoDirs NoReads NoPins (@nil (nat * Z)) (@nil Z) X.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

Lemma m8_blk : forall regs m1 m X A,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 9 = zw strm -> getr regs 10 = zw A -> 0 <= A < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x5e8)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x5ec)) : word) (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) s6p_rom)
    /\ DI m1 (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm X (cset_adler (ds_strm X) A))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X A HDI HRG P9 P10 HA. open_di HDI. open_hregs HRG.
  run 4%nat NoDirs NoReads [(9, EVar 34%nat); (10, EVar 35%nat)] [(34%nat, 2 ^ 63); (35%nat, 2 ^ 64)] [strm; A] X.
  ex1. split; [exact Hms|].
  split.
  { apply (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X _ 96 8%nat A HDI
             (zsl_upd_adler DPImg.psegs m strm zp S (ds_strm X) A Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)));
      first [reflexivity | cbn; lia]. }
  split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x5b4: next_in += have, total_in += have (the rest of read_buf), strstart += have,
   insert += MIN(have, w_size - insert); on to +0x5f4 (a1 = strstart) *)
(* ------------------------------------------------------------------ *)

Definition m9_st (X : deflate_state) (n : Z) : deflate_state :=
  set_insert (set_strstart (set_strm X (DeflStored6p_2b.rb_io (ds_strm X) n)) (ds_strstart X + n)) (e5_ins X n).

Lemma m9_blk : forall regs m1 m X n,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 9 = zw strm -> getr regs 19 = zw n -> getr regs 18 = zw n -> 0 < n < 2 ^ 31 ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + n <= arr_len (cs_input (ds_strm X)) ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  0 <= ds_strstart X -> ds_strstart X + n < 2 ^ 31 -> 0 <= ds_insert X <= 2 * ws ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x5ec)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x62c)) : word) M s6p_rom)
    /\ DI m1 M (m9_st X n) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 11 = zw (ds_strstart X + n)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 18]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X n HDI HRG P9 P19 P18 Hn Hni Hnl Hti Hss Hsn Hin. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  zs_cell Zs (@zsl_next_in) C0n. rewrite Z.add_0_r in C0n. zs_cell Zs (@zsl_total_in) C16.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172. pose proof (ds6p_w_size _ _ _ _ Hsc) as C80.
  pose proof (ds6p_insert _ _ _ _ Hsc) as C5932. pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  rewrite Ein in Hnl. apartF 1%nat 6%nat A16.
  unfold m9_st, DeflStored6p_4.e5_ins, MIN.
  Local Ltac m9_run d X n :=
    run 18%nat [d] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
      [(9, EVar 34%nat); (19, EVar 35%nat); (18, EVar 35%nat)]
      [(34%nat, 2 ^ 63); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31); (40%nat, 2 ^ 31)]
      [strm; n; INP + cs_next_in (ds_strm X); cs_total_in (ds_strm X); ds_strstart X; ws; ds_insert X] X.
  Local Ltac m9_fin HRG Hms HR Hfr X n m1 m HDI Zs :=
    replace (zw strm) with (zw (strm + 0)) in Hms by (f_equal; lia);
    replace (INP + cs_next_in (ds_strm X) + n) with (INP + (cs_next_in (ds_strm X) + n)) in Hms by lia;
    rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm X) + n) (wrap64 (cs_total_in (ds_strm X) + n))) in Hms
      by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity);
    let HDI1 := fresh "HDI1" in let HDI2 := fresh "HDI2" in let Zs1 := fresh "Zs1" in
    pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X (cset_next_in (ds_strm X) (cs_next_in (ds_strm X) + n))
                  0 8%nat (INP + (cs_next_in (ds_strm X) + n)) HDI
                  (zsl_upd_next_in DPImg.psegs m strm zp S (ds_strm X) (cs_next_in (ds_strm X) + n) Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                  ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI1;
    pose proof HDI1 as (_ & (_ & _ & _ & Zs1 & _) & _);
    pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 _ _ (DeflStored6p_2b.rb_io (ds_strm X) n)
                  16 8%nat (wrap64 (cs_total_in (ds_strm X) + n)) HDI1
                  (zsl_upd_total_in DPImg.psegs _ strm zp S _ (wrap64 (cs_total_in (ds_strm X) + n)) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                  ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI2;
    rewrite DeflStored6p_2b.ss_ss in HDI2; clear HDI1 HDI;
    clear_aparts; fwd6 [DeflStored6p_4.S4Strstart; DeflStored6p_4.S4Insert];
    first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M9" g end; fail ].
  destruct (Z.le_gt_cases (ds_insert X) ws) as [I0|I0].
  2: { (* insert > w_size: w_size - insert < 0, the count stays *)
    assert (Ew : wrap32 (ws - ds_insert X) = ws - ds_insert X + 2 ^ 32)
      by (rewrite wrap32_mod; symmetry; apply (Z.mod_unique _ _ (-1)); lia).
    rewrite Ew. replace (ws - ds_insert X + 2 ^ 32 <? n) with false by (symmetry; apply Z.ltb_ge; lia).
    m9_run true X n.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g =>
      first [ rewrite (szwrap_small 32) by lia;
              rewrite <- (Z.mod_unique (ws - ds_insert X) (2 ^ 64) (-1) (ws - ds_insert X + 2 ^ 64)) by lia; lia
            | rewrite ?Z.mod_small by lia; lia
            | idtac "SIDE-M9C" g; fail ] end.
    m9_fin HRG Hms HR Hfr X n m1 m HDI Zs. }
  rewrite wrap32_mod, (Z.mod_small (ws - ds_insert X)) by lia.
  destruct (Z.ltb_spec n (ws - ds_insert X)) as [T|T].
  - replace (ws - ds_insert X <? n) with false by (symmetry; apply Z.ltb_ge; lia).
    m9_run true X n.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [ rewrite (szwrap_small 32) by lia; rewrite ?Z.mod_small by lia; lia
                                                                              | rewrite ?Z.mod_small by lia; lia | idtac "SIDE-M9A" g; fail ] end.
    m9_fin HRG Hms HR Hfr X n m1 m HDI Zs.
  - replace (if ws - ds_insert X <? n then ws - ds_insert X else n) with (ws - ds_insert X)
      by (destruct (Z.ltb_spec (ws - ds_insert X) n); lia).
    m9_run false X n.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [ rewrite (szwrap_small 32) by lia; rewrite ?Z.mod_small by lia; lia
                                                                              | rewrite ?Z.mod_small by lia; lia | idtac "SIDE-M9B" g; fail ] end.
    m9_fin HRG Hms HR Hfr X n m1 m HDI Zs.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x62c (1.4): a6 = flush (SP+24); high_water < strstart ? high_water := strstart; on to +0x644 (a0 = strstart) *)
(* ------------------------------------------------------------------ *)

Lemma m5_blk : forall regs m1 m X ln,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS regs -> getr regs 11 = zw (ds_strstart X) -> 0 <= ds_high_water X < 2 ^ 63 -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x62c)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x644)) : word) M s6p_rom)
    /\ DI m1 M (e9_st X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_6.FXG.Walk.HREGS R /\ getr R 10 = zw (ds_strstart X) /\ getr R 16 = zw flush
    /\ (forall r : reg, reg_in r [10; 12; 16]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln HDI HFR HRG P11 Hhw Hss. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  pose proof (DeflStored6p_1.ds6p_high_water _ _ _ _ Hsc) as C5944.
  unfold DeflStored6p_4.e9_st. destruct (Z.ltb_spec (ds_high_water X) (ds_strstart X)) as [T|T].
  - run 8%nat [false] [RVal (EVar 35); RVal (EVar 36)] [(11, EVar 34%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 6)]
      [ds_strstart X; ds_high_water X; flush] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [rewrite ?Z.mod_small by lia; lia | idtac "SIDE-M5A" g; fail] end.
    clear_aparts. fwd6 [DeflStored6p_4.S4HighWater].
    first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M5A" g end; fail ].
  - run 8%nat [true] [RVal (EVar 35); RVal (EVar 36)] [(11, EVar 34%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 6)]
      [ds_strstart X; ds_high_water X; flush] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [rewrite ?Z.mod_small by lia; lia | idtac "SIDE-M5B" g; fail] end.
    first [ solve [ ex2; split; [exact Hms|]; split; [the_DI|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M5B" g end; fail ].
Qed.

End Walk.
End FXG.
