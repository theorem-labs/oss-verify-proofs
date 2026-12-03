(*         (Part D, the plain twins,           ): deflate_stored on the dsl PLAIN image (D6P), the exit blocks after the
   copy loop, +0x35c -> +0x37c -> {return 3 (+0x47c), return 1, the mid part +0x484}: the model's deflate_stored_used
   (used = avail_in at entry (frame slot SP+8) - avail_in now; used >= w_size: the window := the last w_size input bytes;
   else the slide when window_size - strstart <= used, then the copy of the used input bytes to window + strstart),
   block_start and high_water (P stores both at the end of each used path, then joins at +0x37c), and deflate_stored's
   two early returns (the last-block flag is the frame slot SP+16). One lemma per straight-line block, as
   D6U/DeflStored6u_4; plus DI_top2 / FRM_st16 for the last block's 0 store into SP+16 (+0x358). Kit from
   DeflStored6p_1 (                  ). NEW.
              (          , zlib 1.4,                         ): the same blocks on the 1.4 code. The used test is at
   +0x37c (from the loop head or the last block) and at +0x3a0 (from the break test: e1b_blk); the used paths load
   flush into a3 and end at the high_water test, whose store is its own block (+0x4bc, hw_blk), joining at +0x4c0
   (u1_blk, e5_blk, e7_blk are the compositions); used >= w_size is at +0x480; the join (e10_blk) reads flush from
   a3; the last-block return (+0x4f0, e10b_blk) stores bi_used := 8 (a junk range: DI_st_bi_used). *)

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
  DeflBlkApi6p DeflKit6p DeflStored6p_1 DeflStoredCall6p.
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
Local Abbreviation A0 := (cs_avail_in (ds_strm ds)).

(* used = avail_in at entry - avail_in now *)
Definition su (X : deflate_state) : Z := A0 - cs_avail_in (ds_strm X).

(* the scalar stores of the exit part, forwarded into DI (DeflKit6p's + DeflStoredCall6p's two) *)
Inductive skind4 := S4Strstart | S4Insert | S4BlockStart | S4Matches | S4HighWater.

Ltac di_fwd4_rec M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes _ ?v) =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd4_rec M1 rest;
          lazymatch goal with
          | H1 : DeflKit6p.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | S4Strstart => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | S4Insert => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | S4BlockStart => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | S4Matches => pose proof (DeflStoredCall6p.DI_st_matches ROM mem S p zp ds flush ra sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | S4HighWater => pose proof (DeflStoredCall6p.DI_st_high_water ROM mem S p zp ds flush ra sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              end;
              clear H1
          end
      end
  | _ => idtac
  end.
Ltac di_fwd4 M ks := let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd4_rec M ksr.
Local Ltac fwd4 ks := lazymatch goal with H : msteps _ _ (mkst _ _ ?M _) |- _ => di_fwd4 M ks end.

(* lw-loaded 32-bit values compared as 64-bit words *)
Lemma sx32_u64_eq : forall a b, 0 <= a < 2 ^ 32 -> 0 <= b < 2 ^ 32 ->
  (szwrap 32 a mod 2 ^ 64 = szwrap 32 b mod 2 ^ 64 <-> a = b).
Proof using HMB.
  intros a b Ha Hb. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia.
  destruct (Z.ltb_spec a (2 ^ 31)), (Z.ltb_spec b (2 ^ 31)); split; intros; lia.
Qed.

Lemma sx32_u64_ge : forall w d, 0 <= w <= d -> d < 2 ^ 32 -> w < 2 ^ 31 -> w <= szwrap 32 d mod 2 ^ 64.
Proof using HMB. intros w d Hw Hd Hw2. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia. destruct (Z.ltb_spec d (2 ^ 31)); lia. Qed.

Lemma lor4_ne : 0 <= flush <= 5 -> flush <> 0 -> flush <> 4 -> Z.lor flush 4 <> 4.
Proof using .
  intros Hf H0 H4. assert (E : flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 5) by lia.
  destruct E as [E|[E|[E|E]]]; rewrite E; discriminate.
Qed.

(* DeflStored6p_1.szw_sub is exported with _1's section arguments; a local copy *)
Lemma szw_sub4 : forall a b, szwrap 32 (szwrap 32 a - b) = szwrap 32 (a - b).
Proof using HMB. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zminus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zminus_mod. reflexivity. Qed.

(* the used count: subw of the entry count (an 8-byte frame slot, so mod 2^64) and the lw-loaded avail_in *)
Lemma szw_m64 : forall x b, szwrap 32 (x mod 2 ^ 64 - szwrap 32 b) = szwrap 32 (x - b).
Proof using HMB.
  intros x b. apply szwrap_of_mod; [lia|].
  rewrite Zminus_mod, (szwrap_eqm 32 b) by lia.
  rewrite mod64_mod32. rewrite <- Zminus_mod. reflexivity.
Qed.

Lemma used_sx : forall b, szwrap 32 (USEDX mod 2 ^ 64 - szwrap 32 b) = szwrap 32 (A0 - b).
Proof using HMB. intros b. rewrite szw_m64, szw_sub4. reflexivity. Qed.

(* its zero extension (sll 32; srl 32) *)
Lemma used_zx : forall b, 0 <= A0 - b < 2 ^ 32 -> (USEDX mod 2 ^ 64 - szwrap 32 b) mod 2 ^ 32 = A0 - b.
Proof using HMB.
  intros b Hb. rewrite Zminus_mod, mod64_mod32, (szwrap_eqm 32 A0), (szwrap_eqm 32 b) by lia.
  rewrite <- Zminus_mod. apply Z.mod_small. exact Hb.
Qed.

Local Ltac e1_side :=
  rewrite ?Zmod_mod;
  first [ lazymatch goal with |- szwrap 32 ?a mod _ = szwrap 32 ?b mod _ => replace b with a by lia; reflexivity end
        | lazymatch goal with |- szwrap 32 ?a mod _ <> szwrap 32 ?b mod _ =>
            let E := fresh in intro E; apply (proj1 (sx32_u64_eq a b ltac:(lia) ltac:(lia))) in E; lia end ].

Local Ltac e2_side :=
  rewrite ?used_sx, ?Zmod_mod; rewrite ?used_zx by lia;
  first [ apply sx32_u64_ge; lia
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | rewrite ?(szwrap_small 32 ws) by lia; rewrite ?(Z.mod_small ws) by lia; apply sx32_u64_ge; lia ].

Lemma lor4_rng : 0 <= flush <= 5 -> 0 <= Z.lor flush 4 < 8.
Proof using HMB.
  intros Hf. assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; split; vm_compute; congruence.
Qed.

Local Ltac e10_side :=
  rewrite ?Zmod_mod;
  first [ lazymatch goal with F : flush = _ |- context [Z.lor flush 4] => rewrite F; reflexivity end
        | rewrite (Z.mod_small (Z.lor flush 4)) by (pose proof (lor4_rng ltac:(lia)); lia); apply lor4_ne; [lia | assumption | assumption]
        | apply lor4_ne; [lia | assumption | assumption]
        | lazymatch goal with |- szwrap 32 ?a mod _ <> 0 =>
            let E := fresh in intro E; apply (proj1 (szwrap32_u64_zero a ltac:(lia))) in E; lia end
        | lazymatch goal with |- szwrap 32 ?a mod _ = 0 => apply (proj2 (szwrap32_u64_zero a ltac:(lia))); lia end
        | rewrite ?Z.mod_small by lia; lia ].

(* ------------------------------------------------------------------ *)
(* +0x358: the last block's 0 store into the frame slot SP+16, on a rebased DI (the base is the current memory) *)
(* ------------------------------------------------------------------ *)

Lemma DI_self : forall m1 m X, DI m1 m X -> DI m m X.
Proof using .
  intros m1 m X (HB & HR & HS3).
  destruct HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  exact (conj HB (conj (conj Cw (conj Cp (conj Ch (conj Zs (conj Zi (conj Zo
           (conj (conj HRC (conj HRD (conj (agree_out_refl _ _) (conj MF HGR)))) HC))))))) HS3)).
Qed.

Lemma DI_top2 : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - DSTORED_FR6p <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HH.
  intros m1 m X a bs HDI Ha0 Ha1. apply (DeflKit6p.DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH); [exact (DI_self m1 m X HDI) | exact Ha0 | exact Ha1].
Qed.

Lemma FRM_st16 : forall ln ln' m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.FRM ln m -> 0 <= ln' < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.FRM ln' (wbytes m (zw (SP + 16)) (Z_to_le_bytes 8 ln')).
Proof using HH HMB.
  intros ln ln' m (A8 & A16 & A24 & A32 & A40 & A48) Hl.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSTORED_FRAME6p in Hsp.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_1.FRM.
  split; [apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A8|].
  split; [apply cell_write_same; lia|].
  split; [apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A24|].
  split; [apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A32|].
  split; [apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A40|].
  apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A48.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x35c: used == 0 ? +0x368 : +0x3b0 (a1 = avail_in (lw), s1 = the entry count from SP+8) *)
(* ------------------------------------------------------------------ *)

Definition e1_pc (X : deflate_state) : word :=
  if su X =? 0 then ((waddr! (AddrP.f_deflate_stored + 0x388)) : word) else ((waddr! (AddrP.f_deflate_stored + 0x3b0)) : word).

Lemma e1_blk : forall regs m1 m X ln,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> 0 <= cs_avail_in (ds_strm X) <= A0 -> A0 < 2 ^ 32 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x37c)) : word) m s6p_rom) (mkst R (e1_pc X) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 9 = zw (USEDX mod 2 ^ 64) /\ getr R 11 = zw (szwrap 32 (cs_avail_in (ds_strm X)))
    /\ (forall r : reg, reg_in r [9; 11]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln HDI HFR HRG P10 Hai HA0. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  pose proof (zsl_avail_in DPImg.psegs _ _ _ _ _ Zs) as C8.
  (* lia here has no div/mod: the frame slot's value under a name, with its range as a fact (the cell read's side goal
     is v = v mod 2 ^ (8 * 8)) *)
  pose proof (Z.mod_pos_bound USEDX (2 ^ 64) ltac:(lia)) as HU64.
  remember (USEDX mod 2 ^ 64) as U64 eqn:EU64.
  unfold e1_pc, su. destruct (Z.eqb_spec (A0 - cs_avail_in (ds_strm X)) 0) as [U0|U0].
  - run 6%nat [false] [RVal (EVar 35); RVal (EVar 36)] [(10, EVar 34%nat)] [(34%nat, 2 ^ 63); (35%nat, 2 ^ 32); (36%nat, 2 ^ 64)]
      [strm; cs_avail_in (ds_strm X); U64] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [rewrite EU64; e1_side | idtac "SIDE-E1A" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-E1A" g end; fail ].
  - run 6%nat [true] [RVal (EVar 35); RVal (EVar 36)] [(10, EVar 34%nat)] [(34%nat, 2 ^ 63); (35%nat, 2 ^ 32); (36%nat, 2 ^ 64)]
      [strm; cs_avail_in (ds_strm X); U64] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [rewrite EU64; e1_side | idtac "SIDE-E1B" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-E1B" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x3a0 (1.4; from the break test, a0 = strm): s7 := s10, a1 = avail_in (lw), s1 = the entry count from SP+8;
   used == 0 ? +0x388 : +0x3b0 *)
(* ------------------------------------------------------------------ *)

Lemma e1b_blk : forall regs m1 m X ln,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> 0 <= cs_avail_in (ds_strm X) <= A0 -> A0 < 2 ^ 32 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x3a0)) : word) m s6p_rom) (mkst R (e1_pc X) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 9 = zw (USEDX mod 2 ^ 64) /\ getr R 11 = zw (szwrap 32 (cs_avail_in (ds_strm X)))
    /\ (forall r : reg, reg_in r [9; 11; 23]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln HDI HFR HRG P10 Hai HA0. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  pose proof (zsl_avail_in DPImg.psegs _ _ _ _ _ Zs) as C8.
  pose proof (Z.mod_pos_bound USEDX (2 ^ 64) ltac:(lia)) as HU64.
  remember (USEDX mod 2 ^ 64) as U64 eqn:EU64.
  Local Ltac e1b_fin HRG Hms HR Hfr :=
    ex1; split; [exact Hms|];
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_1.HREGS; repeat split; reg1 HR Hfr|];
    repeat (split; [reg1 HR Hfr|]); fr_weak Hfr.
  unfold e1_pc, su. destruct (Z.eqb_spec (A0 - cs_avail_in (ds_strm X)) 0) as [U0|U0].
  - run 6%nat [true] [RVal (EVar 35); RVal (EVar 36)] [(10, EVar 34%nat)] [(34%nat, 2 ^ 63); (35%nat, 2 ^ 32); (36%nat, 2 ^ 64)]
      [strm; cs_avail_in (ds_strm X); U64] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [rewrite EU64; e1_side | idtac "SIDE-E1bA" g; fail] end.
    e1b_fin HRG Hms HR Hfr.
  - run 6%nat [false] [RVal (EVar 35); RVal (EVar 36)] [(10, EVar 34%nat)] [(34%nat, 2 ^ 63); (35%nat, 2 ^ 32); (36%nat, 2 ^ 64)]
      [strm; cs_avail_in (ds_strm X); U64] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [rewrite EU64; e1_side | idtac "SIDE-E1bB" g; fail] end.
    e1b_fin HRG Hms HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* the high_water test at the end of each used path (1.4): high_water < strstart ? +0x4bc (high_water := a0) : +0x4c0 *)
(* ------------------------------------------------------------------ *)

Definition e9_st (X : deflate_state) : deflate_state :=
  if ds_high_water X <? ds_strstart X then set_high_water X (ds_strstart X) else X.

Definition hw_pc (X : deflate_state) (v : Z) : word :=
  if ds_high_water X <? v then ((waddr! (AddrP.f_deflate_stored + 0x4bc)) : word)
  else ((waddr! (AddrP.f_deflate_stored + 0x4c0)) : word).

Lemma hw_blk : forall regs m1 m X v,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 31 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x4bc)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x4c0)) : word) M s6p_rom)
    /\ DI m1 M (set_high_water X v) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X v HDI HRG P10 Hv. open_di HDI. open_hregs HRG.
  pose proof (DeflStored6p_1.ds6p_high_water _ _ _ _ Hsc) as C5952.
  run 4%nat NoDirs NoReads [(10, EVar 34%nat)] [(34%nat, 2 ^ 31)] [v] X.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-HW" g; fail end.
  clear_aparts. fwd4 [S4HighWater].
  first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr | fr_weak Hfr] ]
        | match goal with |- ?g => idtac "FIN-HW" g end; fail ].
Qed.

(* +0x388 (used == 0): a0 = a1 = strstart (lwu), a3 = flush (SP+24), a2 = high_water; on to the high_water test *)
Lemma u1a_blk : forall regs m1 m X ln,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> 0 <= ds_high_water X < 2 ^ 63 -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x388)) : word) m s6p_rom)
           (mkst R (hw_pc X (ds_strstart X)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ getr R 10 = zw (ds_strstart X) /\ getr R 11 = zw (ds_strstart X) /\ getr R 13 = zw flush
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln HDI HFR HRG Hhw Hss. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  pose proof (DeflStored6p_1.ds6p_high_water _ _ _ _ Hsc) as C5952. pose proof (ds6p_strstart _ _ _ _ Hsc) as C172.
  unfold hw_pc. destruct (Z.ltb_spec (ds_high_water X) (ds_strstart X)) as [T|T].
  - run 8%nat [true] [RVal (EVar 34); RVal (EVar 36); RVal (EVar 35)] NoPins [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 6)]
      [ds_strstart X; ds_high_water X; flush] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-U1A" g; fail end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-U1A" g end; fail ].
  - run 8%nat [false] [RVal (EVar 34); RVal (EVar 36); RVal (EVar 35)] NoPins [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 6)]
      [ds_strstart X; ds_high_water X; flush] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-U1B" g; fail end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-U1B" g end; fail ].
Qed.

(* +0x388 -> +0x4c0 (used == 0) *)
Lemma u1_blk : forall regs m1 m X ln,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> 0 <= ds_high_water X < 2 ^ 63 -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x388)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x4c0)) : word) M s6p_rom)
    /\ DI m1 M (e9_st X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ getr R 10 = zw (ds_strstart X) /\ getr R 11 = zw (ds_strstart X)
    /\ getr R 13 = zw flush
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln HDI HFR HRG Hhw Hss.
  destruct (u1a_blk regs m1 m X ln HDI HFR HRG Hhw Hss) as (R1 & Hms1 & HRG1 & A10 & A11 & A13 & Hfr1).
  revert Hms1. unfold hw_pc, e9_st. destruct (Z.ltb_spec (ds_high_water X) (ds_strstart X)) as [T|T]; intros Hms1.
  - destruct (hw_blk R1 m1 m X (ds_strstart X) HDI HRG1 A10 Hss) as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hfr2).
    exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
    rewrite (Hfr2 10%bv eq_refl), (Hfr2 11%bv eq_refl), (Hfr2 13%bv eq_refl).
    split; [exact A10|]. split; [exact A11|]. split; [exact A13|].
    intros r Hr. rewrite (Hfr2 r eq_refl). exact (Hfr1 r Hr).
  - exists R1, m. split; [exact Hms1|]. split; [exact HDI|]. split; [exact HRG1|].
    split; [exact A10|]. split; [exact A11|]. split; [exact A13 | exact Hfr1].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x3b0: used = s1 - a1 (subw); used >= w_size ? +0x480 : used < window_size - strstart ? +0x418 : the slide
   (strstart -= w_size, memcpy(window, window + w_size, strstart) ret +0x3f4) *)
(* ------------------------------------------------------------------ *)

Definition e2_slide (X : deflate_state) (u : Z) : bool := ds_window_size X - ds_strstart X <=? u.

Lemma e2_ws : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 9 = zw (USEDX mod 2 ^ 64)
  -> getr regs 11 = zw (szwrap 32 (cs_avail_in (ds_strm X))) ->
  0 <= cs_avail_in (ds_strm X) <= A0 -> A0 < 2 ^ 32 -> ws <= su X ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x3b0)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x480)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 12 = zw ws
    /\ (forall r : reg, reg_in r [9; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG P10 P9 P11 Hai HA0 Hu. open_di HDI. open_hregs HRG. pose proof (Z.mod_pos_bound USEDX (2 ^ 64) ltac:(lia)) as HU64.
  pose proof (ds6p_w_size _ _ _ _ Hsc) as C80. pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. unfold su in Hu.
  run 6%nat [true] [RVal (EVar 37)] [(10, EVar 34%nat); (9, EVar 35%nat); (11, EVar 36%nat)]
    [(34%nat, 2 ^ 63); (35%nat, 2 ^ 64); (37%nat, 2 ^ 31)] [strm; USEDX mod 2 ^ 64; szwrap 32 (cs_avail_in (ds_strm X)); ws] X.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e2_side | idtac "SIDE-E2W" g; fail] end.
  first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-E2W" g end; fail ].
Qed.

Lemma e2_noslide : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 9 = zw (USEDX mod 2 ^ 64)
  -> getr regs 11 = zw (szwrap 32 (cs_avail_in (ds_strm X))) ->
  0 <= cs_avail_in (ds_strm X) <= A0 -> A0 < 2 ^ 32 -> 0 < su X < ws ->
  0 <= ds_strstart X <= ds_window_size X -> ds_window_size X <= 2 * ws -> e2_slide X (su X) = false ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x3b0)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x418)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ getr R 9 = zw (su X) /\ getr R 18 = zw (su X) /\ getr R 11 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [9; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG P10 P9 P11 Hai HA0 Hu Hss Hwsz Hsl. open_di HDI. open_hregs HRG. pose proof (Z.mod_pos_bound USEDX (2 ^ 64) ltac:(lia)) as HU64.
  pose proof (ds6p_w_size _ _ _ _ Hsc) as C80. pose proof (ds6p_strstart _ _ _ _ Hsc) as C172.
  pose proof (DeflStored6p_1.ds6p_window_size _ _ _ _ Hsc) as C104.
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. unfold su in Hu, Hsl |- *.
  unfold e2_slide in Hsl. apply Z.leb_gt in Hsl.
  run 12%nat [false; true] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)] [(10, EVar 34%nat); (9, EVar 35%nat); (11, EVar 36%nat)]
    [(34%nat, 2 ^ 63); (35%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31)]
    [strm; USEDX mod 2 ^ 64; szwrap 32 (cs_avail_in (ds_strm X)); ws; ds_window_size X; ds_strstart X] X.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e2_side | idtac "SIDE-E2N" g; fail] end.
  first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
                  repeat (split; [first [reg1 HR Hfr | let A := fresh "A" in lazymatch goal with |- getr _ ?r = _ =>
                                     symex_reg HR r as A; rewrite A; nf; rewrite ?used_sx; rewrite ?used_zx by lia; f_equal;
                                     repeat first [rewrite (szwrap_small 32) by lia | rewrite Z.mod_small by lia]; reflexivity end]|]);
                  fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-E2N" g end; fail ].
Qed.

Lemma e2_slide_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 9 = zw (USEDX mod 2 ^ 64)
  -> getr regs 11 = zw (szwrap 32 (cs_avail_in (ds_strm X))) ->
  0 <= cs_avail_in (ds_strm X) <= A0 -> A0 < 2 ^ 32 -> 0 < su X < ws ->
  ws <= ds_strstart X <= ds_window_size X -> ds_window_size X <= 2 * ws -> e2_slide X (su X) = true ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x3b0)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_memcpy) : word) M s6p_rom)
    /\ DI m1 M (set_strstart X (ds_strstart X - ws))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ getr R 9 = zw (su X) /\ getr R 18 = zw (su X)
    /\ getr R 10 = zw W /\ getr R 11 = zw (W + ws) /\ getr R 12 = zw (ds_strstart X - ws)
    /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x3f4)) : word)
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG P10 P9 P11 Hai HA0 Hu Hss Hwsz Hsl. open_di HDI. open_hregs HRG. pose proof (Z.mod_pos_bound USEDX (2 ^ 64) ltac:(lia)) as HU64.
  pose proof (ds6p_w_size _ _ _ _ Hsc) as C80. pose proof (ds6p_strstart _ _ _ _ Hsc) as C172.
  pose proof (DeflStored6p_1.ds6p_window_size _ _ _ _ Hsc) as C104. pose proof (ds6p_window _ _ _ _ Hsc) as C96.
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. unfold su in Hu, Hsl |- *.
  unfold e2_slide in Hsl. apply Z.leb_le in Hsl.
  run 20%nat [false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
    [(10, EVar 34%nat); (9, EVar 35%nat); (11, EVar 36%nat)]
    [(34%nat, 2 ^ 63); (35%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31); (40%nat, 2 ^ 63)]
    [strm; USEDX mod 2 ^ 64; szwrap 32 (cs_avail_in (ds_strm X)); ws; ds_window_size X; ds_strstart X; W] X.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e2_side | idtac "SIDE-E2S" g; fail] end.
  clear_aparts. fwd4 [S4Strstart].
  first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|];
                  repeat (split; [first [reg1 HR Hfr | let A := fresh "A" in lazymatch goal with |- getr _ ?r = _ =>
                                     symex_reg HR r as A; rewrite A; nf; rewrite ?used_sx; rewrite ?used_zx by lia; f_equal;
                                     repeat first [rewrite (szwrap_small 32) by lia | rewrite Z.mod_small by lia]; reflexivity end]|]);
                  fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-E2S" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x3f4 (the slide's memcpy returned): matches < 2 ? matches++; strstart < insert ? insert := strstart; on to +0x418 *)
(* ------------------------------------------------------------------ *)

Definition e3_st (X : deflate_state) : deflate_state :=
  let t := if ds_matches X <? 2 then set_matches X (ds_matches X + 1) else X in
  if ds_strstart t <? ds_insert t then set_insert t (ds_strstart t) else t.

Lemma e3_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> 0 <= ds_matches X < 2 ^ 31 -> 0 <= ds_insert X < 2 ^ 31 -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x3f4)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x418)) : word) M s6p_rom)
    /\ DI m1 M (e3_st X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ getr R 11 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG Hmt Hin Hss. open_di HDI. open_hregs HRG.
  pose proof (DeflStored6p_1.ds6p_matches _ _ _ _ Hsc) as C5928. pose proof (ds6p_insert _ _ _ _ Hsc) as C5932.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172.
  unfold e3_st. cbv zeta. destruct (Z.ltb_spec (ds_matches X) 2) as [M2|M2].
  - assert (Ess : ds_strstart (set_matches X (ds_matches X + 1)) = ds_strstart X) by reflexivity.
    assert (Ein' : ds_insert (set_matches X (ds_matches X + 1)) = ds_insert X) by reflexivity.
    rewrite Ess, Ein'. destruct (Z.ltb_spec (ds_strstart X) (ds_insert X)) as [I1|I1].
    + run 14%nat [false; false] [RVal (EVar 34); RVal (EVar 35); RVal (EVar 36)] NoPins
        [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31)] [ds_matches X; ds_insert X; ds_strstart X] X.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E3A" g; fail end.
      clear_aparts. fwd4 [S4Matches; S4Insert].
      first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-E3A" g end; fail ].
    + run 14%nat [false; true] [RVal (EVar 34); RVal (EVar 35); RVal (EVar 36)] NoPins
        [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31)] [ds_matches X; ds_insert X; ds_strstart X] X.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E3B" g; fail end.
      clear_aparts. fwd4 [S4Matches].
      first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-E3B" g end; fail ].
  - destruct (Z.ltb_spec (ds_strstart X) (ds_insert X)) as [I1|I1].
    + run 14%nat [true; false] [RVal (EVar 34); RVal (EVar 35); RVal (EVar 36)] NoPins
        [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31)] [ds_matches X; ds_insert X; ds_strstart X] X.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E3C" g; fail end.
      clear_aparts. fwd4 [S4Insert].
      first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-E3C" g end; fail ].
    + run 14%nat [true; true] [RVal (EVar 34); RVal (EVar 35); RVal (EVar 36)] NoPins
        [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31)] [ds_matches X; ds_insert X; ds_strstart X] X.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E3D" g; fail end.
      first [ solve [ ex2; split; [exact Hms|]; split; [the_DI|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-E3D" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x418: memcpy(window + strstart, next_in - used, used) ret +0x43c (s2 = used, a1 = strstart) *)
(* ------------------------------------------------------------------ *)

Lemma e4_blk : forall regs m1 m X u,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> getr regs 18 = zw u -> getr regs 11 = zw (ds_strstart X) ->
  0 < u -> 0 <= ds_strstart X -> ds_strstart X + u <= 2 * ws -> u <= cs_next_in (ds_strm X) <= arr_len (cs_input (ds_strm X)) ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x418)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_memcpy) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ getr R 18 = zw u /\ getr R 10 = zw (W + ds_strstart X) /\ getr R 11 = zw (INP + cs_next_in (ds_strm X) - u)
    /\ getr R 12 = zw u /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x43c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X u HDI HRG P18 P11 Hu Hss Hsu Hni. open_di HDI. open_hregs HRG.
  pose proof (ds6p_window _ _ _ _ Hsc) as C96. pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_next_in DPImg.psegs _ _ _ _ _ Zs) as CN. rewrite Z.add_0_r in CN. pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  rewrite Ein in Hni.
  run 12%nat NoDirs [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)] [(11, EVar 34%nat); (18, EVar 35%nat)]
    [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63); (38%nat, 2 ^ 63)]
    [ds_strstart X; u; strm; W; INP + cs_next_in (ds_strm X)] X.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E4" g; fail end.
  first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-E4" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x43c (the copy returned; 1.4): strstart += used, insert += MIN(used, w_size - insert), a3 = flush (SP+24),
   block_start := strstart; on to the high_water test (a0 = a1 = strstart) *)
(* ------------------------------------------------------------------ *)

Definition e5_ins (X : deflate_state) (u : Z) : Z := ds_insert X + MIN u (wrap32 (ws - ds_insert X)).
Definition e5_st (X : deflate_state) (u : Z) : deflate_state :=
  set_block_start (set_insert (set_strstart X (ds_strstart X + u)) (e5_ins X u)) (ds_strstart X + u).

Lemma e5a_blk : forall regs m1 m X u ln,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> getr regs 9 = zw u -> 0 < u < 2 ^ 31 -> 0 <= ds_strstart X ->
  ds_strstart X + u < 2 ^ 31 -> 0 <= ds_insert X <= 2 * ws -> 0 <= ds_high_water X < 2 ^ 63 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x43c)) : word) m s6p_rom)
           (mkst R (hw_pc X (ds_strstart X + u)) M s6p_rom)
    /\ DI m1 M (e5_st X u)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ getr R 10 = zw (ds_strstart X + u) /\ getr R 11 = zw (ds_strstart X + u) /\ getr R 13 = zw flush
    /\ (forall r : reg, reg_in r [9; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X u ln HDI HFR HRG P9 Hu Hss Hsu Hin Hhw. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172. pose proof (ds6p_w_size _ _ _ _ Hsc) as C80.
  pose proof (ds6p_insert _ _ _ _ Hsc) as C5932. pose proof (DeflStored6p_1.ds6p_high_water _ _ _ _ Hsc) as C5952.
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. apartF 0%nat 1%nat A01.
  unfold hw_pc, e5_st, e5_ins, MIN.
  (* 1.4 loads: strstart, w_size, insert, flush (a3), high_water; bltu s1, a2 (used < w_size - insert) keeps used;
     bgeu high_water, strstart' skips the store *)
  Local Ltac e5_run d1 d2 X u :=
    run 18%nat [d1; d2] [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 39); RVal (EVar 38)] [(9, EVar 34%nat)]
      [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 63); (39%nat, 6)]
      [u; ds_strstart X; ws; ds_insert X; ds_high_water X; flush] X.
  Local Ltac e5_fin HRG Hms HR Hfr :=
    clear_aparts; fwd4 [S4Strstart; S4Insert; S4BlockStart];
    first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-E5" g end; fail ].
  destruct (Z.le_gt_cases (ds_insert X) ws) as [I0|I0].
  2: { (* insert > w_size: w_size - insert < 0, the count stays *)
    assert (Ew : wrap32 (ws - ds_insert X) = ws - ds_insert X + 2 ^ 32)
      by (rewrite wrap32_mod; symmetry; apply (Z.mod_unique _ _ (-1)); lia).
    rewrite Ew. replace (ws - ds_insert X + 2 ^ 32 <? u) with false by (symmetry; apply Z.ltb_ge; lia).
    destruct (Z.ltb_spec (ds_high_water X) (ds_strstart X + u)) as [T|T].
    - e5_run true false X u.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g =>
        first [ rewrite (szwrap_small 32) by lia;
                rewrite <- (Z.mod_unique (ws - ds_insert X) (2 ^ 64) (-1) (ws - ds_insert X + 2 ^ 64)) by lia; lia
              | rewrite ?Z.mod_small by lia; lia
              | idtac "SIDE-E5C" g; fail ] end.
      e5_fin HRG Hms HR Hfr.
    - e5_run true true X u.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g =>
        first [ rewrite (szwrap_small 32) by lia;
                rewrite <- (Z.mod_unique (ws - ds_insert X) (2 ^ 64) (-1) (ws - ds_insert X + 2 ^ 64)) by lia; lia
              | rewrite ?Z.mod_small by lia; lia
              | idtac "SIDE-E5D" g; fail ] end.
      e5_fin HRG Hms HR Hfr. }
  rewrite wrap32_mod, (Z.mod_small (ws - ds_insert X)) by lia.
  destruct (Z.ltb_spec u (ws - ds_insert X)) as [T0|T0].
  - replace (ws - ds_insert X <? u) with false by (symmetry; apply Z.ltb_ge; lia).
    destruct (Z.ltb_spec (ds_high_water X) (ds_strstart X + u)) as [T|T].
    + e5_run true false X u.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [ rewrite (szwrap_small 32) by lia; rewrite ?Z.mod_small by lia; lia
                                                                                | rewrite ?Z.mod_small by lia; lia | idtac "SIDE-E5A" g; fail ] end.
      e5_fin HRG Hms HR Hfr.
    + e5_run true true X u.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [ rewrite (szwrap_small 32) by lia; rewrite ?Z.mod_small by lia; lia
                                                                                | rewrite ?Z.mod_small by lia; lia | idtac "SIDE-E5B" g; fail ] end.
      e5_fin HRG Hms HR Hfr.
  - replace (if ws - ds_insert X <? u then ws - ds_insert X else u) with (ws - ds_insert X)
      by (destruct (Z.ltb_spec (ws - ds_insert X) u); lia).
    destruct (Z.ltb_spec (ds_high_water X) (ds_strstart X + u)) as [T|T].
    + e5_run false false X u.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [ rewrite (szwrap_small 32) by lia; rewrite ?Z.mod_small by lia; lia
                                                                                | rewrite ?Z.mod_small by lia; lia | idtac "SIDE-E5E" g; fail ] end.
      e5_fin HRG Hms HR Hfr.
    + e5_run false true X u.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [ rewrite (szwrap_small 32) by lia; rewrite ?Z.mod_small by lia; lia
                                                                                | rewrite ?Z.mod_small by lia; lia | idtac "SIDE-E5F" g; fail ] end.
      e5_fin HRG Hms HR Hfr.
Qed.

(* +0x43c -> +0x4c0 *)
Lemma e5_blk : forall regs m1 m X u ln,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> getr regs 9 = zw u -> 0 < u < 2 ^ 31 -> 0 <= ds_strstart X ->
  ds_strstart X + u < 2 ^ 31 -> 0 <= ds_insert X <= 2 * ws -> 0 <= ds_high_water X < 2 ^ 63 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x43c)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x4c0)) : word) M s6p_rom)
    /\ DI m1 M (e9_st (e5_st X u))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ getr R 10 = zw (ds_strstart X + u) /\ getr R 11 = zw (ds_strstart X + u) /\ getr R 13 = zw flush
    /\ (forall r : reg, reg_in r [9; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X u ln HDI HFR HRG P9 Hu Hss Hsu Hin Hhw.
  destruct (e5a_blk regs m1 m X u ln HDI HFR HRG P9 Hu Hss Hsu Hin Hhw)
    as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & A11 & A13 & Hfr1).
  unfold e9_st. change (ds_high_water (e5_st X u)) with (ds_high_water X).
  change (ds_strstart (e5_st X u)) with (ds_strstart X + u).
  revert Hms1. unfold hw_pc. destruct (Z.ltb_spec (ds_high_water X) (ds_strstart X + u)) as [T|T]; intros Hms1.
  - destruct (hw_blk R1 m1 M1 (e5_st X u) (ds_strstart X + u) HDI1 HRG1 A10 ltac:(lia)) as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hfr2).
    exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
    rewrite (Hfr2 10%bv eq_refl), (Hfr2 11%bv eq_refl), (Hfr2 13%bv eq_refl).
    split; [exact A10|]. split; [exact A11|]. split; [exact A13|].
    intros r Hr. rewrite (Hfr2 r eq_refl). exact (Hfr1 r Hr).
  - exists R1, M1. split; [exact Hms1|]. split; [exact HDI1|]. split; [exact HRG1|].
    split; [exact A10|]. split; [exact A11|]. split; [exact A13 | exact Hfr1].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x480 (1.4; used >= w_size): matches := 2, memcpy(window, next_in - w_size, w_size) ret +0x498 *)
(* ------------------------------------------------------------------ *)

Lemma e6_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw ws ->
  ws <= cs_next_in (ds_strm X) <= arr_len (cs_input (ds_strm X)) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x480)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_memcpy) : word) M s6p_rom)
    /\ DI m1 M (set_matches X 2)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ getr R 10 = zw W /\ getr R 11 = zw (INP + cs_next_in (ds_strm X) - ws) /\ getr R 12 = zw ws
    /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x498)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG P10 P12 Hni. open_di HDI. open_hregs HRG.
  pose proof (ds6p_window _ _ _ _ Hsc) as C96. pose proof (zsl_next_in DPImg.psegs _ _ _ _ _ Zs) as CN. rewrite Z.add_0_r in CN.
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. rewrite Ein in Hni.
  run 8%nat NoDirs [RVal (EVar 36); RVal (EVar 37)] [(10, EVar 34%nat); (12, EVar 35%nat)]
    [(34%nat, 2 ^ 63); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63)] [strm; ws; INP + cs_next_in (ds_strm X); W] X.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E6" g; fail end.
  clear_aparts. fwd4 [S4Matches].
  first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-E6" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x498 (1.4; the w_size copy returned): strstart := insert := w_size, a3 = flush (SP+24), block_start := w_size; on
   to the high_water test (a0 = a1 = w_size) *)
(* ------------------------------------------------------------------ *)

Definition e7_st (X : deflate_state) : deflate_state :=
  set_block_start (set_insert (set_strstart X ws) ws) ws.

Lemma e7a_blk : forall regs m1 m X ln,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> 0 <= ds_high_water X < 2 ^ 63 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x498)) : word) m s6p_rom)
           (mkst R (hw_pc X ws) M s6p_rom)
    /\ DI m1 M (e7_st X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ getr R 10 = zw ws /\ getr R 11 = zw ws /\ getr R 13 = zw flush
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln HDI HFR HRG Hhw. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  pose proof (ds6p_w_size _ _ _ _ Hsc) as C80. pose proof (DeflStored6p_1.ds6p_high_water _ _ _ _ Hsc) as C5952.
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. apartF 0%nat 1%nat A01.
  unfold hw_pc, e7_st.
  Local Ltac e7_fin HRG Hms HR Hfr :=
    clear_aparts; fwd4 [S4Strstart; S4Insert; S4BlockStart];
    first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-E7" g end; fail ].
  destruct (Z.ltb_spec (ds_high_water X) ws) as [T|T].
  - run 12%nat [false] [RVal (EVar 34); RVal (EVar 36); RVal (EVar 35)] NoPins [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 6)]
      [ws; ds_high_water X; flush] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [rewrite ?Z.mod_small by lia; lia | idtac "SIDE-E7A" g; fail] end.
    e7_fin HRG Hms HR Hfr.
  - run 12%nat [true] [RVal (EVar 34); RVal (EVar 36); RVal (EVar 35)] NoPins [(34%nat, 2 ^ 31); (35%nat, 2 ^ 63); (36%nat, 6)]
      [ws; ds_high_water X; flush] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [rewrite ?Z.mod_small by lia; lia | idtac "SIDE-E7B" g; fail] end.
    e7_fin HRG Hms HR Hfr.
Qed.

(* +0x498 -> +0x4c0 *)
Lemma e7_blk : forall regs m1 m X ln,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> 0 <= ds_high_water X < 2 ^ 63 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x498)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x4c0)) : word) M s6p_rom)
    /\ DI m1 M (e9_st (e7_st X)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ getr R 10 = zw ws /\ getr R 11 = zw ws /\ getr R 13 = zw flush
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln HDI HFR HRG Hhw.
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  destruct (e7a_blk regs m1 m X ln HDI HFR HRG Hhw) as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & A11 & A13 & Hfr1).
  unfold e9_st. change (ds_high_water (e7_st X)) with (ds_high_water X). change (ds_strstart (e7_st X)) with ws.
  revert Hms1. unfold hw_pc. destruct (Z.ltb_spec (ds_high_water X) ws) as [T|T]; intros Hms1.
  - destruct (hw_blk R1 m1 M1 (e7_st X) ws HDI1 HRG1 A10 ltac:(lia)) as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hfr2).
    exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
    rewrite (Hfr2 10%bv eq_refl), (Hfr2 11%bv eq_refl), (Hfr2 13%bv eq_refl).
    split; [exact A10|]. split; [exact A11|]. split; [exact A13|].
    intros r Hr. rewrite (Hfr2 r eq_refl). exact (Hfr1 r Hr).
  - exists R1, M1. split; [exact Hms1|]. split; [exact HDI1|]. split; [exact HRG1|].
    split; [exact A10|]. split; [exact A11|]. split; [exact A13 | exact Hfr1].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x4c0 (1.4, the join; a0 = strstart, a3 = flush): last (SP+16 == 0) ? +0x4f0 : (flush not in {0, 4} &&
   avail_in == 0 && block_start == strstart) ? return 1 (+0x7a4) : the mid part +0x4f8 *)
(* ------------------------------------------------------------------ *)

Definition e10_ret (X : deflate_state) (lst : bool) : bool :=
  lst || (negb (flush =? 0) && negb (flush =? 4) && (cs_avail_in (ds_strm X) =? 0) && (ds_strstart X =? ds_block_start X)).
Definition e10_pc (X : deflate_state) (lst : bool) : word :=
  if lst then ((waddr! (AddrP.f_deflate_stored + 0x4f0)) : word)
  else if e10_ret X lst then ((waddr! (AddrP.f_deflate_stored + 0x7a4)) : word)
  else ((waddr! (AddrP.f_deflate_stored + 0x4f8)) : word).

Lemma e10_blk : forall regs m1 m X (lst : bool),
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.FRM (if lst then 0 else 1) m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> getr regs 10 = zw (ds_strstart X) -> getr regs 13 = zw flush ->
  0 <= ds_strstart X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> 0 <= ds_block_start X < 2 ^ 63 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x4c0)) : word) m s6p_rom) (mkst R (e10_pc X lst) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R
    /\ (lst = false -> e10_ret X lst = true -> getr R 10 = zw 1)
    /\ (forall r : reg, reg_in r [10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X lst HDI HFR HRG P10 P13 Hss Hai Hbs.
  destruct lst; cbv beta iota in HFR; open_frm HDI HFR; open_di HDI; open_hregs HRG.
  - unfold e10_pc.
    run 4%nat [true] [RVal (EVar 35)] [(10, EVar 34%nat); (13, EVar 36%nat)] [(34%nat, 2 ^ 31); (35%nat, 2); (36%nat, 6)]
      [ds_strstart X; 0; flush] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e10_side | idtac "SIDE-E10L" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [intros Hc; discriminate Hc|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-E10L" g end; fail ].
  - pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in DPImg.psegs _ _ _ _ _ Zs) as C8.
    pose proof (ds6p_block_start _ _ _ _ Hsc) as C152.
    unfold e10_pc, e10_ret. cbn [orb].
    Local Ltac e10_fin_ret HRG Hms HR Hfr :=
      first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [intros _ _; reg1 HR Hfr|]; fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-E10R" g end; fail ].
    Local Ltac e10_fin_mid HRG Hms HR Hfr :=
      first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [intros _ Hc; discriminate Hc|]; fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-E10M" g end; fail ].
    destruct (Z.eq_dec flush 0) as [Fq0|Fq0];
      [rewrite (proj2 (Z.eqb_eq flush 0) Fq0) | rewrite (proj2 (Z.eqb_neq flush 0) Fq0);
       destruct (Z.eq_dec flush 4) as [Fq4|Fq4]; [rewrite (proj2 (Z.eqb_eq flush 4) Fq4) | rewrite (proj2 (Z.eqb_neq flush 4) Fq4)]];
      cbn [negb andb].
    + run 8%nat [false; true] [RVal (EVar 35)] [(10, EVar 34%nat); (13, EVar 36%nat)] [(34%nat, 2 ^ 31); (35%nat, 2); (36%nat, 6)]
        [ds_strstart X; 1; flush] X.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e10_side | idtac "SIDE-E10A" g; fail] end.
      e10_fin_mid HRG Hms HR Hfr.
    + run 8%nat [false; true] [RVal (EVar 35)] [(10, EVar 34%nat); (13, EVar 36%nat)] [(34%nat, 2 ^ 31); (35%nat, 2); (36%nat, 6)]
        [ds_strstart X; 1; flush] X.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e10_side | idtac "SIDE-E10B" g; fail] end.
      e10_fin_mid HRG Hms HR Hfr.
    + destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [A0'|A0']; cbn [andb].
      * destruct (Z.eqb_spec (ds_strstart X) (ds_block_start X)) as [B0|B0].
        -- run 15%nat [false; false; false; false] [RVal (EVar 35); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
             [(10, EVar 34%nat); (13, EVar 36%nat)] [(34%nat, 2 ^ 31); (35%nat, 2); (36%nat, 6); (37%nat, 2 ^ 63); (38%nat, 2 ^ 32); (39%nat, 2 ^ 63)]
             [ds_strstart X; 1; flush; strm; cs_avail_in (ds_strm X); ds_block_start X] X.
           all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e10_side | idtac "SIDE-E10E" g; fail] end.
           e10_fin_ret HRG Hms HR Hfr.
        -- run 15%nat [false; false; false; true] [RVal (EVar 35); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
             [(10, EVar 34%nat); (13, EVar 36%nat)] [(34%nat, 2 ^ 31); (35%nat, 2); (36%nat, 6); (37%nat, 2 ^ 63); (38%nat, 2 ^ 32); (39%nat, 2 ^ 63)]
             [ds_strstart X; 1; flush; strm; cs_avail_in (ds_strm X); ds_block_start X] X.
           all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e10_side | idtac "SIDE-E10D" g; fail] end.
           e10_fin_mid HRG Hms HR Hfr.
      * run 12%nat [false; false; true] [RVal (EVar 35); RVal (EVar 37); RVal (EVar 38)]
          [(10, EVar 34%nat); (13, EVar 36%nat)] [(34%nat, 2 ^ 31); (35%nat, 2); (36%nat, 6); (37%nat, 2 ^ 63); (38%nat, 2 ^ 32)]
          [ds_strstart X; 1; flush; strm; cs_avail_in (ds_strm X)] X.
        all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e10_side | idtac "SIDE-E10C" g; fail] end.
        e10_fin_mid HRG Hms HR Hfr.
Qed.

(* zlib 1.4: deflate_stored's `if (last) s->bi_used = 8;` (`li a1,8; sw a1,16(s7)` at +0x794, s7 = S + 5928): bi_used
   (int, S + 5944) is a junk range of the layout (E1/DSLayout.dsl_upd_bi_used), so the store keeps DI at the same model
   state (E1/BitsLib.BR_st_bi_used; the frame Fd covers the state).         D6U/DeflStored6u_4's lemma, on the P image *)
Lemma DI_st_bi_used : forall m1 m X v, DI m1 m X -> DI m1 (wbytes m (zw (S + 5944)) (Z_to_le_bytes 4 v)) X.
Proof using HH HMB.
  intros m1 m X v (HB & HR & HS3). split.
  - apply (BR_st_bi_used DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc
             (DeflKit6p.Fd S p zp ds sp DSTORED_FRAME6p) mem S p PBL
             (DeflKit6p.BRH_d ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH)); [| exact HB].
    unfold DeflKit6p.Fd, ZRF. apply sub_franges_later; apply sub_franges_here; unfold ds6p_SIZE; lia.
  - split; [eapply (DeflKit6p.RZ_st_S ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH);
            [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia] | exact HS3].
Qed.

(* +0x4f0 (1.4): a0 := 3 (finish_done), on to +0x794: bi_used := 8, to the epilogue +0x7a4 *)
Lemma e10b_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x4f0)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x7a4)) : word) M s6p_rom)
    /\ DI m1 M X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R /\ getr R 10 = zw 3 /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG. pose proof HDI as HDI0. open_di HDI. open_hregs HRG.
  run 6%nat NoDirs NoReads NoPins (@nil (nat * Z)) (@nil Z) X.
  lazymatch type of Hms with msteps _ _ (mkst ?R _ (wbytes ?M0 (zw ?a) (Z_to_le_bytes 4 ?v)) _) =>
    assert (Ea : a = S + 5944) by lia;
    exists R, (wbytes M0 (zw a) (Z_to_le_bytes 4 v)); split; [exact Hms|];
    split; [try rewrite Ea; apply DI_st_bi_used; exact HDI0|] end.
  split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* the two together: +0x4c0 -> return (+0x7a4, a0 = last ? 3 : 1) or the mid part (+0x4f8); the last-block return
   stored bi_used (the memory M) *)
Definition e10_pc2 (X : deflate_state) (lst : bool) : word :=
  if e10_ret X lst then ((waddr! (AddrP.f_deflate_stored + 0x7a4)) : word) else ((waddr! (AddrP.f_deflate_stored + 0x4f8)) : word).

Lemma e10_run : forall regs m1 m X (lst : bool),
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.FRM (if lst then 0 else 1) m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS regs -> getr regs 10 = zw (ds_strstart X) -> getr regs 13 = zw flush ->
  0 <= ds_strstart X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> 0 <= ds_block_start X < 2 ^ 63 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x4c0)) : word) m s6p_rom) (mkst R (e10_pc2 X lst) M s6p_rom)
    /\ DI m1 M X /\ (lst = false -> M = m) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_4.FXG.Walk.HREGS R
    /\ (e10_ret X lst = true -> getr R 10 = zw (if lst then 3 else 1))
    /\ (lst = false -> getr R 11 = getr regs 11)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X lst HDI HFR HRG P10 P13 Hss Hai Hbs.
  destruct (e10_blk regs m1 m X lst HDI HFR HRG P10 P13 Hss Hai Hbs) as (R1 & Hms1 & HRG1 & A10 & Hfr1).
  destruct lst.
  - destruct (e10b_blk R1 m1 m X HDI HRG1) as (R2 & M2 & Hms2 & HDI2 & HRG2 & B10 & Hfr2).
    exists R2, M2. unfold e10_pc2, e10_pc, e10_ret in *. cbn [orb] in *.
    split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [intros Hc; discriminate Hc|].
    split; [exact HRG2|]. split; [intros _; exact B10|]. split; [intros Hc; discriminate Hc|].
    intros r Hr. rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
  - exists R1, m. unfold e10_pc2. unfold e10_pc in Hms1. split; [exact Hms1|]. split; [exact HDI|]. split; [reflexivity|].
    split; [exact HRG1|].
    split; [intros Hr; exact (A10 eq_refl Hr)|]. split; [intros _; exact (Hfr1 11%bv eq_refl)|].
    intros r Hr; apply Hfr1; eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

End Walk.
End FXG.
