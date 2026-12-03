(*         (Part D, unit E, E3 route (iii),           ): deflate_stored on the dsl image (D6U), the exit part's
   composition +0x35c -> +0x4b0 against the model's deflate_stored_used (the used == 0 / used >= w_size / slide / plain copy
   cases; DeflStored6u_4's blocks and DeflStoredCall6u.call_mcwin for the three window copies). Kit from DeflStored6u_1
   (                  ). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflStored6u_1 DeflStoredCall6u DeflStored6u_4.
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
Local Abbreviation SP := (sp - 112).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DSTORED_FRAME6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).

Let HL : ZRH6u DSTORED_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* ------------------------------------------------------------------ *)
(* Register invariant (set by the prologue): s0 = S, sp, s1 = flush, s6 = S + 5928 (matches; insert at 4, bi_valid at 12,
   high_water at 16), s7 = used (avail_in at entry, lw: sign-extended), s8 = min_block, s9 = 0xffff,
   s10 = (flush <> 4), s11 = flush ^ 4 *)
(* ------------------------------------------------------------------ *)

Local Abbreviation USEDX := (szwrap 32 (cs_avail_in (ds_strm ds))).
Local Abbreviation MINB := (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))).
Local Abbreviation NZF := (if flush =? 0 then 0 else 1).  (* 1.4: s9 = (flush <> Z_NO_FLUSH) *)
Local Abbreviation F4 := (if flush =? 4 then 1 else 0).  (* 1.4: s6 = (flush == Z_FINISH) *)
Local Abbreviation HREGS := (DeflStored6u_1.HREGS S ds flush sp).
Local Abbreviation HREGS_via3 := (DeflStored6u_1.HREGS_via S ds flush sp).
Hypothesis HMB : 0 <= MINB < 32769.
Lemma NZF_rng : 0 <= NZF < 2.
Proof. destruct (flush =? 0); lia. Qed.
Lemma F4_rng : 0 <= F4 < 2.
Proof. destruct (flush =? 4); lia. Qed.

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
      eapply (length_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6u]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6u]; lia]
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
  let pv := constr:(S :: SP :: flush :: USEDX :: MINB :: NZF :: F4 :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dsCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.

Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6u_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6u s6u_segs _ S 5968 trod_ok6u HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6u s6u_segs _ (p_pending_buf p) PBL trod_ok6u HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6u] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UO := fresh "UO" in let UHD2 := fresh "UHD2" in let UPV2 := fresh "UPV2" in let UI := fresh "UI" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1 _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1 _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  pose proof (zrh_HD2 _ _ _ _ _ _ _ HL) as UHD2; pose proof (zrh_PV2 _ _ _ _ _ _ _ HL) as UPV2; pose proof (zrh_I _ _ _ _ _ _ _ HL) as UI;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DSTORED_FRAME6u in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DSTORED_FRAME6u, DSTORED_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P22 := fresh "P22" in let P23 := fresh "P23" in
  let P24 := fresh "P24" in let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P22 & P23 & P24 & P25 & P26 & P27);
  pose proof NZF_rng; pose proof F4_rng.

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
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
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
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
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

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _); unfold DSTORED_FRAME6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.
Hypothesis MEMCPY : memcpy_run6u.

Local Abbreviation A0 := (cs_avail_in (ds_strm ds)).
Local Abbreviation e1_blk := (DeflStored6u_4.e1_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e2_noslide := (DeflStored6u_4.e2_noslide ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e2_slide_blk := (DeflStored6u_4.e2_slide_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e3_blk := (DeflStored6u_4.e3_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e4_blk := (DeflStored6u_4.e4_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e5_blk := (DeflStored6u_4.e5_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e6_blk := (DeflStored6u_4.e6_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e7_blk := (DeflStored6u_4.e7_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e8_blk := (DeflStored6u_4.e8_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e9_blk := (DeflStored6u_4.e9_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation call_mcwin := (DeflStoredCall6u.call_mcwin ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u MEMCPY HH).
Local Abbreviation rdn_input := (DeflStoredCall6u.rdn_input ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u HH).
Local Abbreviation rdn_window := (DeflStoredCall6u.rdn_window ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u HH).
Local Abbreviation e9_st := DeflStored6u_4.e9_st.
Local Abbreviation e3_st := DeflStored6u_4.e3_st.

(* ------------------------------------------------------------------ *)
(* the model's deflate_stored_used, case by case                       *)
(* ------------------------------------------------------------------ *)

(* deflate_stored_used's let-blocks under names (the model's text). Unfolding the model itself and zeta-reducing (or
   letting the unifier compare) its nested lets blows up exponentially; [dsu_split] states the model through these
   names once (reflexivity on the generic statement), after which the three tests on used are syntactic. *)
Definition UWS (s : deflate_state) : deflate_state :=
  let s := set_matches s 2 in
  let st := ds_strm s in
  let s := set_window s (arr_upd (ds_window s) 0 (arr_slice (cs_input st) (cs_next_in st - ds_w_size s) (ds_w_size s))) in
  let s := set_strstart s (ds_w_size s) in
  set_insert s (ds_strstart s).

Definition USLIDE (s : deflate_state) : deflate_state :=
  let s := set_strstart s (ds_strstart s - ds_w_size s) in
  let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s)) in
  let s := if Z.ltb (ds_matches s) 2 then set_matches s (ds_matches s + 1) else s in
  if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s.

Definition UCOPY (s : deflate_state) (used : Z) : deflate_state :=
  let st := ds_strm s in
  let s := set_window s (arr_upd (ds_window s) (ds_strstart s) (arr_slice (cs_input st) (cs_next_in st - used) used)) in
  let s := set_strstart s (ds_strstart s + used) in
  set_insert s (ds_insert s + MIN used (wrap32 (ds_w_size s - ds_insert s))).

Definition SBS (s : deflate_state) : deflate_state := set_block_start s (ds_strstart s).

Definition DSU (s : deflate_state) (used : Z) : deflate_state :=
  e9_st (if negb (Z.eqb used 0) then
           SBS (if Z.leb (ds_w_size s) used then UWS s
                else UCOPY (if Z.leb (ds_window_size s - ds_strstart s) used then USLIDE s else s) used)
         else s).

(* the unifier (reflexivity) hangs comparing the model's let nests; the kernel's lazy conversion at Qed does not *)
Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

Lemma dsu_split : forall s used, deflate_stored_used s used = DSU s (wrap32 (used - cs_avail_in (ds_strm s))).
Proof. intros s used. kref. Qed.

Lemma used_dsu : forall X, 0 <= A0 - cs_avail_in (ds_strm X) < 2 ^ 32 ->
  deflate_stored_used X A0 = DSU X (A0 - cs_avail_in (ds_strm X)).
Proof. intros X H. rewrite dsu_split, wrap32_mod, (Z.mod_small (A0 - cs_avail_in (ds_strm X))) by lia. reflexivity. Qed.

Lemma used_eq_zero : forall X, A0 - cs_avail_in (ds_strm X) = 0 -> deflate_stored_used X A0 = e9_st X.
Proof. intros X H. rewrite used_dsu by lia. rewrite H. kref. Qed.

Lemma used_eq_ws : forall X, A0 - cs_avail_in (ds_strm X) <> 0 -> ds_w_size X <= A0 - cs_avail_in (ds_strm X) ->
  0 <= A0 - cs_avail_in (ds_strm X) < 2 ^ 32 -> deflate_stored_used X A0 = e9_st (SBS (UWS X)).
Proof.
  intros X U0 U1 U2. rewrite used_dsu by lia. unfold DSU.
  rewrite (proj2 (Z.eqb_neq _ 0) U0), (proj2 (Z.leb_le _ _) U1). kref.
Qed.

Lemma used_eq_copy : forall X, A0 - cs_avail_in (ds_strm X) <> 0 -> A0 - cs_avail_in (ds_strm X) < ds_w_size X ->
  0 <= A0 - cs_avail_in (ds_strm X) < 2 ^ 32 -> DeflStored6u_4.e2_slide X (A0 - cs_avail_in (ds_strm X)) = false ->
  deflate_stored_used X A0 = e9_st (SBS (UCOPY X (A0 - cs_avail_in (ds_strm X)))).
Proof.
  intros X U0 U1 U2 Hsl. unfold DeflStored6u_4.e2_slide in Hsl. rewrite used_dsu by lia. unfold DSU.
  rewrite (proj2 (Z.eqb_neq _ 0) U0), (proj2 (Z.leb_gt _ _) U1), Hsl. kref.
Qed.

Lemma used_eq_slide : forall X, A0 - cs_avail_in (ds_strm X) <> 0 -> A0 - cs_avail_in (ds_strm X) < ds_w_size X ->
  0 <= A0 - cs_avail_in (ds_strm X) < 2 ^ 32 -> DeflStored6u_4.e2_slide X (A0 - cs_avail_in (ds_strm X)) = true ->
  deflate_stored_used X A0 = e9_st (SBS (UCOPY (USLIDE X) (A0 - cs_avail_in (ds_strm X)))).
Proof.
  intros X U0 U1 U2 Hsl. unfold DeflStored6u_4.e2_slide in Hsl. rewrite used_dsu by lia. unfold DSU.
  rewrite (proj2 (Z.eqb_neq _ 0) U0), (proj2 (Z.leb_gt _ _) U1), Hsl. kref.
Qed.

(* ------------------------------------------------------------------ *)
(* small model facts                                                   *)
(* ------------------------------------------------------------------ *)

Lemma upd_slice_get : forall (w a : arr) off src n i, 0 <= n -> 0 <= i < arr_len w ->
  arr_get (arr_upd w off (arr_slice a src n)) i = if (off <=? i) && (i <? off + n) then arr_get a (src + (i - off)) else arr_get w i.
Proof.
  intros w a off src n i Hn Hi. rewrite (arr_get_upd _ _ _ _ 0). rewrite arr_slice_length. unfold arr_inb.
  destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.max 0 n)), (Z.ltb_spec i (off + n)), (Z.leb_spec 0 i), (Z.ltb_spec i (arr_len w));
    cbn [andb]; try reflexivity; try lia.
  unfold arr_slice. rewrite arr_slice_nat_nth by lia. f_equal; lia.
Qed.

Lemma blit_get : forall (w a : arr) off src n i, 0 <= n -> 0 <= i < arr_len w ->
  arr_get (arr_blit w off a src n) i = if (off <=? i) && (i <? off + n) then arr_get a (src + (i - off)) else arr_get w i.
Proof.
  intros w a off src n i Hn Hi. rewrite arr_get_blit. unfold arr_inb.
  destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.max 0 n)), (Z.ltb_spec i (off + n)), (Z.leb_spec 0 i), (Z.ltb_spec i (arr_len w));
    cbn [andb]; try reflexivity; lia.
Qed.

Lemma e9_ss : forall X, ds_strstart (e9_st X) = ds_strstart X.
Proof. intros X. unfold DeflStored6u_4.e9_st. destruct (_ <? _); reflexivity. Qed.

Lemma e3_keep : forall {A} (f : deflate_state -> A), (forall X v, f (set_matches X v) = f X) -> (forall X v, f (set_insert X v) = f X) ->
  forall X, f (e3_st X) = f X.
Proof.
  intros A f Hm Hi X. unfold DeflStored6u_4.e3_st. cbv zeta.
  destruct (ds_matches X <? 2); destruct (_ <? _); rewrite ?Hi, ?Hm; reflexivity.
Qed.

Lemma e3_ins : forall X, 0 <= ds_insert X <= 2 * ws -> 0 <= ds_strstart X -> 0 <= ds_insert (e3_st X) <= 2 * ws.
Proof.
  intros X Hi Hs. unfold DeflStored6u_4.e3_st. cbv zeta.
  destruct (ds_matches X <? 2);
    [ destruct (Z.ltb_spec (ds_strstart (set_matches X (ds_matches X + 1))) (ds_insert (set_matches X (ds_matches X + 1))))
    | destruct (Z.ltb_spec (ds_strstart X) (ds_insert X)) ]; cbn [ds_strstart ds_insert set_matches set_insert] in *; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x3e4 -> +0x4b0: the copy of the used bytes, block_start, high_water *)
(* ------------------------------------------------------------------ *)

Lemma copy_run : forall regs m1 m X u,
  DI m1 m X -> HREGS regs -> getr regs 18 = zw u -> getr regs 9 = zw u -> getr regs 11 = zw (ds_strstart X) ->
  0 < u < ws -> 0 <= ds_strstart X -> ds_strstart X + u <= 2 * ws ->
  u <= cs_next_in (ds_strm X) <= arr_len (cs_input (ds_strm X)) ->
  (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256) ->
  0 <= ds_insert X <= 2 * ws -> ds_w_size X = ws -> 0 <= ds_high_water X < 2 ^ 63 ->
  exists R M,
    (msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x3f8)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x4c4)) : word) M s6u_rom)
    /\ DI m1 M (e9_st (SBS (UCOPY X u))) /\ HREGS R /\ getr R 11 = zw (ds_strstart X + u) /\ getr R 19 = getr regs 19)
    /\ K34 regs R.
Proof.
  intros regs m1 m X u HDI HRG P18 P20 P11 Hu Hss0 Hss1 Hni Hib Hins Ews Hhw.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (Lw & _ & _ & Ein & _)) & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof Hni as Hni'. rewrite Ein in Hni'.
  pose proof (zrh_I _ _ _ _ _ _ _ HL) as UI.
  apartF 2%nat 8%nat A28.
  destruct (e4_blk regs m1 m X u HDI HRG P18 P11 ltac:(lia) Hss0 Hss1 Hni) as (R4 & Hms4 & HRG4 & B18 & B10 & B11 & B12 & B1 & Hfr4).
  destruct (call_mcwin R4 m1 m X (ds_strstart X) (INP + cs_next_in (ds_strm X) - u) (arr_get (cs_input (ds_strm X)))
              (cs_next_in (ds_strm X) - u) u ((waddr! (AddrU.f_deflate_stored + 0x440)) : word)
              (arr_upd (ds_window X) (ds_strstart X) (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X) - u) u))
              HDI ltac:(apply ret_ok_even; reflexivity) B1 B10 B11 B12
              ltac:(replace (INP + cs_next_in (ds_strm X) - u) with (INP + (cs_next_in (ds_strm X) - u)) by lia;
                    exact (rdn_input m1 m X (cs_next_in (ds_strm X) - u) u HDI ltac:(lia) ltac:(lia) ltac:(lia)))
              ltac:(lia) ltac:(lia) ltac:(lia) Hss0 ltac:(lia) Hss1
              ltac:(intros j Hj; apply Hib; lia)
              ltac:(rewrite arr_len_upd; reflexivity)
              ltac:(intros i Hi; apply upd_slice_get; lia))
    as (R5 & Hms5 & HDI5 & Hfr5).
  assert (HRG5 : HREGS R5) by (hregs_via HRG4 Hfr5).
  destruct (e5_blk R5 m1 _ _ u HDI5 HRG5 ltac:(rewrite (Hfr5 9%bv eq_refl), (Hfr4 9%bv eq_refl); exact P20) ltac:(lia)
              Hss0 ltac:(change (ds_strstart X + u < 2 ^ 31); lia) Hins)
    as (R6 & M6 & Hms6 & HDI6 & HRG6 & C10 & Hfr6).
  destruct (e8_blk R6 m1 M6 _ (ds_strstart X + u) HDI6 HRG6 C10 ltac:(lia)) as (R8 & M8 & Hms8 & HDI8 & HRG8 & Hfr8).
  destruct (e9_blk R8 m1 M8 _ HDI8 HRG8 Hhw ltac:(change (0 <= ds_strstart X + u < 2 ^ 31); lia))
    as (R9 & M9 & Hms9 & HDI9 & HRG9 & D11 & Hfr9).
  exists R9, M9. split; [| k34_chain].
  split; [eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|];
          eapply msteps_trans; [exact Hms8 | exact Hms9]|].
  split.
  { eapply DI_eqst; [exact HDI9|]. f_equal. unfold SBS, UCOPY, DeflStored6u_4.e5_ins. rewrite <- Ews. kref. }
  split; [exact HRG9|]. split; [exact D11|].
  rewrite (Hfr9 19%bv eq_refl), (Hfr8 19%bv eq_refl), (Hfr6 19%bv eq_refl), (Hfr5 19%bv eq_refl), (Hfr4 19%bv eq_refl). reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x35c -> +0x4b0: deflate_stored_used                               *)
(* ------------------------------------------------------------------ *)

Definition UPRE (X : deflate_state) : Prop :=
  0 <= cs_avail_in (ds_strm X) <= A0 /\ A0 < 2 ^ 32
  /\ ds_window_size X = 2 * ws /\ 0 <= ds_strstart X <= 2 * ws
  /\ A0 - cs_avail_in (ds_strm X) <= cs_next_in (ds_strm X) <= arr_len (cs_input (ds_strm X))
  /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256)
  /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256)
  /\ 0 <= ds_insert X <= 2 * ws /\ 0 <= ds_matches X < 2 ^ 31 /\ 0 <= ds_high_water X < 2 ^ 63.

Lemma used_run : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw strm -> UPRE X ->
  exists R M,
    (msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x370)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x4c4)) : word) M s6u_rom)
    /\ DI m1 M (deflate_stored_used X A0) /\ HREGS R
    /\ getr R 11 = zw (ds_strstart (deflate_stored_used X A0)) /\ getr R 19 = getr regs 19)
    /\ K34 regs R.
Proof.
  intros regs m1 m X HDI HRG P10 (Hai & HA0 & Hwsz & Hss & Hni & Hib & Hwb & Hins & Hmt & Hhw).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (Lw & _ & _ & Ein & _)) & (Ews & _ & _)).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof Hni as Hni'. rewrite Ein in Hni'.
  pose proof (zrh_I _ _ _ _ _ _ _ HL) as UI.
  apartF 2%nat 8%nat A28.
  destruct (e1_blk regs m1 m X HDI HRG P10 Hai HA0) as (R1 & Hms1 & HRG1 & Hu1 & Hfr1).
  destruct (Z.eq_dec (A0 - cs_avail_in (ds_strm X)) 0) as [U0|U0].
  - (* used == 0 *)
    assert (Epc : DeflStored6u_4.e1_pc ds X = ((waddr! (AddrU.f_deflate_stored + 0x4b4)) : word))
      by (unfold DeflStored6u_4.e1_pc, DeflStored6u_4.su; rewrite (proj2 (Z.eqb_eq _ 0) U0); reflexivity).
    rewrite Epc in Hms1. rewrite (used_eq_zero X U0), e9_ss.
    destruct (e9_blk R1 m1 m X HDI HRG1 Hhw ltac:(lia)) as (R9 & M9 & Hms9 & HDI9 & HRG9 & B11 & Hfr9).
    exists R9, M9. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1 | exact Hms9]|]. split; [exact HDI9|]. split; [exact HRG9|].
    split; [exact B11|]. rewrite (Hfr9 19%bv eq_refl), (Hfr1 19%bv eq_refl). reflexivity.
  - destruct (Hu1 U0) as (A10 & A12 & A20). unfold DeflStored6u_4.su in A20.
    destruct (Z.le_gt_cases ws (A0 - cs_avail_in (ds_strm X))) as [U1|U1].
    + (* used >= w_size *)
      assert (Epc : DeflStored6u_4.e1_pc ds X = ((waddr! (AddrU.f_deflate_stored + 0x46c)) : word))
        by (unfold DeflStored6u_4.e1_pc, DeflStored6u_4.su; rewrite (proj2 (Z.eqb_neq _ 0) U0), (proj2 (Z.leb_le _ _) U1); reflexivity).
      rewrite Epc in Hms1.
      destruct (e6_blk R1 m1 m X HDI HRG1 A10 A12 ltac:(lia)) as (R6 & M6 & Hms6 & HDI6 & HRG6 & B10 & B11 & B12 & B1 & Hfr6).
      destruct (call_mcwin R6 m1 M6 (set_matches X 2) 0 (INP + cs_next_in (ds_strm X) - ws) (arr_get (cs_input (ds_strm X)))
                  (cs_next_in (ds_strm X) - ws) ws ((waddr! (AddrU.f_deflate_stored + 0x49c)) : word)
                  (arr_upd (ds_window X) 0 (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X) - ws) ws))
                  HDI6 ltac:(apply ret_ok_even; reflexivity) B1 ltac:(rewrite Z.add_0_r; exact B10) B11 B12
                  ltac:(replace (INP + cs_next_in (ds_strm X) - ws) with (INP + (cs_next_in (ds_strm X) - ws)) by lia;
                        exact (rdn_input m1 M6 (set_matches X 2) (cs_next_in (ds_strm X) - ws) ws HDI6 ltac:(lia) ltac:(lia)
                                 ltac:(change (cs_next_in (ds_strm X) - ws + ws <= arr_len (cs_input (ds_strm X))); lia)))
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  ltac:(intros j Hj; apply Hib; lia)
                  ltac:(rewrite arr_len_upd; reflexivity)
                  ltac:(intros i Hi; apply (upd_slice_get (ds_window X)); lia))
        as (R7 & Hms7 & HDI7 & Hfr7).
      assert (HRG7 : HREGS R7) by (hregs_via HRG6 Hfr7).
      destruct (e7_blk R7 m1 _ _ HDI7 HRG7) as (R8 & M8 & Hms8 & HDI8 & HRG8 & C10 & Hfr8).
      destruct (e8_blk R8 m1 M8 _ ws HDI8 HRG8 C10 ltac:(lia)) as (R9 & M9 & Hms9 & HDI9 & HRG9 & Hfr9).
      destruct (e9_blk R9 m1 M9 _ HDI9 HRG9 Hhw ltac:(change (0 <= ws < 2 ^ 31); lia))
        as (R10 & M10 & Hms10 & HDI10 & HRG10 & D11 & Hfr10).
      rewrite (used_eq_ws X U0 ltac:(rewrite Ews; exact U1) ltac:(lia)), e9_ss.
      exists R10, M10. split; [| k34_chain].
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|];
              eapply msteps_trans; [exact Hms8|]; eapply msteps_trans; [exact Hms9 | exact Hms10]|].
      split; [eapply DI_eqst; [exact HDI10|]; f_equal; unfold SBS, UWS; rewrite <- Ews; kref|].
      split; [exact HRG10|]. split; [change (ds_strstart (SBS (UWS X))) with (ds_w_size X); rewrite Ews; exact D11|].
      rewrite (Hfr10 19%bv eq_refl), (Hfr9 19%bv eq_refl), (Hfr8 19%bv eq_refl), (Hfr7 19%bv eq_refl), (Hfr6 19%bv eq_refl),
        (Hfr1 19%bv eq_refl). reflexivity.
    + (* used < w_size *)
      assert (Epc : DeflStored6u_4.e1_pc ds X = ((waddr! (AddrU.f_deflate_stored + 0x394)) : word))
        by (unfold DeflStored6u_4.e1_pc, DeflStored6u_4.su; rewrite (proj2 (Z.eqb_neq _ 0) U0), (proj2 (Z.leb_gt _ _) U1); reflexivity).
      rewrite Epc in Hms1.
      rewrite (szwrap_small 32) in A20 by lia.
      destruct (DeflStored6u_4.e2_slide X (A0 - cs_avail_in (ds_strm X))) eqn:Hsl.
      * (* the slide, then the copy *)
        pose proof Hsl as Hsl'. unfold DeflStored6u_4.e2_slide in Hsl'. apply Z.leb_le in Hsl'.
        assert (EUS : USLIDE X = e3_st (set_window (set_strstart X (ds_strstart X - ws)) (arr_blit (ds_window X) 0 (ds_window X) ws (ds_strstart X - ws))))
          by (unfold USLIDE, DeflStored6u_4.e3_st; rewrite <- Ews; kref).
        destruct (e2_slide_blk R1 m1 m X _ HDI HRG1 A20 A12 ltac:(lia) ltac:(lia) ltac:(lia) Hsl)
          as (R2 & M2 & Hms2 & HDI2 & HRG2 & B18 & B10 & B11 & B12 & B1 & Hfr2).
        destruct (call_mcwin R2 m1 M2 (set_strstart X (ds_strstart X - ws)) 0 (W + ws) (arr_get (ds_window X)) ws (ds_strstart X - ws)
                    ((waddr! (AddrU.f_deflate_stored + 0x3d4)) : word)
                    (arr_blit (ds_window X) 0 (ds_window X) ws (ds_strstart X - ws))
                    HDI2 ltac:(apply ret_ok_even; reflexivity) B1 ltac:(rewrite Z.add_0_r; exact B10) B11 B12
                    (rdn_window m1 M2 (set_strstart X (ds_strstart X - ws)) ws (ds_strstart X - ws) HDI2 ltac:(lia) ltac:(lia) ltac:(lia))
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(intros j Hj; apply Hwb; lia)
                    ltac:(rewrite arr_len_blit; reflexivity)
                    ltac:(intros i Hi; apply (blit_get (ds_window X)); lia))
          as (R3 & Hms3 & HDI3 & Hfr3).
        assert (HRG3 : HREGS R3) by (hregs_via HRG2 Hfr3).
        destruct (e3_blk R3 m1 _ _ HDI3 HRG3 Hmt ltac:(change (0 <= ds_insert X < 2 ^ 31); lia)
                    ltac:(change (0 <= ds_strstart X - ws < 2 ^ 31); lia))
          as (R4 & M4 & Hms4 & HDI4 & HRG4 & C11 & Hfr4).
        set (Xs := set_window (set_strstart X (ds_strstart X - ws)) (arr_blit (ds_window X) 0 (ds_window X) ws (ds_strstart X - ws))) in *.
        assert (Ess : ds_strstart (e3_st Xs) = ds_strstart X - ws) by (rewrite (e3_keep ds_strstart (fun _ _ => eq_refl) (fun _ _ => eq_refl)); reflexivity).
        assert (Estrm : ds_strm (e3_st Xs) = ds_strm X) by (rewrite (e3_keep ds_strm (fun _ _ => eq_refl) (fun _ _ => eq_refl)); reflexivity).
        assert (Ews' : ds_w_size (e3_st Xs) = ws) by (rewrite (e3_keep ds_w_size (fun _ _ => eq_refl) (fun _ _ => eq_refl)); exact Ews).
        assert (Ehw : ds_high_water (e3_st Xs) = ds_high_water X) by (rewrite (e3_keep ds_high_water (fun _ _ => eq_refl) (fun _ _ => eq_refl)); reflexivity).
        pose proof (e3_ins Xs ltac:(change (0 <= ds_insert X <= 2 * ws); lia) ltac:(change (0 <= ds_strstart X - ws); lia)) as Hins'.
        destruct (copy_run R4 m1 M4 (e3_st Xs) (A0 - cs_avail_in (ds_strm X)) HDI4 HRG4
                    ltac:(rewrite (Hfr4 18%bv eq_refl), (Hfr3 18%bv eq_refl); exact B18)
                    ltac:(rewrite (Hfr4 9%bv eq_refl), (Hfr3 9%bv eq_refl), (Hfr2 9%bv eq_refl); exact A20)
                    ltac:(rewrite Ess; exact C11)
                    ltac:(lia) ltac:(rewrite Ess; lia) ltac:(rewrite Ess; lia) ltac:(rewrite Estrm; lia)
                    ltac:(rewrite Estrm; exact Hib) Hins' Ews' ltac:(rewrite Ehw; exact Hhw))
          as (R5 & M5 & (Hms5 & HDI5 & HRG5 & D11 & D19) & K5).
        rewrite (used_eq_slide X U0 ltac:(rewrite Ews; exact U1) ltac:(lia) Hsl), e9_ss, EUS.
        exists R5, M5. split; [| k34_chain].
        split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
                eapply msteps_trans; [exact Hms4 | exact Hms5]|].
        split; [exact HDI5|]. split; [exact HRG5|]. split; [exact D11|].
        rewrite D19, (Hfr4 19%bv eq_refl), (Hfr3 19%bv eq_refl), (Hfr2 19%bv eq_refl), (Hfr1 19%bv eq_refl). reflexivity.
      * (* no slide: the copy *)
        pose proof Hsl as Hsl'. unfold DeflStored6u_4.e2_slide in Hsl'. apply Z.leb_gt in Hsl'.
        destruct (e2_noslide R1 m1 m X _ HDI HRG1 A20 A12 ltac:(lia) ltac:(lia) ltac:(lia) Hsl)
          as (R2 & Hms2 & HRG2 & B18 & B11 & Hfr2).
        destruct (copy_run R2 m1 m X (A0 - cs_avail_in (ds_strm X)) HDI HRG2 B18
                    ltac:(rewrite (Hfr2 9%bv eq_refl); exact A20) B11
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hib Hins Ews Hhw)
          as (R5 & M5 & (Hms5 & HDI5 & HRG5 & D11 & D19) & K5).
        rewrite (used_eq_copy X U0 ltac:(rewrite Ews; exact U1) ltac:(lia) Hsl), e9_ss.
        exists R5, M5. split; [| k34_chain].
        split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms5]|].
        split; [exact HDI5|]. split; [exact HRG5|]. split; [exact D11|].
        rewrite D19, (Hfr2 19%bv eq_refl), (Hfr1 19%bv eq_refl). reflexivity.
Qed.

End Walk.
End FXG.
