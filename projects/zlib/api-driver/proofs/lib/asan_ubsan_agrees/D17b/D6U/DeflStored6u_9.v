(*         (Part D, unit E, E3 route (iii),           ): deflate_stored on the dsl image (D6U), the model's
   deflate_stored_fin as code: +0x620 -> +0x750 against [FIN2] (deflate_stored_fin's text with its lets under names,
   [fin_split] by the kernel's conversion at Qed): the no-block return (need_more) and the block (+0x6b4 ->
   _tr_stored_block -> +0x720 -> flush_pending -> +0x740, then bi_used := 8 when last, zlib 1.4). Kit from
   DeflStored6u_1 (                  ). *)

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
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2 RefFlushPend1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflStored6u_1 DeflStoredCall6u FlushPend6u DeflStored6u_4 DeflStored6u_7.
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
Hypothesis TFBITS : tr_flush_bits_run6u.

Lemma stored_k48' : DSTORED_FR6u + 48 <= DSTORED_FRAME6u. Proof. unfold DSTORED_FR6u, DSTORED_FRAME6u. lia. Qed.
Lemma stored_fr0' : 0 < DSTORED_FR6u. Proof. unfold DSTORED_FR6u. lia. Qed.

Local Abbreviation call_tsb_g := (DeflStoredCall6u.call_tsb_g ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u MEMCPY HH stored_k48' stored_fr0').
Local Abbreviation call_fp := (FlushPend6u.call_fp ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u HH stored_k48' stored_fr0' MEMCPY TFBITS).
Local Abbreviation m6a_blk := (DeflStored6u_7.m6a_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m6b_blk := (DeflStored6u_7.m6b_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m6c_blk := (DeflStored6u_7.m6c_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m6d_blk := (DeflStored6u_7.m6d_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m7_blk := (DeflStored6u_7.m7_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m8_blk := (DeflStored6u_7.m8_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m9_blk := (DeflStored6u_7.m9_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation HREGSL := (DeflStored6u_7.HREGSL S ds flush sp).
Local Abbreviation HREGSL_via := (DeflStored6u_7.HREGSL_via S ds flush sp).
Local Abbreviation e9_st := DeflStored6u_4.e9_st.
Local Abbreviation m6_h := DeflStored6u_7.m6_h.

(* the unifier (reflexivity) can hang comparing the model's let nests; the kernel's lazy conversion at Qed does not *)
Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

(* ------------------------------------------------------------------ *)
(* deflate_stored_fin through names                                    *)
(* ------------------------------------------------------------------ *)

Definition FLEFT (s : deflate_state) : Z := wrap32 (ds_strstart s - ds_block_start s).
Definition FCOND (s : deflate_state) : bool :=
  (MIN (m6_h s) (ds_w_size s) <=? FLEFT s)
  || ((negb (FLEFT s =? 0) || (flush =? 4)) && negb (flush =? 0) && (cs_avail_in (ds_strm s) =? 0) && (FLEFT s <=? m6_h s)).
Definition FLEN (s : deflate_state) : Z := MIN (FLEFT s) (m6_h s).
Definition FLAST (s : deflate_state) : Z :=
  if (flush =? 4) && (cs_avail_in (ds_strm s) =? 0) && (FLEN s =? FLEFT s) then 1 else 0.
Definition FTSB (s : deflate_state) : deflate_state := tr_stored_block s (Some (ds_block_start s)) (FLEN s) (FLAST s).
Definition FBLK (s : deflate_state) : deflate_state :=
  flush_pending (set_block_start (FTSB s) (ds_block_start (FTSB s) + FLEN s)).
Definition FIN2 (s : deflate_state) : deflate_state * block_state :=
  if FCOND s then (FBLK s, if negb (FLAST s =? 0) then finish_started else need_more) else (s, need_more).

Lemma fin_split : forall s, deflate_stored_fin s flush = FIN2 (e9_st s).
Proof. intros s. kref. Qed.

Lemma keeps_bs : keeps ds_block_start true true.
Proof.
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
    match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.
Lemma tsbg_bs : forall s buf len last, ds_block_start (tr_stored_block s buf len last) = ds_block_start s.
Proof. intros. exact (k_tr_stored_block ds_block_start true true keeps_bs eq_refl s buf len last). Qed.

Lemma code_last : forall l, 0 <= l <= 1 -> bs_code (if negb (l =? 0) then finish_started else need_more) = 2 * l.
Proof. intros l Hl. assert (E : l = 0 \/ l = 1) by lia. destruct E as [->| ->]; reflexivity. Qed.

Lemma flast_rng : forall s, 0 <= FLAST s <= 1.
Proof. intros s. unfold FLAST. destruct (_ && _ && _); lia. Qed.

(* ------------------------------------------------------------------ *)
(* +0x6b4 -> +0x750: the stored block of the fin                       *)
(* ------------------------------------------------------------------ *)

Lemma fin_blk_run : forall regs m1 m Y,
  DI m1 m Y -> HREGS regs -> getr regs 11 = zw (m6_h Y) -> getr regs 12 = zw (ds_block_start Y) ->
  getr regs 13 = zw (FLEFT Y) -> getr regs 14 = zw (FLEFT Y) ->
  0 <= m6_h Y < 2 ^ 31 -> 0 <= FLEFT Y < 2 ^ 31 -> 0 <= ds_block_start Y -> ds_block_start Y + FLEFT Y <= 2 * ws ->
  0 <= cs_avail_in (ds_strm Y) < 2 ^ 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window Y) j < 256) ->
  BINV PBL Y -> ds_pending (FTSB Y) <= PBL ->
  FlushPend6u.fp_pre ds (set_block_start (FTSB Y) (ds_block_start (FTSB Y) + FLEN Y)) ->
  cell s6u_segs m SP 8 flush ->
  exists R M,
    (msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x6b4)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x750)) : word) M s6u_rom)
    /\ DI m1 M (FBLK Y) /\ getr R 10 = zw (2 * FLAST Y) /\ getr R 2 = zw SP)
    /\ K34 regs R.
Proof.
  intros regs m1 m Y HDI HRG P11 P12 P13 P14 Hh Hl Hbs Hbl Hai Hwb HBI Hroom Hfp CSP.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (flast_rng Y) as Hlast.
  assert (Hlen : 0 <= FLEN Y <= FLEFT Y) by (unfold FLEN, MIN; destruct (Z.ltb_spec (m6_h Y) (FLEFT Y)); lia).
  destruct (m7_blk regs m1 m Y (m6_h Y) (FLEFT Y) HDI HRG P11 P12 P13 P14 Hh Hl Hbs Hbl Hai CSP)
    as (R7 & Hms7 & HRG7 & A18 & A10 & A11 & A12 & A13 & A1 & Hfr7).
  pose proof HRG7 as (_ & Q2 & _).
  destruct (call_tsb_g R7 m1 m Y ((waddr! (AddrU.f_deflate_stored + 0x720)) : word) (Some (ds_block_start Y)) (W + ds_block_start Y)
              (FLEN Y) (FLAST Y) HDI ltac:(apply ret_ok_even; reflexivity) HBI Hroom Hlast ltac:(lia)
              ltac:(split; [reflexivity|]; split; [exact Hbs|]; split; [lia | intros j Hj; apply Hwb; lia])
              A10 A11 A12 A13 Q2 A1)
    as (R8 & m8 & Hms8 & HDI8 & _ & Hfr8).
  symex_pc_lit_in Hms8.
  assert (HRG8 : HREGSL R8 (FLAST Y)) by (apply (HREGSL_via _ _ _ _ HRG7 Hfr8); reflexivity).
  destruct (m8_blk R8 m1 m8 (FTSB Y) (FLEN Y) (FLAST Y) HDI8 HRG8 ltac:(rewrite (Hfr8 18%bv eq_refl); exact A18) ltac:(lia)
              ltac:(unfold FTSB; rewrite tsbg_bs; lia) Hlast)
    as (R9 & M9 & Hms9 & HDI9 & HRG9 & B10 & B1 & Hfr9).
  pose proof HRG9 as (_ & Q2' & _).
  destruct (call_fp R9 m1 M9 _ ((waddr! (AddrU.f_deflate_stored + 0x740)) : word) HDI9 B10 Q2' B1 ltac:(apply ret_ok_even; reflexivity) Hfp)
    as (R10 & M10 & Hms10 & HDI10 & C2 & C1 & Hfr10).
  symex_pc_lit_in Hms10.
  assert (HRG10 : HREGSL R10 (FLAST Y)) by (apply (HREGSL_via _ _ _ _ HRG9 Hfr10); reflexivity).
  destruct (m9_blk R10 m1 M10 _ (FLAST Y) HDI10 HRG10 Hlast) as (R11 & M11 & Hms11 & HDI11 & HRG11 & D10 & Hfr11).
  exists R11, M11. split; [| k34_chain].
  split; [eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; eapply msteps_trans; [exact Hms9|];
          eapply msteps_trans; [exact Hms10 | exact Hms11]|].
  split; [exact HDI11|]. split; [exact D10|]. destruct HRG11 as (_ & D2 & _). exact D2.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x620 -> +0x750: deflate_stored_fin after its high_water step      *)
(* ------------------------------------------------------------------ *)

Lemma fin_run : forall regs m1 m Y,
  DI m1 m Y -> HREGS regs -> getr regs 10 = zw (ds_strstart Y) ->
  0 <= ds_bi_valid Y <= 64 -> 14 <= ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= ds_block_start Y <= ds_strstart Y -> ds_strstart Y <= 2 * ws ->
  0 <= cs_avail_in (ds_strm Y) < 2 ^ 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window Y) j < 256) ->
  cell s6u_segs m SP 8 flush ->
  (FCOND Y = true -> BINV PBL Y /\ ds_pending (FTSB Y) <= PBL
                     /\ FlushPend6u.fp_pre ds (set_block_start (FTSB Y) (ds_block_start (FTSB Y) + FLEN Y))) ->
  exists R M,
    (msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x620)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x750)) : word) M s6u_rom)
    /\ DI m1 M (fst (FIN2 Y)) /\ getr R 10 = zw (bs_code (snd (FIN2 Y))) /\ getr R 2 = zw SP)
    /\ K34 regs R.
Proof.
  intros regs m1 m Y HDI HRG P10 Hbv Hpbs Hbs Hss Hai Hwb CSP Hblk.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HDI as (_ & _ & (Ews & _ & _)).
  assert (Hh : 0 <= m6_h Y < 2 ^ 31).
  { unfold DeflStored6u_7.m6_h, DeflStored6u_7.m6_hh, MIN, MAX_STORED. rewrite Z.shiftr_div_pow2 by lia.
    assert (5 <= (ds_bi_valid Y + 42) / 2 ^ 3 <= 14) by (change (2 ^ 3) with 8; split; [apply Z.div_le_lower_bound | apply Z.div_le_upper_bound]; lia).
    destruct (Z.ltb_spec 65535 (ds_pending_buf_size Y - (ds_bi_valid Y + 42) / 2 ^ 3)); lia. }
  assert (EL : FLEFT Y = ds_strstart Y - ds_block_start Y) by (unfold FLEFT; rewrite wrap32_mod, Z.mod_small by lia; reflexivity).
  assert (EFC : FCOND Y = (MIN (m6_h Y) ws <=? ds_strstart Y - ds_block_start Y)
                          || DeflStored6u_7.m6d_go flush Y (m6_h Y) (ds_strstart Y - ds_block_start Y))
    by (unfold FCOND, DeflStored6u_7.m6d_go; rewrite EL, Ews; reflexivity).
  destruct (m6a_blk regs m1 m Y HDI HRG Hbv Hpbs) as (R1 & Hms1 & HRG1 & A11 & Hfr1).
  destruct (m6b_blk R1 m1 m Y (m6_h Y) HDI HRG1 ltac:(rewrite (Hfr1 10%bv eq_refl); exact P10) A11 Hh Hbs ltac:(lia))
    as (R2 & Hms2 & HRG2 & B10 & B12 & B13 & Hfr2).
  assert (Hmb : 0 <= MIN (m6_h Y) ws < 2 ^ 31) by (unfold MIN; destruct (Z.ltb_spec ws (m6_h Y)); lia).
  destruct (m6c_blk R2 m1 m Y (MIN (m6_h Y) ws) (ds_strstart Y - ds_block_start Y) HDI HRG2 B10 B13 Hmb ltac:(lia))
    as (R3 & Hms3 & HRG3 & C14 & Hfr3).
  unfold DeflStored6u_7.m6c_pc in Hms3.
  assert (P11' : getr R3 11 = zw (m6_h Y)) by (rewrite (Hfr3 11%bv eq_refl), (Hfr2 11%bv eq_refl); exact A11).
  assert (P12' : getr R3 12 = zw (ds_block_start Y)) by (rewrite (Hfr3 12%bv eq_refl); exact B12).
  assert (P13' : getr R3 13 = zw (ds_strstart Y - ds_block_start Y)) by (rewrite (Hfr3 13%bv eq_refl); exact B13).
  unfold FIN2. rewrite EFC. revert Hms3.
  destruct (Z.leb_spec (MIN (m6_h Y) ws) (ds_strstart Y - ds_block_start Y)) as [G1|G1]; intros Hms3; cbn [orb fst snd].
  - (* left >= min_block: the block *)
    assert (Hb : FCOND Y = true) by (rewrite EFC; first [reflexivity | rewrite (proj2 (Z.leb_le _ _) G1); reflexivity]).
    destruct (Hblk Hb) as (HBI & Hroom & Hfp).
    destruct (fin_blk_run R3 m1 m Y HDI HRG3 P11' P12' ltac:(rewrite EL; exact P13') ltac:(rewrite EL; exact C14)
                Hh ltac:(rewrite EL; lia) ltac:(lia) ltac:(rewrite EL; lia) Hai Hwb HBI Hroom Hfp CSP)
      as (R & M & (Hms & HDI' & D10 & D2) & K9).
    exists R, M. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms]|].
    split; [exact HDI'|]. split; [rewrite code_last by apply flast_rng; exact D10 | exact D2].
  - destruct (m6d_blk R3 m1 m Y (m6_h Y) (ds_strstart Y - ds_block_start Y) HDI HRG3 P13' P11' ltac:(lia) Hh Hai CSP)
      as (R4 & Hms4 & HRG4 & D10 & Hfr4).
    unfold DeflStored6u_7.m6d_pc in Hms4. revert Hms4 D10.
    destruct (DeflStored6u_7.m6d_go flush Y (m6_h Y) (ds_strstart Y - ds_block_start Y)) eqn:Hgo; intros Hms4 D10; cbn [fst snd].
    + assert (Hb : FCOND Y = true) by (rewrite EFC; first [reflexivity | rewrite Hgo; apply Bool.orb_true_r]).
      destruct (Hblk Hb) as (HBI & Hroom & Hfp).
      destruct (fin_blk_run R4 m1 m Y HDI HRG4 ltac:(rewrite (Hfr4 11%bv eq_refl); exact P11')
                  ltac:(rewrite (Hfr4 12%bv eq_refl); exact P12') ltac:(rewrite (Hfr4 13%bv eq_refl), EL; exact P13')
                  ltac:(rewrite (Hfr4 14%bv eq_refl), EL; exact C14)
                  Hh ltac:(rewrite EL; lia) ltac:(lia) ltac:(rewrite EL; lia) Hai Hwb HBI Hroom Hfp CSP)
        as (R & M & (Hms & HDI' & D10' & D2) & K9).
      exists R, M. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
                           eapply msteps_trans; [exact Hms4 | exact Hms]|].
      split; [exact HDI'|]. split; [rewrite code_last by apply flast_rng; exact D10' | exact D2].
    + exists R4, m. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      split; [exact HDI|]. split; [exact (D10 eq_refl)|]. destruct HRG4 as (_ & D2 & _). exact D2.
Qed.

End Walk.
End FXG.
