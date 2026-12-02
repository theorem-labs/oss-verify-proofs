(*         (Part D, unit E, E3 route (iii),           ): deflate_stored on the dsl image (D6U), the model's
   deflate_stored_fin after high_water: +0x620 -> {return 0, +0x6b4 -> _tr_stored_block(s, window + block_start, len,
   last) -> +0x720 (block_start += len) -> flush_pending -> +0x740 (last ? bi_used := 8 at +0x748 : ; return last ? 2 :
   0)}. have = MIN(pending_buf_size - (bi_valid + 42) / 8, 65535), min_block = MIN(have, w_size), left = strstart -
   block_start. The cfg [dsCu7] adds three stops inside +0x620 .. +0x6b4 (each clamp its own block). From +0x6e4 s1 holds
   last: [HREGSL]. zlib 1.4 (                  ): flush is read from its spill at 0(sp) (+0x674, +0x6c4), the
   `flush == Z_FINISH` test of +0x684 uses s6 = F4, and the return goes through +0x740 / +0x748 ([m9_blk]).
   Kit from DeflStored6u_1 (                  ). *)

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
(* Register invariant (set by the prologue; zlib 1.4, DeflStored6u_1.HREGS): s0 = S, sp, s5 = S + 5928 (matches;
   insert at 4, bi_valid at 12, bi_used at 16, high_water at 24), s6 = (flush == 4), s7 = used (avail_in at entry, lw:
   sign-extended), s8 = min_block, s9 = (flush <> 0), s10 = 0xffff, s11 = 0xfffe; flush is spilled at 0(sp) *)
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
(* the cfg with three more stops: +0x644 (after the have clamp), +0x668 (after the min_block clamp), +0x670 (the
   left < min_block tests); zlib 1.4: flush_pending returns to +0x740, and +0x748 is the `bi_used := 8` block *)
Definition dsCu7 : cfg :=
  CFG dfFB [] [EVar 1%nat; EVar 35%nat]
      [(addr! (AddrU.f_deflate_stored + 0x620)); (addr! (AddrU.f_deflate_stored + 0x644)); (addr! (AddrU.f_deflate_stored + 0x668));
       (addr! (AddrU.f_deflate_stored + 0x670)); (addr! (AddrU.f_deflate_stored + 0x6b4)); (addr! (AddrU.f_deflate_stored + 0x720));
       (addr! (AddrU.f_deflate_stored + 0x740)); (addr! (AddrU.f_deflate_stored + 0x748)); (addr! (AddrU.f_deflate_stored + 0x750));
       AddrU.f__tr_stored_block; AddrU.f_flush_pending; AddrU.f_memcpy; AddrU.f_read_buf;
       (addr! (AddrU.f_deflate_stored + 0x7b8))] [].

Local Ltac run7_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dsVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: USEDX :: MINB :: NZF :: F4 :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dsCu7 fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run7 fuel dirs rds pinsx vbx pvx X := run7_gen HPINS fuel dirs rds pinsx vbx pvx X.

Ltac di_fwd7_rec M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes _ ?v) =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd7_rec M1 rest;
          lazymatch goal with
          | H1 : DeflKit6u.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | DeflStored6u_4.S4BlockStart => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              end;
              clear H1
          end
      end
  | _ => idtac
  end.
Ltac di_fwd7 M ks := let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd7_rec M ksr.
Local Ltac fwd7 ks := lazymatch goal with H : msteps _ _ (mkst _ _ ?M _) |- _ => di_fwd7 M ks end.

(* from +0x6e4 s1 holds last. zlib 1.4: no register of HREGS is x9 (1.3.1 kept flush in s1), so the pins of the
   last-carrying blocks are HPINS itself *)
Definition HPINS9 : list (Z * expr) := HPINS.
Local Ltac run7L fuel dirs rds pinsx vbx pvx X := run7_gen HPINS fuel dirs rds pinsx vbx pvx X.

Definition HREGSL (R : bvmap 5 word) (lst : Z) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 9 = zw lst /\ getr R 21 = zw (S + 5928) /\ getr R 22 = zw F4
  /\ getr R 23 = zw USEDX /\ getr R 24 = zw MINB /\ getr R 25 = zw NZF /\ getr R 26 = zw 65535 /\ getr R 27 = zw 65534.

Lemma HREGSL_via : forall R R' L lst,
  HREGSL R lst -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 9; 21; 22; 23; 24; 25; 26; 27]%bv = true ->
  HREGSL R' lst.
Proof.
  intros R R' L lst (A8 & A2 & A9 & A21 & A22 & A23 & A24 & A25 & A26 & A27) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X9 & X21 & X22 & X23 & X24 & X25 & X26 & X27 & _).
  unfold HREGSL. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

(* HREGSL = HREGS plus s1 = last *)
Lemma HREGSL_of : forall R lst, HREGS R -> getr R 9 = zw lst -> HREGSL R lst.
Proof.
  intros R lst (A8 & A2 & A21 & A22 & A23 & A24 & A25 & A26 & A27) A9.
  unfold HREGSL. repeat split; assumption.
Qed.
Lemma HREGSL_hregs : forall R lst, HREGSL R lst -> HREGS R.
Proof.
  intros R lst (A8 & A2 & A9 & A21 & A22 & A23 & A24 & A25 & A26 & A27).
  unfold DeflStored6u_1.HREGS. repeat split; assumption.
Qed.

Local Ltac open_hregsL HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P21 := fresh "P21" in let P22 := fresh "P22" in
  let P23 := fresh "P23" in let P24 := fresh "P24" in let P25 := fresh "P25" in let P26 := fresh "P26" in
  let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P21 & P22 & P23 & P24 & P25 & P26 & P27);
  pose proof NZF_rng; pose proof F4_rng.

Local Ltac hregsL_fin HR Hfr := unfold HREGSL; repeat (split; [reg1 HR Hfr|]); reg1 HR Hfr.

(* _1's sub_ovf_ok is exported with _1's section arguments; a local copy *)
Lemma sub_ovf_ok7 : forall a b, 0 <= b -> b <= a -> a < 2 ^ 31 ->
  (if 0 <? b then 1 else 0) = (if szwrap 64 (a - b) <? a then 1 else 0).
Proof.
  intros a b H0 H1 H2. rewrite (szwrap_small 64) by lia.
  destruct (Z.ltb_spec 0 b); destruct (Z.ltb_spec (a - b) a); lia.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x620: have = MIN(pending_buf_size - (bi_valid + 42) / 8, 65535) *)
(* ------------------------------------------------------------------ *)

Definition m6_hh (X : deflate_state) : Z := Z.shiftr (ds_bi_valid X + 42) 3.
Definition m6_h (X : deflate_state) : Z := MIN (ds_pending_buf_size X - m6_hh X) MAX_STORED.

Lemma m6a_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_bi_valid X <= 64 -> 14 <= ds_pending_buf_size X < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x620)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x644)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 11 = zw (m6_h X)
    /\ (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hbv Hpbs. open_di HDI. open_hregs HRG.
  pose proof (ds6u_bi_valid _ _ _ _ Hsc) as C5940. pose proof (ds6u_pbs _ _ _ _ Hsc) as C24.
  assert (Hhh : m6_hh X = (ds_bi_valid X + 42) / 8) by (unfold m6_hh; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (Hhb : 5 <= (ds_bi_valid X + 42) / 8 <= 14) by (split; [apply Z.div_le_lower_bound | apply Z.div_le_upper_bound]; lia).
  unfold m6_h, MIN, MAX_STORED. rewrite Hhh.
  destruct (Z.ltb_spec (ds_pending_buf_size X - (ds_bi_valid X + 42) / 8) 65535) as [T|T].
  2: replace (if 65535 <? ds_pending_buf_size X - (ds_bi_valid X + 42) / 8 then 65535 else ds_pending_buf_size X - (ds_bi_valid X + 42) / 8)
       with 65535 by (destruct (Z.ltb_spec 65535 (ds_pending_buf_size X - (ds_bi_valid X + 42) / 8)); lia).
  1: replace (if 65535 <? ds_pending_buf_size X - (ds_bi_valid X + 42) / 8 then 65535 else ds_pending_buf_size X - (ds_bi_valid X + 42) / 8)
       with (ds_pending_buf_size X - (ds_bi_valid X + 42) / 8) by (destruct (Z.ltb_spec 65535 (ds_pending_buf_size X - (ds_bi_valid X + 42) / 8)); lia).
  - run7 12%nat [true] [RVal (EVar 39); RVal (EVar 40)] NoPins [(39%nat, 65); (40%nat, 2 ^ 31)]
      [ds_bi_valid X; ds_pending_buf_size X] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [change (2 ^ 3) with 8; rewrite Z.mod_small by lia; lia | idtac "SIDE-M6A1" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M6A1" g end; fail ].
  - run7 12%nat [false] [RVal (EVar 39); RVal (EVar 40)] NoPins [(39%nat, 65); (40%nat, 2 ^ 31)]
      [ds_bi_valid X; ds_pending_buf_size X] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [change (2 ^ 3) with 8; rewrite Z.mod_small by lia; lia | idtac "SIDE-M6A2" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M6A2" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x644: left = strstart - block_start (UBSan's overflow check), min_block = MIN(have, w_size) *)
(* ------------------------------------------------------------------ *)

Lemma m6b_blk : forall regs m1 m X h,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (ds_strstart X) -> getr regs 11 = zw h -> 0 <= h < 2 ^ 31 ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x644)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x668)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw (MIN h ws) /\ getr R 12 = zw (ds_block_start X)
    /\ getr R 13 = zw (ds_strstart X - ds_block_start X)
    /\ (forall r : reg, reg_in r [10; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X h HDI HRG P10 P11 Hh Hbs Hss. open_di HDI. open_hregs HRG.
  pose proof (ds6u_block_start _ _ _ _ Hsc) as C152. pose proof (ds6u_w_size _ _ _ _ Hsc) as C80.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  unfold MIN. destruct (Z.ltb_spec ws h) as [T|T].
  - run7 12%nat [false; true] [RVal (EVar 41); RVal (EVar 42)] [(10, EVar 39%nat); (11, EVar 40%nat)]
      [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31)] [ds_strstart X; h; ds_block_start X; ws] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [apply sub_ovf_ok7; lia | idtac "SIDE-M6B1" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M6B1" g end; fail ].
  - run7 12%nat [false; false] [RVal (EVar 41); RVal (EVar 42)] [(10, EVar 39%nat); (11, EVar 40%nat)]
      [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31)] [ds_strstart X; h; ds_block_start X; ws] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [apply sub_ovf_ok7; lia | idtac "SIDE-M6B2" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M6B2" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x668: left >= min_block ? +0x6b4 : +0x670 *)
(* ------------------------------------------------------------------ *)

Definition m6c_pc (mb left : Z) : word :=
  if mb <=? left then ((waddr! (AddrU.f_deflate_stored + 0x6b4)) : word) else ((waddr! (AddrU.f_deflate_stored + 0x670)) : word).

Lemma m6c_blk : forall regs m1 m X mb left,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw mb -> getr regs 13 = zw left -> 0 <= mb < 2 ^ 31 -> 0 <= left < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x668)) : word) m s6u_rom) (mkst R (m6c_pc mb left) m s6u_rom)
    /\ HREGS R /\ getr R 14 = zw left
    /\ (forall r : reg, reg_in r [14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X mb left HDI HRG P10 P13 Hmb Hl. open_di HDI. open_hregs HRG.
  unfold m6c_pc. destruct (Z.leb_spec mb left) as [T|T].
  - run7 4%nat [true] NoReads [(10, EVar 39%nat); (13, EVar 40%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31)] [mb; left] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M6C1" g; fail end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M6C1" g end; fail ].
  - run7 4%nat [false] NoReads [(10, EVar 39%nat); (13, EVar 40%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31)] [mb; left] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M6C2" g; fail end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M6C2" g end; fail ].
Qed.

(* zlib 1.4: the (flush == Z_FINISH || left != 0) test is `or a5,s6,a5` on s6 = F4 (1.3.1: the frame cell's
   flush - 4) *)
Lemma lor_F4_ne : forall l, 0 <= l -> (flush = 4 \/ l <> 0) ->
  Z.lor (if flush =? 4 then 1 else 0) (if 0 <? l then 1 else 0) <> 0.
Proof.
  intros l Hl H. destruct (Z.eq_dec flush 4) as [E|E].
  - rewrite (proj2 (Z.eqb_eq flush 4) E). destruct (0 <? l); vm_compute; discriminate.
  - rewrite (proj2 (Z.eqb_neq flush 4) E). destruct H as [H|H]; [contradiction|].
    replace (0 <? l) with true by (symmetry; apply Z.ltb_lt; lia). vm_compute; discriminate.
Qed.
Lemma lor_F4_eq : forall l, l = 0 -> flush <> 4 ->
  Z.lor (if flush =? 4 then 1 else 0) (if 0 <? l then 1 else 0) = 0.
Proof. intros l Hl H. subst l. rewrite (proj2 (Z.eqb_neq flush 4) H). reflexivity. Qed.

Local Ltac m6d_side :=
  first [ apply lor_F4_ne; [lia | first [left; assumption | right; assumption]]
        | apply lor_F4_eq; [assumption | assumption]
        | lazymatch goal with |- szwrap 32 ?a mod _ <> 0 =>
            let E := fresh in intro E; apply (proj1 (szwrap32_u64_zero a ltac:(lia))) in E; lia end ].

(* ------------------------------------------------------------------ *)
(* +0x670: flush == 0 (read from 0(sp)), (flush != 4 && left == 0), avail_in != 0 or have < left: return 0; else
   +0x6b4 *)
(* ------------------------------------------------------------------ *)

Definition m6d_go (X : deflate_state) (h left : Z) : bool :=
  (negb (left =? 0) || (flush =? 4)) && negb (flush =? 0) && (cs_avail_in (ds_strm X) =? 0) && (left <=? h).
Definition m6d_pc (X : deflate_state) (h left : Z) : word :=
  if m6d_go X h left then ((waddr! (AddrU.f_deflate_stored + 0x6b4)) : word) else ((waddr! (AddrU.f_deflate_stored + 0x750)) : word).

Lemma m6d_blk : forall regs m1 m X h left,
  DI m1 m X -> HREGS regs -> getr regs 13 = zw left -> getr regs 11 = zw h -> 0 <= left < 2 ^ 31 -> 0 <= h < 2 ^ 31 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> cell s6u_segs m SP 8 flush ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x670)) : word) m s6u_rom) (mkst R (m6d_pc X h left) m s6u_rom)
    /\ HREGS R /\ (m6d_go X h left = false -> getr R 10 = zw 0)
    /\ (forall r : reg, reg_in r [10; 15; 16]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X h left HDI HRG P13 P11 Hl Hh Hai CSP. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in s6u_segs _ _ _ _ _ Zs) as C8.
  unfold m6d_pc, m6d_go.
  destruct (Z.eq_dec flush 0) as [F0|F0].
  - rewrite (proj2 (Z.eqb_eq flush 0) F0). replace (flush =? 4) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite !Bool.andb_false_r, Bool.andb_false_l. cbn [negb].
    run7 6%nat [true] [RVal (EVar 34)] [(13, EVar 39%nat); (11, EVar 40%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31)] [left; h] X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m6d_side | idtac "SIDE-M6D1" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [intros _; reg1 HR Hfr|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M6D1" g end; fail ].
  - rewrite (proj2 (Z.eqb_neq flush 0) F0). cbn [negb]. rewrite Bool.andb_true_r.
    destruct (Z.eq_dec flush 4) as [F4|F4]; [rewrite (proj2 (Z.eqb_eq flush 4) F4) | rewrite (proj2 (Z.eqb_neq flush 4) F4)];
      rewrite ?Bool.orb_true_r, ?Bool.orb_false_r.
    + destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0'|A0'];
        [rewrite (proj2 (Z.eqb_eq _ 0) A0') | rewrite (proj2 (Z.eqb_neq _ 0) A0')]; cbn [andb].
      * destruct (Z.leb_spec left h) as [T|T].
        -- run7 20%nat [false; false; false; false; false; false] [RVal (EVar 34); RVal (EVar 41); RVal (EVar 42)]
             [(13, EVar 39%nat); (11, EVar 40%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
             [left; h; strm; cs_avail_in (ds_strm X)] X.
           all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m6d_side | idtac "SIDE-M6D2" g; fail] end.
           first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [discriminate|]; fr_weak Hfr ]
                 | match goal with |- ?g => idtac "FIN-M6D2" g end; fail ].
        -- run7 20%nat [false; false; false; false; false; true] [RVal (EVar 34); RVal (EVar 41); RVal (EVar 42)]
             [(13, EVar 39%nat); (11, EVar 40%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
             [left; h; strm; cs_avail_in (ds_strm X)] X.
           all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m6d_side | idtac "SIDE-M6D3" g; fail] end.
           first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [intros _; reg1 HR Hfr|]; fr_weak Hfr ]
                 | match goal with |- ?g => idtac "FIN-M6D3" g end; fail ].
      * run7 20%nat [false; false; false; false; true] [RVal (EVar 34); RVal (EVar 41); RVal (EVar 42)]
          [(13, EVar 39%nat); (11, EVar 40%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
          [left; h; strm; cs_avail_in (ds_strm X)] X.
        all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m6d_side | idtac "SIDE-M6D4" g; fail] end.
        first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [intros _; reg1 HR Hfr|]; fr_weak Hfr ]
              | match goal with |- ?g => idtac "FIN-M6D4" g end; fail ].
    + destruct (Z.eq_dec left 0) as [L0|L0]; [rewrite (proj2 (Z.eqb_eq left 0) L0) | rewrite (proj2 (Z.eqb_neq left 0) L0)];
        cbn [negb andb orb].
      * run7 10%nat [false; true] [RVal (EVar 34)]
          [(13, EVar 39%nat); (11, EVar 40%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31)]
          [left; h] X.
        all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m6d_side | idtac "SIDE-M6D5" g; fail] end.
        first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [intros _; reg1 HR Hfr|]; fr_weak Hfr ]
              | match goal with |- ?g => idtac "FIN-M6D5" g end; fail ].
      * destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0'|A0'];
          [rewrite (proj2 (Z.eqb_eq _ 0) A0') | rewrite (proj2 (Z.eqb_neq _ 0) A0')]; cbn [andb].
        -- destruct (Z.leb_spec left h) as [T|T].
           ++ run7 20%nat [false; false; false; false; false; false] [RVal (EVar 34); RVal (EVar 41); RVal (EVar 42)]
                [(13, EVar 39%nat); (11, EVar 40%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
                [left; h; strm; cs_avail_in (ds_strm X)] X.
              all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m6d_side | idtac "SIDE-M6D6" g; fail] end.
              first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [discriminate|]; fr_weak Hfr ]
                    | match goal with |- ?g => idtac "FIN-M6D6" g end; fail ].
           ++ run7 20%nat [false; false; false; false; false; true] [RVal (EVar 34); RVal (EVar 41); RVal (EVar 42)]
                [(13, EVar 39%nat); (11, EVar 40%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
                [left; h; strm; cs_avail_in (ds_strm X)] X.
              all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m6d_side | idtac "SIDE-M6D7" g; fail] end.
              first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [intros _; reg1 HR Hfr|]; fr_weak Hfr ]
                    | match goal with |- ?g => idtac "FIN-M6D7" g end; fail ].
        -- run7 20%nat [false; false; false; false; true] [RVal (EVar 34); RVal (EVar 41); RVal (EVar 42)]
             [(13, EVar 39%nat); (11, EVar 40%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
             [left; h; strm; cs_avail_in (ds_strm X)] X.
           all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m6d_side | idtac "SIDE-M6D8" g; fail] end.
           first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [intros _; reg1 HR Hfr|]; fr_weak Hfr ]
                 | match goal with |- ?g => idtac "FIN-M6D8" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x6b4: len = MIN(left, have), last = (flush == 4 && avail_in == 0 && len == left) (zlib 1.4: flush read from
   0(sp) at +0x6c4; the last = 1 test at +0x794),
   _tr_stored_block(s, window + block_start, len, last) ret +0x720 (s1 := last, s2 := len) *)
(* ------------------------------------------------------------------ *)

(* s1 / a3 = last: li 0, or (on the flush == Z_FINISH, avail_in == 0 path) seqz-style sltu / xori *)
Local Ltac lastreg HR r :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  repeat (rewrite (szwrap_small 32) by lia);
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  first [reflexivity | lia | vm_compute; reflexivity].
Local Ltac reg1L HR Hfr := first [ reg1 HR Hfr | lazymatch goal with |- getr _ ?r = _ => lastreg HR r end ].
Local Ltac hregsL_fin7 HR Hfr := unfold HREGSL; repeat (split; [reg1L HR Hfr|]); reg1L HR Hfr.
Local Ltac av_side :=
  lazymatch goal with |- szwrap 32 ?a mod _ <> 0 =>
    let E := fresh in intro E; apply (proj1 (szwrap32_u64_zero a ltac:(lia))) in E; lia end.

Definition m7_len (h left : Z) : Z := MIN left h.
Definition m7_last (X : deflate_state) (h left : Z) : Z :=
  if (flush =? 4) && (cs_avail_in (ds_strm X) =? 0) && (m7_len h left =? left) then 1 else 0.

Lemma m7_blk : forall regs m1 m X h left,
  DI m1 m X -> HREGS regs -> getr regs 11 = zw h -> getr regs 12 = zw (ds_block_start X) -> getr regs 13 = zw left ->
  getr regs 14 = zw left -> 0 <= h < 2 ^ 31 -> 0 <= left < 2 ^ 31 -> 0 <= ds_block_start X -> ds_block_start X + left <= 2 * ws ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> cell s6u_segs m SP 8 flush ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x6b4)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f__tr_stored_block) : word) m s6u_rom)
    /\ HREGSL R (m7_last X h left) /\ getr R 18 = zw (m7_len h left)
    /\ getr R 10 = zw S /\ getr R 11 = zw (W + ds_block_start X) /\ getr R 12 = zw (m7_len h left) /\ getr R 13 = zw (m7_last X h left)
    /\ getr R 1 = ((waddr! (AddrU.f_deflate_stored + 0x720)) : word)
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 13; 14; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X h left HDI HRG P11 P12 P13 P14 Hh Hl Hbs Hbl Hai CSP. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in s6u_segs _ _ _ _ _ Zs) as C8.
  pose proof (ds6u_window _ _ _ _ Hsc) as C96. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  unfold m7_last, m7_len, MIN.
  destruct (Z.ltb_spec h left) as [T|T].
  - replace (h =? left) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Bool.andb_false_r. cbv beta iota.
    destruct (Z.eq_dec flush 4) as [F4|F4].
    + destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0'|A0'].
      * run7 30%nat [true; false; false; false; true; true; false] [RVal (EVar 34); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45)]
          [(11, EVar 39%nat); (12, EVar 40%nat); (13, EVar 41%nat); (14, EVar 42%nat)]
          [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31); (43%nat, 2 ^ 63); (44%nat, 2 ^ 32); (45%nat, 2 ^ 63)]
          [h; ds_block_start X; left; left; strm; cs_avail_in (ds_strm X); W] X.
        all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [av_side | idtac "SIDE-M7A" g; fail] end.
        first [ solve [ ex1; split; [exact Hms|]; split; [hregsL_fin7 HR Hfr|]; repeat (split; [reg1L HR Hfr|]); fr_weak Hfr ]
              | match goal with |- ?g => idtac "FIN-M7A" g end; fail ].
      * run7 30%nat [true; false; false; false; false; false; false] [RVal (EVar 34); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45)]
          [(11, EVar 39%nat); (12, EVar 40%nat); (13, EVar 41%nat); (14, EVar 42%nat)]
          [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31); (43%nat, 2 ^ 63); (44%nat, 2 ^ 32); (45%nat, 2 ^ 63)]
          [h; ds_block_start X; left; left; strm; cs_avail_in (ds_strm X); W] X.
        all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [av_side | idtac "SIDE-M7B" g; fail] end.
        first [ solve [ ex1; split; [exact Hms|]; split; [hregsL_fin7 HR Hfr|]; repeat (split; [reg1L HR Hfr|]); fr_weak Hfr ]
              | match goal with |- ?g => idtac "FIN-M7B" g end; fail ].
    + run7 30%nat [true; true; false; false] [RVal (EVar 34); RVal (EVar 43)]
        [(11, EVar 39%nat); (12, EVar 40%nat); (13, EVar 41%nat); (14, EVar 42%nat)]
        [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31); (43%nat, 2 ^ 63)]
        [h; ds_block_start X; left; left; W] X.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [av_side | idtac "SIDE-M7C" g; fail] end.
      first [ solve [ ex1; split; [exact Hms|]; split; [hregsL_fin7 HR Hfr|]; repeat (split; [reg1L HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-M7C" g end; fail ].
  - rewrite Z.eqb_refl, Bool.andb_true_r.
    destruct (Z.eq_dec flush 4) as [F4|F4]; [rewrite (proj2 (Z.eqb_eq flush 4) F4) | rewrite (proj2 (Z.eqb_neq flush 4) F4)];
      cbn [andb]; cbv beta iota.
    + destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0'|A0'];
        [rewrite (proj2 (Z.eqb_eq _ 0) A0') | rewrite (proj2 (Z.eqb_neq _ 0) A0')]; cbv beta iota.
      * run7 30%nat [false; false; false; false; true; true; false] [RVal (EVar 34); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45)]
          [(11, EVar 39%nat); (12, EVar 40%nat); (13, EVar 41%nat); (14, EVar 42%nat)]
          [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31); (43%nat, 2 ^ 63); (44%nat, 2 ^ 32); (45%nat, 2 ^ 63)]
          [h; ds_block_start X; left; left; strm; cs_avail_in (ds_strm X); W] X.
        all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [av_side | idtac "SIDE-M7D" g; fail] end.
        first [ solve [ ex1; split; [exact Hms|]; split; [hregsL_fin7 HR Hfr|]; repeat (split; [reg1L HR Hfr|]); fr_weak Hfr ]
              | match goal with |- ?g => idtac "FIN-M7D" g end; fail ].
      * run7 30%nat [false; false; false; false; false; false; false] [RVal (EVar 34); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45)]
          [(11, EVar 39%nat); (12, EVar 40%nat); (13, EVar 41%nat); (14, EVar 42%nat)]
          [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31); (43%nat, 2 ^ 63); (44%nat, 2 ^ 32); (45%nat, 2 ^ 63)]
          [h; ds_block_start X; left; left; strm; cs_avail_in (ds_strm X); W] X.
        all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [av_side | idtac "SIDE-M7E" g; fail] end.
        first [ solve [ ex1; split; [exact Hms|]; split; [hregsL_fin7 HR Hfr|]; repeat (split; [reg1L HR Hfr|]); fr_weak Hfr ]
              | match goal with |- ?g => idtac "FIN-M7E" g end; fail ].
    + run7 30%nat [false; true; false; false] [RVal (EVar 34); RVal (EVar 43)]
        [(11, EVar 39%nat); (12, EVar 40%nat); (13, EVar 41%nat); (14, EVar 42%nat)]
        [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31); (43%nat, 2 ^ 63)]
        [h; ds_block_start X; left; left; W] X.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [av_side | idtac "SIDE-M7F" g; fail] end.
      first [ solve [ ex1; split; [exact Hms|]; split; [hregsL_fin7 HR Hfr|]; repeat (split; [reg1L HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-M7F" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x720 (_tr_stored_block returned): block_start += len (UBSan's overflow check), flush_pending(strm) ret +0x740 *)
(* ------------------------------------------------------------------ *)

Lemma m8_blk : forall regs m1 m X len lst,
  DI m1 m X -> HREGSL regs lst -> getr regs 18 = zw len -> 0 <= len < 2 ^ 31 -> 0 <= ds_block_start X < 2 ^ 31 -> 0 <= lst <= 1 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x720)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (set_block_start X (ds_block_start X + len)) /\ HREGSL R lst
    /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrU.f_deflate_stored + 0x740)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X len lst HDI HRG P18 Hlen Hbs Hlst. open_di HDI. open_hregsL HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (ds6u_block_start _ _ _ _ Hsc) as C152.
  run7L 10%nat [false] [RVal (EVar 41); RVal (EVar 42)] [(9, EVar 39%nat); (18, EVar 40%nat)]
    [(39%nat, 2); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)] [lst; len; ds_block_start X; strm] X.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M8" g; fail end.
  clear_aparts. fwd7 [DeflStored6u_4.S4BlockStart].
  first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregsL_fin HR Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-M8" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x740 (flush_pending returned): last ? (a0 = 2; +0x748: bi_used := 8) : a0 = 0 (+0x78c); then the epilogue +0x750.
   zlib 1.4's `if (last) s->bi_used = 8;` (1.3.1 returned from +0x730 with a0 = last << 1) *)
(* ------------------------------------------------------------------ *)

(* DeflStored6u_4.biu_blk over this file's names (the same section arguments) *)
Lemma biu7 : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x748)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x750)) : word) M s6u_rom)
    /\ DI m1 M X /\ HREGS R
    /\ (forall r : reg, reg_in r [11]%bv = false -> getr R r = getr regs r).
Proof.
  first [ exact (DeflStored6u_4.biu_blk ROM mem S p zp ds flush ra sp HH HMB)
        | exact (DeflStored6u_4.biu_blk ROM mem S p zp ds flush ra sp HH) ].
Qed.

Lemma m9_blk : forall regs m1 m X lst,
  DI m1 m X -> HREGSL regs lst -> 0 <= lst <= 1 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x740)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x750)) : word) M s6u_rom)
    /\ DI m1 M X /\ HREGSL R lst /\ getr R 10 = zw (2 * lst)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X lst HDI HRG Hlst. pose proof HDI as HDI0. open_di HDI. open_hregsL HRG.
  assert (E : lst = 0 \/ lst = 1) by lia. destruct E as [E|E]; subst lst.
  - run7L 6%nat [true] NoReads [(9, ELit 0)] NoBounds (@nil Z) X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M9A" g; fail end.
    first [ solve [ ex2; split; [exact Hms|]; split; [exact HDI0|]; split; [hregsL_fin HR Hfr|]; split; [reg1 HR Hfr|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M9A" g end; fail ].
  - run7L 4%nat [false] NoReads [(9, ELit 1)] NoBounds (@nil Z) X.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M9B" g; fail end.
    assert (HRGa : HREGS R) by (apply (HREGSL_hregs R 1); hregsL_fin HR Hfr).
    assert (A10 : getr R 10 = zw 2) by reg1 HR Hfr.
    assert (A9 : getr R 9 = zw 1) by reg1 HR Hfr.
    destruct (biu7 R m1 m X HDI0 HRGa) as (R' & M' & Hms' & HDI' & HRG' & Hfr').
    exists R', M'. split; [eapply msteps_trans; [exact Hms | exact Hms']|].
    split; [exact HDI'|]. split; [apply HREGSL_of; [exact HRG' | rewrite (Hfr' 9%bv eq_refl); exact A9]|].
    split; [rewrite (Hfr' 10%bv eq_refl); exact A10|].
    intros r Hr. rewrite (Hfr' r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
    apply Hfr. eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

End Walk.
End FXG.
