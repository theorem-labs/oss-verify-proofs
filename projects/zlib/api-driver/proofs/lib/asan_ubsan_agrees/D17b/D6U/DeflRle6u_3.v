(*           (Part D, unit E, E3 route (iii),           ): deflate_rle on the dsl image (D6U), the tally and flush
   blocks. The match tally (+0x1d8: distance 1, length match_length; then match_length := 0, strstart += ml,
   lookahead -= ml), the literal tally (+0x308), and the loop's FLUSH_BLOCK(s, 0) arms (+0x3fc set-up, the
   block_start / flush_pending returns, +0x478 the avail_out test). Same kit and style as DeflSlow6u_3 /
   DeflHuff6u_1. *)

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
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflSlow6u_5 DeflRle6u_M DeflRle6u_1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* a region none of whose bytes is in the image lies wholly below or above it *)
Lemma img_apart : forall a n,
  (forall x, a <= x < a + n -> IMG6U_LO <= x < IMG6U_HI -> False) -> 0 < n ->
  a + n <= IMG6U_LO \/ IMG6U_HI <= a.
Proof using .
  intros a n H Hn.
  destruct (Z_le_gt_dec (a + n) IMG6U_LO); [left; lia|]. destruct (Z_le_gt_dec IMG6U_HI a); [right; lia|].
  exfalso. apply (H (Z.max a IMG6U_LO)); unfold IMG6U_LO, IMG6U_HI in *; lia.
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
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 128).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DRLE_FRAME6u DRLE_FR6u.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DRLE_FRAME6u DRLE_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DRLE_FRAME6u DRLE_FR6u).

Let HL : ZRH6u DRLE_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (DeflRle6u_1.HREGS S flush sp).
Local Abbreviation HREGS_via3 := (DeflRle6u_1.HREGS_via S flush sp).
Local Abbreviation LOC := (DeflRle6u_1.LOC S sp).
Local Abbreviation HPINS := (DeflRle6u_1.HPINS).
Local Abbreviation HPINST := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflRle6u_1.HPINST).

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

(*      (             , the open-assert method of          's Ifw1          /            , copied text-local): symex_open =
   E1/SymEx2Tac.symex word for word, except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals
   1-5; the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics symex runs
   in those branches, word for word, each followed by this text's run-wrapper tail on its leftovers. A run sentence over a *_open
   wrapper is followed by `5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.` (last goal first). The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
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
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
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
Local Ltac ob_tail := match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
(* ob_fbq: this text's context-free closer of the frame-value bound goals (the last alternative of its side_closer, which
   closes them in the original after every lia has failed over the whole context), tried first (           's ob_fbq) *)
Local Ltac ob_fbq := intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia].
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq];
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
(*     (             ): ob_sc / ob_sok cut at their first step, so each resulting goal gets its own sentence *)
Local Ltac ob_sc_a := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_b := (symex_cbn; symex_auto); ob_tail.
Local Ltac ob_sok_a := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac ob_sok_b :=
  (try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs drCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run_gen_open base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs drCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac run_open fuel dirs rds pinsx vbx pvx X := run_gen_open HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.

Local Ltac runT_open fuel dirs rds pinsx vbx pvx X := run_gen_open HPINST fuel dirs rds pinsx vbx pvx X.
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
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UW := fresh "UW" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1 _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1 _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DRLE_FRAME6u in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DRLE_FRAME6u, DRLE_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in let P19 := fresh "P19" in
  let P20 := fresh "P20" in let P21 := fresh "P21" in let P22 := fresh "P22" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25 & P26 & P27).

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
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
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

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

Local Abbreviation fb_bufp := (DeflSlow6_6_free.fb_bufp p).
Local Abbreviation fb_len := DeflSlow6_6_free.fb_len.

(* ------------------------------------------------------------------ *)
(* +0x308: the literal window[strstart] (_tr_tally_lit, strstart++, lookahead--), then sym_next == sym_end ? *)
(* ------------------------------------------------------------------ *)

Definition rlit_pc (X : deflate_state) : word :=
  if ds_sym_next X + 3 =? ds_sym_end X then ((waddr! (AddrU.f_deflate_rle + 0x3f8)) : word) else ((waddr! (AddrU.f_deflate_rle + 0x8c)) : word).

Lemma rlit_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  0 <= ds_strstart X -> 1 <= ds_lookahead X -> ds_strstart X + ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x304)) : word) m s6u_rom) (mkst R (rlit_pc X) M s6u_rom)
    /\ DI m1 M (rlit_st X)
    /\ HREGS R
    /\ getr R 10 = zw (ds_strstart X + 1)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Hs0 Hl1 Hsl Hsn0 Hsn3 Hse Hwb Hfc.
  open_di HDI. open_hregs HRG.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6u_window _ _ _ _ Hsc) as C96. pose proof (ds6u_strstart _ _ _ _ Hsc) as C172.
  pose proof (ds6u_lookahead _ _ _ _ Hsc) as C180.
  pose proof (ds6u_sym_buf _ _ _ _ Hsc) as C5888. rewrite Elbs in C5888. pose proof (ds6u_sym_end _ _ _ _ Hsc) as C5904.
  pose proof (ds6u_sym_next _ _ _ _ Hsc) as C5900.
  replace (S + 5904) with (S + 5888 + 16) in C5904 by lia. replace (S + 5900) with (S + 5888 + 12) in C5900 by lia.
  pose proof Har as (Cfc & _).
  unfold rlit_pc.
  set (str := ds_strstart X) in *. set (la := ds_lookahead X) in *. set (sn := ds_sym_next X) in *.
  set (c := wb (ds_window X) str).
  assert (Ec : c = arr_get (ds_window X) str) by (subst c; apply wb_get; [intros j Hj; apply Hwb; rewrite <- Lw; exact Hj | rewrite Lw; lia]).
  pose proof (wb_range (ds_window X) str) as Rc. fold c in Rc.
  assert (Ecc : wrap8 c = c) by (rewrite wrap8_mod'; apply Z.mod_small; lia).
  apartF 1%nat 2%nat A12. apartF 1%nat 5%nat A15. apartF 2%nat 5%nat A25.
  Local Ltac rlit_fin HDI Hms HRG HR Hfr X str sn c Ec Ecc Elbs :=
    clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KSymNext; KPb (lbs + sn) 0; KSymNext; KPb (lbs + sn + 1) 0; KSymNext; KPb (lbs + sn + 2) c;
       KFc TL c (arr_get (ds_dyn_ltree_fc X) c + 1); KStrstart; KLookahead];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|];
    split; [ eq_DI; unfold rlit_st, rlit0; rewrite Elbs; subst str sn; rewrite <- Ec; st_close ltac:(rewrite Ecc) |];
    split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (sn + 3) (ds_sym_end X)) as [Hbf|Hnbf].
  - runT_open 80%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false]
      [RVal (EVar 40); RVal (EVar 35); RVal (EVar 37); RVal (EAdd (EVar 38%nat) (EVar 39%nat));
       RVal (EApp1 0%nat (EVar 35)); RVal (EApp1 2%nat (EApp1 0%nat (EVar 35))); RVal (EVar 36); RVal (EVar 41)]
      [(20, EVar 42%nat); (25, EXor (EVar 42%nat) (ELit (-1))); (24, EVar 43%nat)]
      [(35%nat, 65536); (36%nat, 65537); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 63); (41%nat, 2 ^ 18); (42%nat, 2 ^ 63); (43%nat, 2 ^ 63)]
      [str; la; sn; PB; lbs; W; ds_sym_end X; S + 212; S + 5888]
      X. 5: ob_sok_a. 17: ob_sok_b. 16: ob_sok_b. 15: ob_sok_b. 14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 27: ob_sc_b. 26: ob_sc_b. 25: ob_sc_b. 24: ob_sc_b. 23: ob_sc_b. 22: ob_sc_b. 21: ob_sc_b. 20: ob_sc_b. 19: ob_sc_b. 18: ob_sc_b. 17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    all: try (nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close).
    rlit_fin HDI Hms HRG HR Hfr X str sn c Ec Ecc Elbs.
  - runT_open 80%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; true]
      [RVal (EVar 40); RVal (EVar 35); RVal (EVar 37); RVal (EAdd (EVar 38%nat) (EVar 39%nat));
       RVal (EApp1 0%nat (EVar 35)); RVal (EApp1 2%nat (EApp1 0%nat (EVar 35))); RVal (EVar 36); RVal (EVar 41)]
      [(20, EVar 42%nat); (25, EXor (EVar 42%nat) (ELit (-1))); (24, EVar 43%nat)]
      [(35%nat, 65536); (36%nat, 65537); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 63); (41%nat, 2 ^ 18); (42%nat, 2 ^ 63); (43%nat, 2 ^ 63)]
      [str; la; sn; PB; lbs; W; ds_sym_end X; S + 212; S + 5888]
      X. 5: ob_sok_a. 17: ob_sok_b. 16: ob_sok_b. 15: ob_sok_b. 14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 27: ob_sc_b. 26: ob_sc_b. 25: ob_sc_b. 24: ob_sc_b. 23: ob_sc_b. 22: ob_sc_b. 21: ob_sc_b. 20: ob_sc_b. 19: ob_sc_b. 18: ob_sc_b. 17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    all: try (nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close).
    rlit_fin HDI Hms HRG HR Hfr X str sn c Ec Ecc Elbs.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x1d8: the match tally (distance 1, length ml - 3; dyn_ltree[length_code + 257]++, dyn_dtree[dist_code[0]]++), then
   match_length := 0, strstart += ml, lookahead -= ml, and sym_next == sym_end ? *)
(* ------------------------------------------------------------------ *)

Definition rdist_pc (X : deflate_state) : word :=
  if ds_sym_next X + 3 =? ds_sym_end X then ((waddr! (AddrU.f_deflate_rle + 0x3f8)) : word) else ((waddr! (AddrU.f_deflate_rle + 0x8c)) : word).

Lemma rdist_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> LOC m -> getr regs 11 = zw (ds_match_length X) ->
  3 <= ds_match_length X <= 258 -> ds_match_length X <= ds_lookahead X <= 2 * ws -> 0 <= ds_strstart X ->
  ds_strstart X + ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x1d8)) : word) m s6u_rom) (mkst R (rdist_pc X) M s6u_rom)
    /\ DI m1 M (rdist_st X)
    /\ HREGS R
    /\ getr R 10 = zw (ds_strstart X + ds_match_length X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG (L8 & L16) Q11 Hml Hlk Hs0 Hsl Hsn0 Hsn3 Hse Hfc Hfd.
  open_di HDI. open_hregs HRG.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6u_sym_buf _ _ _ _ Hsc) as C5888. rewrite Elbs in C5888.
  pose proof (ds6u_sym_next _ _ _ _ Hsc) as C5900. pose proof (ds6u_sym_end _ _ _ _ Hsc) as C5904.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as C172. pose proof (ds6u_lookahead _ _ _ _ Hsc) as C180.
  pose proof (ds6u_match_length _ _ _ _ Hsc) as C160.
  replace (S + 5904) with (S + 5888 + 16) in C5904 by lia. replace (S + 5900) with (S + 5888 + 12) in C5900 by lia.
  pose proof Har as (Cfc & _ & Cfd & _).
  unfold rdist_pc.
  set (str := ds_strstart X) in *. set (ml := ds_match_length X) in *. set (sn := ds_sym_next X) in *.
  set (lk := ds_lookahead X) in *.
  assert (Hlc : (ml + -3) mod 2 ^ 8 = ml - 3) by (rewrite Z.mod_small by lia; lia).
  assert (Elen : wrap8 (ml - 3) = ml - 3) by (rewrite wrap8_mod'; apply Z.mod_small; lia).
  pose proof (length_code_bound (ml - 3)) as Hcode.
  assert (Edc : arr_get dist_code_a 0 = 0) by reflexivity.
  assert (Edc0 : d_code 0 = arr_get dist_code_a 0) by reflexivity.
  (* the stack locals as 8-byte reads *)
  assert (RDL8 : exists bs, rdn s6u_segs m (zw (SP + 8)) 8 = Some bs /\ bytes_le_to_Z bs = S + 2504).
  { destruct (cell_read_at s6u_segs m (SP + 8) 8 _ _ L8 eq_refl) as (bs & B1 & B2). exists bs. split; [exact B1|].
    rewrite B2. apply Z.mod_small. lia. }
  assert (RDL16 : exists bs, rdn s6u_segs m (zw (SP + 16)) 8 = Some bs /\ bytes_le_to_Z bs = Z.lxor (S + 2504) (-1) mod 2 ^ 64)
    by exact (cell_read_at s6u_segs m (SP + 16) 8 _ _ L16 eq_refl).
  pose proof (Z.mod_pos_bound (Z.lxor (S + 2504) (-1)) (2 ^ 64) ltac:(lia)) as HLR.
  assert (ELN : Z.lxor (S + 2504) (-1) mod 2 ^ 64 = 2 ^ 64 - 1 - (S + 2504)).
  { rewrite lxor_m1. replace (- (S + 2504) - 1) with ((2 ^ 64 - 1 - (S + 2504)) + (-1) * 2 ^ 64) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  unhide HGOT. unhide RODS. unhide RODP.
  pose proof (tab_cell8 s6u_segs m AddrU.d__length_code _ 2 0 got6u_ok ltac:(intros x Hx; apply HGOT; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as G1.
  pose proof (tab_cell8 s6u_segs m AddrU.d__length_code _ 2 1 got6u_ok ltac:(intros x Hx; apply HGOT; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as G2.
  cbn beta in G1, G2. change (0 =? 0) with true in G1. change (1 =? 0) with false in G2. cbv iota in G1. cbv iota in G2.
  replace (AddrU.d__length_code + 8 * 0) with (0 + AddrU.d__length_code) in G1 by reflexivity. replace (AddrU.d__length_code + 8 * 1) with (0 + (addr! (AddrU.d__length_code + 0x8))) in G2 by reflexivity.
  pose proof (mapped_clear_apart m S 5968 AddrU.d__length_code (addr! (AddrU.d__length_code + 0x10)) HGOT MS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as GOTS.
  pose proof (mapped_clear_apart m PB PBL AddrU.d__length_code (addr! (AddrU.d__length_code + 0x10)) HGOT MP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as GOTP.
  clear HGOT.
  assert (RS2 : S + 5968 <= AddrU.d__dist_code \/ (addr! (AddrU.d_base_dist + AddrU.dz_base_dist)) <= S) by (destruct RODS as [RS _]; lia).
  assert (RP2 : PB + PBL <= AddrU.d__dist_code \/ (addr! (AddrU.d_base_dist + AddrU.dz_base_dist)) <= PB) by (destruct RODP as [RP _]; lia).
  assert (GS2 : S + 5968 <= AddrU.d__length_code \/ (addr! (AddrU.d__length_code + 0x10)) <= S) by lia.
  assert (GP2 : PB + PBL <= AddrU.d__length_code \/ (addr! (AddrU.d__length_code + 0x10)) <= PB) by lia.
  clear RODS RODP GOTS GOTP.
  apply hide in RS2. apply hide in RP2. apply hide in GS2. apply hide in GP2.
  apartF 1%nat 5%nat A15. apply hide in A15.
  (* the table / GOT reads make one read region [d__dist_code, a_deflate_fast_1 + 0x10) inside the image: the state, the
     pending buffer and the stack lie outside the image, and the locals' reads make the stack a read region too *)
  assert (IMS : S + 5968 <= IMG6U_LO \/ IMG6U_HI <= S).
  { apply img_apart; [| lia]. intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    apply (DeflKit6u.in_Fd S p zp ds sp DRLE_FRAME6u). lia. }
  assert (IMP : PB + PBL <= IMG6U_LO \/ IMG6U_HI <= PB).
  { pose proof (wf_lbs _ HWF). apply img_apart; [| lia]. intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    apply (DeflKit6u.in_Fd S p zp ds sp DRLE_FRAME6u). lia. }
  unfold IMG6U_LO, IMG6U_HI in IMS, IMP. apply hide in IMS. apply hide in IMP.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. apply hide in A01. apply hide in A05.
  Local Ltac rd_fin HDI Hms HRG HR Hfr X str ml sn Elbs Elen Edc0 :=
    clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KSymNext; KPb (lbs + sn) 1; KSymNext; KPb (lbs + sn + 1) 0; KSymNext; KPb (lbs + sn + 2) (wrap8 (ml - 3));
       KFc TL (arr_get length_code_a (ml - 3) + 257) (arr_get (ds_dyn_ltree_fc X) (arr_get length_code_a (ml - 3) + 257) + 1);
       KFc TD (arr_get dist_code_a 0) (arr_get (ds_dyn_dtree_fc X) (arr_get dist_code_a 0) + 1);
       KMatchLength; KStrstart; KLookahead];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|];
    split;
    [ eq_DI; unfold rdist_st, rdist0; rewrite Elbs, Edc0; subst str ml sn;
      st_close ltac:(first [rewrite Elen | rewrite wrap8_mod'; apply Z.mod_small; lia])
    | split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr] ].
  destruct (Z.eqb_spec (sn + 3) (ds_sym_end X)) as [Hbf|Hnbf].
  - run_gen_open OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflRle6u_3.FXG.Walk.HPINST 140%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false]
      [RVal (EVar 37); RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (EVar 40);
       RVal (EApp1 2%nat (EAdd (EVar 40) (ELit 257))); RVal (EVar 41);
       RVal (EVar 46); RVal (EVar 47); RVal (EApp1 3%nat (EVar 41)); RVal (EVar 36); RVal (EVar 35); RVal (EVar 43); RVal (EVar 44)]
      [(11, EVar 36%nat); (20, EVar 42%nat); (25, EXor (EVar 42%nat) (ELit (-1))); (24, EVar 45%nat)]
      [(35%nat, 65536); (36%nat, 259); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 29); (41%nat, 30);
       (42%nat, 2 ^ 63); (43%nat, 65537); (44%nat, 2 ^ 18); (45%nat, 2 ^ 63); (46%nat, 2 ^ 64); (47%nat, 2 ^ 63)]
      [str; ml; sn; PB; lbs; arr_get length_code_a (ml - 3); arr_get dist_code_a 0; S + 212; lk; ds_sym_end X; S + 5888;
       Z.lxor (S + 2504) (-1) mod 2 ^ 64; S + 2504]
      X. 5: ob_sok_a. 22: ob_sok_b. 21: ob_sok_b. 20: ob_sok_b. 19: ob_sok_b. 18: ob_sok_b. 17: ob_sok_b. 16: ob_sok_b. 15: ob_sok_b. 14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 43: ob_sc_b. 42: ob_sc_b. 41: ob_sc_b. 40: ob_sc_b. 39: ob_sc_b. 38: ob_sc_b. 37: ob_sc_b. 36: ob_sc_b. 35: ob_sc_b. 34: ob_sc_b. 33: ob_sc_b. 32: ob_sc_b. 31: ob_sc_b. 30: ob_sc_b. 29: ob_sc_b. 28: ob_sc_b. 27: ob_sc_b. 26: ob_sc_b. 25: ob_sc_b. 24: ob_sc_b. 23: ob_sc_b. 22: ob_sc_b. 21: ob_sc_b. 20: ob_sc_b. 19: ob_sc_b. 18: ob_sc_b. 17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    all: try (nf; eapply (dist_code_read R6u s6u_segs m trod_ok6u HRT 0); first [reflexivity | cbn [tr_dist_code R6u]; lia]).
    13: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 12: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 11: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 10: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 9: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 8: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 7: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 6: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 5: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 4: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 3: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 2: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 1: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]).
    all: try (rewrite ?Hlc, ?ELN in *; nf; change (2 ^ 3) with 8 in *; zcond_close).
    rd_fin HDI Hms HRG HR Hfr X str ml sn Elbs Elen Edc0.
  - run_gen_open OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflRle6u_3.FXG.Walk.HPINST 140%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; true]
      [RVal (EVar 37); RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (EVar 40);
       RVal (EApp1 2%nat (EAdd (EVar 40) (ELit 257))); RVal (EVar 41);
       RVal (EVar 46); RVal (EVar 47); RVal (EApp1 3%nat (EVar 41)); RVal (EVar 36); RVal (EVar 35); RVal (EVar 43); RVal (EVar 44)]
      [(11, EVar 36%nat); (20, EVar 42%nat); (25, EXor (EVar 42%nat) (ELit (-1))); (24, EVar 45%nat)]
      [(35%nat, 65536); (36%nat, 259); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 29); (41%nat, 30);
       (42%nat, 2 ^ 63); (43%nat, 65537); (44%nat, 2 ^ 18); (45%nat, 2 ^ 63); (46%nat, 2 ^ 64); (47%nat, 2 ^ 63)]
      [str; ml; sn; PB; lbs; arr_get length_code_a (ml - 3); arr_get dist_code_a 0; S + 212; lk; ds_sym_end X; S + 5888;
       Z.lxor (S + 2504) (-1) mod 2 ^ 64; S + 2504]
      X. 5: ob_sok_a. 22: ob_sok_b. 21: ob_sok_b. 20: ob_sok_b. 19: ob_sok_b. 18: ob_sok_b. 17: ob_sok_b. 16: ob_sok_b. 15: ob_sok_b. 14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 43: ob_sc_b. 42: ob_sc_b. 41: ob_sc_b. 40: ob_sc_b. 39: ob_sc_b. 38: ob_sc_b. 37: ob_sc_b. 36: ob_sc_b. 35: ob_sc_b. 34: ob_sc_b. 33: ob_sc_b. 32: ob_sc_b. 31: ob_sc_b. 30: ob_sc_b. 29: ob_sc_b. 28: ob_sc_b. 27: ob_sc_b. 26: ob_sc_b. 25: ob_sc_b. 24: ob_sc_b. 23: ob_sc_b. 22: ob_sc_b. 21: ob_sc_b. 20: ob_sc_b. 19: ob_sc_b. 18: ob_sc_b. 17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    all: try (nf; eapply (dist_code_read R6u s6u_segs m trod_ok6u HRT 0); first [reflexivity | cbn [tr_dist_code R6u]; lia]).
    13: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 12: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 11: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 10: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 9: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 8: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 7: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 6: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 5: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 4: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 3: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 2: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]). 1: try (rewrite ?Hlc, ?ELN in *; first [unhide A15; lia | unhide GP2; lia | unhide GS2; lia | unhide RP2; lia | unhide RS2; lia
                                              | unhide IMS; lia | unhide IMP; lia | unhide A01; lia | unhide A05; lia]).
    all: try (rewrite ?Hlc, ?ELN in *; nf; change (2 ^ 3) with 8 in *; zcond_close).
    rd_fin HDI Hms HRG HR Hfr X str ml sn Elbs Elen Edc0.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x3fc: FLUSH_BLOCK(s, 0) argument set-up, jal _tr_flush_block (ret +0x468) *)
(* ------------------------------------------------------------------ *)

Lemma rfba_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (ds_strstart X) ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x3f8)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f__tr_flush_block) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw (fb_bufp X) /\ getr R 12 = zw (fb_len X) /\ getr R 13 = zw 0
    /\ getr R 1 = ((waddr! (AddrU.f_deflate_rle + 0x464)) : word) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Q10 Hstr Hbs. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_block_start _ _ _ _ Hsc) as C152. pose proof (ds6u_window _ _ _ _ Hsc) as C96.
  destruct (DeflSlow6_6_free.bs_facts (ds_block_start X) ltac:(lia)) as (Hsx & Hw32 & Hbsu).
  pose proof (DeflSlow6_6_free.len_fact (ds_strstart X) (ds_block_start X)) as Hlen.
  pose proof (fb_sovf_ok (ds_strstart X) (ds_block_start X) ltac:(lia) ltac:(lia)) as Hsov.
  pose proof (wrap32_range' (ds_block_start X)) as Hw32r.
  assert (RD152 : exists bs, rdn s6u_segs m (zw (S + 152)) 8 = Some bs /\ bytes_le_to_Z bs = ds_block_start X mod 2 ^ 64)
    by exact (cell_read_at s6u_segs m (S + 152) 8 _ _ C152 eq_refl).
  unfold DeflSlow6_6_free.fb_bufp, DeflSlow6_6_free.fb_len.
  destruct (Z.ltb_spec (ds_block_start X) 0) as [Hneg|Hpos].
  - run_open 20%nat [true; false] [RVal (EVar 36)] [(10, EVar 35%nat)] [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64)]
      [ds_strstart X; ds_block_start X mod 2 ^ 64] X. 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    all: try (rewrite Hsx in *; first [lia | rewrite <- Hsov; reflexivity | rewrite Hsov; reflexivity]).
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat split; reg1 HR Hfr.
  - run_open 20%nat [false; false; false; true] [RVal (EVar 36); RVal (EVar 37)] [(10, EVar 35%nat)]
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64); (37%nat, 2 ^ 63)]
      [ds_strstart X; ds_block_start X mod 2 ^ 64; W] X. 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    all: try (rewrite Hsx in *; first [lia | rewrite <- Hsov; reflexivity | rewrite Hsov; reflexivity]).
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat split; reg1 HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* the three returns from _tr_flush_block: block_start := strstart, jal flush_pending(strm) *)
(* ------------------------------------------------------------------ *)

Lemma rfbb_blk : forall (PC RA : word) regs m1 m X,
  (PC = ((waddr! (AddrU.f_deflate_rle + 0x464)) : word) /\ RA = ((waddr! (AddrU.f_deflate_rle + 0x474)) : word))
  \/ (PC = ((waddr! (AddrU.f_deflate_rle + 0x550)) : word) /\ RA = ((waddr! (AddrU.f_deflate_rle + 0x560)) : word))
  \/ (PC = ((waddr! (AddrU.f_deflate_rle + 0x5bc)) : word) /\ RA = ((waddr! (AddrU.f_deflate_rle + 0x5cc)) : word)) ->
  DI m1 m X -> HREGS regs -> 0 <= ds_strstart X <= 2 * ws ->
  exists R M,
    msteps s6u_segs (mkst regs PC m s6u_rom) (mkst R ((waddr! AddrU.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (set_block_start X (ds_strstart X))
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 1 = RA /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 11]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros PC RA regs m1 m X HPC HDI HRG Hstr. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. replace (S + 0) with S in C0 by lia.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as C172.
  Local Ltac rfbb_fin HDI Hms HRG HR Hfr :=
    clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KBlockStart];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|]; split; [the_DI|];
    split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr.
  destruct HPC as [[-> ->]|[[-> ->]|[-> ->]]].
  all: run 12%nat NoDirs [RVal (EVar 36); RVal (EVar 35)] NoPins [(35%nat, 2 ^ 63); (36%nat, 65537)] [strm; ds_strstart X] X.
  all: rfbb_fin HDI Hms HRG HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x478: back from flush_pending in the loop: strm checks, avail_out == 0 -> return need_more (+0x5d4), else loop *)
(* ------------------------------------------------------------------ *)

Lemma rfbe_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x474)) : word) m s6u_rom)
           (mkst R (DeflSlow6_6_free.avail_pc X ((waddr! (AddrU.f_deflate_rle + 0x5e8)) : word) ((waddr! (AddrU.f_deflate_rle + 0x8c)) : word)) m s6u_rom)
    /\ HREGS R /\ (cs_avail_out (ds_strm X) = 0 -> getr R 10 = zw 0)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Hav. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. replace (S + 0) with S in C0 by lia. pose proof (zsl_avail_out s6u_segs _ _ _ _ _ Zs) as Z32.
  unfold DeflSlow6_6_free.avail_pc. destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
  - rewrite Hz in Z32.
    run_open 10%nat [false; false; false] [RVal (EVar 35); RVal (ELit 0)] NoPins [(35%nat, 2 ^ 63)] [strm] X. 5: ob_sok_a. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros _; reg1 HR Hfr | fr_weak Hfr].
  - pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
    run_open 10%nat [false; false; true] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 2 ^ 63); (36%nat, 2 ^ 32)] [strm; cs_avail_out (ds_strm X)] X. 5: ob_sok_a. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros Hc; exfalso; lia | fr_weak Hfr].
Qed.

End Walk.
End FXG.
