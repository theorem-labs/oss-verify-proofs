(*           (Part D, unit E, E3 route (iii),           ): deflate_rle on the dsl image (D6U), the run scan.
   One turn of the 8-way unrolled scan at +0x124 against the model's [rle_cmpk 8] ([it_blk]), the scan loop by fuel
   against [rle_cmp_loop] ([scan_loop]), and the run-length / lookahead cap / match_length store at +0x1bc
   ([mlen_blk]). Same kit and style as DeflRle6u_1. *)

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

(* a successful rle_cmpk n advances scan by n *)
Lemma rle_cmpk_ok : forall n w prev scan sc, rle_cmpk n w prev scan = (sc, true) -> sc = scan + Z.of_nat n.
Proof using .
  induction n as [|n IH]; intros w prev scan sc H; cbn [rle_cmpk] in H.
  - injection H as <-. lia.
  - destruct (Z.eqb prev (arr_get w (scan + 1))); [| discriminate H].
    apply IH in H. lia.
Qed.

Lemma rle_cmp_loop_S : forall f w prev scan strend,
  rle_cmp_loop (S f) w prev scan strend
  = let '(sc, ok) := rle_cmpk 8%nat w prev scan in
    if ok && (sc <? strend) then rle_cmp_loop f w prev sc strend else sc.
Proof using . reflexivity. Qed.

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
Local Abbreviation HPINS := (DeflRle6u_1.HPINS).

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
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UW := fresh "UW" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1 _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DRLE_FRAME6u in Hsp, MF.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in let P19 := fresh "P19" in
  let P20 := fresh "P20" in let P21 := fresh "P21" in let P22 := fresh "P22" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25 & P26 & P27).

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

Local Ltac eq_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* ------------------------------------------------------------------ *)
(* +0x124: one turn of the scan: 8 bytes window[strstart + 8k + 3 ..] against prev; on to the next turn (a4 += 8) while
   the run lasts and 8k + 2 < 250, else to +0x1bc with a6 = window + scan *)
(* ------------------------------------------------------------------ *)

Definition it_res (X : deflate_state) (prev k : Z) : Z * bool :=
  rle_cmpk 8%nat (ds_window X) prev (ds_strstart X + 2 + 8 * k).

(* the scan turn's reads (byte j at window + strstart + 8k + 3 + j), pins (a1 = window + strstart, a2 = a1 + 258,
   a3 = prev, a4 = 8k) and bounds, over the variables [strstart; window; prev; 8k] *)
Local Abbreviation RB j := (RVal (EApp1 0%nat (EAdd (EAdd (EVar 35) (EVar 38)) (ELit j)))).
Definition IT_PINS : list (Z * expr) :=
  [(11, EAdd (EVar 36%nat) (EVar 35%nat)); (12, EAdd (EAdd (EVar 36%nat) (EVar 35%nat)) (ELit 258)); (13, EVar 37%nat); (14, EVar 38%nat)].
Definition IT_VB : bounds := [(35%nat, 65536); (36%nat, 2 ^ 63); (37%nat, 256); (38%nat, 249)].

(*     (        ): Local Ltacs of it_blk's proof, moved here once (the copies below use them) *)
  Local Ltac it_side E3 E4 E5 E6 E7 E8 E9 E10 :=
    try (nf; rewrite ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10; first [lia | zcond_close]).
  Local Ltac it_fin Hms HRG HR Hfr :=
    ex1; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [fr_weak Hfr|];
    cbn [fst snd andb]; split; [exact Hms|]; first [split; reg1 HR Hfr | reg1 HR Hfr].
(*     (        ): it_blk, case group 1 of 4 (premise: its case predicate); the original proof with the
   other groups' leaves closed by the premise *)
Lemma it_blk_r30_1 : forall regs m1 m X prev k,
  (~ (prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 5) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 6) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 7))) ->
  DI m1 m X -> HREGS regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 11 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 13 = zw prev ->
  getr regs 14 = zw (8 * k) ->
  exists R,
    HREGS R /\ getr R 12 = zw (W + ds_strstart X + 258) /\ getr R 13 = zw prev
    /\ (forall r : reg, reg_in r [11; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r)
    /\ (if snd (it_res X prev k) && (fst (it_res X prev k) <? ds_strstart X + 258)
        then msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom)
             /\ getr R 11 = zw (W + ds_strstart X) /\ getr R 14 = zw (8 * (k + 1))
        else msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x1bc)) : word) m s6u_rom)
             /\ getr R 16 = zw (W + fst (it_res X prev k))).
Proof using HL HWF.
  intros regs m1 m X prev k R30P HDI HRG Hk Hs1 Hs258 Hpv Hwb Q11 Q12 Q13 Q14. open_di HDI. open_hregs HRG.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. unfold MAX_MATCH in Hs258.
  set (str := ds_strstart X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  assert (E3 : wb (ds_window X) (str + 8 * k + 3) = arr_get (ds_window X) (str + 8 * k + 3)) by (apply Ewb; lia).
  assert (E4 : wb (ds_window X) (str + 8 * k + 4) = arr_get (ds_window X) (str + 8 * k + 4)) by (apply Ewb; lia).
  assert (E5 : wb (ds_window X) (str + 8 * k + 5) = arr_get (ds_window X) (str + 8 * k + 5)) by (apply Ewb; lia).
  assert (E6 : wb (ds_window X) (str + 8 * k + 6) = arr_get (ds_window X) (str + 8 * k + 6)) by (apply Ewb; lia).
  assert (E7 : wb (ds_window X) (str + 8 * k + 7) = arr_get (ds_window X) (str + 8 * k + 7)) by (apply Ewb; lia).
  assert (E8 : wb (ds_window X) (str + 8 * k + 8) = arr_get (ds_window X) (str + 8 * k + 8)) by (apply Ewb; lia).
  assert (E9 : wb (ds_window X) (str + 8 * k + 9) = arr_get (ds_window X) (str + 8 * k + 9)) by (apply Ewb; lia).
  assert (E10 : wb (ds_window X) (str + 8 * k + 10) = arr_get (ds_window X) (str + 8 * k + 10)) by (apply Ewb; lia).
  unfold it_res. fold str. cbn [rle_cmpk].
  replace (str + 2 + 8 * k + 1) with (str + 8 * k + 3) by lia.
  replace (str + 8 * k + 3 + 1) with (str + 8 * k + 4) by lia.
  replace (str + 8 * k + 4 + 1) with (str + 8 * k + 5) by lia.
  replace (str + 8 * k + 5 + 1) with (str + 8 * k + 6) by lia.
  replace (str + 8 * k + 6 + 1) with (str + 8 * k + 7) by lia.
  replace (str + 8 * k + 7 + 1) with (str + 8 * k + 8) by lia.
  replace (str + 8 * k + 8 + 1) with (str + 8 * k + 9) by lia.
  replace (str + 8 * k + 9 + 1) with (str + 8 * k + 10) by lia.
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 3))) as [Q3|Q3].
  2: { run_open 30%nat [false; true] [RB 3] IT_PINS IT_VB [str; W; prev; 8 * k] X. 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
       all: it_side E3 E4 E5 E6 E7 E8 E9 E10. it_fin Hms HRG HR Hfr. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 4))) as [Q4|Q4].
  2: { run_open 30%nat [false; false; false; true] [RB 3; RB 4] IT_PINS IT_VB [str; W; prev; 8 * k] X. 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
       all: it_side E3 E4 E5 E6 E7 E8 E9 E10. it_fin Hms HRG HR Hfr. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 5))) as [Q5|Q5].
  2: { run_open 40%nat [false; false; false; false; false; true] [RB 3; RB 4; RB 5] IT_PINS IT_VB [str; W; prev; 8 * k] X. 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
       all: it_side E3 E4 E5 E6 E7 E8 E9 E10. it_fin Hms HRG HR Hfr. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 6))) as [Q6|Q6].
  2: { run_open 40%nat [false; false; false; false; false; false; false; true] [RB 3; RB 4; RB 5; RB 6] IT_PINS IT_VB [str; W; prev; 8 * k] X. 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
       all: it_side E3 E4 E5 E6 E7 E8 E9 E10. it_fin Hms HRG HR Hfr. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 7))) as [Q7|Q7].
  2: { run_open 50%nat [false; false; false; false; false; false; false; false; false; true] [RB 3; RB 4; RB 5; RB 6; RB 7] IT_PINS IT_VB
         [str; W; prev; 8 * k] X. 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
       all: it_side E3 E4 E5 E6 E7 E8 E9 E10. it_fin Hms HRG HR Hfr. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 8))) as [Q8|Q8].
  2: { exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7 Q8; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 9))) as [Q9|Q9].
  2: { exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7 Q8 Q9; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 10))) as [Q10|Q10].
  2: { exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10; tauto. }
  (* the run lasted 8 bytes: expose the bound test before splitting on it *)
  cbn [fst snd andb].
  destruct (Z.ltb_spec (str + 8 * k + 10) (str + 258)) as [Hlt|Hge].
  - exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Hlt; first [ tauto | lia ].
  - exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Hge; first [ tauto | lia ].
Qed.

(*     (        ): it_blk, case group 2 of 4 (premise: its case predicate); the original proof with the
   other groups' leaves closed by the premise *)
Lemma it_blk_r30_2 : forall regs m1 m X prev k,
  ((prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 5) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 6) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 7)) /\ ~ (prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 8) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 9) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 10))) ->
  DI m1 m X -> HREGS regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 11 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 13 = zw prev ->
  getr regs 14 = zw (8 * k) ->
  exists R,
    HREGS R /\ getr R 12 = zw (W + ds_strstart X + 258) /\ getr R 13 = zw prev
    /\ (forall r : reg, reg_in r [11; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r)
    /\ (if snd (it_res X prev k) && (fst (it_res X prev k) <? ds_strstart X + 258)
        then msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom)
             /\ getr R 11 = zw (W + ds_strstart X) /\ getr R 14 = zw (8 * (k + 1))
        else msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x1bc)) : word) m s6u_rom)
             /\ getr R 16 = zw (W + fst (it_res X prev k))).
Proof using HL HWF.
  intros regs m1 m X prev k R30P HDI HRG Hk Hs1 Hs258 Hpv Hwb Q11 Q12 Q13 Q14. open_di HDI. open_hregs HRG.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. unfold MAX_MATCH in Hs258.
  set (str := ds_strstart X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  assert (E3 : wb (ds_window X) (str + 8 * k + 3) = arr_get (ds_window X) (str + 8 * k + 3)) by (apply Ewb; lia).
  assert (E4 : wb (ds_window X) (str + 8 * k + 4) = arr_get (ds_window X) (str + 8 * k + 4)) by (apply Ewb; lia).
  assert (E5 : wb (ds_window X) (str + 8 * k + 5) = arr_get (ds_window X) (str + 8 * k + 5)) by (apply Ewb; lia).
  assert (E6 : wb (ds_window X) (str + 8 * k + 6) = arr_get (ds_window X) (str + 8 * k + 6)) by (apply Ewb; lia).
  assert (E7 : wb (ds_window X) (str + 8 * k + 7) = arr_get (ds_window X) (str + 8 * k + 7)) by (apply Ewb; lia).
  assert (E8 : wb (ds_window X) (str + 8 * k + 8) = arr_get (ds_window X) (str + 8 * k + 8)) by (apply Ewb; lia).
  assert (E9 : wb (ds_window X) (str + 8 * k + 9) = arr_get (ds_window X) (str + 8 * k + 9)) by (apply Ewb; lia).
  assert (E10 : wb (ds_window X) (str + 8 * k + 10) = arr_get (ds_window X) (str + 8 * k + 10)) by (apply Ewb; lia).
  unfold it_res. fold str. cbn [rle_cmpk].
  replace (str + 2 + 8 * k + 1) with (str + 8 * k + 3) by lia.
  replace (str + 8 * k + 3 + 1) with (str + 8 * k + 4) by lia.
  replace (str + 8 * k + 4 + 1) with (str + 8 * k + 5) by lia.
  replace (str + 8 * k + 5 + 1) with (str + 8 * k + 6) by lia.
  replace (str + 8 * k + 6 + 1) with (str + 8 * k + 7) by lia.
  replace (str + 8 * k + 7 + 1) with (str + 8 * k + 8) by lia.
  replace (str + 8 * k + 8 + 1) with (str + 8 * k + 9) by lia.
  replace (str + 8 * k + 9 + 1) with (str + 8 * k + 10) by lia.
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 3))) as [Q3|Q3].
  2: { exfalso; clear - R30P Q3; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 4))) as [Q4|Q4].
  2: { exfalso; clear - R30P Q3 Q4; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 5))) as [Q5|Q5].
  2: { exfalso; clear - R30P Q3 Q4 Q5; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 6))) as [Q6|Q6].
  2: { exfalso; clear - R30P Q3 Q4 Q5 Q6; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 7))) as [Q7|Q7].
  2: { exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 8))) as [Q8|Q8].
  2: { run_open 50%nat [false; false; false; false; false; false; false; false; false; false; false; true] [RB 3; RB 4; RB 5; RB 6; RB 7; RB 8]
         IT_PINS IT_VB [str; W; prev; 8 * k] X. 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 18: ob_sc_b. 17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
       all: it_side E3 E4 E5 E6 E7 E8 E9 E10. it_fin Hms HRG HR Hfr. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 9))) as [Q9|Q9].
  2: { run_open 60%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; true]
         [RB 3; RB 4; RB 5; RB 6; RB 7; RB 8; RB 9] IT_PINS IT_VB [str; W; prev; 8 * k] X. 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 21: ob_sc_b. 20: ob_sc_b. 19: ob_sc_b. 18: ob_sc_b. 17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
       all: it_side E3 E4 E5 E6 E7 E8 E9 E10. it_fin Hms HRG HR Hfr. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 10))) as [Q10|Q10].
  2: { run_open 60%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]
         [RB 3; RB 4; RB 5; RB 6; RB 7; RB 8; RB 9; RB 10] IT_PINS IT_VB [str; W; prev; 8 * k] X. 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 24: ob_sc_b. 23: ob_sc_b. 22: ob_sc_b. 21: ob_sc_b. 20: ob_sc_b. 19: ob_sc_b. 18: ob_sc_b. 17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
       all: it_side E3 E4 E5 E6 E7 E8 E9 E10. it_fin Hms HRG HR Hfr. }
  (* the run lasted 8 bytes: expose the bound test before splitting on it *)
  cbn [fst snd andb].
  destruct (Z.ltb_spec (str + 8 * k + 10) (str + 258)) as [Hlt|Hge].
  - exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Hlt; first [ tauto | lia ].
  - exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Hge; first [ tauto | lia ].
Qed.

(*     (        ): it_blk, case group 3 of 4 (premise: its case predicate); the original proof with the
   other groups' leaves closed by the premise *)
Lemma it_blk_r30_3 : forall regs m1 m X prev k,
  ((prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 5) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 6) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 7)) /\ (prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 8) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 9) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 10)) /\ 8 * k + 10 < 258) ->
  DI m1 m X -> HREGS regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 11 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 13 = zw prev ->
  getr regs 14 = zw (8 * k) ->
  exists R,
    HREGS R /\ getr R 12 = zw (W + ds_strstart X + 258) /\ getr R 13 = zw prev
    /\ (forall r : reg, reg_in r [11; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r)
    /\ (if snd (it_res X prev k) && (fst (it_res X prev k) <? ds_strstart X + 258)
        then msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom)
             /\ getr R 11 = zw (W + ds_strstart X) /\ getr R 14 = zw (8 * (k + 1))
        else msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x1bc)) : word) m s6u_rom)
             /\ getr R 16 = zw (W + fst (it_res X prev k))).
Proof using HL HWF.
  intros regs m1 m X prev k R30P HDI HRG Hk Hs1 Hs258 Hpv Hwb Q11 Q12 Q13 Q14. open_di HDI. open_hregs HRG.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. unfold MAX_MATCH in Hs258.
  set (str := ds_strstart X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  assert (E3 : wb (ds_window X) (str + 8 * k + 3) = arr_get (ds_window X) (str + 8 * k + 3)) by (apply Ewb; lia).
  assert (E4 : wb (ds_window X) (str + 8 * k + 4) = arr_get (ds_window X) (str + 8 * k + 4)) by (apply Ewb; lia).
  assert (E5 : wb (ds_window X) (str + 8 * k + 5) = arr_get (ds_window X) (str + 8 * k + 5)) by (apply Ewb; lia).
  assert (E6 : wb (ds_window X) (str + 8 * k + 6) = arr_get (ds_window X) (str + 8 * k + 6)) by (apply Ewb; lia).
  assert (E7 : wb (ds_window X) (str + 8 * k + 7) = arr_get (ds_window X) (str + 8 * k + 7)) by (apply Ewb; lia).
  assert (E8 : wb (ds_window X) (str + 8 * k + 8) = arr_get (ds_window X) (str + 8 * k + 8)) by (apply Ewb; lia).
  assert (E9 : wb (ds_window X) (str + 8 * k + 9) = arr_get (ds_window X) (str + 8 * k + 9)) by (apply Ewb; lia).
  assert (E10 : wb (ds_window X) (str + 8 * k + 10) = arr_get (ds_window X) (str + 8 * k + 10)) by (apply Ewb; lia).
  unfold it_res. fold str. cbn [rle_cmpk].
  replace (str + 2 + 8 * k + 1) with (str + 8 * k + 3) by lia.
  replace (str + 8 * k + 3 + 1) with (str + 8 * k + 4) by lia.
  replace (str + 8 * k + 4 + 1) with (str + 8 * k + 5) by lia.
  replace (str + 8 * k + 5 + 1) with (str + 8 * k + 6) by lia.
  replace (str + 8 * k + 6 + 1) with (str + 8 * k + 7) by lia.
  replace (str + 8 * k + 7 + 1) with (str + 8 * k + 8) by lia.
  replace (str + 8 * k + 8 + 1) with (str + 8 * k + 9) by lia.
  replace (str + 8 * k + 9 + 1) with (str + 8 * k + 10) by lia.
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 3))) as [Q3|Q3].
  2: { exfalso; clear - R30P Q3; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 4))) as [Q4|Q4].
  2: { exfalso; clear - R30P Q3 Q4; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 5))) as [Q5|Q5].
  2: { exfalso; clear - R30P Q3 Q4 Q5; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 6))) as [Q6|Q6].
  2: { exfalso; clear - R30P Q3 Q4 Q5 Q6; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 7))) as [Q7|Q7].
  2: { exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 8))) as [Q8|Q8].
  2: { exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7 Q8; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 9))) as [Q9|Q9].
  2: { exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7 Q8 Q9; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 10))) as [Q10|Q10].
  2: { exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10; tauto. }
  (* the run lasted 8 bytes: expose the bound test before splitting on it *)
  cbn [fst snd andb].
  destruct (Z.ltb_spec (str + 8 * k + 10) (str + 258)) as [Hlt|Hge].
  - run_open 60%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true]
      [RB 3; RB 4; RB 5; RB 6; RB 7; RB 8; RB 9; RB 10] IT_PINS IT_VB [str; W; prev; 8 * k] X. 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 25: ob_sc_b. 24: ob_sc_b. 23: ob_sc_b. 22: ob_sc_b. 21: ob_sc_b. 20: ob_sc_b. 19: ob_sc_b. 18: ob_sc_b. 17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10. it_fin Hms HRG HR Hfr.
  - exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Hge; first [ tauto | lia ].
Qed.

(*     (        ): it_blk, case group 4 of 4 (premise: its case predicate); the original proof with the
   other groups' leaves closed by the premise *)
Lemma it_blk_r30_4 : forall regs m1 m X prev k,
  ((prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 5) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 6) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 7)) /\ (prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 8) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 9) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 10)) /\ 258 <= 8 * k + 10) ->
  DI m1 m X -> HREGS regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 11 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 13 = zw prev ->
  getr regs 14 = zw (8 * k) ->
  exists R,
    HREGS R /\ getr R 12 = zw (W + ds_strstart X + 258) /\ getr R 13 = zw prev
    /\ (forall r : reg, reg_in r [11; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r)
    /\ (if snd (it_res X prev k) && (fst (it_res X prev k) <? ds_strstart X + 258)
        then msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom)
             /\ getr R 11 = zw (W + ds_strstart X) /\ getr R 14 = zw (8 * (k + 1))
        else msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x1bc)) : word) m s6u_rom)
             /\ getr R 16 = zw (W + fst (it_res X prev k))).
Proof using HL HWF.
  intros regs m1 m X prev k R30P HDI HRG Hk Hs1 Hs258 Hpv Hwb Q11 Q12 Q13 Q14. open_di HDI. open_hregs HRG.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. unfold MAX_MATCH in Hs258.
  set (str := ds_strstart X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  assert (E3 : wb (ds_window X) (str + 8 * k + 3) = arr_get (ds_window X) (str + 8 * k + 3)) by (apply Ewb; lia).
  assert (E4 : wb (ds_window X) (str + 8 * k + 4) = arr_get (ds_window X) (str + 8 * k + 4)) by (apply Ewb; lia).
  assert (E5 : wb (ds_window X) (str + 8 * k + 5) = arr_get (ds_window X) (str + 8 * k + 5)) by (apply Ewb; lia).
  assert (E6 : wb (ds_window X) (str + 8 * k + 6) = arr_get (ds_window X) (str + 8 * k + 6)) by (apply Ewb; lia).
  assert (E7 : wb (ds_window X) (str + 8 * k + 7) = arr_get (ds_window X) (str + 8 * k + 7)) by (apply Ewb; lia).
  assert (E8 : wb (ds_window X) (str + 8 * k + 8) = arr_get (ds_window X) (str + 8 * k + 8)) by (apply Ewb; lia).
  assert (E9 : wb (ds_window X) (str + 8 * k + 9) = arr_get (ds_window X) (str + 8 * k + 9)) by (apply Ewb; lia).
  assert (E10 : wb (ds_window X) (str + 8 * k + 10) = arr_get (ds_window X) (str + 8 * k + 10)) by (apply Ewb; lia).
  unfold it_res. fold str. cbn [rle_cmpk].
  replace (str + 2 + 8 * k + 1) with (str + 8 * k + 3) by lia.
  replace (str + 8 * k + 3 + 1) with (str + 8 * k + 4) by lia.
  replace (str + 8 * k + 4 + 1) with (str + 8 * k + 5) by lia.
  replace (str + 8 * k + 5 + 1) with (str + 8 * k + 6) by lia.
  replace (str + 8 * k + 6 + 1) with (str + 8 * k + 7) by lia.
  replace (str + 8 * k + 7 + 1) with (str + 8 * k + 8) by lia.
  replace (str + 8 * k + 8 + 1) with (str + 8 * k + 9) by lia.
  replace (str + 8 * k + 9 + 1) with (str + 8 * k + 10) by lia.
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 3))) as [Q3|Q3].
  2: { exfalso; clear - R30P Q3; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 4))) as [Q4|Q4].
  2: { exfalso; clear - R30P Q3 Q4; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 5))) as [Q5|Q5].
  2: { exfalso; clear - R30P Q3 Q4 Q5; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 6))) as [Q6|Q6].
  2: { exfalso; clear - R30P Q3 Q4 Q5 Q6; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 7))) as [Q7|Q7].
  2: { exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 8))) as [Q8|Q8].
  2: { exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7 Q8; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 9))) as [Q9|Q9].
  2: { exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7 Q8 Q9; tauto. }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 10))) as [Q10|Q10].
  2: { exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10; tauto. }
  (* the run lasted 8 bytes: expose the bound test before splitting on it *)
  cbn [fst snd andb].
  destruct (Z.ltb_spec (str + 8 * k + 10) (str + 258)) as [Hlt|Hge].
  - exfalso; clear - R30P Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Hlt; first [ tauto | lia ].
  - run_open 60%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]
      [RB 3; RB 4; RB 5; RB 6; RB 7; RB 8; RB 9; RB 10] IT_PINS IT_VB [str; W; prev; 8 * k] X. 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 25: ob_sc_b. 24: ob_sc_b. 23: ob_sc_b. 22: ob_sc_b. 21: ob_sc_b. 20: ob_sc_b. 19: ob_sc_b. 18: ob_sc_b. 17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10. it_fin Hms HRG HR Hfr.
Qed.

Lemma it_blk : forall regs m1 m X prev k,
  DI m1 m X -> HREGS regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 11 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 13 = zw prev ->
  getr regs 14 = zw (8 * k) ->
  exists R,
    HREGS R /\ getr R 12 = zw (W + ds_strstart X + 258) /\ getr R 13 = zw prev
    /\ (forall r : reg, reg_in r [11; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r)
    /\ (if snd (it_res X prev k) && (fst (it_res X prev k) <? ds_strstart X + 258)
        then msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom)
             /\ getr R 11 = zw (W + ds_strstart X) /\ getr R 14 = zw (8 * (k + 1))
        else msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x1bc)) : word) m s6u_rom)
             /\ getr R 16 = zw (W + fst (it_res X prev k))).
Proof using HL HWF.
  intros regs m1 m X prev k.
  (*     (        ): which case group, decided without touching the goal *)
  assert (R30D : (~ (prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 5) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 6) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 7))) \/ ((prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 5) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 6) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 7)) /\ ~ (prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 8) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 9) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 10))) \/ ((prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 5) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 6) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 7)) /\ (prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 8) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 9) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 10)) /\ 8 * k + 10 < 258) \/ ((prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 5) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 6) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 7)) /\ (prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 8) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 9) /\ prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 10)) /\ 258 <= 8 * k + 10)) by lia.
  destruct R30D as [R30P | [R30P | [R30P | R30P]]].
  - exact (it_blk_r30_1 regs m1 m X prev k R30P).
  - exact (it_blk_r30_2 regs m1 m X prev k R30P).
  - exact (it_blk_r30_3 regs m1 m X prev k R30P).
  - exact (it_blk_r30_4 regs m1 m X prev k R30P).
Qed.

(* ------------------------------------------------------------------ *)
(* The scan loop, by fuel: from turn k to +0x1bc, against rle_cmp_loop (33 - k) *)
(* ------------------------------------------------------------------ *)

Lemma scan_loop : forall (n : nat) regs m1 m X prev k,
  DI m1 m X -> HREGS regs -> k = 32 - Z.of_nat n -> 0 <= k < 32 ->
  1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 11 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 13 = zw prev ->
  getr regs 14 = zw (8 * k) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x1bc)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 12 = zw (W + ds_strstart X + 258)
    /\ getr R 16 = zw (W + rle_cmp_loop (Datatypes.S n) (ds_window X) prev (ds_strstart X + 2 + 8 * k) (ds_strstart X + MAX_MATCH))
    /\ (forall r : reg, reg_in r [11; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  induction n as [|n IH]; intros regs m1 m X prev k HDI HRG Ek Hk Hs1 Hs258 Hpv Hwb Q11 Q12 Q13 Q14; [lia|].
  destruct (it_blk regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hwb Q11 Q12 Q13 Q14) as (R1 & HRG1 & B12 & B13 & Hfr1 & HIF).
  rewrite rle_cmp_loop_S. unfold it_res in HIF. unfold MAX_MATCH in *.
  revert HIF. destruct (rle_cmpk 8 (ds_window X) prev (ds_strstart X + 2 + 8 * k)) as [sc ok] eqn:Ers. intros HIF.
  cbn [fst snd] in HIF.
  revert HIF. destruct (ok && (sc <? ds_strstart X + 258))%bool eqn:Econt; intros HIF.
  - destruct HIF as (Hms1 & B11 & B14).
    apply andb_prop in Econt. destruct Econt as [Eok Elt]. subst ok. apply Z.ltb_lt in Elt.
    pose proof (rle_cmpk_ok 8 _ _ _ _ Ers) as Esc. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Esc.
    destruct (IH R1 m1 m X prev (k + 1) HDI HRG1 ltac:(lia) ltac:(lia) Hs1 Hs258 Hpv Hwb B11 B12 B13 B14)
      as (R & Hms & HRG' & C12 & C16 & Hfr).
    exists R. split; [eapply msteps_trans; [exact Hms1 | exact Hms]|]. split; [exact HRG'|]. split; [exact C12|].
    split; [rewrite C16; replace sc with (ds_strstart X + 2 + 8 * (k + 1)) by lia; reflexivity|].
    intros r Hr. rewrite (Hfr r Hr). exact (Hfr1 r Hr).
  - destruct HIF as (Hms1 & B16).
    exists R1. split; [exact Hms1|]. split; [exact HRG1|]. split; [exact B12|]. split; [exact B16 | exact Hfr1].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x1bc: match_length := min (scan - strstart, lookahead), stored; on to the match tally (+0x1d8) *)
(* ------------------------------------------------------------------ *)

Lemma mlen_blk : forall regs m1 m X sc,
  DI m1 m X -> HREGS regs ->
  getr regs 16 = zw (W + sc) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 10 = zw (ds_lookahead X) ->
  0 <= ds_strstart X -> ds_strstart X + 258 < 2 * ws -> ds_strstart X + 3 <= sc <= ds_strstart X + 258 ->
  3 <= ds_lookahead X <= 2 * ws ->
  let mlc := if ds_lookahead X <? sc - ds_strstart X then ds_lookahead X else sc - ds_strstart X in
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x1bc)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_rle + 0x1d8)) : word) M s6u_rom)
    /\ DI m1 M (set_match_length X mlc)
    /\ HREGS R /\ getr R 11 = zw mlc
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X sc HDI HRG Q16 Q12 Q10 Hs0 Hs258 Hscr Hlk mlc. open_di HDI. open_hregs HRG.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_match_length _ _ _ _ Hsc) as C160.
  set (str := ds_strstart X) in *. set (la := ds_lookahead X) in *.
  Local Ltac ml_fin HDI Hms HRG HR Hfr :=
    clear_aparts;
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?M0 (zw ?a) (Z_to_le_bytes _ ?v)) _) =>
      pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH _ M0 _ v a HDI ltac:(lia)) as HDI2 end;
    ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr | fr_weak Hfr].
  subst mlc.
  (* the binary keeps scan - strstart when it is below lookahead (bltu taken), else takes lookahead *)
  destruct (Z.ltb_spec (sc - str) la) as [Hl|Hl].
  - replace (if la <? sc - str then la else sc - str) with (sc - str) by (destruct (Z.ltb_spec la (sc - str)); lia).
    run_open 12%nat [true; false] NoReads [(16, EAdd (EVar 36%nat) (EVar 37%nat)); (12, EAdd (EAdd (EVar 36%nat) (EVar 35%nat)) (ELit 258)); (10, EVar 38%nat)]
      [(35%nat, 65536); (36%nat, 2 ^ 63); (37%nat, 65536 + 259); (38%nat, 65537)] [str; W; sc; la] X. 5: ob_sok_a. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 2: ob_sc_b. 1: ob_sc_b.
    ml_fin HDI Hms HRG HR Hfr.
  - replace (if la <? sc - str then la else sc - str) with la by (destruct (Z.ltb_spec la (sc - str)); lia).
    run_open 12%nat [false; false] NoReads [(16, EAdd (EVar 36%nat) (EVar 37%nat)); (12, EAdd (EAdd (EVar 36%nat) (EVar 35%nat)) (ELit 258)); (10, EVar 38%nat)]
      [(35%nat, 65536); (36%nat, 2 ^ 63); (37%nat, 65536 + 259); (38%nat, 65537)] [str; W; sc; la] X. 5: ob_sok_a. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 2: ob_sc_b. 1: ob_sc_b.
    ml_fin HDI Hms HRG HR Hfr.
Qed.

End Walk.
End FXG.
