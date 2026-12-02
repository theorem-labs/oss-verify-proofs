(*                SPEED edition (             ,           ) of D17b/D6U/DeflFast6u_3.v md5                                  (     's): proof-only (    ): text-local symex_open / ob_* / run_open (the open-assert method of this family's Lmatch6u_run edition, by                      ): five runs (the run 14 of the match step, insl_blk's two run 60, the two run 40 of the last lemma) leave symex's five side-condition asserts open, each closed in its own sentence (last goal first), the heavy ones one side condition per sentence (ob_X_pre, then ob_X_one per goal, last goal first; ob_X_left = ob_X_one without its failing closers for a side condition that stays open and is closed later as before; the goal counts from a timed      ) by symex's own tactic and run_gen's tail; statements unchanged. *)
(*         (Part D, unit E, E3 route (iii),           ): deflate_fast on the dsl image (D6U), the match's insert
   path. +0x2fc: match_length-- and the loop set-up; +0x32c: one INSERT_STRING of the loop (DeflFast6u_M.istep_st, in
   store order); the loop by induction (DeflateBlk.deflate_fast_insert); +0x3e0: strstart++ and the bflush test. The
   register invariant [FLS] carries the loop's registers. Same kit as DeflFast6u_1. *)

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
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflFast6u_M DeflFast6u_1.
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
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DFAST_FRAME6u DFAST_FR6u.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DFAST_FRAME6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DFAST_FRAME6u DFAST_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DFAST_FRAME6u DFAST_FR6u).

Let HL : ZRH6u DFAST_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (DeflFast6u_1.HREGS S flush sp).
Local Abbreviation HREGS_via3 := (DeflFast6u_1.HREGS_via S flush sp).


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
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.
(*                SPEED edition (             ,           ; proof-only,     ): the open-assert method (as this family's
   Lmatch6u_run speed edition          / BuildTree6u_5): symex_open = E1/SymEx2Tac.symex word for word (its `run` written
   as E1.SymEx2.run, the same constant, so that no later import can shadow it), except that its five side-condition
   asserts (scs, pins, vb, fb, sok) are left OPEN as goals 1-5 (the main branch, symex_sound with R HR Hfr Hms, is
   finished in the same sentence, goal 6); ob_sc .. ob_sok = the tactics symex runs in those branches, word for word, then
   run_gen's tail on their leftovers (ob_tail); run_open / runT_open = run_gen HPINS / HPINST over symex_open. The engine
   is unchanged. *)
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
    let res := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.run segs C fuel true dirs rds ss0 []) in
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
(* run_gen's tail, on one leftover goal *)
Local Ltac ob_tail :=
  match goal with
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
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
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
(* the three heavy asserts one side condition per sentence: ob_X_pre = ob_X's splitting part, ob_X_one = the rest of ob_X
   on one resulting goal (the same tactics, in the same order: ob_X = ob_X_pre; ob_X_one) *)
Local Ltac ob_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_one := (symex_cbn; symex_auto); ob_tail.
Local Ltac ob_sok_pre := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac ob_sok_one :=
  (try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac ob_fb_pre := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac ob_fb_one :=
  (try exact I;
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
(* a goal that ob_X_one leaves open (a       showed it): ob_X_one's closers are all `try solve` and change nothing when
   they fail, so its leftover is the goal after ob_X_one's other steps; ob_X_left takes only those steps *)
Local Ltac ob_sc_left := symex_cbn.
Local Ltac ob_sok_left :=
  try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]).
Local Ltac ob_fb_left := idtac.  (* every step of ob_fb_one is a `try` that failed on a left goal *)
(* run_gen over symex_open: the same arguments and the same fresh names R HR Hfr Hms; goals 1-5 = the five asserts,
   goal 6 = the run goal (run_gen's tail leaves it alone: it holds HR : regs_ok ..) *)
(* run_gen over symex_open: the same arguments and the same fresh names R HR Hfr Hms; goals 1-5 = the five asserts,
   goal 6 = the run goal (run_gen's tail leaves it alone: it holds HR : regs_ok ..) *)
Local Ltac run_open_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dfCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run_open fuel dirs rds pinsx vbx pvx X := run_open_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT_open fuel dirs rds pinsx vbx pvx X := run_open_gen HPINST fuel dirs rds pinsx vbx pvx X.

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
  unfold DFAST_FRAME6u in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DFAST_FRAME6u, DFAST_FR6u in H.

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
  destruct RF as (Hsp & HS & _); unfold DFAST_FRAME6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.


(* ------------------------------------------------------------------ *)
(* The insert loop's register invariant: a2 = strstart + 1 (the next position), a6 = match_length - 1 (the count),
   a3 = hash_shift, a4 = window, a5 = ~window, a7 = ins_h; a0 / a1 = sym_next / sym_end for the bflush test after it *)
(* ------------------------------------------------------------------ *)

Definition FLS (R : bvmap 5 word) (Y : deflate_state) (sn se : Z) : Prop :=
  getr R 12 = zw (ds_strstart Y + 1) /\ getr R 16 = zw (ds_match_length Y - 1) /\ getr R 13 = zw (ds_hash_shift Y)
  /\ getr R 14 = zw W /\ getr R 15 = zw (Z.lxor W (-1)) /\ getr R 17 = zw (ds_ins_h Y)
  /\ getr R 10 = zw sn /\ getr R 11 = zw se.

(* ------------------------------------------------------------------ *)
(* +0x2fc: match_length-- (the string at strstart is already in the table), then the loop set-up, to +0x32c *)
(* ------------------------------------------------------------------ *)

Lemma insa_blk : forall regs m1 m T sn se,
  DI m1 m T -> HREGS regs -> getr regs 12 = zw (ds_match_length T) -> getr regs 10 = zw sn -> getr regs 11 = zw se ->
  3 <= ds_match_length T <= 258 -> 0 <= ds_strstart T -> ds_strstart T + 1 < 2 ^ 31 ->
  0 <= ds_hash_shift T < 32 -> 0 <= ds_ins_h T < 2 ^ 31 -> 0 <= sn < 2 ^ 32 -> 0 <= se < 2 ^ 32 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x2e0)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_fast + 0x310)) : word) M s6u_rom)
    /\ DI m1 M (set_match_length T (ds_match_length T - 1))
    /\ HREGS R /\ FLS R (set_match_length T (ds_match_length T - 1)) sn se
    /\ (forall r : reg, reg_in r [5; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m T sn se HDI HRG Q12 Q10 Q11 Hml Hs0 Hs31 Hsh Hih Hsn Hse. open_di HDI. open_hregs HRG.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as C172. pose proof (ds6u_window _ _ _ _ Hsc) as C96.
  pose proof (ds6u_hash_shift _ _ _ _ Hsc) as C144. pose proof (ds6u_ins_h _ _ _ _ Hsc) as C128.
  run_open 14%nat [false; false] [RVal (EVar 37); RVal (EVar 35); RVal (EVar 38); RVal (EVar 39)]
    [(12, EVar 36%nat); (10, EVar 40%nat); (11, EVar 41%nat)]
    [(35%nat, 2 ^ 31); (36%nat, 259); (37%nat, 32); (38%nat, 2 ^ 63); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32); (41%nat, 2 ^ 32)]
    [ds_strstart T; ds_match_length T; ds_hash_shift T; W; ds_ins_h T; sn; se] T.
  5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one.
  3: ob_vb. 2: ob_pins. 1: ob_sc.
  clear_aparts. norm_sx Hms.
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KMatchLength].
  ex2. split; [exact Hms|].
  split; [eq_DI; st_close idtac|].
  split; [hregs_via HRG Hfr|].
  split; [unfold FLS; dsred; repeat split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x32c: one insert: strstart := a2, INSERT_STRING at it, match_length := a6; then a6--, a2++ and loop while
   the stored match_length was not 0 (else +0x3e0) *)
(* ------------------------------------------------------------------ *)

Definition insl_pc (Y : deflate_state) : word :=
  if ds_match_length Y =? 1 then ((waddr! (AddrU.f_deflate_fast + 0x3c4)) : word) else ((waddr! (AddrU.f_deflate_fast + 0x310)) : word).

Lemma insl_blk : forall regs m1 m Y sn se,
  DI m1 m Y -> HREGS regs -> FLS regs Y sn se ->
  1 <= ds_match_length Y <= 258 -> 0 <= ds_strstart Y -> ds_strstart Y + 4 <= 2 * ws -> ds_strstart Y + 2 < 2 ^ 31 ->
  0 <= ds_ins_h Y < 2 ^ 31 -> ds_hash_mask Y = hs - 1 -> ds_w_mask Y = ws - 1 -> 0 <= ds_hash_shift Y < 32 ->
  0 <= sn < 2 ^ 32 -> 0 <= se < 2 ^ 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window Y) j < 256) ->
  (forall j, 0 <= j < hs -> 0 <= arr_get (ds_head Y) j < 65536) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x310)) : word) m s6u_rom) (mkst R (insl_pc Y) M s6u_rom)
    /\ DI m1 M (istep_st Y)
    /\ HREGS R /\ FLS R (istep_st Y) sn se
    /\ (forall r : reg, reg_in r [5; 6; 7; 12; 16; 17; 28; 29]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y sn se HDI HRG HFL Hml Hs0 Hs4 Hs31 Hih Hhm Hwm Hsh Hsn Hse Hwb Hhb.
  destruct HFL as (I12 & I16 & I13 & I14 & I15 & I17 & I10 & I11).
  open_di HDI. open_hregs HRG.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  pose proof (ds6u_hash_mask _ _ _ _ Hsc) as C140. pose proof (ds6u_w_mask _ _ _ _ Hsc) as C88.
  pose proof (ds6u_head _ _ _ _ Hsc) as C120. pose proof (ds6u_prev _ _ _ _ Hsc) as C112.
  rewrite Hhm in C140. rewrite Hwm in C88.
  unfold insl_pc. unfold istep_st, ins_str.
  set (str := ds_strstart Y) in *. set (ml := ds_match_length Y) in *.
  set (hx := Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h Y) (ds_hash_shift Y)) (wb (ds_window Y) (str + 3))) (hs - 1)).
  assert (Ehx : hx = Z.land (Z.lxor (wrap32 (Z.shiftl (ds_ins_h Y) (ds_hash_shift Y))) (arr_get (ds_window Y) (str + 1 + 2))) (ds_hash_mask Y)).
  { subst hx. replace (str + 1 + 2) with (str + 3) by lia.
    rewrite (wb_get (ds_window Y) ltac:(intros j Hj; apply Hwb; rewrite <- Lw; exact Hj)) by (rewrite Lw; lia).
    rewrite Hhm. apply uh_sllw; lia. }
  pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h Y) (ds_hash_shift Y)) (wb (ds_window Y) (str + 3))) (hs - 1) ltac:(lia)) as Rhx.
  fold hx in Rhx.
  set (Yi := Z.land (str + 1) (ws - 1)).
  assert (RY : 0 <= Yi <= ws - 1) by (subst Yi; apply land_mask_range; lia).
  assert (Rph : 0 <= pb (ds_head Y) hx < 65536) by (apply pb_range).
  apartF 1%nat 2%nat A12. apartF 1%nat 3%nat A13. apartF 1%nat 4%nat A14.
  unhide RODS.
  Local Ltac il_fin HDI Hms HRG HR Hfr Y str hx Ehx Hwm Yi :=
    clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms; norm_sx Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KStrstart; KInsH; KPrev Yi (arr_get (ds_head Y) hx); KHead hx (wrap16 (str + 1)); KMatchLength];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|];
    split;
    [ eq_DI; unfold update_hash; dsred; rewrite <- Ehx;
      st_close ltac:(first [subst hx; reflexivity | rewrite Hwm; reflexivity])
    | split; [hregs_via HRG Hfr|];
      split; [unfold FLS, update_hash; dsred; rewrite <- Ehx; repeat split; reg1 HR Hfr | fr_weak Hfr] ].
  destruct (Z.eqb_spec ml 1) as [H1|H1].
  - run_open 60%nat [false; false; false; false; false; false; false; false; false; false; false]
      [RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 3))); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45); RVal (EVar 46)]
      [(12, EAdd (EVar 35%nat) (ELit 1)); (16, EAdd (EVar 36%nat) (ELit (-1))); (13, EVar 37%nat); (14, EVar 38%nat);
       (15, EXor (EVar 38%nat) (ELit (-1))); (17, EVar 39%nat); (10, EVar 40%nat); (11, EVar 41%nat)]
      [(35%nat, 2 ^ 31); (36%nat, 259); (37%nat, 32); (38%nat, 2 ^ 63); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32); (41%nat, 2 ^ 32);
       (42%nat, 65536); (43%nat, 2 ^ 63); (44%nat, 65536); (45%nat, 2 ^ 63); (46%nat, 65536)]
      [str; ml; ds_hash_shift Y; W; ds_ins_h Y; sn; se; hs - 1; HD; ws - 1; PV; pb (ds_head Y) hx]
      Y.
    5: ob_sok_pre. 14: ob_sok_one. 13: ob_sok_one. 12: ob_sok_one. 11: ob_sok_one. 10: ob_sok_one. 9: ob_sok_one.
    8: ob_sok_one. 7: ob_sok_one. 6: ob_sok_one. 5: ob_sok_one. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one.
    6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc_pre. 19: ob_sc_one. 18: ob_sc_one.
    17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: ob_sc_one. 12: ob_sc_one. 11: ob_sc_one.
    10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: ob_sc_one. 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one.
    2: ob_sc_one. 1: ob_sc_one.
    all: try (rewrite ?H1; first [reflexivity | unhide A12; lia | unhide A13; lia | unhide A14; lia | lia]).
    all: try (nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close).
    il_fin HDI Hms HRG HR Hfr Y str hx Ehx Hwm Yi.
  - run_open 60%nat [false; false; false; false; false; false; false; false; false; false; true]
      [RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 3))); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45); RVal (EVar 46)]
      [(12, EAdd (EVar 35%nat) (ELit 1)); (16, EAdd (EVar 36%nat) (ELit (-1))); (13, EVar 37%nat); (14, EVar 38%nat);
       (15, EXor (EVar 38%nat) (ELit (-1))); (17, EVar 39%nat); (10, EVar 40%nat); (11, EVar 41%nat)]
      [(35%nat, 2 ^ 31); (36%nat, 259); (37%nat, 32); (38%nat, 2 ^ 63); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32); (41%nat, 2 ^ 32);
       (42%nat, 65536); (43%nat, 2 ^ 63); (44%nat, 65536); (45%nat, 2 ^ 63); (46%nat, 65536)]
      [str; ml; ds_hash_shift Y; W; ds_ins_h Y; sn; se; hs - 1; HD; ws - 1; PV; pb (ds_head Y) hx]
      Y.
    5: ob_sok_pre. 14: ob_sok_one. 13: ob_sok_one. 12: ob_sok_one. 11: ob_sok_one. 10: ob_sok_one. 9: ob_sok_one.
    8: ob_sok_one. 7: ob_sok_one. 6: ob_sok_one. 5: ob_sok_one. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one.
    6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc_pre. 19: ob_sc_one. 18: ob_sc_one.
    17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: ob_sc_one. 12: ob_sc_one. 11: ob_sc_one.
    10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: ob_sc_one. 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one.
    2: ob_sc_one. 1: ob_sc_one.
    all: try (first [unhide A12; lia | unhide A13; lia | unhide A14; lia | lia]).
    all: try (nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close).
    il_fin HDI Hms HRG HR Hfr Y str hx Ehx Hwm Yi.
Qed.

(* ------------------------------------------------------------------ *)
(* The loop, by induction on the count                                 *)
(* ------------------------------------------------------------------ *)

Definition FILIS (Y : deflate_state) : Prop :=
  0 <= ds_strstart Y /\ 0 <= ds_ins_h Y < 2 ^ 31 /\ ds_hash_mask Y = hs - 1 /\ ds_w_mask Y = ws - 1 /\ 0 <= ds_hash_shift Y < 32
  /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window Y) j < 256)
  /\ (forall j, 0 <= j < hs -> 0 <= arr_get (ds_head Y) j < 65536)
  /\ arr_len (ds_head Y) = hs.

Lemma FILIS_step : forall Y, FILIS Y ->
  FILIS (istep_st Y) /\ ds_strstart (istep_st Y) = ds_strstart Y + 1 /\ ds_match_length (istep_st Y) = ds_match_length Y - 1
  /\ ds_sym_next (istep_st Y) = ds_sym_next Y /\ ds_sym_end (istep_st Y) = ds_sym_end Y
  /\ ds_lookahead (istep_st Y) = ds_lookahead Y /\ ds_window (istep_st Y) = ds_window Y.
Proof.
  intros Y (Hs & Hih & Hhm & Hwm & Hsh & Hwb & Hhb & Lh). pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  unfold FILIS, istep_st, ins_str. cbv zeta. dsred.
  pose proof (update_hash_range (set_strstart Y (ds_strstart Y + 1)) (ds_ins_h Y) (arr_get (ds_window Y) (ds_strstart Y + 1 + 2)) ltac:(dsred; lia)) as Hh.
  dsred in Hh. rewrite Hhm in Hh.
  set (h := update_hash _ _ _) in *.
  repeat match goal with |- _ /\ _ => split end; try assumption; try lia; try reflexivity.
  - intros j Hj; rewrite arr_get_set; destruct (_ && _); [pose proof (wrap16_range (ds_strstart Y + 1)); lia | apply Hhb; exact Hj].
  - rewrite arr_len_set; exact Lh.
Qed.

Lemma ins_loop : forall n regs m1 m Y sn se,
  DI m1 m Y -> HREGS regs -> FLS regs Y sn se -> FILIS Y ->
  ds_match_length Y = Z.of_nat n -> (1 <= n)%nat -> Z.of_nat n <= 258 ->
  ds_strstart Y + Z.of_nat n + 3 <= 2 * ws -> ds_strstart Y + Z.of_nat n + 2 < 2 ^ 31 ->
  0 <= sn < 2 ^ 32 -> 0 <= se < 2 ^ 32 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x310)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_fast + 0x3c4)) : word) M s6u_rom)
    /\ DI m1 M (deflate_fast_insert n Y) /\ HREGS R /\ FLS R (deflate_fast_insert n Y) sn se /\ FILIS (deflate_fast_insert n Y)
    /\ getr R 3 = getr regs 3 /\ getr R 4 = getr regs 4
    /\ ds_match_length (deflate_fast_insert n Y) = 0 /\ ds_strstart (deflate_fast_insert n Y) = ds_strstart Y + Z.of_nat n
    /\ ds_sym_next (deflate_fast_insert n Y) = ds_sym_next Y /\ ds_sym_end (deflate_fast_insert n Y) = ds_sym_end Y
    /\ ds_lookahead (deflate_fast_insert n Y) = ds_lookahead Y.
Proof.
  induction n as [|n IH]; intros regs m1 m Y sn se HDI HRG HFL HFI Hml Hn Hn8 Hroom Hs31 Hsn Hse; [lia|].
  pose proof HFI as (Hs & Hih & Hhm & Hwm & Hsh & Hwb & Hhb & Lh).
  destruct (insl_blk regs m1 m Y sn se HDI HRG HFL ltac:(lia) Hs ltac:(lia) ltac:(lia) Hih Hhm Hwm Hsh Hsn Hse Hwb Hhb)
    as (R1 & M1 & Hms1 & HDI1 & HRG1 & HFL1 & Hfr1).
  destruct (FILIS_step Y HFI) as (HFI1 & E1s & E1m & E1n & E1e & E1l & E1w).
  rewrite fins_step, istep_eq. cbv zeta. rewrite E1m, Hml.
  unfold insl_pc in Hms1. rewrite Hml in Hms1.
  destruct n as [|n'].
  - replace (Z.of_nat 1 =? 1) with true in Hms1 by reflexivity.
    replace (Z.of_nat 1 - 1 =? 0) with true by reflexivity. cbn [negb].
    exists R1, M1. split; [exact Hms1|]. split; [exact HDI1|]. split; [exact HRG1|]. split; [exact HFL1|]. split; [exact HFI1|].
    split; [exact (Hfr1 3%bv eq_refl)|]. split; [exact (Hfr1 4%bv eq_refl)|].
    rewrite E1m, E1s, E1n, E1e, E1l, Hml. repeat split; lia.
  - replace (Z.of_nat (Datatypes.S (Datatypes.S n')) =? 1) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
    replace (Z.of_nat (Datatypes.S (Datatypes.S n')) - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    destruct (IH R1 m1 M1 (istep_st Y) sn se HDI1 HRG1 HFL1 HFI1 ltac:(rewrite E1m, Hml; lia) ltac:(lia) ltac:(lia)
                ltac:(rewrite E1s; lia) ltac:(rewrite E1s; lia) Hsn Hse)
      as (R2 & M2 & Hms2 & HDI2 & HRG2 & HFL2 & HFI2 & G3 & G4 & E2m & E2s & E2n & E2e & E2l).
    exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HDI2|]. split; [exact HRG2|]. split; [exact HFL2|]. split; [exact HFI2|].
    split; [rewrite G3; exact (Hfr1 3%bv eq_refl)|]. split; [rewrite G4; exact (Hfr1 4%bv eq_refl)|].
    rewrite E2m, E2s, E2n, E2e, E2l, E1s, E1n, E1e, E1l. repeat split; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x3e0: after the loop: strstart := a2 (one past the last insert), then sym_next != sym_end ? +0x80 : +0x574 *)
(* ------------------------------------------------------------------ *)

Definition sym_pc (sn se : Z) : word :=
  if sn =? se then ((waddr! (AddrU.f_deflate_fast + 0x558)) : word) else ((waddr! (AddrU.f_deflate_fast + 0x80)) : word).

Lemma insx_blk : forall regs m1 m Y sn se,
  DI m1 m Y -> HREGS regs -> FLS regs Y sn se ->
  0 <= ds_strstart Y -> ds_strstart Y + 1 < 2 ^ 31 -> 0 <= sn < 2 ^ 32 -> 0 <= se < 2 ^ 32 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x3c4)) : word) m s6u_rom) (mkst R (sym_pc sn se) M s6u_rom)
    /\ DI m1 M (set_strstart Y (ds_strstart Y + 1))
    /\ HREGS R /\ getr R 12 = zw (ds_strstart Y + 1)
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y sn se HDI HRG (I12 & I16 & I13 & I14 & I15 & I17 & I10 & I11) Hs0 Hs31 Hsn Hse.
  open_di HDI. open_hregs HRG.
  Local Ltac ix_fin HDI Hms HRG HR Hfr :=
    clear_aparts; norm_sx Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KStrstart];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|]; split; [the_DI|];
    split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  unfold sym_pc. destruct (Z.eqb_spec sn se) as [Hb|Hb].
  - run 4%nat [false] NoReads [(12, EAdd (EVar 35%nat) (ELit 1)); (10, EVar 36%nat); (11, EVar 37%nat)]
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 32); (37%nat, 2 ^ 32)] [ds_strstart Y; sn; se] Y.
    ix_fin HDI Hms HRG HR Hfr.
  - run 4%nat [true] NoReads [(12, EAdd (EVar 35%nat) (ELit 1)); (10, EVar 36%nat); (11, EVar 37%nat)]
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 32); (37%nat, 2 ^ 32)] [ds_strstart Y; sn; se] Y.
    ix_fin HDI Hms HRG HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x3ec: the match with no inserts (DeflFast6u_M.fml0_st), then sym_next != sym_end ? +0x80 : +0x574 *)
(* ------------------------------------------------------------------ *)

Lemma ml0_blk : forall regs m1 m T sn se,
  DI m1 m T -> HREGS regs -> getr regs 12 = zw (ds_match_length T) -> getr regs 10 = zw sn -> getr regs 11 = zw se ->
  0 <= ds_match_length T <= 258 -> 0 <= ds_strstart T -> ds_strstart T + ds_match_length T + 2 <= 2 * ws ->
  ds_hash_mask T = hs - 1 -> 0 <= ds_hash_shift T < 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window T) j < 256) ->
  0 <= sn < 2 ^ 32 -> 0 <= se < 2 ^ 32 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x3d0)) : word) m s6u_rom) (mkst R (sym_pc sn se) M s6u_rom)
    /\ DI m1 M (fml0_st T)
    /\ HREGS R /\ getr R 12 = zw (ds_strstart T + ds_match_length T)
    /\ (forall r : reg, reg_in r [12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m T sn se HDI HRG Q12 Q10 Q11 Hml Hs0 Hroom Hhm Hsh Hwb Hsn Hse.
  open_di HDI. open_hregs HRG.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as C172. pose proof (ds6u_window _ _ _ _ Hsc) as C96.
  pose proof (ds6u_hash_shift _ _ _ _ Hsc) as C144. pose proof (ds6u_hash_mask _ _ _ _ Hsc) as C140. rewrite Hhm in C140.
  unfold fml0_st, sym_pc.
  set (str := ds_strstart T) in *. set (ml := ds_match_length T) in *.
  set (c0 := wb (ds_window T) (str + ml)).
  assert (Ec0 : c0 = arr_get (ds_window T) (str + ml))
    by (subst c0; apply wb_get; [intros j Hj; apply Hwb; rewrite <- Lw; exact Hj | rewrite Lw; lia]).
  assert (Ec1 : wb (ds_window T) (str + ml + 1) = arr_get (ds_window T) (str + ml + 1))
    by (apply wb_get; [intros j Hj; apply Hwb; rewrite <- Lw; exact Hj | rewrite Lw; lia]).
  pose proof (wb_range (ds_window T) (str + ml)) as Rc0. fold c0 in Rc0.
  assert (Ehx : Z.land (Z.lxor (zaluw ALU_SLL c0 (ds_hash_shift T)) (wb (ds_window T) (str + ml + 1))) (hs - 1)
                = update_hash (set_ins_h (set_strstart (set_match_length T 0) (str + ml)) (arr_get (ds_window T) (str + ml)))
                    (arr_get (ds_window T) (str + ml)) (arr_get (ds_window T) (str + ml + 1))).
  { rewrite <- Ec0, <- Ec1. apply update_hash_sllw; dsred; [reflexivity | exact Hhm | lia | lia]. }
  Local Ltac m0_fin HDI Hms HRG HR Hfr Ec0 Ehx :=
    clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms; norm_sx Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KMatchLength; KStrstart; KInsH; KInsH];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|];
    split; [eq_DI; rewrite <- Ehx, <- Ec0; st_close idtac|];
    split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  apartF 1%nat 2%nat A12.
  destruct (Z.eqb_spec sn se) as [Hb|Hb].
  - run_open 40%nat [false; false; false; false; false; false]
      [RVal (EVar 35); RVal (EVar 37); RVal (EApp1 0%nat (EAdd (EVar 35) (EVar 36))); RVal (EVar 38);
       RVal (EApp1 0%nat (EAdd (EAdd (EVar 35) (EVar 36)) (ELit 1))); RVal (EVar 39)]
      [(12, EVar 36%nat); (10, EVar 40%nat); (11, EVar 41%nat)]
      [(35%nat, 65537); (36%nat, 259); (37%nat, 2 ^ 63); (38%nat, 32); (39%nat, 65536); (40%nat, 2 ^ 32); (41%nat, 2 ^ 32)]
      [str; ml; W; ds_hash_shift T; hs - 1; sn; se] T.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try (first [unhide A12; lia | lia]).
    m0_fin HDI Hms HRG HR Hfr Ec0 Ehx.
  - run_open 40%nat [false; false; false; false; false; true]
      [RVal (EVar 35); RVal (EVar 37); RVal (EApp1 0%nat (EAdd (EVar 35) (EVar 36))); RVal (EVar 38);
       RVal (EApp1 0%nat (EAdd (EAdd (EVar 35) (EVar 36)) (ELit 1))); RVal (EVar 39)]
      [(12, EVar 36%nat); (10, EVar 40%nat); (11, EVar 41%nat)]
      [(35%nat, 65537); (36%nat, 259); (37%nat, 2 ^ 63); (38%nat, 32); (39%nat, 65536); (40%nat, 2 ^ 32); (41%nat, 2 ^ 32)]
      [str; ml; W; ds_hash_shift T; hs - 1; sn; se] T.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try (first [unhide A12; lia | lia]).
    m0_fin HDI Hms HRG HR Hfr Ec0 Ehx.
Qed.

End Walk.
End FXG.
