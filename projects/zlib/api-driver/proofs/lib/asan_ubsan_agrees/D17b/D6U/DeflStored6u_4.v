(*                SPEED edition (             ,           ) of this       text: proof-only (    ): text-local symex_open / ob_* / run_open / runT_open (the open-assert method of this family's Lmatch6u_run edition, by                      ): its line-leading runs leave symex's five side-condition asserts open, each closed in its own sentence (last goal first) by symex's own tactic and run_gen's tail, the heavy ones one side condition per sentence (ob_X_pre, then ob_X_one per goal, last goal first; ob_X_left = ob_X_one without its failing closers for a side condition that stays open and is closed later as before; the goal counts from a timed      ); statements unchanged. *)
(*         (Part D, unit E, E3 route (iii),           ): deflate_stored on the dsl image (D6U), the exit blocks after the
   copy loop, +0x35c -> +0x4b0 -> {return 3, return 1, the mid part +0x4f0}: the model's deflate_stored_used (used =
   avail_in at entry - avail_in now; used >= w_size: the window := the last w_size input bytes; else the slide when
   window_size - strstart <= used, then the copy of the used input bytes to window + strstart), block_start, high_water,
   and deflate_stored's two early returns. One lemma per straight-line block; the window copies go through
   DeflStoredCall6u.call_mcwin. Kit from DeflStored6u_1 (                  ). *)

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
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflStored6u_1 DeflStoredCall6u.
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
Local Ltac run_open_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dsVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: USEDX :: MINB :: NZF :: F4 :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dsCu fuel dirs rdv pins vb NoRegions pv NoVals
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
Local Abbreviation A0 := (cs_avail_in (ds_strm ds)).

(* used = avail_in at entry - avail_in now *)
Definition su (X : deflate_state) : Z := A0 - cs_avail_in (ds_strm X).

Local Ltac di_hyp := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => H end.

(* the scalar stores of the exit part, forwarded into DI (DeflKit6u's + DeflStoredCall6u's two) *)
Inductive skind4 := S4Strstart | S4Insert | S4BlockStart | S4Matches | S4HighWater.

Ltac di_fwd4_rec M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes _ ?v) =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd4_rec M1 rest;
          lazymatch goal with
          | H1 : DeflKit6u.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | S4Strstart => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | S4Insert => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | S4BlockStart => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | S4Matches => pose proof (DeflStoredCall6u.DI_st_matches ROM mem S p zp ds flush ra sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | S4HighWater => pose proof (DeflStoredCall6u.DI_st_high_water ROM mem S p zp ds flush ra sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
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
Proof.
  intros a b Ha Hb. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia.
  destruct (Z.ltb_spec a (2 ^ 31)), (Z.ltb_spec b (2 ^ 31)); split; intros; lia.
Qed.

Lemma sx32_u64_ge : forall w d, 0 <= w <= d -> d < 2 ^ 32 -> w < 2 ^ 31 -> w <= szwrap 32 d mod 2 ^ 64.
Proof. intros w d Hw Hd Hw2. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia. destruct (Z.ltb_spec d (2 ^ 31)); lia. Qed.

Lemma lxor_ne_ge1 : forall a b, 0 <= a -> 0 <= b -> a <> b -> 1 <= Z.lxor a b.
Proof.
  intros a b Ha Hb Hab. assert (H0 : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; split; intros; lia).
  destruct (Z.eq_dec (Z.lxor a b) 0) as [E|E]; [apply (proj1 (Z.lxor_eq_0_iff _ _)) in E; lia | lia].
Qed.

(* UBSan's pointer-overflow check on p - n (p > n > 0): (p <> 0) xor (p - n == 0) *)
Lemma ptr_sub_ok : forall P w, 0 <= w < P -> Z.lxor (if 0 <? P then 1 else 0) (if Z.lxor P w <? 1 then 1 else 0) <> 0.
Proof.
  intros P w H. replace (0 <? P) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (Z.lxor P w <? 1) with false by (symmetry; apply Z.ltb_ge; apply lxor_ne_ge1; lia).
  intro E. vm_compute in E. discriminate E.
Qed.

Lemma lor4_ne : 0 <= flush <= 5 -> flush <> 0 -> flush <> 4 -> Z.lor flush 4 <> 4.
Proof.
  intros Hf H0 H4. assert (E : flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 5) by lia.
  destruct E as [E|[E|[E|E]]]; rewrite E; discriminate.
Qed.

(* DeflStored6u_1.szw_sub is exported with _1's section arguments; a local copy *)
Lemma szw_sub4 : forall a b, szwrap 32 (szwrap 32 a - b) = szwrap 32 (a - b).
Proof. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zminus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zminus_mod. reflexivity. Qed.

Local Ltac e1_side :=
  first [ lazymatch goal with |- szwrap 32 ?a mod _ = szwrap 32 ?b mod _ => replace b with a by lia; reflexivity end
        | lazymatch goal with |- szwrap 32 ?a mod _ <> szwrap 32 ?b mod _ =>
            let E := fresh in intro E; apply (proj1 (sx32_u64_eq a b ltac:(lia) ltac:(lia))) in E; lia end
        | rewrite szw_sub4; apply sx32_u64_ge; lia
        | rewrite szw_sub4, (szwrap_small 32) by lia; rewrite Z.mod_small by lia; lia ].

Local Ltac e10_side :=
  first [ lazymatch goal with F : flush = _ |- Z.lor flush 4 = 4 => rewrite F; reflexivity end
        | apply lor4_ne; [lia | assumption | assumption]
        | lazymatch goal with |- szwrap 32 ?a mod _ <> 0 =>
            let E := fresh in intro E; apply (proj1 (szwrap32_u64_zero a ltac:(lia))) in E; lia end
        | rewrite Z.mod_small by lia; lia ].

(* ------------------------------------------------------------------ *)
(* +0x35c: used == 0 ? +0x4a0 : used >= w_size ? +0x458 : +0x380 (s4 := used) *)
(* ------------------------------------------------------------------ *)

Definition e1_pc (X : deflate_state) : word :=
  if su X =? 0 then ((waddr! (AddrU.f_deflate_stored + 0x4b4)) : word)
  else if ws <=? su X then ((waddr! (AddrU.f_deflate_stored + 0x46c)) : word)
  else ((waddr! (AddrU.f_deflate_stored + 0x394)) : word).

Lemma e1_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw strm -> 0 <= cs_avail_in (ds_strm X) <= A0 -> A0 < 2 ^ 32 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x370)) : word) m s6u_rom) (mkst R (e1_pc X) m s6u_rom)
    /\ HREGS R
    /\ (su X <> 0 -> getr R 10 = zw strm /\ getr R 12 = zw ws /\ getr R 9 = zw (szwrap 32 (su X)))
    /\ (forall r : reg, reg_in r [9; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hai HA0. open_di HDI. open_hregs HRG.
  pose proof (zsl_avail_in s6u_segs _ _ _ _ _ Zs) as C8. pose proof (ds6u_w_size _ _ _ _ Hsc) as C80.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  unfold e1_pc, su. destruct (Z.eqb_spec (A0 - cs_avail_in (ds_strm X)) 0) as [U0|U0];
    [| destruct (Z.leb_spec ws (A0 - cs_avail_in (ds_strm X))) as [U1|U1]].
  - run_open 10%nat [false; false; true] [RVal (EVar 40)] [(10, EVar 39%nat)] [(39%nat, 2 ^ 63); (40%nat, 2 ^ 32)]
      [strm; cs_avail_in (ds_strm X)] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e1_side | idtac "SIDE-E1A" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [intros Hc; exfalso; exact (Hc U0)|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-E1A" g end; fail ].
  - run_open 12%nat [false; false; false; true] [RVal (EVar 40); RVal (EVar 41)] [(10, EVar 39%nat)]
      [(39%nat, 2 ^ 63); (40%nat, 2 ^ 32); (41%nat, 2 ^ 31)] [strm; cs_avail_in (ds_strm X); ws] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e1_side | idtac "SIDE-E1B" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
                    split; [intros _; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
                            symex_reg HR (9%bv : reg) as A20; rewrite A20, szw_sub4; reflexivity|];
                    fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-E1B" g end; fail ].
  - run_open 12%nat [false; false; false; false] [RVal (EVar 40); RVal (EVar 41)] [(10, EVar 39%nat)]
      [(39%nat, 2 ^ 63); (40%nat, 2 ^ 32); (41%nat, 2 ^ 31)] [strm; cs_avail_in (ds_strm X); ws] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e1_side | idtac "SIDE-E1C" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
                    split; [intros _; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
                            symex_reg HR (9%bv : reg) as A20; rewrite A20, szw_sub4; reflexivity|];
                    fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-E1C" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x380: used < window_size - strstart ? +0x3e4 : the slide (strstart -= w_size, memcpy(window, window + w_size,
   strstart) ret +0x3c0) *)
(* ------------------------------------------------------------------ *)

Definition e2_slide (X : deflate_state) (u : Z) : bool := ds_window_size X - ds_strstart X <=? u.

Lemma e2_noslide : forall regs m1 m X u,
  DI m1 m X -> HREGS regs -> getr regs 9 = zw u -> getr regs 12 = zw ws -> 0 < u < ws ->
  0 <= ds_strstart X <= ds_window_size X -> ds_window_size X <= 2 * ws -> e2_slide X u = false ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x394)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x3f8)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 18 = zw u /\ getr R 11 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [10; 11; 13; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X u HDI HRG P20 P12 Hu Hss Hwsz Hsl. open_di HDI. open_hregs HRG.
  pose proof (DeflStored6u_1.ds6u_window_size _ _ _ _ Hsc) as C104. pose proof (ds6u_strstart _ _ _ _ Hsc) as C172.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  unfold e2_slide in Hsl. apply Z.leb_gt in Hsl.
  run_open 10%nat [true] [RVal (EVar 41); RVal (EVar 42)] [(9, EVar 39%nat); (12, EVar 40%nat)]
    [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31)] [u; ws; ds_window_size X; ds_strstart X] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E2N" g; fail end.
  first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-E2N" g end; fail ].
Qed.

Lemma e2_slide_blk : forall regs m1 m X u,
  DI m1 m X -> HREGS regs -> getr regs 9 = zw u -> getr regs 12 = zw ws -> 0 < u < ws ->
  ws <= ds_strstart X <= ds_window_size X -> ds_window_size X <= 2 * ws -> e2_slide X u = true ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x394)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_memcpy) : word) M s6u_rom)
    /\ DI m1 M (set_strstart X (ds_strstart X - ws))
    /\ HREGS R /\ getr R 18 = zw u /\ getr R 10 = zw W /\ getr R 11 = zw (W + ws) /\ getr R 12 = zw (ds_strstart X - ws)
    /\ getr R 1 = ((waddr! (AddrU.f_deflate_stored + 0x3d4)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X u HDI HRG P20 P12 Hu Hss Hwsz Hsl. open_di HDI. open_hregs HRG.
  pose proof (DeflStored6u_1.ds6u_window_size _ _ _ _ Hsc) as C104. pose proof (ds6u_strstart _ _ _ _ Hsc) as C172.
  pose proof (ds6u_window _ _ _ _ Hsc) as C96. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  unfold e2_slide in Hsl. apply Z.leb_le in Hsl.
  run_open 20%nat [false; false; false; false] [RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)] [(9, EVar 39%nat); (12, EVar 40%nat)]
    [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31); (43%nat, 2 ^ 63)] [u; ws; ds_window_size X; ds_strstart X; W] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E2S" g; fail end.
  clear_aparts. fwd4 [S4Strstart].
  first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-E2S" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x3c0 (the slide's memcpy returned): matches < 2 ? matches++; strstart < insert ? insert := strstart; on to +0x3e4 *)
(* ------------------------------------------------------------------ *)

Definition e3_st (X : deflate_state) : deflate_state :=
  let t := if ds_matches X <? 2 then set_matches X (ds_matches X + 1) else X in
  if ds_strstart t <? ds_insert t then set_insert t (ds_strstart t) else t.

Lemma e3_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_matches X < 2 ^ 31 -> 0 <= ds_insert X < 2 ^ 31 -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x3d4)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x3f8)) : word) M s6u_rom)
    /\ DI m1 M (e3_st X) /\ HREGS R /\ getr R 11 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hmt Hin Hss. open_di HDI. open_hregs HRG.
  pose proof (ds6u_matches _ _ _ _ Hsc) as C5928. pose proof (ds6u_insert _ _ _ _ Hsc) as C5932.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as C172.
  unfold e3_st. cbv zeta. destruct (Z.ltb_spec (ds_matches X) 2) as [M2|M2].
  - assert (Ess : ds_strstart (set_matches X (ds_matches X + 1)) = ds_strstart X) by reflexivity.
    assert (Ein' : ds_insert (set_matches X (ds_matches X + 1)) = ds_insert X) by reflexivity.
    rewrite Ess, Ein'. destruct (Z.ltb_spec (ds_strstart X) (ds_insert X)) as [I1|I1].
    + run_open 14%nat [false; false] [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)] NoPins
        [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31)] [ds_matches X; ds_insert X; ds_strstart X] X.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E3A" g; fail end.
      clear_aparts. fwd4 [S4Matches; S4Insert].
      first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-E3A" g end; fail ].
    + run_open 14%nat [false; true] [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)] NoPins
        [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31)] [ds_matches X; ds_insert X; ds_strstart X] X.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E3B" g; fail end.
      clear_aparts. fwd4 [S4Matches].
      first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-E3B" g end; fail ].
  - destruct (Z.ltb_spec (ds_strstart X) (ds_insert X)) as [I1|I1].
    + run_open 14%nat [true; false] [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)] NoPins
        [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31)] [ds_matches X; ds_insert X; ds_strstart X] X.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E3C" g; fail end.
      clear_aparts. fwd4 [S4Insert].
      first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-E3C" g end; fail ].
    + run_open 14%nat [true; true] [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)] NoPins
        [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31)] [ds_matches X; ds_insert X; ds_strstart X] X.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E3D" g; fail end.
      first [ solve [ ex2; split; [exact Hms|]; split; [the_DI|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-E3D" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x3e4: memcpy(window + strstart, next_in - used, used) ret +0x42c *)
(* ------------------------------------------------------------------ *)

Lemma e4_blk : forall regs m1 m X u,
  DI m1 m X -> HREGS regs -> getr regs 18 = zw u -> getr regs 11 = zw (ds_strstart X) ->
  0 < u -> 0 <= ds_strstart X -> ds_strstart X + u <= 2 * ws -> u <= cs_next_in (ds_strm X) <= arr_len (cs_input (ds_strm X)) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x3f8)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_memcpy) : word) m s6u_rom)
    /\ HREGS R /\ getr R 18 = zw u /\ getr R 10 = zw (W + ds_strstart X) /\ getr R 11 = zw (INP + cs_next_in (ds_strm X) - u)
    /\ getr R 12 = zw u /\ getr R 1 = ((waddr! (AddrU.f_deflate_stored + 0x440)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X u HDI HRG P18 P11 Hu Hss Hsu Hni. open_di HDI. open_hregs HRG.
  pose proof (ds6u_window _ _ _ _ Hsc) as C96. pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_next_in s6u_segs _ _ _ _ _ Zs) as CN. rewrite Z.add_0_r in CN. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  rewrite Ein in Hni.
  run_open 20%nat [false; false; false; false; false] [RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)] [(11, EVar 39%nat); (18, EVar 40%nat)]
    [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 63); (43%nat, 2 ^ 63)]
    [ds_strstart X; u; W; strm; INP + cs_next_in (ds_strm X)] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E4" g; fail end.
  first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-E4" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x42c (the copy returned): strstart += used, insert += MIN(used, w_size - insert); j +0x494 (a0 = strstart) *)
(* ------------------------------------------------------------------ *)

Definition e5_ins (X : deflate_state) (u : Z) : Z := ds_insert X + MIN u (wrap32 (ws - ds_insert X)).

Lemma e5_blk : forall regs m1 m X u,
  DI m1 m X -> HREGS regs -> getr regs 9 = zw u -> 0 < u < 2 ^ 31 -> 0 <= ds_strstart X -> ds_strstart X + u < 2 ^ 31 ->
  0 <= ds_insert X <= 2 * ws ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x440)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x4a8)) : word) M s6u_rom)
    /\ DI m1 M (set_insert (set_strstart X (ds_strstart X + u)) (e5_ins X u))
    /\ HREGS R /\ getr R 10 = zw (ds_strstart X + u)
    /\ (forall r : reg, reg_in r [9; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X u HDI HRG P20 Hu Hss Hsu Hin. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as C172. pose proof (ds6u_w_size _ _ _ _ Hsc) as C80.
  pose proof (ds6u_insert _ _ _ _ Hsc) as C5932. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  unfold e5_ins, MIN.
  destruct (Z.le_gt_cases (ds_insert X) ws) as [I0|I0].
  2: { (* insert > w_size: w_size - insert < 0, the count stays *)
    assert (Ew : wrap32 (ws - ds_insert X) = ws - ds_insert X + 2 ^ 32)
      by (rewrite wrap32_mod; symmetry; apply (Z.mod_unique _ _ (-1)); lia).
    rewrite Ew. replace (ws - ds_insert X + 2 ^ 32 <? u) with false by (symmetry; apply Z.ltb_ge; lia).
    run_open 14%nat [true] [RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)] [(9, EVar 39%nat)]
      [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31)] [u; ds_strstart X; ws; ds_insert X] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g =>
      first [ rewrite (szwrap_small 32) by lia;
              rewrite <- (Z.mod_unique (ws - ds_insert X) (2 ^ 64) (-1) (ws - ds_insert X + 2 ^ 64)) by lia; lia
            | idtac "SIDE-E5C" g; fail ] end.
    clear_aparts. fwd4 [S4Strstart; S4Insert].
    first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-E5C" g end; fail ]. }
  rewrite wrap32_mod, (Z.mod_small (ws - ds_insert X)) by lia.
  destruct (Z.ltb_spec u (ws - ds_insert X)) as [T|T].
  - replace (ws - ds_insert X <? u) with false by (symmetry; apply Z.ltb_ge; lia).
    run_open 14%nat [true] [RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)] [(9, EVar 39%nat)]
      [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31)] [u; ds_strstart X; ws; ds_insert X] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E5A" g; fail end.
    clear_aparts. fwd4 [S4Strstart; S4Insert].
    first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-E5A" g end; fail ].
  - replace (if ws - ds_insert X <? u then ws - ds_insert X else u) with (ws - ds_insert X)
      by (destruct (Z.ltb_spec (ws - ds_insert X) u); lia).
    run_open 14%nat [false] [RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)] [(9, EVar 39%nat)]
      [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31)] [u; ds_strstart X; ws; ds_insert X] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E5B" g; fail end.
    clear_aparts. fwd4 [S4Strstart; S4Insert].
    first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-E5B" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x458 (used >= w_size): matches := 2, memcpy(window, next_in - w_size, w_size) ret +0x488 *)
(* ------------------------------------------------------------------ *)

Lemma e6_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw strm -> getr regs 12 = zw ws ->
  ws <= cs_next_in (ds_strm X) <= arr_len (cs_input (ds_strm X)) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x46c)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_memcpy) : word) M s6u_rom)
    /\ DI m1 M (set_matches X 2)
    /\ HREGS R /\ getr R 10 = zw W /\ getr R 11 = zw (INP + cs_next_in (ds_strm X) - ws) /\ getr R 12 = zw ws
    /\ getr R 1 = ((waddr! (AddrU.f_deflate_stored + 0x49c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P12 Hni. open_di HDI. open_hregs HRG.
  pose proof (ds6u_window _ _ _ _ Hsc) as C96. pose proof (zsl_next_in s6u_segs _ _ _ _ _ Zs) as CN. rewrite Z.add_0_r in CN.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. rewrite Ein in Hni.
  run_open 16%nat [false; false] [RVal (EVar 41); RVal (EVar 42)] [(10, EVar 39%nat); (12, EVar 40%nat)]
    [(39%nat, 2 ^ 63); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 63)] [strm; ws; INP + cs_next_in (ds_strm X); W] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [apply ptr_sub_ok; lia | idtac "SIDE-E6" g; fail] end.
  clear_aparts. fwd4 [S4Matches].
  first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-E6" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x488 (the w_size copy returned): strstart := insert := w_size; on to +0x494 (a0 = w_size) *)
(* ------------------------------------------------------------------ *)

Lemma e7_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x49c)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x4a8)) : word) M s6u_rom)
    /\ DI m1 M (set_insert (set_strstart X ws) ws) /\ HREGS R /\ getr R 10 = zw ws
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG. open_di HDI. open_hregs HRG.
  pose proof (ds6u_w_size _ _ _ _ Hsc) as C80. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  run_open 8%nat NoDirs [RVal (EVar 39)] NoPins [(39%nat, 2 ^ 31)] [ws] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E7" g; fail end.
  clear_aparts. fwd4 [S4Strstart; S4Insert].
  first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-E7" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x494: block_start := zext32 a0 *)
(* ------------------------------------------------------------------ *)

Lemma e8_blk : forall regs m1 m X v,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x4a8)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x4b4)) : word) M s6u_rom)
    /\ DI m1 M (set_block_start X v) /\ HREGS R
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X v HDI HRG P10 Hv. open_di HDI. open_hregs HRG.
  run_open 6%nat NoDirs NoReads [(10, EVar 39%nat)] [(39%nat, 2 ^ 31)] [v] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E8" g; fail end.
  clear_aparts. fwd4 [S4BlockStart].
  first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-E8" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x4a0: high_water < strstart ? high_water := strstart; on to +0x4b0 (a1 = strstart) *)
(* ------------------------------------------------------------------ *)

Definition e9_st (X : deflate_state) : deflate_state :=
  if ds_high_water X <? ds_strstart X then set_high_water X (ds_strstart X) else X.

Lemma e9_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_high_water X < 2 ^ 63 -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x4b4)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x4c4)) : word) M s6u_rom)
    /\ DI m1 M (e9_st X) /\ HREGS R /\ getr R 11 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hhw Hss. open_di HDI. open_hregs HRG.
  pose proof (DeflStored6u_1.ds6u_high_water _ _ _ _ Hsc) as C5944. pose proof (ds6u_strstart _ _ _ _ Hsc) as C172.
  unfold e9_st. destruct (Z.ltb_spec (ds_high_water X) (ds_strstart X)) as [T|T].
  - run_open 8%nat [false] [RVal (EVar 39); RVal (EVar 40)] NoPins [(39%nat, 2 ^ 63); (40%nat, 2 ^ 31)] [ds_high_water X; ds_strstart X] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E9A" g; fail end.
    clear_aparts. fwd4 [S4HighWater].
    first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-E9A" g end; fail ].
  - run_open 8%nat [true] [RVal (EVar 39); RVal (EVar 40)] NoPins [(39%nat, 2 ^ 63); (40%nat, 2 ^ 31)] [ds_high_water X; ds_strstart X] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-E9B" g; fail end.
    first [ solve [ ex2; split; [exact Hms|]; split; [the_DI|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-E9B" g end; fail ].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x4b0: last ? return 3 : (flush not in {0, 4} && avail_in == 0 && block_start == strstart) ? return 1 : +0x4f0 *)
(* ------------------------------------------------------------------ *)

(* lst = (last <> 0); s3 = (lst ? 0 : 1). zlib 1.4 (                  ): flush is read back from its spill
   (`ld a0,0(sp)` at +0x4c8; 1.3.1 kept it in s1), and `return finish_done` goes through +0x748 (`li a1,8; sw a1,16(s5)`:
   bi_used := 8, [biu_blk]) before the epilogue at +0x750 *)
Definition e10_ret (X : deflate_state) (lst : bool) : bool :=
  lst || (negb (flush =? 0) && negb (flush =? 4) && (cs_avail_in (ds_strm X) =? 0) && (ds_strstart X =? ds_block_start X)).
Definition e10_pc (X : deflate_state) (lst : bool) : word :=
  if lst then ((waddr! (AddrU.f_deflate_stored + 0x748)) : word)
  else if e10_ret X lst then ((waddr! (AddrU.f_deflate_stored + 0x750)) : word)
  else ((waddr! (AddrU.f_deflate_stored + 0x508)) : word).

Lemma lor4_eq : 0 <= flush <= 5 -> (Z.lor flush 4 =? 4) = (flush =? 0) || (flush =? 4).
Proof.
  intros Hf. assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity.
Qed.

Lemma e10_blk : forall regs m1 m X (lst : bool),
  DI m1 m X -> HREGS regs -> getr regs 19 = zw (if lst then 0 else 1) -> getr regs 11 = zw (ds_strstart X) ->
  cell s6u_segs m SP 8 flush ->
  0 <= ds_strstart X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> 0 <= ds_block_start X < 2 ^ 63 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x4c4)) : word) m s6u_rom) (mkst R (e10_pc X lst) m s6u_rom)
    /\ HREGS R /\ getr R 11 = zw (ds_strstart X)
    /\ (e10_ret X lst = true -> getr R 10 = zw (if lst then 3 else 1))
    /\ (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X lst HDI HRG P19 P11 CSP Hss Hai Hbs. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in s6u_segs _ _ _ _ _ Zs) as C8.
  pose proof (ds6u_block_start _ _ _ _ Hsc) as C152.
  unfold e10_pc, e10_ret. destruct lst; cbv beta iota in P19; cbn [orb].
  - run_open 8%nat [true] NoReads [(19, ELit 0); (11, EVar 39%nat)] [(39%nat, 2 ^ 31)] [ds_strstart X] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e10_side | idtac "SIDE-E10F" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|]; split; [intros _; reg1 HR Hfr|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-E10F" g end; fail ].
  - destruct (Z.eq_dec flush 0) as [F0|F0];
      [rewrite (proj2 (Z.eqb_eq flush 0) F0) | rewrite (proj2 (Z.eqb_neq flush 0) F0);
       destruct (Z.eq_dec flush 4) as [F4|F4]; [rewrite (proj2 (Z.eqb_eq flush 4) F4) | rewrite (proj2 (Z.eqb_neq flush 4) F4)]];
      cbn [negb andb orb].
    + run_open 10%nat [false; true] [RVal (EVar 34)] [(19, ELit 1); (11, EVar 39%nat)] [(39%nat, 2 ^ 31)] [ds_strstart X] X.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e10_side | idtac "SIDE-E10A" g; fail] end.
      first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|]; split; [discriminate|]; fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-E10A" g end; fail ].
    + run_open 10%nat [false; true] [RVal (EVar 34)] [(19, ELit 1); (11, EVar 39%nat)] [(39%nat, 2 ^ 31)] [ds_strstart X] X.
      5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e10_side | idtac "SIDE-E10B" g; fail] end.
      first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|]; split; [discriminate|]; fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-E10B" g end; fail ].
    + destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [A0'|A0']; cbn [andb].
      * destruct (Z.eqb_spec (ds_strstart X) (ds_block_start X)) as [B0|B0].
        -- run_open 16%nat [false; false; false; false; false; false] [RVal (EVar 34); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
             [(19, ELit 1); (11, EVar 39%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 32); (42%nat, 2 ^ 63)]
             [ds_strstart X; strm; cs_avail_in (ds_strm X); ds_block_start X] X.
           5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
           all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e10_side | idtac "SIDE-E10E" g; fail] end.
           first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|]; split; [intros _; reg1 HR Hfr|]; fr_weak Hfr ]
                 | match goal with |- ?g => idtac "FIN-E10E" g end; fail ].
        -- run_open 16%nat [false; false; false; false; false; true] [RVal (EVar 34); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
             [(19, ELit 1); (11, EVar 39%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 32); (42%nat, 2 ^ 63)]
             [ds_strstart X; strm; cs_avail_in (ds_strm X); ds_block_start X] X.
           5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
           all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e10_side | idtac "SIDE-E10D" g; fail] end.
           first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|]; split; [discriminate|]; fr_weak Hfr ]
                 | match goal with |- ?g => idtac "FIN-E10D" g end; fail ].
      * run_open 14%nat [false; false; false; false; true] [RVal (EVar 34); RVal (EVar 40); RVal (EVar 41)]
          [(19, ELit 1); (11, EVar 39%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 32)]
          [ds_strstart X; strm; cs_avail_in (ds_strm X)] X.
        5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [e10_side | idtac "SIDE-E10C" g; fail] end.
        first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|]; split; [discriminate|]; fr_weak Hfr ]
              | match goal with |- ?g => idtac "FIN-E10C" g end; fail ].
Qed.


(* zlib 1.4 (                  ): deflate_stored's `if (last) s->bi_used = 8;` (`li a1,8; sw a1,16(s5)` at +0x748, s5 =
   S + 5928): bi_used (int, S + 5944) is a junk range of the layout (E1/DSLayout.dsl_upd_bi_used), so the store keeps
   DI at the same model state (E1/BitsLib.BR_st_bi_used; the frame Fd covers the state) *)
Lemma DI_st_bi_used : forall m1 m X v, DI m1 m X -> DI m1 (wbytes m (zw (S + 5944)) (Z_to_le_bytes 4 v)) X.
Proof.
  intros m1 m X v (HB & HR & HS3). split.
  - apply (BR_st_bi_used s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc
             (DeflKit6u.Fd S p zp ds sp DSTORED_FRAME6u) mem S p PBL
             (DeflKit6u.BRH_d ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u HH)); [| exact HB].
    unfold DeflKit6u.Fd, ZRF. apply sub_franges_later; apply sub_franges_here; unfold ds6_SIZE; lia.
  - split; [eapply (DeflKit6u.RZ_st_S ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u HH);
            [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia] | exact HS3].
Qed.

(* +0x748 -> +0x750: bi_used := 8 on both finish returns (finish_done from +0x504, finish_started from +0x744) *)
Lemma biu_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x748)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x750)) : word) M s6u_rom)
    /\ DI m1 M X /\ HREGS R
    /\ (forall r : reg, reg_in r [11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG. pose proof HDI as HDI0. open_di HDI. open_hregs HRG.
  run_open 4%nat NoDirs NoReads NoPins NoBounds (@nil Z) X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  lazymatch type of Hms with msteps _ _ (mkst ?R _ (wbytes ?M0 (zw ?a) (Z_to_le_bytes 4 ?v)) _) =>
    assert (Ea : a = S + 5944) by lia;
    exists R, (wbytes M0 (zw a) (Z_to_le_bytes 4 v)); split; [exact Hms|];
    split; [try rewrite Ea; apply DI_st_bi_used; exact HDI0|] end.
  split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

End Walk.
End FXG.
