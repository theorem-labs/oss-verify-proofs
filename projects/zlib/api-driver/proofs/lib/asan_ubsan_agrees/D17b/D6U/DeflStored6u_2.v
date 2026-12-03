(*                SPEED edition (             ,           ) of this       text: proof-only (    ): text-local symex_open / ob_* / run_open / runT_open (the open-assert method of this family's Lmatch6u_run edition, by                      ): its line-leading runs leave symex's five side-condition asserts open, each closed in its own sentence (last goal first) by symex's own tactic and run_gen's tail, the heavy ones one side condition per sentence (ob_X_pre, then ob_X_one per goal, last goal first; ob_X_left = ob_X_one without its failing closers for a side condition that stays open and is closed later as before; the goal counts from a timed      ); statements unchanged. *)
(*         (Part D, unit E, E3 route (iii),           ): deflate_stored on the dsl image (D6U), the loop body after the
   header block: +0x15c (LEN / NLEN into pending_buf, then flush_pending), +0x224 / +0x284 (the copy from the window),
   +0x2e8 / +0x308 (read_buf into next_out). Kit from DeflStored6u_1 (                  ). *)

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
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2 ZChkAdl.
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
Lemma spb_spb : forall X a b, set_pending_buf (set_pending_buf X a) b = set_pending_buf X b.
Proof. intros [] a b. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* +0x15c: put_short / put_short of len and ~len into pending_buf[pending - 4 .. pending - 1] (each store with UBSan's
   pointer-overflow checks), then flush_pending(strm), ret +0x224 (s4 := sext.w s4) *)
(* ------------------------------------------------------------------ *)

Lemma b3_blk : forall regs m1 m X len left,
  DI m1 m X -> HREGS regs -> getr regs 18 = zw len -> getr regs 9 = zw left ->
  0 <= len < 65536 -> 0 <= left < 2 ^ 31 -> 4 <= ds_pending X <= PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x16c)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (hdr4 X len)
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrU.f_deflate_stored + 0x230)) : word)
    /\ getr R 18 = zw len /\ getr R 9 = zw left
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X len left HDI HRG P18 P20 Hl Hlf Hp. open_di HDI. open_hregs HRG.
  pose proof (ds6u_pending_buf _ _ _ _ Hsc) as C16. pose proof (ds6u_pending _ _ _ _ Hsc) as C40.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  apartF 1%nat 5%nat A15. pose proof (wf_lbs _ HWF) as Wlbs.
  run_open 80%nat [false; false; false; false; false; false; false; false; false; false; false; false]
    [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)] [(18, EVar 42%nat); (9, EVar 43%nat)]
    [(39%nat, 2 ^ 63); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 65536); (43%nat, 2 ^ 31)]
    [PB; ds_pending X; strm; len; left] X;
    try lia.
  5: ob_sok_pre. 11: ob_sok_one. 10: ob_sok_one. 9: ob_sok_one. 8: ob_sok_one. 7: ob_sok_one. 6: ob_sok_one.
  5: ob_sok_one. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_pre. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one.
  13: ob_sc_one. 12: ob_sc_one. 11: ob_sc_one. 10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: ob_sc_one. 6: ob_sc_one.
  5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: ob_sc_one. 1: ob_sc_one.
  clear_aparts.
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
    [KPb (ds_pending X - 4) len; KPb (ds_pending X - 3) (len / 2 ^ 8); KPb (ds_pending X - 2) (Z.lxor len (-1));
     KPb (ds_pending X - 1) (Z.lxor len (-1) mod 2 ^ 32 / 2 ^ 8)].
  ex2. split; [exact Hms|]. split.
  { eq_DI. unfold hdr4. cbv zeta.
    cbn [set_tree_fc tree_fc]; dsred. rewrite !spb_spb, Z.lxor_m1_r, !Z.shiftr_div_pow2, wrap32_mod by lia. reflexivity. }
  split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x224: left == 0 ? +0x2e8 : s5 = min(len, left), memcpy(next_out, window + block_start, s5) ret +0x284
   (s4 := zext32 s5) *)
(* ------------------------------------------------------------------ *)

Definition b4_L (len left : Z) : Z := if len <? left then len else left.

(* zlib 1.4 (                  ): left is in s1 (1.3.1: s4) and the copy length min(len, left) in s4 only
   (1.3.1: s5, then s4) *)
Lemma b4_zero : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 9 = zw 0 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x230)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x2ec)) : word) m s6u_rom)
    /\ HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P9. open_di HDI. open_hregs HRG.
  run_open 4%nat [true] NoReads [(9, ELit 0)] NoBounds (@nil Z) X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

Lemma b4_copy : forall regs m1 m X len left,
  DI m1 m X -> HREGS regs -> getr regs 18 = zw len -> getr regs 9 = zw left ->
  0 <= len < 65536 -> 0 < left < 2 ^ 31 -> 0 <= ds_block_start X < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x230)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_memcpy) : word) m s6u_rom)
    /\ HREGS R /\ getr R 18 = zw len /\ getr R 20 = zw (b4_L len left)
    /\ getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (W + ds_block_start X)
    /\ getr R 12 = zw (b4_L len left) /\ getr R 1 = ((waddr! (AddrU.f_deflate_stored + 0x288)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 20]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X len left HDI HRG P18 P9 Hl Hlf Hbs. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (ds6u_window _ _ _ _ Hsc) as C96. pose proof (ds6u_block_start _ _ _ _ Hsc) as C152.
  pose proof (zsl_next_out s6u_segs _ _ _ _ _ Zs) as C24. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  unfold b4_L. destruct (Z.ltb_spec len left) as [T|T].
  - run_open 30%nat [false; true; false; false; false; false]
      [RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44)] [(18, EVar 39%nat); (9, EVar 40%nat)]
      [(39%nat, 65536); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 63); (43%nat, 2 ^ 31); (44%nat, 2 ^ 63 + 1)]
      [len; left; strm; W; ds_block_start X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run_open 30%nat [false; false; false; false; false; false]
      [RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44)] [(18, EVar 39%nat); (9, EVar 40%nat)]
      [(39%nat, 65536); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 63); (43%nat, 2 ^ 31); (44%nat, 2 ^ 63 + 1)]
      [len; left; strm; W; ds_block_start X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x284 (memcpy returned): next_out += L, avail_out -= L, total_out += L, block_start += L (UBSan's signed-overflow
   check on it), s2 := len - L; on to +0x2e8 *)
(* ------------------------------------------------------------------ *)

Lemma b5_blk : forall regs m1 m X len L,
  DI m1 m X -> HREGS regs -> getr regs 18 = zw len -> getr regs 20 = zw L ->
  0 <= L <= len -> len < 65536 -> L <= cs_avail_out (ds_strm X) -> 0 <= ds_block_start X -> ds_block_start X + L <= 2 * ws ->
  0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x288)) : word)
                      (wbytes m (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))))
                              (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L))) s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x2ec)) : word) M s6u_rom)
    /\ DI m1 M (awpost X L)
    /\ HREGS R /\ getr R 18 = zw (len - L)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 18; 20]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X len L HDI HRG P18 P20 HL0 Hl Hla Hbs0 Hbs1 Htot. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (ds6u_block_start _ _ _ _ Hsc) as C152.
  pose proof (zsl_next_out s6u_segs _ _ _ _ _ Zs) as C24. pose proof (zsl_avail_out s6u_segs _ _ _ _ _ Zs) as C32.
  pose proof (zsl_total_out s6u_segs _ _ _ _ _ Zs) as C40. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_ao _ HWF) as Wao.
  apartF 1%nat 7%nat A17. apartF 6%nat 7%nat A67.
  pose proof (fbytes_length (arr_get (ds_window X)) (Z.to_nat L) (ds_block_start X)) as Lbw.
  pose proof (cell_write_other s6u_segs m S 8 strm (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
                (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) C0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D0.
  pose proof (cell_write_other s6u_segs m (strm + 24) 8 _ (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
                (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) C24 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D24.
  pose proof (cell_write_other s6u_segs m (strm + 32) 4 _ (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
                (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) C32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D32.
  pose proof (cell_write_other s6u_segs m (strm + 40) 8 _ (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
                (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) C40 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D40.
  pose proof (cell_write_other s6u_segs m (S + 152) 8 _ (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
                (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) C152 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D152.
  pose proof (fun x Hx => wbytes_grows (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) m
                            (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))) _ (MS x Hx)) as MS0.
  pose proof (fun x Hx => wbytes_grows (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)) m
                            (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))) _ (MZm x Hx)) as MZ0.
  cbv beta in MS0, MZ0. clear C0 C24 C32 C40 C152.
  remember (wbytes m (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))) (fbytes (arr_get (ds_window X)) (ds_block_start X) (Z.to_nat L)))
    as M0 eqn:EM0.
  run_open 40%nat [false; false; false; false; false]
    [RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45)]
    [(18, EVar 39%nat); (20, EVar 40%nat)]
    [(39%nat, 65536); (40%nat, 65536); (41%nat, 2 ^ 63); (42%nat, 2 ^ 63 + 1); (43%nat, 2 ^ 32); (44%nat, 2 ^ 64); (45%nat, 2 ^ 31)]
    [len; L; strm; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_out (ds_strm X); cs_total_out (ds_strm X);
     ds_block_start X] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  rewrite DeflSlow6_2_free.le_bytes_sx32 in Hms.
  pose proof (DeflStoredCall6u.aw_finish ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u HH m1 m X (Z.to_nat L)
                (cs_total_out (ds_strm X) + L) HDI) as HA.
  cbv zeta in HA. rewrite !Z2Nat.id in HA by lia.
  specialize (HA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl).
  subst M0.
  ex2. split; [exact Hms|]. split; [exact HA|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x2e8: len == 0 ? +0xa0 : read_buf(strm, next_out, len) ret +0x308 *)
(* ------------------------------------------------------------------ *)

Lemma b6_zero : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 18 = zw 0 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x2ec)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0xa4)) : word) m s6u_rom)
    /\ HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P18. open_di HDI. open_hregs HRG.
  run_open 4%nat [true] NoReads [(18, ELit 0)] NoBounds (@nil Z) X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

Lemma b6_call : forall regs m1 m X len,
  DI m1 m X -> HREGS regs -> getr regs 18 = zw len -> 0 < len < 65536 -> 0 < cs_avail_out (ds_strm X) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x2ec)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_read_buf) : word) m s6u_rom)
    /\ HREGS R /\ getr R 18 = zw len /\ getr R 10 = zw strm
    /\ getr R 11 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 12 = zw len
    /\ getr R 1 = ((waddr! (AddrU.f_deflate_stored + 0x30c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X len HDI HRG P18 Hl Hao1. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_next_out s6u_segs _ _ _ _ _ Zs) as C24.
  run_open 10%nat [false; false; false] [RVal (EVar 40); RVal (EVar 41)] [(18, EVar 39%nat)]
    [(39%nat, 65536); (40%nat, 2 ^ 63); (41%nat, 2 ^ 63)]
    [len; strm; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x308 (read_buf returned, the copied bytes at next_out): next_out += len, avail_out -= len, total_out += len (the
   emit, DeflStoredCall6u.emit_finish); j +0xa0 *)
(* ------------------------------------------------------------------ *)

Lemma b7_blk : forall regs m1 m X len (src : arr) (so : Z),
  DI m1 m X -> HREGS regs -> getr regs 18 = zw len -> 0 < len < 65536 -> len <= cs_avail_out (ds_strm X) -> 0 <= so ->
  0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  cells s6u_segs m (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) 1 1 len
    (fun i => bnth (fbytes (arr_get src) so (Z.to_nat len)) (Z.to_nat i)) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x30c)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0xa4)) : word) M s6u_rom)
    /\ DI m1 M (set_strm X (cset_total_out (cset_avail_out (cs_emit (ds_strm X) (arr_slice src so len)) (cs_avail_out (ds_strm X) - len))
                                           (wrap64 (cs_total_out (ds_strm X) + len))))
    /\ HREGS R /\ getr R 18 = zw len
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X len src so HDI HRG P18 Hl Hla Hso Htot Hcl. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_next_out s6u_segs _ _ _ _ _ Zs) as C24. pose proof (zsl_avail_out s6u_segs _ _ _ _ _ Zs) as C32.
  pose proof (zsl_total_out s6u_segs _ _ _ _ _ Zs) as C40. pose proof (wf_ao _ HWF) as Wao.
  run_open 30%nat [false; false; false; false; false]
    [RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)] [(18, EVar 39%nat)]
    [(39%nat, 65536); (40%nat, 2 ^ 63); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32); (43%nat, 2 ^ 64)]
    [len; strm; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_out (ds_strm X); cs_total_out (ds_strm X)] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  rewrite DeflSlow6_2_free.le_bytes_sx32 in Hms.
  pose proof (DeflStoredCall6u.emit_finish ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u HH m1 m X src so (Z.to_nat len)
                (cs_total_out (ds_strm X) + len) HDI) as HE.
  cbv zeta in HE. rewrite !Z2Nat.id in HE by lia.
  specialize (HE Hcl ltac:(lia) ltac:(lia) Hso ltac:(lia) eq_refl).
  ex2. split; [exact Hms|]. split; [exact HE|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0xa0: last (s3) <> 0 ? +0x354 : the loop head +0xa4; +0x354: s3 := 0, on to the exit +0x35c *)
(* ------------------------------------------------------------------ *)

Definition b8_pc (last : Z) : word :=
  if last =? 0 then ((waddr! (AddrU.f_deflate_stored + 0xa8)) : word) else ((waddr! (AddrU.f_deflate_stored + 0x368)) : word).

Lemma b8_blk : forall regs m1 m X last,
  DI m1 m X -> HREGS regs -> getr regs 19 = zw last -> 0 <= last <= 1 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0xa4)) : word) m s6u_rom) (mkst R (b8_pc last) m s6u_rom)
    /\ HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X last HDI HRG P19 Hl. open_di HDI. open_hregs HRG.
  unfold b8_pc. destruct (Z.eqb_spec last 0) as [T|T].
  - run_open 4%nat [false] NoReads [(19, EVar 39%nat)] [(39%nat, 2)] [last] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
  - run_open 4%nat [true] NoReads [(19, EVar 39%nat)] [(39%nat, 2)] [last] X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

Lemma b8b_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x368)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x370)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 19 = zw 0 /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 19]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  run_open 4%nat NoDirs [RVal (EVar 39)] NoPins [(39%nat, 2 ^ 63)] [strm] X.
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

End Walk.
End FXG.
