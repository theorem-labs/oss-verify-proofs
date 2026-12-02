(*                SPEED edition (             ,           ) of D17b/D6U/DeflHuff6u_1.v md5                                  (     's): proof-only (    ): text-local symex_open / ob_* / run_open / runT_open (the open-assert method of this family's Lmatch6u_run edition, by                      ): five runs (the two runT 80, two run 20, one run 6) leave symex's five side-condition asserts open, each closed in its own sentence (last goal first), the heavy ones one side condition per sentence (ob_X_pre, then ob_X_one per goal, last goal first; ob_X_left = ob_X_one without its failing closers for a side condition that stays open and is closed later as before; the goal counts from a timed      ) by symex's own tactic and run_gen's tail; the four-goal `all: run 12` one sentence per goal; statements unchanged. *)
(*           (Part D, unit E, E3 route (iii),           ): deflate_huff on the dsl image (D6U), the loop blocks.
   The cfg [dhCu] (block boundaries of deflate_huff at deflateCopy+0x15c, size 0x360), the callee-saved register invariant
   [HREGS], and one lemma per straight-line block of the loop: the lookahead test, the return from fill_window,
   the literal step, and the flush-block arms. Same kit and style as DeflSlow6u_1 .. _6. *)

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
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflSlow6u_5 DeflHuff6u_M.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* stops: every block boundary of deflate_huff, the three callees, and the UBSan trap (+0x35c). *)
Definition dhCu : cfg :=
  CFG dfFB [] [EVar 1%nat; EVar 35%nat]
      [(addr! (AddrU.f_deflate_huff + 0x4c)); (addr! (AddrU.f_deflate_huff + 0x5c)); (addr! (AddrU.f_deflate_huff + 0x64));
       (addr! (AddrU.f_deflate_huff + 0x15c)); (addr! (AddrU.f_deflate_huff + 0x1c8)); (addr! (AddrU.f_deflate_huff + 0x1d8));
       (addr! (AddrU.f_deflate_huff + 0x1f4)); (addr! (AddrU.f_deflate_huff + 0x24c)); (addr! (AddrU.f_deflate_huff + 0x2b8));
       (addr! (AddrU.f_deflate_huff + 0x2c8)); (addr! (AddrU.f_deflate_huff + 0x324)); (addr! (AddrU.f_deflate_huff + 0x334));
       (addr! (AddrU.f_deflate_huff + 0x350));
       AddrU.f_fill_window; AddrU.f__tr_flush_block; AddrU.f_flush_pending; (addr! (AddrU.f_deflate_huff + 0x374))] [].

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
Local Abbreviation SP := (sp - 64).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DHUFF_FRAME6u DHUFF_FR6u.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DHUFF_FRAME6u DHUFF_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DHUFF_FRAME6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DHUFF_FRAME6u DHUFF_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DHUFF_FRAME6u DHUFF_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DHUFF_FRAME6u DHUFF_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DHUFF_FRAME6u DHUFF_FR6u).

Let HL : ZRH6u DHUFF_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* ------------------------------------------------------------------ *)
(* Register invariant: s0 = S, sp, s1 = flush, s3 = S + 5888, s4 = S + 212 (dyn_ltree), s5 = ~s4, s2 = 0xffffffff *)
(* ------------------------------------------------------------------ *)

Definition HREGS (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 9 = zw flush /\ getr R 19 = zw (S + 5888) /\ getr R 20 = zw (S + 212)
  /\ getr R 21 = zw (Z.lxor (S + 212) (-1)) /\ getr R 18 = zw 4294967295.

Lemma HREGS_via : forall R R' L,
  HREGS R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 9; 19; 20; 21; 18]%bv = true ->
  HREGS R'.
Proof.
  intros R R' L (A8 & A2 & A9 & A19 & A20 & A21 & A18) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X9 & X19 & X20 & X21 & X18 & _).
  unfold HREGS. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

Local Abbreviation HREGS_via3 := HREGS_via.

Definition HPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 34%nat); (19, EAdd (EVar 32%nat) (ELit 5888)); (20, EAdd (EVar 32%nat) (ELit 212));
   (21, EXor (EAdd (EVar 32%nat) (ELit 212)) (ELit (-1))); (18, ELit 4294967295)].

(* only S, sp, flush and s2 pinned: the literal step pins s3 / s4 / s5 to their own variables *)
Definition HPINST : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 34%nat); (18, ELit 4294967295)].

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
    symex s6u_segs dhCu fuel dirs rdv pins vb NoRegions pv NoVals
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
    symex_open s6u_segs dhCu fuel dirs rdv pins vb NoRegions pv NoVals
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
  unfold DHUFF_FRAME6u in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DHUFF_FRAME6u, DHUFF_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P19 := fresh "P19" in let P20 := fresh "P20" in
  let P21 := fresh "P21" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P19 & P20 & P21 & P18).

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
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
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
(* +0x4c: the loop head, lookahead == 0 ?                              *)
(* ------------------------------------------------------------------ *)

Definition head_pc (X : deflate_state) : word :=
  if ds_lookahead X =? 0 then ((waddr! AddrU.f_fill_window) : word) else ((waddr! (AddrU.f_deflate_huff + 0x64)) : word).

Lemma head_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_huff + 0x4c)) : word) m s6u_rom) (mkst R (head_pc X) m s6u_rom)
    /\ HREGS R
    /\ (ds_lookahead X = 0 -> getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrU.f_deflate_huff + 0x5c)) : word))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hlk. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_lookahead _ _ _ _ Hsc) as C180.
  unfold head_pc. destruct (Z.eqb_spec (ds_lookahead X) 0) as [Hz|Hnz].
  - rewrite Hz in C180.
    run_open 6%nat [false] [RVal (ELit 0)] NoPins NoBounds (@nil Z) X.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros _; split; reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run 6%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros; exfalso; lia|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x5c: back from fill_window, lookahead still 0 -> +0x1f4           *)
(* ------------------------------------------------------------------ *)

Definition fillr_pc (X : deflate_state) : word :=
  if ds_lookahead X =? 0 then ((waddr! (AddrU.f_deflate_huff + 0x1f4)) : word) else ((waddr! (AddrU.f_deflate_huff + 0x64)) : word).

Lemma fillr_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_huff + 0x5c)) : word) m s6u_rom) (mkst R (fillr_pc X) m s6u_rom)
    /\ HREGS R
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hlk. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_lookahead _ _ _ _ Hsc) as C180.
  unfold fillr_pc. destruct (Z.eqb_spec (ds_lookahead X) 0) as [Hz|Hnz].
  - rewrite Hz in C180.
    run 6%nat [true] [RVal (ELit 0)] NoPins NoBounds (@nil Z) X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
  - run 6%nat [false] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x64: the literal step (match_length := 0, _tr_tally_lit, strstart++, lookahead--), then sym_next == sym_end ? *)
(* ------------------------------------------------------------------ *)

Definition lit_pc (X : deflate_state) : word :=
  if ds_sym_next X + 3 =? ds_sym_end X then ((waddr! (AddrU.f_deflate_huff + 0x15c)) : word) else ((waddr! (AddrU.f_deflate_huff + 0x4c)) : word).

Lemma lit_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  0 <= ds_strstart X -> 1 <= ds_lookahead X -> ds_strstart X + ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_huff + 0x64)) : word) m s6u_rom) (mkst R (lit_pc X) M s6u_rom)
    /\ DI m1 M (hlit_st X)
    /\ HREGS R
    /\ getr R 10 = zw (ds_strstart X + 1)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hs0 Hl1 Hsl Hsn0 Hsn3 Hse Hwb Hfc.
  open_di HDI. open_hregs HRG.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6u_window _ _ _ _ Hsc) as C96. pose proof (ds6u_strstart _ _ _ _ Hsc) as C172.
  pose proof (ds6u_lookahead _ _ _ _ Hsc) as C180. pose proof (ds6u_match_length _ _ _ _ Hsc) as C160.
  pose proof (ds6u_sym_buf _ _ _ _ Hsc) as C5888. rewrite Elbs in C5888. pose proof (ds6u_sym_end _ _ _ _ Hsc) as C5904.
  pose proof (ds6u_sym_next _ _ _ _ Hsc) as C5900.
  replace (S + 5904) with (S + 5888 + 16) in C5904 by lia. replace (S + 5900) with (S + 5888 + 12) in C5900 by lia.
  pose proof Har as (Cfc & _).
  unfold lit_pc.
  set (str := ds_strstart X) in *. set (la := ds_lookahead X) in *. set (sn := ds_sym_next X) in *.
  set (c := wb (ds_window X) str).
  assert (Ec : c = arr_get (ds_window X) str) by (subst c; apply wb_get; [intros j Hj; apply Hwb; rewrite <- Lw; exact Hj | rewrite Lw; lia]).
  pose proof (wb_range (ds_window X) str) as Rc. fold c in Rc.
  assert (Ecc : wrap8 c = c) by (rewrite wrap8_mod'; apply Z.mod_small; lia).
  apartF 1%nat 2%nat A12. apartF 1%nat 5%nat A15. apartF 2%nat 5%nat A25.
  Local Ltac lit_fin HDI Hms HRG HR Hfr X str sn c Ec Ecc Elbs :=
    clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KMatchLength; KSymNext; KPb (lbs + sn) 0; KSymNext; KPb (lbs + sn + 1) 0; KSymNext; KPb (lbs + sn + 2) c;
       KFc TL c (arr_get (ds_dyn_ltree_fc X) c + 1); KStrstart; KLookahead];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|];
    split; [ eq_DI; unfold hlit_st, hlit0; rewrite Elbs; subst str sn; rewrite <- Ec; st_close ltac:(rewrite Ecc) |];
    split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (sn + 3) (ds_sym_end X)) as [Hbf|Hnbf].
  - runT_open 80%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false]
      [RVal (EVar 40); RVal (EVar 35); RVal (EVar 37); RVal (EAdd (EVar 38%nat) (EVar 39%nat));
       RVal (EApp1 0%nat (EVar 35)); RVal (EApp1 2%nat (EApp1 0%nat (EVar 35))); RVal (EVar 36); RVal (EVar 41)]
      [(20, EVar 42%nat); (21, EXor (EVar 42%nat) (ELit (-1))); (19, EVar 43%nat)]
      [(35%nat, 65536); (36%nat, 65537); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 63); (41%nat, 2 ^ 18); (42%nat, 2 ^ 63); (43%nat, 2 ^ 63)]
      [str; la; sn; PB; lbs; W; ds_sym_end X; S + 212; S + 5888]
      X.
    5: ob_sok_pre. 18: ob_sok_one. 17: ob_sok_one. 16: ob_sok_one. 15: ob_sok_one. 14: ob_sok_one. 13: ob_sok_one.
    12: ob_sok_one. 11: ob_sok_one. 10: ob_sok_one. 9: ob_sok_one. 8: ob_sok_one. 7: ob_sok_one. 6: ob_sok_one.
    5: ob_sok_one. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one.
    3: ob_vb. 2: ob_pins. 1: ob_sc_pre. 29: ob_sc_one. 28: ob_sc_one. 27: ob_sc_one. 26: ob_sc_one. 25: ob_sc_one.
    24: ob_sc_one. 23: ob_sc_one. 22: ob_sc_one. 21: ob_sc_one. 20: ob_sc_one. 19: ob_sc_one. 18: ob_sc_one.
    17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: ob_sc_one. 12: ob_sc_one. 11: ob_sc_one.
    10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: ob_sc_one. 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one.
    2: ob_sc_one. 1: ob_sc_one.
    all: try (nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close).
    lit_fin HDI Hms HRG HR Hfr X str sn c Ec Ecc Elbs.
  - runT_open 80%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; true]
      [RVal (EVar 40); RVal (EVar 35); RVal (EVar 37); RVal (EAdd (EVar 38%nat) (EVar 39%nat));
       RVal (EApp1 0%nat (EVar 35)); RVal (EApp1 2%nat (EApp1 0%nat (EVar 35))); RVal (EVar 36); RVal (EVar 41)]
      [(20, EVar 42%nat); (21, EXor (EVar 42%nat) (ELit (-1))); (19, EVar 43%nat)]
      [(35%nat, 65536); (36%nat, 65537); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 63); (41%nat, 2 ^ 18); (42%nat, 2 ^ 63); (43%nat, 2 ^ 63)]
      [str; la; sn; PB; lbs; W; ds_sym_end X; S + 212; S + 5888]
      X.
    5: ob_sok_pre. 18: ob_sok_one. 17: ob_sok_one. 16: ob_sok_one. 15: ob_sok_one. 14: ob_sok_one. 13: ob_sok_one.
    12: ob_sok_one. 11: ob_sok_one. 10: ob_sok_one. 9: ob_sok_one. 8: ob_sok_one. 7: ob_sok_one. 6: ob_sok_one.
    5: ob_sok_one. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one.
    3: ob_vb. 2: ob_pins. 1: ob_sc_pre. 29: ob_sc_one. 28: ob_sc_one. 27: ob_sc_one. 26: ob_sc_one. 25: ob_sc_one.
    24: ob_sc_one. 23: ob_sc_one. 22: ob_sc_one. 21: ob_sc_one. 20: ob_sc_one. 19: ob_sc_one. 18: ob_sc_one.
    17: ob_sc_one. 16: ob_sc_one. 15: ob_sc_one. 14: ob_sc_one. 13: ob_sc_one. 12: ob_sc_one. 11: ob_sc_one.
    10: ob_sc_one. 9: ob_sc_one. 8: ob_sc_one. 7: ob_sc_one. 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one.
    2: ob_sc_one. 1: ob_sc_one.
    all: try (nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close).
    lit_fin HDI Hms HRG HR Hfr X str sn c Ec Ecc Elbs.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x15c: FLUSH_BLOCK(s, 0) argument set-up (buf, stored_len), jal _tr_flush_block (ret +0x1c8) *)
(* ------------------------------------------------------------------ *)

Lemma fba_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (ds_strstart X) ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_huff + 0x15c)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f__tr_flush_block) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw (fb_bufp X) /\ getr R 12 = zw (fb_len X) /\ getr R 13 = zw 0
    /\ getr R 1 = ((waddr! (AddrU.f_deflate_huff + 0x1c8)) : word) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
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
      [ds_strstart X; ds_block_start X mod 2 ^ 64] X.
    5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one.
    3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try (rewrite Hsx in *; first [lia | rewrite <- Hsov; reflexivity | rewrite Hsov; reflexivity]).
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat split; reg1 HR Hfr.
  - run_open 20%nat [false; false; false; true] [RVal (EVar 36); RVal (EVar 37)] [(10, EVar 35%nat)]
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64); (37%nat, 2 ^ 63)]
      [ds_strstart X; ds_block_start X mod 2 ^ 64; W] X.
    5: ob_sok. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one.
    3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try (rewrite Hsx in *; first [lia | rewrite <- Hsov; reflexivity | rewrite Hsov; reflexivity]).
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat split; reg1 HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* the three returns from _tr_flush_block: block_start := strstart, jal flush_pending(strm) *)
(* ------------------------------------------------------------------ *)

Lemma fbb_blk : forall (PC RA : word) regs m1 m X,
  (PC = ((waddr! (AddrU.f_deflate_huff + 0x1c8)) : word) /\ RA = ((waddr! (AddrU.f_deflate_huff + 0x1d8)) : word))
  \/ (PC = ((waddr! (AddrU.f_deflate_huff + 0x2b8)) : word) /\ RA = ((waddr! (AddrU.f_deflate_huff + 0x2c8)) : word))
  \/ (PC = ((waddr! (AddrU.f_deflate_huff + 0x324)) : word) /\ RA = ((waddr! (AddrU.f_deflate_huff + 0x334)) : word)) ->
  DI m1 m X -> HREGS regs -> 0 <= ds_strstart X <= 2 * ws ->
  exists R M,
    msteps s6u_segs (mkst regs PC m s6u_rom) (mkst R ((waddr! AddrU.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (set_block_start X (ds_strstart X))
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 1 = RA /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros PC RA regs m1 m X HPC HDI HRG Hstr. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. replace (S + 0) with S in C0 by lia.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as C172.
  Local Ltac fbb_fin HDI Hms HRG HR Hfr :=
    clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KBlockStart];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|]; split; [the_DI|];
    split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr.
  destruct HPC as [[-> ->]|[[-> ->]|[-> ->]]].
  (*                 the three call sites one sentence each, last goal first (the same tactic per goal) *)
  3: run 12%nat NoDirs [RVal (EVar 36); RVal (EVar 35)] NoPins [(35%nat, 2 ^ 63); (36%nat, 65537)] [strm; ds_strstart X] X.
  2: run 12%nat NoDirs [RVal (EVar 36); RVal (EVar 35)] NoPins [(35%nat, 2 ^ 63); (36%nat, 65537)] [strm; ds_strstart X] X.
  1: run 12%nat NoDirs [RVal (EVar 36); RVal (EVar 35)] NoPins [(35%nat, 2 ^ 63); (36%nat, 65537)] [strm; ds_strstart X] X.
  all: fbb_fin HDI Hms HRG HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x1d8: back from flush_pending in the loop: strm checks, avail_out == 0 -> return need_more (+0x338), else loop *)
(* ------------------------------------------------------------------ *)

Lemma fbe_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_huff + 0x1d8)) : word) m s6u_rom)
           (mkst R (DeflSlow6_6_free.avail_pc X ((waddr! (AddrU.f_deflate_huff + 0x350)) : word) ((waddr! (AddrU.f_deflate_huff + 0x4c)) : word)) m s6u_rom)
    /\ HREGS R /\ (cs_avail_out (ds_strm X) = 0 -> getr R 10 = zw 0)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hav. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. replace (S + 0) with S in C0 by lia. pose proof (zsl_avail_out s6u_segs _ _ _ _ _ Zs) as Z32.
  unfold DeflSlow6_6_free.avail_pc. destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
  - rewrite Hz in Z32.
    run 10%nat [false; false; false] [RVal (EVar 35); RVal (ELit 0)] NoPins [(35%nat, 2 ^ 63)] [strm] X.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros _; reg1 HR Hfr | fr_weak Hfr].
  - pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
    run 10%nat [false; false; true] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 2 ^ 63); (36%nat, 2 ^ 32)] [strm; cs_avail_out (ds_strm X)] X.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros Hc; exfalso; lia | fr_weak Hfr].
Qed.

End Walk.
End FXG.
