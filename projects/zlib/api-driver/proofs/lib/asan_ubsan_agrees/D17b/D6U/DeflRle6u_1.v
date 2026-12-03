(*           (Part D, unit E, E3 route (iii),           ): deflate_rle on the dsl image (D6U), the head blocks.
   The cfg [drCu] (block boundaries of deflate_rle at deflate_fast+0x6c, size 0x614), the callee-saved register invariant
   [HREGS] (s0 = S, s1 = flush, s2..s11 constants and table bases), the two stack locals [LOC] (dyn_dtree's base and
   its complement), and the blocks up to the run scan: the lookahead test, the return from fill_window, the no-fill
   path, and the scan of the first three bytes. Same kit and style as DeflSlow6u_1 / DeflHuff6u_1. *)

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
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflSlow6u_5 DeflRle6u_M.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* stops: every block boundary of deflate_rle, the three callees, and the UBSan trap (+0x610). The scan loop's two
   exits meet at +0x1bc (+0x1b4, the 8th byte's exit, runs into it and is not a stop). *)
Definition drCu : cfg :=
  CFG dfFB [] [EVar 1%nat; EVar 35%nat]
      [(addr! (AddrU.f_deflate_rle + 0x8c)); (addr! (AddrU.f_deflate_rle + 0x9c)); (addr! (AddrU.f_deflate_rle + 0xc0));
       (addr! (AddrU.f_deflate_rle + 0xcc)); (addr! (AddrU.f_deflate_rle + 0x124)); (addr! (AddrU.f_deflate_rle + 0x1bc));
       (addr! (AddrU.f_deflate_rle + 0x1d8)); (addr! (AddrU.f_deflate_rle + 0x304)); (addr! (AddrU.f_deflate_rle + 0x3f8));
       (addr! (AddrU.f_deflate_rle + 0x464)); (addr! (AddrU.f_deflate_rle + 0x474)); (addr! (AddrU.f_deflate_rle + 0x490));
       (addr! (AddrU.f_deflate_rle + 0x498)); (addr! (AddrU.f_deflate_rle + 0x4e4)); (addr! (AddrU.f_deflate_rle + 0x550));
       (addr! (AddrU.f_deflate_rle + 0x560)); (addr! (AddrU.f_deflate_rle + 0x5bc)); (addr! (AddrU.f_deflate_rle + 0x5cc));
       (addr! (AddrU.f_deflate_rle + 0x5e8));
       AddrU.f_fill_window; AddrU.f__tr_flush_block; AddrU.f_flush_pending; (addr! (AddrU.f_deflate_rle + 0x624))] [].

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
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DRLE_FRAME6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DRLE_FRAME6u DRLE_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DRLE_FRAME6u DRLE_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DRLE_FRAME6u DRLE_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DRLE_FRAME6u DRLE_FR6u).

Let HL : ZRH6u DRLE_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* ------------------------------------------------------------------ *)
(* Register invariant: s0 = S, sp, s1 = flush, s2 = 0xffffffff, s3 = -1, s4 = S + 212 (dyn_ltree), s5 = 259, s6 = 3,
   s7 = 1, s8 = S + 5888, s9 = ~s4, s10 = -3, s11 = 250 *)
(* ------------------------------------------------------------------ *)

Definition HREGS (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 9 = zw flush /\ getr R 18 = zw 4294967295 /\ getr R 19 = zw 18446744073709551615
  /\ getr R 20 = zw (S + 212) /\ getr R 21 = zw 259 /\ getr R 22 = zw 3 /\ getr R 23 = zw 1 /\ getr R 24 = zw (S + 5888)
  /\ getr R 25 = zw (Z.lxor (S + 212) (-1)) /\ getr R 26 = zw 18446744073709551613 /\ getr R 27 = zw 250.

Lemma HREGS_via : forall R R' L,
  HREGS R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = true ->
  HREGS R'.
Proof using .
  intros R R' L (A8 & A2 & A9 & A18 & A19 & A20 & A21 & A22 & A23 & A24 & A25 & A26 & A27) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X9 & X18 & X19 & X20 & X21 & X22 & X23 & X24 & X25 & X26 & X27 & _).
  unfold HREGS. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

Local Abbreviation HREGS_via3 := HREGS_via.

(* the two stack locals: dyn_dtree's base and its complement (the UBSan pointer-overflow bound) *)
Definition LOC (m : word -> option byte) : Prop :=
  cell s6u_segs m (SP + 8) 8 (S + 2504) /\ cell s6u_segs m (SP + 16) 8 (Z.lxor (S + 2504) (-1)).

Lemma LOC_DI : forall m1 m X, LOC m1 -> DI m1 m X -> LOC m.
Proof using HH.
  intros m1 m X (L1 & L2) (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _) & (_ & _ & _ & _ & Eout & Hao & Hol)) & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DRLE_FRAME6u in Hsp.
  unfold LOC. split;
    (eapply (cell_agree_out s6u_segs (GDo (ds_strm X)) m1 m);
      [exact HAG | intros x Hx Hin; exact (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH _ _ Hin ltac:(lia) ltac:(unfold DRLE_FR6u; lia)) | lia | cbn; lia | assumption]).
Qed.

Definition HPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 34%nat); (18, ELit 4294967295); (19, ELit 18446744073709551615);
   (20, EAdd (EVar 32%nat) (ELit 212)); (21, ELit 259); (22, ELit 3); (23, ELit 1); (24, EAdd (EVar 32%nat) (ELit 5888));
   (25, EXor (EAdd (EVar 32%nat) (ELit 212)) (ELit (-1))); (26, ELit 18446744073709551613); (27, ELit 250)].

(* s4 / s8 / s9 left to the block's own variables (the tally blocks) *)
Definition HPINST : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 34%nat); (18, ELit 4294967295); (19, ELit 18446744073709551615);
   (21, ELit 259); (22, ELit 3); (23, ELit 1); (26, ELit 18446744073709551613); (27, ELit 250)].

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
  unfold DRLE_FRAME6u in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DRLE_FRAME6u, DRLE_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in let P19 := fresh "P19" in
  let P20 := fresh "P20" in let P21 := fresh "P21" in let P22 := fresh "P22" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25 & P26 & P27).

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
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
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

(* ------------------------------------------------------------------ *)
(* +0x8c: the loop head, lookahead <= MAX_MATCH ? fill_window : +0xc0  *)
(* ------------------------------------------------------------------ *)

Definition head_pc (X : deflate_state) : word :=
  if ds_lookahead X <=? 258 then ((waddr! AddrU.f_fill_window) : word) else ((waddr! (AddrU.f_deflate_rle + 0xc0)) : word).

Lemma head_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x8c)) : word) m s6u_rom) (mkst R (head_pc X) m s6u_rom)
    /\ HREGS R
    /\ (ds_lookahead X <= 258 -> getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrU.f_deflate_rle + 0x9c)) : word))
    /\ (258 < ds_lookahead X -> getr R 10 = zw (ds_lookahead X))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Hlk. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_lookahead _ _ _ _ Hsc) as C180.
  unfold head_pc. destruct (Z.leb_spec (ds_lookahead X) 258) as [Hlo|Hhi].
  - run_open 6%nat [false] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros _; split; reg1 HR Hfr|]. split; [intros; exfalso; lia|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run_open 6%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros; exfalso; lia|]. split; [intros _; reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x9c: back from fill_window: need_more / break / match_length := 0 then literal or scan *)
(* ------------------------------------------------------------------ *)

Definition fillr_pc (X : deflate_state) : word :=
  if (ds_lookahead X <=? 258) && (flush =? 0) then ((waddr! (AddrU.f_deflate_rle + 0x490)) : word)
  else if ds_lookahead X =? 0 then ((waddr! (AddrU.f_deflate_rle + 0x498)) : word)
  else if (ds_lookahead X <? 3) || (ds_strstart X =? 0) then ((waddr! (AddrU.f_deflate_rle + 0x304)) : word)
  else ((waddr! (AddrU.f_deflate_rle + 0xcc)) : word).

(* the state at fillr_pc: match_length := 0 stored, except on the need_more / break exits *)
Definition fillr_st (X : deflate_state) : deflate_state :=
  if ((ds_lookahead X <=? 258) && (flush =? 0)) || (ds_lookahead X =? 0) then X else set_match_length X 0.

Lemma fillr_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_lookahead X <= 2 * ws -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0x9c)) : word) m s6u_rom) (mkst R (fillr_pc X) M s6u_rom)
    /\ DI m1 M (fillr_st X)
    /\ HREGS R /\ getr R 10 = zw (ds_lookahead X)
    /\ (3 <= ds_lookahead X -> ds_strstart X <> 0 -> negb ((ds_lookahead X <=? 258) && (flush =? 0)) = true -> getr R 11 = zw (ds_strstart X))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Hlk Hstr. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_lookahead _ _ _ _ Hsc) as C180. pose proof (ds6u_strstart _ _ _ _ Hsc) as C172.
  pose proof (ds6u_match_length _ _ _ _ Hsc) as C160.
  unfold fillr_pc, fillr_st.
  Local Ltac fr0_fin HRG Hms HR Hfr :=
    ex2; split; [exact Hms|]; split; [the_DI|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr|];
    split; [first [intros; exfalso; lia | let Hn := fresh "Hn" in intros _ _ Hn; discriminate Hn | intros _ _ _; reg1 HR Hfr] | fr_weak Hfr].
  Local Ltac fr1_fin HDI HRG Hms HR Hfr :=
    clear_aparts;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KMatchLength];
    ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr|];
    split; [first [intros; exfalso; lia | let Hn := fresh "Hn" in intros _ _ Hn; discriminate Hn | intros _ _ _; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.eqb_spec flush 0) as [F0|F0]; destruct (Z.leb_spec (ds_lookahead X) 258) as [Hlo|Hhi]; cbn [andb orb].
  - run_open 8%nat [false; true] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    fr0_fin HRG Hms HR Hfr.
  - replace (ds_lookahead X =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (ds_lookahead X <? 3) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
    destruct (Z.eqb_spec (ds_strstart X) 0) as [S0|S0].
    + run_open 12%nat [false; false; false; false; false] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
        [ds_lookahead X; ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      fr1_fin HDI HRG Hms HR Hfr.
    + run_open 12%nat [false; false; false; false; true] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
        [ds_lookahead X; ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      fr1_fin HDI HRG Hms HR Hfr.
  - destruct (Z.eqb_spec (ds_lookahead X) 0) as [L0|L0].
    + rewrite L0 in C180.
      run_open 8%nat [true; true] [RVal (ELit 0)] NoPins NoBounds (@nil Z) X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      ex2; split; [exact Hms|]; split; [the_DI|]; split; [hregs_via HRG Hfr|].
      split; [rewrite L0; reg1 HR Hfr|]. split; [intros; exfalso; lia | fr_weak Hfr].
    + destruct (Z.ltb_spec (ds_lookahead X) 3) as [L3|L3]; cbn [orb].
      * run_open 10%nat [true; false; true] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        fr1_fin HDI HRG Hms HR Hfr.
      * destruct (Z.eqb_spec (ds_strstart X) 0) as [S0|S0].
        -- run_open 12%nat [true; false; false; false] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
             [ds_lookahead X; ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
           fr1_fin HDI HRG Hms HR Hfr.
        -- run_open 12%nat [true; false; false; true] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
             [ds_lookahead X; ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
           fr1_fin HDI HRG Hms HR Hfr.
  - destruct (Z.eqb_spec (ds_lookahead X) 0) as [L0|L0]; [lia|].
    replace (ds_lookahead X <? 3) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
    destruct (Z.eqb_spec (ds_strstart X) 0) as [S0|S0].
    + run_open 12%nat [true; false; false; false] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
        [ds_lookahead X; ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      fr1_fin HDI HRG Hms HR Hfr.
    + run_open 12%nat [true; false; false; true] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
        [ds_lookahead X; ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      fr1_fin HDI HRG Hms HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0xc0: no fill (lookahead > MAX_MATCH): match_length := 0, strstart == 0 ? literal : scan *)
(* ------------------------------------------------------------------ *)

Definition nofill_pc (X : deflate_state) : word :=
  if ds_strstart X =? 0 then ((waddr! (AddrU.f_deflate_rle + 0x304)) : word) else ((waddr! (AddrU.f_deflate_rle + 0xcc)) : word).

Lemma nofill_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0xc0)) : word) m s6u_rom) (mkst R (nofill_pc X) M s6u_rom)
    /\ DI m1 M (set_match_length X 0)
    /\ HREGS R /\ getr R 11 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [11]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Hstr. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as C172. pose proof (ds6u_match_length _ _ _ _ Hsc) as C160.
  unfold nofill_pc.
  Local Ltac nf_fin HDI HRG Hms HR Hfr :=
    clear_aparts;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KMatchLength];
    ex2; split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_strstart X) 0) as [S0|S0].
  - run_open 6%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 2 ^ 31)] [ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. nf_fin HDI HRG Hms HR Hfr.
  - run_open 6%nat [false] [RVal (EVar 35)] NoPins [(35%nat, 2 ^ 31)] [ds_strstart X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. nf_fin HDI HRG Hms HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0xcc: the first three bytes against prev = window[strstart - 1]; a mismatch goes to the literal (+0x308), a match
   sets up the run scan (+0x124: a1 = window + strstart, a2 = a1 + MAX_MATCH, a3 = prev, a4 = 0) *)
(* ------------------------------------------------------------------ *)

Definition scan3_pc (X : deflate_state) : word :=
  if r_ok3 X then ((waddr! (AddrU.f_deflate_rle + 0x124)) : word) else ((waddr! (AddrU.f_deflate_rle + 0x304)) : word).

Lemma scan3_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 11 = zw (ds_strstart X) ->
  1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_rle + 0xcc)) : word) m s6u_rom) (mkst R (scan3_pc X) m s6u_rom)
    /\ HREGS R
    /\ (r_ok3 X = true -> getr R 11 = zw (W + ds_strstart X) /\ getr R 12 = zw (W + ds_strstart X + 258)
                          /\ getr R 13 = zw (arr_get (ds_window X) (ds_strstart X - 1)) /\ getr R 14 = zw 0)
    /\ (forall r : reg, reg_in r [11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HL HWF.
  intros regs m1 m X HDI HRG Q11 Hs1 Hs258 Hwb. open_di HDI. open_hregs HRG. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof (ds6u_window _ _ _ _ Hsc) as C96.
  unfold MAX_MATCH in Hs258.
  (* no `set` on ds_window X: the read side conditions match the window's cells hypothesis syntactically *)
  set (str := ds_strstart X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  (* in the forms the symbolic run produces *)
  assert (E0 : wb (ds_window X) (str + -1) = arr_get (ds_window X) (str - 1))
    by (replace (str + -1) with (str - 1) by lia; apply Ewb; lia).
  pose proof (Ewb str ltac:(lia)) as E1.
  pose proof (Ewb (str + 1) ltac:(lia)) as E2. pose proof (Ewb (str + 2) ltac:(lia)) as E3.
  unfold scan3_pc, r_ok3. fold str.
  replace (str - 1 + 1) with str in * by lia.
  cbn [rle_cmpk]. replace (str - 1 + 1) with str by lia. replace (str + 1 + 1) with (str + 2) by lia.
  Local Ltac s3_fin Hms HRG HR Hfr E0 :=
    ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
    split; [first [ let Hc := fresh "Hc" in intros Hc; discriminate Hc
                  | intros _; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
                    split; [ let A13 := fresh "A13" in symex_reg HR (13%bv : reg) as A13; rewrite A13; nf; rewrite E0; reflexivity
                           | reg1 HR Hfr ] ]
           | fr_weak Hfr].
  destruct (Z.eqb_spec (arr_get (ds_window X) (str - 1)) (arr_get (ds_window X) str)) as [Q0|Q0].
  - destruct (Z.eqb_spec (arr_get (ds_window X) (str - 1)) (arr_get (ds_window X) (str + 1))) as [Q1|Q1].
    + destruct (Z.eqb_spec (arr_get (ds_window X) (str - 1)) (arr_get (ds_window X) (str + 2))) as [Q2|Q2]; cbn [snd].
      * run_open 40%nat [false; false; false; false; false; false; false; false; false; false; false]
          [RVal (EVar 36); RVal (EApp1 0%nat (EAdd (EVar 35) (ELit (-1)))); RVal (EApp1 0%nat (EVar 35));
           RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 1))); RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2)))]
          [(11, EVar 35%nat)] [(35%nat, 65536); (36%nat, 2 ^ 63)] [str; W] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: try (nf; rewrite ?E0, ?E1, ?E2, ?E3; first [lia | zcond_close]).
        s3_fin Hms HRG HR Hfr E0.
      * run_open 40%nat [false; false; false; false; false; false; false; false; false; true]
          [RVal (EVar 36); RVal (EApp1 0%nat (EAdd (EVar 35) (ELit (-1)))); RVal (EApp1 0%nat (EVar 35));
           RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 1))); RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2)))]
          [(11, EVar 35%nat)] [(35%nat, 65536); (36%nat, 2 ^ 63)] [str; W] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        all: try (nf; rewrite ?E0, ?E1, ?E2, ?E3; first [lia | zcond_close]).
        s3_fin Hms HRG HR Hfr E0.
    + cbn [snd].
      run_open 40%nat [false; false; false; false; false; false; false; true]
        [RVal (EVar 36); RVal (EApp1 0%nat (EAdd (EVar 35) (ELit (-1)))); RVal (EApp1 0%nat (EVar 35));
         RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 1)))]
        [(11, EVar 35%nat)] [(35%nat, 65536); (36%nat, 2 ^ 63)] [str; W] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
      all: try (nf; rewrite ?E0, ?E1, ?E2, ?E3; first [lia | zcond_close]).
      s3_fin Hms HRG HR Hfr E0.
  - cbn [snd].
    run_open 40%nat [false; false; false; false; false; true]
      [RVal (EVar 36); RVal (EApp1 0%nat (EAdd (EVar 35) (ELit (-1)))); RVal (EApp1 0%nat (EVar 35))]
      [(11, EVar 35%nat)] [(35%nat, 65536); (36%nat, 2 ^ 63)] [str; W] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try (nf; rewrite ?E0, ?E1, ?E2, ?E3; first [lia | zcond_close]).
    s3_fin Hms HRG HR Hfr E0.
Qed.

End Walk.
End FXG.
