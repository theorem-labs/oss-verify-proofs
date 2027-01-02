                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u TreesApi6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import BuildTree6u_1 BuildTree6u_2 BuildTree6u_4 BuildTree6u_6.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variable (t : tree_id).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation E := (sd_elems t).
Local Abbreviation SP := (sp - 208).
Local Abbreviation BRm := (BR6u F mem0 S p PBL).
Local Abbreviation U := (bt_upd ds t).
Local Abbreviation SDA := (SDA R6u).
Local Abbreviation STP := (STP R6u).
Local Abbreviation EXP := (EXP R6u).
(* [comment removed for export] *)
Local Abbreviation NT := (2 ^ 64 - 1 - (S + toff t)).
Local Abbreviation NHP := (2 ^ 64 - 1 - (S + 3008)).
Local Abbreviation NDP := (2 ^ 64 - 1 - (S + 5308)).

Hypothesis HH : BTH F mem0 mem S p PBL ds ra sp.

Let Hret : ret_ok ra := bth_ret _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := bth_L _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := bth_FS _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := bth_al _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp 272 := bth_fr _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := bth_br _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6u mem := bth_rod _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 272 <= sp <= 2 ^ 63 := proj1 Hcf.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Abbreviation GB := (BuildTree6u_1.GB S sp).
Local Abbreviation CI := (BuildTree6u_1.CI F mem0 S p PBL sp).
Local Abbreviation FRM := (BuildTree6u_1.FRM sp).
Local Abbreviation LOC := (BuildTree6u_1.LOC S sp t).
Local Abbreviation stree_dl := (BuildTree6u_1.stree_dl t).
Local Abbreviation stF := (BuildTree6u_1.stF t).
Local Abbreviation L1REGS := (BuildTree6u_1.L1REGS S sp t).
Local Abbreviation X0 := (BuildTree6u_1.X0 ds t).
Local Abbreviation L1 := (BuildTree6u_1.L1 t).
Local Abbreviation tsize_elems := (BuildTree6u_1.tsize_elems t).
Local Abbreviation elems_range := (BuildTree6u_1.elems_range t).
Local Abbreviation dsc_off_val := (BuildTree6u_1.dsc_off_val t).
Local Abbreviation toff_mod4 := (BuildTree6u_1.toff_mod4 t).
Local Abbreviation SDA_range := (BuildTree6u_1.SDA_range t).
Local Abbreviation STP_range := (BuildTree6u_1.STP_range t).
Local Abbreviation EXP_range := (BuildTree6u_1.EXP_range t).
Local Abbreviation LOC_keep := (BuildTree6u_1.LOC_keep F mem0 mem S p PBL ds ra sp t HH).


Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [BuildTree6u_1.stF].

(* [comment removed for export] *)
Local Ltac vfix :=
  repeat match goal with H : hv ?hh ?e = _ |- context [hv ?hh ?e] => rewrite !H end;
  repeat match goal with
         | H : pb ?a ?e = _ |- context [pb ?a ?e] => rewrite !H
         | H : wb ?a ?e = _ |- context [wb ?a ?e] => rewrite !H
         end.

Local Ltac ag_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = arr_get ?tt ?i =>
      match goal with
      | H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
          eapply (fc_read_at sg m P len (arr_get tt) i a _ H); [lia | arr_range_auto | lia | reflexivity]
      | H : cells sg m ?P 4 4%nat ?len (arr_get tt) |- _ =>
          eapply (u32_read_at sg m P len (arr_get tt) i a _ H); [lia | arr_range_auto | lia | reflexivity]
      | H : cells sg m ?P 2 2%nat ?len (arr_get tt) |- _ =>
          eapply (u16_read_at sg m P len (arr_get tt) i a _ H); [lia | arr_range_auto | change (2 ^ 1) with 2; lia | reflexivity]
      | H : cells sg m ?P 1 1%nat ?len (arr_get tt) |- _ =>
          eapply (bytes_read_at sg m P len (arr_get tt) i a _ H); [lia | arr_range_auto | lia | reflexivity]
      end
  end.

(* [comment removed for export] *)
Local Ltac zc :=
  change (2 ^ 3) with 8 in *;
  first [ lazymatch goal with
          | |- _ mod _ = 0 => keep_mod_facts; Z.to_euclidean_division_equations; lia
          end
        | zcond_close ].

Local Ltac side_closer :=
  try solve [ assumption
            | nf; vfix; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; symex_read_auto
            | nf; vfix; first [symex_read_auto | ag_read]
            | nf; vfix; symex_store_auto
            | nf; vfix; symex_sok_auto
            | nf; vfix; zc
            | intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia] ].

(* [comment removed for export] *)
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
Local Ltac ob_fbq := intros; nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia].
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
Local Ltac run_with C vb fuel dirs rds pins pv FC DL HP DP BC :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals ((BuildTree6u_1.stF t) FC DL HP DP BC) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run_with_open C vb fuel dirs rds pins pv FC DL HP DP BC :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals ((BuildTree6u_1.stF t) FC DL HP DP BC) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* [comment removed for export] *)
Local Ltac open_ci_gen thin HC :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in
  destruct HC as (HB & HRC & HAG & MF); unfold mapped in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in let HTL := fresh "HTL" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & HTL & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C := fresh "C" in
  pose proof (BRT_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as C;
  let CFC := fresh "CFC" in let CDL := fresh "CDL" in let CHP := fresh "CHP" in let CDP := fresh "CDP" in let CBC := fresh "CBC" in
  let Chl := fresh "Chl" in let Chm := fresh "Chm" in let Copt := fresh "Copt" in let Cstat := fresh "Cstat" in let Cmc := fresh "Cmc" in
  destruct C as (CFC & CDL & CHP & CDP & CBC & Chl & Chm & Copt & Cstat & Cmc);
  let Cdyn := fresh "Cdyn" in let Csd := fresh "Csd" in
  destruct (BRT_desc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB) as (Cdyn & Csd);
  replace (match t with TL => AddrU.d_static_l_desc | TD => AddrU.d_static_d_desc | TB => AddrU.d_static_bl_desc end) with (SDA t) in Csd by (destruct t; reflexivity);
  let Cst := fresh "Cst" in let Cex := fresh "Cex" in let Cbase := fresh "Cbase" in let Celems := fresh "Celems" in let Cml := fresh "Cml" in
  destruct (sdesc_cells R6u _ _ trod_ok6u HRC t) as (Cst & Cex & Cbase & Celems & Cml);
  clear Hsc Har;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp';
  let HS8' := fresh "HS8'" in pose proof HS8 as HS8';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Htm := fresh "Htm" in pose proof toff_mod4 as Htm;
  let He := fresh "He" in pose proof elems_range as He;
  let Hte := fresh "Hte" in pose proof tsize_elems as Hte;
  let Hdo := fresh "Hdo" in let Hdo8 := fresh "Hdo8" in pose proof dsc_off_val as Hdo; destruct Hdo as [Hdo Hdo8];
  let Hsda := fresh "Hsda" in let Hsda8 := fresh "Hsda8" in pose proof SDA_range as Hsda; destruct Hsda as [Hsda Hsda8];
  let Hstp := fresh "Hstp" in pose proof STP_range as Hstp;
  let RODS := fresh "RODS" in
  pose proof (mapped_rod_apart R6u _ _ S 5968 trod_ok6u HRC MS ltac:(lia) ltac:(lia)) as RODS;
  let RODF := fresh "RODF" in
  pose proof (mapped_rod_apart R6u _ _ (SP - 64) 272 trod_ok6u HRC MF ltac:(lia) ltac:(lia)) as RODF;
  cbn [tr_lo tr_hi tr_sdesc R6u] in RODS, RODF;
  (* [comment removed for export] *)
  lazymatch thin with
  | true => clear RODS RODF HD Cst Cex Cbase Celems Cml Cdyn Csd Hsda Hsda8; try clear HPB'
  | false => idtac
  end.
Local Ltac open_ci HC := open_ci_gen false HC.
Local Ltac open_ciT HC := open_ci_gen true HC.

(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold BuildTree6u_1.GB;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

(* [comment removed for export] *)
Local Ltac rod_tower HRC MS MP MF :=
  apply (trees_rod_clear_wr R6u _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              first [apply MS; lia | apply MP; lia | apply MF; lia]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.

(* [comment removed for export] *)
Local Ltac oth HFf :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold dsl_SIZE in *; lia | eapply sub_franges_mono; [exact HFf | lia | lia] ].

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf; vfix;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; assumption
                  | apply zw_not; lia
                  | rewrite zw_not by lia; f_equal; lia
                  | lazymatch goal with |- zw ?a = zw ?b => lazymatch isZcst a with true => lazymatch isZcst b with true =>
                      apply bv_eq; vm_compute; reflexivity end end end
                  | idtac ] end ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
Local Ltac ci_tower HB HRC HAG MS MP MF HFf M ks :=
  br_fwdT HB M ks ltac:(oth HFf);
  lazymatch goal with
  | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
      split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT;
               try (first [reflexivity | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia])
             | split; [ rod_tower HRC MS MP MF
                      | split; [ ag_tower HAG
                               | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
                                 repeat (apply wbytes_grows); apply MF; exact Hx ] ] ]
  end.

(* [comment removed for export] *)
Local Ltac blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf ks tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [ ci_tower HB HRC HAG MS MP MF HFf M ks | tregs ]
  end.

Local Ltac dbg_left := idtac.

Local Ltac nf_in H :=
  let T := type of H in let T' := eval cbn [BuildTree6u_1.stF] in T in symex_recast H T'.


Definition stC7 : cfg :=
  CFG FB6 [] [EVar 1%nat] [(addr! (AddrU.f_build_tree + 0x578)); (addr! (AddrU.f_build_tree + 0x5f0)); (addr! (AddrU.f_build_tree + 0x6c0))]
      [AV (EAdd (EVar 32) (EShl (EVar 36) 2)) 3008 4 2 (EVar 36);
       AV (EAdd (EVar 33) (EShl (EApp1 2 (EVar 36)) 2)) 2 2 1 (EApp1 2 (EVar 36));
       AV (EAdd (EVar 33) (EShl (EApp1 1 (EApp1 2 (EVar 36))) 2)) 2 2 1 (EApp1 1 (EApp1 2 (EVar 36)));
       AV (EAdd (EVar 33) (EShl (EVar 48) 2)) 0 2 0 (EVar 48);
       AV (EAdd (EVar 32) (EShl (EVar 49) 1)) 2976 2 4 (EVar 49)].

(* [comment removed for export] *)
Definition VB7 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 300); (36%nat, 600); (37%nat, 600);
   (38%nat, 600); (39%nat, 16); (40%nat, 300); (41%nat, 600); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64);
   (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64); (48%nat, 600); (49%nat, 16);
   (50%nat, 2 ^ 63); (51%nat, 65536)].

Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with stC7 VB7 fuel dirs rds pins pv FC DL HP DP BC.

Local Ltac run_open fuel dirs rds pins pv FC DL HP DP BC := run_with_open stC7 VB7 fuel dirs rds pins pv FC DL HP DP BC.
Local Abbreviation ML := (sd_max_length t).
Local Abbreviation BASE := (sd_extra_base t).
Local Abbreviation NBC := (2 ^ 64 - 1 - (S + 2976)).
Local Abbreviation xbits := (GenBitlenModel.xbits t).
Local Abbreviation ml_range := (BuildTree6u_6.ml_range t).
Local Abbreviation base_range := (BuildTree6u_6.base_range S t).
Local Abbreviation EXP_span := (BuildTree6u_6.EXP_span t).

Ltac side_closer ::=
  try solve [ assumption
            | nf; vfix; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; symex_read_auto
            | nf; vfix; first [symex_read_auto | ag_read]
            | nf; vfix; symex_store_auto
            | nf; vfix; symex_sok_auto
            | nf; vfix; zc
            | intros; first [apply (BuildTree6u_6.extra_view_bound' S t) | nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia]] ].

(* [comment removed for export] *)
Lemma extra_read : forall m i a, trees_rod_clear6u m -> 0 <= i < E - BASE -> a = EXP t + i * 2 ^ 2 ->
  exists bs, rdn s6u_segs m (zw a) 4 = Some bs /\ bytes_le_to_Z bs = arr_get (sd_extra_bits t) i mod 2 ^ 32.
Proof using S.
  intros m i a HRC Hi ->.
  destruct t; cbn [TreesRod.EXP sd_extra_bits sd_elems sd_extra_base] in *; unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES in *.
  - pose proof (extra_lbits_bound i). rewrite Z.mod_small by lia. apply (extra_lbits_read R6u _ m trod_ok6u HRC i); cbn; lia.
  - pose proof (extra_dbits_bound i). rewrite Z.mod_small by lia. apply (extra_dbits_read R6u _ m trod_ok6u HRC i); cbn; lia.
  - pose proof (extra_blbits_bound i). rewrite Z.mod_small by lia. apply (extra_blbits_read R6u _ m trod_ok6u HRC i); cbn; lia.
Qed.

(* [comment removed for export] *)
Lemma wrap16_sx_addk : forall a k, wrap16 (szwrap 16 a + k) = wrap16 (a + k).
Proof using Type.
  intros a k. clear - a k. rewrite !wrap16_mod.
  rewrite Z.add_mod, szwrap_eqm, <- Z.add_mod by lia. reflexivity.
Qed.

Lemma xbits_range : forall n, 0 <= xbits n < 16.
Proof using S.
  intros n. unfold GenBitlenModel.xbits. destruct (BASE <=? n); [|lia].
  pose proof (extra_lbits_bound (n - BASE)). pose proof (extra_dbits_bound (n - BASE)). pose proof (extra_blbits_bound (n - BASE)).
  destruct t; cbn [sd_extra_bits]; lia.
Qed.

(* [comment removed for export] *)
Lemma slen_E : STP t <> 0 -> E <= BuildTree6u_2.slen t.
Proof using S.
  unfold BuildTree6u_2.slen. destruct t; cbn [sd_elems TreesRod.STP];
    unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES; cbn; intros; lia.
Qed.

Section PhaseG.
Variables (FC HP : arr) (DP : arr) (MC K : Z).
(* [comment removed for export] *)
Local Abbreviation W4 DL BC OL SL := (U FC DL HP 1 (K - 1) DP BC OL SL MC).

Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis Hmc : 0 <= MC < E.
Hypothesis HK : 1 <= K <= 573.
(* [comment removed for export] *)
Hypothesis PQH : forall h, K <= h < 573 -> 0 <= arr_get HP h < tsize t.

Local Abbreviation GS := (BuildTree6u_6.GS S sp t MC).
Local Abbreviation LOC2 := (BuildTree6u_4.LOC2 S sp t MC).
Local Abbreviation LOC2_keep := (BuildTree6u_4.LOC2_keep F mem0 mem S p PBL ds ra sp t HH MC).

Definition GSP : list (Z * expr) :=
  [(10, EVar 33); (11, EVar 37); (12, EVar 39); (13, EVar 45); (14, EVar 50); (15, EVar 40); (26, EAdd (EVar 32) (ELit 5912));
   (19, EAdd (EVar 32) (ELit 3008)); (22, EVar 33); (24, EAdd (EVar 32) (ELit 2976)); (27, EVar 44); (2, EVar 34);
   (16, EVar 47); (17, EVar 41); (5, ELit 573); (6, ELit 573); (7, EVar 46);
   (28, ESub (ELit 573) (EVar 36)); (29, EShl (EVar 36) 2); (30, ELit 16)].
(* [comment removed for export] *)
Definition GSA (R : bvmap 5 word) (h ovf n bits : Z) : Prop :=
  GS R h ovf /\ getr R 20 = zw n /\ getr R 9 = zw (T + n * 4) /\ getr R 31 = zw (n * 4) /\ getr R 18 = zw bits /\ getr R 8 = zw 0.
Definition GSAP : list (Z * expr) :=
  GSP ++ [(20, EVar 48); (9, EAdd (EVar 33) (EShl (EVar 48) 2)); (31, EShl (EVar 48) 2); (18, EVar 49); (8, ELit 0)].

(* [comment removed for export] *)
Definition GI (m1 m : word -> option byte) (DL BC : arr) (OL SL : Z) : Prop :=
  CI m1 m (W4 DL BC OL SL)
  /\ (forall i, 0 <= i < tsize t -> 0 <= arr_get DL i < 65536) /\ arr_len DL = tsize t
  /\ (forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536) /\ arr_len BC = 16
  /\ 0 <= OL < 2 ^ 64 /\ 0 <= SL < 2 ^ 64.

Local Ltac openGI HG HC RDL LDL RBC LBC ROL RSL :=
  destruct HG as (HC & RDL & LDL & RBC & LBC & ROL & RSL).

Local Ltac gregs HR Hfr := unfold GSA, BuildTree6u_6.GS; repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
Local Ltac blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf ks pure tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [ split; [ci_tower HB HRC HAG MS MP MF HFf M ks | pure] | tregs ]
  end.

(* [comment removed for export] *)
Local Ltac nodeG DL h RDL LDL Rd Vh Vn Vd Vdd :=
  assert (Vh : hv HP h = arr_get HP h) by (apply hv_get; lia);
  assert (Vn : pb DL (arr_get HP h) = arr_get DL (arr_get HP h)) by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]);
  assert (Vd : pb DL (arr_get DL (arr_get HP h)) = arr_get DL (arr_get DL (arr_get HP h)))
    by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]);
  pose proof (RDL (arr_get DL (arr_get HP h)) Rd) as Vdd.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(*     (        ): gA_blk, case 1 of 6 (the statement + this case's premises; its proof is the original
   prefix and this branch, verbatim) *)
Lemma gA_blk_r30_1 : forall regs m1 m DL BC OL SL h ovf,
  ML <= arr_get DL (arr_get DL (arr_get HP h)) -> MC < arr_get HP h -> h = 572 ->
  GI m1 m DL BC OL SL -> LOC2 m1 -> K <= h <= 572 -> 0 <= ovf < 599 ->
  0 <= arr_get DL (arr_get HP h) < tsize t ->
  GS regs h ovf ->
  let n := arr_get HP h in
  let ld := arr_get DL (arr_get DL n) in
  let bits := if ML <=? ld then ML else ld + 1 in
  let ovf' := if ML <=? ld then ovf + 1 else ovf in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x578)) : word) m s6u_rom)
           (mkst R (if MC <? n then (if h =? 572 then ((waddr! (AddrU.f_build_tree + 0x6c0)) : word) else ((waddr! (AddrU.f_build_tree + 0x578)) : word)) else ((waddr! (AddrU.f_build_tree + 0x5f0)) : word)) m' s6u_rom)
    /\ GI m1 m' (arr_set DL n (wrap16 bits)) BC OL SL
    /\ (if MC <? n then GS R (h + 1) ovf' else GSA R h ovf' n bits)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb HS8 Hmc Hsp LFC PQH RFC.
  intros regs m1 m DL BC OL SL h ovf R30C1 R30C2 R30C3 HG HLOC Hh Hovf Rd HR0.
  openGI HG HC RDL LDL RBC LBC ROL RSL.
  pose proof HC as (_ & _ & HAG0 & _). pose proof (LOC2_keep m1 m HAG0 HLOC) as ((C16 & C56 & C40 & C32 & C24 & C48) & C64 & C8). clear HAG0.
  open_ciT HC.
  destruct HR0 as (P10 & P11 & P12 & P13 & P14 & P15 & P26 & P19 & P22 & P24 & P27 & P2 & P16 & P17 & P5 & P6 & P7 & P28 & P29 & P30).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof ml_range as Hml. pose proof base_range as Hbase. pose proof EXP_span as Hexp. pose proof STP_range as Hstp'.
  pose proof (PQH h ltac:(lia)) as Rn.
  nodeG DL h RDL LDL Rd Vh Vn Vd Vdd.
  cbv zeta.
  assert (GIfin : forall bits, 0 <= bits <= 16 ->
            (forall i, 0 <= i < tsize t -> 0 <= arr_get (arr_set DL (arr_get HP h) (wrap16 bits)) i < 65536)
            /\ arr_len (arr_set DL (arr_get HP h) (wrap16 bits)) = tsize t).
  { intros bits Hb. split; [| rewrite arr_len_set; exact LDL].
    intros i Hi. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range bits); lia | apply RDL; exact Hi]. }
  destruct (Z.leb_spec ML (arr_get DL (arr_get DL (arr_get HP h)))) as [Cb|Cb];
    destruct (Z.ltb_spec MC (arr_get HP h)) as [Cl|Cl]; [destruct (Z.eqb_spec h 572) as [Ce|Ce] | | destruct (Z.eqb_spec h 572) as [Ce|Ce] |].
  - run_open 40%nat [false; false; false; false; false; true; false; true; true] [RVal (EVar 43)] GSP
        [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; 0; NHP; NDP; STP t; NT; NBC; 0; 0; EXP t; 0] FC DL HP DP BC. 5: ob_sok_a. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    all: dbg_left.
    nf_in Hms. rewrite !Vh in Hms.
    destruct (GIfin ML ltac:(lia)) as [A1 A2].
    blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)]
      ltac:(repeat (split; [assumption|]); assumption) ltac:(split; [gregs HR Hfr | fr_weak Hfr]).
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl Ce; lia) | lia | congruence ].   (* case 2: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl; lia) | lia | congruence ].   (* case 3: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl Ce; lia) | lia | congruence ].   (* case 4: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl Ce; lia) | lia | congruence ].   (* case 5: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl; lia) | lia | congruence ].   (* case 6: excluded by this lemma's premises *)
Qed.

(*     (        ): gA_blk, case 2 of 6 (the statement + this case's premises; its proof is the original
   prefix and this branch, verbatim) *)
Lemma gA_blk_r30_2 : forall regs m1 m DL BC OL SL h ovf,
  ML <= arr_get DL (arr_get DL (arr_get HP h)) -> MC < arr_get HP h -> h <> 572 ->
  GI m1 m DL BC OL SL -> LOC2 m1 -> K <= h <= 572 -> 0 <= ovf < 599 ->
  0 <= arr_get DL (arr_get HP h) < tsize t ->
  GS regs h ovf ->
  let n := arr_get HP h in
  let ld := arr_get DL (arr_get DL n) in
  let bits := if ML <=? ld then ML else ld + 1 in
  let ovf' := if ML <=? ld then ovf + 1 else ovf in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x578)) : word) m s6u_rom)
           (mkst R (if MC <? n then (if h =? 572 then ((waddr! (AddrU.f_build_tree + 0x6c0)) : word) else ((waddr! (AddrU.f_build_tree + 0x578)) : word)) else ((waddr! (AddrU.f_build_tree + 0x5f0)) : word)) m' s6u_rom)
    /\ GI m1 m' (arr_set DL n (wrap16 bits)) BC OL SL
    /\ (if MC <? n then GS R (h + 1) ovf' else GSA R h ovf' n bits)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb HS8 Hmc Hsp LFC PQH RFC.
  intros regs m1 m DL BC OL SL h ovf R30C1 R30C2 R30C3 HG HLOC Hh Hovf Rd HR0.
  openGI HG HC RDL LDL RBC LBC ROL RSL.
  pose proof HC as (_ & _ & HAG0 & _). pose proof (LOC2_keep m1 m HAG0 HLOC) as ((C16 & C56 & C40 & C32 & C24 & C48) & C64 & C8). clear HAG0.
  open_ciT HC.
  destruct HR0 as (P10 & P11 & P12 & P13 & P14 & P15 & P26 & P19 & P22 & P24 & P27 & P2 & P16 & P17 & P5 & P6 & P7 & P28 & P29 & P30).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof ml_range as Hml. pose proof base_range as Hbase. pose proof EXP_span as Hexp. pose proof STP_range as Hstp'.
  pose proof (PQH h ltac:(lia)) as Rn.
  nodeG DL h RDL LDL Rd Vh Vn Vd Vdd.
  cbv zeta.
  assert (GIfin : forall bits, 0 <= bits <= 16 ->
            (forall i, 0 <= i < tsize t -> 0 <= arr_get (arr_set DL (arr_get HP h) (wrap16 bits)) i < 65536)
            /\ arr_len (arr_set DL (arr_get HP h) (wrap16 bits)) = tsize t).
  { intros bits Hb. split; [| rewrite arr_len_set; exact LDL].
    intros i Hi. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range bits); lia | apply RDL; exact Hi]. }
  destruct (Z.leb_spec ML (arr_get DL (arr_get DL (arr_get HP h)))) as [Cb|Cb];
    destruct (Z.ltb_spec MC (arr_get HP h)) as [Cl|Cl]; [destruct (Z.eqb_spec h 572) as [Ce|Ce] | | destruct (Z.eqb_spec h 572) as [Ce|Ce] |].
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl Ce; lia) | lia | congruence ].   (* case 1: excluded by this lemma's premises *)
  - run_open 40%nat [false; false; false; false; false; true; false; true; false] [RVal (EVar 43)] GSP
        [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; 0; NHP; NDP; STP t; NT; NBC; 0; 0; EXP t; 0] FC DL HP DP BC. 5: ob_sok_a. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    all: dbg_left.
    nf_in Hms. rewrite !Vh in Hms.
    destruct (GIfin ML ltac:(lia)) as [A1 A2].
    blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)]
      ltac:(repeat (split; [assumption|]); assumption) ltac:(split; [gregs HR Hfr | fr_weak Hfr]).
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl; lia) | lia | congruence ].   (* case 3: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl Ce; lia) | lia | congruence ].   (* case 4: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl Ce; lia) | lia | congruence ].   (* case 5: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl; lia) | lia | congruence ].   (* case 6: excluded by this lemma's premises *)
Qed.

(*     (        ): gA_blk, case 3 of 6 (the statement + this case's premises; its proof is the original
   prefix and this branch, verbatim) *)
Lemma gA_blk_r30_3 : forall regs m1 m DL BC OL SL h ovf,
  ML <= arr_get DL (arr_get DL (arr_get HP h)) -> arr_get HP h <= MC ->
  GI m1 m DL BC OL SL -> LOC2 m1 -> K <= h <= 572 -> 0 <= ovf < 599 ->
  0 <= arr_get DL (arr_get HP h) < tsize t ->
  GS regs h ovf ->
  let n := arr_get HP h in
  let ld := arr_get DL (arr_get DL n) in
  let bits := if ML <=? ld then ML else ld + 1 in
  let ovf' := if ML <=? ld then ovf + 1 else ovf in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x578)) : word) m s6u_rom)
           (mkst R (if MC <? n then (if h =? 572 then ((waddr! (AddrU.f_build_tree + 0x6c0)) : word) else ((waddr! (AddrU.f_build_tree + 0x578)) : word)) else ((waddr! (AddrU.f_build_tree + 0x5f0)) : word)) m' s6u_rom)
    /\ GI m1 m' (arr_set DL n (wrap16 bits)) BC OL SL
    /\ (if MC <? n then GS R (h + 1) ovf' else GSA R h ovf' n bits)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb HS8 Hmc Hsp LFC PQH RFC.
  intros regs m1 m DL BC OL SL h ovf R30C1 R30C2 HG HLOC Hh Hovf Rd HR0.
  openGI HG HC RDL LDL RBC LBC ROL RSL.
  pose proof HC as (_ & _ & HAG0 & _). pose proof (LOC2_keep m1 m HAG0 HLOC) as ((C16 & C56 & C40 & C32 & C24 & C48) & C64 & C8). clear HAG0.
  open_ciT HC.
  destruct HR0 as (P10 & P11 & P12 & P13 & P14 & P15 & P26 & P19 & P22 & P24 & P27 & P2 & P16 & P17 & P5 & P6 & P7 & P28 & P29 & P30).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof ml_range as Hml. pose proof base_range as Hbase. pose proof EXP_span as Hexp. pose proof STP_range as Hstp'.
  pose proof (PQH h ltac:(lia)) as Rn.
  nodeG DL h RDL LDL Rd Vh Vn Vd Vdd.
  cbv zeta.
  assert (GIfin : forall bits, 0 <= bits <= 16 ->
            (forall i, 0 <= i < tsize t -> 0 <= arr_get (arr_set DL (arr_get HP h) (wrap16 bits)) i < 65536)
            /\ arr_len (arr_set DL (arr_get HP h) (wrap16 bits)) = tsize t).
  { intros bits Hb. split; [| rewrite arr_len_set; exact LDL].
    intros i Hi. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range bits); lia | apply RDL; exact Hi]. }
  destruct (Z.leb_spec ML (arr_get DL (arr_get DL (arr_get HP h)))) as [Cb|Cb];
    destruct (Z.ltb_spec MC (arr_get HP h)) as [Cl|Cl]; [destruct (Z.eqb_spec h 572) as [Ce|Ce] | | destruct (Z.eqb_spec h 572) as [Ce|Ce] |].
  - exfalso; first [ (clear - R30C1 R30C2 Cb Cl Ce; lia) | lia | congruence ].   (* case 1: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 Cb Cl Ce; lia) | lia | congruence ].   (* case 2: excluded by this lemma's premises *)
  - run_open 40%nat [false; false; false; false; false; true; false; false] [RVal (EVar 43)] GSP
        [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; 0; NHP; NDP; STP t; NT; NBC; 0; 0; EXP t; 0] FC DL HP DP BC. 5: ob_sok_a. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    all: dbg_left.
    nf_in Hms. rewrite !Vh in Hms.
    destruct (GIfin ML ltac:(lia)) as [A1 A2].
    blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)]
      ltac:(repeat (split; [assumption|]); assumption) ltac:(split; [gregs HR Hfr | fr_weak Hfr]).
    all: try (f_equal; nf; vfix; ltb_tf; zlit_logic; lia).
  - exfalso; first [ (clear - R30C1 R30C2 Cb Cl Ce; lia) | lia | congruence ].   (* case 4: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 Cb Cl Ce; lia) | lia | congruence ].   (* case 5: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 Cb Cl; lia) | lia | congruence ].   (* case 6: excluded by this lemma's premises *)
Qed.

(*     (        ): gA_blk, case 4 of 6 (the statement + this case's premises; its proof is the original
   prefix and this branch, verbatim) *)
Lemma gA_blk_r30_4 : forall regs m1 m DL BC OL SL h ovf,
  arr_get DL (arr_get DL (arr_get HP h)) < ML -> MC < arr_get HP h -> h = 572 ->
  GI m1 m DL BC OL SL -> LOC2 m1 -> K <= h <= 572 -> 0 <= ovf < 599 ->
  0 <= arr_get DL (arr_get HP h) < tsize t ->
  GS regs h ovf ->
  let n := arr_get HP h in
  let ld := arr_get DL (arr_get DL n) in
  let bits := if ML <=? ld then ML else ld + 1 in
  let ovf' := if ML <=? ld then ovf + 1 else ovf in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x578)) : word) m s6u_rom)
           (mkst R (if MC <? n then (if h =? 572 then ((waddr! (AddrU.f_build_tree + 0x6c0)) : word) else ((waddr! (AddrU.f_build_tree + 0x578)) : word)) else ((waddr! (AddrU.f_build_tree + 0x5f0)) : word)) m' s6u_rom)
    /\ GI m1 m' (arr_set DL n (wrap16 bits)) BC OL SL
    /\ (if MC <? n then GS R (h + 1) ovf' else GSA R h ovf' n bits)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb HS8 Hmc Hsp LFC PQH RFC.
  intros regs m1 m DL BC OL SL h ovf R30C1 R30C2 R30C3 HG HLOC Hh Hovf Rd HR0.
  openGI HG HC RDL LDL RBC LBC ROL RSL.
  pose proof HC as (_ & _ & HAG0 & _). pose proof (LOC2_keep m1 m HAG0 HLOC) as ((C16 & C56 & C40 & C32 & C24 & C48) & C64 & C8). clear HAG0.
  open_ciT HC.
  destruct HR0 as (P10 & P11 & P12 & P13 & P14 & P15 & P26 & P19 & P22 & P24 & P27 & P2 & P16 & P17 & P5 & P6 & P7 & P28 & P29 & P30).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof ml_range as Hml. pose proof base_range as Hbase. pose proof EXP_span as Hexp. pose proof STP_range as Hstp'.
  pose proof (PQH h ltac:(lia)) as Rn.
  nodeG DL h RDL LDL Rd Vh Vn Vd Vdd.
  cbv zeta.
  assert (GIfin : forall bits, 0 <= bits <= 16 ->
            (forall i, 0 <= i < tsize t -> 0 <= arr_get (arr_set DL (arr_get HP h) (wrap16 bits)) i < 65536)
            /\ arr_len (arr_set DL (arr_get HP h) (wrap16 bits)) = tsize t).
  { intros bits Hb. split; [| rewrite arr_len_set; exact LDL].
    intros i Hi. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range bits); lia | apply RDL; exact Hi]. }
  destruct (Z.leb_spec ML (arr_get DL (arr_get DL (arr_get HP h)))) as [Cb|Cb];
    destruct (Z.ltb_spec MC (arr_get HP h)) as [Cl|Cl]; [destruct (Z.eqb_spec h 572) as [Ce|Ce] | | destruct (Z.eqb_spec h 572) as [Ce|Ce] |].
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl Ce; lia) | lia | congruence ].   (* case 1: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl Ce; lia) | lia | congruence ].   (* case 2: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl; lia) | lia | congruence ].   (* case 3: excluded by this lemma's premises *)
  - run_open 40%nat [false; false; false; false; false; false; true; true] [RVal (EVar 43)] GSP
        [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; 0; NHP; NDP; STP t; NT; NBC; 0; 0; EXP t; 0] FC DL HP DP BC. 5: ob_sok_a. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    all: dbg_left.
    nf_in Hms. rewrite !Vh, !Vn, !Vd in Hms.
    destruct (GIfin (arr_get DL (arr_get DL (arr_get HP h)) + 1) ltac:(lia)) as [A1 A2].
    blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)]
      ltac:(repeat (split; [assumption|]); assumption) ltac:(split; [gregs HR Hfr | fr_weak Hfr]).
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl Ce; lia) | lia | congruence ].   (* case 5: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl; lia) | lia | congruence ].   (* case 6: excluded by this lemma's premises *)
Qed.

(*     (        ): gA_blk, case 5 of 6 (the statement + this case's premises; its proof is the original
   prefix and this branch, verbatim) *)
Lemma gA_blk_r30_5 : forall regs m1 m DL BC OL SL h ovf,
  arr_get DL (arr_get DL (arr_get HP h)) < ML -> MC < arr_get HP h -> h <> 572 ->
  GI m1 m DL BC OL SL -> LOC2 m1 -> K <= h <= 572 -> 0 <= ovf < 599 ->
  0 <= arr_get DL (arr_get HP h) < tsize t ->
  GS regs h ovf ->
  let n := arr_get HP h in
  let ld := arr_get DL (arr_get DL n) in
  let bits := if ML <=? ld then ML else ld + 1 in
  let ovf' := if ML <=? ld then ovf + 1 else ovf in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x578)) : word) m s6u_rom)
           (mkst R (if MC <? n then (if h =? 572 then ((waddr! (AddrU.f_build_tree + 0x6c0)) : word) else ((waddr! (AddrU.f_build_tree + 0x578)) : word)) else ((waddr! (AddrU.f_build_tree + 0x5f0)) : word)) m' s6u_rom)
    /\ GI m1 m' (arr_set DL n (wrap16 bits)) BC OL SL
    /\ (if MC <? n then GS R (h + 1) ovf' else GSA R h ovf' n bits)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb HS8 Hmc Hsp LFC PQH RFC.
  intros regs m1 m DL BC OL SL h ovf R30C1 R30C2 R30C3 HG HLOC Hh Hovf Rd HR0.
  openGI HG HC RDL LDL RBC LBC ROL RSL.
  pose proof HC as (_ & _ & HAG0 & _). pose proof (LOC2_keep m1 m HAG0 HLOC) as ((C16 & C56 & C40 & C32 & C24 & C48) & C64 & C8). clear HAG0.
  open_ciT HC.
  destruct HR0 as (P10 & P11 & P12 & P13 & P14 & P15 & P26 & P19 & P22 & P24 & P27 & P2 & P16 & P17 & P5 & P6 & P7 & P28 & P29 & P30).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof ml_range as Hml. pose proof base_range as Hbase. pose proof EXP_span as Hexp. pose proof STP_range as Hstp'.
  pose proof (PQH h ltac:(lia)) as Rn.
  nodeG DL h RDL LDL Rd Vh Vn Vd Vdd.
  cbv zeta.
  assert (GIfin : forall bits, 0 <= bits <= 16 ->
            (forall i, 0 <= i < tsize t -> 0 <= arr_get (arr_set DL (arr_get HP h) (wrap16 bits)) i < 65536)
            /\ arr_len (arr_set DL (arr_get HP h) (wrap16 bits)) = tsize t).
  { intros bits Hb. split; [| rewrite arr_len_set; exact LDL].
    intros i Hi. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range bits); lia | apply RDL; exact Hi]. }
  destruct (Z.leb_spec ML (arr_get DL (arr_get DL (arr_get HP h)))) as [Cb|Cb];
    destruct (Z.ltb_spec MC (arr_get HP h)) as [Cl|Cl]; [destruct (Z.eqb_spec h 572) as [Ce|Ce] | | destruct (Z.eqb_spec h 572) as [Ce|Ce] |].
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl Ce; lia) | lia | congruence ].   (* case 1: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl Ce; lia) | lia | congruence ].   (* case 2: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl; lia) | lia | congruence ].   (* case 3: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl Ce; lia) | lia | congruence ].   (* case 4: excluded by this lemma's premises *)
  - run_open 40%nat [false; false; false; false; false; false; true; false] [RVal (EVar 43)] GSP
        [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; 0; NHP; NDP; STP t; NT; NBC; 0; 0; EXP t; 0] FC DL HP DP BC. 5: ob_sok_a. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    all: dbg_left.
    nf_in Hms. rewrite !Vh, !Vn, !Vd in Hms.
    destruct (GIfin (arr_get DL (arr_get DL (arr_get HP h)) + 1) ltac:(lia)) as [A1 A2].
    blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)]
      ltac:(repeat (split; [assumption|]); assumption) ltac:(split; [gregs HR Hfr | fr_weak Hfr]).
  - exfalso; first [ (clear - R30C1 R30C2 R30C3 Cb Cl; lia) | lia | congruence ].   (* case 6: excluded by this lemma's premises *)
Qed.

(*     (        ): gA_blk, case 6 of 6 (the statement + this case's premises; its proof is the original
   prefix and this branch, verbatim) *)
Lemma gA_blk_r30_6 : forall regs m1 m DL BC OL SL h ovf,
  arr_get DL (arr_get DL (arr_get HP h)) < ML -> arr_get HP h <= MC ->
  GI m1 m DL BC OL SL -> LOC2 m1 -> K <= h <= 572 -> 0 <= ovf < 599 ->
  0 <= arr_get DL (arr_get HP h) < tsize t ->
  GS regs h ovf ->
  let n := arr_get HP h in
  let ld := arr_get DL (arr_get DL n) in
  let bits := if ML <=? ld then ML else ld + 1 in
  let ovf' := if ML <=? ld then ovf + 1 else ovf in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x578)) : word) m s6u_rom)
           (mkst R (if MC <? n then (if h =? 572 then ((waddr! (AddrU.f_build_tree + 0x6c0)) : word) else ((waddr! (AddrU.f_build_tree + 0x578)) : word)) else ((waddr! (AddrU.f_build_tree + 0x5f0)) : word)) m' s6u_rom)
    /\ GI m1 m' (arr_set DL n (wrap16 bits)) BC OL SL
    /\ (if MC <? n then GS R (h + 1) ovf' else GSA R h ovf' n bits)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb HS8 Hmc Hsp LFC PQH RFC.
  intros regs m1 m DL BC OL SL h ovf R30C1 R30C2 HG HLOC Hh Hovf Rd HR0.
  openGI HG HC RDL LDL RBC LBC ROL RSL.
  pose proof HC as (_ & _ & HAG0 & _). pose proof (LOC2_keep m1 m HAG0 HLOC) as ((C16 & C56 & C40 & C32 & C24 & C48) & C64 & C8). clear HAG0.
  open_ciT HC.
  destruct HR0 as (P10 & P11 & P12 & P13 & P14 & P15 & P26 & P19 & P22 & P24 & P27 & P2 & P16 & P17 & P5 & P6 & P7 & P28 & P29 & P30).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof ml_range as Hml. pose proof base_range as Hbase. pose proof EXP_span as Hexp. pose proof STP_range as Hstp'.
  pose proof (PQH h ltac:(lia)) as Rn.
  nodeG DL h RDL LDL Rd Vh Vn Vd Vdd.
  cbv zeta.
  assert (GIfin : forall bits, 0 <= bits <= 16 ->
            (forall i, 0 <= i < tsize t -> 0 <= arr_get (arr_set DL (arr_get HP h) (wrap16 bits)) i < 65536)
            /\ arr_len (arr_set DL (arr_get HP h) (wrap16 bits)) = tsize t).
  { intros bits Hb. split; [| rewrite arr_len_set; exact LDL].
    intros i Hi. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range bits); lia | apply RDL; exact Hi]. }
  destruct (Z.leb_spec ML (arr_get DL (arr_get DL (arr_get HP h)))) as [Cb|Cb];
    destruct (Z.ltb_spec MC (arr_get HP h)) as [Cl|Cl]; [destruct (Z.eqb_spec h 572) as [Ce|Ce] | | destruct (Z.eqb_spec h 572) as [Ce|Ce] |].
  - exfalso; first [ (clear - R30C1 R30C2 Cb Cl Ce; lia) | lia | congruence ].   (* case 1: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 Cb Cl Ce; lia) | lia | congruence ].   (* case 2: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 Cb Cl; lia) | lia | congruence ].   (* case 3: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 Cb Cl Ce; lia) | lia | congruence ].   (* case 4: excluded by this lemma's premises *)
  - exfalso; first [ (clear - R30C1 R30C2 Cb Cl Ce; lia) | lia | congruence ].   (* case 5: excluded by this lemma's premises *)
  - run_open 40%nat [false; false; false; false; false; false; false] [RVal (EVar 43)] GSP
        [S; T; SP; E; h; MC; K - 1; ML; BASE; ovf; 0; NHP; NDP; STP t; NT; NBC; 0; 0; EXP t; 0] FC DL HP DP BC. 5: ob_sok_a. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    all: dbg_left.
    nf_in Hms. rewrite !Vh, !Vn, !Vd in Hms.
    destruct (GIfin (arr_get DL (arr_get DL (arr_get HP h)) + 1) ltac:(lia)) as [A1 A2].
    blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl (arr_get HP h)]
      ltac:(repeat (split; [assumption|]); assumption) ltac:(split; [gregs HR Hfr | fr_weak Hfr]).
    all: try (f_equal; nf; vfix; ltb_tf; zlit_logic; lia).
Qed.

Lemma gA_blk : forall regs m1 m DL BC OL SL h ovf,
  GI m1 m DL BC OL SL -> LOC2 m1 -> K <= h <= 572 -> 0 <= ovf < 599 ->
  0 <= arr_get DL (arr_get HP h) < tsize t ->
  GS regs h ovf ->
  let n := arr_get HP h in
  let ld := arr_get DL (arr_get DL n) in
  let bits := if ML <=? ld then ML else ld + 1 in
  let ovf' := if ML <=? ld then ovf + 1 else ovf in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x578)) : word) m s6u_rom)
           (mkst R (if MC <? n then (if h =? 572 then ((waddr! (AddrU.f_build_tree + 0x6c0)) : word) else ((waddr! (AddrU.f_build_tree + 0x578)) : word)) else ((waddr! (AddrU.f_build_tree + 0x5f0)) : word)) m' s6u_rom)
    /\ GI m1 m' (arr_set DL n (wrap16 bits)) BC OL SL
    /\ (if MC <? n then GS R (h + 1) ovf' else GSA R h ovf' n bits)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb HS8 Hmc Hsp LFC PQH RFC.
  intros regs m1 m DL BC OL SL h ovf HG HLOC Hh Hovf Rd HR0.
  (*     (        ): which case, by lia (no rewriting of the goal) *)
  assert (R30D : ((ML <= arr_get DL (arr_get DL (arr_get HP h))) /\ (MC < arr_get HP h) /\ (h = 572)) \/ ((ML <= arr_get DL (arr_get DL (arr_get HP h))) /\ (MC < arr_get HP h) /\ (h <> 572)) \/ ((ML <= arr_get DL (arr_get DL (arr_get HP h))) /\ (arr_get HP h <= MC)) \/ ((arr_get DL (arr_get DL (arr_get HP h)) < ML) /\ (MC < arr_get HP h) /\ (h = 572)) \/ ((arr_get DL (arr_get DL (arr_get HP h)) < ML) /\ (MC < arr_get HP h) /\ (h <> 572)) \/ ((arr_get DL (arr_get DL (arr_get HP h)) < ML) /\ (arr_get HP h <= MC))) by lia.
  destruct R30D as [[R30D1_1 [R30D1_2 R30D1_3]] | [[R30D2_1 [R30D2_2 R30D2_3]] | [[R30D3_1 R30D3_2] | [[R30D4_1 [R30D4_2 R30D4_3]] | [[R30D5_1 [R30D5_2 R30D5_3]] | [R30D6_1 R30D6_2]]]]]].
  - exact (gA_blk_r30_1 regs m1 m DL BC OL SL h ovf R30D1_1 R30D1_2 R30D1_3 HG HLOC Hh Hovf Rd HR0).
  - exact (gA_blk_r30_2 regs m1 m DL BC OL SL h ovf R30D2_1 R30D2_2 R30D2_3 HG HLOC Hh Hovf Rd HR0).
  - exact (gA_blk_r30_3 regs m1 m DL BC OL SL h ovf R30D3_1 R30D3_2 HG HLOC Hh Hovf Rd HR0).
  - exact (gA_blk_r30_4 regs m1 m DL BC OL SL h ovf R30D4_1 R30D4_2 R30D4_3 HG HLOC Hh Hovf Rd HR0).
  - exact (gA_blk_r30_5 regs m1 m DL BC OL SL h ovf R30D5_1 R30D5_2 R30D5_3 HG HLOC Hh Hovf Rd HR0).
  - exact (gA_blk_r30_6 regs m1 m DL BC OL SL h ovf R30D6_1 R30D6_2 HG HLOC Hh Hovf Rd HR0).
Qed.

Goal True. idtac "gA_blk OK". exact I. Qed.

End PhaseG.
End Walk.
End FXG.
