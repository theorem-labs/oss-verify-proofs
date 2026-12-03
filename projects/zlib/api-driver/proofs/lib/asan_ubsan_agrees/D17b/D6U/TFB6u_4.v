                                                  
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod BitsLib BuildTreeLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel ScanModel SendModel TreesTab CompressModel
  BuildTreeModel GenBitlenModel RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u Callee6u TreesApi6u TrApi6u FillWin6uD
  CompressBlk6u_1 CompressBlk6u_4 BuildTree6u_11 TrSmall6u TrStored6u ScanTree6u SendTree6u_1 SendTree6u_5 TFB6u_1 TFB6u_2 TFB6u_3.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 64).
Local Abbreviation BRm := (BR6u F mem0 S p PBL).

Hypothesis HH : FBHu F mem0 mem S p PBL ds ra sp buf bufp len last.

Let MEMSET : memset_run6u := fbh_mset _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let MEMCPY : memcpy_run6u := fbh_mcpy _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := fbh_L _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := fbh_FS _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hret : ret_ok ra := fbh_ret _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := fbh_br _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := fbh_binv _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6u mem := fbh_rod _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlast : 0 <= last <= 1 := fbh_last _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : 0 <= len < 2 ^ 32 := fbh_len _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6u := fbh_fr _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := fbh_pbl _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HUB : UBT S p := fbh_ub _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : TFB_FRAME6u <= sp <= 2 ^ 63 := proj1 Hcf.
(* [comment removed for export] *)
Local Abbreviation GFB := (TFB6u_1.GFB S p PBL sp).
Local Abbreviation FI := (TFB6u_1.FI F mem0 mem S p PBL sp).
Local Abbreviation KR := (TFB6u_1.KR S sp last).
Local Abbreviation VB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.VB.
Local Abbreviation FBv := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.FBv.
Local Abbreviation KPN := TFB6u_1.KPN.
Local Abbreviation KRW := (TFB6u_1.KRW S sp last).
Local Abbreviation KPW := TFB6u_1.KPW.
Local Abbreviation KR_W := (TFB6u_1.KR_W S sp last).
Local Abbreviation HS8 := (TFB6u_1.HS8 F mem0 mem S p PBL ds ra sp buf bufp len last HH).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [TFB6u_1.tfF].

(* [comment removed for export] *)
Local Ltac fb_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      lazymatch v with
      | pb ?tt ?i =>
          match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
            eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
      | arr_get bl_order_a ?i =>
          match goal with H : cells sg m ?P 1 1%nat _ (arr_get bl_order_a) |- _ =>
            eapply (bytes_read_at sg m P _ (arr_get bl_order_a) i a _ H); [lia | pose proof (bl_order_bound i); lia | lia | reflexivity] end
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite zw_u; reflexivity
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; fb_read
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; change (2 ^ 2) with 4 in *; zcond_close
            | nf; match goal with H : zaluw ALU_SRL _ _ = 0 |- _ => rewrite !H end; zcond_close
            | nf; apply SendTree6u_1.srl_check0u; lia
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; first [apply pb_range | apply bl_order_bound] ].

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
Local Ltac ob_fbq := intros; nf; first [apply pb_range | apply bl_order_bound].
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
Local Ltac run C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_open C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* [comment removed for export] *)
Local Ltac runv C fuel dirs rds pins pv rv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv rv (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac runv_open C fuel dirs rds pins pv rv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv rv (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run_dbg C fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_dbg s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6u_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br6 HB :=
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5940; dsred in C5936; dsred in Cpb;
  let TLc := fresh "TLc" in let TLd := fresh "TLd" in let TDd := fresh "TDd" in let BLc := fresh "BLc" in let BLd := fresh "BLd" in
  pose proof (arrays_fc s6u_segs _ _ _ TL Har) as TLc; pose proof (arrays_dl s6u_segs _ _ _ TL Har) as TLd;
  pose proof (arrays_dl s6u_segs _ _ _ TD Har) as TDd;
  pose proof (arrays_fc s6u_segs _ _ _ TB Har) as BLc; pose proof (arrays_dl s6u_segs _ _ _ TB Har) as BLd;
  rewrite ?SendTree6u_1.tree_dl_set_bi_buf in TLd; rewrite ?SendTree6u_1.tree_dl_set_bi_buf in TDd;
  rewrite ?SendTree6u_1.tree_fc_set_bi_buf in TLc; rewrite ?SendTree6u_1.tree_fc_set_bi_buf in BLc; rewrite ?SendTree6u_1.tree_dl_set_bi_buf in BLd;
  cbn [toff tsize tree_fc tree_dl] in TLc, TLd, TDd, BLc, BLd;
  replace (S + 212 + 2) with (S + 214) in TLd by lia; replace (S + 2504 + 2) with (S + 2506) in TDd by lia;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp'; unfold TFB_FRAME6u in Hsp';
  let HPBL' := fresh "HPBL'" in pose proof HPBL as HPBL';
  let Hcf' := fresh "Hcf'" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in
  pose proof Hcf as Hcf'; destruct Hcf' as (_ & _ & _ & HfS & HfP); unfold TFB_FRAME6u, dsl_SIZE in HfS, HfP.

(* [comment removed for export] *)
Local Ltac open_fi HF :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in let HGR := fresh "HGR" in
  pose proof HF as HF'; destruct HF' as (HB & HRC & HAG & MF & HGR); unfold mapped in MF; open_br6 HB.

(* [comment removed for export] *)
Local Ltac wr_tower MS MP :=
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in
              intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [ apply MS; lia | apply MP; lia ]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.

(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold TFB6u_1.GFB;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | assumption | f_equal; lia | f_equal; f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.
(* [comment removed for export] *)
Local Ltac cnt_reg HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    rewrite ?lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    vm_compute; reflexivity
  end.
Local Ltac kregs HR Hfr := unfold TFB6u_1.KR; regs_of HR Hfr.
Local Ltac kd H := destruct H as (K8 & K9 & K20 & K21 & K2).
Local Ltac kdw H := destruct H as (K8 & K9 & K2).
Local Ltac kregsw HR Hfr := unfold TFB6u_1.KRW; regs_of HR Hfr.

(* [comment removed for export] *)
Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                           | apply mod16_congr; lia
                           | apply mod16_up; lia
                           | rewrite land16_mod; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | rewrite ?szwrap32_mod16, ?Z.mod_mod by lia; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | repeat (rewrite (szwrap_small 16) by lia); first [reflexivity | apply mod16_congr; lia] ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; first [reflexivity | apply mod16_congr; lia | apply mod16_up; lia]
                          | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply wrap16_id'; lia
                          | apply land16_wrap16; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply land16_range ].
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia
                        | lazymatch goal with H : SendTree6u_1.RBr _ _ _ |- _ => exact H end
                        | apply Z.mod_small; lia ].

Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply SendTree6u_1.srl_eq'u; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
Local Ltac rb_flush r HR vnorm :=
  unfold SendTree6u_1.RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply SendTree6u_1.srl_eq'u; [vrange | vwrap | lia].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac rb_keep r HR vnorm :=
  unfold SendTree6u_1.RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr].
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac sll_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; f_equal; lia.
Local Ltac sll_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); f_equal; lia.

(* [comment removed for export] *)
Local Ltac site_fin Hms HR Hfr HB HRC HAG MF HGR MS MP tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clear_wr R6u _ _ HRC); wr_tower MS MP
                                 | split; [ ag_tower HAG
                                          | split; [ intros x Hx; repeat apply wbytes_grows; apply MF; exact Hx
                                                   | intros x Hx; repeat apply wbytes_grows; apply HGR; exact Hx ] ] ] ]
                 | tregs ]
      end
  end.
(* [comment removed for export] *)
Local Ltac site_finx Hms HR Hfr HB HRC HAG MF HGR MS MP tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eexists; eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clear_wr R6u _ _ HRC); wr_tower MS MP
                                 | split; [ ag_tower HAG
                                          | split; [ intros x Hx; repeat apply wbytes_grows; apply MF; exact Hx
                                                   | intros x Hx; repeat apply wbytes_grows; apply HGR; exact Hx ] ] ] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition gC : cfg := CFG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.FXG.Walk.FBv [] [EVar 50%nat] [AddrU.f_build_tree; AddrU.f_scan_tree] [].

(* [comment removed for export] *)
Definition KR3 (R : bvmap 5 word) : Prop := getr R 18 = zw len /\ getr R 19 = zw bufp.
Definition K3P : list (Z * expr) := KPN ++ [(18, EVar 38); (19, EVar 39)].

(* [comment removed for export] *)
Lemma g_blk : forall (pc : word) (off : Z) (ra' : Z) regs m1 m X,
  (pc = ((waddr! (AddrU.f__tr_flush_block + 0x104)) : word) /\ off = 857 /\ ra' = (addr! (AddrU.f__tr_flush_block + 0x110))) \/ (pc = ((waddr! (AddrU.f__tr_flush_block + 0x110)) : word) /\ off = 881 /\ ra' = (addr! (AddrU.f__tr_flush_block + 0x11c)))
  \/ (pc = ((waddr! (AddrU.f__tr_flush_block + 0x13c)) : word) /\ off = 905 /\ ra' = (addr! (AddrU.f__tr_flush_block + 0x148))) ->
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! AddrU.f_build_tree) : word) m s6u_rom)
    /\ KR R /\ KR3 R /\ getr R 10 = zw S /\ getr R 11 = zw (S + 2047 + off) /\ getr R 1 = zw ra'
    /\ (forall r : reg, reg_in r [1; 10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros pc off ra' regs m1 m X Hcase HF HK (P18 & P19) Hbufp. open_fi HF. kd HK.
  destruct Hcase as [(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]].
  (*     (             ): one sentence per case, each holding ONE engine run *)
  - run gC 10%nat NoDirs NoReads K3P [S; PB; 0; 0; 0; last; len; bufp; SP] X;
     exists R; split; [exact Hms|]; split; [kregs HR Hfr|]; split; [unfold KR3; regs_of HR Hfr|];
     split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  - run gC 10%nat NoDirs NoReads K3P [S; PB; 0; 0; 0; last; len; bufp; SP] X;
     exists R; split; [exact Hms|]; split; [kregs HR Hfr|]; split; [unfold KR3; regs_of HR Hfr|];
     split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  - run gC 10%nat NoDirs NoReads K3P [S; PB; 0; 0; 0; last; len; bufp; SP] X;
     exists R; split; [exact Hms|]; split; [kregs HR Hfr|]; split; [unfold KR3; regs_of HR Hfr|];
     split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
Lemma sc_blk : forall (t : tree_id) regs m1 m X,
  (t = TL \/ t = TD) ->
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= (match t with TL => ds_l_max_code X | _ => ds_d_max_code X end) < 600 ->
  exists R,
    msteps s6u_segs (mkst regs (match t with TL => ((waddr! (AddrU.f__tr_flush_block + 0x11c)) : word) | _ => ((waddr! (AddrU.f__tr_flush_block + 0x12c)) : word) end) m s6u_rom) (mkst R ((waddr! AddrU.f_scan_tree) : word) m s6u_rom)
    /\ KR R /\ KR3 R /\ getr R 10 = zw S /\ getr R 11 = zw (S + toff t)
    /\ getr R 12 = zw (match t with TL => ds_l_max_code X | _ => ds_d_max_code X end)
    /\ getr R 1 = zw (match t with TL => (addr! (AddrU.f__tr_flush_block + 0x12c)) | _ => (addr! (AddrU.f__tr_flush_block + 0x13c)) end)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros t regs m1 m X Ht HF HK (P18 & P19) Hbufp Hmc. open_fi HF. kd HK.
  pose proof (dsl_l_desc_max_code _ _ _ _ _ _ _ _ Hsc) as Cml. pose proof (dsl_d_desc_max_code _ _ _ _ _ _ _ _ Hsc) as Cmd.
  destruct Ht as [-> | ->]; cbn [toff] in *.
  - run_open gC 10%nat NoDirs [RVal (EVar 41)] K3P [S; PB; 0; 0; 0; last; len; bufp; SP; ds_l_max_code X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "SCB1" g end.
    exists R; split; [exact Hms|]; split; [kregs HR Hfr|]; split; [unfold KR3; regs_of HR Hfr|].
    split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run_open gC 10%nat NoDirs [RVal (EVar 42)] K3P [S; PB; 0; 0; 0; last; len; bufp; SP; 0; ds_d_max_code X] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "SCB2" g end.
    exists R; split; [exact Hms|]; split; [kregs HR Hfr|]; split; [unfold KR3; regs_of HR Hfr|].
    split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  all: match goal with |- ?g => idtac "SCBLEFT" g end.
Qed.

Local Ltac frw a Hr := rewrite (a _) by (eapply reg_in_sub; [|exact Hr]; reflexivity).

(* [comment removed for export] *)
Lemma trees_phase : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 ->
  let X1 := build_tree X TL in
  let X2 := build_tree X1 TD in
  let mcl := ds_l_max_code X2 in
  let X3 := scan_tree X2 TL mcl in
  let mcd := ds_d_max_code X3 in
  let X4 := scan_tree X3 TD mcd in
  let X5 := build_tree X4 TB in
  bt_safe X TL -> bt_safe X1 TD ->
  (0 <= mcl /\ mcl + 1 < 573) -> (forall i, 0 <= i <= mcl -> 0 <= Len X2 TL i <= 15) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (tree_dl X2 TL) i < 65536) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X2) i < 65536) ->
  (0 <= mcd /\ mcd + 1 < 61) -> (forall i, 0 <= i <= mcd -> 0 <= Len X3 TD i <= 15) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (tree_dl X3 TD) i < 65536) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X3) i < 65536) ->
  bt_safe X4 TB ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x104)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f__tr_flush_block + 0x148)) : word) m' s6u_rom)
    /\ FI m1 m' X5 /\ KR R /\ KR3 R
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HK3 Hbufp. cbv zeta. intros S1 S2 Hmcl Hl15 Hdl1 Hty1 Hmcd Hd15 Hdl2 Hty2 S3.
  (* [comment removed for export] *)
  destruct (g_blk ((waddr! (AddrU.f__tr_flush_block + 0x104)) : word) 857 (addr! (AddrU.f__tr_flush_block + 0x110)) regs m1 m X ltac:(left; repeat split; reflexivity) HF HK HK3 Hbufp)
    as (R0 & Hms0 & HK0 & HK30 & A10 & A11 & A1 & Hfr0).
  destruct (call_bt _ _ _ _ _ _ _ _ _ _ _ _ _ HH R0 m1 m X TL ((waddr! (AddrU.f__tr_flush_block + 0x110)) : word) HF S1 ltac:(apply ret_ok_even; reflexivity) A10
              ltac:(rewrite A11; f_equal; cbn; lia) (proj2 (proj2 (proj2 (proj2 HK0)))) ltac:(rewrite A1; apply bv_eq; reflexivity))
    as (R1 & ma & Hms1 & HF1 & _ & Q2 & Hfr1).
  assert (HK1 : KR R1 /\ KR3 R1).
  { destruct HK0 as (K8 & K9 & K20 & K21 & K2). destruct HK30 as (K18 & K19). unfold KR, KR3.
    rewrite !(Hfr1 8%bv eq_refl), !(Hfr1 9%bv eq_refl), !(Hfr1 20%bv eq_refl), !(Hfr1 21%bv eq_refl), Q2,
            !(Hfr1 18%bv eq_refl), !(Hfr1 19%bv eq_refl). repeat split; assumption. }
  destruct HK1 as [HK1 HK31].
  (* [comment removed for export] *)
  destruct (g_blk ((waddr! (AddrU.f__tr_flush_block + 0x110)) : word) 881 (addr! (AddrU.f__tr_flush_block + 0x11c)) R1 m1 ma _ ltac:(right; left; repeat split; reflexivity) HF1 HK1 HK31 Hbufp)
    as (R2 & Hms2 & HK2 & HK32 & B10 & B11 & B1 & Hfr2).
  destruct (call_bt _ _ _ _ _ _ _ _ _ _ _ _ _ HH R2 m1 ma _ TD ((waddr! (AddrU.f__tr_flush_block + 0x11c)) : word) HF1 S2 ltac:(apply ret_ok_even; reflexivity) B10
              ltac:(rewrite B11; f_equal; cbn; lia) (proj2 (proj2 (proj2 (proj2 HK2)))) ltac:(rewrite B1; apply bv_eq; reflexivity))
    as (R3 & mb & Hms3 & HF3 & _ & Q2' & Hfr3).
  assert (HK3' : KR R3 /\ KR3 R3).
  { destruct HK2 as (K8 & K9 & K20 & K21 & K2). destruct HK32 as (K18 & K19). unfold KR, KR3.
    rewrite !(Hfr3 8%bv eq_refl), !(Hfr3 9%bv eq_refl), !(Hfr3 20%bv eq_refl), !(Hfr3 21%bv eq_refl), Q2',
            !(Hfr3 18%bv eq_refl), !(Hfr3 19%bv eq_refl). repeat split; assumption. }
  destruct HK3' as [HKa HK3a].
  (* [comment removed for export] *)
  destruct (sc_blk TL R3 m1 mb _ ltac:(left; reflexivity) HF3 HKa HK3a Hbufp ltac:(cbn; lia)) as (R4 & Hms4 & HK4 & HK34 & C10 & C11 & C12 & C1 & Hfr4).
  destruct (call_sc _ _ _ _ _ _ _ _ _ _ _ _ _ HH R4 m1 mb _ TL (ds_l_max_code (build_tree (build_tree X TL) TD)) ((waddr! (AddrU.f__tr_flush_block + 0x12c)) : word) HF3
              ltac:(apply ret_ok_even; reflexivity) ltac:(left; reflexivity) ltac:(cbn [tsize]; lia) Hl15 Hdl1 Hty1
              C10 C11 C12 (proj2 (proj2 (proj2 (proj2 HK4)))) ltac:(rewrite C1; apply bv_eq; reflexivity))
    as (R5 & mc5 & Hms5 & HF5 & _ & Q2'' & Hfr5).
  assert (HK5' : KR R5 /\ KR3 R5).
  { destruct HK4 as (K8 & K9 & K20 & K21 & K2). destruct HK34 as (K18 & K19). unfold KR, KR3.
    rewrite !(Hfr5 8%bv eq_refl), !(Hfr5 9%bv eq_refl), !(Hfr5 20%bv eq_refl), !(Hfr5 21%bv eq_refl), Q2'',
            !(Hfr5 18%bv eq_refl), !(Hfr5 19%bv eq_refl). repeat split; assumption. }
  destruct HK5' as [HK5 HK35].
  (* [comment removed for export] *)
  destruct (sc_blk TD R5 m1 mc5 _ ltac:(right; reflexivity) HF5 HK5 HK35 Hbufp ltac:(cbn; lia)) as (R6' & Hms6 & HK6 & HK36 & D10 & D11 & D12 & D1 & Hfr6).
  destruct (call_sc _ _ _ _ _ _ _ _ _ _ _ _ _ HH R6' m1 mc5 _ TD (ds_d_max_code (scan_tree (build_tree (build_tree X TL) TD) TL (ds_l_max_code (build_tree (build_tree X TL) TD)))) ((waddr! (AddrU.f__tr_flush_block + 0x13c)) : word) HF5
              ltac:(apply ret_ok_even; reflexivity) ltac:(right; reflexivity) ltac:(cbn [tsize]; lia) Hd15 Hdl2 Hty2
              D10 D11 D12 (proj2 (proj2 (proj2 (proj2 HK6)))) ltac:(rewrite D1; apply bv_eq; reflexivity))
    as (R7 & md & Hms7 & HF7 & _ & Q2x & Hfr7).
  assert (HK7' : KR R7 /\ KR3 R7).
  { destruct HK6 as (K8 & K9 & K20 & K21 & K2). destruct HK36 as (K18 & K19). unfold KR, KR3.
    rewrite !(Hfr7 8%bv eq_refl), !(Hfr7 9%bv eq_refl), !(Hfr7 20%bv eq_refl), !(Hfr7 21%bv eq_refl), Q2x,
            !(Hfr7 18%bv eq_refl), !(Hfr7 19%bv eq_refl). repeat split; assumption. }
  destruct HK7' as [HK7 HK37].
  (* [comment removed for export] *)
  destruct (g_blk ((waddr! (AddrU.f__tr_flush_block + 0x13c)) : word) 905 (addr! (AddrU.f__tr_flush_block + 0x148)) R7 m1 md _ ltac:(right; right; repeat split; reflexivity) HF7 HK7 HK37 Hbufp)
    as (R8 & Hms8 & HK8 & HK38 & E10 & E11 & E1 & Hfr8).
  destruct (call_bt _ _ _ _ _ _ _ _ _ _ _ _ _ HH R8 m1 md _ TB ((waddr! (AddrU.f__tr_flush_block + 0x148)) : word) HF7 S3 ltac:(apply ret_ok_even; reflexivity) E10
              ltac:(rewrite E11; f_equal; cbn; lia) (proj2 (proj2 (proj2 (proj2 HK8)))) ltac:(rewrite E1; apply bv_eq; reflexivity))
    as (R9 & me & Hms9 & HF9 & _ & Q2y & Hfr9).
  exists R9, me. split.
  { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5|].
    eapply msteps_trans; [exact Hms6|]. eapply msteps_trans; [exact Hms7|]. eapply msteps_trans; [exact Hms8 | exact Hms9]. }
  split; [exact HF9|].
  split.
  { destruct HK8 as (K8 & K9 & K20 & K21 & K2). unfold KR.
    rewrite !(Hfr9 8%bv eq_refl), !(Hfr9 9%bv eq_refl), !(Hfr9 20%bv eq_refl), !(Hfr9 21%bv eq_refl), Q2y. repeat split; assumption. }
  split.
  { destruct HK38 as (K18 & K19). unfold KR3. rewrite !(Hfr9 18%bv eq_refl), !(Hfr9 19%bv eq_refl). repeat split; assumption. }
  intros r Hr. frw Hfr9 Hr. frw Hfr8 Hr. frw Hfr7 Hr. frw Hfr6 Hr. frw Hfr5 Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr.
  apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition mC : cfg := CFG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.FXG.Walk.FBv [] [EVar 50%nat] [(addr! (AddrU.f__tr_flush_block + 0x148)); (addr! (AddrU.f__tr_flush_block + 0x164)); (addr! (AddrU.f__tr_flush_block + 0x17c)); (addr! (AddrU.f__tr_flush_block + 0x194)); (addr! (AddrU.f__tr_flush_block + 0x1ac)); (addr! (AddrU.f__tr_flush_block + 0x1f0)); (addr! (AddrU.f__tr_flush_block + 0x208)); (addr! (AddrU.f__tr_flush_block + 0x220)); (addr! (AddrU.f__tr_flush_block + 0x238)); (addr! (AddrU.f__tr_flush_block + 0x250)); (addr! (AddrU.f__tr_flush_block + 0x268)); (addr! (AddrU.f__tr_flush_block + 0x280)); (addr! (AddrU.f__tr_flush_block + 0x298)); (addr! (AddrU.f__tr_flush_block + 0x2b0)); (addr! (AddrU.f__tr_flush_block + 0x2c8)); (addr! (AddrU.f__tr_flush_block + 0x2e0)); (addr! (AddrU.f__tr_flush_block + 0x2ec))] [].

Local Abbreviation BLL X i := (arr_get (ds_bl_tree_dl X) i).
(* [comment removed for export] *)
Definition MBP : list (Z * expr) := K3P ++ [(10, EAdd (EVar 32) (ELit 2748))].

Lemma mprobe_18 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> 0 <= BLL X 15 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x148)) : word) m s6u_rom)
           (mkst R (if BLL X 15 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x164)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 15 <> 0 -> getr R 10 = zw 18)
    /\ (BLL X 15 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 15 = BLL X 15) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 15) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 15))] K3P [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT18" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 15))] K3P [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF18" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT18" g end.
Qed.

Lemma mprobe_17 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 1 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x164)) : word) m s6u_rom)
           (mkst R (if BLL X 1 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x17c)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 1 <> 0 -> getr R 10 = zw 17)
    /\ (BLL X 1 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 1 = BLL X 1) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 1) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 1))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT17" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 1))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF17" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT17" g end.
Qed.

Lemma mprobe_16 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 14 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x17c)) : word) m s6u_rom)
           (mkst R (if BLL X 14 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x194)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 14 <> 0 -> getr R 10 = zw 16)
    /\ (BLL X 14 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 14 = BLL X 14) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 14) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 14))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT16" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 14))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF16" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT16" g end.
Qed.

Lemma mprobe_15 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 2 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x194)) : word) m s6u_rom)
           (mkst R (if BLL X 2 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x1ac)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 2 <> 0 -> getr R 10 = zw 15)
    /\ (BLL X 2 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 2 = BLL X 2) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 2) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 2))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT15" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 2))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF15" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT15" g end.
Qed.

Lemma mprobe_14 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 13 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x1ac)) : word) m s6u_rom)
           (mkst R (if BLL X 13 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x1f0)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 13 <> 0 -> getr R 10 = zw 14)
    /\ (BLL X 13 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 13 = BLL X 13) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 13) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 13))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT14" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 13))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF14" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT14" g end.
Qed.

Lemma mprobe_13 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 3 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x1f0)) : word) m s6u_rom)
           (mkst R (if BLL X 3 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x208)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 3 <> 0 -> getr R 10 = zw 13)
    /\ (BLL X 3 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 3 = BLL X 3) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 3) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 3))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT13" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 3))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF13" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT13" g end.
Qed.

Lemma mprobe_12 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 12 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x208)) : word) m s6u_rom)
           (mkst R (if BLL X 12 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x220)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 12 <> 0 -> getr R 10 = zw 12)
    /\ (BLL X 12 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 12 = BLL X 12) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 12) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 12))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT12" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 12))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF12" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT12" g end.
Qed.

Lemma mprobe_11 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 4 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x220)) : word) m s6u_rom)
           (mkst R (if BLL X 4 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x238)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 4 <> 0 -> getr R 10 = zw 11)
    /\ (BLL X 4 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 4 = BLL X 4) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 4) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 4))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT11" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 4))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF11" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT11" g end.
Qed.

Lemma mprobe_10 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 11 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x238)) : word) m s6u_rom)
           (mkst R (if BLL X 11 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x250)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 11 <> 0 -> getr R 10 = zw 10)
    /\ (BLL X 11 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 11 = BLL X 11) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 11) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 11))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT10" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 11))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF10" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT10" g end.
Qed.

Lemma mprobe_9 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 5 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x250)) : word) m s6u_rom)
           (mkst R (if BLL X 5 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x268)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 5 <> 0 -> getr R 10 = zw 9)
    /\ (BLL X 5 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 5 = BLL X 5) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 5) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 5))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT9" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 5))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF9" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT9" g end.
Qed.

Lemma mprobe_8 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 10 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x268)) : word) m s6u_rom)
           (mkst R (if BLL X 10 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x280)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 10 <> 0 -> getr R 10 = zw 8)
    /\ (BLL X 10 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 10 = BLL X 10) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 10) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 10))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT8" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 10))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF8" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT8" g end.
Qed.

Lemma mprobe_7 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 6 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x280)) : word) m s6u_rom)
           (mkst R (if BLL X 6 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x298)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 6 <> 0 -> getr R 10 = zw 7)
    /\ (BLL X 6 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 6 = BLL X 6) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 6) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 6))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT7" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 6))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF7" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT7" g end.
Qed.

Lemma mprobe_6 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 9 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x298)) : word) m s6u_rom)
           (mkst R (if BLL X 9 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x2b0)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 9 <> 0 -> getr R 10 = zw 6)
    /\ (BLL X 9 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 9 = BLL X 9) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 9) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 9))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT6" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 9))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF6" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT6" g end.
Qed.

Lemma mprobe_5 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 7 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x2b0)) : word) m s6u_rom)
           (mkst R (if BLL X 7 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x2c8)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 7 <> 0 -> getr R 10 = zw 5)
    /\ (BLL X 7 = 0 -> getr R 10 = zw (S + 2748))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 7 = BLL X 7) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 7) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 7))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT5" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 7))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF5" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. split; [intros E0; exfalso; exact (E E0)|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT5" g end.
Qed.

Lemma mprobe_4 : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw (S + 2748) -> 0 <= BLL X 8 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x2c8)) : word) m s6u_rom)
           (mkst R (if BLL X 8 =? 0 then ((waddr! (AddrU.f__tr_flush_block + 0x2e0)) : word) else ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word)) m s6u_rom)
    /\ KR R /\ KR3 R /\ (BLL X 8 <> 0 -> getr R 10 = zw 4)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp P10 Hv. open_fi HF. kd HK. open_ubt HUB.
  assert (Ev : pb (ds_bl_tree_dl X) 8 = BLL X 8) by (apply pb_small; exact Hv).
  destruct (Z.eqb_spec (BLL X 8) 0) as [E|E].
  - run_open mC 12%nat [false; true] [RVal (EApp1 4 (ELit 8))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPT4" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros NE; exfalso; exact (NE E)|]. fr_weak Hfr.
  - run_open mC 12%nat [false; false] [RVal (EApp1 4 (ELit 8))] MBP [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: match goal with |- ?g => idtac "MPF4" g end.
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
    split; [intros _; reg1 HR Hfr|]. fr_weak Hfr.
  all: match goal with |- ?g => idtac "MPLEFT4" g end.
Qed.

(* [comment removed for export] *)
Definition mbv (X : deflate_state) : Z :=
  if negb (BLL X 15 =? 0) then 18 else
  if negb (BLL X 1 =? 0) then 17 else
  if negb (BLL X 14 =? 0) then 16 else
  if negb (BLL X 2 =? 0) then 15 else
  if negb (BLL X 13 =? 0) then 14 else
  if negb (BLL X 3 =? 0) then 13 else
  if negb (BLL X 12 =? 0) then 12 else
  if negb (BLL X 4 =? 0) then 11 else
  if negb (BLL X 11 =? 0) then 10 else
  if negb (BLL X 5 =? 0) then 9 else
  if negb (BLL X 10 =? 0) then 8 else
  if negb (BLL X 6 =? 0) then 7 else
  if negb (BLL X 9 =? 0) then 6 else
  if negb (BLL X 7 =? 0) then 5 else
  if negb (BLL X 8 =? 0) then 4 else
  if negb (BLL X 0 =? 0) then 3 else 2.

Lemma bblt_step : forall f X mb,
  build_bl_tree_loop (Datatypes.S f) X mb =
    (if 3 <=? mb then if negb (Len X TB (arr_get bl_order_a mb) =? 0) then mb else build_bl_tree_loop f X (mb - 1) else mb).
Proof. reflexivity. Qed.

Lemma mbv_eq : forall X, build_bl_tree_loop 17 X 18 = mbv X.
Proof.
  intros X. unfold mbv. unfold Len, tree_dl.
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 18) with 15 by (vm_compute; reflexivity). replace (18 - 1) with 17 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 15 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 17) with 1 by (vm_compute; reflexivity). replace (17 - 1) with 16 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 1 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 16) with 14 by (vm_compute; reflexivity). replace (16 - 1) with 15 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 14 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 15) with 2 by (vm_compute; reflexivity). replace (15 - 1) with 14 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 2 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 14) with 13 by (vm_compute; reflexivity). replace (14 - 1) with 13 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 13 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 13) with 3 by (vm_compute; reflexivity). replace (13 - 1) with 12 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 3 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 12) with 12 by (vm_compute; reflexivity). replace (12 - 1) with 11 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 12 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 11) with 4 by (vm_compute; reflexivity). replace (11 - 1) with 10 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 4 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 10) with 11 by (vm_compute; reflexivity). replace (10 - 1) with 9 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 11 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 9) with 5 by (vm_compute; reflexivity). replace (9 - 1) with 8 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 5 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 8) with 10 by (vm_compute; reflexivity). replace (8 - 1) with 7 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 10 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 7) with 6 by (vm_compute; reflexivity). replace (7 - 1) with 6 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 6 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 6) with 9 by (vm_compute; reflexivity). replace (6 - 1) with 5 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 9 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 5) with 7 by (vm_compute; reflexivity). replace (5 - 1) with 4 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 7 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 4) with 8 by (vm_compute; reflexivity). replace (4 - 1) with 3 by reflexivity.
  destruct (arr_get (ds_bl_tree_dl X) 8 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. cbn [Z.leb]. unfold Len, tree_dl. replace (arr_get bl_order_a 3) with 0 by (vm_compute; reflexivity).
  destruct (arr_get (ds_bl_tree_dl X) 0 =? 0); cbn [negb]; [|reflexivity].
  rewrite bblt_step. reflexivity.
Qed.

Lemma mbv_range : forall X, 2 <= mbv X <= 18.
Proof. intros X. unfold mbv. repeat (destruct (negb _); [lia|]). lia. Qed.

(* [comment removed for export] *)
Lemma mprobe_last : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> 0 <= BLL X 0 < 65536 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x2e0)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word) m s6u_rom)
    /\ KR R /\ KR3 R /\ getr R 10 = zw (if negb (BLL X 0 =? 0) then 3 else 2)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK (P18 & P19) Hbufp Hv. open_fi HF. kd HK.
  assert (Ev : pb (ds_bl_tree_dl X) 0 = BLL X 0) by (apply pb_small; exact Hv).
  run_open mC 12%nat NoDirs [RVal (EApp1 4 (ELit 0))] K3P [S; PB; 0; 0; 0; last; len; bufp; SP] X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [unfold KR3; regs_of HR Hfr|].
  split; [| fr_weak Hfr].
  let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; nf; rewrite Ev.
  destruct (Z.eqb_spec (BLL X 0) 0) as [E|E].
  - rewrite E. vm_compute. reflexivity.
  - replace (BLL X 0 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). vm_compute. reflexivity.
Qed.

Lemma mb_chain : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 ->
  (forall k, 0 <= k < 39 -> 0 <= BLL X k < 65536) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x148)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f__tr_flush_block + 0x2ec)) : word) m s6u_rom)
    /\ KR R /\ KR3 R /\ getr R 10 = zw (mbv X)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HKt Hbufp Hty. unfold mbv.
  destruct (mprobe_18 regs m1 m X HF HK HKt Hbufp (Hty 15 ltac:(lia))) as (R0 & Hms0 & HK0 & HKt0 & HV0 & HP0 & Hfr0).
  destruct (Z.eqb_spec (BLL X 15) 0) as [E0|E0]; cbn [negb].
  2:{ exists R0. split; [ exact Hms0|]. split; [exact HK0|]. split; [exact HKt0|]. split; [exact (HV0 E0)|]. exact Hfr0. }
  destruct (mprobe_17 R0 m1 m X HF HK0 HKt0 Hbufp (HP0 E0) (Hty 1 ltac:(lia))) as (R1 & Hms1 & HK1 & HKt1 & HV1 & HP1 & Hfr1).
  destruct (Z.eqb_spec (BLL X 1) 0) as [E1|E1]; cbn [negb].
  2:{ exists R1. split; [eapply msteps_trans; [exact Hms0|]; exact Hms1|]. split; [exact HK1|]. split; [exact HKt1|]. split; [exact (HV1 E1)|]. intros r Hr. rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_16 R1 m1 m X HF HK1 HKt1 Hbufp (HP1 E1) (Hty 14 ltac:(lia))) as (R2 & Hms2 & HK2 & HKt2 & HV2 & HP2 & Hfr2).
  destruct (Z.eqb_spec (BLL X 14) 0) as [E2|E2]; cbn [negb].
  2:{ exists R2. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; exact Hms2|]. split; [exact HK2|]. split; [exact HKt2|]. split; [exact (HV2 E2)|]. intros r Hr. rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_15 R2 m1 m X HF HK2 HKt2 Hbufp (HP2 E2) (Hty 2 ltac:(lia))) as (R3 & Hms3 & HK3 & HKt3 & HV3 & HP3 & Hfr3).
  destruct (Z.eqb_spec (BLL X 2) 0) as [E3|E3]; cbn [negb].
  2:{ exists R3. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; exact Hms3|]. split; [exact HK3|]. split; [exact HKt3|]. split; [exact (HV3 E3)|]. intros r Hr. rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_14 R3 m1 m X HF HK3 HKt3 Hbufp (HP3 E3) (Hty 13 ltac:(lia))) as (R4 & Hms4 & HK4 & HKt4 & HV4 & HP4 & Hfr4).
  destruct (Z.eqb_spec (BLL X 13) 0) as [E4|E4]; cbn [negb].
  2:{ exists R4. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; exact Hms4|]. split; [exact HK4|]. split; [exact HKt4|]. split; [exact (HV4 E4)|]. intros r Hr. rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_13 R4 m1 m X HF HK4 HKt4 Hbufp (HP4 E4) (Hty 3 ltac:(lia))) as (R5 & Hms5 & HK5 & HKt5 & HV5 & HP5 & Hfr5).
  destruct (Z.eqb_spec (BLL X 3) 0) as [E5|E5]; cbn [negb].
  2:{ exists R5. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; exact Hms5|]. split; [exact HK5|]. split; [exact HKt5|]. split; [exact (HV5 E5)|]. intros r Hr. rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_12 R5 m1 m X HF HK5 HKt5 Hbufp (HP5 E5) (Hty 12 ltac:(lia))) as (R6 & Hms6 & HK6 & HKt6 & HV6 & HP6 & Hfr6).
  destruct (Z.eqb_spec (BLL X 12) 0) as [E6|E6]; cbn [negb].
  2:{ exists R6. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; exact Hms6|]. split; [exact HK6|]. split; [exact HKt6|]. split; [exact (HV6 E6)|]. intros r Hr. rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_11 R6 m1 m X HF HK6 HKt6 Hbufp (HP6 E6) (Hty 4 ltac:(lia))) as (R7 & Hms7 & HK7 & HKt7 & HV7 & HP7 & Hfr7).
  destruct (Z.eqb_spec (BLL X 4) 0) as [E7|E7]; cbn [negb].
  2:{ exists R7. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; exact Hms7|]. split; [exact HK7|]. split; [exact HKt7|]. split; [exact (HV7 E7)|]. intros r Hr. rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_10 R7 m1 m X HF HK7 HKt7 Hbufp (HP7 E7) (Hty 11 ltac:(lia))) as (R8 & Hms8 & HK8 & HKt8 & HV8 & HP8 & Hfr8).
  destruct (Z.eqb_spec (BLL X 11) 0) as [E8|E8]; cbn [negb].
  2:{ exists R8. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; exact Hms8|]. split; [exact HK8|]. split; [exact HKt8|]. split; [exact (HV8 E8)|]. intros r Hr. rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_9 R8 m1 m X HF HK8 HKt8 Hbufp (HP8 E8) (Hty 5 ltac:(lia))) as (R9 & Hms9 & HK9 & HKt9 & HV9 & HP9 & Hfr9).
  destruct (Z.eqb_spec (BLL X 5) 0) as [E9|E9]; cbn [negb].
  2:{ exists R9. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; exact Hms9|]. split; [exact HK9|]. split; [exact HKt9|]. split; [exact (HV9 E9)|]. intros r Hr. rewrite (Hfr9 r Hr). rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_8 R9 m1 m X HF HK9 HKt9 Hbufp (HP9 E9) (Hty 10 ltac:(lia))) as (R10 & Hms10 & HK10 & HKt10 & HV10 & HP10 & Hfr10).
  destruct (Z.eqb_spec (BLL X 10) 0) as [E10|E10]; cbn [negb].
  2:{ exists R10. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; eapply msteps_trans; [exact Hms9|]; exact Hms10|]. split; [exact HK10|]. split; [exact HKt10|]. split; [exact (HV10 E10)|]. intros r Hr. rewrite (Hfr10 r Hr). rewrite (Hfr9 r Hr). rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_7 R10 m1 m X HF HK10 HKt10 Hbufp (HP10 E10) (Hty 6 ltac:(lia))) as (R11 & Hms11 & HK11 & HKt11 & HV11 & HP11 & Hfr11).
  destruct (Z.eqb_spec (BLL X 6) 0) as [E11|E11]; cbn [negb].
  2:{ exists R11. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; eapply msteps_trans; [exact Hms9|]; eapply msteps_trans; [exact Hms10|]; exact Hms11|]. split; [exact HK11|]. split; [exact HKt11|]. split; [exact (HV11 E11)|]. intros r Hr. rewrite (Hfr11 r Hr). rewrite (Hfr10 r Hr). rewrite (Hfr9 r Hr). rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_6 R11 m1 m X HF HK11 HKt11 Hbufp (HP11 E11) (Hty 9 ltac:(lia))) as (R12 & Hms12 & HK12 & HKt12 & HV12 & HP12 & Hfr12).
  destruct (Z.eqb_spec (BLL X 9) 0) as [E12|E12]; cbn [negb].
  2:{ exists R12. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; eapply msteps_trans; [exact Hms9|]; eapply msteps_trans; [exact Hms10|]; eapply msteps_trans; [exact Hms11|]; exact Hms12|]. split; [exact HK12|]. split; [exact HKt12|]. split; [exact (HV12 E12)|]. intros r Hr. rewrite (Hfr12 r Hr). rewrite (Hfr11 r Hr). rewrite (Hfr10 r Hr). rewrite (Hfr9 r Hr). rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_5 R12 m1 m X HF HK12 HKt12 Hbufp (HP12 E12) (Hty 7 ltac:(lia))) as (R13 & Hms13 & HK13 & HKt13 & HV13 & HP13 & Hfr13).
  destruct (Z.eqb_spec (BLL X 7) 0) as [E13|E13]; cbn [negb].
  2:{ exists R13. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; eapply msteps_trans; [exact Hms9|]; eapply msteps_trans; [exact Hms10|]; eapply msteps_trans; [exact Hms11|]; eapply msteps_trans; [exact Hms12|]; exact Hms13|]. split; [exact HK13|]. split; [exact HKt13|]. split; [exact (HV13 E13)|]. intros r Hr. rewrite (Hfr13 r Hr). rewrite (Hfr12 r Hr). rewrite (Hfr11 r Hr). rewrite (Hfr10 r Hr). rewrite (Hfr9 r Hr). rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_4 R13 m1 m X HF HK13 HKt13 Hbufp (HP13 E13) (Hty 8 ltac:(lia))) as (R14 & Hms14 & HK14 & HKt14 & HV14 & Hfr14).
  destruct (Z.eqb_spec (BLL X 8) 0) as [E14|E14]; cbn [negb].
  2:{ exists R14. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; eapply msteps_trans; [exact Hms9|]; eapply msteps_trans; [exact Hms10|]; eapply msteps_trans; [exact Hms11|]; eapply msteps_trans; [exact Hms12|]; eapply msteps_trans; [exact Hms13|]; exact Hms14|]. split; [exact HK14|]. split; [exact HKt14|]. split; [exact (HV14 E14)|]. intros r Hr. rewrite (Hfr14 r Hr). rewrite (Hfr13 r Hr). rewrite (Hfr12 r Hr). rewrite (Hfr11 r Hr). rewrite (Hfr10 r Hr). rewrite (Hfr9 r Hr). rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr). }
  destruct (mprobe_last R14 m1 m X HF HK14 HKt14 Hbufp (Hty 0 ltac:(lia))) as (RL & HmsL & HKL & HKtL & HVL & HfrL).
  exists RL. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; eapply msteps_trans; [exact Hms9|]; eapply msteps_trans; [exact Hms10|]; eapply msteps_trans; [exact Hms11|]; eapply msteps_trans; [exact Hms12|]; eapply msteps_trans; [exact Hms13|]; eapply msteps_trans; [exact Hms14|]; exact HmsL|]. split; [exact HKL|]. split; [exact HKtL|]. split; [exact HVL|]. intros r Hr. rewrite (HfrL r Hr). rewrite (Hfr14 r Hr). rewrite (Hfr13 r Hr). rewrite (Hfr12 r Hr). rewrite (Hfr11 r Hr). rewrite (Hfr10 r Hr). rewrite (Hfr9 r Hr). rewrite (Hfr8 r Hr). rewrite (Hfr7 r Hr). rewrite (Hfr6 r Hr). rewrite (Hfr5 r Hr). rewrite (Hfr4 r Hr). rewrite (Hfr3 r Hr). rewrite (Hfr2 r Hr). rewrite (Hfr1 r Hr). exact (Hfr0 r Hr).
Qed.
End Walk.
End FXG.
