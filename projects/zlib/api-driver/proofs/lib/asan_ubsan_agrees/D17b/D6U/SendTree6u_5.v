                                                  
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u TreesApi6u TrApi6u CompressBlk6u_1 SendTree6u_1 SendTree6u_2 SendTree6u_3 SendTree6u_4.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (t : tree_id) (mc : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation T := (S + toff t).
Local Abbreviation SP := (sp - 112).
Local Abbreviation BRm := (BR6u F mem0 S p PBL).
(* [comment removed for export] *)
Local Abbreviation L i := (Len ds t i).
Local Abbreviation BC c := (arr_get (ds_bl_tree_fc ds) c).
Local Abbreviation BL c := (arr_get (ds_bl_tree_dl ds) c).

Hypothesis HH : STH F mem0 mem S p PBL ds ra sp t mc.

Let Hret : ret_ok ra := sth_ret _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := sth_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hfr112 : call_frame F mem S PB PBL sp 112 := sth_fr _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := sth_br _ _ _ _ _ _ _ _ _ _ _ HH.
Let Ht : t = TL \/ t = TD := sth_t _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hmc : 0 <= mc /\ mc + 1 < tsize t := sth_mc _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : forall i, 0 <= i <= mc -> 0 <= Len ds t i <= 15 := sth_len _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdl : forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl ds t) i < 65536 := sth_dl _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbC : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc ds) c < 2 ^ 15 := sth_bc _ _ _ _ _ _ _ _ _ _ _ HH.
Let HbL : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl ds) c < 16 := sth_bl _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := sth_binv _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := sth_pbl _ _ _ _ _ _ _ _ _ _ _ HH.
Let HUB : UBT S p := sth_ub _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 112 <= sp <= 2 ^ 63 := proj1 Hfr112.
Let Htt : 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ 1 <= tsize t <= 573 := toff_tsize t.
(* [comment removed for export] *)
Local Abbreviation PURE := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.PURE PBL ds).
Local Abbreviation GI := (SendTree6u_1.GI S p PBL).
Local Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CI F mem0 S p PBL ds).
Local Abbreviation PURE_send := (SendTree6u_1.PURE_send PBL ds).
Local Abbreviation PURE_Len := (SendTree6u_1.PURE_Len PBL ds t).
Local Abbreviation PURE_blc := (SendTree6u_1.PURE_blc PBL ds).
Local Abbreviation KREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.KREGS S sp t mc).
Local Abbreviation HREGS := (SendTree6u_1.HREGS S sp t mc).
Local Abbreviation DREGS := (SendTree6u_1.DREGS S sp t mc).
Local Abbreviation GREGS := (SendTree6u_1.GREGS S sp t mc).
Local Abbreviation JREGS := (SendTree6u_1.JREGS S sp t mc).
Local Abbreviation FRAME := (SendTree6u_1.FRAME sp).
Local Abbreviation cnts0 := (SendTree6u_1.cnts0 ds t).
Local Abbreviation SNEXT := (SendTree6u_1.SNEXT mc).
Local Abbreviation Htt2 := (SendTree6u_1.Htt2 F mem0 mem S p PBL ds ra sp t mc HH).
Local Abbreviation HT2 := (SendTree6u_1.HT2 F mem0 mem S p PBL ds ra sp t mc HH).
Local Abbreviation cntsnz := SendTree6u_1.cntsnz.
Local Abbreviation XZREGS := (SendTree6u_4.XZREGS S sp t mc).
Local Abbreviation XZP := SendTree6u_4.XZP.
Local Abbreviation XZ10 := SendTree6u_4.XZ10.
Local Abbreviation XZ138 := SendTree6u_4.XZ138.
Local Abbreviation z10a := (SendTree6u_4.z10a F mem0 mem S p PBL ds ra sp t mc HH).
Local Abbreviation z138a := (SendTree6u_4.z138a F mem0 mem S p PBL ds ra sp t mc HH).
Local Ltac xzregs H := destruct H as (HK & P23 & P14 & P15 & HRB & P25 & P24 & P8).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [SendTree6u_1.stF].

(* [comment removed for export] *)
Local Ltac st_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = pb ?tt ?i =>
      match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
        eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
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
            | nf; st_read
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; match goal with H : zaluw ALU_SRL _ _ = 0 |- _ => rewrite !H end; zcond_close
            | nf; apply srl_check0u; lia
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; apply pb_range ].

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
Local Ltac ob_fbq := intros; nf; apply pb_range.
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
Local Ltac run_with vb fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs stC fuel dirs rdv pinsv vbv NoRegions pv NoVals (SendTree6u_1.stF ds t) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_with_open vb fuel dirs rds pins pv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in vb in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs stC fuel dirs rdv pinsv vbv NoRegions pv NoVals (SendTree6u_1.stF ds t) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run fuel dirs rds pins pv := run_with VB fuel dirs rds pins pv.
Local Ltac run_open fuel dirs rds pins pv := run_with_open VB fuel dirs rds pins pv.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_dbg s6u_segs stC fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6u_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br HB HP :=
  let P1 := fresh "Pbinv" in let P2 := fresh "Pfc" in let P3 := fresh "Pdl" in let P4 := fresh "Plen" in let P5 := fresh "Plens" in
  pose proof HP as HP'; destruct HP' as (P1 & P2 & P3 & P4 & P5);
  let Hbv := fresh "Hbv" in let Hbb := fresh "Hbb" in let Hpd := fresh "Hpd" in
  pose proof P1 as HBI'; destruct HBI' as (Hbv & Hbb & Hpd);
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5940; dsred in C5936; dsred in Cpb;
  let TDl := fresh "TDl" in let BLc := fresh "BLc" in let BLd := fresh "BLd" in
  pose proof (arrays_dl s6u_segs _ _ _ t Har) as TDl; pose proof (arrays_fc s6u_segs _ _ _ TB Har) as BLc;
  pose proof (arrays_dl s6u_segs _ _ _ TB Har) as BLd; cbn [toff tsize] in BLc, BLd;
  (* [comment removed for export] *)
  rewrite ?tree_dl_set_bi_buf in TDl; rewrite ?tree_fc_set_bi_buf in BLc; rewrite ?tree_dl_set_bi_buf in BLd;
  try rewrite (P3 t) in TDl; try rewrite (P2 TB) in BLc; try rewrite (P3 TB) in BLd;
  cbn [tree_fc tree_dl] in BLc, BLd;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  clear Hsc Har;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp';
  let Htt' := fresh "Htt'" in pose proof Htt as Htt';
  let Hmc' := fresh "Hmc'" in pose proof Hmc as Hmc';
  let HfS := fresh "HfS" in let HfP := fresh "HfP" in
  pose proof Hfr112 as Hcf'; destruct Hcf' as (_ & _ & _ & HfS & HfP); unfold dsl_SIZE in HfS, HfP;
  pose proof Htt2 as Htt2'; open_ubt HUB.

(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.KREGS; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A;
            first [ reflexivity | f_equal; lia
                  | f_equal; change (2 ^ 3) with 8; assumption
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] ]
  end.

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
Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                           | apply mod16_congr; lia
                           | apply mod16_up; lia
                           | rewrite land16_mod; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | rewrite ?szwrap32_mod16, ?Z.mod_mod by lia; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply wrap16_id'; lia
                          | apply land16_wrap16; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply land16_range ].
(* [comment removed for export] *)
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia
                        | lazymatch goal with H : RBr _ _ _ |- _ => exact H end ].

(* [comment removed for export] *)
Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply srl_eq'u; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
(* [comment removed for export] *)
Local Ltac rb_flush r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply srl_eq'u; [vrange | vwrap | lia].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
(* [comment removed for export] *)
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac rb_keep r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr].
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

(* [comment removed for export] *)
Local Ltac site_fin Hms HR Hfr HB HP HAG tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [pure_fin HP | ag_tower HAG] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
Local Ltac site_finx Hms HR Hfr HB HP HAG tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eexists; eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [pure_fin HP | ag_tower HAG] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
Local Ltac cnt_reg HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    rewrite ?lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    vm_compute; reflexivity
  end.

Local Ltac kd H := destruct H as (K10 & K11 & K12 & K13 & K16 & K17 & K5 & K6 & K7 & K28 & K29 & K30 & K31 & K20 & K21 & K22 & K2).
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma z10k : forall regs m0 m s n nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s -> XZREGS regs n nl cnt s -> 0 <= n <= mc -> 0 <= nl < 65536 -> 2 <= cnt < 200 ->
  0 <= ds_bi_valid s <= 13 ->
  let s' := send_bits s (cnt - 2) 3 in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x8c0)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' s'
    /\ (GREGS R n 0 nl
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  intros regs m0 m s n nl cnt (HB & HPu & HAG) HX Hn Hnl Hcnt Hbv. cbv zeta.
  open_br HB HPu. xzregs HX. kd HK.
  pose proof (u64_range (getr regs 26)) as U26.
  unfold TGT. destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - subst nl. run_open 60%nat [false; false] NoReads XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; 0; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run_open 60%nat [false; true] NoReads XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
Qed.

Lemma z10f : forall regs m0 m s n nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s -> XZREGS regs n nl cnt s -> 0 <= n <= mc -> 0 <= nl < 65536 -> 2 <= cnt < 200 ->
  14 <= ds_bi_valid s <= 16 -> ds_pending s + 2 <= PBL ->
  let s' := send_bits s (cnt - 2) 3 in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x33c)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' s'
    /\ (GREGS R n 0 nl
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  intros regs m0 m s n nl cnt (HB & HPu & HAG) HX Hn Hnl Hcnt Hbv Hroom. cbv zeta.
  open_br HB HPu. xzregs HX. kd HK.
  pose proof (u64_range (getr regs 26)) as U26.
  assert (Emod : (cnt + 65534) mod 2 ^ 16 = cnt - 2) by (rewrite (mod16_up (cnt + 65534) (cnt - 2)) by lia; apply Z.mod_small; lia).
  assert (Hchk2 : zaluw ALU_SRL ((cnt + 65534) mod 2 ^ 16) (Z.lxor (ds_bi_valid s) (-1)) = 0) by (rewrite Emod; apply srl_check0u; lia).
  unfold TGT. destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - subst nl. run_open 120%nat [false; false; false; false; false; false; false; false; false; false; true; false]
        [RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; 0; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run_open 120%nat [false; false; false; false; false; false; false; false; false; false; true; true]
        [RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
Qed.

Lemma z138k : forall regs m0 m s n nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s -> XZREGS regs n nl cnt s -> 0 <= n <= mc -> 0 <= nl < 65536 -> 10 <= cnt < 200 ->
  0 <= ds_bi_valid s <= 9 ->
  let s' := send_bits s (cnt - 10) 7 in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x918)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' s'
    /\ (GREGS R n 0 nl
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  intros regs m0 m s n nl cnt (HB & HPu & HAG) HX Hn Hnl Hcnt Hbv. cbv zeta.
  open_br HB HPu. xzregs HX. kd HK.
  pose proof (u64_range (getr regs 26)) as U26.
  unfold TGT. destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - subst nl. run_open 60%nat [false; false] NoReads XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; 0; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run_open 60%nat [false; true] NoReads XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_keep nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
Qed.

Lemma z138f : forall regs m0 m s n nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s -> XZREGS regs n nl cnt s -> 0 <= n <= mc -> 0 <= nl < 65536 -> 10 <= cnt < 200 ->
  10 <= ds_bi_valid s <= 16 -> ds_pending s + 2 <= PBL ->
  let s' := send_bits s (cnt - 10) 7 in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x5b8)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' s'
    /\ (GREGS R n 0 nl
        /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  intros regs m0 m s n nl cnt (HB & HPu & HAG) HX Hn Hnl Hcnt Hbv Hroom. cbv zeta.
  open_br HB HPu. xzregs HX. kd HK.
  pose proof (u64_range (getr regs 26)) as U26.
  assert (Emod : (cnt + 65526) mod 2 ^ 16 = cnt - 10) by (rewrite (mod16_up (cnt + 65526) (cnt - 10)) by lia; apply Z.mod_small; lia).
  assert (Hchk2 : zaluw ALU_SRL ((cnt + 65526) mod 2 ^ 16) (Z.lxor (ds_bi_valid s) (-1)) = 0) by (rewrite Emod; apply srl_check0u; lia).
  unfold TGT. destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - subst nl. run_open 120%nat [false; false; false; false; false; false; false; false; false; false; true; false]
        [RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; 0; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
  - run_open 120%nat [false; false; false; false; false; false; false; false; false; false; true; true]
        [RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] XZP
        [S; PB; ds_pending s; ds_bi_valid s; T; mc; n; 0; nl; 0; 0; 0; 0; SP; cnt; 0; bv_unsigned (getr regs 26)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    site_fin Hms HR Hfr HB HPu HAG ltac:(st_flush nf)
      ltac:(split; [| fr_weak Hfr]; unfold GREGS; split; [kregs HR Hfr|]; repeat split; reg1 HR Hfr).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac frc3 a b c := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr), (b r Hr); exact (c r Hr).

Lemma z10b : forall regs m0 m s1 n nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s1 -> XZREGS regs n nl cnt s1 -> 0 <= n <= mc -> 0 <= nl < 65536 -> 2 <= cnt < 200 ->
  sb_room PBL s1 3 ->
  exists R m',
    msteps s6u_segs (mkst regs (XZ10 s1) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' (send_bits s1 (cnt - 2) 3)
    /\ (GREGS R n 0 nl /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  intros regs m0 m s1 n nl cnt HC HX Hn Hnl Hcnt Hroom.
  pose proof HC as (_ & (HBI & _) & _). destruct HBI as (Hbv & Hbb & Hpd).
  unfold sb_room, Buf_size in Hroom. unfold XZ10.
  destruct (Z.leb_spec 14 (ds_bi_valid s1)) as [C2|C2].
  - exact (z10f regs m0 m s1 n nl cnt HC HX Hn Hnl Hcnt ltac:(lia) ltac:(lia)).
  - exact (z10k regs m0 m s1 n nl cnt HC HX Hn Hnl Hcnt ltac:(lia)).
Qed.

Lemma z138b : forall regs m0 m s1 n nl cnt,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s1 -> XZREGS regs n nl cnt s1 -> 0 <= n <= mc -> 0 <= nl < 65536 -> 10 <= cnt < 200 ->
  sb_room PBL s1 7 ->
  exists R m',
    msteps s6u_segs (mkst regs (XZ138 s1) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' (send_bits s1 (cnt - 10) 7)
    /\ (GREGS R n 0 nl /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  intros regs m0 m s1 n nl cnt HC HX Hn Hnl Hcnt Hroom.
  pose proof HC as (_ & (HBI & _) & _). destruct HBI as (Hbv & Hbb & Hpd).
  unfold sb_room, Buf_size in Hroom. unfold XZ138.
  destruct (Z.leb_spec 10 (ds_bi_valid s1)) as [C2|C2].
  - exact (z138f regs m0 m s1 n nl cnt HC HX Hn Hnl Hcnt ltac:(lia) ltac:(lia)).
  - exact (z138k regs m0 m s1 n nl cnt HC HX Hn Hnl Hcnt ltac:(lia)).
Qed.

Lemma z_arm : forall regs m0 m s n pl nl k mx mn,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s -> DREGS regs n pl 0 nl k mx mn -> 0 <= n <= mc -> 0 <= nl < 65536 ->
  2 <= k -> mn <= k + 1 -> k + 1 <= 138 -> 0 <= mn < 10 -> 0 <= mx <= 138 -> (pl = -1 \/ 0 <= pl <= 15) ->
  let cs := if k + 1 <=? 10 then [(BC 17, BL 17); (k + 1 - 3, 3)] else [(BC 18, BL 18); (k + 1 - 11, 7)] in
  sbs_ok PBL s cs ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_send_tree + 0x100)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' (sbs_run s cs)
    /\ GREGS R n 0 nl
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m0 m s n pl nl k mx mn HC HD Hn Hnl Hk Hkm Hk1 Hmn Hmx Hpl. cbv zeta.
  destruct (Z.leb_spec (k + 1) 10) as [Ck|Ck]; cbn [sbs_ok sbs_run]; intros (_ & Hr1 & _ & Hr2 & _).
  - destruct (z10a regs m0 m s n pl nl k mx mn HC HD Hn Hnl ltac:(lia) Hkm Hmn Hmx Hpl Hr1) as (R1 & m1 & Hms1 & HC1 & HX1 & Hfr1).
    replace (k + 1 - 3) with (k - 2) by lia.
    destruct (z10b R1 m0 m1 _ n nl k HC1 HX1 Hn Hnl ltac:(lia) Hr2) as (R2 & m2 & Hms2 & HC2 & HG2 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HC2|]. split; [exact HG2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - destruct (z138a regs m0 m s n pl nl k mx mn HC HD Hn Hnl ltac:(lia) Hkm Hmn Hmx Hpl Hr1) as (R1 & m1 & Hms1 & HC1 & HX1 & Hfr1).
    replace (k + 1 - 11) with (k - 10) by lia.
    destruct (z138b R1 m0 m1 _ n nl k HC1 HX1 Hn Hnl ltac:(lia) Hr2) as (R2 & m2 & Hms2 & HC2 & HG2 & Hfr2).
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HC2|]. split; [exact HG2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition SL (s : deflate_state) (n pl c k mx mn : Z) : deflate_state :=
  send_tree_loop (Z.to_nat (mc + 1 - n)) s t mc n pl c k mx mn.
Definition OK (s : deflate_state) (n pl c k mx mn : Z) : Prop :=
  send_tree_ok PBL (Z.to_nat (mc + 1 - n)) s t mc n pl c k mx mn.

Lemma SL_step : forall s n pl c k mx mn, 0 <= n <= mc -> 1 <= mn ->
  SL s n pl c k mx mn =
    (let nl := Len s t (n + 1) in
     if (k + 1 <? mx) && (c =? nl) then SL s (n + 1) pl nl (k + 1) mx mn
     else let '(mx', mn') := tree_counts c nl in
          SL (sbs_run s (st_calls s mn c pl (k + 1))) (n + 1) c nl 0 mx' mn').
Proof.
  intros s n pl c k mx mn Hn Hmn. unfold SL.
  replace (Z.to_nat (mc + 1 - n)) with (Datatypes.S (Z.to_nat (mc + 1 - (n + 1)))) by lia.
  rewrite send_loop_S by exact Hmn. replace (n <=? mc) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
  destruct ((k + 1 <? mx) && (c =? Len s t (n + 1))); [reflexivity|].
  destruct (tree_counts c (Len s t (n + 1))); reflexivity.
Qed.

Lemma SL_out : forall s n pl c k mx mn, mc < n -> SL s n pl c k mx mn = s.
Proof. intros. unfold SL. apply send_loop_out. lia. Qed.

Lemma OK_step : forall s n pl c k mx mn, 0 <= n <= mc ->
  OK s n pl c k mx mn ->
    (let nl := Len s t (n + 1) in
     if (k + 1 <? mx) && (c =? nl) then OK s (n + 1) pl nl (k + 1) mx mn
     else let '(mx', mn') := tree_counts c nl in
          sbs_ok PBL s (st_calls s mn c pl (k + 1))
          /\ OK (sbs_run s (st_calls s mn c pl (k + 1))) (n + 1) c nl 0 mx' mn').
Proof.
  intros s n pl c k mx mn Hn H. unfold OK in *.
  replace (Z.to_nat (mc + 1 - n)) with (Datatypes.S (Z.to_nat (mc + 1 - (n + 1)))) in H by lia.
  cbn [send_tree_ok] in H. replace (n <=? mc) with true in H by (symmetry; apply Z.leb_le; lia).
  cbv zeta in H. exact H.
Qed.

(* [comment removed for export] *)
Definition cnts (pl c : Z) : Z * Z := if c =? 0 then (138, 3) else if c =? pl then (6, 3) else (7, 4).

Lemma cnts_tree_counts : forall c nl, tree_counts c nl = cnts c nl.
Proof. intros c nl. unfold tree_counts, cnts. rewrite (Z.eqb_sym c nl). reflexivity. Qed.

Definition BND (pl c k mx mn : Z) : Prop :=
  (pl = -1 \/ 0 <= pl <= 15) /\ 0 <= c <= 15 /\ 0 <= k < mx /\ (mx, mn) = cnts pl c.

Lemma BND_facts : forall pl c k mx mn, BND pl c k mx mn ->
  (mx = 138 \/ mx = 6 \/ mx = 7) /\ (mn = 3 \/ mn = 4) /\ (c = 0 -> mn = 3) /\ (c <> 0 -> c <> pl -> mn = 4) /\ (c <> 0 -> c = pl -> mn = 3).
Proof.
  intros pl c k mx mn (_ & _ & _ & E). unfold cnts in E.
  destruct (Z.eqb_spec c 0); [injection E; intros; subst; lia|].
  destruct (Z.eqb_spec c pl); injection E; intros; subst; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition FIN (m0 : word -> option byte) (regs : bvmap 5 word) (pc : word) (m : word -> option byte) (s' : deflate_state) : Prop :=
  exists R m', msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrU.f_send_tree + 0x944)) : word) m' s6u_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' s' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.KREGS R
    /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr regs r).

Local Ltac frc2 a b := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr); exact (b r Hr).

Lemma FIN_step : forall m0 regs pc m R1 pc1 m1 s',
  msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R1 pc1 m1 s6u_rom) ->
  (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R1 r = getr regs r) ->
  FIN m0 R1 pc1 m1 s' -> FIN m0 regs pc m s'.
Proof.
  intros m0 regs pc m R1 pc1 m1 s' Hms1 Hfr1 (R2 & m2 & Hms2 & HC & HK & Hfr2).
  exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HC|]. split; [exact HK|]. frc2 Hfr2 Hfr1.
Qed.

Lemma L_facts : forall i, 0 <= i <= mc + 1 -> 0 <= L i < 65536 /\ (i <= mc -> L i <= 15).
Proof.
  intros i Hi. pose proof Hmc as Hmc'. split.
  - unfold Len. apply Hdl. lia.
  - intros Hle. apply (proj2 (Hlen i ltac:(lia))).
Qed.

Lemma CI_PURE : forall m0 m s, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.PURE s.
Proof. intros m0 m s (_ & P & _). exact P. Qed.

(* [comment removed for export] *)
Lemma latch : forall m0 R m s' n pl' c' k' mx' mn',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s' -> JREGS R n pl' c' k' mx' mn' -> 0 <= n <= mc -> 0 <= c' < 65536 ->
  0 <= k' < 200 -> 0 <= mx' < 200 -> 0 <= mn' < 10 -> (pl' = -1 \/ 0 <= pl' <= 15) ->
  (forall R', HREGS R' (n + 1) pl' c' k' mx' mn' -> n + 1 <= mc ->
     FIN m0 R' ((waddr! (AddrU.f_send_tree + 0xc0)) : word) m (SL s' (n + 1) pl' c' k' mx' mn')) ->
  FIN m0 R ((waddr! (AddrU.f_send_tree + 0xb4)) : word) m (SL s' (n + 1) pl' c' k' mx' mn').
Proof.
  intros m0 R m s' n pl' c' k' mx' mn' HC HJ Hn Hc Hk Hmx Hmn Hpl HIH.
  destruct (latch_blk _ _ _ _ _ _ _ _ _ _ _ HH R m n pl' c' k' mx' mn' HJ Hn Hc Hk Hmx Hmn Hpl) as (R' & Hms & HRg & Hfr).
  eapply FIN_step; [exact Hms | exact Hfr|].
  unfold SendTree6u_1.SNEXT. destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En].
  - rewrite SL_out by lia. exists R', m. split; [apply mst_refl|]. split; [exact HC|].
    split; [exact (proj1 HRg) | intros r Hr; reflexivity].
  - apply HIH; [exact HRg | lia].
Qed.

Section Level.
Variable m0 : word -> option byte.

Lemma level : forall f n, 0 <= n -> mc + 1 - n <= Z.of_nat f ->
  forall regs m s pl c k mx mn,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m s -> HREGS regs n pl c k mx mn -> n <= mc -> BND pl c k mx mn -> c = L n ->
    OK s n pl c k mx mn -> FIN m0 regs ((waddr! (AddrU.f_send_tree + 0xc0)) : word) m (SL s n pl c k mx mn).
Proof.
  induction f as [|f IH]; intros n Hn0 Hf regs m s pl c k mx mn HC HRg Hn HB Ec Hok; [exfalso; lia|].
  pose proof Hmc as Hmc'.
  pose proof (BND_facts _ _ _ _ _ HB) as (Bmx & Bmn & Bc0 & Bc1 & Bc2). pose proof HB as (Bpl & Bc & Bk & Bcn).
  pose proof (L_facts (n + 1) ltac:(lia)) as [R1 R1'].
  pose proof (OK_step s n pl c k mx mn ltac:(lia) Hok) as Hok'. cbv zeta in Hok'.
  rewrite SL_step by lia. cbv zeta.
  rewrite (PURE_Len s (n + 1) (CI_PURE _ _ _ HC)) in Hok' |- *.
  set (nl := L (n + 1)) in *.
  assert (IHn : forall R' m' s' pl' c' k' mx' mn',
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' s' -> HREGS R' (n + 1) pl' c' k' mx' mn' -> n + 1 <= mc -> BND pl' c' k' mx' mn' -> c' = nl ->
            OK s' (n + 1) pl' c' k' mx' mn' -> FIN m0 R' ((waddr! (AddrU.f_send_tree + 0xc0)) : word) m' (SL s' (n + 1) pl' c' k' mx' mn')).
  { intros. apply (IH (n + 1)); try assumption; lia. }
  destruct (Sumbool.sumbool_of_bool ((k + 1 <? mx) && (c =? nl))) as [CC|CC]; rewrite CC in Hok' |- *.
  - (* [comment removed for export] *)
    apply andb_prop in CC. destruct CC as [C1 C2]. apply Z.ltb_lt in C1. apply Z.eqb_eq in C2.
    destruct (h_cont _ _ _ _ _ _ _ _ _ _ _ HH regs m0 m s n pl c k mx mn HC HRg ltac:(lia) Bc Bk ltac:(lia) ltac:(lia) C1 C2)
      as (R & Hms & HJ & Hfr).
    eapply FIN_step; [exact Hms | exact Hfr|].
    rewrite <- C2. apply (latch m0 R m s n pl c (k + 1) mx mn HC HJ); [lia | lia | lia | lia | lia | exact Bpl |].
    intros R' HRg' Hle. apply (IHn R' m s pl c (k + 1) mx mn HC HRg' Hle); [| exact C2 | rewrite C2; exact Hok'].
    unfold BND. repeat split; try lia. exact Bcn.
  - (* [comment removed for export] *)
    assert (Hcase : mx <= k + 1 \/ c <> nl).
    { apply Bool.andb_false_iff in CC. destruct CC as [C1|C1]; [apply Z.ltb_ge in C1; lia | apply Z.eqb_neq in C1; lia]. }
    destruct (h_emit _ _ _ _ _ _ _ _ _ _ _ HH regs m0 m s n pl c k mx mn HC HRg ltac:(lia) Bc Bk ltac:(lia) ltac:(lia) Hcase)
      as (Rd & Hmsd & HD & Hfrd).
    eapply FIN_step; [exact Hmsd | exact Hfrd|].
    rewrite cnts_tree_counts in Hok' |- *.
    assert (Hok1 : sbs_ok PBL s (st_calls s mn c pl (k + 1))).
    { clear -Hok'. unfold cnts in Hok'. destruct (nl =? 0); [exact (proj1 Hok')|]. destruct (nl =? c); exact (proj1 Hok'). }
    (* [comment removed for export] *)
    assert (ARM : exists R m', msteps s6u_segs (mkst Rd ((waddr! (AddrU.f_send_tree + 0x100)) : word) m s6u_rom) (mkst R (TGT nl) m' s6u_rom)
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.CI m0 m' (sbs_run s (st_calls s mn c pl (k + 1))) /\ GREGS R n c nl
                  /\ (forall r : reg, reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.CLOBI = false -> getr R r = getr Rd r)).
    { unfold st_calls in Hok1 |- *. rewrite !(PURE_blc s _ (CI_PURE _ _ _ HC)) in Hok1 |- *.
      change REP_3_6 with 16 in *. change REPZ_3_10 with 17 in *. change REPZ_11_138 with 18 in *.
      destruct (Z.ltb_spec (k + 1) mn) as [Km|Km].
      - exact (rep_arm _ _ _ _ _ _ _ _ _ _ _ HH Rd m0 m s n pl c nl k mx mn HC HD ltac:(lia) Bc R1 ltac:(lia) Km ltac:(lia) ltac:(lia) Hok1).
      - destruct (Z.eqb_spec c 0) as [Cz|Cz]; cbn [negb] in Hok1 |- *.
        + pose proof (Bc0 Cz) as Mn3. rewrite Cz in HD |- *.
          exact (z_arm Rd m0 m s n pl nl k mx mn HC HD ltac:(lia) R1 ltac:(lia) Km ltac:(lia) ltac:(lia) ltac:(lia) Bpl Hok1).
        + replace (k + 1 - 1) with k in Hok1 |- * by lia.
          refine (e_arm _ _ _ _ _ _ _ _ _ _ _ HH Rd m0 m s n pl c nl k mx mn HC HD _ _ R1 _ Km _ _ _ Bpl
                   _ _ Hok1).
          8: (intros Heq; pose proof (Bc2 Cz Heq); lia). 7: (intros Hne; pose proof (Bc1 Cz Hne); lia).
          6: lia. 5: lia. 4: lia. 3: lia. 2: lia. 1: lia. }
    destruct ARM as (Ra & ma & Hmsa & HCa & HGa & Hfra).
    eapply FIN_step; [exact Hmsa | exact Hfra|].
    set (s' := sbs_run s _) in *.
    unfold cnts in Hok' |- *. unfold TGT.
    destruct (Z.eqb_spec nl 0) as [E1|E1].
    + (* [comment removed for export] *)
      cbn beta iota zeta in Hok'. destruct Hok' as [_ Hok2].
      rewrite E1 in HGa, Hok2 |- *.
      destruct (tz_blk _ _ _ _ _ _ _ _ _ _ _ HH Ra ma n c HGa ltac:(lia) Bc) as (Rt & Hmst & HJt & Hfrt).
      eapply FIN_step; [exact Hmst | exact Hfrt|].
      apply (latch m0 Rt ma s' n c 0 0 138 3 HCa HJt); [lia | lia | lia | lia | lia | lia |].
      intros R' HRt Hle. apply (IHn R' ma s' c 0 0 138 3 HCa HRt Hle); [| symmetry; exact E1 | exact Hok2].
      unfold BND, cnts. cbn. repeat split; lia.
    + destruct (tnz_blk _ _ _ _ _ _ _ _ _ _ _ HH Ra ma n c nl HGa ltac:(lia) Bc ltac:(lia)) as (Rt & Hmst & HJt & Hfrt).
      eapply FIN_step; [exact Hmst | exact Hfrt|].
      unfold SendTree6u_1.cntsnz in HJt. rewrite (Z.eqb_sym c nl) in HJt.
      destruct (Z.eqb_spec nl c) as [E2|E2]; cbn [fst snd] in HJt; cbn beta iota zeta in Hok'; destruct Hok' as [_ Hok2].
      * apply (latch m0 Rt ma s' n c nl 0 6 3 HCa HJt); [lia | lia | lia | lia | lia | lia |].
        intros R' HRt Hle. apply (IHn R' ma s' c nl 0 6 3 HCa HRt Hle); [| reflexivity | exact Hok2].
        unfold BND, cnts. replace (nl =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite E2, Z.eqb_refl.
        repeat split; lia.
      * apply (latch m0 Rt ma s' n c nl 0 7 4 HCa HJt); [lia | lia | lia | lia | lia | lia |].
        intros R' HRt Hle. apply (IHn R' ma s' c nl 0 7 4 HCa HRt Hle); [| reflexivity | exact Hok2].
        unfold BND, cnts. replace (nl =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
        replace (nl =? c) with false by (symmetry; apply Z.eqb_neq; lia). repeat split; lia.
Qed.
End Level.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition send_tree_safe : Prop := OK ds 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0).

Lemma PURE0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.PURE ds.
Proof.
  pose proof HBR0 as HB. destruct HB as (_ & _ & Hlens & _ & Hplen & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_1.PURE. split; [exact Hbinv|]. split; [intros; reflexivity|]. split; [intros; reflexivity|].
  split; [exact Hplen | exact Hlens].
Qed.

Lemma send_tree_SL : send_tree ds t mc = SL ds 0 (-1) (L 0) 0 (fst cnts0) (snd cnts0).
Proof.
  unfold send_tree, SL, SendTree6u_1.cnts0. cbv zeta. replace (mc + 1 - 0) with (mc + 1) by lia.
  destruct (L 0 =? 0); reflexivity.
Qed.

(* [comment removed for export] *)
Lemma frame_keep : forall m1 m2 a v,
  agree_out GI m1 m2 -> cell s6u_segs m1 a 8 v -> SP <= a -> a + 8 <= sp -> cell s6u_segs m2 a 8 v.
Proof.
  intros m1 m2 a v Hag Hc Ha1 Ha2.
  pose proof Hfr112 as (Hsp' & _ & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof HLb as (HS' & HPB' & _). unfold dsl_SIZE in HS'.
  apply (cell_agree_out s6u_segs GI m1 m2 a 8 v Hag); [| lia | cbn; lia | exact Hc].
  unfold SendTree6u_1.GI. apply disj_franges_cons; [cbn; lia|]. apply disj_franges_cons; [cbn; lia|]. apply disj_franges_nil.
Qed.

Lemma mapped_keep : forall m1 m2,
  agree_out GI m1 m2 -> mapped m1 SP 112 -> mapped m2 SP 112.
Proof.
  intros m1 m2 Hag Hm x Hx.
  pose proof Hfr112 as (Hsp' & _ & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof HLb as (HS' & HPB' & _). unfold dsl_SIZE in HS'.
  rewrite (Hag x).
  - exact (Hm x Hx).
  - unfold SendTree6u_1.GI. intros [H|[H|H]]; cbn in H; [lia | lia | exact H].
Qed.

Theorem send_tree_run : forall regs,
  getr regs 10 = zw S -> getr regs 11 = zw T -> getr regs 12 = zw mc -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  send_tree_safe ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_send_tree) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ BRm m' (send_tree ds t mc)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SendTree6u_5.FXG.Walk.PURE (send_tree ds t mc)
    /\ getr R 2 = getr regs 2
    /\ (forall r : reg, reg_in r ST_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs P10 P11 P12 P2 P1 Hsafe.
  pose proof PURE0 as HP0. pose proof Hmc as Hmc'.
  destruct (pro_blk _ _ _ _ _ _ _ _ _ _ _ HH regs P10 P11 P12 P2 P1 HP0) as (R1 & m1 & Hms1 & HC1 & HH1 & HF1 & HM1 & Hfr1).
  pose proof (L_facts 0 ltac:(lia)) as [R0 R0']. specialize (R0' ltac:(lia)).
  assert (HB0 : BND (-1) (L 0) 0 (fst cnts0) (snd cnts0)).
  { unfold BND, cnts, SendTree6u_1.cnts0. destruct (Z.eqb_spec (L 0) 0); cbn [fst snd]; [repeat split; lia|].
    replace (L 0 =? -1) with false by (symmetry; apply Z.eqb_neq; lia). repeat split; lia. }
  destruct (level m1 (Datatypes.S (Z.to_nat (mc + 1))) 0 ltac:(lia) ltac:(lia) R1 m1 ds (-1) (L 0) 0 (fst cnts0) (snd cnts0)
              HC1 HH1 ltac:(lia) HB0 eq_refl Hsafe) as (R2 & m2 & Hms2 & HC2 & K2 & Hfr2).
  rewrite <- send_tree_SL in HC2.
  pose proof HC2 as (HB2 & HPU2 & HAG2).
  destruct HF1 as (C0 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & U).
  rewrite P1 in C0, U.
  assert (HF2 : FRAME m2 [bv_unsigned ra; bv_unsigned (getr regs 8); bv_unsigned (getr regs 9); bv_unsigned (getr regs 18);
                          bv_unsigned (getr regs 19); bv_unsigned (getr regs 20); bv_unsigned (getr regs 21);
                          bv_unsigned (getr regs 22); bv_unsigned (getr regs 23); bv_unsigned (getr regs 24);
                          bv_unsigned (getr regs 25); bv_unsigned (getr regs 26); bv_unsigned (getr regs 27)]).
  { unfold SendTree6u_1.FRAME. repeat (split; [apply (frame_keep m1 m2 _ _ HAG2); [assumption | lia | lia]|]). exact U. }
  destruct (exit_blk _ _ _ _ _ _ _ _ _ _ _ HH R2 m2 _ _ _ _ _ _ _ _ _ _ _ _ K2 HF2 (mapped_keep m1 m2 HAG2 HM1))
    as (R3 & Hms3 & E8 & E9 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E2 & E1 & Hfr3).
  exists R3, m2. split.
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
  split; [exact HB2|]. split; [exact HPU2|].
  split; [rewrite E2, P2; reflexivity|].
  apply (frame_fix R3 regs 1%bv); [rewrite E1, P1; reflexivity|].
  apply (frame_fix R3 regs 2%bv); [rewrite E2, P2; reflexivity|].
  apply (frame_fix R3 regs 8%bv); [rewrite E8; apply zw_u|].
  apply (frame_fix R3 regs 9%bv); [rewrite E9; apply zw_u|].
  apply (frame_fix R3 regs 18%bv); [rewrite E18; apply zw_u|].
  apply (frame_fix R3 regs 19%bv); [rewrite E19; apply zw_u|].
  apply (frame_fix R3 regs 20%bv); [rewrite E20; apply zw_u|].
  apply (frame_fix R3 regs 21%bv); [rewrite E21; apply zw_u|].
  apply (frame_fix R3 regs 22%bv); [rewrite E22; apply zw_u|].
  apply (frame_fix R3 regs 23%bv); [rewrite E23; apply zw_u|].
  apply (frame_fix R3 regs 24%bv); [rewrite E24; apply zw_u|].
  apply (frame_fix R3 regs 25%bv); [rewrite E25; apply zw_u|].
  apply (frame_fix R3 regs 26%bv); [rewrite E26; apply zw_u|].
  apply (frame_fix R3 regs 27%bv); [rewrite E27; apply zw_u|].
  intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Walk.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
End FXG.
