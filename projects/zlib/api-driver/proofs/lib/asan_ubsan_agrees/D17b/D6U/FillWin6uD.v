                                                  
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
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
(*         (E16 raw deflate,           ): fill_window_correct at wrap 0 or 1 ([rb_wrap], FillWin6uB.rb_run's split). *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Notation zstR := (zst s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc 272 mem S sp p zp ds.
Hypothesis Hwrap : rb_wrap (ds_wrap ds).
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6u ROM.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Hypothesis HUB : ub_pre S p zp.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation RI := (FillWin6uA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (FillWin6uA.CSTL ds).
Local Abbreviation LREGS := (FillWin6uA.LREGS S sp ds).
Local Abbreviation LF := (FillWin6uA.LF S sp p ds).
Local Abbreviation moreof := (FillWin6uA.moreof ds).
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6U_LO <= x < IMG6U_HI -> False.

(* [comment removed for export] *)
Local Abbreviation RI_updW := (FillWin6uA.RI_updW mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_updZ := (FillWin6uA.RI_updZ mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_transport := (FillWin6uA.RI_transport mem S sp p zp ds ra regs0 ROM HFW ROM_local HLFimg).
Local Abbreviation RI_lookahead := (FillWin6uA.RI_lookahead mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_ins_h := (FillWin6uA.RI_ins_h mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_insert := (FillWin6uA.RI_insert mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_high_water := (FillWin6uA.RI_high_water mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation zst_keep_S := (FillWin6uA.zst_keep_S mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_W := (FillWin6uA.zst_keep_W mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_PV := (FillWin6uA.zst_keep_PV mem S sp p zp ds ra regs0 ROM HFW PV2).
Local Abbreviation zst_keep_HD := (FillWin6uA.zst_keep_HD mem S sp p zp ds ra regs0 ROM HFW HD2).
Local Abbreviation zst_keep_Z := (FillWin6uA.zst_keep_Z mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_IN := (FillWin6uA.zst_keep_IN mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation CSTL_set_window := (FillWin6uA.CSTL_set_window ds).
Local Abbreviation RI_updPV := (FillWin6uA.RI_updPV mem S sp p zp ds ra regs0 ROM HFW HD2 ROM_local HLFimg).
Local Abbreviation RI_updHD := (FillWin6uA.RI_updHD mem S sp p zp ds ra regs0 ROM HFW PV2 ROM_local HLFimg).
Local Abbreviation CSTL_lookahead := (FillWin6uA.CSTL_lookahead ds).
Local Abbreviation CSTL_ins_h := (FillWin6uA.CSTL_ins_h ds).
Local Abbreviation CSTL_insert := (FillWin6uA.CSTL_insert ds).
Local Abbreviation CSTL_set_head := (FillWin6uA.CSTL_set_head ds).
Local Abbreviation CSTL_set_prev := (FillWin6uA.CSTL_set_prev ds).
Local Abbreviation LREGS_via := (FillWin6uA.LREGS_via S sp ds).

Local Ltac open_fw := open_fwpre HFW.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac open_lregs H :=
  let H' := fresh "HL'" in pose proof H as H';
  destruct H' as (P8 & P2 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25).
Local Ltac open_cstl HK :=
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  pose proof (f_equal (@arr_len Z) Kin) as KIL; cbn beta in KIL.
Local Ltac in_LF := unfold FillWin6uA.LF; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].
Local Ltac trim := clear MEMCPY MEMSET ADLER HROM.

Local Ltac sc_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *; zmod_bounds;
  first [ assumption
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | zcond_close
        | fam_bounds
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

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
  | |- _ => try sc_close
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
Local Ltac ob_fbq := fail.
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
Local Ltac run fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (LP ++ pinsx) in
  let vb := eval vm_compute in (LB ++ vbx) in
  let pv := constr:(S :: (sp - 96) :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs fwC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

Local Ltac run_open fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (LP ++ pinsx) in
  let vb := eval vm_compute in (LB ++ vbx) in
  let pv := constr:(S :: (sp - 96) :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs fwC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(* [comment removed for export] *)
Local Ltac cellZ HRI acc name :=
  pose proof (acc s6u_segs _ _ _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI))))))) as name.

Local Abbreviation ILREGS := (FillWin6uC.ILREGS p).
Local Abbreviation ILINV := (FillWin6uC.ILINV ds).
Local Abbreviation il_loop := (FillWin6uC.il_loop mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HUB HLFimg).
Local Abbreviation lc_small := (FillWin6uC.lc_small mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation lc_big := (FillWin6uC.lc_big mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation cond_run := (FillWin6uC.cond_run mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 HUB).
Local Abbreviation h_noslide := (FillWin6uA.h_noslide mem S sp p zp ds ra regs0 ROM HFW HD2 PV2).
Local Abbreviation slide_run := (FillWin6uA.slide_run mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local MEMCPY HUB HLFimg).
Local Abbreviation ns_run := (FillWin6uB.ns_run mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 HUB).
Local Abbreviation rb_run := (FillWin6uB.rb_run mem S sp p zp ds ra regs0 ROM HFW Hwrap HD2 PV2 ROM_local MEMCPY ADLER HUB HINP HLFimg).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma read_buf_bs : forall s off more,
  ds_block_start (fst (read_buf s (RB_window off) more)) = ds_block_start s
  /\ ds_strstart (fst (read_buf s (RB_window off) more)) = ds_strstart s.
Proof.
  intros s off more. unfold read_buf. destruct (_ =? 0); [split; reflexivity|].
  cbn [fst]. dsred. split; reflexivity.
Qed.

Lemma fill_window_insert_bs : forall n s str,
  ds_block_start (fill_window_insert n s str) = ds_block_start s
  /\ ds_strstart (fill_window_insert n s str) = ds_strstart s.
Proof.
  induction n as [|n IH]; intros s str; cbn [fill_window_insert]; [split; reflexivity|].
  destruct (negb _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|].
  destruct (IH (set_insert
       (set_head
          (set_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))
             (arr_set (ds_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                (Z.land str (ds_w_mask (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
                (arr_get (ds_head (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                   (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
          (arr_set
             (ds_head
                (set_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))
                   (arr_set (ds_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                      (Z.land str (ds_w_mask (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
                      (arr_get (ds_head (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                         (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))))
             (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))) (wrap16 str)))
       (ds_insert
          (set_head
             (set_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))
                (arr_set (ds_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                   (Z.land str (ds_w_mask (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
                   (arr_get (ds_head (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                      (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
             (arr_set
                (ds_head
                   (set_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))
                      (arr_set (ds_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                         (Z.land str (ds_w_mask (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
                         (arr_get (ds_head (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                            (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))))
                (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))) (wrap16 str))) - 1)) (str + 1)) as [E1 E2].
  rewrite E1, E2. dsred. split; reflexivity.
Qed.

Lemma fw_insert_bs : forall s,
  ds_block_start (fw_insert s) = ds_block_start s /\ ds_strstart (fw_insert s) = ds_strstart s.
Proof.
  intros s. unfold fw_insert. destruct (_ <=? _); [|split; reflexivity]. cbv zeta.
  match goal with |- context [fill_window_insert ?n ?s2 ?str] =>
    destruct (fill_window_insert_bs n s2 str) as [E1 E2]; rewrite E1, E2 end.
  dsred. split; reflexivity.
Qed.

(* zlib 1.4 (                 ): strstart and block_start of the slide, one rewrite per store. The 1.3.1 proof
   projected through the whole chain of stores with dsred inside fill_window_body_BSI; with 1.4's slid store on top
   of the chain that lemma's Qed ran into the cap (b100x: 1200 s; b101x: `Timeout!` at its Qed under a 120 s
   per-sentence limit). Here every projection step is a rewrite with a lemma over a variable state. *)
Lemma fw_slide_ss_bs : forall s w more,
  ds_strstart (fw_slide s w more) = ds_strstart s - w /\ ds_block_start (fw_slide s w more) = ds_block_start s - w.
Proof.
  intros s w more. rewrite fw_slide_eq. unfold fw_slide0. cbv zeta.
  assert (T : forall X H P v, ds_strstart (set_slid (set_prev (set_head X H) P) v) = ds_strstart X
                            /\ ds_block_start (set_slid (set_prev (set_head X H) P) v) = ds_block_start X)
    by (intros; split; reflexivity).
  assert (A : forall (c : bool) X v, ds_strstart (if c then set_insert X v else X) = ds_strstart X
                                   /\ ds_block_start (if c then set_insert X v else X) = ds_block_start X)
    by (intros [|] X v; split; reflexivity).
  match goal with |- context [set_slid (set_prev (set_head ?X ?H) ?P) 1] =>
    destruct (T X H P 1) as [T1 T2]; rewrite T1, T2; clear T1 T2 end.
  match goal with |- context [if ?c then set_insert ?X ?v else ?X] =>
    destruct (A c X v) as [A1 A2]; rewrite A1, A2; clear A1 A2 end.
  split; reflexivity.
Qed.

Lemma fill_window_body_BSI : forall s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> BSI s ->
  let '(s', _) := fill_window_body s ws in BSI s'.
Proof.
  intros s HW Hlook HB. open_fw. open_wf HW. rewrite fill_window_body_eq.
  unfold BSI in *. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  destruct (Z.leb_spec (ws + (ds_w_size s - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - set (s7 := fw_slide s ws (fw_more s)).
    assert (HB7 : ds_strstart s7 - 2 ^ 62 <= ds_block_start s7 < 2 ^ 62).
    { subst s7. destruct (fw_slide_ss_bs s ws (fw_more s)) as [T1 T2]. rewrite T1, T2. lia. }   (* zlib 1.4 *)
    destruct (cs_avail_in (ds_strm s7) =? 0); [exact HB7|].
    destruct (read_buf_bs s7 (ds_strstart s7 + ds_lookahead s7) (wrap32 (fw_more s + ws))) as [E1 E2].
    destruct (read_buf s7 (RB_window (ds_strstart s7 + ds_lookahead s7)) (wrap32 (fw_more s + ws))) as [s2 n].
    cbn [fst] in E1, E2.
    match goal with |- context [fw_insert ?sx] => destruct (fw_insert_bs sx) as [F1 F2]; rewrite F1, F2 end.
    dsred. rewrite E1, E2. exact HB7.
  - destruct (cs_avail_in (ds_strm s) =? 0); [exact HB|].
    destruct (read_buf_bs s (ds_strstart s + ds_lookahead s) (fw_more s)) as [E1 E2].
    destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (fw_more s)) as [s2 n].
    cbn [fst] in E1, E2.
    match goal with |- context [fw_insert ?sx] => destruct (fw_insert_bs sx) as [F1 F2]; rewrite F1, F2 end.
    dsred. rewrite E1, E2. exact HB.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition body_clob : list reg := [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 28; 29; 30; 31]%bv.

Lemma tail_run : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  getr regs 10 = zw strm -> getr regs 11 = zw (ds_strstart s) -> getr regs 9 = zw more ->
  0 <= more -> more = 2 * ws - ds_strstart s - ds_lookahead s -> cs_avail_in (ds_strm s) <> 0 ->
  let r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
  let s' := fw_insert (set_lookahead (fst r) (ds_lookahead (fst r) + snd r)) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x1c8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x348)) : word) m' s6u_rom)
    /\ RI m' s' /\ CSTL s' /\ LREGS R
    /\ getr R 10 = zw (ds_lookahead s')
    /\ (forall x : reg, reg_in x body_clob = false -> getr R x = getr regs x).
Proof.
  intros regs m s more HRI HW HK HL H10 H11 H9 Hm0 Hmore Hai r s'. open_fw. open_wf HW.
  destruct (rb_run regs m s more HRI HW HK HL H10 H11 H9 ltac:(lia) Hai)
    as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & A10 & A9 & Hfr1).
  destruct (read_buf_wf ws hs s (ds_strstart s + ds_lookahead s) more HW eq_refl Hm0 ltac:(lia))
    as (HW2 & HC2 & EL2 & ES2 & EI2 & ESH2 & EHM2 & EWM2 & EIH2 & Hn & Hpos & EA2).
  subst r. set (r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more) in *.
  destruct r as [s2 n]. cbn [fst snd] in *.
  subst s'. unfold fw_insert, MIN_MATCH. dsred. rewrite EL2, ES2, EI2 in *.
  destruct (Z.leb_spec 3 (ds_lookahead s + n + ds_insert s)) as [Big|Small].
  - destruct (lc_big R1 m1 s2 n HRI1 HW2 HK1 HL1 A10 ltac:(lia)
                ltac:(rewrite ES2, EL2; lia) ltac:(rewrite EL2, EI2; lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HL2 & HIL2 & Hfr2).
    rewrite EL2, ES2, EI2 in *.
    cbv zeta.
    set (str := ds_strstart s - ds_insert s) in *.
    set (s3 := set_ins_h (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
           (update_hash (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
              (arr_get (ds_window s2) str)
              (arr_get (ds_window s2) (str + 1)))) in *.
    assert (HIV : ILINV s3 str).
    { unfold FillWin6uC.ILINV. subst s3. dsred. rewrite ?ES2, ?EI2, ?ESH2, ?EHM2, ?EWM2.
      pose proof (update_hash_range (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
                    (arr_get (ds_window s2) str) (arr_get (ds_window s2) (str + 1)) ltac:(dsred; lia)) as Hh.
      revert Hh. dsred. intros Hh.
      repeat match goal with |- _ /\ _ => split end; try lia.
      - intros i Hi. apply (wf_wb _ _ _ HW2). exact Hi.
      - intros i Hi. apply (wf_pb _ _ _ HW2). exact Hi.
      - intros i Hi. apply (wf_hb _ _ _ HW2). exact Hi. }
    destruct (il_loop (Z.to_nat (ds_insert s)) R2 m2 s3 str ltac:(subst s3; dsred; lia) HRI2 HK2 HL2 HIL2 HIV
                ltac:(subst s3; dsred; lia))
      as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & B10 & Hfr3).
    replace (Z.to_nat (ds_insert s3)) with (Z.to_nat (ds_insert s)) in * by (subst s3; dsred; rewrite EI2; reflexivity).
    destruct (fill_window_insert_wf (Z.to_nat (ds_insert s)) ws hs s3 str ltac:(subst s3; dsred; lia)
                ltac:(subst s3; destruct HW2; constructor; dsred; try assumption; try lia;
                      pose proof (update_hash_range (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
                        (arr_get (ds_window s2) str) (arr_get (ds_window s2) (str + 1)) ltac:(dsred; lia)) as Hh;
                      revert Hh; dsred; intros Hh; lia)
                ltac:(lia) ltac:(subst s3; dsred; lia) ltac:(subst s3; dsred; lia))
      as (_ & _ & EL3 & _ & _).
    replace (Z.to_nat (ds_insert s3)) with (Z.to_nat (ds_insert s)) in EL3 by (subst s3; dsred; rewrite EI2; reflexivity).
    exists R3, m3.
    split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
    split; [exact HRI3|]. split; [exact HK3|]. split; [exact HL3|].
    split; [rewrite B10, EL3; subst s3; dsred; reflexivity|].
    intros x Hx.
    rewrite (Hfr3 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
  - destruct (lc_small R1 m1 s2 n HRI1 HW2 HK1 HL1 A10 ltac:(lia) ltac:(rewrite EL2, EI2; lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HL2 & B10 & Hfr2).
    rewrite EL2 in *.
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HRI2|]. split; [exact HK2|]. split; [exact HL2|].
    split; [rewrite B10; dsred; reflexivity|].
    intros x Hx.
    rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma body_run : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs -> BSI s ->
  getr regs 10 = zw (ds_lookahead s) -> ds_lookahead s < MIN_LOOKAHEAD ->
  let '(s', brk) := fill_window_body s ws in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x68)) : word) m s6u_rom)
                 (mkst R (if brk then ((waddr! (AddrU.f_fill_window + 0x364)) : word) else ((waddr! (AddrU.f_fill_window + 0x348)) : word)) m' s6u_rom)
    /\ RI m' s' /\ CSTL s' /\ LREGS R
    /\ (brk = false -> getr R 10 = zw (ds_lookahead s'))
    /\ (forall x : reg, reg_in x body_clob = false -> getr R x = getr regs x).
Proof.
  intros regs m s HRI HW HK HL HBS H10 Hlook. open_fw. open_wf HW. open_cstl HK.
  rewrite fill_window_body_eq.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  assert (Hmore : fw_more s = moreof s).
  { unfold fw_more, FillWin6uA.moreof. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
  rewrite Hmore. rewrite Vws.
  destruct (Z.leb_spec (ws + (ws - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - (* [comment removed for export] *)
    destruct (slide_run regs m s HRI HW HK HL HBS H10 ltac:(lia)) as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & A9 & A11 & Hfr1).
    cbv zeta in HRI1, HK1, A11.
    set (s7 := slide_hash (FillWin6uA.slide_fields ds (set_window s (arr_blit (ds_window s) 0 (ds_window s) ws
                 (ds_strstart s + ds_lookahead s - ws))))) in *.
    destruct (fw_slide_wf ws hs s (moreof s) HW ltac:(lia) ltac:(unfold FillWin6uA.moreof; lia)) as (HW7 & HC7 & HL7 & HS7).
    assert (E7 : fw_slide s ws (moreof s) = s7).
    { subst s7. unfold fw_slide, FillWin6uA.slide_fields. cbv zeta.
      replace (wrap32 (ws - moreof s)) with (ds_strstart s + ds_lookahead s - ws)
        by (unfold FillWin6uA.moreof; rewrite wrap32_id by lia; lia).
      reflexivity. }
    rewrite E7 in HW7, HC7, HL7, HS7 |- *.
    replace (wrap32 (moreof s + ws)) with (ws + moreof s) by (unfold FillWin6uA.moreof; rewrite wrap32_id by lia; lia).
    destruct HC7 as (KI7 & KW7 & _).
    destruct (ns_run R1 m1 s7 HRI1 HW7 HK1 HL1) as (R2 & Hms2 & HL2 & B10 & B12 & Hfr2).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s7)) 0) as [A0|A0].
    + exists R2, m1. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HL2|]. split; [intros; discriminate|].
      intros x Hx. rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
    + destruct (tail_run R2 m1 s7 (ws + moreof s) HRI1 HW7 HK1 HL2 B10
                  ltac:(rewrite (Hfr2 11%bv eq_refl); exact A11) ltac:(rewrite (Hfr2 9%bv eq_refl); exact A9)
                  ltac:(unfold FillWin6uA.moreof; lia) ltac:(rewrite HS7, HL7; unfold FillWin6uA.moreof; lia) A0)
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & C10 & Hfr3).
      destruct (read_buf s7 (RB_window (ds_strstart s7 + ds_lookahead s7)) (ws + moreof s)) as [s2 n].
      exists R3, m3. split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HL3|]. split; [intros _; exact C10|].
      intros x Hx. rewrite (Hfr3 x Hx).
      rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
  - (* [comment removed for export] *)
    destruct (h_noslide regs m s HRI HW HK HL H10 ltac:(lia)) as (R1 & Hms1 & HL1 & A9 & A11 & Hfr1).
    destruct (ns_run R1 m s HRI HW HK HL1) as (R2 & Hms2 & HL2 & B10 & B12 & Hfr2).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
    + exists R2, m. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI|]. split; [exact HK|]. split; [exact HL2|]. split; [intros; discriminate|].
      intros x Hx. rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
    + destruct (tail_run R2 m s (moreof s) HRI HW HK HL2 B10
                  ltac:(rewrite (Hfr2 11%bv eq_refl); exact A11) ltac:(rewrite (Hfr2 9%bv eq_refl); exact A9)
                  ltac:(unfold FillWin6uA.moreof; lia) ltac:(unfold FillWin6uA.moreof; lia) A0)
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & C10 & Hfr3).
      destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (moreof s)) as [s2 n].
      exists R3, m3. split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HL3|]. split; [intros _; exact C10|].
      intros x Hx. rewrite (Hfr3 x Hx).
      rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma loop_run : forall f regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs -> BSI s ->
  getr regs 10 = zw (ds_lookahead s) ->
  ds_lookahead s < MIN_LOOKAHEAD -> MIN_LOOKAHEAD - ds_lookahead s <= Z.of_nat f ->
  let s' := fill_window_loop f s ws in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x68)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x364)) : word) m' s6u_rom)
    /\ RI m' s' /\ CSTL s' /\ fw_wf ws hs s' /\ BSI s' /\ LREGS R
    /\ (forall x : reg, reg_in x body_clob = false -> getr R x = getr regs x).
Proof.
  induction f as [|f IH]; intros regs m s HRI HW HK HL HBS H10 Hlook Hfuel s'; subst s'.
  { exfalso. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *. change (Z.of_nat 0) with 0 in Hfuel. lia. }
  rewrite fill_window_loop_step.
  pose proof (body_run regs m s HRI HW HK HL HBS H10 Hlook) as HB.
  pose proof (fill_window_body_wf ws hs s HW Hlook) as HWB.
  pose proof (fill_window_body_BSI s HW Hlook HBS) as HBB.
  destruct (fill_window_body s ws) as [s1 brk].
  destruct HB as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & Hlk & Hfr1).
  destruct HWB as (HW1 & HC1 & Hprog).
  destruct brk.
  - exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact HBB|]. split; [exact HL1 | exact Hfr1].
  - pose proof (Hlk eq_refl) as A10. specialize (Hprog eq_refl).
    pose proof (wf_ai _ _ _ HW1) as Vai1. pose proof (wf_wsr _ _ _ HW1) as Lws. pose proof (wf_look _ _ _ HW) as Vlook.
    destruct (cond_run R1 m1 s1 HRI1 HK1 HL1 Vai1 ltac:(lia) A10) as (R2 & Hms2 & HL2 & B10 & Hfr2).
    destruct ((ds_lookahead s1 <? MIN_LOOKAHEAD) && negb (cs_avail_in (ds_strm s1) =? 0)) eqn:Ec.
    + apply andb_prop in Ec as [El _]. apply Z.ltb_lt in El.
      destruct (IH R2 m1 s1 HRI1 HW1 HK1 HL2 HBB B10 El ltac:(rewrite Nat2Z.inj_succ in Hfuel; lia))
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HW3 & HB3 & HL3 & Hfr3).
      exists R3, m3.
      split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HW3|]. split; [exact HB3|]. split; [exact HL3|].
      intros x Hx. rewrite (Hfr3 x Hx). rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      exact (Hfr1 x Hx).
    + exists R2, m1. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|]. split; [exact HBB|]. split; [exact HL2|].
      intros x Hx. rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity). exact (Hfr1 x Hx).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma wfill_run : forall regs m s off n (raw : Z),
  RI m s -> CSTL s -> (forall i, 0 <= i < 2 * ws -> 0 <= arr_get (ds_window s) i < 256) ->
  getr regs 1 = zw raw -> getr regs 10 = zw (W + off) -> getr regs 11 = zw 0 -> getr regs 12 = zw n ->
  0 <= raw < 2 ^ 64 -> raw mod 2 = 0 ->
  0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  let w' := arr_fill (ds_window s) off n 0 in
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) m s6u_rom) (mkst R (zw raw) m' s6u_rom)
    /\ RI m' (set_window s w') /\ CSTL (set_window s w')
    /\ (forall r : reg, reg_in r memset_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m s off n raw HRI HK Hwb H1 H10 H11 H12 Hraw Hraw2 Hoff Hn Hon w'. open_fw. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & _ & MW & _). destruct Hz as (_ & Hwin & _).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin.
  destruct (MEMSET m regs (W + off) 0 n (zw raw) ltac:(lia) Hn ltac:(lia) ltac:(lia)
              ltac:(eapply mapped_sub; [exact MW | lia | lia]) ltac:(apply ret_ok_zw; [lia | exact Hraw2])
              H1 H10 H11 H12)
    as (R & m' & Hms & A10 & Hfr & Hfill & Hsame & Hgr).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  assert (Hl' : arr_len w' = 2 * ws) by (subst w'; rewrite arr_len_fill; exact Kwl).
  split.
  { eapply (RI_updW m m' s w' off (off + n) HRI HK).
    - apply (same_outside_agree_out m m' (W + off) (W + off + n)); [exact Hsame|]. intros x Hx. cbn. lia.
    - exact Hgr.
    - lia. - lia. - lia.
    - exact Hl'.
    - pose proof (cells_filled0 s6u_segs m m' W (2 * ws) (arr_get (ds_window s)) off n Hwin Hfill Hsame
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w'.
      rewrite arr_get_fill. unfold arr_inb. rewrite Kwl.
      destruct (Z.leb_spec off i), (Z.ltb_spec i (off + n)), (Z.ltb_spec i (off + Z.max 0 n)), (Z.leb_spec 0 i), (Z.ltb_spec i (2 * ws));
        cbn [andb]; try reflexivity; lia. }
  split; [apply CSTL_set_window; [exact HK | exact Hl']|]. exact Hfr.
Qed.

Definition x_clob : list reg := [1; 5; 6; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

(* [comment removed for export] *)
Lemma xfin1 : forall regs m s init curr,
  RI m s -> CSTL s -> getr regs 2 = zw (sp - 96) -> getr regs 18 = zw (S + 5932) ->
  getr regs 8 = zw init -> getr regs 9 = zw curr ->
  0 <= init <= 258 -> 0 <= curr <= 65536 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x3b0)) : word) m s6u_rom)
              (mkst R ((waddr! (AddrU.f_fill_window + 0x408)) : word) (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (curr + init))) s6u_rom)
    /\ RI (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (curr + init))) (set_high_water s (curr + init))
    /\ getr R 2 = zw (sp - 96)
    /\ (forall r : reg, reg_in r [8]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s init curr HRI HK H2 H18 H8 H9 Hinit Hcurr. open_fw.
  pose proof HRI as (Hz & _ & _ & MS & _). unfold mapped, dsl_SIZE in MS. trim.
  symex s6u_segs fwC 10%nat NoDirs NoReads [(2, EVar 33); (18, EAdd (EVar 32) (ELit 5932)); (8, EVar 41); (9, EVar 42)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (41%nat, 259); (42%nat, 65537)] NoRegions
    [S; sp - 96; 0; 0; 0; 0; 0; 0; 0; init; curr] NoVals F0 F0' (mkst regs ((waddr! (AddrU.f_fill_window + 0x3b0)) : word) m s6u_rom) R HR Hfr Hms.
  all: try solve [intros; unfold F0; lia].
  all: try solve [rewrite H18; f_equal; lia].
  exists R. replace (curr + init) with (init + curr) by lia.
  split; [exact Hms|]. split; [apply RI_high_water; [exact HRI | exact HK]|].
  split; [rewrite (Hfr 2%bv eq_refl); exact H2|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
Lemma xfin2 : forall regs m s init,
  RI m s -> CSTL s -> 0 <= ds_high_water s < 2 ^ 63 ->
  getr regs 2 = zw (sp - 96) -> getr regs 18 = zw (S + 5932) -> getr regs 8 = zw init -> 0 <= init <= 258 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x3fc)) : word) m s6u_rom)
              (mkst R ((waddr! (AddrU.f_fill_window + 0x408)) : word) (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (ds_high_water s + init))) s6u_rom)
    /\ RI (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (ds_high_water s + init))) (set_high_water s (ds_high_water s + init))
    /\ getr R 2 = zw (sp - 96)
    /\ (forall r : reg, reg_in r [8; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s init HRI HK Hhw H2 H18 H8 Hinit. open_fw.
  pose proof HRI as (Hz & _ & _ & MS & _). unfold mapped, dsl_SIZE in MS. cellS Hz dsl_high_water C5944. trim.
  symex s6u_segs fwC 10%nat NoDirs [RVal (EVar 42)] [(2, EVar 33); (18, EAdd (EVar 32) (ELit 5932)); (8, EVar 41)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (41%nat, 259); (42%nat, 2 ^ 63)] NoRegions
    [S; sp - 96; 0; 0; 0; 0; 0; 0; 0; init; ds_high_water s] NoVals F0 F0' (mkst regs ((waddr! (AddrU.f_fill_window + 0x3fc)) : word) m s6u_rom) R HR Hfr Hms.
  all: try solve [intros; unfold F0; lia].
  all: try solve [rewrite H18; f_equal; lia].
  exists R. split; [exact Hms|]. split; [apply RI_high_water; [exact HRI | exact HK]|].
  split; [rewrite (Hfr 2%bv eq_refl); exact H2|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
Lemma xmem1 : forall regs m s init,
  RI m s -> fw_wf ws hs s -> CSTL s ->
  let curr := ds_strstart s + ds_lookahead s in
  getr regs 2 = zw (sp - 96) -> getr regs 18 = zw (S + 5932) -> getr regs 8 = zw init -> getr regs 9 = zw curr ->
  getr regs 1 = zw (addr! (AddrU.f_fill_window + 0x3b0)) -> getr regs 10 = zw (W + curr) -> getr regs 11 = zw 0 -> getr regs 12 = zw init ->
  0 <= init <= 258 -> curr + init <= 2 * ws ->
  let s' := set_high_water (set_window s (arr_fill (ds_window s) curr init 0)) (curr + init) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x408)) : word) m' s6u_rom)
    /\ RI m' s' /\ getr R 2 = zw (sp - 96)
    /\ (forall r : reg, reg_in r x_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m s init HRI HW HK curr H2 H18 H8 H9 H1 H10 H11 H12 Hinit Hci s'. open_fw. open_wf HW.
  destruct (wfill_run regs m s curr init (addr! (AddrU.f_fill_window + 0x3b0)) HRI HK (wf_wb _ _ _ HW) H1 H10 H11 H12
              ltac:(lia) ltac:(reflexivity) ltac:(subst curr; lia) ltac:(lia) ltac:(lia))
    as (R1 & m1 & Hms1 & HRI1 & HK1 & Hfr1).
  symex_pc_lit_in Hms1.
  destruct (xfin1 R1 m1 _ init curr HRI1 HK1
              ltac:(rewrite (Hfr1 2%bv eq_refl); exact H2) ltac:(rewrite (Hfr1 18%bv eq_refl); exact H18)
              ltac:(rewrite (Hfr1 8%bv eq_refl); exact H8) ltac:(rewrite (Hfr1 9%bv eq_refl); exact H9)
              Hinit ltac:(subst curr; lia))
    as (R2 & Hms2 & HRI2 & A2 & Hfr2).
  eexists R2, _. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HRI2|]. split; [exact A2|].
  intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

Lemma xmem2 : forall regs m s init,
  RI m s -> fw_wf ws hs s -> CSTL s ->
  getr regs 2 = zw (sp - 96) -> getr regs 18 = zw (S + 5932) -> getr regs 8 = zw init ->
  getr regs 1 = zw (addr! (AddrU.f_fill_window + 0x3fc)) -> getr regs 10 = zw (W + ds_high_water s) -> getr regs 11 = zw 0 -> getr regs 12 = zw init ->
  0 <= init <= 258 -> ds_high_water s + init <= 2 * ws ->
  let s' := set_high_water (set_window s (arr_fill (ds_window s) (ds_high_water s) init 0)) (ds_high_water s + init) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x408)) : word) m' s6u_rom)
    /\ RI m' s' /\ getr R 2 = zw (sp - 96)
    /\ (forall r : reg, reg_in r x_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m s init HRI HW HK H2 H18 H8 H1 H10 H11 H12 Hinit Hhi s'. open_fw. open_wf HW.
  destruct (wfill_run regs m s (ds_high_water s) init (addr! (AddrU.f_fill_window + 0x3fc)) HRI HK (wf_wb _ _ _ HW) H1 H10 H11 H12
              ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & m1 & Hms1 & HRI1 & HK1 & Hfr1).
  symex_pc_lit_in Hms1.
  destruct (xfin2 R1 m1 _ init HRI1 HK1 ltac:(dsred; lia)
              ltac:(rewrite (Hfr1 2%bv eq_refl); exact H2) ltac:(rewrite (Hfr1 18%bv eq_refl); exact H18)
              ltac:(rewrite (Hfr1 8%bv eq_refl); exact H8) Hinit)
    as (R2 & Hms2 & HRI2 & A2 & Hfr2).
  eexists R2, _. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HRI2|]. split; [exact A2|].
  intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

Local Ltac xrun dirs s :=
  run 40%nat dirs [RVal (EVar 41); RVal (EAdd (EVar 39) (EVar 39)); RVal (EVar 42); RVal (EVar 43); RVal (EVar 34)]
      NoPins [(41%nat, 2 ^ 64); (42%nat, 65537); (43%nat, 65537)]
      [ds_high_water s; ds_strstart s; ds_lookahead s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).

Lemma exit_run : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGS regs ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x364)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x408)) : word) m' s6u_rom)
    /\ RI m' (fill_window_high s) /\ getr R 2 = zw (sp - 96)
    /\ (forall r : reg, reg_in r x_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HW HK HL. open_fw. open_wf HW. open_lregs HL. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & MS & _).
  cellS Hz dsl_high_water C5944. cellS Hz dsl_window_size C104. rewrite Vwsz in C104.
  cellS Hz dsl_strstart C172. cellS Hz dsl_lookahead C180. cellS Hz dsl_window C96.
  unfold fill_window_high, WIN_INIT, MAX_MATCH. rewrite Vwsz.
  destruct (Z.ltb_spec (ds_high_water s) (2 * ws)) as [Hlt|Hge].
  2: { (* [comment removed for export] *)
    trim.
    run_open 10%nat [true] [RVal (EVar 41); RVal (EAdd (EVar 39) (EVar 39))] NoPins [(41%nat, 2 ^ 64)]
        [ds_high_water s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R, m. split; [exact Hms|]. split; [exact HRI|]. split; [rewrite (Hfr 2%bv eq_refl); exact P2|]. fr_weak Hfr. }
  cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [C1|C1].
  - (* [comment removed for export] *)
    destruct (Z.ltb_spec (2 * ws - (ds_strstart s + ds_lookahead s)) 258) as [I1|I1].
    + replace (if 258 <? 2 * ws - (ds_strstart s + ds_lookahead s) then 258 else 2 * ws - (ds_strstart s + ds_lookahead s))
        with (2 * ws - (ds_strstart s + ds_lookahead s))
        by (destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia).
      rewrite (wrap32_id (2 * ws - (ds_strstart s + ds_lookahead s))) by lia.
      clear MEMCPY ADLER HROM.
      lazymatch goal with |- context [mkst ?regs _ _ _] => xrun [false; false; false; false; false; true] s end.
      symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
      symex_reg HR (12%bv : reg) as A12. symex_reg HR (8%bv : reg) as A8. symex_reg HR (9%bv : reg) as A9.
      destruct (xmem1 R m s (2 * ws - (ds_strstart s + ds_lookahead s)) HRI HW HK
                  ltac:(rewrite (Hfr 2%bv eq_refl); exact P2) ltac:(rewrite (Hfr 18%bv eq_refl); exact P18)
                  ltac:(rewrite A8; f_equal; lia) ltac:(rewrite A9; f_equal; lia) A1
                  ltac:(rewrite A10; f_equal; lia) A11 ltac:(rewrite A12; f_equal; lia) ltac:(lia) ltac:(lia))
        as (R2 & m2 & Hms2 & HRI2 & B2 & Hfr2).
      exists R2, m2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
      split; [exact HRI2|]. split; [exact B2|].
      intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [|exact Hr]; reflexivity.
    + replace (if 258 <? 2 * ws - (ds_strstart s + ds_lookahead s) then 258 else 2 * ws - (ds_strstart s + ds_lookahead s))
        with 258 by (destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia).
      rewrite (wrap32_id 258) by lia.
      clear MEMCPY ADLER HROM.
      lazymatch goal with |- context [mkst ?regs _ _ _] => xrun [false; false; false; false; false; false] s end.
      symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
      symex_reg HR (12%bv : reg) as A12. symex_reg HR (8%bv : reg) as A8. symex_reg HR (9%bv : reg) as A9.
      destruct (xmem1 R m s 258 HRI HW HK
                  ltac:(rewrite (Hfr 2%bv eq_refl); exact P2) ltac:(rewrite (Hfr 18%bv eq_refl); exact P18)
                  A8 ltac:(rewrite A9; f_equal; lia) A1
                  ltac:(rewrite A10; f_equal; lia) A11 A12 ltac:(lia) ltac:(lia))
        as (R2 & m2 & Hms2 & HRI2 & B2 & Hfr2).
      exists R2, m2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
      split; [exact HRI2|]. split; [exact B2|].
      intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)) as [C2|C2].
    + (* [comment removed for export] *)
      destruct (Z.ltb_spec (ds_strstart s + ds_lookahead s + 258 - ds_high_water s) (2 * ws - ds_high_water s)) as [I1|I1].
      * replace (if 2 * ws - ds_high_water s <? ds_strstart s + ds_lookahead s + 258 - ds_high_water s
                 then 2 * ws - ds_high_water s else ds_strstart s + ds_lookahead s + 258 - ds_high_water s)
          with (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)
          by (destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia).
        rewrite (wrap32_id (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)) by lia.
        clear MEMCPY ADLER HROM.
        lazymatch goal with |- context [mkst ?regs _ _ _] => xrun [false; true; false; false; false; true] s end.
        symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
        symex_reg HR (12%bv : reg) as A12. symex_reg HR (8%bv : reg) as A8.
        destruct (xmem2 R m s (ds_strstart s + ds_lookahead s + 258 - ds_high_water s) HRI HW HK
                    ltac:(rewrite (Hfr 2%bv eq_refl); exact P2) ltac:(rewrite (Hfr 18%bv eq_refl); exact P18)
                    ltac:(rewrite A8; f_equal; lia) A1 ltac:(rewrite A10; f_equal; lia) A11
                    ltac:(rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia) ltac:(lia) ltac:(lia))
          as (R2 & m2 & Hms2 & HRI2 & B2 & Hfr2).
        exists R2, m2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
        split; [exact HRI2|]. split; [exact B2|].
        intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [|exact Hr]; reflexivity.
      * replace (if 2 * ws - ds_high_water s <? ds_strstart s + ds_lookahead s + 258 - ds_high_water s
                 then 2 * ws - ds_high_water s else ds_strstart s + ds_lookahead s + 258 - ds_high_water s)
          with (2 * ws - ds_high_water s)
          by (destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia).
        rewrite (wrap32_id (2 * ws - ds_high_water s)) by lia.
        clear MEMCPY ADLER HROM.
        lazymatch goal with |- context [mkst ?regs _ _ _] => xrun [false; true; false; false; false; false] s end.
        symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
        symex_reg HR (12%bv : reg) as A12. symex_reg HR (8%bv : reg) as A8.
        destruct (xmem2 R m s (2 * ws - ds_high_water s) HRI HW HK
                    ltac:(rewrite (Hfr 2%bv eq_refl); exact P2) ltac:(rewrite (Hfr 18%bv eq_refl); exact P18)
                    ltac:(rewrite A8; f_equal; lia) A1 ltac:(rewrite A10; f_equal; lia) A11
                    ltac:(rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia) ltac:(lia) ltac:(lia))
          as (R2 & m2 & Hms2 & HRI2 & B2 & Hfr2).
        exists R2, m2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
        split; [exact HRI2|]. split; [exact B2|].
        intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [|exact Hr]; reflexivity.
    + (* [comment removed for export] *)
      trim.
      lazymatch goal with |- context [mkst ?regs _ _ _] => xrun [false; true; true] s end.
      exists R, m. split; [exact Hms|]. split; [exact HRI|]. split; [rewrite (Hfr 2%bv eq_refl); exact P2|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition fwCE : cfg :=
  CFG [] [] [EVar 33%nat] [(addr! (AddrU.f_fill_window + 0x68))] [].

Definition restored : list reg := [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25]%bv.

(* 1.4 UBSan: the epilogue also restores s9 from 8(sp) and pops 96 bytes *)
Lemma epi_run : forall regs m s,
  RI m s -> getr regs 2 = zw (sp - 96) ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_fill_window + 0x408)) : word) m s6u_rom) (mkst R ra m s6u_rom)
    /\ getr R 2 = zw sp /\ getr R 1 = ra
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21 /\ getr R 22 = getr regs0 22 /\ getr R 23 = getr regs0 23
    /\ getr R 24 = getr regs0 24 /\ getr R 25 = getr regs0 25
    /\ (forall r : reg, reg_in r restored = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI H2. open_fw.
  pose proof HRI as (_ & HF & MF & _). unfold FillWin6uA.FRM in HF. unfold mapped in MF. trim.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 0 8 8%nat _ HF eq_refl eq_refl) as C8.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 1 16 8%nat _ HF eq_refl eq_refl) as C16.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 2 24 8%nat _ HF eq_refl eq_refl) as C24.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 3 32 8%nat _ HF eq_refl eq_refl) as C32.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 4 40 8%nat _ HF eq_refl eq_refl) as C40.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 5 48 8%nat _ HF eq_refl eq_refl) as C48.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 6 56 8%nat _ HF eq_refl eq_refl) as C56.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 7 64 8%nat _ HF eq_refl eq_refl) as C64.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 8 72 8%nat _ HF eq_refl eq_refl) as C72.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 9 80 8%nat _ HF eq_refl eq_refl) as C80.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 10 88 8%nat _ HF eq_refl eq_refl) as C88.
  cbn [nth FillWin6uA.fr_vals] in C8, C16, C24, C32, C40, C48, C56, C64, C72, C80, C88.
  clear HF HRI.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  pose proof (u64_range (getr regs0 20)) as U20. pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25.
  symex s6u_segs fwCE 20%nat NoDirs
    [RVal (EVar 33); RVal (EVar 34); RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38);
     RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)]
    [(2, EVar 32)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
     (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64)]
    NoRegions
    [sp - 96; bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
     bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22);
     bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25)]
    NoVals F0 F0' (mkst regs ((waddr! (AddrU.f_fill_window + 0x408)) : word) m s6u_rom) R HR Hfr Hms.
  exists R. split; [exact Hms|].
  symex_reg HR (2%bv : reg) as A2. symex_reg HR (8%bv : reg) as A8. symex_reg HR (9%bv : reg) as A9.
  symex_reg HR (18%bv : reg) as A18. symex_reg HR (19%bv : reg) as A19. symex_reg HR (20%bv : reg) as A20.
  symex_reg HR (21%bv : reg) as A21. symex_reg HR (22%bv : reg) as A22. symex_reg HR (23%bv : reg) as A23.
  symex_reg HR (24%bv : reg) as A24. symex_reg HR (25%bv : reg) as A25.
  split; [rewrite A2; f_equal; lia|].
  symex_reg HR (1%bv : reg) as A1. split; [exact A1|].
  split; [exact A8|]. split; [exact A9|]. split; [exact A18|]. split; [exact A19|]. split; [exact A20|].
  split; [exact A21|]. split; [exact A22|]. split; [exact A23|]. split; [exact A24|]. split; [exact A25|].
  fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac cell_tower :=
  first [ apply cell_write_same; lia
        | apply cell_write_other; [cell_tower | lia | lia | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia] ].

(* [comment removed for export] *)
Local Ltac cell_tower_at :=
  match goal with
  | |- cell _ ?m ?a ?w ?v =>
      match m with context [wbytes _ (zw ?b) _] => replace a with b by lia end
  end; cell_tower.

Definition pro_clob : list reg := [2; 8; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25]%bv.

Lemma pro_run :
  getr regs0 1 = ra -> getr regs0 2 = zw sp -> getr regs0 10 = zw S ->
  exists R m1, msteps s6u_segs (mkst regs0 ((waddr! AddrU.f_fill_window) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_fill_window + 0x68)) : word) m1 s6u_rom)
    /\ RI m1 ds /\ CSTL ds /\ LREGS R
    /\ getr R 10 = zw (ds_lookahead ds)
    /\ (forall r : reg, reg_in r pro_clob = false -> getr R r = getr regs0 r).
Proof.
  intros H1 H2 H10. open_fw. pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW. open_wf HW. open_ub HUB.
  pose proof (fp_zst _ _ _ _ _ _ _ _ _ _ _ HFW) as Hz.
  pose proof (fp_map _ _ _ _ _ _ _ _ _ _ _ HFW) as MF. unfold mapped in MF.
  cellS Hz dsl_w_size C80. cellS Hz dsl_lookahead C180.
  apart 0%nat 1%nat. apart 0%nat 2%nat. apart 0%nat 3%nat. apart 0%nat 4%nat. apart 0%nat 5%nat. apart 0%nat 6%nat.
  pose proof (u64_range ra) as U1.
  pose proof HROM as HROM0. trim.
  symex s6u_segs fwC 40%nat [false] [RVal (EVar 35); RVal (EVar 36)]
    [(1, EVar 33); (2, EVar 34); (10, EVar 32)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64); (35%nat, 32769); (36%nat, 65537)] NoRegions
    [S; bv_unsigned ra; sp; ws; ds_lookahead ds] NoVals (fam (ds_window ds) (ds_head ds) (ds_prev ds) (cs_input (ds_strm ds))) F0'
    (mkst regs0 ((waddr! AddrU.f_fill_window) : word) mem s6u_rom) R HR Hfr Hms.
  all: try solve [fam_bounds].
  all: try solve [rewrite H1; rewrite zw_u; reflexivity].
  eexists R, _. split; [exact Hms|].
  lazymatch type of Hms with msteps _ _ (mkst _ _ ?m1 _) =>
  assert (Hag : agree_out [(sp - 96, 96)] mem m1);
  [ repeat (apply agree_out_wbytes; [ | lia | rewrite length_Z_to_le_bytes; lia | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]);
    apply agree_out_refl
  | assert (Hgr : forall x, mem x <> None -> m1 x <> None)
      by (intros x Hx; repeat apply wbytes_grows; exact Hx) ]
  end.
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW'.
  pose proof (f_equal (@arr_len Z) (eq_refl (cs_input (ds_strm ds)))) as KIL.
  split.
  { unfold FillWin6uA.RI. destruct Hz as (Hsc & Hw & Hp & Hh & Hzs & Hin).
    split.
    { unfold zst. split; [|split; [|split; [|split; [|split]]]].
      - eapply (dsl_scalars_agree s6u_segs _ _ _ [(sp - 96, 96)]); [exact Hsc | exact Hag | | lia | unfold dsl_SIZE; lia].
        apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
      - unfold dsl_windowA in *. rewrite Vwl in Hw |- *.
        eapply (cells_agree_out s6u_segs [(sp - 96, 96)]); [exact Hag | | cbn; lia | lia | lia | exact Hw].
        apply disj_franges_cons; [lia | apply disj_franges_nil].
      - unfold dsl_prevA in *. rewrite Vpl in Hp |- *.
        eapply (cells_agree_out s6u_segs [(sp - 96, 96)]); [exact Hag | | cbn; lia | lia | lia | exact Hp].
        apply disj_franges_cons; [lia | apply disj_franges_nil].
      - unfold dsl_headA in *. rewrite Vhl in Hh |- *.
        eapply (cells_agree_out s6u_segs [(sp - 96, 96)]); [exact Hag | | cbn; lia | lia | lia | exact Hh].
        apply disj_franges_cons; [lia | apply disj_franges_nil].
      - eapply (zsl_scalars_agree s6u_segs [(sp - 96, 96)]); [exact Hzs | exact Hag | | lia | unfold zsl_SIZE; lia].
        apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
      - unfold zsl_input in *.
        eapply (cells_agree_out s6u_segs [(sp - 96, 96)]); [exact Hag | | cbn; lia | lia | lia | exact Hin].
        apply disj_franges_cons; [lia | apply disj_franges_nil]. }
    split.
    { unfold FillWin6uA.FRM, FillWin6uA.fr_layout, FillWin6uA.fr_vals. cbn [fields].
      clear - Lsp; repeat match goal with |- _ /\ _ => split end; try exact I; cell_tower_at. }
    split; [intros x Hx; repeat apply wbytes_grows; apply MF; lia|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapW _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapP _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapH _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapZ _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split.
    { eapply agree_out_weaken; [exact Hag|]. intros x Hx. cbn in Hx. unfold FillWin6uA.LF. cbn [in_franges]. clear - Hx; lia. }
    split; [exact Hgr|].
    apply (proj1 ROM_local mem _ HROM0). intros x Hx. apply Hag. intros HG. cbn in HG.
    apply (HLFimg (bv_unsigned x)); [|exact Hx]. unfold FillWin6uA.LF. cbn [in_franges]. clear - HG; lia. }
  split; [unfold FillWin6uA.CSTL; repeat split; assumption|].
  symex_reg HR (8%bv : reg) as A8. symex_reg HR (2%bv : reg) as A2. symex_reg HR (18%bv : reg) as A18.
  symex_reg HR (19%bv : reg) as A19. symex_reg HR (20%bv : reg) as A20. symex_reg HR (21%bv : reg) as A21.
  symex_reg HR (22%bv : reg) as A22. symex_reg HR (23%bv : reg) as A23. symex_reg HR (24%bv : reg) as A24.
  symex_reg HR (25%bv : reg) as A25. symex_reg HR (10%bv : reg) as A10.
  split.
  { unfold FillWin6uA.LREGS. split; [exact A8|]. split; [rewrite A2; f_equal; lia|]. split; [rewrite A18; f_equal; lia|].
    split; [rewrite A19; rewrite ?Z.mod_small by lia; f_equal; lia|]. split; [exact A20|].
    split; [exact A21|]. split; [exact A22|]. split; [exact A23|].
    split; [rewrite A24; rewrite ?Z.mod_small by lia; f_equal; lia|]. exact A25. }
  split; [rewrite A10; rewrite ?szwrap32_small by lia; reflexivity|]. fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma fill_window_high_wf : forall s, fw_wf ws hs s -> fw_wf ws hs (fill_window_high s).
Proof.
  intros s HW. pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
  pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_hw _ _ _ HW) as Vhw.
  unfold fill_window_high, WIN_INIT, MAX_MATCH. rewrite Vwsz. pose proof HW as HW'.
  destruct (Z.ltb_spec (ds_high_water s) (2 * ws)); [|exact HW]. cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)).
  - destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia.
    + intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)); [|exact HW].
    destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia.
    + intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
Qed.

Lemma fill_window_high_bs : forall s,
  ds_block_start (fill_window_high s) = ds_block_start s /\ ds_strstart (fill_window_high s) = ds_strstart s.
Proof.
  intros s. unfold fill_window_high. destruct (_ <? _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|]. destruct (_ <? _); [dsred; split; reflexivity|]. split; reflexivity.
Qed.

Lemma reg_in_true_In : forall (r : reg) l, reg_in r l = true -> In r l.
Proof.
  intros r l. induction l as [|x l IH]; cbn [reg_in]; [discriminate|].
  intros H. apply Bool.orb_true_iff in H as [H|H].
  - left. symmetry. apply bv_eq. unfold bv_eqb in H. apply Z.eqb_eq in H. exact H.
  - right. apply IH. exact H.
Qed.

Lemma reg_in_app_false : forall (r : reg) l1 l2, reg_in r l1 = false -> reg_in r l2 = false -> reg_in r (l1 ++ l2) = false.
Proof.
  intros r l1 l2 H1 H2. induction l1 as [|x l IH]; cbn [reg_in app] in *; [exact H2|].
  apply Bool.orb_false_iff in H1 as [Hx Hl]. rewrite Hx, (IH Hl). reflexivity.
Qed.

(* [comment removed for export] *)
Theorem fill_window_correct :
  getr regs0 1 = ra -> getr regs0 2 = zw sp -> getr regs0 10 = zw S -> BSI ds ->
  exists R m', msteps s6u_segs (mkst regs0 ((waddr! AddrU.f_fill_window) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs0 r)
    /\ zstR m' S p zp (fill_window ds)
    /\ fw_wf ws hs (fill_window ds) /\ CSTL (fill_window ds) /\ BSI (fill_window ds)
    /\ agree_out LF mem m' /\ (forall x, mem x <> None -> m' x <> None) /\ ROM m'.
Proof.
  intros H1 H2 H10 HBS. pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW. pose proof (fp_look _ _ _ _ _ _ _ _ _ _ _ HFW) as Hlook.
  pose proof (wf_look _ _ _ HW) as Vlook.
  destruct (pro_run H1 H2 H10) as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & A10 & Hfr1).
  destruct (loop_run 263%nat R1 m1 ds HRI1 HW HK1 HL1 HBS A10 Hlook
              ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; change (Z.of_nat 263) with 263; lia))
    as (R2 & m2 & Hms2 & HRI2 & HK2 & HW2 & HB2 & HL2 & Hfr2).
  destruct (exit_run R2 m2 _ HRI2 HW2 HK2 HL2) as (R3 & m3 & Hms3 & HRI3 & B2 & Hfr3).
  destruct (epi_run R3 m3 _ HRI3 B2)
    as (R4 & Hms4 & C2 & C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & Hfr4).
  exists R4, m3.
  split.
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3 | exact Hms4]. }
  split; [exact C2|].
  split.
  { intros r Hr.
    destruct (reg_in r restored) eqn:E.
    - apply reg_in_true_In in E. cbn [In] in E.
      destruct E as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]];
        first [ rewrite C1; symmetry; exact H1 | rewrite C2; symmetry; exact H2 | assumption ].
    - pose proof (reg_in_app_false r c_clob restored Hr E) as Hbig.
      rewrite (Hfr4 r E).
      rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hbig]; reflexivity).
      rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hbig]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hbig]; reflexivity. }
  destruct HRI3 as (Hz3 & _ & _ & _ & _ & _ & _ & _ & Hag3 & Hgr3 & Hrom3).
  unfold fill_window. cbv zeta.
  split; [exact Hz3|].
  split; [apply fill_window_high_wf; exact HW2|].
  split.
  { revert HK2. unfold FillWin6uA.CSTL, fill_window_high. cbv zeta.
    destruct (_ <? _); [|tauto]. destruct (_ <? _); [dsred; rewrite arr_len_fill; tauto|].
    destruct (_ <? _); [dsred; rewrite arr_len_fill; tauto | tauto]. }
  split.
  { unfold BSI in *. destruct (fill_window_high_bs (fill_window_loop 263 ds ws)) as [E1 E2]. rewrite E1, E2. exact HB2. }
  split; [exact Hag3|]. split; [exact Hgr3 | exact Hrom3].
Qed.

End Walk.
End FXG.
