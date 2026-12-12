                                                  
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import BuildTree6u_1 BuildTree6u_2 BuildTree6u_3 BuildTree6u_pq BuildTree6u_pq2 BuildTree6u_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import L1SymSplitE1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6u_5 () := KReplay.lz_vm "##leI47Corelib4Init9Datatypes3nat00C!sE15Logic8eq_ind_rI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!tq<4bool00C56Stdlib6ZArith6BinInt1Z3lebK!sc+7Numbers7BinNums1Z02!sD=8positive!sKI3C!v%x;ds_heap_lenC=!t0Z4D17b3D6U=BuildTree6u_53FXG4Walk6PhaseE9l1_bt_s13!t8~!t812!t8~!t810!t8~!t8$8!t8&9!t7~!t708!t7~!t705!t7~!t704!t7~!t703!t7~!t702!t7~!t701!#4,k>!t>+Model6bt_upd!t,l5T!s<$heap_get!#64x8SMALLEST!u,r@build_tree_loop4!#9p<addI!#<%62eq!#:O>subC>!yI~seE4Trip4trip!v<l6ZIface7arr_setI!#<a>0!wZr:pqdownheap!ycy<set!#<r+!vQw!{n|7!#>|%!#@&~ap_max!~~xs!v6{!xA,!u1o!xA&6wrap16!u0y4Freq!u$s5wrap8!x1r9depth!{B$!#;J~seE4dmax!#6Q;>pow_pos_nonneg!#IBF1!ss<2lt!#Jn?!s`?e!#8D<pow!#8{74True!#8}=:pow!uN&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!s{;6moduloK!#N3;list01I!t?5:ZM!s1';!s{%!x\$!#O#>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op201K!uqA1!vX<8B!uJ&C!yI@CZ!sT$Checker_soundK!#Ay:!t\>bool!t\8!t:-=!t:0C!yw<4find!#XQ76!#XQ$!#HEz;b!#?Zu!t22C!#Ap+!t:~!t:%!uF+!#=jn!t22<bt_!#9k+!#B/xset_L!vE}:bt_!t1s!#<}/!wE~!wE,!t3~7bt_!#A9o!#PF0se!t,r!{m6!t2~!t2+!#FZs!t22?!u>&!t6~!t6$!uB+!~0_!#Du847pq_flat!vB~!vB,len!#:P;3nat0!#[p~haseE=l1_bt4_unfold".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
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
            | nf; vfix; symex_read_auto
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


Definition stC5 : cfg :=
  CFG FB [] [EVar 1%nat] [(addr! (AddrU.f_build_tree + 0x208)); AddrU.f_pqdownheap; (addr! (AddrU.f_build_tree + 0x394))]
      [AV (EAdd (EVar 32) (EShl (EVar 37) 2)) 3008 4 2 (EVar 37);
       AV (EAdd (EVar 32) (EShl (EVar 38) 2)) 3008 4 2 (EVar 38);
       AV (EAdd (EVar 33) (EShl (EVar 39) 2)) 0 2 0 (EVar 39);
       AV (EAdd (EVar 33) (EShl (EVar 40) 2)) 0 2 0 (EVar 40);
       AV (EAdd (EVar 33) (EShl (EApp1 2 (ELit 1)) 2)) 0 2 0 (EApp1 2 (ELit 1));
       AV (EAdd (EVar 32) (EVar 39)) 5308 1 3 (EVar 39);
       AV (EAdd (EVar 32) (EVar 40)) 5308 1 3 (EVar 40);
       AV (EAdd (EVar 32) (EApp1 2 (ELit 1))) 5308 1 3 (EApp1 2 (ELit 1));
       AV (EAdd (EVar 32) (EVar 36)) 5308 1 3 (EVar 36)].
Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with stC5 VB4 fuel dirs rds pins pv FC DL HP DP BC.

Local Ltac run_open fuel dirs rds pins pv FC DL HP DP BC := run_with_open stC5 VB4 fuel dirs rds pins pv FC DL HP DP BC.
(* [comment removed for export] *)
Lemma wrap16_sx_add : forall a b, wrap16 (szwrap 16 a + szwrap 16 b) = wrap16 (a + b).
Proof.
  intros a b. rewrite !wrap16_mod.
  rewrite Z.add_mod, !szwrap_eqm, <- Z.add_mod by lia. reflexivity.
Qed.

Section PhaseE.
Variables (BC : arr) (OL SL MC : Z).
Local Abbreviation W6 FC DL HP HL HM DP := (U FC DL HP HL HM DP BC OL SL MC).
Hypothesis Hmc : 0 <= MC < 600.

Local Abbreviation EB := (BuildTree6u_4.EB S sp t).
Local Abbreviation EREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_4.EREGS S sp t).
Local Abbreviation X2REGS := (BuildTree6u_4.X2REGS S sp t).
Local Abbreviation FREGS := (BuildTree6u_4.FREGS S sp t).
Local Abbreviation RNG := (BuildTree6u_4.RNG t).
Local Abbreviation PQ4 := (BuildTree6u_4.PQ4 t).
Local Abbreviation EI := (BuildTree6u_4.EI F mem0 S p PBL ds sp t BC OL SL MC).
Local Abbreviation LOC2 := (BuildTree6u_4.LOC2 S sp t MC).
Local Abbreviation LOC2_keep := (BuildTree6u_4.LOC2_keep F mem0 mem S p PBL ds ra sp t HH MC).
Local Abbreviation e_remove := (BuildTree6u_4.e_remove F mem0 mem S p PBL ds ra sp t HH BC OL SL MC).
Local Abbreviation pq_flat := (BuildTree6u_4.pq_flat ds t BC OL SL MC).

(* [comment removed for export] *)
Definition Q3REGS (R : bvmap 5 word) (node : Z) : Prop :=
  EB R /\ getr R 8 = zw (T + node * 4) /\ getr R 21 = zw (T + node * 4) /\ getr R 20 = zw node /\ getr R 26 = zw (node + 1)
  /\ getr R 10 = zw S /\ getr R 11 = zw T /\ getr R 12 = zw 1 /\ getr R 1 = zw (addr! (AddrU.f_build_tree + 0x37c)).
(* [comment removed for export] *)
Definition L3REGS (R : bvmap 5 word) (node : Z) : Prop :=
  EB R /\ getr R 8 = zw (T + node * 4) /\ getr R 21 = zw (T + node * 4) /\ getr R 20 = zw node /\ getr R 26 = zw (node + 1).

Definition X2P : list (Z * expr) :=
  EBP ++ [(8, EAdd (EVar 33) (EShl (EVar 36) 2)); (21, EAdd (EVar 33) (EShl (EVar 36) 2)); (20, EVar 36); (26, EVar 36); (23, EVar 39)].
Definition L3P : list (Z * expr) :=
  EBP ++ [(8, EAdd (EVar 33) (EShl (EVar 36) 2)); (21, EAdd (EVar 33) (EShl (EVar 36) 2)); (20, EVar 36); (26, EAdd (EVar 36) (ELit 1))].

Local Ltac eregs HR Hfr := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_4.EREGS, Q3REGS, L3REGS, BuildTree6u_4.FREGS, BuildTree6u_4.EB; repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
Local Ltac nodef FC DP x PF PD :=
  assert (PF : pb FC x = arr_get FC x)
    by (apply (pb_get FC); [intros q Hq; match goal with Hr : RNG FC DP |- _ => apply (proj1 Hr); rewrite <- (proj1 (proj2 (proj2 Hr))); exact Hq end
                         | match goal with Hr : RNG FC DP |- _ => rewrite (proj1 (proj2 (proj2 Hr))); lia end]);
  assert (PD : wb DP x = arr_get DP x)
    by (apply (wb_get DP); [intros q Hq; match goal with Hr : RNG FC DP |- _ => apply (proj1 (proj2 Hr)); rewrite <- (proj2 (proj2 (proj2 Hr))); exact Hq end
                         | match goal with Hr : RNG FC DP |- _ => rewrite (proj2 (proj2 (proj2 Hr))); lia end]).

Definition dmax (DP : arr) (n m : Z) : Z := if arr_get DP m <=? arr_get DP n then arr_get DP n else arr_get DP m.

(* [comment removed for export] *)
Local Ltac e2_fin :=
  first
    [ (* [comment removed for export] *) nf; vfix; rewrite wrap16_sx_add; f_equal; f_equal; lia
    | (* [comment removed for export] *) nf; vfix; f_equal; f_equal;
      repeat match goal with |- context [if ?a <=? ?b then _ else _] => destruct (Z.leb_spec a b) end; lia
    | (* [comment removed for export] *)
      lazymatch goal with
      | |- BuildTree6u_4.PQ4 _ _ _ /\ _ =>
          split; [|split; [|rewrite !arr_len_set; assumption]];
          [ split; [|rewrite !arr_len_set; assumption];
            intros i Hi; rewrite !arr_get_set; unfold arr_inb; rewrite !arr_len_set;
            match goal with L : arr_len ?h = 573 |- context [arr_len ?h] => rewrite L end;
            repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end;
            rewrite ?Bool.andb_true_iff, ?Bool.andb_false_iff, ?Z.eqb_eq, ?Z.eqb_neq, ?Z.leb_le, ?Z.ltb_lt in *;
            try lia;
            match goal with Hp : forall q, 1 <= q <= _ -> 0 <= arr_get ?h q < tsize t |- 0 <= arr_get ?h _ < _ => apply Hp; lia end
          | match goal with Hr : BuildTree6u_4.RNG _ ?FC ?DP |- _ =>
              destruct Hr as (RFC' & RDP' & LFC' & LDP');
              split; [|split; [|split; [rewrite arr_len_set; exact LFC' | rewrite arr_len_set; exact LDP']]];
              [ intros i Hi; rewrite arr_get_set; destruct (_ =? i); destruct (arr_inb FC _); cbn [andb];
                [apply wrap16_range' | apply RFC'; exact Hi..]
              | intros i Hi; rewrite arr_get_set; destruct (_ =? i); destruct (arr_inb DP _); cbn [andb];
                [rewrite wrap8_mod'; apply Z.mod_pos_bound; lia | apply RDP'; exact Hi..] ] end ]
      end ].
(*      (      , G02 for              ): e2_fin's third alternative (the PQ4 /\ RNG goal, 2.2 s u as one sentence) in pieces,
   word for word: e2_pqA = its split; e2_rng = its RNG branch; e2_pq1 = its PQ4 branch up to the case split; e2_pq2 = the rest
   of the PQ4 branch on each case. *)
Local Ltac e2_pqA :=
  lazymatch goal with
  | |- BuildTree6u_4.PQ4 _ _ _ /\ _ => split; [|split; [|rewrite !arr_len_set; assumption]]
  end.
Local Ltac e2_pq1 :=
  split; [|rewrite !arr_len_set; assumption];
  intros i Hi; rewrite !arr_get_set; unfold arr_inb; rewrite !arr_len_set;
  match goal with L : arr_len ?h = 573 |- context [arr_len ?h] => rewrite L end;
  repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end.
Local Ltac e2_pq2 :=
  rewrite ?Bool.andb_true_iff, ?Bool.andb_false_iff, ?Z.eqb_eq, ?Z.eqb_neq, ?Z.leb_le, ?Z.ltb_lt in *;
  try lia;
  match goal with Hp : forall q, 1 <= q <= _ -> 0 <= arr_get ?h q < tsize t |- 0 <= arr_get ?h _ < _ => apply Hp; lia end.
Local Ltac e2_rng :=
  match goal with Hr : BuildTree6u_4.RNG _ ?FC ?DP |- _ =>
    destruct Hr as (RFC' & RDP' & LFC' & LDP');
    split; [|split; [|split; [rewrite arr_len_set; exact LFC' | rewrite arr_len_set; exact LDP']]];
    [ intros i Hi; rewrite arr_get_set; destruct (_ =? i); destruct (arr_inb FC _); cbn [andb];
      [apply wrap16_range' | apply RFC'; exact Hi..]
    | intros i Hi; rewrite arr_get_set; destruct (_ =? i); destruct (arr_inb DP _); cbn [andb];
      [rewrite wrap8_mod'; apply Z.mod_pos_bound; lia | apply RDP'; exact Hi..] ] end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma e2_blk : forall regs m1 m FC DL HP HLc HM DP node n,
  EI m1 m FC DL HP HLc HM DP -> LOC2 m1 -> 1 <= HLc <= 571 -> 0 <= node < tsize t -> 3 <= HM <= 573 ->
  0 <= n < tsize t ->
  X2REGS regs node n ->
  let m_ := arr_get HP 1 in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x244)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_pqdownheap) : word) m' s6u_rom)
    /\ EI m1 m' (arr_set FC node (wrap16 (arr_get FC n + arr_get FC m_)))
                (arr_set (arr_set DL m_ (wrap16 node)) n (wrap16 node))
                (arr_set (arr_set (arr_set HP (HM - 1) n) (HM - 2) m_) 1 node) HLc (HM - 2)
                (arr_set DP node (wrap8 (dmax DP n m_ + 1)))
    /\ Q3REGS R node
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  clear Hmc. intros regs m1 m FC DL HP HLc HM DP node n (HC & HPQ & HRN & LDL) HLOC Hhl Hnode Hhm Hn HE.
  pose proof HC as (_ & _ & HAG0 & _). pose proof (LOC2_keep m1 m HAG0 HLOC) as ((C16 & C56 & C40 & C32 & C24 & C48) & C64 & C8). clear HAG0.
  open_ciT HC. destruct HE as ((P9 & P18 & P19 & P22 & P24 & P25 & P27 & P2) & P8 & P21 & P20 & P26 & P23).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof HPQ as [HPQ1 LHP]. pose proof HRN as (RFC & RDP & LFC & LDP).
  assert (R1 : 0 <= arr_get HP 1 < tsize t) by (apply HPQ1; lia).
  assert (V1 : hv HP 1 = arr_get HP 1) by (apply hv_get; lia).
  nodef FC DP n PFn PDn. nodef FC DP (arr_get HP 1) PFm PDm.
  assert (C4' : cell s6u_segs m (S + 5304) 4 (HM - 2 + 2)) by (replace (HM - 2 + 2) with HM by lia; exact Chm).
  cbv zeta. unfold dmax.
  destruct (Z.ltb_spec (arr_get DP (arr_get HP 1)) (arr_get DP n)) as [Cd|Cd].
  - run_open 80%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false]
        [RVal (EAdd (EVar 38) (ELit 2)); RVal (EApp1 2 (ELit 1)); RVal (EVar 44); RVal (EVar 35); RVal (EVar 32)] X2P
        [S; T; SP; E; node; HLc; HM - 2; n; 0; S + 2976; 0; 0; NHP; NDP; NT; 0; STP t; dsc_off t; 0; 0] FC DL HP DP BC. 5: l1sx_cut_sok. 17-22: (l1sx_go; ob_tail). 11-16: (l1sx_go; ob_tail). 5-10: (l1sx_go; ob_tail). 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: l1sx_cut_sc. 37-48: (l1sx_go; ob_tail). 25-36: (l1sx_go; ob_tail). 13-24: (l1sx_go; ob_tail). 1-12: (l1sx_go; ob_tail).
    all: dbg_left.
    nf_in Hms. rewrite !V1 in Hms.
    lazymatch type of Hms with
    | msteps _ _ (mkst ?R _ ?M _) =>
        exists R, M; split; [exact Hms|]; clear Hms;
        split; [ split; [ci_tower HB HRC HAG MS MP MF HFf M
                            [KHm; KHeap (HM - 1); KHm; KHeap (HM - 2); KFc node; KDepth node; KDl (arr_get HP 1); KDl n; KHeap 1] | ]
               | split; [eregs HR Hfr | fr_weak Hfr] ]
    end.
    3: e2_pqA. 4: e2_rng. 2: e2_fin. 1: e2_fin. 1: e2_pq1. 3-4: e2_pq2. 1-2: e2_pq2.
  - run_open 80%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]
        [RVal (EAdd (EVar 38) (ELit 2)); RVal (EApp1 2 (ELit 1)); RVal (EVar 44); RVal (EVar 35); RVal (EVar 32)] X2P
        [S; T; SP; E; node; HLc; HM - 2; n; 0; S + 2976; 0; 0; NHP; NDP; NT; 0; STP t; dsc_off t; 0; 0] FC DL HP DP BC. 5: l1sx_cut_sok. 17-22: (l1sx_go; ob_tail). 11-16: (l1sx_go; ob_tail). 5-10: (l1sx_go; ob_tail). 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: l1sx_cut_sc. 37-48: (l1sx_go; ob_tail). 25-36: (l1sx_go; ob_tail). 13-24: (l1sx_go; ob_tail). 1-12: (l1sx_go; ob_tail).
    all: dbg_left.
    nf_in Hms. rewrite !V1 in Hms.
    lazymatch type of Hms with
    | msteps _ _ (mkst ?R _ ?M _) =>
        exists R, M; split; [exact Hms|]; clear Hms;
        split; [ split; [ci_tower HB HRC HAG MS MP MF HFf M
                            [KHm; KHeap (HM - 1); KHm; KHeap (HM - 2); KFc node; KDepth node; KDl (arr_get HP 1); KDl n; KHeap 1] | ]
               | split; [eregs HR Hfr | fr_weak Hfr] ]
    end.
    3: e2_pqA. 4: e2_rng. 2: e2_fin. 1: e2_fin. 1: e2_pq1. 3-4: e2_pq2. 1-2: e2_pq2.
Qed.

Goal True. idtac "e2_blk OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma x3_blk : forall regs m1 m FC DL HP HLc HM DP node,
  EI m1 m FC DL HP HLc HM DP -> 1 <= HLc <= 571 -> 0 <= node < tsize t ->
  Q3REGS regs node ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_pqdownheap) : word) m s6u_rom)
           (mkst R (if 1 <? HLc then ((waddr! (AddrU.f_build_tree + 0x208)) : word) else ((waddr! (AddrU.f_build_tree + 0x394)) : word)) m' s6u_rom)
    /\ EI m1 m' FC DL (ds_heap (pqdownheap (W6 FC DL HP HLc HM DP) t 1)) HLc HM DP
    /\ (if 1 <? HLc then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_5.FXG.Walk.PhaseE.EREGS R HLc (node + 1) else FREGS R)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  clear Hmc. intros regs m1 m FC DL HP HLc HM DP node (HC & [HPQ1 LHP] & HRN & LDL) Hhl Hnode HQ.
  pose proof HRN as (RFC & RDP & LFC & LDP).
  destruct HQ as (HB1 & P8 & P21 & P20 & P26 & P10 & P11 & P12 & P1).
  pose proof HB1 as (Q9 & Q18 & Q19 & Q22 & Q24 & Q25 & Q27 & Q2).
  assert (Hrq : ret_ok (zw (addr! (AddrU.f_build_tree + 0x37c)))) by (apply ret_ok_lit; [lia | reflexivity]).
  destruct (BuildTree6u_pq2.pq_run _ _ _ _ _ _ _ _ _ _ HH FC DL HLc HM DP BC OL SL MC RFC RDP ltac:(lia) LFC LDP
              regs m1 m HP 1 (zw (addr! (AddrU.f_build_tree + 0x37c))) (conj HC (conj HPQ1 LHP)) ltac:(lia) P10 P11 P12 Q2 P1 Hrq)
    as (R1 & ma & Hms1 & (HC1 & HPQ2 & LHP2) & W2 & Hfr1).
  symex_pc_lit_in Hms1.
  assert (HL1 : L3REGS R1 node).
  { unfold L3REGS, BuildTree6u_4.EB. rewrite !Hfr1 by reflexivity. repeat split; assumption. }
  clear HB1 P8 P21 P20 P26 P10 P11 P12 P1 Q9 Q18 Q19 Q22 Q24 Q25 Q27 Q2.
  enough (HX : exists R m', msteps s6u_segs (mkst R1 ((waddr! (AddrU.f_build_tree + 0x37c)) : word) ma s6u_rom)
                                 (mkst R (if 1 <? HLc then ((waddr! (AddrU.f_build_tree + 0x208)) : word) else ((waddr! (AddrU.f_build_tree + 0x394)) : word)) m' s6u_rom)
            /\ EI m1 m' FC DL (ds_heap (pqdownheap (W6 FC DL HP HLc HM DP) t 1)) HLc HM DP
            /\ (if 1 <? HLc then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_5.FXG.Walk.PhaseE.EREGS R HLc (node + 1) else FREGS R)
            /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr R1 r)).
  { destruct HX as (R2 & mb & Hms2 & HE2 & HR2 & Hfr2). exists R2, mb.
    split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HE2|]. split; [exact HR2|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity. }
  destruct HL1 as ((P9 & P18 & P19 & P22 & P24 & P25 & P27 & P2) & P8 & P21 & P20 & P26).
  open_ciT HC1.
  destruct (Z.ltb_spec 1 HLc) as [C|C].
  - run_open 20%nat [true] [RVal (EVar 37)] L3P
        [S; T; SP; E; node; HLc; 0; 0; 0; S + 2976; 0; 0; NHP; NDP; NT; 0; STP t; dsc_off t; 0; 0] FC DL HP DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: dbg_left.
    exists R, ma. split; [exact Hms|].
    split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | split; [split; [exact HPQ2 | exact LHP2] | split; [exact HRN | exact LDL]]]|].
    split; [eregs HR Hfr | fr_weak Hfr].
  - run_open 20%nat [false] [RVal (EVar 37)] L3P
        [S; T; SP; E; node; HLc; 0; 0; 0; S + 2976; 0; 0; NHP; NDP; NT; 0; STP t; dsc_off t; 0; 0] FC DL HP DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: dbg_left.
    exists R, ma. split; [exact Hms|].
    split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | split; [split; [exact HPQ2 | exact LHP2] | split; [exact HRN | exact LDL]]]|].
    split; [eregs HR Hfr | fr_weak Hfr].
Qed.

Goal True. idtac "x3_blk OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(*      (      , G02 for              ): build_tree_loop4's step (Trees.v l.336-355) as named stages, one per let of its
   let-chain, each taking the previous state as an argument, and an unfolding lemma into their composition (no let), proved
   by reflexivity with the record operations opaque. L4_step rewrites with it and normalizes one stage at a time instead of
   autorewriting the zeta-expanded goal of `cbn [build_tree_loop4]` (10.5 s u). Memory recipe: let-chain unfolding lemma. *)
Definition l1_bt_s1 (s : deflate_state) : deflate_state := heap_set s SMALLEST (heap_get s (ds_heap_len s)).
Definition l1_bt_s2 (s : deflate_state) : deflate_state := set_heap_len s (ds_heap_len s - 1).
Definition l1_bt_s3 (s : deflate_state) (t : tree_id) : deflate_state := pqdownheap s t SMALLEST.
Definition l1_bt_s4 (s : deflate_state) : deflate_state := set_heap_max s (ds_heap_max s - 1).
Definition l1_bt_s5 (s : deflate_state) (k : Z) : deflate_state := heap_set s (ds_heap_max s) k.
Definition l1_bt_s8 (s : deflate_state) (t : tree_id) (node n m : Z) : deflate_state :=
  set_Freq s t node (Freq s t n + Freq s t m).
Definition l1_bt_s9 (s : deflate_state) (node n m : Z) : deflate_state :=
  depth_set s node ((if Z.leb (depth_get s m) (depth_get s n) then depth_get s n else depth_get s m) + 1).
Definition l1_bt_s10 (s : deflate_state) (t : tree_id) (k node : Z) : deflate_state := set_Dad s t k node.
Definition l1_bt_s12 (s : deflate_state) (node : Z) : deflate_state := heap_set s SMALLEST node.
Definition l1_bt_s13 (s : deflate_state) (t : tree_id) : deflate_state := pqdownheap s t SMALLEST.
Local Strategy opaque [heap_set heap_get set_heap_len ds_heap_len pqdownheap set_heap_max ds_heap_max set_Freq Freq depth_set depth_get set_Dad].
Lemma l1_bt4_unfold : forall f s t node,
  build_tree_loop4 (Datatypes.S f) s t node =
  (if Z.leb 2 (ds_heap_len (l1_bt_s13 (l1_bt_s12 (l1_bt_s10 (l1_bt_s10 (l1_bt_s9 (l1_bt_s8 (l1_bt_s5 (l1_bt_s4 (l1_bt_s5 (l1_bt_s4
        (l1_bt_s3 (l1_bt_s2 (l1_bt_s1 s)) t)) (heap_get s SMALLEST))) (heap_get (l1_bt_s3 (l1_bt_s2 (l1_bt_s1 s)) t) SMALLEST))
        t node (heap_get s SMALLEST) (heap_get (l1_bt_s3 (l1_bt_s2 (l1_bt_s1 s)) t) SMALLEST))
        node (heap_get s SMALLEST) (heap_get (l1_bt_s3 (l1_bt_s2 (l1_bt_s1 s)) t) SMALLEST))
        t (heap_get (l1_bt_s3 (l1_bt_s2 (l1_bt_s1 s)) t) SMALLEST) node) t (heap_get s SMALLEST) node) node) t))
   then build_tree_loop4 f (l1_bt_s13 (l1_bt_s12 (l1_bt_s10 (l1_bt_s10 (l1_bt_s9 (l1_bt_s8 (l1_bt_s5 (l1_bt_s4 (l1_bt_s5 (l1_bt_s4
        (l1_bt_s3 (l1_bt_s2 (l1_bt_s1 s)) t)) (heap_get s SMALLEST))) (heap_get (l1_bt_s3 (l1_bt_s2 (l1_bt_s1 s)) t) SMALLEST))
        t node (heap_get s SMALLEST) (heap_get (l1_bt_s3 (l1_bt_s2 (l1_bt_s1 s)) t) SMALLEST))
        node (heap_get s SMALLEST) (heap_get (l1_bt_s3 (l1_bt_s2 (l1_bt_s1 s)) t) SMALLEST))
        t (heap_get (l1_bt_s3 (l1_bt_s2 (l1_bt_s1 s)) t) SMALLEST) node) t (heap_get s SMALLEST) node) node) t) t (node + 1)
   else l1_bt_s13 (l1_bt_s12 (l1_bt_s10 (l1_bt_s10 (l1_bt_s9 (l1_bt_s8 (l1_bt_s5 (l1_bt_s4 (l1_bt_s5 (l1_bt_s4
        (l1_bt_s3 (l1_bt_s2 (l1_bt_s1 s)) t)) (heap_get s SMALLEST))) (heap_get (l1_bt_s3 (l1_bt_s2 (l1_bt_s1 s)) t) SMALLEST))
        t node (heap_get s SMALLEST) (heap_get (l1_bt_s3 (l1_bt_s2 (l1_bt_s1 s)) t) SMALLEST))
        node (heap_get s SMALLEST) (heap_get (l1_bt_s3 (l1_bt_s2 (l1_bt_s1 s)) t) SMALLEST))
        t (heap_get (l1_bt_s3 (l1_bt_s2 (l1_bt_s1 s)) t) SMALLEST) node) t (heap_get s SMALLEST) node) node) t).
Proof. intros. reflexivity. Qed.
Local Strategy transparent [heap_set heap_get set_heap_len ds_heap_len pqdownheap set_heap_max ds_heap_max set_Freq Freq depth_set depth_get set_Dad].

Section Trip.
Variables (FC DL HP : arr) (HL HM : Z) (DP : arr) (node : Z).
Let n := arr_get HP 1.
Let HP1 := arr_set HP 1 (arr_get HP HL).
Let HP2 := ds_heap (pqdownheap (W6 FC DL HP1 (HL - 1) HM DP) t 1).
Let m_ := arr_get HP2 1.
Let FC' := arr_set FC node (wrap16 (arr_get FC n + arr_get FC m_)).
Let DL' := arr_set (arr_set DL m_ (wrap16 node)) n (wrap16 node).
Let HP3 := arr_set (arr_set (arr_set HP2 (HM - 1) n) (HM - 2) m_) 1 node.
Let DP' := arr_set DP node (wrap8 (dmax DP n m_ + 1)).
Definition trip : deflate_state := pqdownheap (W6 FC' DL' HP3 (HL - 1) (HM - 2) DP') t 1.

Lemma trip_flat : trip = W6 FC' DL' (ds_heap trip) (HL - 1) (HM - 2) DP'.
Proof. unfold trip. apply pq_flat. Qed.

Lemma L4_step : forall f,
  build_tree_loop4 (Datatypes.S f) (W6 FC DL HP HL HM DP) t node =
    if 2 <=? HL - 1 then build_tree_loop4 f trip t (node + 1) else trip.
Proof.
  (*      (      ): stage by stage (l1_bt4_unfold) instead of autorewriting the zeta-expanded goal *)
  ltac2:(KReplay.run1z (kr_t_BuildTree6u_5 ()) [] "#$nNp%1p%2p%3p'2g0000g000OS1!s-$mS11g002SS12Q!s1$33S13g003PS14g003nS15g004SS16O1O1S17g0058S18g006ZS19g008DS1:g009nS1;Q1;g00;XS1<g00=AS1=g00>jS1>g00@SS1?Q1>Q1?g00B<g00Ceg00ENg00G7S1@p,2dsp,1tp,2FCp,2DLp,2HPp,2H!s0$Mp,2DPp,2BCp,2OLp,2SLp,2MCO<S1AO1O1p,1tO2S1BO1g00HVS1CQ1Ag00InS1DO2S1EO2O1Q1CQ1BQ!s8%FO2!tD%4nodeQ1EQ1FO5!s514p,1tQ1F!s<&!s6'E!s6-!s/%2!tP'GO1O2g00KMS1Hf0Q1Gp,1tg00LmS1I!t++4Q!v~$2S1JO4Q1Gn010!s#$20101S1K!wf%MJS1LQ11f0Q!wy$Q13Q!wX$MdS1M!v@$!sr/NO2S1OQ1Hf1g00NAS1P!u#%!t3$P!t3-000S1QO3i201dpB0120Q10!t0$!wW7g00OkS1Rg00QCS1S!wg$!tH'!vt$AQ18Q1AO1S1TO2S1UO4S1V!x2JW!tG$L!s+$!u],!sx$9Q1:Q!y{$Q1<Q1=!ya%!yg+QaS1Xg00S;S1Yf0Q1MQ18f0O1!v5,!wb%!s6+3S1Z!u&,!vZ,[!y7+Z!s=/\!y<2[Q1\!y<-!s5$!y+&\!y<2[!y<=]O1O2!wn$Q1]!wi-]!xv1Q1QO3!wdEQ1V!uo%Q1W!up/S1^!wBC!w?YQ1Xf0!vt3_O1Q!vd-_!tV/`!vd5`!vd1`!vT'`!vdMa!vd-a!vd-a!vdASg00T^S1bQ!{/+TO3S1cQ1S!v'Y!w];RQ!|92f0O4S1d!wt'!s\9d!|DH!xW/!sRC!wq3e!wq1!#4>/f!wq5f!wq1f!wa'f!wqMg!wq-g!wq-g!wq6i211z!wv$1!wv%Q!wq/!u<,h!wv~!wv&Q1cO4S1i!wwAi!ww~!ww%j!yQ$!wv'j!wv/k!wv0f0Q1k!wu+!s4%!wd&k!wt0f0!ws=l!ws-l!ws-l!|f;!wn&!#:-%!w[~!w[&!x}+f0O3O4S1m!wgAm!wg~!wg%nO1Q1h!wh+n!wh/o!|`2hQ1o!|`-!s5$!wj&o!|`2h!wk=p!wk-p!wk-p!wk~!wkY!t@$!wn%qQ1Mf0!v;/r!w0Ss!w01s!ss/t!w05t!w01t!vx't!w0Mu!w0-u!w0-u!w0A!#B%<V6S1v!vk>qQ1N!v5SwO1!s\FS1x!#>0X!#B1$!w='!x11y!w<5y!w<1y!w+'y!w<Mz!w<-z!w<-z!#AYWp,3HP2Q1NQ1Mg00WTS1{!sPB!vjE|O1S1}!v%/~!sV?20!wBMg00Y6S21g00ZNS22Q21f0Q1{!wN'3S23Q1MQ1{Q23!#4g-O2S24!s=$4!|0&|!to-25O3!wr225!wr025!wb&25!wrL26!wr,26!wr,26!#BgA!#3'&!w8%!{3+27!#4NM21Q!v=$Q20!um$!v?,8!v?'8!v?39!s=$9O1f0!v-3f0!v,/f0!#;t5!v'B:!v'-:!v'-:!#7?EM!uoW!{WCr!zS@;!v&$;!vT+<!vT'<!vT3=!s=$=O1Q27!y]57!y]17!y]'7!vXM>!vX->!vX->!vXBQ!#Ri$M!{O/?!vhv2?!vh@@f0!vb&A!vb'A!vb3B!s=$B!vb}C!vb-C!vb-C!#:KW!#=o&!ux$2?Q1hO4S2D!v'FE!#9^M!wF$!#Tk%{!#Tk2S2F!vR$F!vR}G!vR-G!vR-G!#T<X!v>%!xp&EO1S2H!zX/Ip!#T=g!#8_-!v6zJ!v6-J!v6-J!#7}B!}4S!vf@!#4m@K!w+$K!u{}L!u{-L!u{-L!#4CD!u~$!xg,M!v3m2!#@#?2Nf0!v,{O!v,-O!v,-O!#3f]Q2DQ2M!t^$S2P!uVFQ!|6M!#]>$!u{rR!u{-R!u{-R!#37M!#MJ'FC!t-&g00\1S2SQ1Ig00]HS2TQ2Q!t[&O3S2UQ!s8,27O3S2VO2S2WO1O4!y4&!v\E!vYJ!#A$'!vC\X!vC-X!vC-X!vC-000!#DC;2FC!un&Y!|GL!v}?Q!vx$f0Q2VO2!vQP!v$cZ!v$-Z!v$-Z!#3IC!v$,!x^%[!v$nQ2Y!#\B$!v$~!v$3\!v$-\!v$-\!#3DM!uF>Q2[!uG%S2]!uJ1!s[+DP!||,^cS2^Q1I!vj$SQ13g00`9S2_!t=0!sq3!#4H?`Q27O2S2aQ2_Q2`Q1hO2S2bO2Q2bQ2!#hg3!#8k+c!u,%d!t#;e!}nG!#k[%!wXOf!wX-f!wX-f!}\A!wX12]!v~,LQ27Q2S!t7'!uL$g!wN,!uX=h!uXD!#n2&!uE>i!uE-i!uE-i!uEWQ2g!{P$!uC1j!uCE!u@A!#P[+!u,+k!u,-k!u,-k!#6&JDP!#3$%l!#3$B!u^1!uD/!|14Q!|+1f0Q!{0&f0!{/0!#[T,!#3T%!#3A<!uj,m!uj-m!uj-m!#5lJDP!#8n%n!uj}Q2lf0O2f0Q2l!wR3!ujVo!uj-o!uj-o!#5VN!u9%!z`&!#eG'!{z+S2p!uSMQ2nO2Q2n!uUBS2q!}m;r!{S>!}g%O2S2s!uo-s!uo-s!{GD8Q2rO1S2t!xS8f0!s}'1XQ2r!t$%!#\7+!#f,,2!#f,3!sl%O!se+!w&;!#Ez'!#Ve'7O2S2vQ27O4!wE6w!wE$v!wE;g00aR!z}'!}l$!yaI!uP1x!uP-x!uP1!yQ'S2y!vc'NQ2yg00c7!wa$4g00c_S2zQ!s%/!t$$!s$+S2{O2g00dDS2|g00d`S2}!up$g00e>S2~Q2}Q2{O2Q2|Q2}g00eZQ17!s9$S30O2pB1000!s+%Q!sU%!vW$31g00f7S32g00fS!sZ%f!u+%000i222Ha!u8$2Q31Q32!sc&!sz0122g00g7p,1S!v5$5!s%'!u<+S33O!sb&p,1S!s2'Q!s=,g00gh!sh$33O2!u$21Sg00hHg00hhS34O1g00iTQ!s0&j4Q1Sf!$1a$jRQ1S!s<$k0g00kTS35!s8'l?g00l^S36Q36g00m>S37g00m^!t/%nIS38!s1&!#7a$6O2S39g00oOS3:!s9$7O2O3g0102Q!sS$!s+'9Q!sG&!#?,'3;O3Q3;O3O4g010YO7g0119Q!t_&Q3!x-$11[f0f2g012MS3<Q1!s1$gS3=O2!|q$2g013Gf0f2O2Q3=O3dg0143!{m$}f1O3O4i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!xF$6!~%'S!#rm%7O2Q1MQ1r!{p-3!xT$6f0!}&$O1i277__arith!sy$7i286__sat9!s6$8i297!s6$10!s7$9i2:!s7&1!s7$:!tB&2vQ2M!vo$4!~8%v!#3a3!~s$2!~sG!#Sp$!~e5Q1Nf0Q!#65:!~+23!#ct,3>!#4V=!ta:!#3y'!t>K?!t>-?!#3D8Q3<!v/31Q!s_@2Q2Mf0O6i2;1H!w8$;!vt60Q!#7<,S3@!#7?@0Q!#5@>S3AO3eQ2tg014nS3B!v74!#;Q&!v7;O6Q18Q2uO1S3Cg016R!#9<3O6!#:}53CO2Q!u36S3DQ3AO3S3EeQ3Ee!sa&3D!uL2!$<G?3FO3e!#<B9!#;++DO3S3!#cA'0Q3!#cA,3!#cA2!sy?9!sy&O2S3H!sv-H!sv-H!sv821!#B:>!#>r;3I!|=33g018>S3J!ssR!sn3>!ws8!u[&1Q3IQ1D!tB+!uj'K!uj-K!uj-K!vbP1:Q3I!#Cw23L!t&-!#at,3L!t&6S3MeQ3MeQ2bg019bS3N!#Q<UQ1hO=O6Q2aQ!sfY27O=O6g01;GS3OQ2h!u,%!#N3+g01<eS3P!wr1!#OJC!si->O6Q3OQ2e!sd%!#Qe+Q!s|1!#Tr1!s~:!sf,>!u-$>HQ2!$>D&Q2c!ys$?a!v%V!sj-!yo?!#Yn-!tG,!#XqY3Q!yH-Q!yH-Q!}89Vg01AFS3R!uV+!#gS-!x[JQ2UQ!sh[!z,%g01Bf!#bz%!vU+W!yB$DE!t#X!sl-!wCK1=!tP2!#fmh3S!wY-S!wY-S!#5k:2!zm%7O3Q!#5%,!#l4N!sf&!up${Q2NO1g01EiS3T!suXO<O6Q2HQ!se@?!seB2Q2EQ2IO2g01GMS3U!srXQ2I!z1%1Q2@!#yJ%!vE:!#|hG!si&!vH'@O1!u\9!#}]IO6Q1}!shB!$>GC6Q25g01I5S3V!so]!#?i'!vM$2Q1|Q1~O2Q!w?8!szL~!su$!|]J!$=S/|!$7i+25!|+%!|h/!$2fd3W!|w-W!|w-W!#<xR!u:<!#t38!$<;<!vu$1!$<>S!$<;H3X!$?r/3X!#O0-Y!w$43Y!w$03Y!vp&3Y!w$MZ!w$-!#nI,3Z!w$lx!uJ01x!uJ/[!uJ5[!uJ1[!uJ'[!uJM\!uJ-!#mk,3\!uJ9wg01JY!xZ/!#9r5!y2,!$B'0!}J01!$JO;qp!$JOI!#Ky,!sfV6Q1T!si9p!$d0KO6Q1[Q!#4V9!skI!v31U!sscT!sn%YQ1WQ1^O2g01L1!vE8!$aVFQ1^!#9f&!$`?+Q1U!#9k<!ukQQ1U!#@/N!$L}2Y!tg'D!tb$S3]!$QA%3]O!$bc5DO3S3^O1Q!$h_+3^!$h_$3_!|l2EQ3_!|l-!s5$!|l&_!|l2!$h_<3`!|l-`!|l-`!#38>K!s5'Hg01MY!$7:$A!tl-O4g01N8f0!s=3O6i2<1fpB012<o").
Qed.

Lemma e_trip : forall regs m1 m,
  EI m1 m FC DL HP HL HM DP -> LOC2 m1 -> 2 <= HL <= 572 -> 3 <= HM <= 573 -> 0 <= node < tsize t ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_5.FXG.Walk.PhaseE.EREGS regs HL node ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x208)) : word) m s6u_rom)
           (mkst R (if 1 <? HL - 1 then ((waddr! (AddrU.f_build_tree + 0x208)) : word) else ((waddr! (AddrU.f_build_tree + 0x394)) : word)) m' s6u_rom)
    /\ EI m1 m' FC' DL' (ds_heap trip) (HL - 1) (HM - 2) DP'
    /\ (if 1 <? HL - 1 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_5.FXG.Walk.PhaseE.EREGS R (HL - 1) (node + 1) else FREGS R)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  clear Hmc. intros regs m1 m HE HLOC Hhl Hhm Hnode HRE.
  pose proof Htt as Htt'. pose proof elems_range as He. pose proof tsize_elems as Hte.
  assert (Hn : 0 <= n < tsize t) by (subst n; apply (proj1 (proj1 (proj2 HE))); lia).
  (* [comment removed for export] *)
  destruct (e_remove regs m1 m FC DL HP HL HM DP node HE HLOC Hhl ltac:(lia) HRE)
    as (R1 & ma & Hms1 & HE1 & HR1 & Hfr1).
  fold HP1 in HE1. fold HP2 in HE1.
  assert (Hm : 0 <= m_ < tsize t) by (subst m_; apply (proj1 (proj1 (proj2 HE1))); lia).
  (* [comment removed for export] *)
  destruct (e2_blk R1 m1 ma FC DL HP2 (HL - 1) HM DP node n HE1 HLOC ltac:(lia) Hnode Hhm Hn HR1) as (R2 & mb & Hms2 & HE2 & HR2 & Hfr2).
  fold m_ in HE2. fold FC' in HE2. fold DL' in HE2. fold HP3 in HE2. fold DP' in HE2.
  (* [comment removed for export] *)
  destruct (x3_blk R2 m1 mb FC' DL' HP3 (HL - 1) (HM - 2) DP' node HE2 ltac:(lia) Hnode HR2) as (R3 & mc & Hms3 & HE3 & HR3 & Hfr3).
  exists R3, mc. split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
  split; [exact HE3|]. split; [exact HR3|].
  intros r Hr. rewrite (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.
End Trip.

Goal True. idtac "e_trip OK". exact I. Qed.

Lemma e_loop : forall f regs m1 m FC DL HP HL HM DP node,
  EI m1 m FC DL HP HL HM DP -> LOC2 m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.BuildTree6u_5.FXG.Walk.PhaseE.EREGS regs HL node ->
  2 <= HL -> 2 * HL - 1 <= HM <= 573 -> 0 <= node -> node + HL <= tsize t ->
  HL - 1 <= Z.of_nat f ->
  exists R m' FC' DL' HP' HM' DP',
    build_tree_loop4 f (W6 FC DL HP HL HM DP) t node = W6 FC' DL' HP' 1 HM' DP'
    /\ msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x208)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x394)) : word) m' s6u_rom)
    /\ EI m1 m' FC' DL' HP' 1 HM' DP'
    /\ FREGS R /\ HM' = HM - 2 * (HL - 1)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  clear Hmc. induction f as [|f IH]; intros regs m1 m FC DL HP HL HM DP node HE HLOC HRE Hhl Hhm Hn0 Hnh Hf; [lia|].
  pose proof Htt as Htt'. pose proof tsize_elems as Hte. pose proof elems_range as He.
  assert (Hhl572 : HL <= 572) by lia.
  rewrite L4_step.
  destruct (e_trip FC DL HP HL HM DP node regs m1 m HE HLOC ltac:(lia) ltac:(lia) ltac:(lia) HRE)
    as (R1 & m2 & Hms1 & HE1 & HR1 & Hfr1).
  destruct (Z.leb_spec 2 (HL - 1)) as [C|C].
  - replace (1 <? HL - 1) with true in Hms1, HR1 by (symmetry; apply Z.ltb_lt; lia).
    rewrite (trip_flat FC DL HP HL HM DP node).
    destruct (IH R1 m1 m2 _ _ _ (HL - 1) (HM - 2) _ (node + 1) HE1 HLOC HR1 C ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & m3 & FC' & DL' & HP' & HM' & DP' & E2 & Hms2 & HE2 & HF2 & EHM & Hfr2).
    exists R2, m3, FC', DL', HP', HM', DP'. split; [exact E2|].
    split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HE2|]. split; [exact HF2|]. split; [lia|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - replace (1 <? HL - 1) with false in Hms1, HR1 by (symmetry; apply Z.ltb_ge; lia).
    rewrite (trip_flat FC DL HP HL HM DP node). replace (HL - 1) with 1 in * by lia.
    eexists R1, m2, _, _, _, (HM - 2), _. split; [reflexivity|].
    split; [exact Hms1|]. split; [exact HE1|]. split; [exact HR1|]. split; [lia|]. exact Hfr1.
Qed.

Goal True. idtac "e_loop OK". exact I. Qed.

End PhaseE.
End Walk.
End FXG.
