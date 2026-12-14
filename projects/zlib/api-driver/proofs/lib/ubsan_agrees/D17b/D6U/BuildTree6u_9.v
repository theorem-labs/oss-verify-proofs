                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u TreesApi6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import BuildTree6u_1 BuildTree6u_2 BuildTree6u_4 BuildTree6u_6 BuildTree6u_7 BuildTree6u_8.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6u_9 () := KReplay.lz_vm "#$0OC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3D6U=BuildTree6u_83H1C!t?25Logic3and!tZ4!sA%2eq00C8!tRU8PropExec4getrK!v%D!w>>1Z!w7/!tk-4True01C9!tmU2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!wKW8ZlibSpec6zmodel9TreeModel4toff!syg<DeflateState=sd_max_length!uE=sub!sC=po!v#>mul!y::x00I!y:V6CatSim6msteps!{Rb6Segs6u8s6u_segs!zsamkst!t]g7s6u_romC=!}}k93FXG4Walk7PhaseH26O3REGS!#3R;4bool00!|5Z9!|5%Tac6reg_in!#4@l15CLOBIK!u/A2!u/Z7BitsLib3BRH!{;<2le!#4#?!#3cZ8DSLayout8dsl_SIZE!soc=p_pending_buf!}?9or!xU\6MemRel;sub_franges!#5Lp5tsize!ySm68ml_!tw$!zOn;elems!s}]!#7H?8sd_!t-$!z0,5Lists7ListDef6Forall02I!x2Z!}a%8sidecond!x{]!so'c_denot!#3Ac3mkEC!~E;3appI!};?0!#3$<list!#>\3!sF31!#5QdNoVals!z$n3stF!vueF0'K!yBj1K!#H6?5Instr;branch_!sX&!#BWc4expr!x->3nat!sEC!tUl1!#8t;>pow_pos_nonneg!#9D=tI!#F#<0!s^<:pow!t&'4!sJ&9micromega9SatDivModCZ_mod!sP&!t[C6moduloI!sw5:ZM!s1';!s[%!vT$!#KU=!|V%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!{s%!t|D5!sJF4K!uHL!tA77EnvRing5PE!z_$!stD3Op203!spE!#60=!v>$!uvG3!sj<!#Qs&2!slF7!uJI1!x^<8B!sq&!sH6!{O-CZ!sT$Checker_sound!#Pc72eq!#QC-!#Ei71!t:A=!t:0!sR6!{}&4f!zh5!tS%5False00C!sC73!#=$\!#RR-edK!u<@!~y02!wmD5Psatz06!sOK!sxL4!{5>3Pol!#V9A3!u\N1!#BxB1!#B/`9scs!#B0i=!t`%_of_rev!{083a!#=;n3!u%d7pins_ok!#7B<prod00I!u$j!#De=!t7$!#6pE!#6IE!#4oI!#8|6!#;d+3!sD@1!|9K5!sOK7!uNE5!sIE4!#4M+7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#@m;;le_preorder!yh<:comparison!x}>!sL/2!#6Xevv!|:d8vb_goals!uQ<3nat!#^qX!#Q[2;LmatchModel8pb!#R\%!u8Y7TreeMem8hv!#SLl!to0wb!#ULr6Aextra_view_bound'!#OOm8stree_dl!yoe3vf!#R%d8f!yp&!sperg!zb&!#;[_6reg!#oQ$!t_c;symex!#Cb$C<!x0k!#eG+4stC9!#Sv`9sym_state01!vUbsentry!#;u[!t_5!#[ta3run!x1e!uK$!t_%!#[w;6!#oJ$!#[z=N00C!#sy?;bv_unsigned!sPA5bv_eq!v9a7regs_ok!sla6s_reg!}ne7changed!soesr_pins!uMa5sr_id!v9binv!v~d4s_pc!sia9mem!#IW_!v2+_log!zWA4BvWf!#P/78eq_ind_r!#R?9x01!s^<tra!x?c6sr_ge!#LQd:!#sv$_sub!#v=~2OB!#{:<eqb!$&`nGCR!t:<8eqb_spec!#Cy;7reflect00!#O;j;!t\<9mod_small".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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


(* [comment removed for export] *)
Definition stC9 : cfg :=
  CFG FB6 [] [EVar 1%nat] [(addr! (AddrU.f_build_tree + 0x780)); (addr! (AddrU.f_build_tree + 0x79c)); (addr! (AddrU.f_build_tree + 0x778)); (addr! (AddrU.f_build_tree + 0x804))]
      [AV (EAdd (EVar 32) (EShl (EVar 36) 2)) 3008 4 2 (EVar 36);
       AV (EAdd (EVar 32) (EShl (EVar 39) 1)) 2976 2 4 (EVar 39)].

Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with stC9 VB7 fuel dirs rds pins pv FC DL HP DP BC.

Local Abbreviation ML := (sd_max_length t).
Local Abbreviation ml_range := (BuildTree6u_6.ml_range t).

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

Section PhaseH2.
Variables (FC HP : arr) (DP : arr) (MC K : Z) (BC : arr) (SL : Z).
Local Abbreviation W2 DL OL := (U FC DL HP 1 (K - 1) DP BC OL SL MC).
Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis LHP : arr_len HP = 573.
Hypothesis Hmc : 0 <= MC < E.
Hypothesis HK : 1 <= K <= 573.

Local Abbreviation GI m1 m DL OL := (BuildTree6u_7.GI F mem0 S p PBL ds sp t FC HP DP MC K m1 m DL BC OL SL).
Local Abbreviation H1C := (BuildTree6u_8.H1C S sp t MC).
Local Abbreviation GCR := (BuildTree6u_8.GCR S sp t).

Definition OB (R : bvmap 5 word) : Prop :=
  getr R 10 = zw T /\ getr R 11 = zw MC /\ getr R 12 = zw 572 /\ getr R 24 = zw (S + 2976) /\ getr R 19 = zw (S + 3008)
  /\ getr R 26 = zw (S + 5912) /\ getr R 22 = zw T /\ getr R 2 = zw SP.
Definition OBP : list (Z * expr) :=
  [(10, EVar 33); (11, EVar 37); (12, ELit 572); (24, EAdd (EVar 32) (ELit 2976)); (19, EAdd (EVar 32) (ELit 3008));
   (26, EAdd (EVar 32) (ELit 5912)); (22, EVar 33); (2, EVar 34)].
Definition O3REGS (R : bvmap 5 word) (bits h : Z) : Prop := OB R /\ getr R 13 = zw bits /\ getr R 14 = zw h.
Definition O3P : list (Z * expr) := OBP ++ [(13, EVar 39); (14, EVar 36)].
Definition I3REGS (R : bvmap 5 word) (bits n h : Z) : Prop := OB R /\ getr R 13 = zw bits /\ getr R 14 = zw h /\ getr R 15 = zw n.
Definition I3P : list (Z * expr) := OBP ++ [(13, EVar 39); (14, EAdd (EVar 36) (ELit 1)); (15, EVar 51)].

Local Ltac oregs HR Hfr := unfold O3REGS, I3REGS, OB, BuildTree6u_8.GCR; repeat split; reg1 HR Hfr.

Local Ltac openGI HG HC RDL LDL RBC LBC ROL RSL :=
  destruct HG as (HC & RDL & LDL & RBC & LBC & ROL & RSL).

Local Ltac blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf ks pure tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [ split; [ci_tower HB HRC HAG MS MP MF HFf M ks | pure] | tregs ]
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma h2_entry : forall regs m,
  H1C regs ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x760)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x780)) : word) m s6u_rom)
    /\ O3REGS R ML 573
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using BC DP FC HK HLb HP Hmc Hsp.
  ltac2:(KReplay.run1z (kr_t_BuildTree6u_9 ()) [] "#&^dp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&8O1O1O1pB1!ta%3np,1Sp,2spp,1tp,2MCf1O5g005=S1?g005XS1@!sq%62S1Af2g0074S1BQ!tx$7WS1C!tf$!u3$DO1S1Eg0085S1FO3S1GO2g008QS1Hg009VS1Ip,1Sg00:3S1Jp,1tO1O2S1KO1S1LO3Q1?Q!tA$Q1Af2Q!t7$Q1CQ11!t2&MO1S1NQ!t,%OO2Q1H!u0$O1!sc>!vZ%1!v]+PO1S1QO1S1R!sp&S!sp$g00;FS1T!tf&1S1U!taA1Q!wQ%V!sT%W!st&X!st$Q!uc%!tP-!s%/!sd%!uE$Y!w`%!s$,S1ZO2O1S1[!uKAQ!sS%\!tE&]!tEC1!s+$YO1S1^!sa%_!tC/`O2S1aO1S1b!tFA1Q!va%cO1S1dO1S1e!tQ&f!tQ=1!tN'2Q1^O1S1g!uk3h!uk%i!tKA!x2&j!t@&k!x$'<eS1l!{5$!tF1d!t/,mO2S1nO1S1o!t2>9O1S1p!t,&q!uG&lQ1lg00=BS1rQ1j!sO$:O1O2!s0$3!s0%a!u7%s!t'>!vQ$t!t'&uO2Q!yy@!vU+!uk&vO1O1!sc&w!w1'Q1ag00=_S1xQ!zz'Q1jO2!t\%y!{%AvO1S1zO1S1{!t#&|!t#&pO1S1}O3!ti<!z{$~O1S20!sa%2!u|$LO3!tJ$!s$2g00><S22Q1=!s%$?g00>VS23g00?ZS24g00@gS25p,2fxf4!t:$;!}v1!y]2!s;5DO1S26!ym027!s5/!s9%8!t~&9f3g00AiS2:O5Q!tI'0!tI=!s+$!sx7;!sx&<f3Q2:O5!w;$g00C5S2=f0!w_-C!u'1!s%%8O1S2>!su,?!s,%@O3S2AQ16Q15O1S2BQ1@g00DXS2Cg00E8S2Df0g00F@S2E!w&$GQS2!tX$G!w~-f1O2S2HQ1Af6!s2%IO3!#8X$i201rpB1120O2O2i211RpB0121O2f0!sj,4Q1G!xL&!ye05Q!#7,?5Q!#6Z$U!s>5XO2Q!#5835Q!#4u$b!s>5fO2Q!~{45Q!~`%o!s>5!}q$s!s>5u!t^:!|_$y!s>5!{v$!{n05Q!{P@!sg06!v>A6!v>:6!v>:6!v>:6!v>:6!v>:6!v>:6!v>:6!v>:6!v>76!v>?Q!~a-Q23Q24!}/+8Q29f7Q!}C22<!s:&!tI%2AQ2BQ!{E+!{<%:f1O2!{9'!{4,!{/78!wWA9!wW:9!wW:9!wW:9!wW:9!wW:9!wW:9!wW:9!wW:9!wW79!wW@!se/:!uu::!uu::!uu::!uu::!uu::!uu::!uu::!uu::!uu7:!uu=!zL><Q29f;!zL6;!zLC>!zLM<!w6:=!w6:=!w6:=!w6:=!w6:=!w6:=!w6:=!w6:=!w67=!w6>!sc/>!u[:>!u[:>!u[:>!u[:>!u[:>!u[:>!u[:>!u[7>!u[;!yi>@Q29f?!yi6?!yiCB!#=M$J!ylI@!vw$S2K!vz$S2L!uE0A!v}:A!v}:A!v}:A!v}:A!v}:A!v}$S2M!w$5A!w$7A!w$<!sa/B!uD:B!uD:B!uD:B!uD:B!uD:B!yC:B!uA7B!uA9!yA>DQ29fC!yA6C!yACF!#4+LD!vZ:E!vZ:E!vZ:E!vZ:E!vZ:E!vZ:E!vZ7E!vZ:!s_/F!u#:F!u#:F!u#:F!u#:F!u#:F!u#7F!u#7!xY>HQ29fG!xY6G!xYCJ!xYMH!v@:I!v@:I!v@:I!v@:I!v@:I!v@7I!v@8!s]/J!te:J!te:J!te:J!te:J!te7J!te5!w}>LQ29fK!w}6K!w}CN!w}ML!u~:M!u~:M!u~:M!u~:M!u~7M!u~6!s[/N!tK:N!tK:N!tK:N!tK7N!tK3!wI>PQ29fO!wI6O!wICR!wIMP!ud:Q!ud:Q!ud:Q!ud7Q!ud4!sY/R!t1:R!t1:R!t17R!t11!vm>TQ29fS!vm6S!vmCV!vmMT!uJ:U!uJ:U!uJ7U!uJ2!sW/V!so:V!so7V!so/!v9>XQ29fW!v96W!v9CZ!v9MX!u0:Y!u07Y!u00!sU/Z!sU7Z!sU,!u]>\Q29f[!u]6[!u]C^!u]M\!tn7]!tn,p,3HLbg00H1p,1F!#ne$1pp,3PBLO4!ub$?g00I4S2Ng00IPS2Op,1SO2S2PQ2NQ!#m}'InO2S2QQ!#f3+!#_V$z!#_F$RO1S2!s]$TO2O2S2U!t'%Q2NQ2Og00K7S2Vp,1pO1O2!t$%Q!s7'!t^&2S2WQ!sf%!te%LE!se$QQ!s`12W!tq%!sM+_S2Xp,1F!#jL0!#cD%!#g~$8O1S2Y!w<&!sS61!#j|1!#jq%S2Z!#bz'2Q1j!sgA1Q!sU1C!#o;$2[O3!sZ'!ui2!#=K,S2\!ye>aQ29f`!ye6`!yeCc!yeD2UQ2\p,3Hsp!wx&!v22!#d~+O1S2]p,2spO2S2^Q2N!#m>$2TO2S2_O2p,3Htt!sm41!#mT-2`Q!#t`,2a!sT'I!s=+Q1xQ2[g00MiS2b!sQ'!vq&!wp2!s/%~!tp,!t4'c!~'%!tV&3O1Q!sq,!y]$!s4&Q2@O2S2d!wK%eO2g00O=!tW'!sg+vO1S2f!#hM'O2S2g!sB$!#h^'{O2S2h!sf$PQ!sf1Wg00QhS2i!sc,j!tR$i!#iC+2?O1S2kO2S2l!sk$SBS2mg00ScS2ng00TlS2oQ24ffg00V3S2pfgg00W8g00WUS2qg00X3S2rQ2q!zX$!s0$Q1K!s/'n!s/&!tD+!s5&O!s/%p,2MC!sR'lp,1K!vX'O2S2s!s@'T!sc8!s/~2Og00XSS2tQ2qO1O3!s$IS2ug00Y3S2vO3S2wg00Z;S2xp!#}:$FC!s''HPp,2DPp,2BCO6S2yg00[JS2zO4S2{O3S2|g00\OS2}Q2Fg00]XS2~g00^JS30g00_SS31Q!s%~!s%9g00`2S32!{U$33O1S34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3Yg00`QS3ZQ2OO1O4S3[!xl$nQ!w;$Q2~Q3YQ3Z!#vK$3\O4S3]Q2tQ2nO1O3S3^g00aZQ1jQ2S!|L$bBS3_Q2OQ1j!~N&O!sA$Q!s<%2TO2!#5j'000!sH&1jO2S3`g00b^S3ag00c:!s{%f1O3pB0000i222HapB0122Q3`Q3a!t,'!sz/122g00c^!}@%YO2Q!#<@$2O!s4&!#;_%dO!sH+!t`21Fi236__sat9pB2123i247!s6$10!s7$4i25!s7&1!s7$5S3bQ3ap-0!|G$tg00doS3cO1g00e[S3dQ!s3&f;S3eQ2qf1O2S3fg00fYS3g!|p$g00g7S3hg00g[S3i!s;'hFS3jg00heS3kQ3kg00iES3lg00ieS3mQ!sQ&Q3jQ!sG$Q!sB$jIS3n!sB;mS3oQ2qg00kXS3p!u,$f!x/$l;S3qg00lbS3!#4$$3O2S3sO4g00mES3tO7g00meS3u!t+7f3O6S3vO7S3wg00nIS3xQ3k!u@$nkS3y!s[7Q!tx9Q!ts$Q3sg00oOS3zQ!ty&OO2S3{O4Q3tO7O6O8g0106!si,lO2S3|g010Xf0f2g011JS3}Q2Cg011dS3~O2S40Q1@!s9%2Df0f2O2Q3~O3dg013!x8%Of1O3O4S41i264__ff!x^$6i278__varmap!s8$7i285__wit!s5$8i294__x1!zm$9i2:4__p!s4%:!y=&!#C+%ff0O!#z~$42!t^$qf1Q2OO3g013OS43!z[/!{G$9!s+$:f0Q2h!#8f'f3O3i2;7__arith!tT$;i2<;liafast_de!tx%<g013lS44!t;%g014ES45Q2{Q3YO2S46Q!s4&!~s&2O3O1eQ!#;J%!s@$[O4eQ2mQ2nQ2|Q!~p,Q!{m0rQ3cg015JS47g0166S48!t@%6_S49!xH$1Q32O!us$:g017H!sF%81!s-&R!$,q&!sU&2O2S4;O3!v<$90S4<O2Q2t!|l$O3Q!|v&Q3fQ!|b&Q3h!yo9!|D8Q3v!zHCQ3q!zC&1{O2!z@'7S4=Q!{N&Q!{IYQ!{D+1pO2S4>!{D-Q3|Q4!#3q$6!z,%!y|%!yt%!yl2f1Q2Nf0!tn%2S4?!yl+1pO3Q!ygAg!yg0!y\%!yM%Q!yH'Q!y8,\!y37]O4eg019\!y5%O2O6O6g01:=S4@!sM+!#9\$3[Q3^!|p%AeQ4Ag01;E!s^$!sw$gQ2pfhQ2wQ2yQ2zO4S4BO3!sb']!sk,!#:0'O3S4Cf0O4Q!t:%gQ4BQ4CO4S4DeQ4Dg01<TS4E!#Nv+iQ1GO2S4F!#Pi$!#Q>-iQ1OO2S4G!#|[-S4H!sK3SO2S4IQ1UO3S4J!sD3XO2S4!#o/%4L!sD3]O2S4MQ1bO3S4N!sD3fO2S4OQ1iO3S4P!sD3kO2S4QQ1oO3S4R!sD3uO2S4S!td&T!sD22!}&$U!uj$S4VQ3aO2S4WO2S4!t~$!~h$ZO2S4[O2S4\O2S4]O2fdQ4EQ4HQ4]f`!s1$JQ4\f\!s1$LQ4[fX!s1$NQ4ZfT!s1$PQ4YfP!s1$RQ4XfL!s1$TQ4WfD!s1$VQ3af;Q1FO4!s$3!u',4FQ1H!z5$pfi!y#0^Q30Q3RO1S4_O2O1S4`!x5/!x'$Q45Q!sO&VO1S4aO2!$%n04I!sL-Y!sm%!#mj/4K!sG+g01<oS4c!su$QO1S4dQ3ZQ1Z!#4v$e!t&4M!t&,4cQ!sT&`!sT%f!sT4O!sT7h!sT%g!sT4Q!uT1SO1S4h!sL4SQ!uD2UQ!vD$3a!#Rg+!#Ro'4ieQ4ieg01>8Q4^fiQ2rg01?AS4j!#7=$?aS4!z:$lg01@jS4m!~u$kQ1EQ4_O4Q2rQ4lQ!s=,NQ4a!s=6RQ3Y!s=6WQ4e!s=6\Q4f!s=6eQ4g!s=6jQ4h!s=6t!tA820!u-&tQ4l!#LY6S4nO3S4oeQ4oQ4EQ1?Q2PQ3_!$F^=!s%~!s%a:O1O1S4p!#Ti34q!s93!s$qS4rO1S4sO2S4t!#a%%!#]@%Q1KO2S4uQ3_Q1KQ!sJ%vO2S4w!sM1nO2S4x!sM$n!sM&yO2S4z!sM0!#UG,4{Q3_!#UG/!u}&!#Wm'V!tp/|O1S4}O2S4~O2S50!s}1OO2S51!#L9%!sq%4|!s_$52O2S53O2S54!sZ/!#9,$2S55!yD$2MCQ!sQ%6O2S57!t,1sO2S58!t,$s!sM&9O2S5:!uz1!#XY+5;!v$$!#XY'pO2S5<O2S5=!sY&!t|+!uK$5>O2S5!s?%4!sH3!uF&r!uF%@O2S5AO2S5B!sL$!s+A!ss5!tY$!up$D!tY4!u^$EO2S5F!tS64qO1S5GO2S5HO2S5I!#:;$5JO2S5KO2S5LO2S5MO2S5NO2S5!w\$PO2S5QO2S5RO2S5SO2S5TO2S5UO2S5VO2S5WO2S5XO2S5YO2S5ZO2S5[O2Q4EQ2PQ4t!#F<0!#E'$!#E%e!#C}?{Q3qQ3s!#Cr%S5\Q3vO7!#Dy'5\!#D'HS5]!#Jt0O!#Jt&!s4&!yD$^!#Cz4S5_f0Q!#h@'!#em6_!}z05`O2!#bV$5ap,1Sf:!#DU1!vcy!#Hf@g01AJS5bQ!#Gp%pQ2qQ5`O2O3Q3!sD$m!sA$!#H,$jO2Q10Q2RO1O3S5c!wC+d!w@-!#QGC1BPS5e!sz&!{9%f!#I%&!#I#UQ1If0Q!v|+O2Q3_f1!t#$!#Hx8P!wD7O4Q4EQ4wQ5[!s/$uQ4v!wX+!w['!#NY%Q47Q48!u4$!#Ms$3O2S5g!s:':Q4;O3S5hO3Q!#M}0S5i!x@'g01C7S5j!sf$eQ2qf2O2S5kf!s@$US5l!va$O4!|Kx!#Ub$`O2!|S$!#WS$!$Xo%2S5m!wT&Q!#WN94O6S5n!xa/!tiP5\!t#;5O6S5o!ybL!~a$!zz+5mO3S5p!y`+!ybCi2=4__x!#mo$=!yp%i2>4__p!s:%>!xh0!~}&`f1O2f!#yo%5^f4!#`:'1If2f!xx$q!#^V0!z>-=!zD%!s+$>f0Q5aQ2e!#m\'!zV$7f:O6!~v8!zG1!zJ;4O2Q!#V+&D3!s-&\!sV$[O2Q5gO3Q5hO3!z[4!#3r'!zS%5kf!s1'!z^%3O2f3Q!zV+!zX\5o!zrX!xV%5mg01EEQ!{',[O2!{$'4O2S5r!uQ$!#Vj'2c!#Vj'!|9^!#mm+5s!z3$r!|1B6O6O7O7!|2\!s}:7O6Q!#6kL5pQ5eQ!#6[,!#6]G=i2?4__x3!s4$?!#6q%!{w$i2@4__p!s@%@!zQ61?f!#x#$NQ1If!#um%f!$1B%!#u63f2O2f4O!$-{&f6!s^+!#7t0Q5q!#7u0!|c7?!|i/!s+$@f0Q2PQ2dQ2a!#v;+!|{48!#8U5zQ5Z!s/$xQ4y!#@l~!#@l:!zz%]!#7G%!#@t&!#@q0!#5sDg01EhS5tQ!#=t-1mO2O3S5u!#<bXQ2NQ2]!#A[0Q1lf1!t#$S5v!#<e:_!$s7%3Hsp!#A0~!#A0I!#bp%!#@S'!|cLu!|c2!#bAW!{B-v!#@9=^!vR<!zg%50Q5Y!zg${Q4~!zg~!zgA1W!zg@!#HZJ!yz01W!yz+!#HM6f0Q2l!#QT'f5!yh~!yhR!}r&kO2S5w!ysR3sQ!#G@+}!#jD+!y{Zk!#G5,}!yz;j!vd<!yz&4Q5X!s/$1Q53g01FK!uW$Ng01G9!s1,nO3Q2OO4S5xQ3}g01HSg01I9O2S5yO4S5z!sk$7Q5W!s/$5Q56!wn%Q5]Q5_f0!#U?'!#W++!s6$p,3Hmc!xP:!#9v+!#H'+!#@Q&!s+/kf2!#@K+!s201Q!#H;b5n!xEB!#@-$8O2S5!#F3$!y/7!#A|S!y`E5{!z?^!#Y>$|!#>|Q!#>n-!#Gg1f2Q2Nf1!zV'1?f4!z[$!#>_%3_f2!tC$!#GcJ5!z{/!%,\$5!yB&6!{-6:Q5V!s/$8Q59!#6&~!#6&9!#Di$!#=c[Q!#=^'5sO3S5}!#=V\!#B^&!#=[6!#Fh+~!#38:Np,1KQ2@O2p,1Kp,2HK!#6}~!#6}W@!#yY,!#=oI}!|@$|!#6ra@!#=o'~!{31!va1!w/'p,1K!vf<!zw&=Q5U!s/$;Q5!vzdw!#=,Z4!#<w<!$&',6!xxp!#~Z-!#4eD!#~8+!uNP?!#;h$1p!ws;g!uU<!wg&?Q5T!#;h&>Q5xQ5y!#<&+SQ!#;@%BQ5R!sL'A!sL'S60!sC'QQ!s2,P!s2-O!s2-N!s2-M!s2'4Q5L!t3'DQ5K!t3'C!tY0FQ5J!s@'E!s@0IQ3a!s@'H!s@+!#yM6!s$9Q!#k',g01I_S61Q2pfj!#ye-62Q3QO2S63!|,%63Q4s!#8V%!sd+Q61Q62Q3RO2S64!sO&4!sO>SO2S65!sO&5!sO>TO2S66!sO&6!#B;$!sO8UO2S67!sO&7!}y$!sO9VO2S68!sO&8!sO>WO2S69!sO&9!sO>XO2S6:!sO&:!zO$!sO91Q3XO1S6;O2S6<!sW&<!uK>1Q6;O1S6=O2S6>!sW&>!tY>1Q6=O1S6?O2S6@!sW&@Q5@!sW>?O1S6AO2S6B!sW&B!sWAAO1S6CO2S6D!sW&D!sWACO1S6EO2S6F!sW&F!sWAEO1S6GO2S6H!sW&H!sWAGO1S6IO2S6J!sW&J!sWAIO1S6KO2S6L!sW&L!vuAKO1S6MO2S6N!sW&N!xX@6MO1S6OO2S6P!sW&P!{N>1Q6OO1S6!|y$R!sW&RQ5G!sW$!$$E6!s$9S6SeQ6Seg01JdQ62Q2rQ4jg01KnS6TQ2qO2S6UQ4mQ!s4$Q3QQ4sO4S6VQ2rQ!s@0R!s@&W!s@4S!s@&X!s@4TQ4}O4S6Y!s@4UQ52O4S6Z!s@4V!s@&[!s@4W!s@&\!s@4XQ1pO4S6]!s@36;!tP&^!s@4=!st&_!s@4?Q5@O4S6`!s@4A!s@&a!s@4C!s@&b!s@4E!s@&c!s@4G!s@&d!s@4I!s@&e!s@4K!u+&f!s@4M!uz&g!s@4O!wf&h!s@4QQ5GO4S6iQ2tQ6UO1S6jO3!s$IS6kO2S6leQ6lQ4EQ!#\E+OQ!$QdAQ32f0O8S6m!{@&m!{@&S6ni2A1xpB112A!sv$!s|O!$AC$!t%%o!t%&o!t%+p!s|%S6q!t#T3!sz%r!sz&r!#DN%S6s!sz't!szT4!sz%u!sz&uQ1CQ4pO1S6v!t&%w!t&'x!t&T5!t&%y!t&&y!uz+z!sz'{!szT6!sz%|!sz&|!#5E%!sw'}!swT7!sw%~!sw&~!ts'7!#C@$AS71!$%0$7!s<$3O2S74O2S75O2S76O2!#o|$LMS77!t0$f0O2S78Q6nepB012AQ4EQ6qQ76Q2qQ78Q6p!s?/tQ75!si%Mf!tk$f0O2Q6s!sJ/xQ74!sJ%Nn!u2$!sJ%w!sJ/{Q73!t/$7!uO$!sH%z!sH/}Q7!t{&PG!$iC%!v7=f0O8!sb,!uz$!t+%g01Qd!#F?%0O2Q70!t2'!#Cj2!wQ2g01S8S79Q2pfl!#CS-7:!}@%3S7;!wL%7;!wL&!}8979Q7:!|v-3S7!#@F%7<!s_G3!sZ%=!sZ&=!|V&!sZ@4!sZ%!#@}%7>Q!|-%!sZ@5!sZ%?!sZ&?!tjG6!sZ%!#A\%7@!{F0!sZ:7!sZ%A!sZ&A!t61!#==2S7BeQ7Beg01T>Q2pfk!wS-!#:r32Q5G!s=6!wB%!sB93Q2@!s=64Q6v!s=65!sk96Q1p!s=67!sT%!#8n32S7CeQ7CQ1Fg01UHQ24fkQ7:Q2t!#?P$VRS7DQ2CO2O1S7EO4S7FeQ7Fg01WYp,2fxQ24g01XfS7GQ3EQ2rQ2CQ2F!s/-tQ2C!$Kd%7HQ2tQ1>Q4kO1O1S7IQ4nQ6kQ7EfmQ2uQ2v!vq%Q28Q29flQ2:g01Z?Q3ZQ2;O1S7JQ2rQ4kQ30!vj%!s4,!$ST%!s9'4h!sB-4!sP05!s406!s407!s408!s409!s40:!t9,_!s/'a!sF'Z!$3S%!%Tz%7K!sa,Y!sJ,2@!sx0!s41A!s40B!s40C!tJ,e!s=-E!sK0F!to530Q3H!s=,f!s=-J!s=,g!s=-L!sy0M!s40N!s40O!s40PO1!y\$k!$j[L!s$;S7LQ2tg01[IS7MO1Q31Q6Q!t<%6UQ!#Fm'!#F\'!#FK'!#F:'!#F%'!#Ep'!#E_'!#EN'!#E='!#E+'!#Ds'!#Db'!#DQ'!#D@'!#D/'!#Cv'!#Ce'!#CT'!#CC'6i!s/&!#30/@!#30=!sB73!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=%!#KOL!s$cQ2tQ7D!#3r%jQ7DQ7DO2!s6%!s>-!s%&kQ2qO2Q6TO2Q4kO2O1O9S7NQ4CQ3}!#;8$\PS7OQ3d!$_9$2S7PQ4mQ!s9,Q!sU$O4S7QO2Q1@Q7Pg01]ZQ24Q!#;I$3~Q7HQ7Ig01^\Q28!#;%$g01_iQ2qQ2uO2Q7EO5Q!$`F&8Q7QO3dQ40g01`IS7RQ16f0O1Q16f1!$}g$1@Q16f2O1f1f0!%0H$2qg01`gS7Sf3f2O2Q!s/$1O2O3S7T!#du$!sN%Q7S!%g+$!s/%0O2!%12%6f3O1!sA$!$dF%S7UQ7T!sB&4O1!t$$!sB&g01aQf2!tO%f0n20010!s#$12!s-%0i2B2b!$<h$Bi2C2b!$lc$Ci2D1n!s1$DS7VQ!uW47UpB112B!s+$C!s+$DS7Wf0Q1;Q29Q1HQ28O1S7XQ3}!vc$8!wC%!uR$!sK%!uT$Q1;Q7XO2O3dO4i2E1HpB212Ef4f3!u1&L!%-p-g01b5S7YQ2pfn!#H+/Zg01c;Q7NO1S7[!w:%?Q2B!tD$CQ!%k@$1d@g01eIQ4ng01fRO2Q7[O2O2Q2FO3S7\!$\a%!%/<$p!%/<4!tQ%gVS7]Q24fmQ7ZQ7NO4!%0X1nQ29fm!%0X2!$^;$!tx$h[!tx&^O2O1g01i^S7_Q7Zfmg01jf!sD&`O!%n^&!#FS$!wY$1O!%;A0!v+%o!v+0aQ!uz0!uO2q!uO8Q!uJ%nQ7a!uJ7oQ29fn!uJ:aQ!u@%Q7_Q7afnQ!u1:!%4+=pQ29fo!%4+5o!%4+Br!%:kD!vG-q!vG0b!vG@s!vG?pQ7b!vG7qQ29fp!vG:b!vG/bfp!vG5!tx,r!tx0cQ7[f1!tx51A!#3L$Q1Aft!t~?qQ7c!t~7rQ29fq!t~11!t~'c!t~/cfq!t~3!x?>tQ29fs!x?6s!x?Cv!x?D!v?%t!#O9-7[f3!x66IQ1Afw!v6?tQ2pfu!w20d!vF7uQ29ft!uF14!vF'd!vF/dft!vF4!w|57!w|'x!tl?uQ2pfv!tl0e!tl7vQ29fu!tl15!tl'e!tl/efu!tl1!x2>xQ29fw!x26w!x2Czf1O2S7f!x5@!v029!#;:$f!v&;xQ2pfy!v&0g!v&7yQ29fx!u+18!v&'g!v&/gfx!v&2!t;+yQ2pfz!t;0h!t;7zQ29fy!t;19!t;'h!t;/hfy!t;/!w=>|Q29f{!w=6{!w=C~!|IE!uT${Q2pf|!|N0!uQ5}Q29f|!tU1<!$u1+}!v;0i!ua/if|!ua1!s~0~Q29f}!sB$S7j!s=+=Q1H!#V4%k!sE&O3S7lf0!#_a%!sl%!sX3!t[%~!t[0mQ7J!t[+mf}Q2tQ7MO1!t`:p+01@Q29f~!uc1>Q7k!s:&!vr'ef0O1Q7lQ7VQ!#A$'<Q7k!#@x&;!#@x2<!#@x+k!#@x%!#@s$!{_'B!sM$;!#Zs$kj!s4%O2dO3Q7kO3g01lMS7nQ1!t5$1<!u25BQ29p+01A!vr&o!u8+@f0!s?,O3i2F1b!vl$Ff1Q2<f0O6!su5A!su&@!v+1?Q2<!s=,!tg%k!{%:p+01C!sm&B!{/5!s=,!{2=p+01E!{5?f@Q4E!y''!ui-!t-&A!t-/=f@!%E+,@O3S7p!tA1J!tA&D!tA5S7q!|I$4EQ7pQ7qQ!$vS$!#4f'@!%&t$7r!%$0$7s!sD3OO2S7t!%&w/7u!sK3SO2S7vQ1HQ7KO1S7wO3S7x!sL3]O2S7y!%&a$7z!uR$L!sJ3fO2S7{!%&g$7|!sD221O2S7}!ty&~!s_0kO2S80!%'&$81O2S82O2S83O2S84O2S85O2S86O2S87!#|:%!sd-uO2S88!%'J$89!sA0wO2S8:!~>$@O1S8;O3S8<!$o5$7sQ87Q!{F%!wI%B!&4+%<!sj%f0!%Vg$!zu$S8=f|Q7rf8Q1G!}&$CQ2DQ1GQ2rQ2BQ!%KY%BQ1wQ2tQ2B!#cQ%8>!#B=$O6!tB$uQ86!tB3O!tB2!wt,!|@&xQ7tf8Q1O!tF-OQ!t$2xQ85g01mES8?Q1<Q!xA%45Q2p!{\&!#4V+8@g01mcS8AQ7L!xp$!#4c$w!&#P$1Q3}!si$!v]$BO6Q7x!u'&7w!ty/7w!tr'Q8B!w?&7w!s=$eQ!%wW$SO2f0O6i2G1ApB212G!t|$zQ84!u~3]!u~2b!uw+lQ7yf8Q1]!uw-]!uw22LQ83!sy3X!sy2[!sy+pQ2Kf8Q1X!sy-X!vr3|Q82!sy3f!sy2i!sy+hQ7{f8Q1f!sy-f!sy3~Q81!sy221O2Q8=fSQ7}f8Q21!sf,21!sf/!tX2k!tX2o!tX+dQ80f8Q1k!tX-k!sp-!#sP14EQ89Q8<!t/3u!t/2U!t/+\Q88f8Q1u!t/-u!ty/!zB%!}1%45Q8@Q!z&&w!z&&8;f<Q1w!z&+8;O2S8CO6!tV,8;!tL/8;!z&,C!z&&8;!s=$eQ2Mf0!$J#%G!uI$7pe!#6e$f:f1g01nhf1Q8>Q2EQ40f0O5O2i2H2Hr!sy$H!s+$0!v,%i2I3Hms!ss$I!#;x$i2J4__rc!s4$J!sS$Ii2K4Hinv!s4$Kf1f0O2n211100001012!#XC%!sF$Ei2L3Hf!t<%L!sSEM2H!&AV$M!sRC!s+$1!sL'0!sL-12A000i2N1e!u-$Ni2O4Hsok!s4$Oi2P3Hfb!s3$Pi2Q3Hv!s3%Qi2R5Hpin!uy%Ri2S4Hsc!%NT$Si2T3Hs!v$%Ti2U2H!t+%Ui2V3Hml!s3$Vi2W4Htt'!s4$Wi2X4Hsp!s4%Xi2Y2_!w8%Yi2Z3HS'!s3$Z!u;7!ua%i2[3HL!sf%[i2\3P2!#<z$\i2]3P15!s3$]!sg+0!vv;^3P14!s3$^!wKE_3P1!z1%_!ti=!sS'`3P16!s3$`!t$Ea2P!u6%a!t#Eb3P2!t#%b!t#Ec3P2!uV%c!sSEd3P1!$GF$d!sSEe3P1!u&%e!u&Ef3P1!#`a$f!sSEg3P1!s3%g!xp?h3HR!sM%hi2i1m!s1$ii2j4regs!s4$jo").
Qed.

Goal True. idtac "h2_entry OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma o3_blk : forall regs m1 m DL OL bits h,
  GI m1 m DL OL -> 1 <= bits <= ML -> 0 <= h <= 573 ->
  O3REGS regs bits h ->
  let n := arr_get BC bits in
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x780)) : word) m s6u_rom)
           (mkst R (if n =? 0 then ((waddr! (AddrU.f_build_tree + 0x778)) : word) else ((waddr! (AddrU.f_build_tree + 0x79c)) : word)) m s6u_rom)
    /\ (if n =? 0 then O3REGS R bits h else I3REGS R bits n h)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HK HLb HS8 Hmc Hsp LFC RFC.
  intros regs m1 m DL OL bits h HG Hbits Hh HR0.
  openGI HG HC RDL LDL RBC LBC ROL RSL. open_ciT HC.
  destruct HR0 as ((P10 & P11 & P12 & P24 & P19 & P26 & P22 & P2) & P13 & P14).
  pose proof ml_range as Hml.
  assert (Vb : pb BC bits = arr_get BC bits) by (apply (pb_get BC); [intros q Hq; apply RBC; rewrite <- LBC; exact Hq | rewrite LBC; lia]).
  pose proof (RBC bits ltac:(lia)) as Rb.
  cbv zeta. destruct (Z.eqb_spec (arr_get BC bits) 0) as [Cz|Cz].
  - run 20%nat [false] NoReads O3P [S; T; SP; E; h; MC; K - 1; bits; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL HP DP BC.
    all: dbg_left.
    exists R. split; [exact Hms|]. split; [oregs HR Hfr | fr_weak Hfr].
  - run 20%nat [true] NoReads O3P [S; T; SP; E; h; MC; K - 1; bits; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL HP DP BC.
    all: dbg_left.
    exists R. split; [exact Hms|]. split; [oregs HR Hfr | fr_weak Hfr].
Qed.

Goal True. idtac "o3_blk OK". exact I. Qed.

(* [comment removed for export] *)
Lemma l3_blk : forall regs m bits h,
  1 <= bits <= ML -> 0 <= h <= 573 -> O3REGS regs bits h ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x778)) : word) m s6u_rom)
           (mkst R (if bits - 1 =? 0 then ((waddr! (AddrU.f_build_tree + 0x804)) : word) else ((waddr! (AddrU.f_build_tree + 0x780)) : word)) m s6u_rom)
    /\ (if bits - 1 =? 0 then GCR R else O3REGS R (bits - 1) h)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using BC DP FC HK HLb HP Hmc Hsp.
  ltac2:(KReplay.run1z (kr_t_BuildTree6u_9 ()) [] "#'fMp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&8O1O1O1pB1!ta%WUS1?Q1?g005=S1@g00I4S1Ag007WS1B!t;$f1O2S1CQ1Af1g00;FS1Dp,1tO1O2O2Q1@Q!sW$IPS1E!sR%F!sR$Q1BQ11!u%$1!s%-!u%$G!tW%O1S1H!s,%IO2O2g00C5S1Jf5f3f2O3Q1@g0204S1Kf6O1!s5$05XS1L!uS%62S1Mf6g0074S1NQ15!tC1!vI&OO1S1PO1S1Qg0085S1RO3S1S!t?$8QS1Tf4O1O3Q!s~$Q1Mf6Q!st,!u6+!st&U!s,%VQ!sl%WO2Q1Tf3O1O3!sw$><S1XQ1=!s%$@g00>VS1Yg00?ZS1Zg00@gS1[p,2fxf8!t6$;!t6'!t9+!s2+!s//!sA/!y@$\O1S1]!vi'O1S1^!s/'_!s<,O1S1`!t{&af7g00AiS1bO5Q!tT'0g00DXS1c!vt$21SS1dg00<eS1ef6Q!xv&O2S1fQ1EO2S1g!u-4!tn/!s/%^!tQ/!tW'h!tW&i!uo7!s+%!u12j!sX&kn010!s#$20000f7Q1bO5!y:$Q1cp-0Q1gg0220S1lp,1Sp,2spp,1tf0O4S1mQ1Jf0Q1ff5O3!sq1!|+$5O1S1n!xp$cg00E8S1o!v7$F@S1p!xG$GQS1qO3S1r!y?,2!{X%sQ1Mf:f1O2O3!|l%i201rpB1120O2O2i211RpB0121O2f0Q1Kf8!{7$!sq,9!z2-!xH$t!up&u!yx$g009VS1vp,1Sg00:3S1w!}='S1xO1S1y!v+&!sx71!yJ&zO1S1{!t$&|!t$$p,2MC!{f%!sc:2Q!|R%}O1S1~!sc%20!sc$!sF'!}}%2!s'$2!sqA}!sQ%3!sn&4!sn&!uP$!yh1!y02zO1S25O1S26!si%7!y?-28O2O1S29!u{A1Q17O1S2:!s[%;!tS&<!tSC!tP$25O!{832=!tE%>!ujAPO1S2?O1S2@!t@&A!t@=!~G-26O1S2B!tC3C!tC%D!tCA!vN$EO1S2F!tC&GO2Q!y=%!sY:!#5:$2H!sV&I!ts&e!|\$!tt02?!t],JO2S2KO1S2LO3O2!s$,!tl0:Q1S!#6'$8!#6l0:Q!#6D&7!#6D$Q!#6?,Q1YQ1Z!#4Z'<Q1af;Q!#4n0Q1c!sq$dQ1ef:!#4_,2M!#4_$2NQ1iQ!#3J3;!#3J32NQ!#31&2Mf9!#314nQ!~],!~T$>!~T/!~O,!~J'!s>%f0!ud,;Q!~0%!}d3<Q!}F@<Q!}$$!|k4<Q!|P$!{^4<Q!{;$!zW4<Q!z9$!yR4<Q!y46<Q!xq$!xE@=!u-A=!u-:=!u-:=!u-:=!u-:=!u-7=!u-7!s]0>!zK+<!zK1>!zK+;!zKD@Q1af?!zK?>!zK/O!zK&P!zK8?!zK5P!zK,Of=!zKFBf!t7$Q!zNO?!x-A@!x-$S2R!x1$S2S!sD34O2S2T!x7$S2U!sD3<O2S2V!x=$S2W!sD3AO2S2X!xC$S2Y!sD3GO2S2Z!xI$S2[!sA0IO2S2\!xO$S2]O2S2^O2S2_O2S2`O2S2aO2S2b!sx0A!zH:A!zH:A!zH:A!zH:A!zH7A!zH5!s[0B!zF+@!zF1B!zF+?!zFDDQ1afC!zF?B!zF/c!zF&d!zF8C!zF5d!zF,cfA!zFFF!#5kRC!wb:D!wb:D!wb:D!wb:D!wb7D!wbBE!tK:E!tK:E!tK:E!tK7E!tK3!sY0F!y,+D!y,1F!y,+C!y,DHQ1afG!y,?F!y,/e!y,&f!y,8G!y,5f!y,,efE!y,FJ!y,SG!wH:H!wH:H!wH:H!wH7H!wH@I!t1:I!t1:I!t17I!t11!sW0J!xQ+H!xQ1J!xQ+G!xQDLQ1afK!xQ?J!xQ/g!xQ&h!xQ8K!xQ5h!xQ,gfI!xQFN!xQSK!w-:L!w-:L!w-7L!w->M!so:M!so7M!so/!sU0N!wu+L!wu1N!wu+K!wuDPQ1afO!wu?N!wu/i!wu&j!wu8O!wu5j!wu,ifM!wuFR!wuSO!vl:P!vl7P!vl<Q!sU7Q!sU,!sS0R!wA+P!wA1R!wA+O!wADTQ1afS!wA?R!wA/k!wA&l!wA8S!wA5l!wA,kfQ!wAFV!wASS!vR7T!vR:U!vR+S!vR1U!vR+R!vR'!s]-V!s]+T!s]1V!s]+!sv&!w/<XQ1afW!w/?V!w//m!w/&n!w/8W!w/5n!w/,mfU!w/FZ!w/A!w%/X!uu+V!uu1Y!uu+!s?$p,3HLbg00H1p,1F!#\^$1pp,3PBLO4!t|$@Q1AQ1Ep,1SO2S2o!s5$!#Z]&InO2S2pg00=BS2qQ2H!#WG,1Q1UO1S2r!#Sd$sO1S2tO2S2uO2O2S2v!t-/g00K7S2wp,1pO1O2!t5%Q!s7'!ta&2S2xQ!sf%!#bs$LEQ1AQ2pQ!s`12x!t~%!sM+_S2yp,1F!#WO1!#bT$2!s5$8O1S2z!wj%!sS8!#X#0!#Wt&S2{!#Wy'2Q2H!sgA1Q!sU01B!#Zf%|O3!sZ'!ui2!#O`,S2}!zo>]Q1af\!zo?[!zo/~!zo%30!zo8\!zo430!zo,~fZ!zoF_!zoD2vQ2}p,3Hsp!xw'!w12!#k$'O1S31p,2spO2S32Q1A!#Zj$2uO2S33O2p,3Htt!sm41!#[$-34Q!#bL,35!sT'v!s=+g00=_S36Q2|g00MiS37!#m;-!#]u71Q2E!tu,!t9'8!#4A%A!w;'Q!sq,Q1A!s4+Q1IO2S39!xO$3:O2g00O=!sB'!sg+UO1Q!#no+S3;!s?$!s7&Q1BQ2rO1S3<O!#n>$PQ!sh02;g00QhS3=!sh,>!tT$!t8+BQ1HO1S3?O2S3@O2g023?Q1efa!yL-3A!yL$g023aS3B!x]$?Q!s<%3Q1d!s1&!vJ$!z1$b!sc,!s?$Q1cQ!s^+1efc!sF1!#77>hQ1afg!{F8f2!{'8g!{'3f2!{&+1eff!tJ,fe!{6Fj!{6B1!uM,d!uM2S3Cg00SBS3Dg00ScS3Eg00TlS3FQ1Zffg00V3S3Gfgg00W8S3H!#t}$X3S3IQ1?p,1SQ!s0$Q1x!s/&2K!s/&!x2+!s5$fd!s-%p,2MC!sZ'ep,1K!x6/J!sS&e!sH'E!s/~!s/'g00XSS3KQ1!#Ub$!s$8S3L!s93g00Y3S3M!s0$Z;S3Np,1tp,2FC!s''HPp,2DPp,2BCO6S3Og00[JS3PO4S3QO3S3Rg00\OS3Sg011dS3Tg00]XS3Ug024D!v:$:O1S3Vg01<oS3Wg00^JS3Xg00_SS3YQ!s%~!s%9g00`2S3Z!#3W$[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3eO1S3fO1S3gO1S3hO1S3iO1S3jO1S3kO1S3lO1S3mO1S3nO1S3oO1S3pO1S3qO1S3rO1S3sO1S3tO1S3uO1S3vO1S3wO1S3xO1S3yO1S3zO1S3{O1S3|O1S3}O1S3~O1S40O1S41O1S42g00`QS43g018RS44!zI%1O2S45O2S46Q43Q1EO1O4S47Q3KQ3EO1g01lMS48!yW$vfeQ!s_'2S49!s;$LQ1?f0!|t%4:i221z!}H$2g00aZQ2HQ2tO2g00bBS4;Q1EQ2H!#?E%E!sA$Q!s<&u!#F'&!s+%!sH'HO2S4<g00b^S4=g00c:!s{%f1O3pB0000i232Ha!tD$3Q4<Q4=!sc'!sz/123g00c^!~&$2zO2Q!#B'%E!s4%!#A=&dOS4>!sK+!tc3Ri246__sat9pB2124i257!s6$10!s7$5i26!s7&1!s7$6S4?Q4=p-0Q1?Q3Kg00doS4@O1g00e[S4AQ!s3&f;S4BQ1?f!v}$Cg00fYS4D!}e$g00g7S4Eg00g[S4F!s;'hFS4Gg00heS4HQ4Hg00iES4Ig00jIS4JQ!sQ&Q4GQ!sG$Q!sB%mS4KQ1?g01EhS4L!#5E$lbS4M!xD$3O2S4Ng00kXS4O!s9$!#4k'4PO3S4Qg00oOS4RQ!sF&EO2S4SO4g00mES4TO7S4Ug00nIS4VQ4HO1Q4E!t]:ieS4W!sB7Q!u89Q!u3$Q4Pg00l;S4XQ4NO4Q!tC%Yg00meS4Z!s`7f3O6S4[O7S4\Q!tf+!t3>g01AJS4]!t>$N!uc&!{l+O3S4^Q4RQ4S!tN+_O8O8g0106!s|,IO2S4`g010Xf0f2g011JS4aQ1cQ3TO2S4b!|X$cg012Df0f2O2Q3TO3dg013!yO$1Ef1O3O4S4ci274__ff!yu$7i288__varmap!s8$8i295__wit!s5$9i2:4__x1!|/$:i2;4__p!s4%;!zT&!#<#'0!#<#24dQ1@Q1Cf2O2S4e!sP'vf2!~i/f!sS&g!|;/!}&$:!s+$;f0Q1Afg!#Ay,fgf2feO4S4hi2<7__arith!u$$<i2=;liafast_de!uL%=Q4>Q49Q!#LT$3VO2S4iO2S4jg025MS4kQ49Q4iQ!||1!|j$Q!|r&Q4CQ!|^&!zJ:Q4UQ!zlAQ!yN/!zrWSQ4XQ4^!yE&!sSB^g01BPS4lg01AmS4m!s<$!zB$!#5p$nQ1;O3!ss&O7S4oO8O8Q4`Q4c!y6%!y&%!xy%!xq%!xi04dQ4e!#Om'Q4f!#78$4fQ4i!#5U2!x@/Q4!ws&!wd%O3O6!y3&4j!x|&p!yE&g014ES4qQ3QQ46O2Q!s1&!#9f%!|S$reQ!#Bj%!sA$7O4eg019\Q3EQ3RO2S4sO6g01:=S4t!sN+3IQ3EQ!#:M+O3S4uO4S4veQ4vg01;ES4w!sj$!t'$gQ3GfhQ3H!y3$I!#C`Q!#C3%!#C`-!#CO'fQ!#An4Q3MO3Q3OQ3PO4S4xO3S4yQ4uf0O4Q!u<%gQ4xQ!u%%zeQ4zg01<TS4{!#V1+iQ1uO2S4|!#~%4iQ1|O2S4}!#vt-S4~!sK220O2S50!#vw$51!sD34O2S5!#j;$S5!t/32<O2S54!#vw$55!sD3AO2S56!#vw$57!sD3GO2S58!#vw$59!sD3IO2S5:!#vz$5;!uO3SO2S5<Q1Tfg!uL$5=!sH3WO2S5>Q1Tff!sH%?Q4=O2S5@O2S5!th$BO2S5CO2S5DO2S5EO2S5FO2S5GO2f]Q4{Q4~Q5GfYQ4{Q51Q5FfU!s1$3Q5EfQ!s1$5Q5DfM!s1$7Q5CfI!s1$9Q5BfE!s1$;Q5AfD!s1$=Q5@f@!s1$?Q4=f?Q1RO4!s$5!uA,4|Q1T!{v$Gfi!zV[f!zV>g!zVD5HQ3XQ3zO1S5IO2O1S5J!z#/!yu$Q4qQ!sO&~O1S5KO2O!#}y/50!sL,43Q21O1S5L!sL42!sr-W!su$yO1S5M!sZ$8O1O2S5N!s\44!s\0!sT&=!sT%O!sT46!sT7C!sT%P!sT48Q!ue15:!ue1{O1S5Q!s]4<!ue-2!sD4>!sj1}O1S5R!sL&4=!#\@+!s$,S5SeQ5Seg01>8Q5HfiQ3Ig01?AS5T!#6B$?aS5UO2S5Vg01@jS5WQ1?Q5UQ1tQ5IO4Q3IQ5VQ!s=,{Q5K!s=6~Q5L!s=523Q5N!s=6;Q5O!s=6@Q5P!s=6F!tX82HQ5Q!tX6QQ42!s=6VQ5RO4Q3KQ5V!#Q_8S5XO3S5YeS5ZQ5!}u$1@Q2oQ4;!$<$=!s%~!s%a!$>D$5[!#]\35\!s93!s$qS5]O1S5^O2S5_O2S5`!{'$!#>K&1xO2S5aQ4;Q1xQ!sM%bO2S5c!sM02KO2S5dQ4;Q2K!sM&eO2S5f!sM0!#^;,5gQ4;!#^;0!v$%!#`c&!$AO$!ts'hO1S5iO2S5jO2S5k!s}/fgO2S5lQ4;fg!so&5h!s]%mO2S5nO2S5o!sX/!#;q$2S5p!yE$2MCQ!sQ%qO2S5r!u&1JO2S5s!t|$J!sM&tO2S5u!tR0hO2S5vQ4;fh!tR$9O1S5wO2S5!v`$y!vt1EO2S5z!#RV%!uN%{O2S5|!sM&!sB,!t>$}O2S5~!sB3!ua&]!ua$60O2S61O2S62Q1@Q!s+A!ss5!tz$63O2S64!sB4^O2S65O2S66!tS65\O1S67O2S68O2S69!#<t$6:O2S6;O2S6<O2S6!s:$>O2S6?O2S6@O2S6AO2S6BO2S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6KO2S6LQ4{Q2oQ5_!#Ibb!#I5\!#P|'6MQ4[O7!#J1'6M!#HLHS6N!#N:&!y['0O2f1O2Q1F!#H<4S6Of!#Xa$!#oy:!$KL-O1S6PO2!#kc$6Qp,1Sf>O3!#H~-!vYz[!v\B!#SM06PO2O3!vo$!#LG$nQ10Q2sO1O3S6R!w&+S!w#-!t-ANQ4l!t'&!zv%T!#M1&!#M&N1@f1!w3%f0Q!vh+O2Q4;f1!t#$!#R@72o!w07O4S6!#E+$cQ6K!s/$aQ5b!wG+!tB'?Q3IQ4@g015JS6Vg0166S6W!#>:$6_S6X!sJ$[O2S6YQ!s?$Q!s:&YQ3ZO1O2!s6'ZO2S6ZO3S6[O3g0190S6\O2!xV'O3S6]!x['g01C7S6^!v]$BQ1?f2O2S6_f!s@$US6`!w3$O4!|\x!wp$34O2!xs$!#\j$!$Of%2S6a!xp+bQ!#Zm94O6S6c!y6/!tlP6M!t#;5O6S6d!z7L!~u%!{E'6aO3S6e!u5+f!#TCDi2>4__x!#o5$>!zM%i2?4__p!s:%?!yB0!#3<$34f1O2f!$3r&Ff4!#e1'1vf2f3O2S6g!#Ts;>!zy%!s+$?f0Q6QQ3:!#w2'!{3$;f>O6!#3?7!t]1!z|&Q6V!zY1\O2S6hQ!{-'D3S6i!s1&\Q1?Q2|O2S6jQ6YO3Q6[O3O3Q!zj1!#4D'!zb%6_f!s1'!zm%!uZ$kf3Q!zh+S6l!zm\6d!{/Y!xh$6ag01EEQ!#ZB+|O2!{='4O2S6m!uW$4X!{`'8O2!y;+n!tHYPQ4XQ6m!sm+o!{8;6O6S6pO7O7!|=\!t$:7O6S6qQ!#7NL6eQ4lQ!#7C'S6r!#]LI>i2@4__x3!s4$@!#7\%!|,$i2A4__p!s@%A!z_61@f3!#<\&vf1Q36Q2|f!$BQ$!#~m4!#5]$sf4O!$Bs&f6!sa+!#8b0Q6g!#8c0!|t7@!|z/!s+$Af0Q2oQ39Q35!$#u,!}438!#9C0Q4{Q5fQ6J!s/$dQ5e!#A<~!#A<:!z|%1!#7^%!#AD&!#AA0!#6/F!#ag$!#>N&2JO2O3S6t!#=KXQ1AQ31!#A~+!#5^$ef1!t#$S6u!#=N933!$kl%3Hsp!#A]~!#A]KN!~2$!#A7&!|dLt!|d0!#A%Vf0!{=/u!#@z<32!vR<O4S6v!z\$kQ6!#^m$gQ5j!ze~!zeA2;!ze@!#I$J!y}02;!#H}?f0Q3@!#R>'f9!yk~!ykR!}p&?O2S6w!yvR!#H+/i!#:X'!y~Z3?!#Gy,i!y};>!vd<O4S6x!yt$oQ6H!s/$lQ5n!v{%Q6NQ!#MI%fiQ1IO2fifg!wM~!wMX1I!vc,7S6y!wMVmO2S6z!#<6'{!wSZ!%%/$S6|!wV&m!wV:!#Q`$i!vm7O4S6}!wM$rQ6G!s/$pQ5q!wV2!#Yh&!#[S+!s6$p,3Hmc!sw1S6~!#M;5!#L$+!#D?&!s+/_f2!#D6,70!s5/f1Q!#L;b6c!waB!#Cq$8O2S71Q4XQ!|r+S72!#Kk\d!y#G71!t9+3!#55-{!#B9J!#B'-!#K21f2!%/r$!}j&1@f4!y?$!#At%4;f2!yJ1!#K-@5p!~7/!xo$f9!xq&!#K3/!#@}%uQ6F!s/$sQ5t!}mc\!#@/OQ!#?q\!#Dw&!#8w%S74!#?y-!$/v+75!|{<!$>5$IO2p,1Kp,2HK!#4qo!#3xKQQ4lQ!#3m'!v&P6|Q4;Q75!#3Z@!v'%p,1K!ub<O4S76!xt$yQ6!#vy$vQ5x!x}m!#>GQ74!#>9:1Afj!$Ic-77fjfh!#53178!#5p%1!$,}b!#8zKw!#P{+79!ubC!sd$d!#8]%w!x%1f0fjf!zt$!}a4|Q6!#{R$zQ5{g01F!tU$1Ag01G9!s1,nO3Q1EO4S7:Q4ag01HSg01I9O2S7;!sq&~Q6C!sq'}Q7:Q7;O4S7<Q4{Q62Q6B!sC&61!sC,=!sC'AQ!s2,@!s2-?!s2->!s2-=!s2&5~Q6<Q!t3&4Q6;!t3'3!t3'!s@$6Q6:!s@'5!s@09Q4=!s@'8!s@+!#~F8O4O4S7>O!#~]6!#g<%g01I_S7?Q3Gfj!#~_ZgQ!#~_<h!#~_C7@Q3yO2S7A!#J5$7AQ5^!#8V%!tv+Q7?Q7@Q3zO2S7B!sO&B!sO>{O2S7C!sO&C!sO>|O2S7D!sO&D!#EO$!sO8}O2S7E!sO&!#pK$!sO9~O2S7F!sO&F!sO=40O2S7G!sO&G!sO>!~D$H!sO&H!|x%!tI8YQ41O1S7IO2S7J!sW&J!uK>YQ7IO1S7KO2S7L!sW&L!uS>YQ7KO1S7MO2S7N!sW&NQ60!sW>MO1S7OO2S7P!sW&P!sWAOO1S7QO2S7R!sW&R!sWAQO1S7SO2S7T!sW&T!sWASO1S7UO2S7V!sW&V!sWAUO1S7WO2S7X!sW&X!sWAWO1S7YO2S7Z!sW&Z!vuAYO1S7[O2S7\!sW&\!xX@7[O1S7]O2S7^!sW&^!{N>YQ7]O1S7_O2S7`!sW&`Q67!sW$!$+d8!s$7S7aeQ7aeg01Jd!t$$IQ5Tg01KnS7bQ1?O2S7cQ5WQ!s4$Q3yQ5^O4S7dQ3IQ!s@0z!s@&e!s@4{!s@&f!s@4|Q5iO4S7g!s@4}Q5mO4S7h!s@4~!s@&i!s@340!s@&j!s@41Q5wO4S7k!s@37I!tP&l!s@4K!st&m!s@4MQ60O4S7n!s@4O!s@&o!s@4Q!s@&p!s@4S!s@&q!s@4U!s@&r!s@4W!s@&s!s@4Y!u+&t!s@4[!uz&u!s@4]!wf&v!s@4_Q67O4S7wQ3KQ7cO1S7xO3!s$IS7yO2S7zeQ7zQ4{Q!#Fi+EQ!$ZsAQ3Zf0O8S7{!{@&{!{@&S7|i2B1xpB112B!sv$!s|O!#uQ$!t%%}!t%&}!t%+~!s|%S80!t#T[!sz$81!sz%81!#S%&82!sz'3!szT\!sz%4!sz&4Q1BQ5[O1S85!t&%6!t&'7!t&T]!t&%8!t&&8!uz'89!sz':!szT^!sz%;!sz&;!#5E%!sw'<!swT_!sw%=!sw&=!ts+>!sz'?!$+m$8@O2S8AO2S8BO2S8CO2S8DO2!#sA$LMS8E!t0$f0O2S8FQ7|epB012BQ4{Q80Q8DQ1?Q8FQ7~!s?/3Q8C!si%Mf!tk$f0O2Q82!sJ/7Q8B!sJ%Nn!u2$!sJ%6!sJ/:Q8A!t/$E!uO$!sH%9!sH/<Q8@!sl%PGp!$w>$!v7=f0O8!sb-!#J5&8Eg01Qd!#^=%!t2$>!t2'!#E#2!wQ2g01S8S8GQ3Gfl!#DeZiQ!#De<j!#DeC8H!~R%3S8I!x^&I!x^&!~J98GQ8H!~0-3S8!#AX%8J!s_G[!sZ%K!sZ&!#S?$!sZB\!sZ%!#B7%8LQ!}@%!sZ@]!sZ%M!sZ&M!tjG^!sZ%!#Bn%8N!|X0!sZ:_!sZ%O!sZ&O!t61!#>O2S8PeQ8Peg01T>Q3Gfk!xe[h!xe>i!xeCQ!#=r2ZQ67!s=6!xT%!sB9[Q1I!s=6\Q85!s=6]!sk9^Q5w!s=6!#;E$Q!#;:32S8QeS8RQ8QQ1Rg01UHQ1Zfk!wP$K!#Aw$VRS8SQ1cO2O1S8TO4S8UeS8VQ8Ug01WYS8Wp,2fxQ1Zg01XfS8XQ3c!vX$cQ3TQ3KQ1cO1O3S8Y!s3$>Q5!%e]$8ZQ5XQ7yQ8Tfm!wxUj!wx>k!wx6S8[Q3M!wy%Q1`Q1aflQ1bg01Z?S8\Q43Q1hO1S8]Q3IQ5UQ3X!wu%!s4,!$39%!s9'5Q!sB-\!sP0]!s40^!s40_!s40`!s40a!s40b!t9,I!s/'K!s/'L!s/&45!s8'R!sa-h!so0i!s40j!s40k!t3,O!s=-m!sK0n!tX53XQ3p!s=,N!s=-r!s=,P!s=-t!sy0u!s40v!s40w!s40xO1!zM$UO!$w#;!s$KS8^Q3Kg01[IS8!wO$YQ7_O1S8`Q!|D%!#J0'!#Iw'!#If'!#IU'!#ID'!#I3'!#Hz'!#Hi'!#HX'!#HG'!#H6'!#G}'!#Gl'!#G['!#GJ'!#G9'!#G$'!#Fo'!#F^'7w!s/&!#4#/0!#4#=!sB7[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=%!#NjL!s$cS8aQ3KQ8S!#3x%TQ8SQ8S!#;B$b!sA2!s%&UQ1?O2Q7bO2Q5U!sQ%cO9S8dQ4uQ4a!#<5$\PS8eQ4A!$k8$2S8fQ5WQ!s9,Q!sU$O4S8gO2Q1LQ8fg01]ZS8hQ1ZQ!#<C%TQ8YQ8Zg01^\Q1`!#<-$g01_iQ1?Q8[O2Q8TO5S8iQ!$lK&8Q8gO3dQ4bg01`IS8jQ16f0O1Q16f1!%tv+6f2O1f1f0O!%Aq$?g01`gS8kf3f2O2Q!s/$!$n6$8l!#j6$!sN%Q8k!%vI$!s/%0O2!sh&6f3O1!sA$!%3E%S8mQ8l!sB&4O1!%~g$!sB%g01aQf2!tO%f0n20!%4H&12!s-%0i2C2b!$C]$Ci2D2b!$w5$Di2E1n!s1$ES8nQ!uW48mpB112C!s+$D!s+$ES8of0Q1;Q1aQ1TQ1`O1S8pQ4aQ1?Q1`!wI%!uR$!sK%!uT$Q1;Q8pO2O3dO4i2F1HpB212FS8qf4f3!u4&L!%7u-g01b5S8rQ3Gfn!#ErZkQ!#@x<l!#KYDsg01c;S8tQ8dO1S8u!xR%@Q!%{z&Q!%{u$1d@S8vg01eIQ5Xg01fRO2S8wQ8!%ER%qO3S8x!$f,%!%8m$p!y%'y!#p9,0!uo%gVS8zQ1ZfmQ8sQ8dO4!%:{1nQ1afmQ1bO5S8{!%:~-TQ4qQ!u/$h[S8|!u/&}O2O1g01i^S8~Q8sfmg01jfS90!sG%91O3!%;D%!#J=$!y'$1O!%Pi0!wS%o!wS[l!wS>m!wSD92Q!wF0!vm2q!vm&93!vm2Q!vh%nQ92!vh7oQ1afn!vh%94!vh492Q!v[%Q8~Q92fnQ!vI:!%?p=pQ1afo!t1&!%?s/i!s=&!uK&m!%?+5r!%?+4S96O!%O01!we-q!we[n!we>o!weE7!we@s!we'8!we9pQ97!we7qQ1afp!vZ&9!we57!we/7fp!we5!v8,r!v8[o!v8>p!v8E:Q8uf1!v86M!#8f$Q1Mft!v>';!v>9qQ9:!v>7rQ1afq!v>&<!s=+1!v>':!v>/:fq!v>3!zu>tQ1afs!t%&=!zu1s!zuCv!zu7>!zu2!w]%t!w][q!w]>r!w]E?Q8uf3!w]86!w]'w!w]'@!w]9tQ3Gfu!u7[r!u7>s!u7EA!y#7uQ1aft!w|&B!s=+!$zq&9A!y#/Aft!y#5!v+47!v+'x!v+'C!v+9uQ3Gfv!v+[s!v+>t!v+ED!v+7vQ1afu!v+&E!s=+5!v+'D!v+/Dfu!v+1!|'>xQ1afw!t#&F!|'1w!|'Czf1O2S9G!|-3H!#7}2!wN19!wN$9GO3S9I!wH9xQ3Gfy!wH[v!wH>w!wHEJ!wH7yQ1afx!vG&K!s=+8!wH'J!wH/Jfx!wH3!uP'yQ3Gfz!uP[w!uP>x!uPEL!uP7zQ1afy!uP&M!s=+9!uP'L!uP/Lfy!uP/!yp>|Q1af{!s}&N!yp1{!ypC~!#6u6O!#6u2!vo${Q3Gf|!vo[y!vo>z!voEP!vo7}Q1af|!up&Q!s=+!%-y&3Gf}!t}[z!t}>{!t}ER!x9/Rf|!x91!u;0~Q1af}!u;&S!s=+=Q1T!#dS$9T!sE&O3S9Uf0!#qW&!sl$!sX3!um%~!um[{!um>|!umEVQ8]!um+Vf}Q3KQ8_O1O3S9W!uu8p+01@Q1af~!ux&X!uF+>Q9T!s=&!z_'ef0O1Q9UQ8nQ!#Pd'iQ9T!#P\&h!#P\2i!#P\'9T!#P\%!#PW$!{l'!&M5$h!#kZ$kjS9Y!s7%O2dO3Q9TO3Q48Q1<Q9T!sV$!u33BQ1ap+01A!u6&!xG,@f0!s?,O3i2G1b!x&$GS9[f1Q1if0O6!sx5A!sx&@!sx&\!sx+?Q1i!s@,O3g01lkS9]!~x:p+01C!ss&B!ss&^!~~0!s@,!#3%<p+0!&Vo$!#3+2_!#3++!%>R$!zP&!ux-!t1&A!t1/!&PD1@O4S9`!tE02Q!tE&D!tE7aO2f0Q4{Q9`Q9aQ4{Q2UQ2^!wl&!s_%B!&/6$1<!sx%f0Q29O!$k?$GfiQ2Tf8Q24!yK$cQ1oQ24!{J$nQ1SQ3KQ1n!zq%b!#J/$O6S9c!t7$[Q2]!t73G!t711y!t7'S9df]Q2Zf8Q2G!t:-GQ!t#,!ss3I!u+2L!u++\Q2\f8Q2I!sp-I!sp-O4S9eO4Q9`e!vk%f:f1g01nhf1Q9bQ1pQ4bf0O5O2i2H2Hr!s~$H!s+$0S9f!#}|$i2I3Hms!|1$I!|7%i2J4__r!$HV$J!sV$Ii2K4Hinv!s4$Kf1f0O2n211100001012!#\>%!sF$Fi2L3Hf!t?%L!sSEM2H!&Tq$M!sRC!z;&!sL&0!sL-12B000i2N1e!u-$Ni2O4Hsok!s4$Oi2P3Hfb!s3$Pi2Q3Hv!s3%Qi2R5Hpin!uy%Ri2S4Hsc!%^8$Si2T3Hs!v$%Ti2U2C!~/%Uf0O1g013lS9gQ3CO1Q3D!%O?$Q3SQ1qQ3UQ!%b_/9h!#ak&!xp$?Q!%bK$9gQ4:O!#_R$2!$PG`g00nkS9i!$N\9O6S9j!$[5C!$Q2+!so;_O6!%T>Sg013OS9k!#c0%9lQ4eQ4gQ!s8'!s+2!$Qp'!%T@1Q4jQ!%Xc71!$~&4hQ6[!$}O3S9m!$`92!$_e$f!s632Q70O4O4S9n!$RWB!vtF!$`I_zO2S9o!$jH,<!$ey-9p!$|#ZY!$g<F9o!$TN&9q!$ad-oO8!$`SQ!wp+9l!${>%Af2!uC%2S9rQ1@Q6s!s;$f3O2S9s!#Pw%AQ!%+i$3!%`+,9!%k'%9t!%Zq8!y]1!$`z%f0Q3;!$XS'fgf2f7fe!$`l13O6!}J$pO1e!s/$rO1!%Zf/9hO4eQ4sO6Q!%ZT3!~B,O3S9uO4S9veQ9vQ!%ZO$4yQ9!%Xx3!sM%weQ9wQ!%Ip'5`Q6LQ!%6bB!$d=,!{f8!s/%YQ6ZO3S9x!%-EM!{l'3Q6lO4!$hjD!#32:!yv@L!x{$oQ4PO3!%h>/O6S9y!|b[bQ!%590!sdQMQ6p!%,a\!ue@P!|]2zQ6!|`/!%6O$!|bP!%,B/!s+$!%,:7!%j#&2!%j#1!#6|'S9{!|x&34f2O2!%6q$!}1&!s7$6!s7,!$gh%5O2f8O!%7@,4f5O2S9|!}B:!}H7!%,V877!%7[$fj!%,O05f;f>fhO:!#8`0!{u0!uo1!{{5!%7g$]O2!s7'i!s+$jQ6hO3Q9xO3!|3Okf4!%7]/4O2f4!$r/+!|GH!{N\p!s@<!%6s;6o!z1$!%6't8O6!%6$1!s|P9z!t#;9O6!|1/r!|1Ui2V4__x4!s4$V!|?5i2W4__p!sF%W!y_<!|S+3!|S;Q1@f!&7d+f2!%72%!#d_$!%7253!|e%!#d~%f8!s^+!%7/-!sY16O2f:!#;?%|!%7E6!|yCV!}#5!s+$W!},%!%7`&fj!%7b9!}9'<!#;y/!%7f,!%03-!%%@-!$|t7!$|:0!w80!#C,4!$|@0!%AP,!#:B%!$|8N!#:L\!#Bp%\O2S9}!#:W6!~+[dQ!$|{]!#9nF}!tq&!#:~^6qQ!$}^5!#:Qu9{!$}f$!#DP$?!{q64!#:3'f8Q4;f3!%@c$Q4;f4!$~56!#9{R5pQ77Q3>fj!#^n'p,2MCf5f9fh!$~V%:!{m6uQ6FQ!$xc7!$v\&!%+i:!#K/f!#J'[6dQ!#IV/79!#IVSB!%''39lQ9r!#5n$9s!wc%3!$w_0!#H|=!wW%!$|z/fjO2!#I9/jf5f:fhO7!wO2!$tn5!$hP%Q!$a`%!$Ml$8VQ8UQ!$M9+Q!$M4-1q!$M4,9~Q!$M#0!$Ku8Q!$Kp%jO1S:0Q8^!#d=&Q8`Q!$:\,!$:L,8cO9S:1Q9uQ4aQ!$9o3!s@$O4S:!{j$LQ8fQ!$9j1!ti%!$9J/:2!$9J$Q!$5Q<Q8rQ8sQ8tQ:1O1S:3!$3}7Q8vQ8wQ:!#xE%qO3S:4Q!$3U3Q!$3P,:1!#k{'!$3<7Q8|!tA&5!#g^&8sfmQ90!s=&6O!$3,H92Q!u+0:4Q!$1O?!tg-!$1;8!t_,92fnQ!tW:!#qM5!$1#0k!$1#0!&IP%n!#>v+fmO3Q!$0n<97!uN5!$/8>!uN/!$-|7!uN-7fp!uN5!tF':Q:3!$,Z,:4Q!$,@?!tF/!$,+7!tF-:fq!tF3!vf7!$+p/k!$+p0!vf&r!vf-qO3Q!$+_69?Q:3!$'=,:4Q!$&{<9A!u@0!$%E7!u@-Aft!u@5!t4+!$%';9D!t40!$#M7!t4-Dfu!t41!vL7!$#9/k!$#90!vL&v!vL-uO3Q!#~}6:4Q!#~i<9J!u-0!#}37!u--Jfx!u-3!#}3+9L!sr0!#{U7!sr-Lfy!sr/!ux7!#{A/k!#{A0!ux&z!ux-yO3Q!#{0;9P!tl0!#yR49R!tl/Rf|!tl1!s]%!#wt2jO1S:7!#wt+:8!#wtD9VQ:0!t7$!#v@2!#v%/:7!#v%7:8!#v%/kQ:7!#v%&jO!#v%1k!#v%':7!#v%=jQ1RQ!#u|%j!#u|$:7!#u|':7Q!#u3$k!#u3,!#tq0k!#tq-Q!#tl4!#tR0k!#tR3!x:%!#s^%!%?K':9!s}$O3Q!#tGHk!#tG3Jf@!s~&@!s~/:f~O3S:;Q!#t$+!s3$!t#$!&6p,@!&9~$:<!&7v$:=!sD3|O2S:>!&:%/:?Q2bO2S:@!#3?%!sU-SO2S:AQ1TQ::!sS%B!sF0WO2S:CQ1Tf~!sE%DO2!tk$=Q:@!#s^11uO2Q9dfuQ:<f8Q1u!#sK+1u!#t=/{Q!tb$!sf3|O!#u;0!u:,!w-$GfqQ:>f8Q1|!t$-|!t$22SQ2a!#uH20!t$122!sy+mQ2Rf8Q20!#uH,0!sy3UQ2`Q!#wD%WQ2_!t,3<!t,2>!t,+eQ2Vf8Q2<!t,-<!t,3Y!#yP5A!sy2D!sy+aQ2Xf8Q2A!sy-A!sy/9e!#E]/4{Q:BQ:Dg01mE!|L$A!$'J'!t;%!$'MY~!$'M<!{F%!$'PAg01mcQ8^!zD$O2O1Q!'G%$!sb$!&OB+1S:Ef<Q1SO1!uh$<Q:E!u^$!zf%:AQ:E!~x+!sh+A!sh1F!yo1!}9&!'5_,!y|,!t3&1TQ:9O1S:G!#4q%<Q:FQ:GO3eQ1MfA!u+$f0O6i2X1ApB212X!{73W!{74+01@!{7-WQ:Cf8Q1W!{7-W!#|^/O4Q:;eQ!#|%&!t6$!#{z%!s+$!#{r%!s+$K!#ziGL!sLH!#{]c!tl$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!sp$Uf0O1n10212G12001021112N1112E!sN$G!s+$0i2Y2H!#|^$Yi2Z3Hml!s3$Zi2[4Htt'!s4$[i2\4Hsp!s4%\i2]2_!$#m$]i2^3HS'!s3$^!u67!u\%i2_3HL!sf%_i2`3P1!#`@$`i2a3P1!x1%a!sg+0!vE9i2b2P!#8v$bi2c3P2!s3%c!s_Ed3P26!s3$d!$$^De3P1!#S%$e!sSEf3P2!uC%f!sSEg3P1!u&%g!sSEh3P1!$#@$h!vy=!sS'i3P1!s3%i!sSC!wn?j3HR!sM%ji2k2Hh!s2$ki2l5Hbits!s5$li2m1!s@%mi2n4!s?+ni2o1m!s1$oi2p4reg!s?%po").
Qed.

Goal True. idtac "l3_blk OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma i3_step : forall regs m1 m DL OL bits n h,
  GI m1 m DL OL -> 1 <= bits <= ML -> 1 <= h <= 573 -> 1 <= n < 65536 ->
  0 <= arr_get HP (h - 1) < 573 ->
  I3REGS regs bits n h ->
  let m_ := arr_get HP (h - 1) in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x79c)) : word) m s6u_rom)
           (mkst R (if MC <? m_ then ((waddr! (AddrU.f_build_tree + 0x79c)) : word) else if n - 1 =? 0 then ((waddr! (AddrU.f_build_tree + 0x778)) : word) else ((waddr! (AddrU.f_build_tree + 0x79c)) : word)) m' s6u_rom)
    /\ GI m1 m' (if MC <? m_ then DL else if arr_get DL m_ =? bits then DL else arr_set DL m_ (wrap16 bits))
                (if MC <? m_ then OL else if arr_get DL m_ =? bits then OL else wrap64 (OL + (bits - arr_get DL m_) * arr_get FC m_))
    /\ (if MC <? m_ then I3REGS R bits n (h - 1)
        else if n - 1 =? 0 then O3REGS R bits (h - 1) else I3REGS R bits (n - 1) (h - 1))
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb HS8 Hmc Hsp LFC RFC.
  intros regs m1 m DL OL bits n h HG Hbits Hh Hn Rm HR0.
  openGI HG HC RDL LDL RBC LBC ROL RSL. open_ciT HC.
  destruct HR0 as ((P10 & P11 & P12 & P24 & P19 & P26 & P22 & P2) & P13 & P14 & P15).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof ml_range as Hml.
  assert (P14' : getr regs 14 = zw (h - 1 + 1)) by (replace (h - 1 + 1) with h by lia; exact P14).
  assert (Vh : hv HP (h - 1) = arr_get HP (h - 1)) by (apply hv_get; lia).
  cbv zeta. set (m_ := arr_get HP (h - 1)) in *.
  destruct (Z.ltb_spec MC m_) as [Cm|Cm].
  - run 20%nat [false; false; true] NoReads I3P
        [S; T; SP; E; h - 1; MC; K - 1; bits; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; n] FC DL HP DP BC.
    all: dbg_left.
    exists R, m. split; [exact Hms|].
    split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | repeat (split; [assumption|]); assumption] |].
    split; [oregs HR Hfr | fr_weak Hfr].
  - assert (Rm' : 0 <= m_ < tsize t).
    { pose proof tsize_elems as Hte2. pose proof elems_range as He2. lia. }
    assert (Vd : pb DL m_ = arr_get DL m_) by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]).
    assert (Vf : pb FC m_ = arr_get FC m_) by (apply (pb_get FC); [intros q Hq; apply RFC; rewrite <- LFC; exact Hq | rewrite LFC; lia]).
    pose proof (RDL m_ Rm') as Rd. pose proof (RFC m_ Rm') as Rf.
    destruct (Z.eqb_spec (arr_get DL m_) bits) as [Ce|Ce]; destruct (Z.eqb_spec (n - 1) 0) as [Cn|Cn].
    + run 30%nat [false; false; false; false; false; true; true] [RVal (EApp1 1 (EApp1 2 (EVar 36)))] I3P
          [S; T; SP; E; h - 1; MC; K - 1; bits; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; n] FC DL HP DP BC.
      all: dbg_left.
      exists R, m. split; [exact Hms|].
      split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | repeat (split; [assumption|]); assumption] |].
      split; [oregs HR Hfr | fr_weak Hfr].
    + run 30%nat [false; false; false; false; false; true; false] [RVal (EApp1 1 (EApp1 2 (EVar 36)))] I3P
          [S; T; SP; E; h - 1; MC; K - 1; bits; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; n] FC DL HP DP BC.
      all: dbg_left.
      exists R, m. split; [exact Hms|].
      split; [split; [split; [exact HB | split; [exact HRC | split; [exact HAG | exact MF]]] | repeat (split; [assumption|]); assumption] |].
      split; [oregs HR Hfr | fr_weak Hfr].
    + run 40%nat [false; false; false; false; false; false; true]
          [RVal (EApp1 1 (EApp1 2 (EVar 36))); RVal (EApp1 0 (EApp1 2 (EVar 36))); RVal (EVar 42)] I3P
          [S; T; SP; E; h - 1; MC; K - 1; bits; 0; 0; OL; 0; 0; 0; 0; 0; 0; 0; 0; n] FC DL HP DP BC.
      all: dbg_left.
      nf_in Hms. rewrite ?Vh, ?Vd, ?Vf in Hms.
      blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KOptW; KDl m_]
        ltac:(idtac) ltac:(split; [oregs HR Hfr | fr_weak Hfr]).
      all: try (first [reflexivity | f_equal; lia | f_equal; ring]).
      split; [|split; [rewrite arr_len_set; exact LDL | split; [exact RBC | split; [exact LBC | split; [apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range | exact RSL]]]]].
      intros i Hi. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range bits); lia | apply RDL; exact Hi].
    + run 40%nat [false; false; false; false; false; false; false]
          [RVal (EApp1 1 (EApp1 2 (EVar 36))); RVal (EApp1 0 (EApp1 2 (EVar 36))); RVal (EVar 42)] I3P
          [S; T; SP; E; h - 1; MC; K - 1; bits; 0; 0; OL; 0; 0; 0; 0; 0; 0; 0; 0; n] FC DL HP DP BC.
      all: dbg_left.
      nf_in Hms. rewrite ?Vh, ?Vd, ?Vf in Hms.
      blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KOptW; KDl m_]
        ltac:(idtac) ltac:(split; [oregs HR Hfr | fr_weak Hfr]).
      all: try (first [reflexivity | f_equal; lia | f_equal; ring]).
      split; [|split; [rewrite arr_len_set; exact LDL | split; [exact RBC | split; [exact LBC | split; [apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap64_range | exact RSL]]]]].
      intros i Hi. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range bits); lia | apply RDL; exact Hi].
Qed.

Goal True. idtac "i3_step OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma gb3i_ok_S : forall f X bits n h,
  gb3i_ok t MC (Datatypes.S f) X bits n h =
  (if negb (n =? 0) then
     1 <= h <= 573 /\ 0 <= heap_get X (h - 1) < 573
     /\ (let '(X', n', h') := GenBitlenModel.GB3i t MC X bits n h in gb3i_ok t MC f X' bits n' h')
   else True).
Proof using . reflexivity. Qed.

Lemma i3_loop : forall f regs m1 m DL OL bits n h,
  GI m1 m DL OL -> 1 <= bits <= ML -> 1 <= n < 65536 -> h <= Z.of_nat f ->
  gb3i_ok t MC (Datatypes.S f) (W2 DL OL) bits n h ->
  I3REGS regs bits n h ->
  let '(X', h') := gen_bitlen_loop3i (Datatypes.S f) (W2 DL OL) t MC bits n h in
  exists R m' DL' OL', X' = W2 DL' OL'
    /\ msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x79c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x778)) : word) m' s6u_rom)
    /\ GI m1 m' DL' OL' /\ O3REGS R bits h' /\ 0 <= h' <= 573
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb HS8 Hmc Hsp LFC RFC.
  induction f as [|f IH]; intros regs m1 m DL OL bits n h HG Hbits Hn Hf HOK HR0.
  - exfalso. rewrite gb3i_ok_S in HOK. replace (negb (n =? 0)) with true in HOK by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia). lia.
  - rewrite GenBitlenModel.GL3i_step. rewrite gb3i_ok_S in HOK.
    replace (negb (n =? 0)) with true in * by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
    destruct HOK as (Hh & Rm & HOK). rewrite bt_heap_get in Rm.
    rewrite (GenBitlenModel.GB3i_flat t MC ds FC DL HP 1 (K - 1) DP BC OL SL bits n h) in HOK |- *. cbv zeta in HOK. cbv zeta.
    destruct (i3_step regs m1 m DL OL bits n h HG Hbits Hh Hn Rm HR0) as (R1 & m2 & Hms1 & HG1 & HR1 & Hfr1).
    destruct (Z.ltb_spec MC (arr_get HP (h - 1))) as [Cm|Cm].
    + specialize (IH R1 m1 m2 DL OL bits n (h - 1) HG1 Hbits Hn ltac:(lia) HOK HR1).
      destruct (gen_bitlen_loop3i (Datatypes.S f) (W2 DL OL) t MC bits n (h - 1)) as [X' h'].
      destruct IH as (R2 & m3 & DL' & OL' & E2 & Hms2 & HG2 & HR2 & Hh2 & Hfr2).
      exists R2, m3, DL', OL'. split; [exact E2|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HG2|]. split; [exact HR2|]. split; [exact Hh2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
    + set (DL1 := if arr_get DL (arr_get HP (h - 1)) =? bits then DL else arr_set DL (arr_get HP (h - 1)) (wrap16 bits)) in *.
      set (OL1 := if arr_get DL (arr_get HP (h - 1)) =? bits then OL else wrap64 (OL + (bits - arr_get DL (arr_get HP (h - 1))) * arr_get FC (arr_get HP (h - 1)))) in *.
      assert (EX : (if arr_get DL (arr_get HP (h - 1)) =? bits then (W2 DL OL, n - 1, h - 1)
                    else (W2 (arr_set DL (arr_get HP (h - 1)) (wrap16 bits)) (wrap64 (OL + (bits - arr_get DL (arr_get HP (h - 1))) * arr_get FC (arr_get HP (h - 1)))), n - 1, h - 1))
                   = (W2 DL1 OL1, n - 1, h - 1)) by (subst DL1 OL1; destruct (_ =? bits); reflexivity).
      rewrite EX in HOK |- *.
      destruct (Z.eqb_spec (n - 1) 0) as [Cn|Cn].
      * rewrite Cn in *. rewrite GenBitlenModel.GL3i_done.
        exists R1, m2, DL1, OL1. split; [reflexivity|]. split; [exact Hms1|]. split; [exact HG1|]. split; [exact HR1|]. split; [lia | exact Hfr1].
      * specialize (IH R1 m1 m2 DL1 OL1 bits (n - 1) (h - 1) HG1 Hbits ltac:(lia) ltac:(lia) HOK HR1).
        destruct (gen_bitlen_loop3i (Datatypes.S f) (W2 DL1 OL1) t MC bits (n - 1) (h - 1)) as [X' h'].
        destruct IH as (R2 & m3 & DL' & OL' & E2 & Hms2 & HG2 & HR2 & Hh2 & Hfr2).
        exists R2, m3, DL', OL'. split; [exact E2|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
        split; [exact HG2|]. split; [exact HR2|]. split; [exact Hh2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

Goal True. idtac "i3_loop OK". exact I. Qed.

Lemma h2_loop : forall f bits regs m1 m DL OL h,
  Z.of_nat f = bits -> GI m1 m DL OL -> 1 <= bits <= ML -> 0 <= h <= 573 ->
  gb3_ok t MC f (W2 DL OL) bits h ->
  O3REGS regs bits h ->
  exists R m' DL' OL',
    gen_bitlen_loop3 f (W2 DL OL) t MC bits h = W2 DL' OL'
    /\ msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x780)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x804)) : word) m' s6u_rom)
    /\ GI m1 m' DL' OL' /\ GCR R
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb HS8 Hmc Hsp LFC RFC.
  induction f as [|f IH]; intros bits regs m1 m DL OL h Hf HG Hbits Hh HOK HR0; [lia|].
  rewrite GenBitlenModel.GL3_step. cbn [gb3_ok] in HOK.
  replace (negb (bits =? 0)) with true in * by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
  rewrite !bt_bl_count_get in HOK |- *.
  destruct HOK as [HOKi HOK].
  pose proof HG as (_ & _ & _ & RBC & LBC & _). pose proof (RBC bits ltac:(pose proof ml_range; lia)) as Rb.
  destruct (o3_blk regs m1 m DL OL bits h HG Hbits Hh HR0) as (R1 & Hms1 & HR1 & Hfr1).
  destruct (Z.eqb_spec (arr_get BC bits) 0) as [Cz|Cz].
  - rewrite Cz in *. rewrite GenBitlenModel.GL3i_done in HOK |- *.
    destruct (l3_blk R1 m bits h Hbits Hh HR1) as (R2 & Hms2 & HR2 & Hfr2).
    destruct (Z.eqb_spec (bits - 1) 0) as [Cb|Cb].
    + replace f with 0%nat by lia. cbn [gen_bitlen_loop3].
      exists R2, m, DL, OL. split; [reflexivity|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HG|]. split; [exact HR2|].
      intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
    + destruct (IH (bits - 1) R2 m1 m DL OL h ltac:(lia) HG ltac:(lia) Hh HOK HR2) as (R3 & m3 & DL' & OL' & E3 & Hms3 & HG3 & HC3 & Hfr3).
      exists R3, m3, DL', OL'. split; [exact E3|].
      split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HG3|]. split; [exact HC3|]. intros r Hr. rewrite (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
  - pose proof (i3_loop 573 R1 m1 m DL OL bits (arr_get BC bits) h HG Hbits ltac:(lia) ltac:(lia) HOKi HR1) as HI.
    change 574%nat with (Datatypes.S 573) in HOK |- *.
    destruct (gen_bitlen_loop3i (Datatypes.S 573) (W2 DL OL) t MC bits (arr_get BC bits) h) as [X' h'].
    destruct HI as (R2 & m2 & DL1 & OL1 & E2 & Hms2 & HG2 & HR2 & Hh2 & Hfr2). subst X'.
    destruct (l3_blk R2 m2 bits h' Hbits Hh2 HR2) as (R3 & Hms3 & HR3 & Hfr3).
    destruct (Z.eqb_spec (bits - 1) 0) as [Cb|Cb].
    + replace f with 0%nat by lia. cbn [gen_bitlen_loop3].
      exists R3, m2, DL1, OL1. split; [reflexivity|].
      split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HG2|]. split; [exact HR3|].
      intros r Hr. rewrite (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
    + destruct (IH (bits - 1) R3 m1 m2 DL1 OL1 h' ltac:(lia) HG2 ltac:(lia) Hh2 HOK HR3) as (R4 & m4 & DL' & OL' & E4 & Hms4 & HG4 & HC4 & Hfr4).
      exists R4, m4, DL', OL'. split; [exact E4|].
      split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | exact Hms4]]]|].
      split; [exact HG4|]. split; [exact HC4|].
      intros r Hr. rewrite (Hfr4 r Hr), (Hfr3 r Hr), (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

Goal True. idtac "h2_loop OK". exact I. Qed.

End PhaseH2.
End Walk.
End FXG.
