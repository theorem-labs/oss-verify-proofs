                                                  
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import BuildTree6u_1 BuildTree6u_2 BuildTree6u_3 BuildTree6u_pq BuildTree6u_pq2 BuildTree6u_4.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import L1SymSplitE1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6u_5 () := KReplay.lz_vm "#$jdC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface3arrI!v?=Z!t;Y4D17b3D6U=BuildTree6u_42EI!uS25Logic3and!t7o12CI!vBg>!s{+M!vQ$bt_upd!v/n3PQ4!suoRNG!w#82eq!yLp7arr_len!syg9!v~+5tsizeC56Stdlib6ZArith6BinInt1Z2le!~%>Z!}7?1Z01!s~>tC=!wJk53FXG4Walk6PhaseE6Q3REGS!w]:x00I8!tJU6CatSim6msteps!|Ib6Segs6u8s6u_segsC!t_V8PropExec4mkstK!#5;C!#6P,!v--4True01!uDg7s6u_rom!#6K;4bool00!y+<3ltb!{Eg<DeflateState7ds_heap!t#g5Trees:pqdown!s{[!#3O95EREGS!v:=ad!#5\n5F!t<$9!swU2E19SymEx2Tac6reg_in!#9=m5CLOBIK!yYA2!|>agetr!#7@rget!#=LoB!wbZ:!wb%Expr2zw!#8{p4toff!z`=mul!sC=sub!sC=pow!v[`?!v[/pq2:ret_ok_lit!tC<>pow_pos_nonnegI!#5s<!#4_<:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!s{;6modulo!{i=list01I!t?5:ZM!s1';!s{%!vg$!#F]=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA!smJ5!t_E7!w$<8B!uN&C!yq@CZ!sT$Checker_soundK!#G$:1!#7pA1!t:A=!t:0C!zG<4find!#8cV5Hoare6!#36$!#42o6pq_run!|i@2!zMF8!xAE2!w'<!#Qu&2K!#Oj;!{yG3C!#E4?4BvWf!v[`>!v[2DI!suo7PQ_CLOB!tqpPQ!#Tr=N00!vQA;bv_unsigned!sPA5bv_eqC!x-78eq_ind_r!#Mb~L3!#DX]7BitsLib2BR!wC`:TreesRod6uAtrees_rod_clear6u!tjZ6MemRel9!s7$_ou!#CFm12GB!tda6mapped!w=b3BRH!siZ8DSLayout8dsl_SIZE!soc=p_pending_buf!#TK8or00!vWa;sub_franges!v\b6BR!y,$!unb;dsl_scalars!src:dsl_arrays!#IQp9tree_len!tqd9dsl!xW$A!#4b73no!vp[<!|q+Lib9BRT_cells!yFa5!sj$!#</;3nat!#<N=!sE$1!tPa4cell!v1g7dsc_off!srg8BRT_descI!#Z-s!z$$id!#dKh!{$,:toff_!#cU$!{%Z!#9[&3SDA!#:Mj3R6uK!vb|1!t%}2!t%}3!wgc;sdesc!~]&!woj9trod_ok!#?6[!yU-TP!sjdEXPC!wGs=sd_extra_base!t,t8sd_elems!u/xmax_length!#C-m9toff_mod!#rqm1;!u{$_range!s}otsize!w$]!s};!#9+%_val!vxoSDA!uyt9STP!s{&!|nb@!#H-$_rod_apart!#SlD!#4dc5tr_lo!slghi!slc8tr_sdesc!unE4!#c0;8ltb_spec!#_|;8BoolSpec00!#Az+5Lists7ListDef6Forall02I!#A|Y!#ig$8sidecond!#J_\!so'c_de!#E|\!#p'+3mkEC!#Dh;app!#faA2!tPd6NoVal!#34n3stF!v7eF0'K!x\j5!soZ!#p6,4e!#_'$!t`j1K!$5??5Instr;branch_!sX$3!u:k!#KPa<cell_read_at!#h?H!$'i<6of_na!#q6<9mod_small!#fU5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#_a8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#Qc?0!#|%_3rdnC!zkd2ed!#i$C1!$>m:?!s<26BvBase=bytes_le_to_Z!#9cB1!#8r`9scs!#8si=!t`%_o!{F$!~gk!#3Xk9!uWd7pins_ok!#w`<prod00I!u$j0K!t7A!#oV6!#|#:2!#5[C5Psatz06!sOK2!tLN1!#sB?3!tAK5!sOK7!#D:D5!#5c+7!#3{%?Relation!#7U+flexivity!sTEBPreOrder_R!s]&!$?3<;le_preorder!yd<:comparison!xy>!sL/2!#5#evv!|6d8vb_go!#C4Y!#SD2;LmatchModel8pb!#MJ_7TreeMem8hv!#O7\!to@w!to'!xh;=mod_pos_bound!#Xf~it!#GTn8stree_dl!yye3vf1!yzef!yz'!#7|crg!sp$!#Ns`6regi!}_$!smh!#=la7flat_ok!#Nr<snd!t1a6sok!t0@fs!#?9d8!wb&!xTe;symex!$1Y$C<!{}k!$#J+4stC5!xja9sym_state01!zKbsentry!#?p[!t_5!#W0a3run!x1e!uK$!t_%!z5<6!#e/%!|Maregs_ok!|0c_reg!#4Oechang!$%x[!so-sr_pi!#{^[!uM&5sr_i!#3Cbinv!v~d4s_pc!sia9mem!#Ll_!v2+_log!$>99x01!$4b;tra!wVc6s!$N1$3!$69$7tactics<f_equal_help!yQd:!$R<$_subC!$[x\<!$[x$!ul%".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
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
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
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
Local Abbreviation EREGS := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.BuildTree6u_4.EREGS S sp t).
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

Local Ltac eregs HR Hfr := unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.BuildTree6u_4.EREGS, Q3REGS, L3REGS, BuildTree6u_4.FREGS, BuildTree6u_4.EB; repeat split; reg1 HR Hfr.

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
    /\ (if 1 <? HLc then OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.BuildTree6u_5.FXG.Walk.PhaseE.EREGS R HLc (node + 1) else FREGS R)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_BuildTree6u_5 ()) [] "#6Q:p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1CQ!s%$g005=S1DQ1D!s7$Dg005[S1Ep,1Fp,4mem0p,1Sp,1pp,3PBLp,2dsp,2spp,1tp,2BCp,2OLp,2SLp,2MCf8f7f6f5f4f3f2f1ODg006iS1Fg007DS1G!t'?spf9f8g008RS1H!t<&1t!sy/!tC7O<O9Q!t0$9lS1I!sY$5f4O3!s;%;;S1J!sn&2O3g00<JS1K!ug%<dS1LQ1Df6O2g00>7S1Mp,1tO1O3O2O2!si%?KS1Ng00?gS1O!we$f5O2Q1Nf5Q1OQ11!s%$2!s/'1!wJ$S1P!wO%QO1!s$%S1R!sz&Q!su$@ES1Sf3!tH$@cS1Tf3Q!tM+2!s=$A?S1Uf=f4!s4$BaS1VQ1>!s%$VQ!xC$!tp%C;S1Wg00D?S1Xg00ELS1Yp,2fxf@g00FNS1ZQ1<!t|$!y}+1!s+71!sD1!zn$[O1S1\!u='!s$7S1]g00G1S1^O3S1_f>g00GMS1`O5Q!tX'1g00HYS1a!zs%I9S1bQ!vo':O2S1cQ!tu31!v|4!u25!tm$d!tW'e!tp;fQ!tk%gQ!v&?!t0/eO1S1hO1S1i!si%j!sz3k!sz&ln010!s#$20000f0Q1`O5!zA$Q!|`a?f0f=f<g00IVS1mg00JoS1nQ!|//=f<f;f:f9f8!|/9p,1t!w0'O!w4$f9f8OD!tm$ap-0Q1cg00LDS1o!tp%!ta&f1f:g00MUS1pf7!si+2O6g00N2S1q!sU2O4S1r!v'1Q16Q15O1S1sQ1KQ1ag00OCS1tf0g00PKS1u!{D$Q\S1vO3S1w!sM$=g00R<S1xf3f1O2S1yQ1xfB!s2%zO3!#50$i201rpB1120O2O2O2i212m'pB0121O2i221R!s3$2O2!sX%!s+/f0Q!#4AC;f:!w309!#5;+!#4<=Q!#47%8f7!xt&!#42$:f!y+$KQ1DQ!#4$$9O2Q!#3{3!se'9f8!se0;f6!se2:!se2!#3d$!|e+!t+$Nf9Q!#4&-Q1Sf7O2Q1Tf7!#3x/Q1UfAf8O2Q!#3n6Q1WQ1X!~,+DQ1_fBQ!~A1Q!~<$Q!~7->O2S1{Q1gQ!|4~Cf0fAf@Q1mQ!|&2Af@f?f>f=f<!|&J!sR$!|&0{Q!{}5>Q1pf;!{x/Q!{_5sQ!{3'Q!z}%F!z}%|!z}'!zx/!zr'!zmA!y-%;f:!vU&D!x_20O2S1}Q1Nf0f<!xa0g00S>S1~Q1Df>f1O3S20!xs$Q20!xt0!|h'31i!tn$!z/1<O2!#;;&!#5|$QO1O1S2!#5h$22!zn0?!tv%!se->!znA=!zn%=!zn4;!zn%;!zn4E!t`%!znEHQ1_fF!znDBO2S23!zn~2MCfGf0fEfD!zn6EfDfCfBfAf@!znJ!sR$!zn/23!zn6BQ1pf?!znSJ!zn$24!znY!zt,!tl%!zU&>!xH0Q!zP%@!zP%5!zP&5!zP6!zK6?O2Q!z12Bf=!z12A!z17!sS%Cf>!sS2B!sS0!z\2!sp$NfA!z\4?!z\%?!z\4If@!z\ILQ1_fJ!z\DFO2S26!z\~2MCfKf0fIfH!z\6IfHfGfFfEfD!z\J!sR$!z\06!z\6FQ1pfC!z\SNf1O2!#6I\!xq%Ef@!xq2E!xq?D!xq%D!xq4!yO$TfB!xq4LfCO2f4!t>'JfE!#7a2Sf0O2S27Q1Tf!#710S28!|73M!|7%9!|7&9!th$2!s%@;!#7A$:O!#G:22;O1S2<!|q5!tl'!tb'2!vu$S2=!t\3H!t\%>!t\&>Q1OQ2:O1S2?!s|8!w,-K!w,2!sA-F!~5&!va%!|KEQQ1_fO!|KDKO2S2@!|K~2MCfPf0fNfM!|K6NfMfLfKfJfI!|KJ!sR$!|K0@!|K6KQ1pfH!|KSS!|K5S2A!|N9!#7i$!zJ5O!xl%!{a%Q2BQ!yb<!yP5K!sb%C!sb&CQ!yHENO2S2D!yK;I!yK0!tD:L!tD%E!tD&E!tDFO!zf=J!tA+!zdGUQ1_fS!zdDOO2S2F!zd~2MCfTf0fRfQ!zd6RfQfPfOfNfM!zdJ!sR$!zd0F!zd6OQ1pfL!zdSW!#?g$G!#84F!zd&!xb4N!xb%H!xb&H!xbFR!xb=M!xb-!s[1S!s[72D!#@/%!y6EYQ1_fW!y6DSO2S2I!y6~2MCfXf0fVfU!y66VfUfTfSfRfQ!y6J!sR$!y60I!y66SQ1pfP!y6S[!y6%J!y6K!wu-U!xR=Q!#E,+g00TQS2K!t}1ZO4!xl'=Q1xfZQ1ZQ1!#aD$8O1S2L!#[_$2MO2g00U_S2NQ1pQ1pp,1Sg00VdS2O!tJ&2S2Pg00X7S2QfQ!sj$7O1S2R!u=$1S2SO3!t<<\O1S2T!t<&UO2Q!sT@dO1S2V!sT&WO2Q2NfQ!#@t'!sX7!#^Z-!#hf$2XO1S2YO1S2ZO1S2[!su&\!su$Q1p!u:&!x4%!t&?[O1!sb&]!sb$p,1S!sW@1!#bo$2^!s_+_!tC%2PO1S2`!u>@!u-%a!sa+b!t~&O!uO+c!xu&!sc43!s[+d!s[,!#B@-!vA%!#aU22eO1S2f!#:1$!s$,!~jG]Q1_f[!~jDWO2S2g!~j~2MCf\f0fZfY!~j6ZfYfXfWfVfU!~jJ!sR$!~j0g!~j6WQ1pfT!y\,S2h!~mI_!~m%i!~mH=Q!~53\!~52]Q2M!{<'Q2PQ2QfTQ!}N,j!z-2]Q!}8%!s>6!|z&T!{E4]Q!|G'2h!sC7!|$>]Q!{e%`!s>5!{B$!{50]Q!zz%!zL6!sa-^!ug5U!ug-k!t82^!ug&!s>6!ug&U!u+4^Q!#30,U!#30=^!us@^!us:^!us7^!us9!}?GaQ1_f_!}?D[O2S2l!}?~2MCf`f0f^f]!}?6^f]f\f[fZfY!}?J!sR$!}?0l!}?6[Q1pfX!}?/m!}?Ic!}?%n!#=-M!wp$`!z?$S2o!zB0W!zB+!x\2a!z?&!sR-X!sR>!zS&X!sB7!}<'m!sC7!zG>a!zG:a!zG7a!zG;!s_-b!uJ5Y!uJ;b!uJ+Y!sB7!|w,Y!|w>b!uV@b!uV:b!uV7b!uV7!|uGeQ1_fc!|uD_O2S2p!|u~2MCfdf0fbfa!|u6bfaf`f_f^f]!|uJ!sR$!|u0p!|u6_Q1pf\!|u/q!|uIg!#^@J!|r/d!yw$S2r!yz0[!yz;e!yz+\!sB7!|F'q!sC7!yn>e!yn:e!yn7e!yn9!s]-f!tt+]!t94f!{p/]!{p>f!u$@f!u$:f!u$7f!u$5!{nGiQ1_fg!{nDcO2S2s!{n~2MCfhf0fffe!{n6ffefdfcfbfa!{nJ!sR$!{n0s!{n6cQ1pf`!{n/t!{nIk!{nWh!yI$S2uQ2Nf_!x]4i!{B,t!sC7!y@>i!y@:i!y@7i!y@7!s[-j!z|/a!z|>j!tb@j!tb:j!tb7j!tb3!zzGmQ1_fk!zzDgO2S2v!zz~2MCflf0fjfi!zz6jfifhfgfffe!zzJ!sR$!zz0v!zz6gQ1pfd!we-!zwHo!zwWl!y$$S2w!y'&c!y'>m!y'@m!y':m!y'7m!y'5!sY-n!t7@n!t7:n!t77n!t71!z:GqQ1_fo!z:DkO2S2x!z:~2MCfpf0fnfm!z:6nfmflfkfjfi!z:J!sR$!z:0x!z:6kQ1pfh!z:Ss!z:Wp!xU@q!xU:q!xU7q!xU3!sW-r!so:r!so7r!so/!yDGuQ1_fs!yDDoO2S2y!yD~2MCftf0frfq!yD6rfqfpfofnfm!yDJ!sR$!yD0y!yD6oQ1pfl!yDSw!yDWt!x5:u!x57u!x51!sU-v!sU7v!sU,!xbGyQ1_fw!xbDsO2S2z!xb~2MCfxf0fvfu!xb6vfuftfsfrfq!xbJ!sR$!xb0z!xb6sQ1pfp!xbS{!xbWx!ws7y!ws,fM!#_^3z!#_^1{!#fr07O1S2{O1S2|!#e]%}O2!#e]+!$91&~O1S30!z$2{!#g&0{O1S31O1S32!sq%33!sq&pp,1S!sM&1!$IB'hO1S34!#fP'35O2S36O1S37!t7>1!t7$O1S38!t4&9!t4:!#gk11Q2^O1S3!$'143;O2S3<O1S3=!uYA!sg$>O1S3?!tK&@!}97!s\2aO1S3AO1S3B!s\&C!u%C1Q12Q3:O1S3DO1S3EO1S3F!u&/GO2S3HO1S3I!vLAa!sV%J!tI&K!wZ=i!t+,LO2S3MO1S3N!t+AY!sV%O!t+&P!t+$g00XTS3QQ3Qg00Y1S3R!t8'3!sV%!tH%;O1S3TO2S3!#c3,S3VQ36O2S3WO1S3X!{Q/!tK'3S!t>&Y!uD%3Q!{W$!vh02ZO1S3Z!uH'[O2S3\O1S3]!#c0T~Q1_f|!#57CxO2S3^!#57~MCf}f0f{fz!#575{fzfyfxfwfv!#57I!sR$!#57-3^!#575xQ1pfu!wh,!#57Gp+01A!#5:V}Q2}O2Q!#3t3~Q33O2Q!~{4~Q!~`$!}q4~Q!}S9~Q!}5$!|E4~Q!|&$!{W4~Q!{<$!zG1~Q!z9$!yb5!s_,p+01@!u&9!sA&!u,7!sA&!u07!sA&!u37!sA&!u67!sA&!u94!s>&!u<5!{vFp+01CQ1_!xR$!{|D|O2S3_!{|~2MCp+01Bf0!uK$f~!|&5!s?&f}f|f{fz!|,J!sR$!|,0_!|,6|Q1pfy!|,VE!|,V!u_$!yl=C!yl=C!yl=C!yl=C!yl=C!yl:C!yl9!sc1D!tw=D!tw=D!tw=D!tw=D!tw:D!tw5!{cJG!{c&E!{cCp+01AO2S3`!{f~!{f&F!{f%D!wJ%!{i8!sB%p+01B!th$p!{}%!{uI!sX/!{{0`!{{5!sR$Q1pf}!{~VI!{~ZF!yj=G!yj=G!yj=G!yj=G!yj:G!yj7!sa1H!tZ=H!tZ=H!tZ=H!tZ:H!tZ3!{DJK!{D&I!{DGEO2S3a!{D~!{D&J!{D%H!w'%!{D8!sB%p+01F!th$p!{X,!{GL!s[-!{J0a!{J9EQ1pp+01B!{MVM!{MZJ!yV=K!yV=K!yV=K!yV:K!yV5!s_1L!t==L!t==L!t=:L!t=1!zkJO!zk&M!zkGIO2S3b!zk~!zk&N!zk%L!vd%!zk8!sB%p+01J!th$p!{#,!zkL!s[-!zk0b!zk9I!zk&F!zkVQ!zkZN!y9=O!y9=O!y9:O!y93!s]1P!sx=P!sx:P!sx/!z1JS!z1&Q!z1GMO2S3c!z1~!z1&R!z1%P!vE%!z18!sB%!w\$!th$p!zE,!z1L!s[-!z10c!z19M!z1&J!z1VU!z1ZR!xt=S!xt:S!xt1!s[1T!s[:T!s[,!yOJW!yO&U!yOGQO2S3d!yO~!yO&V!yO%T!u~%!yO8!sB%!vz$!th$p!yc,!yOL!s[-!yO0d!yO9Q!yO&N!yOVY!yOZV!xW:W!xW,g00YNQ2eg00ZfS3eQ!#]`%1!s%13!#\d&f!s,%gO1S3hO2S3iQ1TQ1SQ3SO2S3j!$X[%3hO2!s?'RQ3!s7%S3kO!$j=/S3l!sV'!sd$mg00[NS3ng00[jS3o!s`%f1O3pB0000i242Ha!ud$4S3pQ3mQ3n!si'!t'/!sF$qg00\NS3rp,1SQ2LO2S3s!sT%p,1!t@$t!sc&!sC%u!s4%g00]?S3v!s]-w!u/3xQ!vJ%!#`|$yQ!up,T!up,U!s\3z!u$&!uP&T!uP,!uJ'{!uJ1U!uJ3|g00]_S3}g00^?S3~O1g00^kS40Q!s3&_KS41Q1D!s3%iS42!s3'`GS43g00`kS44!s;'aVS45g00b5S46Q46g00bUS47g00c5S48Q!sQ&Q45Q!sG$Q!sB%YS49!%:7$dDS4:Q1DQ!vr$4;g00dgS4<Q!s<%2eO2S4=O4g00eNS4>O7Q!s}9Q!sx$Q4=g00enS4?g00fUS4@!s<$!ss$!y?$4AQ1<O3S4BO4Q4>O7O7g00g!sz-7O2S4Cg00gZf0f2g00hLS4D!%2/$hfS4EO2S4!#5m$ag00iFf0f2O2Q4EO3dg00j2!uG%f1O3O4S4Gi254__ffpB2125i268__varmap!s8$6i275__wit!s5$7!~o$!yq%e!y#%2e!x=$O2f0i287__arith!sT$8i297__sat28!s7$9i2:!s7&9!s7$:i2;!s7%30!s7$;i2<!s7&1!s7$<i2=!s7&2!s7$=Q4D!w['!~F$jQQ2f!xa$kR!#7h$!#6f-3mem!#6l8ra!#6q-HHp+01Vp+01U!#6D2!#f\6wfsQ3iQ3lQ3pQ3qQ3sQ3xQ3yQ3zQ3{Q3|!xD$}!z{$Q!{',lfS4HQ1Df1O2S4IQ!{',mDS4J!yT93!s=9!z&@!zw%!#79&S4KQ4<g00mhS4L!sA$3O2S4M!z#&S4N!svBMQ!{_+1RO2!s^+OO7S4Pg00nKS4QQ46O1!u#<!t2N2~!t2+O7O8Q4CQ4G!zb%!zV%!zM%i2>4__x1pB012>!tk$!%%Z'!tv$S4!s'$S!zv'!v/%!wD%TQ1Nf1!t9%!#4=->!#<W$Yp+01DO!z4%!z~&!zs%!zh%!z]%!zR%fofn!sZ+Xp+01Wp+01!$Yu'Q2fg00nmS4U!%;4C!si,!#=u2!z\,T!zaF!%;L'!v3/!sc$!#Ha'!$lO+!t,$f1O3S4V!~6%4V!%+m;S4WQ1!$fi+!sz&Q22O3S4XO2p+01LQ4UQ4WQ4!uA$!#T\$O4O4!|CAp-0!|F6Q!|7,Q!|2RNg00oHS4Y!sE7f3O6S4ZO7S4[Q!z{C!zx@K!zx$K!zp&Q4N!zs?!zk%i2?4__p!zy%?!uo&!wo$!z\%\!zq1!~&,Q4T!zm1!s+$?f0Q!#JM$Y!{_$p!{$,3!{$HWfSfOf1fNf0OX!#GNI[Q1!%I=$]Q1^g00olS4]!s7%O2dO3Q1=e!ta&!#Gn02f!#GB%S4^O3Q1Fg010OS4_!#GJJ!|u0!{y/!#Gc9Zf0!#GY8!sl,V!sqF!#GY4!#GJ%!#E\%f1!#{?-Q4]!s2%!v'$!#KI'!%HQ%Q!%HL$11^S4`O2Q1vO3S4a!#GK2]!#GKJ!wzJ\!#LJ%Z!wZ%!wF&Q!wAP!#5=+!vS/!wA:[!wA;Y!wF=!wAY!#It'S4bQ1sQ!vk5^!vkI!viJ]!vi&[!#P5FWO2S4!#V^~!#V^%\!#83$Z!w$$!w?9Z!wD=!#P5K!s[-!#P5-4!#V^9W!#P5%T!#P5U_!#P5N!wyB^!wy&\!{d^[!vb+!v]/!wU:]!{d;!sl,Y!sqF!{d;!{O;`!vR%S4d!vU=!vHA_!vH&]!{C12!#7b+!vYV\!up+!uk/!vY:^!vY;\!v^=!#3?V2!#[f-!vk/xf4!#<z$e!vt&a!zHA!#3=Ia!vx&!$ox$S4f!#3@A[O2S4g!#3@~!#3@$`!#3@$^p!xd%!w@7!sB%!wJ8!w@HS4h!s^2!#3C/g!#3C8[!#3C%X!#3CU!$pS$4i!#3FJ!wy-!w_-4!{\`!vT,!vOBp!wL%Q4h!za24!za=6!uW%jQ!uZ9!z@8b!z@&`!~:15Q2ff1!u\[_!ua+!y2/!u\:af1!yx9_p!y}<!~:W5!vW=7!vW%k!y?&d!s5%l!vc5!~5Je!vs&c!#>LF_O2S4m!~2~!~2&d!~2%b!w:$!w89!sB%p+01`!wG3!~2Jn!s^2!~20m!~29_!~2&\!~2Vg!wq%o!~2K!wp3d!wp&b!wp17Q2ff3!{e[!ve,!v`B!tP$f4Q4n!zj28!zj=:!uh%pQ!uk7!tyTc!t~+!x`/!ty:ef5!yN9cp!yS<!}`W9!ut=;!ut%q!xm&h!s5%r!v$3!}^Ji!xl&g!}^GcO2S4s!}^~!}^&h!}^%f!w8$!w69!sB%p+01d!wE3!}^J!w}3!}^0s!}^9c!}^&`!}^V!$sXN!{#P!u|,!z>/!vy:gf7!vo9!vj9!sq;!{#<!#`]Ehf8!x<9Q!wZ4!tI9!&&<%132S4u!}7+Q4tO!#uX$!#_p%Q4tO!%M02!|P$=!|k=?!|\%v!wz&l!s5%w!|kZm!|k&k!|kGgO2S4x!|k~!|k&l!|k%jp!~\%!xz7!sB%!wr$!th$p!}#,!|kJy!s^2!|k0x!|k9g!|k&d!|kV!$uLK!sH%f0!zhHj!%|X0!v/,!vU9!vK4!|`,!vUH!s[H!#i=$!{^,f!tZ9i!t_=!x1Jz!|\3z!|\0!tP,gQ4y!sR3yO!%om,!|k'A!}-=C!|w%{!x=%20!s5%|!}-Y21!}-&o!}-GkO2S4}!}-~!}-%20!}-%np!~w%!w{7!sB%p+01l!th$p!}B,!yWL!s[-!}'0}!}'9k!}'&h!}'U2!&/,$4~!}-P!yN,!#4'9!uq4!{/,!#:#H!zI1!t28m!t7=!t2I!{D6D!{D;|Q!vA5!s`0E!{~=Gf1O2!w5&4!#5:4!{vJ5!{v%23!{vGoO2S50!{v~!{v&4!{v$22!}g&!wm6!sB&!|K$!th$p!|2,!{vL!s[-!{v/50!{v9o!{v&l!{vV!#SJ$51!#NHJ!xS+!xn:24Q!ss3g014AS52Q16f0O1Q16f1O1!yd'6f2O1f1f0!{j'g014_S53f3f2O2Q!s/$!#d9$54!s}%!|:&5!&F\$!sI$2f0O2!sh&6f3O1!sA$!tU&S55Q54!sB&4O1!t$$!sB&g015If2!tO%f0n20!vS'1!vT$000i2@2b!u{%@i2A2b!#x@$Ai2B1n!s1$BS56Q!uW455!uv$@!s+$A!s+$BS57f0Q1<!#vu%2e!$p+$58Q2f!$/=%!$0e$!uX&Q1<Q58!uZ$!sV$fO2O3dO4i2C1HpB212CS59!w]'!sz,Q!#wl$2eO2dO3S5:Q2fO3g015mS5;!wo$f!sY$!},38!},&6!},1Kf0fG!|X&i2D1b!un$DfBQ58f0O6!so57!so&5!so1JQ58!&2^%O3Q!tY%!zH%8Q2}O2S5<!s9$F!#3t'f0Q30O3S5=!#4//L!$m{9L!$m{9L!$m{9!$Rx9f!$Ru9f!$Rr6f!$Ro,S5>O2S5?O2S5@O2S5AO2S5BO2S5CO!$Lx1fL!%[p3p+020!%[s+5D!tM42UO2Q!s>7!%I0$!sg$!#9H'!sB'!%A2'!t-%!#3-+1S5EO3S5FO2S5GO2S5HO2S5I!~T&D!wi233O2S5J!wi2!sE&9!$rn+S5K!x/07O3S5LQ!uy&!t,=9O2S5M!t,,!sm-!t3+!xf+S5N!t30=O3S5OQ5B!#4m$!t5>!w_$P!t53!su-!t;,!yc'S5Q!t;/2`O3S5RQ5!%~'%!t=@CO2S5S!t=9!s}-!tC,!zh'S5T!uX0IO3S5UQ5@!tC'!tE@KO2S5V!tE?!t,-!tK,!{u'S5W!tK0NO3S5XQ5?!tK,!tM@PO2S5Y!tME!t5-!tS,!}2'S5Z!tS0XO3S5[Q5>!tS/!tU@YO2S5\!tUK!t=-!t[,!~O'S5]!tX,!~J$^!tUK2MO2S5_!tUQ!t='!tX,!$RZ+!s$/S5`Q!vC-5DO3S5aQ5HO2!t];UO2S5b!t]&!se-!~%,M!#3m%S5c!sJ$aQ5G!t=%!sx9WO2S5d!sx0!s`%!s~2!#4m&S5e!u'/!#4h-5F!uP'!t99\O2S5f!t96!sy-!t?,!#5n7f0Q5E!vf,!t6&4U!sf,5<!#4x%g!s:-J!#4#%h!s:-M!~~&i!s:-P!}u&j!s:-S!|d&k!s:-V!{K&l!s:-Y!z&&m!s7'\!z'&nO2S5oO2S5pO2S5qO2S5rO2S5sO2S5t!#9R-5_!#9K11o!#9K,uO3S5v!sT-bQ!s:%w!s:-d!vS%1oO1O3S5x!s>'f!#9?'1o!#9?-O3S5yO2S5zO2S5{O2Q4UQ5gQ5tfi!s1$hQ5sfe!s1$iQ5rfa!s1$jQ5qf]!s1$kQ5pfY!s1$lQ5ofU!s1$mQ5nfQfPO4!s$/!sA$vQ5{p+01G!s4$wQ5zp+01C!s4$xQ5yf~fz!sW+1xfK!yQ$f2Q2\Q4DQ1aQ1vO2S5|!#GW$!sG$W!sG%WQ!s<0U!s<%U!s<1M!s<%M!s<03Y!s<$3Y!s<1P!s<%P!s<1K!s<%K!s<1C!s<%C!s<1@!s<%@!s<19!s<%9!s<13!s<%3!t~1}!t~%}!s<&g016KfK!#MW'}eQ5}Q1F!%?@3LO4Q5I!#NwEfOQ58fK!#NqE26O2S5~!#Nq~!#Nq$;!#Nq$9!#3A$!#Nq7!sB%p+027!th$p+025p+024!#NqK!s[/!#Nq/~!#Nq726!#Bi%3!#NqQf!$lLIS60O2f0!x84N!%DR1O!%7%9O!#H+9O!#H+9O!#H+9O!#H+9!$mh9f!$me6fO!#;>8!s_0P!#Gp74!#5K+6!%Sl2P!#:%$!s>7!#9$+4!#Gp0P!#Gp14!x,,S62!x|$!ti&!|9ESQ58!&GUDp+02:O2S63!|9~!|9&?!|9%=p+02<!|99!sB%p+02;!th$p!|M,!|9L!s[-!|9/63!|99:!w2&7!|9SU!#j~T!xV'Q!{}:R!{}:R!{}:R!{}:R!{}:!$ow9fR!{}7R!{}FS!u#:S!u#:S!u#:S!u#:S!u#:!$qu6fS!u#7!s]0T!}|88!}|-4!t72T!}|&!s>6!}|,8!}|1T!}|28!}|/5!}|QWQ58!&Jm%S66!~#B>O2S67!~#7S68!~&qC!~&%Ap+02@!~&9!sB%p+02?!tk$p!~>,!~&L!s[-!~&07!~&9>!w8&!&kySY!~&]U!{i:V!{i:V!{i:V!{i:V!{i:!$tR6fV!{iDW!te:W!te:W!te:W!te:W!te7W!te5!s[0X!}N8<!}N-9!t52X!}N&!s>6!}N,<!}N1X!}N2<!}N/:!}NQ[Q58!&O,Dp+02BO2S6;!#<L~!#<L$G!}H%Ep+02!#rA8!sB&p+02!sX$Bp!}\,!#{GH6<!s^2!}K0;!}K9B!w5&!&nVS]!}K]Y!{L:Z!{L:Z!{L:Z!{L:Z!{L7Z!{LB[!tK:[!tK:[!tK:[!tK7[!tK3!sY0\!|o8@!|o-!vH3\!|o&!s>6!|o,@!|o1\!|o2@!|o/>!|oQ_Q58f!$^6F2FO2S6?!|o~!|o&K!|o%Ip+02H!|o9!sB%p+02G!th$p!}',!#;9K!s[-!|l0?!|l9F!w2&!&pf,S6@!|oIa!|o]]!{2:^!{2:^!{2:^!{27^!{2@_!t1:_!t1:_!t17_!t11!sW,!&Ek0!wM$!|4-A!t&2`!|4&!s>6!|4,D!|41`!|42!$|4-6B!|4QcQ58!&L#Dp+02JO2S6C!|4>S6D!|7jO!|7%Mp+02L!|79!sB%p+02K!tk$p!|K,!|7L!s[-ODS6E!|:-C!|:9J!w8&G!#:$?S6F!|:6e!|:]a!zo:b!zo:b!zo7b!zo;1xfc!so:c!so7c!so/!sU0d!#8s7H!{e-G!t//2rQ!s71!si%!{^,H!{^1d!{^2!&t{-!{[PgQ58f!$XSF2NO2S6H!#8i~!#8i$S!{X%!vN$P!{X9!sB%p+02O!th$p!{l,!{XL!s[-!#8i/H!{U9!w/'K!#BWRi!{R]e!zI:f!zI7f!zI<g!sU7g!sU,!sS0h!zv8L!zv-I!sX5UO2Q!s>12u!zv&L!zv1h!zv2L!zv[kQ58f!$UkF2RO2S6J!zv~!zv&W!zv%Up+02T!zv9!sB%p+02S!th$p!{2,!zvL!s[-!zv0J!zv9R!w/&O!#;_-K!zyIm!zy]i!z27j!z2:k!z28O!z2-L!sX5!z2$!s>6!#61+O!z91k!z9+6K!z&/!se-l!tW8P!tW-M!t?2l!tW&!s>6!tW,P!tW-!&EY&!t#%!{c4!{aGoQ58f!$TaF2VO2S6N!{a~!{a&[!{a%Yp+02X!{a9!sB%p+02W!th$p!{u,!{aL!s[-!{a0N!{a9V!w,&S!{a/O!{aIq!{aK!{[/n!yU8R!&[m:o!&c=3!t|%!sU=!yi,S!{B1o!{B,O!ya,!sc-p!t:8T!t:;p!t:/T!t:1p!#7i1T!{+3!{&GsQ58f!$R]F2ZO2S6P!{&~!{&&_!{&%]p+02\!{&9!sB%p+02[!th$p!{>,!{&L!s[-!{&0P!{&9Z!w'&W!{&/Q!{&Iu!{&Wr!y?8V!y?;s!y?/W!y?1s!zS,Q!y0'!sa-t!sa/X!sa1t!yz2X!yz1!yxGwQ58!&KxDp+02^O2S6R!yx~!yx&c!yx%ap+02`!yx9!sB%p+02_!th$p!z4,!yxL!s[-!yx0R!yx9^!w%&[!yx/S!yxIy!yxWv!xf/Z!xf1w!yI,!&S1&g017mS6T!xJ$!'+s7!&BC3!&>]&O1O1S6UO1S6VO!&DK06W!ss71Q!sO5!tD;1Q6U!sR1O1S6Y!y:<ft!x[3b!x`$!xw9b!x|=!xwL!s[DO;!v~%8oS6ZftO1!s5%:IS6[g01;Q!yE+O2S6\p+02dftO3g01<_S6]ftQ3QQ3\!%av$6^!vH4P!v9/_!#@pL{Q58!&Q0D!vF$O2S6!&1<~!&1<$2g!}r%e!uz$!wy9!sB%p+02cp!x02!wyL!s[-!}r0!&1B82b!}r&_!#5u,!}oH}!}oLiQ!}1%6WQ6XQ!{F?v!v/3!v&%!vK9!vF9!zs$!vKL!s[D!{F$Q6Zfw!$\q$6[Q!{+%gfwO3Q6]fwQ6^Q!zX,!sS$x!sS2hfx!sS%x!sS,!{'Fp+01@Q58f{!{-GfO2S6!&0~~!&0~$2k!{-%i!uO$!wa9!sB%!vE$!th$p!{B,!waL!s[-!{-0!&0~82f!{-&c!{-Rp+01B!#9zM6Zfz!xL2kf{!xL%{!xL/!sG-lf|!sG%|!sG'!xkJDQ58!xs%!xnFjO2S6!&/%~!&/%$2o!xn%m!uP$!xn9!sB%!v:$!th$p!y&,!xnL!s[-!xn0!&/%82j!xn&g!xnVF!xnO!xC'nf~!xC$!wf%!xF&p,3HLbg01=d!w+%!v}/!$B&%FQ!%vl%pp,1Sg01>gS6cO2S6dQ3kO2O2S6!$QN$!%eG%g01@0S6fp,1pO1O2!sc%Q!s7'!t'&2S6g!sf+h!#<u$A>S6iQ1NQ6dQ!sf16gp,1S!sS%j!sS&XS6kp,1F!th&!#<y&!+''$2Q2!#Xx%!sK8!#A9012Q3DO1S6lO1S6m!#=S$n!#=`'2Q3S!srA1Q!sU02RO3!sR'!um2!#Yz%S6oO2S6pO2S6q!|lJI!|l&!&HzF2!t,$r!|l~!|l%3!$s9$32p+03!$s98!sB&p+03!}?$o!zL$!},%!|lL!s[-!|l0r!|l9!$s9%2!$s9U1K!|lOeQ6q!y/$hQ6p!x6JM!x6&!&ElF33O2S6!%=6~!%=6$38!x6%6p+03!%AF8!sB&!xc$!th$!xJ-!x6K!s[/!x60!%=3833!x6%30!x6VO!x6O!x,%FQ6jQ6o!x6JQ!x6&!&C7F37O2S6t!x6~!x6&<!x6%:p+039!x69!sB%p+038!th$p!xJ,!x6L!s[-!x60t!x697!x6&4!x6VS!x6OjQ6og01Bb!#I7Gp!&7>$!v=1;!vB$!vY9;!v^=!vYL!s[DS6ufFO<!#;+$ChS6v!uC0+01N!u='Q6uO8!sO%E4S6wQ!%a]$!sF$Q6uO4!sB%F?S6xQ6u!#RM&GWS6y!sR-p!sR'Q6[!vK/+01!#w/%!#>v$!s~&c!s:0!#;$3Q1=g01HaS6z!x:$A!su&f0O1Q4QQ1@O1S6{O3O1S6|Q!sL++01Pf1O1Q!sB%!x_%i2E1x!xd$E!xd%!s$'!tP$!v84O!v8+!x$2<!x,$!xD9<!xI=!xDL!s[DS6}!wq$Q!wl+!tz$Q6}!w@&xQ6}!#Hx%y!sH-p!sH,!wb3O!wN/O!wb6O!wb7Q!w:2Q!w:4!w55!#5hIV!#5h%R!#5hF<O2S6!$dP~!$dP$3A!#5h$?p+03>!xo9!sB%p+03=!x~3!xoHS70!s^2!#5k/!$dS83<!#5k%9!#5kUX!#5kN!|44Q!|4;!uz%!vC9!v>9!{a$!|4L!s[D!|12R!{;$!wt8Q!w:4!}-:71!|o+71!|o2R!u{$!sH+!|o3R!|[/R!|o6R!|oGT!|oH!ul-S!ul7@!uq$!wa9@p!{'<!waL!s[DS72!vg,2!vg2!yd%!sH+!vg3S!vS/S!vg6S!vgGU!vgD!#4VIZ!#4V%V!#4VF@O2S7!$hm~!$hm$3E!#4V$!s2$B!xV9!sB%p+03A!xe3!#4VI4!s^2!#4V-7!$hp83@!#4V%=!#4VU\!#4VN!{f'U!{f7!um%!v69!v19!{;$!{fL!s[D!{c+!w[8Q!vy4!|T;5!|I2V!|I%5!|I:V!|5/V!|I6V!|IGX!|IF!uS7D!uX$!w<9Dp!zQ<!w<L!s[DS76!vN2W!vN%6!vN:W!v:/W!vN6W!vNGY!vNB!#3oI^!#3o%Z!#3oFDO2S77!#3o~!#3o$I!#3o$Gp+03F!xI9!sB%p+03E!xX3!#3oI8!s^2!#3o/!$j]83D!#3o%A!#3oF!&1o>!#3[-!{94!uM%!un9!ui9!zf$!{9L!s[D!{62Z!#Bg6!wc&!ve4!#4I?!{q3Z!{]/Z!{q6Z!{qG\!{qD!uC-[!uC7H!uH$!w89Hp!z,<!w8L!s[D!v>:[!v&/[!v>6[!v>G]!v>@!#3/Ib!#3/%^!#3/FHO2S79!#3/~!#3/$M!#3/$Kp+03J!x,9!sB%p+03I!x<3!x,L!s[-!#3+/9!#3+8H!#3+%E!#?uO!&-v6!#378!{1']!{17!ua%!v&9!u}9!z^$!v&L!s[D!{1:^!zu/^!{16^!{1G`!{1B!tG6_!t3/_!tG6_!tGGa!tG>!|PJf!|P&b!|PGLO2S7:!|P~!|P&Q!|P%Op+03N!yL9!sB%p+03M!th$p!|d,!yLL!s[-!|P0:!|P9L!|P&I!|PQr!#yiK!y:2a!x~/b!y:6b!y:Gd!y:@!sq'c!t,6c!t,Ge!t,<!z?Jj!z?&f!z?GPO2S7!$}+~!$}+$3U!z?%Sp+03R!z?9!sB%p+03Q!th$p!zS,!z?L!s[-!z?0!$}%83P!z?&M!z?Qw!z?K!xd$e!xx6f!xxGh!xx>!so'g!soGi!so:!ygJn!yg&j!ygGTO2S7<!yg~!yg&Y!yg%Wp+03V!yg9!sB%p+03U!th$p!y{,!ygL!s[-!yg0<!yg9T!yg&Q!ygQ|!ygPi!xbGl!xb:g01I:!#tCH!vj-1kp+03X!vt$!w39X!w8=!#NhI=!s^FfcOG!#sA$JHS7>!#AX%kQ2PQ2Rg01KLS7?Q7?g01KkS7@O1O1S7A!&p/'!&pR'3XO2S7BO7Q1FQ!so-!$S@$3SO2S7CQ2RQ!sc8WO2S7D!sc43<!sX$?!s%$AO1S7EO1S7FQ22!sb%Q7=O2!s]56!v#'!s_$@O1!sW+!v#$!sY7HQ3S!tj$OQ19O1S7G!sW&,2BCO2S7H!sZ$g01LJS7I!s_,MQ7F!w/$O5!sz$!sA,!$3_5!'l{,7JO2S7K!sd&T!sdG!$4B'6l!si%L!$3a'1O2S7M!vI'!s%%FO1S7NO1S7OO1S7PO1S7Q!xn$!t;H!s%$!$5J$!t3/RQ!sk$SLO5!sh1!sk&g01MMS7Sp!+\M&7T!'0A$7UQ7F!zk%5O2!s$3!wV0l!z>%!yB9Y!x,4lQ!yq5!zI4l!yd'!yT-!}/8Y!}4=!}/H!tm6!zOBT!sY7!zO'7GQ!z:&!w5,l!z5,V!x:2lQ!yj+U!sA5MQ!xp9lQ!xF9lQ!w|?!#;5H23!#;5%!$ciF3YO2S7V!#;5~!#;5$^!#;5$\p+03[!xw9!sB%p+03Z!y-3!#7$IW!s^2!#;8/V!#;88Y!#;8%V!#;8O!%lc$5!#k[M!z&+n!|{?[O2S7X!z\2o!|~7!sK5!|~57W!{P4o!|':!#8\3o!{yAo!{y,Y!{C2o!{y,X!sA5!{y;o!{y:o!{yB!u%,20Q!#;9=\O2S7Y!u[120!#4SJ]!z_=!#4SW20!wN;B!sO5!wN>20!wN,Z!vp120!wN,Y!sA5!wN:20!wN920!wN>!#4GI7!#4G$!&;qG3]O2S7Z!#4G~!#4G$b!#4G$`p+03_!xk9!sB%p+03^!xz3!#4GI[!s^2!#4G/Z!#4G8]!#4G%Z!#4GU9!#4GU22!|M?^!{$43!#3w6[!sM7!{O9X!sO5!{O?3!{O,]!zq23!{O,\!sA5!{O;3!{O:3!{O@!u#-4!#3CJa!y[=!#3CX4!vr;Y!sO5!vr?4!vr,^!v<24!vr,]!sA5!vr;4!vr:4!vr<!#3AI;!#3A%7!#3AFaO2S7\!#3A~!#3A$f!#3A$dp+03!$h:8!sB&p+03b!xx3!#TqK!s[-!#3>/\!#3>8a!#3>%^!#3>U=!#3>V6!{nK!u~9!{x$!{nY7!#I`B_!sY7!{x?7!{x,a!{B27!{x,`!sA5!{x;7!{x:7!{x>!t}-8!uXC`!uX48!uXA8!uX,b!tz28!uX,a!sA5!uX;8!uX:8!uX:!~PJ?!~P&;!~PGeO2S7]!~P~!~P&j!~P%hp+03!&c/8!sB&p+03f!th$p!~d,!~PL!s[-!~P0]!~P9e!~P&b!~PVA!~PW:!zTCb!zT4;!zTA;!zT,e!yv2;!zT,d!sA5!zT;;!zT:;!zT<!t{-<!t{A<!t{,f!tE2<!t{,e!sA5!t{;<!t{:<!t{8!|OJC!|O&?!|OGiO2S7^!|O~!|O&n!|O%lp+03k!|O9!sB%p+03j!th$p!|c,!|OL!s[-!|O0^!|O9i!|O&f!|OVE!|OW>!ywA?!yw,i!yA2?!yw,h!sA5!yw;?!yw:?!yw:!sa-@!tZ,j!s|2@!tZ,i!sA5!tZ;@!tZ:@!tZ6!{QJG!{Q&C!{QGmO2S7!+D'~!+D'$42!{Q$4!{V$o!{Q8!sB&p+03n!th$p!{e,!{QL!s[-!{Q0_!{Q9m!{Q&j!{QV!+;LN!xE+B!yV,l!xx2C!yV,!sA6!yV;C!yV:C!yV8!s_-D!t=,m!sz2D!t==D!t=:D!t=4!zkJK!zk&G!zkF41O2S7!%8r~!%8r$46!zk%4p+043!zk9!sB%!{@$!th$!{#-!zkK!s[/!zk0!%8r841!zk&n!zkVM!zkWF!y9,o!xv2G!y9=G!y9:G!y96!s]-H!sx=H!sx:H!sx2!z1JO!z1&!&L_F45O2S7!%7u~!%7u$4:!z1%8p+04!'5N8!sB&p+046!th$!zE-!z1L!s[-!z10!%7u845!z1%42!z1VQf!}e$b!z4SJ!xw=K!xw:K!xw4!s[-L!s[:L!s[0!yRJS!yR&!&IxF49O2S7!'aq~!'aq$4!'uO$4<p+04!$sR8!sB&p+04:!th$p!yf,!yRL!s[-!yR0!'aq849!yR&6!yRVU!#4]VN!xW:O!xW0g01NY!$/XS2Pp+04=!vi$!w$9=!w,=!w$L!s[Bp+01IOG!{D0PQ7TQ7QQ2P!ui/PQ1p!s?$GO2S7dQ7Qg01OfS7eQ1D!tH$!ut'i2F1tn0112F0003!w`%S7f!|U4Q!t78QQ!t+$Q7f!|QLX!|Q&T!|QG>O2S7!'_&~!'_&$4!&HG$4Ap+04!&HG8!sB&p+04?!th$p!xc,!xOL!s[-!|Q0!'_#84!&HG%4;!|QVZ!|QWS!xS8T!xS-!uL$7eQ7eg01QAS7h!'%s$!'{:'!$2J&2!%ZY'S7iQ2Of0O1!yi%!%An$!s8%Q2QQ2RQ1M!sE%O2!sj-!$39,11Q3>!$2&/!s~$j!sw,!v>%!so+!s:$!s2$!,|n%!t&%!'B$D4Gp+04F!xk'!wN%Ep+04Dp+04!yC$Bp!x},!xi8O9Q!+'D24D!#A$&!+'D04Ff1O3S7kO2Q1TQ7kQ1Mf4!v&%!x&-3Q1Jf3!tn+BO!%_Q$!+'P+4GO2!sa'3!t5+!u%$!t$$!s0$Q1Mf5!w-'!to$!-%o+f7!s?'!tq4!,xG$7l!tq&l!,zI7!t\1K!t\%7!t\$!%VvIp!%XN$!w?&8!tH$!sr$!}F1!s@/p+04Jp+04Ip+04H!v>%!wY8f8!}B3!sYDO;Q4uf9!t2$!tQ2!s;$M!tV=!tQ99!tQ/!x01!t-2:p+04N!t3=!t-9:!t-0!'>7&!~u%!~r$f!&?E%!%Ld&Q2Of;!xe$1!sP2g!%uW-!sS,<!s~%Q!v2%2RO2S7m!se6h!%n:-!se,=!se-K!%nG-!%+:32e!y2'!v2+>p+04Rp+04!,|i1!s@/p+04Pp+04O!v`-!vL9>!y#3!sYDO8!$x['2fp!$x[,f?p+04!||$!$R+1!s@/!to8!tj9?!tj3!sYDO4!$mj,f@p+04!~R$!+P@1!s@/!tc8!t^9@!t^3!sYDO1!#`n+h!xq-A!xq%!$&6%fA!$&4,4UO2S7nO7!s`,i!yV1BO!%Ql%!sh-BO1Q!s[1j!#w$BfCp+04Wp+04V!tF$!v23!u{9C!|m1O7!#;h+!$Dp,Q7SfD!u[%LO2!#K#,!sS+l!sP-E!sP$7Q!u[-!s9$!sV/m!t'1F!sY%G!s^%7eQ1DfF!|J+!#CQ2O5!#3m$g01RZS7og01S^S7pf!sf$!sc$G!sc=3i2G3CsdpB112Gi2H4Cdyn!s4$Hi2I3Cmc!s3$Ii2J3CHP!s3$Ji2K3CDL!s3$Ki2L3CFC!s3$Li2M3HT!s@%Mi2N3Ha!-V@$Ni2O3Hs!st%Oi2P3P21!s3$Pi2Q2P8!s2$Qi2R3P22!s3$Ri2S4LHP!s4%Si2T4HPQ!s4%Ti2U2HB!s2$Ui2V3L!tP&Vi2W3R!s3&Wi2X5Hnode!s5$Xi2Y3L!u-&Yi2Z3HRN!s3$Zi2[4HPQ!t`%[i2\2H!si%\i2]3Ht!+M<$]f0Q7hg01TjS7q!#AL'7iQ2OQ7qO!#A61!s9$!#A7'!sG&O2Q!#@e7!sf+N!s3'!#@gRFp+04E!{j'Q7qp!#@c;+04?!#@hLCO2O2S7r!#>x5E!#>x$sO2S7tQ1TQ7s!ua/!#@o1!tb&!tw$A!#@p4FO2S7u!sf+!#@t0BO2S7v!#@w%B!vn0!#@x2!s@-!u#4!-;`$7w!#@y%w!#@y%S7x!#@|>JO2S7y!th-!#A$M^!wX2!#=}$!#4_0!sA0p!#@J1!vP$!ws8Q7q!#7^2!sZDO;Q4u!t>&I!tT8!#BXR!tT2!#A->!t0&!#B7R!t03!#A05e!'D+$7z!#A3/!xx&S7{!#@P3f!'=R$7|!#@S%7{!#@F%I!#A,%}!#Al8UO2S7~!s[,!#AU'!#@q4d!#@q2!uu&!#<J$!v88!#@n8!vL$!xpK!sZD!#@t-e!#@t-!tR&!#Ba6!sA0p!#BbK!tm6!#BcD!#@w-!tF&!#BX6!sA0p!#BYK!ta6!#BZD!#@z,g!y@$!#@'%!#7N$!#3c'TO2S80!#@9-h!y<&!#@a/!s\%!sO1i!#@bB!ue&!#@^8!ut$!|II!#@d-j!#?_/!|;'81!#@h;kQ81Q7QQ7{!#@~2!s?$!#@A%6WO5!'XD%6W!#W-%G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!-n%$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!#=U$!#=S$VES82!#=S182!#=S3!sJ$!#=S'!sG%!#=S;!sf'N!s3'!#=Sa82p!#=S[!#=?$!#<}-!u3'!#<}2!t4%!#<}1!#<p$8!&>?'!#<c0!u~+!#<c3!v@,!#<96!#<+$!s|&!#<+W!t{%!#<+7!sA/p!#<+L82!#<+Y!t>%I!tT8!#<+S!tT1!#<+?!t0%!#<+S!t02!#<+/!#;w2!x4%S8!tY,=Q!#;j'83Q!#;]1!#;P'83!#;PP!uA%!#;P7!sA/p!#;PL!x<5!#;P]!tR%!#;P7!sA/p!#;PL!tm5!#;PQ!tF%!#;P7!sA/p!#;PL!ta5!#;PQ83!#:r+82!#:r3h!y/&!#;C0!sO6!#;CD!uX%!#;CS!{`3!#;C=!{_'4!#;C>4Q7QQ83!#;C44!#;C+X!#;C+X!#;C~!#;CXW`S85!#;C25!#;C45!#;C/5!#;C@5!#;C-5!#;Cd5p!#;Cn5!#;C95p!#;C;5!#;C9!#jz:!v@-!#;C=5!#;C]!t{$!#;C8!sA-p!#;CM5!#;CZ!t>$I!tT8!#;CT5!#;CL!t0$!#;CT5!#;CM!x4$S86!#;C76!#;C<6!#;CQ!uA$!#;C8!sA-p!#;CM5!#;Cn!tR$!#;C8!sA-p!#;CM5!#;Cb!tF$!#;C8!sA-p!#;CM5!#;Cb6!#:r,5!#;C96!#;C25!#;CV!uX$!#;CT5!#;CL!{_&7!#;C>7Q7QQ86!#;C47!#;C+Y!#;C+Y!#;C~!#;CR!#io%10301010!x^$9p!$B{%!$J3,jp!$\>&]p!,H:%!'9J+!+6e$[p+01Wftfpfl!+|K%6f2f1OFi2^2t!,4]$^!#8H&oQ7pp,1tO2S88Q7f!+%T%DQ7f!s+$!vh'W!$&a$f0O5i2_1z!u3$_f1Q8!+&g$!sO+V!$'2%88O5g01Y;Q7p!sj'g01ZGS89p+01L!tD$6Q!$1Y-WQ88!$2I$[Y!tf-:!$<41W!xD$8!%5-$8;!sX%\]!sX-<!sX:7GO2S8=Q7Fg01]aS8>!sX$1!t/;VO2S8?!sU%_@S8@!sU+!sR43BO2S8A!sR%`ZS8B!sR'!#?Q+!t1-X!ua%Q!uS4XQ!uH$Q!u:4XQ!u/$Q!u&:XQ!tw$Q!tr7XQ!tg$Q!tb3!$5GI_!$5G%!'BUF4EO2S8C!$5G~!$5G$!,`=$!#=T%!#4?0!$5G&!#>o-!$/k1!#4@7!$5G6!s[-!$5G-8!'9A84!,`=%4!,`=U2a!$5GVZ!y^;[!y^;[!y^A[!y^>[!y^<!sg-\!tG;\!tGA\!tG>\!tG8!z}Jc!z}&!'AFF4IO2S8D!z}~!z}&!#ti%!$2~6!z}'!#F'R!z}7!s[-!z}0D!z}9!,`O%4!,`OU2e!z}W^!yC;_!yCA_!yC>_!yC:!se-`!t+A`!t+>`!t+6!zGJg!zG&!'@2F4MO2S8E!zG~!zG&!,`e$!#E3%!zG9!#I_8!z[$!zGL!s[-!zG0E!zG9!,`e%4!,`eU2i!zGWb!y$Ac!y$>c!y$8!sc-d!sc>d!sc4!ycJk!yc&!'>wF4QO2S8F!yc~!yc&!,`y$!$7_7!yc'!$7aR!yc7!s[-!yc0F!yc9!,`y%4!,`yU2m!ycWf!x_>g!x_4p,3Hsp!u=$NQ6_!u3$O2S8GQ1N!s3$Q3kO2S8HO2p,3HS8!#I2%3wQ1S!&gR$ttQ!#^o,!t#&2S8IQ!#^s,!s=%!#^t'!sL'!#^u%S8JQ!#^x2!so,K!#^|$!si'2O2S8LO2S8MO2S8NO2g01b9!sE&!tm&v!tB-RO2S8O!t~$g01cN!sP'!t?$38!vH,2S8PQ1N!s7+Q1OQ21O1S8!{&$R!t8$de!t80!%@,+pQ2QQ3S!su-!xa-3g01f<!tH-!vP%jQ!%X|,8S!s:$S!tK,!$O2'!%[5+S8TO2S8UO2S8V!ud,!s\+!#K^$W!ud$S8X!~l%8VQ8!,KeI36!~:%32!~:G\O2S8Y!~:~!~:&a!~:%_p+04^!~:9!sB%p+04]!th$p+04[p+04Z!~:M!s[-!~:0Y!~:9\!~:&Y!~:U38!~:N!x,$g01gS!yW36WQ88!#h,$88Q6YO!|'$Z!y-,!#Q`'[!y$&\!y$&ZQ8\!y$J!%A#%3!%A#F4aO2S8!%5U~!%5U$4!%A#$4dp+04!%A#8!sB&p+04b!th$p+04`p!yA$!y$L!s[-!y$0!%5U84!%A#%4!%A#U3!%A#N!x,$g01hh!y$-NQ1SQ8:O2S8^Q1TQ8:!,p~%1OQ1:O1S8_O2S8`O2S8aO2g01j=S8b!#Xr'39!#cp$!&ud3!-Sb-O1S8cQ!#Y=$np!->f$!,]#$!,]9-eQ3SQ!t=%d!,ou+8_O!,ou&8`!#n3,000S8e!,ou/8_!,ou38f!,ou/!sh0!sF$gQ3r!{W,h!sN'8O2Q!,r+&Q8[!tF3iQ3r!#8{2!u#'!#:m+!s7'R!s1+8O!sp3k!,i@/3r!#7;2!,u6&!#8A-m!ti-W!sw3np!,`hr!,_v?;Q4<Q!,iT+8oQ4ZO7S8p!,`u'8o!,`/B!s+$?S8qp!,`&'!+jN%8r!u^%!s3%s!x%-!,_r%S8tf0!sJ$!#eQ$8cO2S8u!#?g%v!||$+020O!,`%Gi2`!,oh%!sU%`i2a!s7&4!s7$ai2b!s7&!u>%bi2c!s7&!uI%ci2d!s7&7!s7$d!{Q68dQ8eQ8fQ8gQ8hQ8iQ8jQ!xy28lQ!x:vZ!x=@g01kNS8wQ!,m:%:Q1D!vq$O3S8x!xX$!,vH$AQ10Q3gO1O3S8y!xk+zO7S8{!,f_+!yP?!sv&!,w#'!y:H!y7+f1!xc%f0!tn$!'+-&8|!s=&1!s=&!,{E0!,f?+3t!y1R!x~%!xs%!xh%!x]%!xR%O:Q1FQ!',I$8ug01l1S8}Q7!',M$!s>$g01m7S8~!s;$p,1S!#<p%c!,{;$90O2!sQ'!si%n=S91!si0Q1pQ!s9&!#6o+3A!#6b%2S92!s~&!ss%O2Q!#7O-:!'0z$!#7,%op+01j!zZ~!zZU!,vdD6_O2S93!#3y/!#3v$94!z4I4;Q4<g01oFS95Q1DQ!s+%!{S+3[!{S$96!s6'T!s6%7!zeYQ1NQ6_f0O2f!wg$8!#7]%3QQ3Qf1!t=$S99!'I;$9:!zk:8H!#>p%3HspO3S9;!zpe!#4D~!#4Dq!,zM%!#3n'O7S9<!#3kIw!xR$7Q93O3!#3vcf0!#3n&9=!}E':!zS$!#3o<8G!x&2>!x&e!#3t-1p!'<1%2S9?Q!#3z1Q!#3u%Q6^!#3t$6_!#3t%@!#3t,9?Q!#3o292!sY%!sN%O2g01oi!#I$-eO2g020KS9AQ!,h9+!s@&!,uu$4e!#FN+!#If1eO2O3!s:2fO2Q1aQ!sv4g!sv+!'@0,!#KKIE!#KK%!-e$8f!&kR~!&kR$5!,7?$4np+04!,7?8!sB&p+04lp+04kp+04jp+04!,7?L!s[/!#K8,f!&kN84!,7>%4!,7>,S9B!#K:KG!#K:K1!x:2h!yL%oS9Cg021PS9Dg022YS9E!#:C%?g023`S9Fp+03Cg024eS9GQ1Dg025BS9H!%/t$SQ!s0$Q2P!s/&3\!s/&!#Y}'!sQ%+04f!s1,i!sK&!sf+!s/53H!sA=QQ3VQ3<O2S9I!s:'W!sC02PO2S9J!s`38:!s/&!#IS'!t253}Q1D!x@$!s$<S9K!s5/g025bS9L!s0$6jS9M!yi'!y_2!%Vw$O6g0289S9NO4S9OO3S9Pg029>g02:GS9Q!&7t0!s%_QO1S9RO1S9SO1S9TO1S9UO1S9VO1S9WO1S9XO1S9YO1S9ZO1S9[O1S9\O1S9]O1S9^O1S9_O1S9`O1S9aO1S9bO1S9cO1S9dO1S9eO1S9fO1S9gO1S9hO1S9iO1S9jQ3LQ7FQ!uG5!sF%kO1S9lO1S9mO1S9nO1S9oO1S9pO4S9qQ9HQ!zU$;PS9rQ4Eg02<YS9sg02=KS9!}2,1S9uQ!s\%vQ3}Q9!x,$S9wg02>T!{7'!%PM'4i!s'$fl!$--$!zN%1D!#Ym$!wr$f0O3!|J$_!#=4B!#=-8Q!#='A!#<R@g02?_S9x!#B9-!#;h>!u2+f0!u/%!-77'53O1!#;+^Q3v!v<%!#W0$2QQ2Lg02@FS9y!&?M$9zO2S9{O2S9|O2g02@f!~>&|g02A!#gl'S!#5i$2S9}!$De%iQ9|O2S9~!#]i$!s>-!t;-!#U$$:0O2S:1O2S:2!t3$B4Q9}Q9~Q9}Q:!s7$]!s7$}Q4Dp-0Q9}!#f3$2CC!v;$DQ1T!v>$!vO$E!s4%!#4z$ChQ1Tf1f0O2O1i2e1y!sJ$e!sP%!yD,!$7b$!u<&Q9|Q:1g02DFS:3!t1'!s%-3R!t=0!s18!sJ$!x`$!tY&DlS:4!tg+EOS:5Q3R!tj&4O2i2f1m!sc$f!s+$BQ3SQ3S!$9L%3SO2Q9{Q:0Q!ta82Q!taE!sJ$!ta+Q!t\'Q:5Q2Q!tW,!tR02LQ2L!,<x&LO2Q9zQ2Rg02F3g02FXS:6!tS,9yQ9y!tK::6!sl&9y!%:#$!s>&7FQ2R!t/'RO2O<OBOBO<O6!}SIeQ3SQ:0O2!#]a+:0!#]a':1!#ZV0!#]^/:0!#]^2!#][/!sb0!sC$!~gS!#Hl9P!-<IB8o!#HwD?!#Uz/1!+\=$!#Uw%:7!#HGD!sb$SQ1FQ8s!|2$Q8`O!$P<0!#3l%5p+04`O2!#3q^!s+$di2g!#ZR%!sm%gO4O3O6O8Q1VQ40!'DW$:8Q:!07z$KQ1?Q:8O1g02G7!#87%@!$KA$g02H8S:9Q!#@Q$DQ9G!ys$H!#@GTg!s1,jQ!#>90Q9LO3Q!#>/+!#Dm1!'ad$O6Q9NO4S::Q9jO2Q3LO2O1Q7FO4g02I=S:;Q:8!,H_,Dg02I_f0O1Q:9Q::Q9pO2O3O2i2h2bs!wf$hO2eQ!#C5+Q9OQ9qO4eS:<Q9CQ9DQ9PQ!#;V+f0Q1TQ:9!sN$uO2S:=!s4'pO2S:>!su6vO4eg02J\!st%O2S:?O6O6g02K=S:@!sS0H!sK$qQ9wO3O4S:AeQ:Ag02LES:B!sB$!t''@Q::O3S:C!s['v!sd,!#=T+:DO3S:Ef0O4Q!t9+@Q::Q:EO4S:FeQ:FQ4U!#G;&!#K-%2}O2S:G!+tx3!sD%33O2S:H!,4B$:I!sG69O2S:J!,4O$:K!sG6@O2S:L!,4\$:M!sG6CO2S:N!,4i$:O!sG6KO2S:P!,4v$:Q!sG6!w0$R!,5'$:S!sG6YO2S:T!,5;$:U!sG52MO2S:VQ!+-?04h!-_h&SO2S:WO2O2O1S:!t5$Y!sl6UO2S:ZQ!sG%[!sG6WO2S:\!+$T$4h!w}%]!sN6\O2S:^Q2NQ9B!sL%_Q3nO2S:`O2S:aO2S:bO2S:cO2S:dO2S:eO2S:fO2S:gO2S:hO2S:iO2!$/\$4UQ:IQ:ip+02_!s4$KQ:hp+02[!s4$MQ:gp+02W!s4$OQ:fp+02S!s4$QQ:ep+02O!s4$SQ:dp+02K!s4$UQ:cp+02J!s4$YQ:bp+02!y|$:[Q:ap+02B!s4$]Q:`p+02>!s4$_Q3np+02=Q1^!,6t0!,6~,!v5+:GQ2NQ!#4H'E!#4H]h!s1,k!#4HA!#R<1i!#4H0jQ9tQ2~O1S:k!+4P2:H!t~&:jg02MTS:lQ9!sW$3!$R{$:m!sY4J!sY+Q!sT,;!sT%n!sT4L!sT,9QQ9kO1S:o!sL4N!sL0!#Jn/oO1S:pO1S:qO1S:rO1S:sO1S:t!sl4P!th7L!th%u!sT4R!tB<!t-%vO1S:wO1S:xO1S:yO1S:z!sl4T!uV1lO1S:{!sL4V!th0:og02N]!sW$nO1S:|!}n$O2S:}!}n%~!sd0ZQ!s72\!su-|!t;4^!t;1|!#8c$;0!sO&3n!#VH$!s$5S;1eQ;1eg02OfQ:j!{%&Hg02PoS;2!#:\$QOS;3O2S;4g02RXS;5Q1DQ;3Q2|Q:kO4Q9HQ;4Q!s=+32Q:m!s=68Q:n!s=6?Q:o!s=6BQ:t!s=6JQ:u!s=6OQ:z!s=6SQ:{!s=52LQ:}!s=6T!s=9VQ:|!s=6[Q;0O4Q3}Q;4!#Va<S;6O3S;7eS;8Q;7Q!,H3$3tQ1T!#}z7!s%~!s%H2;O1!s$AS;9!sIC!s$AS;:O1S;;O2S;<!#P@$1!$%k&2PO2S;=Q1TQ2PQ!sJ%>O2S;?!sM03\O2S;@Q1TQ3\!sM&AO2S;B!sM0!$8^,;CQ1T!$8^/!ui&1Q11Q3!tk-DO1S;EO2S;FO2S;G!sx&!#R3,!sc%;D!sV%HO2S;IO2S;J!tK/p+04lO2S;K!s^&lQ!sQ%LO2S;M!tv01SO2S;N!#L5%!sM%OO2S;PQ1FQ!s+/!ux,!sK$Q!ux$H!ux&RO2S;!#?J$FQ!su+2<O2S;TO2S;!z:$!s+%!so+9!u1$VQ1TQ9I!uQ':!uQ%WO2S;XO2S;Y!tK1!s?$Z!tK$WQ!sM%[O2S;\!t%1JO2S;]!t%$J!sM&^O2S;_!tr3!sB%`O2S;a!sB&!$/`'1OQ;9O1S;bO2S;cO2S;d!sJ'mQ1T!$<V8!xF&E!z71eO2S;fO2S;g!tN$a!s+&3nO2S;hO2S;iO2S;jO2S;kO2S;!x1$mO2S;!sI$oO2S;pO2S;qO2S;rO2S;sO2S;tO2S;uO2S;vO2S;wO2S;xO2S;y!,Or$3tQ;<!#\pY8qQ8tf0Q!$&Y+8O3S;z!#Nb^!tYY!#tS[!$$OJ!#RK%:Q1D!{;&{!#sbV8|!#RD$;;!$$9C!vi$|!vi_!,T>$;?Q;y!s/$=Q;>!v}\!s%%Q!#Y\+HQ3~g02S8S;}g02SdS;~!#=-$TMS<!sP$7!&GS$O2Q!sA$Q!s<&AO2S<1!s4'@O2S<2O3S<!#i\$U6S<4O2!x:'O3S<5!-wP+2UbS<6!wX$HQ1Df2O2S<7f1Q!s;&!/#p$f3!s64!sU%3O2S<8!#GS$S<9!$$K|7jO2S<:Q4<Q!-x#$3f!-wD+<;Q!-o`95O6O7S<!#{7,!tgtiO2S<=!tg,1!/g<%2S<>!to+?!to;6O6S<@O7S<A!trZ8o!t&;7O6S<BO7S<C!t&C!tL/!$9hD!$4R'<>O3S<D!}p+!s$%!-roBi4__x!#a`$ii2j4__x!#l$$j!~:%i2k4__p!sH%ki2l4__p!sH%l!|H6!#9}$7jf2O2!zO%E!s:'i!s:$5O2S<!#:M+!{J%Gf7O2S<H!sQ,4O2S<I!s=%J!#=G&pf4!sf%K!#bQ0!s+2!#3y&!1-D$j!#4,$!s+$k!s+$lf0Q8vQ8NQ8U!$?K,!$@;%p,1SfJfQp!,Pq$3HttO:S<L!#4[^!#4Ga!w$1!#4M%Q;}!#4$0N!#49&g02V@S<M!s1&iQ!#fv%S<N!sR'FO2S<OO3Q<!#RI$!#4C0!#9Y'!#3n$!#41,<8f4!#4+14!#4+%!wx$!,da%!#4%Y<;Q<@O7!}2Z<B!#3@W!|N%<>g02WRS<QQ!#3T'!vR%R!#3Q&!uW$SO!$0M%<:!#3V'T!-}V]<S!#tP'!#3>88O6S<UO7O7!v7\8oQ8zO7S<V!vx[!#60;9O6S<W!th/!ui?<DQ4?Q!#?C,!#4QF!#4I$!#4A$i2m4__x4!s4$!#r$$?!#4G$!#4?$i2n4__p!sF%!|N=!#4S'3O2f4O2Q1Ff6!#4A&pf2!$_N$f!+T=$!#;3$X!sE'!#{x$!s`$7!#T~$Q1FQ<G!sb+!$Bc-<Y!sC$I!1BL$TQ<K!#AS0!#4jHm!#4p4!s+$nf0Q8NQ8LQ8I!#4y/!$`{+!#5&=<!#5#^!#B\%BQ;x!s/$@Q;A!#F[~!#F[5!$@vOQ96!#FPV!$@4'99!#FQ6Q!$?e`!vO~!vO8!$>hI96!}\2!vOO=Q1TQ99!#Iz9Q!$>2`!z4&GQ;w!s/$CQ;F!vc~!vc7!#Er\38O2!$H}4!$UrS!$Gw/38!$Gw&Q!$Ui6f0Q8R!#Yu'fO!$OF`!w0~!w0O!$GHG!$T^%Q!/Bo,!#RiUE!se,!$GJX!tO$2!#Rt%E!$G>:P!wil!|/&JQ;vQ4UQ9}Q;I!#XMa1Tp+05!1b?-!s6$p+04`!yf~!yf?!s%5Q!#=t/!#GG4OQ<!#FdD!s+-!#FZ&2Q<PO4f5!s7'O4!#G0-5!sT25!#G0%5O2O4S<Z!#G0aBO7S<[!#C9ZU!s@<W!|i<!#Cj8:O6S<\!#C`AS!/Lu,2!/Lu-!#F5\!#=lE!#Hh$2a!t?+!u:;;O6!tV]!sy9<O6!#3QF!#IW'!u~y!#X;/7!u~D=!u~1!#5`KH!#Z~,]!#I-&!#I0N!#I$$i2o4__x5!s4$o!#63%B!#I6+!s+$ni2p4__p!sL%pi2q4__p6!s4$qi2r4__p!t0%r!~kH!#Id'4!#V}&^Q1Ff7Q1Ff8Q1Ff9Q1Nf3!%aO/!#WD&5O2!1\0$Ff=Q1Tf3f5!sG-7i!sv%_!1Tv&5!vH$!#IU=!#I[Bo!#8d$!s+$!#Ia/!s+$p!s+$q!s+$r!#Is$!#o\&53O2Q8vQ8KQ8J!#J-1!#uI$!#J23+053!#J3++04`!#J8%A!#7|^!#9y%MQ;u!s/$KQ;L!#>x~!#>x6[!#B4Z4\!#A~:1Np+056!/Q]&56p+04a!#B/~!#B/~!#B/2O!~s-<]!#@{T4R!#@t'H!#@t9!#SB+!v]$!vdm!z/&PQ;t!s/$NQ;Og02X5!tl$Ng02Xc!s1+YXO3Q1SO4S<`Q4Dg02Z=g02ZcO2S<aO4S<b!st'sQ!s2,r!s2'SQ;q!s/$QQ;R!#r+~!#r+6p!#g=W!#KD%GO2O3S<c!#FOV!$yr&!$sU$3GO2S<d!#OF7!#uu~!#uu~!#uu?<c!#Ro\8|Q1TQ<d!#Ro:!#u[gUQ;p!{b'TQ<`Q!{1%e!sC'oQ!s2&YQ;n!s/$VQ;X!#z'~!#z'^!#ZN$!$tA-BQ4KO3S<f!{<4;O2O3O3S<g!wc[!$&9$QQ3V!{D&;!#`H$h!wuv!#37~!#37]<g!#Cp,WO2S<i!#3+ZTQ<h!sj$!~zt!{Q&\Q;m!s/$ZQ;[!{$~!{$k!zr65!zr'j!zrl5!zr%k!zr~!zr~!zrXjQ4?Q!zg`k!zg~Q;_Q;l!s/$]Q;^!#xNq!#xQ;O!$,d+O!s/'M!s+$!#xH'EO2O3!sB41O3Q<2!$A5&!#x]L!s+%Pf3!#Xp,5Q!#XIH!#X&vTQ<W!#SqF!#ua[!#W;L{O2S<l!#T>'!{3@l!#V$h<?Q<\!#U6K!#4T0<DO3S<m!|^+!#U9Z!s+$!#U1;!{9?!#TE+Q<Xf8O2O2Q!#v?$!#T:$6!#K&$6!#T1+<_!21:$!#5f05f6!#Tu$!#T6v!#vq%M!#Si2!#dR/!#vv9!#Si,!#om_!#3Ta!w8-!$92'Q!$8=D!$6vD!$5LD!$4jl<m!#8N1!zlX!z`1!v?6EQ<FQ<HQ<JQ1T!yy&<KO2!#910!ypI!yd0Q!$2o`!#9[%aQ;k!#Io&`!#Io+!#IZ$dQ;jQ4UQ8^Q;c!#lta8aQ8:fC!#X>~!#X>~!#X>1:!#rmXbO2S<oO!#rp[Tf0!$qx%!#Xz%b!#rp:^!w4f!y9&gQ;i!xt$mQ;f!#{s~!#{si!$DE%!#{km7j!#{kC!#7o+fJ!#{k~!#{k~!#{k[T!#{k`e!#{kcT!{y-e!{y;S!wil!#6:+hQ!#6%%aQ3nQ<n!$mS=!s$3!yr$!#@$%g02[IS<p!$me%F!$me]i!s1,l!$meAo!$mj0j!$me/<qQ9iO2S<r!$9/%rQ;;!#nx'!$[1&<pQ<qQ9kO2S<s!sO&s!sO>lO2S<t!sO&t!sO>mO2S<u!sO&u!$&#$!sO8nO2S<v!sO&v!#sn$!sO8oO2S<!&zx%<w!sO=:pO2S<x!sO&x!sO>qO2S<y!sO&y!sO>rO2S<z!sO&z!sO>sO2S<{!sO&{!v==:vO2S<|!sO&|!&}=%!sO7wO2S<}!sO&}!sO>xO2S<~!sO&~Q;W!sO;yO2S=!%0K%=0!sO=7?Q:yO1S=1O2S=!}V%Q=2!sW@=1O1S=3O2S=4!sW&4!sWA3O1S=5O2S=!#IS$Q=6Q;b!sW>5O1S=7O2S=8!sW&8!#40$!sW;7O1S=9O2S=!$Ay%=:!taA9O1S=;O2S=<!sW&<!sW'!$qI<!s$3S==eQ==eg02\N!z~$HQ;2Q:6Q1DO2S=>Q;5!s4%Q9iQ;;O4S=?Q9HQ!s@0k!s@&@!s@4l!s@&A!s@4mQ;EO4S=B!s@4nQ;HO4S=C!s@4o!s@&D!s@3:p!s@&E!s@4q!s@&F!s@4r!s@&G!s@4s!u+&H!s@4vQ2<O4S=I!s@4w!s@&J!s@4xQ;WO4S=K!s@4y!s@&L!s@3=1!s@&M!s@43!s@&N!s@45Q;bO4S=O!s@47Q;eO4S=P!s@49!st&Q!s@4;!s@&RQ3}Q=>O1S=SO3!s$IS=TO2S=UeS=VQ=UQ4UQ!#@s'1S!#8i+51p+050!#8s'lp,2BCQ7@f0O8S=W!{>&W!'2>&=XpB!+iz$F!swQ!$cH$!s|%Y!s|&Y!s|+Z!s|%S=[!t#TA!sz%\!sz&\!$&z%S=]!sz'^!szTE!sz%!%uZ%=_!2Bl%S=`!sz'a!szTF!sz%b!sz&b!ur+c!sz'd!szTN!sz%!0bH%=e!#5g%S=f!sz'g!szTO!sz%!0l7%=h!tv+i!sz'j!$p\$=kO2S=lO2S=mO2S=!s:$oO2!$[Q$]XS=p!t5$f0O2Q=X!%H3%Q4UQ=[Q=o!{I$!sH$0!sH%Z!sH/^Q=n!so%_1!tq$!sJ%]!sJ/aQ=m!sJ%`9!u8$!sJ%`!sJ/dQ=l!t8&,2BC!sH%c!sH/gQ=k!sl%aR!&\e$g02!&3j&f0O3Q;b!#RpY!#Hr3!#c~$!#Hw+!#_ZB?Q!#PR'!#GU:Q!$v^%bO2f0!#Fi_3Q=f!v7/jQ3n!vY%g02cX!v/+2Q=i!sN'!#G'2!z+2g02dlS=q!#Fl%H!#Fl]k!s1,n!#Fl@!{?9!#Fl&=r!#53$3S=!#FE%=s!'ZF+!#505=qQ=r!#4n,3S=!#FU%=t!s_GA!sZ%!#F`%=u!#4N%!sZ@E!sZ%!#Fk%=v!2Ot+!sZ=F!sZ%!#Fv%=w!tjGN!sZ%!#G%%=x!#3F%!sZ@O!sZ%!#G4%=y!t61!#A-2S=zeQ=zeg02f2!xu&G!xu^j!s1,m!xuB!xp,n!yW$!xu/!#<Z27@Q2<!s=6!+?K&!sB7AQ22!s=6EQ2?!s=6F!sk9NQ;b!s=6O!sT%!#>-32S={eS=|Q={Q4Ug02g<!%GS%DQ=rQ;5g02hES=}Q1ag02iLQ!%`#%JO3S=~Q1vO4S>0O4S>1Q3nQ4U!xK&3MO2Q1NQ7KQ3UO2!$3u~!$3usLO2!%RK'!$3r^LO2!#VP:!%&v':!#[9~!#[9s!&+DK!vp17JO2!%w_^!&+>,7J!&+>H:!#ZFc!#4V'1pQ:9Q=rQ9jO2S>!%T0%!-3M&>2!tb,O2eg02jSS>3Q=rQ=~O2e!%qz$g02kYQ!|U$Q>0O3g02l6!|x-g02m;!sF-S>4O4Q!sm%>4O2!%r/,101eQ>1eQ1^O4g02mX!}h/!#OS$!so$O2S>5Q>0Q3}Q>5O1O3S>6O4S>7eS>8Q>7g02nbS>9p,2fxQ1Xg02ooS>:Q9]Q9HQ1aQ4EQ3!sq$!sc$;!s<$?Q;3O1Q:;Q;3Q9p!#}C$!s<&!sN%<Q;6Q=TQ>6p+03I!#7>Wl!s1,o!#7>1S>=Q9L!#7?,2!#=;0!-1}$O6S>>Q9NQ2e!%y5%EQ1`g031HS>?Q9tQ1fO1S>@!vQ$3Q9Q!#7A$!s4,!%/J%!s9':{!sB-E!sP0F!s40N!s40O!s40P!su,lQ:}Q9tQ2RO1O2S>A!s?'k!sV'p!s/'u!sh,9U!sv/9V!s40W!s40X!s40Y!s40Z!tV,m!s/'n!s/&;0!s/&!ta,o!sa-`!sa,t!s/'u!sa3:z!sX-e!tI0f!s40g!s40hO1Q3}!ya%3!s$aS>BQ3}g032RS>C!+U7$=;O1S>!#Vi&!#XD'!#X3'!#Wz'!#Wi'!#WX'!#WG'!#W6'!#V}'!#Vl'!#V['!#VJ'!#V9'!#V$'!#Uo'!#U^'!#UM'!#U<'!#U''!#Tr'=R!s/&!#?G-;W!#?G<!sB8A!s=9E!s=9F!s=9N!s=9O!s=9P!s=9Q!s=89R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=%!#\~L!s$cS>!}~%}Q=~Q3}Q=}!#:Z$FQ3}!#<0%=!%Xx$>G!sF'Q9HQ;2!s%'3!#d~$>HQ:6O2S>IQ;3O2S>JQ;5Q!s4$!s/$HQ:6Q;5!sV%!#Gd$O4Q7FO4Q9p!%T|$>J!tJ%KO9S>LQ:EQ4DQ;2g033YS>MQ40!%iM$2S>N!sz$!s9+Q!sU$O4S>OO2Q1KQ>Ng034cS>PQ1XQ!#=a$4EQ>;Q><g035eQ2e!#=4$g0372Q1DQ>=O2Q>6O5S>QQ!%j`&8Q>OO3dQ4FQ59!3W@&f0OL!&6q,Fg037RS>R!#NE%J!#NE]m!s1+50!#NEA3!#>1/4n!#T</>Sg038XS>TQ>LO1S>Uf!%l9&!1+4039]S>Vg03:fQ;6g03;oO2S>WQ>U!#Cc$vO3S>X!%hZ'!0:Z$S>Y!%hf%L!&5T$S>Z!#E_,0!v3%=3S>[!#Bs%FQ>SQ>LO4!&:54J!#?~%!06]$S>\!&:8'0!%_E%!uD$>8S>]!uD&^O2O1g03?;S>_Q>S!se$g03@CS>`!sJ&aO!0e%&!#S8$pB!&7,$!x$/Q!w{+K!w{^n!w{,1!w{B4!x$04o!w{1bQ!wn0!w=+!w4+!+Rd%S>c!w42Q!w/+GQ>b!w/:!+WQ%3!+WQ$S>d!w/5bQ!vz%Q>_Q>b!sv&!vh9!&?[I!-Ml%3!-Ml$S>e!&?^-g!&?E%S>fO!&?Hh!-MF$56p+05!-MF8!sB&!wT55!-MFL!s[/ODS>!#g4$!&?C55!-M@%5!-M@1!&?/6O!|h%h!&?20S>i!w<-!&cI0!{&2M!{&]50!s1,3!{&B!v^21!{&1j!{&=>hO3S>k!zy<IQ>j!zy/!yB-!z_+j!z_/j!s\&!z_3!v40N!v4^!s1-4!v4B7!v912!v41lQ>Uf1!v45!xk+P!~8'm!v=<JQ>l!~8:N!|s&!3Iz$S>n!|s-!vW&l!vW/l!sv&!vW1!~0J!-Sf%3!-Sf$S>oQ!}tl!-S+$5:p+05!-S+8!sB&p+0!tS$!w=0!}tL!s[-ODS>p!}t<!-R~%54!}tE!&ek$>q!}t3r!}t<!z`+P!z`^3!s1,6!z`B!vS24!z`1sQ>Uf3!z`54jQ>qO3S>t!zW<M!u>&Q!u>^4!s1,7!u>B!xp25!u>1u!#3H/o!{o+4!{o'u!{o/u!u6%!{o4!uz2!1'2%3T!}\'v!v'<N!v'&R!v'^5!s1,8!v'B;!v016!v'1w!#369R!}y&N!}y&x!vE+5!vE'w!vE/w!sS%!vE0!#34IU!t9&!1tz$S>y!#34l@!#34$>p+05!-M38!sB&p+05<!vL3!#34K!s[-ODS>z!#34;;!#34%8!#34DW!&V34S>{!#>#<!#9%-xf9f1O!0c1%3V!zQ'|!zQ<Q!zQ&U!zQ^8!s1,;!zQB!w:29!zQ1}!}V0y!z7+8!z7'}!z7/}!u6%!z72!uR-!#6B&V!uR^9!s1,<!uRB?!uW1:!uR1~!|}:!-Yv%3!-Yv$S?0!ul+9!ul'~!ul/~!sS%!ul-!|{JY!t7&!1xN$S?1!|{mD!|{%Bp+05!-Ie8!sB&p+05@!vJ3!|{L!s[-ODS?2!|{<?!|{&<!|{E[!|{6?3!#=-<!yr'T!yr&X!yr^;!s1,>!yrB!vX2<!yr0?4!yr/?1!yX+<!yX&!ty%Y!ty^<!s1,?!tyB!xX2=!ty15!{2-?5!zN%!{20!zu3!-UN%3!-UN$S?!04?+=Q2N!#n_$?7!sH,O3S?8!&Qt+!v1%!s[2!v1+Z!v1^=!s1,@!v1BC!v61>!v119Q>@!v1+9!u@%3}Q>CO1O3S?:!v9<[!v9&!0,&$S?;!u\+>Q!v1%!s@%!{E'ef0O1Q?8Q56Q!0k{'gQ?7!1t+&fO!0km01g!0km'?7O!0km$pB212C!|U'!1dX$f!0ke+1f!0ke$?!sY$!0j,&?7!sT$!u73]!u7&!1dy$S?=!u7+!#=U$!s?&O!%sU$DS?>!#Uo%O!0kd43\!ss&X!ss&?!ss+?Q1g!s@,O3g03AGS?@!#64F!'cf%3!'cf$S?A!#64l!'c+$5Hp+05!'c+8!sB&p+05Fp+05Ep+05!z0$C!#64HS?B!s^2ODS?C!#67;!'c%%5!'c%,S?D!#6::!'bs5S?E!#6:6f@Q?@!w+>!-Sz%3!-Sz$S?F!x&+A!#[O+!w=j!-SQ$!vt&!w=9!w89!}z$!#:KK!s[-ODS?G!w:7!~l$!-SH%5!-SH,S?H!w:2!10a&3`!w:7I!w:/!|F%4U!#5R&!|c-!{n&Y!vmoHp!,oF%!vO&!vp9!vk9+05!-TSIS?J!s^2ODS?K!vs7@!sO$!vs&!02m-?LO6S?M!{21z!vv&!1ef5S?NO2S?OO2f0Q4UQ?KQ?OQ!1{3H!v5&!u}9Q!uC4!u{9S?P!47Z-!s]'O3S?!&W;$J!s~0AO3S?R!#7g%!+Z]&5!3yk0S?SO2S?T!&:]$!+1EL3YQ?P!/K/&!s6$O!/E7/!uf&O3S?U!-6y$3Y!/?W&S?VO2S?W!&Ur$R!tG$!sj+?Wp+02N!v~$UQ?Vp!0'+'!$Es%4UQ?QQ?T!$Rl,!+`+'5!+yn6Q?Bf!u`$X!$@|$?X!'Ww/!xP-!+1$0?!3q'&p!-O~'!tM&RQ?Sp!$@''!tf%S?!|r$?MQ?!u3$1!&YI+f@!&]z$?Z!0k4$?[!sD233O2S?\!&]z$?]!sD39O2S?^!&]w$?_!sD3@O2S?`!&]t$?a!sD3CO2S?b!&]q$?c!sD3KO2S?d!&]n$?e!sD3PO2S?f!&]k$?g!sA0YO2S?h!&]e$?iO2S?jO2S?kO2S?lO2S?mO2S?nO2S?o!wW&!v'-]O2S?p!&\s$5!#@d%q!sK3MO2S?!3JX/Q?!/|~,?sO3S?t!s\3UO2S?uQ!sD%v!sD3WO2S?wQ2NQ?LO1S?xO3S?y!sI0\O2S?zQ!sA%{O2S?|O2S?!x-$~!|4%?[Q?o!0qf-3]!0YB$1=Q5=!#@%$p+03;Q?Zf8Q2}!0kO&tQ2}Q9HQ1sQ2M!s/']!s/'_!s/'W!s/'UQ3}Q1s!$1N-S@!'+_%O6!tY$]Q?n!tY233!tY&L!tY,7Q?\f8Q33!tY,33Q!sr2_Q?m!sr39!sr&O!sr,3Q?^f8Q39!sr-9!sr3aQ?l!sr3@!sr&R!sr+2oQ?`f8Q3@!sr-@!sr3cQ?k!sr3C!sr&U!sr,kQ?bf8Q3C!sr-C!sr3eQ?j!sr3K!sr&X!sr,gQ?df8Q3K!sr-K!sr3gQ?i!sr3P!sr&[!sr,cQ?ff8Q3P!sr-P!sr/!si2Y!si&^!si,bQ?hf8Q3Y!si-Y!si-!$Tn0S@1!tn$qQ?~g03AaS@!sx$!}%$!#LZ+]!#LZ]@!s1,C!#LZA!#>$1A!#LZ/@3g03B?S@4Q>B!~w$O2O1!~x,f<Q2]O1!um$=!#37,2O6Q?q!vX&!s=%DO1!ve$K!0|Z,5EO1!#JK&!sj0!+zR$!~V%!se,!sB,3eQ1xfA!t`$f0O6i2s1!%cl$s!vy$tQ?}Q!vt&r!vt&@3Q!u=&M!u=+!+9P$Q!&l>&5@Q!&l3$!#4v$1S@5f<Q2M!uX+@5O2S@6O6!tj&?rQ@5!#ML'!sv5A!sv/S@7O1S@8!u}1!#6=,!0Dt+!#MX'@9g03C!#OT$!t/$2NQ@7!sZ-!0<i&S@:!#O|&=!#;y$Q2N!$Pr7!2M2%S!&}U$3m!$]s%:!%5W1!2L|0S!&}M@!%HF04!$`GG1!%7;&!$N12!%El-8O4!$`XH!$Mt$!&=R%DQ!&=M%!%pU$!2S&%2S@;!&}X0!32A&!|$&<RO3Q9x!sl3!s5%@;Q4K!sK&!$Rh'!%:=L!ue,1!#@R$!y?$1pf!1Sz$@<Q2Qf2!yE/Q1pQ!s=$!&9=$!#G>'!y;'!'3]%!s+$!%:5%!#BC$M!%@=/O!'Tre!s+$gO!'t[$=Q@8!zE$:!}?$S@=!}B&M!}B%!}=-vQ?|!}='u!}=4U!}=&!|s%UO1Q!|h/u!|h/@8Q@9Q!t8+U!t84yQ?{!t8'w!t84!&w?%Q?xf<Q2W!~,+?x!#4X$y!}w,?HO1S@>!}Z2?D!#4W3@>!#4P'@>Q@>!#4B+W!tl0!#?n1\!#94$!t&'@>!s}'p+02UQ?zf8!1+I,tQ2\!#9>7Q?Me!#M/$f:f1g03CaS@?f1Q@0Q1uQ4Ff0O5O2i2t2Hr!t/$t!s+$0S@@!sl,i2u3Hms!tx$u!s+$Ci2v4__r!xg%v!sZ$ui2w4Hin!s4%w!'3|$n211100001012!s/$!~x&Ci2x3Hf!tC%x!sSEy2H!#?W$y!sRC!s+$2!sL'0!sL-12E000i2z1e!u-$zi2{4Hsok!s4${i2|3Hf!{8%|i2}3Hv!s3%}i2~5Hpin!uy%~i304Hsc0pB21!2Tz%Oi311!tI$31!,J;$!&}1$!}F-!'+J+!'AX%Q9rQ1vQ9sQ!'A<&@A!$?+'3S@BQ!',$-!sB,!%pd$:>Q:=!'+j4@AO4eQ!'+]$Q!'+X9@BO3O4S@CeQ@CQ!'+S$!'+C'@AQ:DO3S@D!'+05@DO4S@EeQ@EQ!&p1$!$zq$!$d4$>8Q>7Q!$Xc+Q!$X^-1v!$X^,@FQ!$X93!$WA$!$Vw5Q!$Vr%kO1S@GQ>B!#du&Q>DQ>EQ>FQ!$E?,>KO9S@HQ@!}8$!$C|3!s@$O4S@I!}N%>NQ!$Cw1!tj%!$CW/@I!$CWCQ>RQ>SQ>TQ@!~y$J!$As7Q>VQ>WQ@JO!$A_'@KQ!$A?3Q!$A:0@H!#v<+!$@x6Q>]!tD&L!#sV'!$@n$Q>`!s@&MO!$@iH>bQ!u20@KQ!$>xB!tm/!$>^7!te-!$>^%!t]:!#uI>!$>D0l!$>D&@!/W|%!$<>%rQ!$;BF>j!u[5!$9ZA!u[/!$9Z7!u[-!$9Z%!u[4!tL'lQ@J!$8$,@KQ!$7iB!tL/!$7O7!tL-!$7O%!tL2!vy@oQ!ve+p!ve'!$43?>sQ@J!$2Y,@KQ!$2K?>u!u90!$0q7!u9-!$0q%!u94!t:+!$0Z>>w!t:0!$-f7!t:-!$-f%!t:0!vK@y!vK,z!vK'!$'M?@KQ!$'0?>}!u#0!$%V7!u#-!$%V%!u#2!$%V/>~!sx/!$#b8!sx-!$#b%!sx-!uw??1!uw+!#}B%rQ!#|IH?4!te0!#zo4?5!te-!#y=&!te0!s`%!#x{2kO1S@Op!#x{-@P!#x{D?9Q@G!#Cx$!#w41!#vr/!t$%!#vr6@P!#vr/lQ@O!#Mt&kO!#vr1l!#vr'@O!#vr=k!#vr,k!#vr$@QQ@O!#Fb+OQ!#v-$l!#v-,!#ul0!~`$!#ul&Q!#ug=?A!x9,C!x9'!#rHL!#r-0l!#r-/!#p$%!4}F1AO4S@RQ!#o@M!uB$!#o@-!#m4%!t#2@O4S@SQ?NO2S@T!#lI,@TQ!#fQ$!sD$Q@1Q@SeQ!#F\-!#FU-!#FM-!s+$w!#EDGx!sLH!#F8c!#F3$!#F'$!#E|$!#Eu$!#El$!#Ed-p!#E_'n200212D!sq%2!sz$!s'$i322b!#FA$!'Of$Di334RODF!s:$3i344RODS!s4$4i354Hstp!s4$5i365Hsda8!t6$6i374Hsda!s4$7!u\+0!u\52137i384Hdo!sb%8i393Hdo!s3$9!uq+!sa99i3:3Hte!s3$:i3;2H!s2%;i3<3Htm!s3$<i3=4Htt'!s4$=i3>4HS8!s4%>i3?4Hsp!s4%?i3@3Cml!tK$@i3A6Celems!s6$A!t[?012Ci3B5Cbase!sU$B!w}7!sU1C3Cex!sS$C!sSED3Cst!sS$D!sS=i3E1a!uA$E!x1$!#Va$!y^%!+nb%!t8?!s^%012Ii3F5Csta!t@%F!uqEG4Cop!sT%G!uCEH3Chm!sS$H!sSEI3Ch!wY%I!sSEJ3CB!#N5$J!sSEK3CDP!sS$K!}AHJ!sLHK!tGC!s+$L!wOB1i3L3_H1!tm$Li3M2M!ty%M!uNEN2MS!sR$N!sREO3_H!s3$3O!sSEP2_H!sR$P!uZHM!sLHN!sLHO!wB?!zw'3Pi3Q2HD!s2$Q!uFER4HPB'!sT$R!sTES3HS!sS%S!sS=i3T3HL!#3V$Ti3U2MF!sY$Ui3V3HA!}<$3V!sf+!|_<W3HR!{/%W!v>HU!v>=i3X3P26!ss$Xi3Y3P2!x`%Y!tUC!s+$!xZI!w4FZ2P2!tF$Zi3[3P!#cu$3[!u/+!v&<\3P25!sS$\!xt?!sS%]3P24!sS$]!sSC!s+$!xgF^3P19!sy$^!tNE_3P1!#:j$_!sSE`2P!t#%`!sRC!tt=!$INEfNQ5:Q1=e!5'hDp+025O2S@UQ?<Q1=eQ@QQ1=e!%5L0!$6io2!-=N$!1bf%!$2w7!1c&9+02!-=NL!s[/!+Ok-@U!$;'72!-=N%2!-=NRfP!$3&4!#L|8!x$&6!28#J=!2,/%!-cGF27O2S@!/0U~!/0U$2!$eF$!1]q%!x'9!sB%p!x57!x'L!s[-!x'0!/0R827Q6!+TaK2?!wwKf!2vc@fQQ58f!0>2F28O2S@W!wd~!wd&=!wd%!1c9$!wd9;!wi=!wdL!s[-!wd0W!wd98!|i&5!|iA!5+=2!w@>RQ58fN!w@12!w@89O2S@X!w@~!w@&!'vQ$!1gX%!w@9<!wE=!w@L!s[-!w@0X!w@42!sU$!w@&!-E#1!#SD12O4!|F>4eQ1xfT!|CA!#5%IA!#5%%!-gyF2;O2S@!+hu7S@Z!x+q!$Pg$!1`s%!x+9!sB%p!x67!x+L!s[-ODS@[!x/-!+h{82;Q65!#5/KC!#5/N!|d6TQ58fP!wa14Q!w22!u+B4!u+/!y~24!y~AjQ1xfV!u:;!t}5UQ58f!3c715!y`8<O2S@!/'V81!y]oA!w{%?!yF$!y]9!sB%p!yb7!y]L!s[-!~c0!/'V45!sU$!~c&9!~c@5!wcAkQ!55+6!~UJE!~U&!-j}F2?O2S@!+nJ~!+nJ$2!$hm$!1az%!ws9!sB%p!1mT6!$QVH@^!s^2!wv0!+nM82?Q6:!~RLG!~RO!w^$!1qs,7Q68!2xU/!vsf4!vs-!uuS8!uu/!z^28!z^ApQ1xf!-O#9!uPhE!|[%!s2$!0='8!1iB4!us,!~:L!s[-!vK/!|11@O2!vZ49!s?$!~I&=!~I@9!viAqQ!5:?4!~GJI!~G&!-nYF2CO2S@!-vF~!-vF$2H!~G%Fp!#48$!x$7!sB%p!1nS6!x$L!s[-!{M0!-vF82CQ6>!~DL!0hXN!vNdGf7!v,,Q!1px?!uS6<!uS/!z72<!z7@1xf>!%$5%f!3KD7!{u;D!{u6=!u4%!{u%A!{u@=!{uAvQ!57G2!{sJM!{s&!2=|GGO2S@!11B~!11B%L!{s%!$_3$!{s9!sB%p!1mW6!{sL!s[-!yF0!11B9GQ6!+^=K2!0l=N!tE%!1nq5?!to$Q!1n_$!y#2?!zeAzQ1xfb!tS5Q!$sBG2P!y,&!#Qu%!1ic&!1g]$!1fp6p+02R!ujIfA!$p`?2!42x%2!#W[1B!zQ8IO2S@!10e~!10e%!$f4$!1kK%!zQ9!sB%p!z[7!zQL!s[-!zQ0!-wn4B!sU$!#3B%F!#3B?B!#5$BDf1O2Q!-wy>f=!$%3+!wq-N!wq&L!w1$S@b!wt+A!wt8HO2S@!-v88=!si&d!wwjM!#6\$!wV%!ww9!wr9!~r$!wwL!s[-ODS@e!wz-!-v>4A!sX$!wz&!0>O0@R!v-1S@f!#800!3$#&!#fH5S@gO2S@hO2g03DmQ1XQ!wP-aQ58f!3UL%@dfFf9!$aK$@eQ@hf5!s1$fQ@gf1!t?&!$Og%n!x,$K!$N[$!tJ%Qf2!tJ%012DfJf1Q@?f1Q4`!$N#-Q4{!$Dk%2O!'Ep$!$N-%!$N',3a4Hfr!yr$3ai3b3HR!s3%b!#t4Dc3HE!sS%c!#p5Dd4Hms!sT%d!#oaDe2mb!sR$e!t$7!$-_&!sR%f2!u%&f!sR=i3g2HXpB213gi3h3HL1!s3$hi3i4Hms!s4%i!$%H$i3j4Hfr!#|L$ji3k2W!t/%k!v2C!s+$!,pv%!v^El3HC!t3%l!v^C!sFC!sl$i!vvEm2m!$0G$m!vvEn2R!tl%n!sR?212zi3o3Hrq!vb$oi3p2Q!vN%pi3q3Q!#wq%q!tl+!v/<r3Q!#wq%r!uAEs3Q!#wq%s!sSEt3Q2!tb%t!ziEu3Q!#wx%u!t$Ev3Q!#wx%v!sSEw2Q!t#%!$88?!zB%x2P!wE%xi3y3P1!u5%y!u5Ez3P1!s`%z!sSE{3P1!s3$3{!yzHX!sLHY!sLG!#~zl|3HB!uh%|!sS=i3}3L!$1H%}!s`$!$&GE~3R!sY&~!z}C!s+$W!xFD402HQpB014!s^%Xi413H!$42$4!3%8$!,|s%!tlD423LH!tl$4!#>[$[!sYC!sFC!s+$\!tGE34!-fR$0143i442!vB%44i452HM!s2$5i463HLc!s3$6i472!ty&7i482DL!s2$8i492F!tE$4!|#$2fi4:2m!u~$4:i4;4regs!s4$;o").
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
  clear Hmc. intros f. rewrite l1_bt4_unfold.
  unfold l1_bt_s1, l1_bt_s2, l1_bt_s3. unfold SMALLEST. autorewrite with btupd.
  rewrite (pq_flat FC DL (arr_set HP 1 (arr_get HP HL)) (HL - 1) HM DP).
  fold HP1. fold HP2.
  unfold l1_bt_s4, l1_bt_s5. autorewrite with btupd.
  unfold l1_bt_s8. autorewrite with btupd.
  unfold l1_bt_s9. autorewrite with btupd.
  unfold l1_bt_s10. autorewrite with btupd.
  unfold l1_bt_s12. unfold SMALLEST. autorewrite with btupd.
  unfold l1_bt_s13. unfold SMALLEST.
  unfold trip. subst n m_ FC' DL' HP3 DP'. fold HP1. fold HP2.
  rewrite pqdownheap_heap_len, bt_heap_len. unfold dmax.
  replace (HM - 1 - 1) with (HM - 2) by lia. reflexivity.
Qed.

Lemma e_trip : forall regs m1 m,
  EI m1 m FC DL HP HL HM DP -> LOC2 m1 -> 2 <= HL <= 572 -> 3 <= HM <= 573 -> 0 <= node < tsize t ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.BuildTree6u_5.FXG.Walk.PhaseE.EREGS regs HL node ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x208)) : word) m s6u_rom)
           (mkst R (if 1 <? HL - 1 then ((waddr! (AddrU.f_build_tree + 0x208)) : word) else ((waddr! (AddrU.f_build_tree + 0x394)) : word)) m' s6u_rom)
    /\ EI m1 m' FC' DL' (ds_heap trip) (HL - 1) (HM - 2) DP'
    /\ (if 1 <? HL - 1 then OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.BuildTree6u_5.FXG.Walk.PhaseE.EREGS R (HL - 1) (node + 1) else FREGS R)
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
  EI m1 m FC DL HP HL HM DP -> LOC2 m1 -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.BuildTree6u_5.FXG.Walk.PhaseE.EREGS regs HL node ->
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
