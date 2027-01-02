                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u TreesApi6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import BuildTree6u_1 BuildTree6u_2 BuildTree6u_4 BuildTree6u_6 BuildTree6u_7.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6u_8 () := KReplay.lz_vm "#%#hC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel6ZIface3arrI!v>=Z!t:X4D17b3D6U=BuildTree6u_72GI!uQ25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!x0>Z01!s`<3sub!vIf<DeflateState=sd_max_length!tg@2!uI>t!v$82eq!xKo7arr_getC=!x1j83FXG4Walk6PhaseH3H1S!y7l12CI!usf>!sz+M!v&$bt_upd!t#f9!sz+5tsize!worlen!{0=pow!yH:x00I8!tWT6CatSim6msteps!~Da6Segs6u8s6u_segsC!t]U8PropExec4mkstK!#5zC!#77,!v'-4True01!uBf7s6u_rom!#71;4bool!#4c=3eqb!},~H1FC9!t+T2E19SymEx2Tac6reg_in!}tm5CLOBIK!vPA2!y3`getr!unY7BitsLib2BR!uh_:TreesRod6uAtrees_rod_clear6u!thY6MemRel9!s7$_out!#6NmGB!tb`6mapped!w8a3BRH!|5=ad!t,Z8DSLayout8dsl_SIZE!snb=p_pending_buf!#6k8or00!vp`;sub_franges!vua6BR!yC$!uka;dsl_scalars!sqb:dsl_arrays!#<Zo9tree_len!toc9dsl!xQ$AC!#E\7notK!#HHB2!tRY<!}M+Lib9BRT_cells!ya`5!si%!w1o4toff!uz<3nat!#LS-!sE71!uI`4cell!w$f7dsc_off!sqf8BRT_descI!#Jfq7!{=$id!#Ifg!x1,:toff_!#Eu$!#6s;mul!#M,r8sd_elem!}[[!#<F&3SDA!#=7i3R6uK!w|{!#EW82eq01!tB|2!t$|3!#5h78eq_ind_r!xBb;sdesc_!#4^Z!xJ79trod_ok!#BSZ!z--TP!sicEXP!|]s=sd_extra_bas!~$=6modulo!#D`l9toff_mod4!szm;!~v$_range!s|ntsize!#3z%!s|m!#90%_val!vtnSDA!uvs9STP!sz&!z}a@!#I[$_rod_apart!z+<>pow_pos_nonnegI!#T1<!#Rv<:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!s,&!#Pi<list01I!sw5:ZM!s1';!tX%!v?$!#e:=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#F/<!v>%!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#XwA1!sxA=!sx0C!zN<4find!vDE!vgF7!#3na5tr_lo!skfhi!skb8tr_sdesc!ukE4!#`R~1C!u?Y:!#`R$Expr2zw!#9Ik68ml!#:D[!#@\2;Lmatch!#kH$pb_get!#E:76!#E:$!#8%A2K!{s@!#8%/2!#3AC5Psatz06!sOK!tLO!#3U6!#8i+3!sD@!#5KI5!wer2pb!#=E;8eqb_spec!#9\;7reflect00!x2,5Lists7ListDef6Forall02I!#UrX!{T%8sidecond!#_h[!sn'c_deno!#^xY!#j^+3mkEC!#X[;app!t/c6NoVal!#F[m3st!#mLc3F0'K!x6i1K!$'J?5Instr;branch_!sX$5K!#6-b4e!#>R$!sni9!v$j!uNk3!snj>!w`T!vpk1!snj;!snj<!$'g?3!#98J5!sOK7!#?yD5!#>sded!#w+^3rdn!#jGC1!$6_:?!s<26BvBase=bytes_le_to_Z!#80Y!#pr%u16_read_at!#<@H!$2`<9mod_sma!#heZ!w<-6szwrap!snd<!sn%!td%!yEE6!#g,<opp!#=JB1!#<Z_9scs!#<[h=!t^%_of_rev!#eR73and01C3!$+i$7tactics<f_equal_hel!#=$c7pins_ok!#Sy<prod00I!#4'h0K!t6A1!#3\J4!y=>3P!#P{$!#5='Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#cK<;le_preorder!vx<:comparison!v6>!sL/2!#5~dvv!yHc8vb_goals!uO<3nat!#rbg!#II-8pb!#aR^7TreeMem8hv!#Oww8wb!#d=q6A!#jL$view_bound'!#G^l8stree_d!#8Rd3vf1!yidf!yi&!#4|crg!so$!#NU_6regi!}J$!slg!#9e`7flat_ok!#NT<snd!t0`6sok!t/@fs!#;1c8!w]&!xNd;symex!#bK$C<!{sj!#]]+4stC8!xd`9sym_state01!zCasentry!#<gZ!t]5!#Va`3run!x'd!uH$!t]%!z,<6!$PS$!$T-=N00C!$G3?;bv_unsigned!sPA5bv_eq!}Waregs_ok!}:b_reg!#5Tdchang!$@'Z!sn-sr_pi!$9SZ!uJ&5sr_i!#4Iainv!vyc4s_pc!sh`9mem!#Ih^!v-+_log!zNA4BvWf!$0T9x!#FP-!s@-8eq_tra!wtb6s!$Xd$!yPb:!$MW$_sub!#Hn5!#t227!#|]75False00!#ne~1O!#PQ<lt!$^_f!$Wl-set!sxm6wrap16!#D9^!$3;$Api6u:call_fram!#L;<8lt!#jOA8BoolSpec00!#_MS4!sXT3!#Y~J>!sh$!sE+8store!#3W[!{L,>!#?l%!su'!{P5;Zify!#Pt+w_iff_rev!{W3Peano2le!$%H7!sk/5mkrel!$5K<of_na!$-e34Znat5Nat2Z6inj_le!t5B7!tz&!sMB9and_morph!sOB6eq!su%!#4g6!v2%fl!sjCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!w-Eapp!w-=to_natK!#C`f1!#c7U7CatExec6wbytes!#boRZ_to_le_!sc%!u;X!$J$/<BRT_bl_coun!#92Y!$Tj&7BR_eqs!#6#f!$ic1<!$ic$_congr!#SHk7>!#7-$_sx_add!#3ZY!$'F'B!$^x1_w!$`cZRomRead<wr_ok_w!xY^!sq':!sq%!}a$!zq]D!#IO$_!zBf!#j3%@!s7$_out!u]`!st'!$\u,_here!$%XM3!v6WStoreOk<!u2%_grows!#A&|=blc_set!#^;k!#?u%;!$q]%_set".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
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


(* [comment removed for export] *)
Definition stC8 : cfg :=
  CFG FB6 [] [EVar 1%nat] [(addr! (AddrU.f_build_tree + 0x6f4)); (addr! (AddrU.f_build_tree + 0x6f8)); (addr! (AddrU.f_build_tree + 0x720)); (addr! (AddrU.f_build_tree + 0x744)); (addr! (AddrU.f_build_tree + 0x760)); (addr! (AddrU.f_build_tree + 0x804))]
      [AV (EAdd (EVar 32) (EShl (EVar 36) 1)) 2976 2 4 (EVar 36);
       AV (EAdd (EVar 32) (EShl (EVar 39) 1)) 2976 2 4 (EVar 39)].

Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with stC8 VB7 fuel dirs rds pins pv FC DL HP DP BC.

Local Ltac run_open fuel dirs rds pins pv FC DL HP DP BC := run_with_open stC8 VB7 fuel dirs rds pins pv FC DL HP DP BC.
Local Abbreviation ML := (sd_max_length t).
Local Abbreviation BASE := (sd_extra_base t).
Local Abbreviation NBC := (2 ^ 64 - 1 - (S + 2976)).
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

(* [comment removed for export] *)
Local Abbreviation wrap16_sx_addk := BuildTree6u_7.wrap16_sx_addk.

Section PhaseH.
Variables (FC HP : arr) (DP : arr) (MC K : Z).
Local Abbreviation W4 DL BC OL SL := (U FC DL HP 1 (K - 1) DP BC OL SL MC).

Hypothesis Hmc : 0 <= MC < E.
Hypothesis HK : 1 <= K <= 573.

Local Abbreviation GS := (BuildTree6u_6.GS S sp t MC).
Local Abbreviation GI := (BuildTree6u_7.GI F mem0 S p PBL ds sp t FC HP DP MC K).

(* [comment removed for export] *)
Definition H1C (R : bvmap 5 word) : Prop :=
  getr R 10 = zw T /\ getr R 11 = zw MC /\ getr R 12 = zw ML /\ getr R 19 = zw (S + 3008)
  /\ getr R 24 = zw (S + 2976) /\ getr R 26 = zw (S + 5912) /\ getr R 2 = zw SP
  /\ getr R 16 = zw NBC /\ getr R 13 = zw ML /\ getr R 14 = zw (S + 2976 + ML * 2) /\ getr R 15 = zw 16
  /\ getr R 22 = zw T.
Definition H1CP : list (Z * expr) :=
  [(10, EVar 33); (11, EVar 37); (12, EVar 39); (19, EAdd (EVar 32) (ELit 3008)); (24, EAdd (EVar 32) (ELit 2976));
   (26, EAdd (EVar 32) (ELit 5912)); (2, EVar 34); (16, EVar 47); (13, EVar 39);
   (14, EAdd (EAdd (EVar 32) (EShl (EVar 39) 1)) (ELit 2976)); (15, ELit 16); (22, EVar 33)].
(* [comment removed for export] *)
Definition H1O (R : bvmap 5 word) (ovf : Z) : Prop := H1C R /\ getr R 17 = zw ovf.
Definition H1OP : list (Z * expr) := H1CP ++ [(17, EVar 41)].
(* [comment removed for export] *)
Definition H1S (R : bvmap 5 word) (ovf b : Z) : Prop := H1C R /\ getr R 17 = zw ovf /\ getr R 5 = zw (b + 1).
Definition H1SP : list (Z * expr) := H1CP ++ [(17, EVar 41); (5, EAdd (EVar 36) (ELit 1))].
(* [comment removed for export] *)
Definition H1F (R : bvmap 5 word) (ovf r v : Z) : Prop :=
  H1C R /\ getr R 17 = zw ovf /\ getr R 5 = zw (r + 1) /\ getr R 6 = zw r /\ getr R 7 = zw (S + r * 2 + 2976) /\ getr R 28 = zw v.
Definition H1FP : list (Z * expr) :=
  H1CP ++ [(17, EVar 41); (5, EAdd (EVar 36) (ELit 1)); (6, EVar 36); (7, EAdd (EAdd (EVar 32) (EShl (EVar 36) 1)) (ELit 2976)); (28, EApp1 4 (EVar 36))].
(* [comment removed for export] *)
Definition GCR (R : bvmap 5 word) : Prop := getr R 24 = zw (S + 2976) /\ getr R 22 = zw T /\ getr R 2 = zw SP.

Local Ltac hregs HR Hfr := unfold H1O, H1S, H1F, H1C, GCR; repeat split; reg1 HR Hfr.

Local Ltac openGI HG HC RDL LDL RBC LBC ROL RSL :=
  destruct HG as (HC & RDL & LDL & RBC & LBC & ROL & RSL).

Local Ltac blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf ks pure tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      exists R, M; split; [exact Hms|]; clear Hms;
      split; [ split; [ci_tower HB HRC HAG MS MP MF HFf M ks | pure] | tregs ]
  end.

Lemma blc_set_range : forall BC i w,
  (forall q, 0 <= q < 16 -> 0 <= arr_get BC q < 65536) ->
  forall q, 0 <= q < 16 -> 0 <= arr_get (arr_set BC i (wrap16 w)) q < 65536.
Proof using S.
  intros BC i w RBC q Hq. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range w); lia | apply RBC; exact Hq].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma h1_setup : forall regs m1 m DL BC OL SL ovf,
  GI m1 m DL BC OL SL -> 0 <= ovf < 600 ->
  GS regs 573 ovf ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x6c0)) : word) m s6u_rom)
           (mkst R (if ovf =? 0 then ((waddr! (AddrU.f_build_tree + 0x804)) : word) else ((waddr! (AddrU.f_build_tree + 0x6f4)) : word)) m s6u_rom)
    /\ (if ovf =? 0 then GCR R else H1O R ovf)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HK HLb HS8 Hmc Hsp.
  intros regs m1 m DL BC OL SL ovf HG Hovf HR0.
  openGI HG HC RDL LDL RBC LBC ROL RSL. open_ciT HC.
  destruct HR0 as (P10 & P11 & P12 & P13 & P14 & P15 & P26 & P19 & P22 & P24 & P27 & P2 & P16 & P17 & P5 & P6 & P7 & P28 & P29 & P30).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof ml_range as Hml.
  destruct (Z.eqb_spec ovf 0) as [Co|Co].
  - subst ovf.
    run_open 20%nat [true] NoReads
        [(10, EVar 33); (11, EVar 37); (12, EVar 39); (19, EAdd (EVar 32) (ELit 3008)); (22, EVar 33); (24, EAdd (EVar 32) (ELit 2976));
         (26, EAdd (EVar 32) (ELit 5912)); (2, EVar 34); (16, EVar 47); (17, ELit 0)]
        [S; T; SP; E; 0; MC; K - 1; ML; 0; 0; 0; 0; 0; 0; 0; NBC; 0; 0; 0; 0] FC DL HP DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: dbg_left.
    exists R. split; [exact Hms|]. split; [hregs HR Hfr | fr_weak Hfr].
  - run_open 30%nat [false; false; false; false; false] NoReads
        [(10, EVar 33); (11, EVar 37); (12, EVar 39); (19, EAdd (EVar 32) (ELit 3008)); (22, EVar 33); (24, EAdd (EVar 32) (ELit 2976));
         (26, EAdd (EVar 32) (ELit 5912)); (2, EVar 34); (16, EVar 47); (17, EVar 41)]
        [S; T; SP; E; 0; MC; K - 1; ML; 0; ovf; 0; 0; 0; 0; 0; NBC; 0; 0; 0; 0] FC DL HP DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: dbg_left.
    exists R. split; [exact Hms|]. split; [hregs HR Hfr | fr_weak Hfr].
Qed.

Goal True. idtac "h1_setup OK". exact I. Qed.

Lemma h1_head : forall regs m ovf,
  H1O regs ovf -> 0 < ovf < 600 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x6f4)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x6f8)) : word) m s6u_rom)
    /\ H1S R ovf (ML - 1)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using DP FC HK HLb HP Hmc Hsp.
  intros regs m ovf ((P10 & P11 & P12 & P19 & P24 & P26 & P2 & P16 & P13 & P14 & P15 & P22) & P17) Hovf.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsp as Hsp'. pose proof Htt as Htt'.
  pose proof ml_range as Hml. pose proof elems_range as He.
  run_open 10%nat NoDirs NoReads H1OP
      [S; T; SP; E; 0; MC; K - 1; ML; 0; ovf; 0; 0; 0; 0; 0; NBC; 0; 0; 0; 0] FC FC HP DP FC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: dbg_left.
  exists R. split; [exact Hms|]. split; [hregs HR Hfr | fr_weak Hfr].
Qed.

Goal True. idtac "h1_head OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma h1_scan_step : forall regs m1 m DL BC OL SL ovf b,
  GI m1 m DL BC OL SL -> 0 <= b <= ML - 1 -> 0 <= ovf < 600 ->
  (arr_get BC b = 0 -> 1 <= b) ->
  H1S regs ovf b ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x6f8)) : word) m s6u_rom)
           (mkst R (if arr_get BC b =? 0 then ((waddr! (AddrU.f_build_tree + 0x6f8)) : word) else ((waddr! (AddrU.f_build_tree + 0x720)) : word)) m s6u_rom)
    /\ (if arr_get BC b =? 0 then H1S R ovf (b - 1) else H1F R ovf b (arr_get BC b))
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HK HLb HS8 Hmc Hsp.
  ltac2:(KReplay.run1z (kr_t_BuildTree6u_8 ()) [] "#2\0p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1CQ1Cg005<S1DQ!s%'g005Zp,1Fp,4mem0p,1Sp,1pp,3PBLp,2dsp,2spp,1tp,2FCp,2HPp,2DPp,2MCp,1Kf7f6f5f4f3f2OCg006gS1Eg007BS1Fg007^S1Gf1O2S1HQ1Ff1g008<S1Ig008YS1Jp,1tO1g00:7S1K!v#%2S1LO2O2Q1EQ1FQ1Gf3O2S1Mg00:US1Nf3Q1K!v[-1!s%$!s/%!v`$OO1!s$'S1P!s,%QO2S1RO2g00;1S1S!ux%;KS1TQ1Df7f3O3Q1GO3!tA$!tX%f4O2S1U!vp%g00<]S1Vf<f5f4O3Q!u_$>;S1W!vd?spf<f;g00?HS1X!vu&!vp&f:!vr$!t='Q1Ip,1KQ!u~-Y!w6$f9f8f7!w<$O<O9!v6$D!v<,0O2S1ZQ1Nf0g00@aS1[!vu%O2O2S1\!sP+Q!ub%<f1O3S1]O2Q1NQ1]!vl1!s%8;!vc%^!vw,!v}'_O1S1`O2O2!vE%i201ipB1120!tF$!w/&B4S1aQ1Df:O2Q!tn+3!uA-!u7%!tZ$!{c$bO2S1cO2S1d!u73;!u7%e!u7&eQ!tO/!tJ2Q!tE%9O2Q1b!t?&!vW'8!sg$f8g00CFS1f!v#'!}D&g!s6$!}6$hO2S1i!zS17!sd%7Q!s?%!s$,g00CcS1jQ1>!s%$Eg00D=S1kg00E@S1lg00FLS1mp,2fxf?g00GMS1nQ1<!wQ-!{<+!s2+1!sA74O1S1oO1S1pO1S1q!wd1r!wu3sg00H0S1tO3S1uf=g00HLS1vO5Q!t^'0g00IWS1w!#3p$J7S1x!w?+7O3S1yQ1GO2S1zQ1uQ!u-6!tq+!tM4{Q!tH%|n010!s#$20000f=Q1vO5!we&wp-0Q1zQ1Vf0f8Q1If7!{z,O3g00JTS1}f0f8f7Q1yO4!st1Q16Q15O1S1~!xr$wg00L2S20!uQ$M9S21!wk$NIS22O3S23!sM$=g00NiS24f2f1O2S25Q24fAf!tC$!{C'11r!yw$!|j$i221RpB0122O2f4Q!~hD>f=Q!~c4<!~c2!~R&;f:f9!~R4!~'4?!{r$26!{r%26!{r&S27!{u?=O2S28!}?6!|z4>!t-%9!t-&9!|zF<!|z7;!|<%;!|<&S2:!sB,!~r$Nf:!|X4!ul<@!td%!s{%Q2;!tdF>!#4#7dQ!vG;28!u;5!uP$Nf<!tw&Q2:!tx,!~M,Q1kQ1l!|^+CQ1ufAQ!|r1Q!|m$Q!|h+?f;O3S2<!|h%2=!|h$!|43A!|442=!|4%<Q1If;!|4/Q!|/$<f;Q2<!|/5~Q!{['Q!{M%E!{M/!{H,!{C+0!wN9B!wN%>!wN&>!z<+?!wQ?AO2S2@!wT9!s_@@!yp7?!w[%?!yp+A!sB,!tg%f>!yp2!s~3B!y2:!ud2C!ud%B!ud&B!z4@2@!ty5!u6$Nf@!yV+A!yTDGQ1ufE!yTBCf?O3S2C!yT&D!yT8E!yT5D!yT%@Q1If?!yT5@f?Q2C!yTFI!yTE!w4-DO2S2E!w7GF!w7%F!w7&F!w7AE!w75C!w7%C!y2+G!sB,!x5%fB!y20!tY<G!tY%H!tY&H!#3xEE!zl7D!tD%D!xq+G!xoBKQ1ufI!xoBGfCO3S2I!xo&J!xo8I!xo5J!xo%DQ1IfC!xo5DfCQ2I!xoFM!#3EG!vs4I!vs%K!vs&K!vsFH!vs7G!vs%G!xU+L!sB,!yS%fF!xU-!sz3I!sz7!xX%fH!wo+L!wm@OQ1ufM!wmBKfGO3S2M!wm&N!wm8M!wm5N!wm%HQ1IfG!wm5HfGQ2M!wmFQ!}^PK!v57!wr%fK!w1+O!sB,J!sB%J!w1+!s`0!v^$NfL!vo+O!vm>SQ1ufQ!vmBOfKO3S2P!vm&Q!vm8Q!vm5Q!vm%LQ1IfK!vm5LfKQ2P!vmFU!vmE!us'N!us%N!vU+RQ2R!#J9$OjS2S!ur$!#NE11!s51!s;2!#H6'!#Kt$2TO1S2UO1S2VO1S2W!#HE,2XO1S2Y!#H[12Z!t@71Q!sO5[!ti:1Q2X!sR1O1S2\!#G';fS!#F|4R!#F|8QfPfO!#F|&;!vG%PkS2]fSO1!s5%RDS2^g00SK!t4%2spO2S2_fTfSO3g00TXS2`fSQ1IQ1I!sF$!u>,!v>'S2aO2S2bQ1hO2S2c!u`78O1S2d!uY/eO3!#7\AWQ1ufU!z~BSfOO3S2f!z~&g!z~8U!z~5g!z~%PQ1IfO!z~5PfOQ2f!z~FY!z~BEQ!zW%2ZQ2[Q!xG?U!xG5T!xG9SfRfQ!xG/Q2]fV!xB$Q2^Q2_fWfVO3Q2`fVQ2cQ!w2,!sP$W!sP/XfW!sP%W!sP,!wZ>[Q1ufY!wZBWfSO3S2h!wZ&i!wZ8Y!wZ5i!wZ%TQ1IfS!wZ5TfSQ2h!wZF]!#3ZC2]fY!u|/[fZ!u|%Z!u|/!sD'\f[!sD%[!sD'!v@>_Q1uf]!v@B[fWO3S2j!v@&k!v@8]!v@5k!v@%XQ1IfW!v@5XfWQ2j!v@Fa!v@E!up$^f]!up%^!up'p,3HLbg00U!{1&!{&/O4Q!#:L,p,1SO2S2lQ1Fg00V^S2mp,1Sg00W;S2nO2S2oQ1fQ!#[l%1!s%1!#7:%pO1S2qO1S2rO1S2sO1S2tO2S2u!#8S$v!tA/g00XCS2wp,1pO1O2Q1FQ2mQ!s7'!tt&2S2xQ!sf'y!#5`$YPS2z!sU$oQ!sf2x!u?%O2S2{!sS&jS2|p,!t'$p,1S!#5H&pO1!s\%K!#5H%}!x+%!sS8!#9$0!s204O1S2~O1S30O1S31O1S32O1S3!v2%34!#6G'2Q1g!t2A1Q!sU1K!#f_$35O3!sZ+!v=13!#?_$S36O2S37O2S38!{W>dQ1ufb!{WB`f\O3S39!{W%3:!{W8b!{W43:!{W%]Q1If\!{W5]f\Q39!{WFf!{WEvQ38!vg$yQ37!uf>hQ1uff!ufBdf`O3S3;!uf&<!uf8f!uf5<!uf%aQ1If`!uf5af`Q3;!ufFj!ufE!u]%EQ2{Q36!uf>lQ1ufj!ufBhfdO3S3=!uf&>!uf8j!uf5>!uf%eQ1Ifd!uf5efdQ3=!ufFn!ufE{Q36g00[3!#<}Hl!#<}4k!#<}8jfifh!#<}%S3?fFO<!#3,$\8S3@!t</fl!t3'Q3?O8!sL%]CS3AQ1l!sC%Q3?O4!s?%^MS3BQ3?!#C3&_dS3C!sO'p!sO'Q2^!u;-fl!~l&`!su&2n!s7,!~G4!#f/$`mS3D!vl$A!sl'0O1g00aFS3EQ1@O1S3FO3O1S3GQ!sQ'!w9$1Q!s?%!w>%i231x!wC$!#3I%O!#P;,!v$2m!v$+!w,4l!w,9kfjfi!w,+H!v]$Q!vX%!#5J$3H!v/%3BQ3H!#=t$!vN%m!vN%H!vN7m!v=+m!vN3m!vN7Q!uy/o!uy4!ut5!|h>qQ1ufo!|hBmfiO3S3!#W=%3!#W=8o!|h5!#W=%jQ1Ifi!|h5jfiQ3!#W=Fs!|hD!xH2o!xH=n!xH9mfl!|j$MCO<!xE/p!#:i$!sl3o!sl9nfm!yQ$!y6%K!xz,K!xz/p!xz%K!xz7p!xi+p!xz3p!xzDr!xzH!uQ'q!uQ9p!uQ9ofnfm!uQ+L!uQ,L!uQ/q!uQ%L!uQ7q!u@+q!uQ3q!uQDs!uQD!{K>uQ1ufs!{KBqfmO3S3!#Zs%3!#Zs8s!{K5!#Zs%nQ1Ifm!{K5nfmQ3!#ZsFw!{KE!w}$s!w}9r!w}9qfp!zk$!{>$!wz'!sc4s!sc9rfq!x}$!xb%O!xW/t!xW%O!xW7t!xF+t!xW3t!xWDv!xWF!u;9t!u;9sfrfq!u;+P!u;/u!u;%P!u;7u!u&+u!u;3u!u;Dw!u;B!zj>yQ1ufw!zjBufqO3S3Q!zj&R!zj8w!zj5R!zj%rQ1Ifq!zj5rfqQ3Q!zjF{!zjE!wg6v!wg9uft!z?$!za$!wd-x!#7g8w!sl9vfu!xp$!{O,!x>1x!x,+x!x>3x!x>Dz!x>D!u''y!u'9x!u'9wfvfu!u'>y!tr+y!u'3y!u'D{!u'@!zA>}Q1uf{!zAByfuO3S3S!zA&T!zA8{!zA5T!zA%vQ1Ifu!zA5vfuQ3S!zAEp+01@!zDE!wZ${!wZ9z!wZ9yfx!yz$!wZ;|!wI+|!wZ3|!wZD~!wZB!t;3!#Tk&`f}!t;3}!t;C!vA'!t>;!xp=p+01BQ1u!sh$!xvB}fyO3S3U!xv&V!xv7!sn,!xy0V!xy%zQ1Ify!xy5zfyQ3U!xyID!#\;E!#M~-+01@!vh'p+01A!v|2!s:$!w#GC!w#@!sq'B!t,6B!t,GD!t,<!x+AF!x+&D!x+A!tV$f}O3S3W!x/&X!x/;D!x/5X!x/%~Q1If}!x/5~f}Q3W!x/IH!x/E!vT$D!vh6E!vhGG!vh>!so'F!soGH!so:!wWAJ!wW&H!wWEF!w\$O3S3Y!wZ&Z!wZ;H!wZ5Z!wZ$p+01CQ1I!sq$!w`4!sD$!sA%3Y!wfIL!wfJH!vaGK!va:g00ah!#XiG!#7q++01Jp,2F!uF$I!#7y7!tf$p+01G!v}%,2MCfcOG!#Wy$c5S3[Q1l!sp$Q!#gE'd8S3\!$-X%2S3]Q35g00eJS3^Q3^g00eiS3_!#d:$`!$/''!x4&,2FCO2S3aO7Q1EQ!t-0Q3]Q1gO2S3bQ35Q!sc5+01IO2S3c!sc6!#Ir$!$Hv71Q30O!#wj/O1S3dO2S3e!t7$^!s%$`O1S3fO1S3!#ih'!$E0,!#uv+S3h!s,%i!uJ+HPO2S3j!teE!#ja-2Q!$Ec&S3kO1S3l!tm+2S3!#MG'!tj$_O1Q!t>-D!t>$n!u}N1Q3!t9&o!s,%p!tI'qO2S3rQ1g!w7$b!w1,HO2!t/$g00fHS3s!uL@2Q3k!u5+!u7$tQ!vf&3O1O5!tw$!si>2Q!uu1u!sd$Y!s_G!vm+32!uH%v!tW,S3wO2S3x!xR'!s%%gO1S3yO1S3zO1S3{O1S3|!{m$!t>H!t}%3!ue-!u%$}Q!sk%FO5!sh1!|I,gJS3~!|I+40Q2}O2S41Q3g!#B6$5O2!s$3!xQ0KQ!|~$!|&0!|Z4KQ!|O>J!xD&!sU0!{m%gQ3iQ!{+4KQ!zJ9!z=4KQ!y]/!}[+s!sE,!y%>KQ!xa:KQ3x!vw&H!sA5!w:'G!w:/KQ!vp?!#:+@O!#:+%M!#:+DK!tG%3S42!#:+$43!#:+:!$4`443!#:+'H!#:+%G!#:+7!#7E$Q42!#:+H!$4oD!wv+M!ybGN!yb?MO2S44!sX5!ye?N!yeKNQ!#4D7L!z~+s!sO,!yo>N!yo;N!yo,K!sA5!yo'J!yo/N!yoB!u4-O!vV?N!}:4O!vSAO!vSKO!vS0!wb+s!sE,!vI>O!vI;O!vI,L!sA5}!vd-!s>-!vI=!}8AS!}8&Q!}8EO!tE%3S45!}8&6!}8;!$;'446!}8+L!}8&K!}88L!sA%45!}8IU!}8MQ!y;?PO2S47!xN2R!y>AR!y>KR!y>17!y>2R!y>@R!y>;R!y>,O!sA5!y>'N!y>/R!y>@!u$-S!upAS!upKS!#3]8Q!#3]3S!uz@S!uz;S!uz,P!sA5}!v=-!s>-!uz;!|8AW!|8&U!|8ES!tC%3S48!|8&9!|8;!$<=449!|8+P!|8&O!|88P!sA%48!|8IY!|8MU!xlAV!xlKV!xl9T!xl4V!xl@V!xl;V!xl,S!sA5!xl'R!xl/V!xl>!u0-W!uYKW!uY9U!uY4W!uY@W!uY;W!uY,T!sA5}!ut-!s>-!uY9!{EA[!{E&Y!{EEW!tA%3S4:!{E&;!{E;!$@$44;!{E+T!{E&S!{E8T!sA%4:!{EI]!{EMY!xKKZ!xK9X!xK4Z!xK@Z!xK;Z!xK,W!sA5!xK'V!xK/Z!xK<!u--[!u-9Y!u-4[!u-@[!u-;[!u-,X!sA5}!uI-!s>-!u-7!zQA_!zQ&]!zQE[!t?%3S4!$i%%4=!zQ;!$D944=!zQ+X!zQ&W!zQ8X!sA%4<!zQIa!zQM]!wx9[!wx4^!wx@^!wx;^!wx,[!sA5!wx'Z!wx/^!wx:!sa-_!t[@_!t[;_!t[,\!sA5}!tv-!s>-!t[5!ySAc!yS&a!ySE_!t=%3S4>!yS&?!yS;a!yS5?!yS+\!yS&[!yS8\!sA%4>!ySIe!ySE!v;'a!wM@b!wM;b!wM,_!sA5!wM'^!wM/b!wM8!s_-c!t;;c!t;,`!sA5}!tV-!s>-!t;3!x`Ag!x`&e!x`Ec!t;%3S4@!x`&A!x`;e!x`5A!x`+`!x`&_!x`8`!sA%4@!x`Ii!x`Me!w,;f!w,,c!sA5!w,'b!w,/f!w,6!s]-g!sx,d!sx2g!sx,c!sx/g!sx2!w}Ak!w}&i!w}Eg!t9%3S4B!w}&C!w};i!w}5C!w}+d!w}&c!w}8d!sA%4B!w}Im!w}Mi!vj,f!vj2j!vj,f!vj/j!vj4!s[-k!s[,g!s[/k!s[0!wEAo!wE&m!wEEk!t7%3S4D!wE&E!wE;m!wE5E!wE+h!wE&g!wE8h!sA%4D!wEH21!wEMm!vM,i!vM/n!vM0g00hU!#r[To!#r['n!#r[;mp+0!wh&!t;$p+01IOG!xB0oQ40Q3|Q3]!tq/oQ2mQ40Q1bO2S4FQ3|g00iaS4GQ1Dp,1t!t|+i241tn011240003!v^%S4H!yS320!t7720Q!t+$Q4H!yOB24!yO%22!yOD2!xF$lO3S4!$HI%4J!yO:!st&!yO0J!yO+m!yO&l!yO8!v|%Q4I!yOI6!yOL22!vI83!vI-!wI$4GQ4Gg00k;S4Kf0!$8R$1!%B]$!#pJ&2V!#p;'4LQ3\f0O1!w_%!$_E$!s8%g00lSS4MQ35Q1[!sJ%O2!so-!$^%-!s+$2~O1S4N!#p4/!t3$O!t++!zO+!sw&!s:$!s2$Q3!$z&0!$bP$2MCO2S4PQ1N!s3$g00m0S4Qf1!t]&!$kTIp+028!$4e&f2!|6'27!|6;26p+025!y{$!tU%<O;Q1!%B60[f4!v4'!$}[/p+02:f1O3S4RO2Q1NQ4R!$}^7!$yP+p+0!%8_$!sz%3!uz,+02!|E$F!s0$Q1IQ1Jf5O1!z>-2O2!$Nt1p+02<p!$Nw1f6!un+;!un<:!tX$!vN$!un'8!$GT$p+02=!#ur$!sv&7!sv+<!sv<;!s{-!sv&4!$@`,f8!sj+=!sj<<!so-!sj&1!#K~'2?!#wY&3\f9!yk$!#e7&f9O!#oG%!sS+@!#wD+Q3\f:!zC%g!s[/:!#ej,2?O2O7!|~,A!se/~f;!se$2}O2!#;1,!sS+B!sP-<!tg%|!tJ-!s9$!sV/C!t'1=!tj%b!s^%4GQ1Df=!xP+!#6]2O5!ye%g00nIS4Sg00oLS4Tf>O2!sc&>!sc=3i253Csd!zW$5i264Cdyn!s4$6i273Cmc!s3$7i283CDL!s3$8i293CFC!s3$9i2:3HT!s@%:i2;3Ha!%C^$;i2<3Hs!sg%<i2=2Hb!s2$=i2>3L!ss&>i2?3R!s3&?i2@2HB!s2$@i2A3H!tN&Ai2B3HttpB212Bf0Q4Kg010WS4U!#5A'4LQ3\Q4U!#5'2!s9$Q!#5#&!sG&O2Q!#4M7!sf+F!s3'!#4O1!#4B+Q4Q!ss,!#4>M7!{j'Q4U!{k+6!{k<!#4:%+023!#4?<!tW,!#4@49!#4@$V!#4@%V!%??&4W!#4C>8O2S4X!t%+!#4G04O2S4Y!#4J%4!#4J$!vK%!#4KB;!#4K2!u{/:!u{<!#4G%!#7`%!#4L2<!#4L-!sw/!#5EO!#4M-!sk/!#5:O!#4N,>!~R,!we&S4Z!#3u'!yr&!#4S/?Q2mQ4Z!#4F0!vv&!x<'>O2S4[!#4J-!#51/~!t9+\!#4N;AQ4\Q3|Q4Z!#4d2Q4\!#4#'2ZO5g0121S4]Q1DQ2Z!#@/%5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!~'%!~%%2KS4^!~%3^!~%5^!~%0^!~%A^!~%/^!~%C^!~%`^!~%m!uL+!}W7!}J&^!}J'!}=5^!}=Y^!}=s^!}=g^!}=q!vy$S4_!|l-^!}=:_!}=3!z9$!}0@!t+&`!}0?`!}0$_!}05`!}0,[O5Q!}'&[!}'~13eS4a!}'3a!}'5a!}'0a!}'Aa!}'/a!}'Ca!}'`a!}'ma!}'Fa!}'=a!}'Ya!}'sa!}'ga!}'q!vy$S4!$/#+!y-&!}'6b!}'3a!}'D!t+&c!}'?c!}'$b!}'5c!}',\!}',\!}'y!#HL%103010101p,3Hmcp!$4M&!#g?$p+01mftfpflfWfSf6f2f1O=i2C2t0!sn$C!zS'SQ4Tp,1tO2S4dQ4HO3g015?S4e!sE$HQ1D!uf,6!#V0$f0O5i2D1z!tg$Df1Q4df0O6!sO,5!#VY&dO5g015]Q4T!sj'g016hS4fp+01L!tI$6Q!#Zv-6Q4dQ3|g0189!tk-g!#bO026!wB$d!$FR%h!sX%9<!sX-i!sX:!#\r$jQ3gg01:?S4k!$GJ%!sU:K!%73$2S4lQ3gQ4Q!sU+!sR82Q12Q2TO1S4mO1S4nO1S4oO2S4pQ3gQ!%vb&!#tA827!ut%Q!uf47Q!u[$Q!uM47Q!uB$Q!u=:7Q!u,=7Q!tb9!#^w@;!#^w%9!#^wD7p+023O3S4q!#^w%r!#^w:9!#^w4r!#^w&24!#^w$23!#5v,!#^w'!#7?%Q4q!#^wH=!#^wL9!wT;:!wT;:!wTA:!wT>:!wT<!sg-;!tG;;!tGA;!tG>;!tG8!xsA?!xs&=!xsE;p+027O3S4s!xs&t!xs;!%s~44t!xs+8!xs&7!xs8!#:{$Q4s!xsIA!xsM=!w9;>!w9A>!w9>>!w9:!se-?!t+A?!t+>?!t+6!x=AC!x=&A!x=E?p+02;O3S4u!x=&v!x=;!%p/44v!x=+<!x=&;!x=8!#`E$Q4u!x=IE!x=MA!vvAB!vv>B!vv8!sc-C!sc>C!sc4!wYAG!wY&E!wYEC!w^$O3S4w!wY&x!wY;!%n444x!wY+@!wY&?!wY8@!sA%4w!wYII!wYME!vU>F!vU4p,3HspQ!#J|%e!%\X&4yQ1F!%\E$2uO2S4zO2p,3HS8!#cc&1;]S4{p,1S!#>t%|Q1G!%Q=$ttQ!#L/,!t8&2S4}Q!#L3,!s=%!#L4'!sL'!#L5:!sF'!#L6$!sc&3iO2S4~O2S50O2S51O2g01<=!sE&!#Bt%{!t<,3!yz$GO3g01=!v>&!t9-1Q!&5u$S52!v],2S53!uC$!sV+KQ3hO1S54O2S55!tB$>g!tB0!tp+2mQ4MQ1!wT-2!x}/g01@=!tU-!vT%OQ!$bH+Q1F!s4+!#AH+12Q!$dY,2O2S56!ue-!sV'2}!ue&S57!vr%56Q57!|9AR!|9&P!|9ENp+02JO3S5!$Ka%5!$Ka:!st&!|9/5!$Ka'2K!|9&J!|98K!sA%5!$KaH2T!|9D!u{$g01AS!wA32ZQ4d!w;%4dQ2\!vy%:!vy,!#GJ%!vs&;!vs&:Q5;!vsA!$OV%2!$OVD2Sp+02OO3S5!$?d%5!$?d:2!$OV45!$?d'2!$OV%2!$OV72P!sA%5!$?dH2!$OVD!u{$g01Bg!|e1GQ4gO!#i_$g!%\B,:O1S5>!#Br$g01D;S5?!#LF+X!#SJ$!%Z-3!$oh$!#zn'5@Q!#Li$np+01Dg01EKQ1gQ2t!t@%1G!#Qt$!tV%!s<-2u!#xO,!uk$F!sS'S5Ag01F3S5Bg01FO!sv%f1O3pB0000i2E2Ha!uo$EQ5AQ5B!t,'!sz/12Eg01G3!#5v'Q2l!sN'}!t`+4|!tU3ti2F6__sat9pB212Fi2G7!s6$1!#Pz$Gi2H!s7&1!s7$HS5CQ5Bp-0!#7=$GdS5Dg01HDS5EO1g01I0S5FQ!s3'PS5GQ!%,1$S5Hg01InS5IQ1D!sE$JLS5Jg01K0S5K!s;'K[S5Lg01L:S5MQ5Mg01LZS5Ng01M:S5OQ!sQ&Q5LQ!sG$Q!sB%^S5P!sB:NBS5Q!u#%NmS5RQ1!$2d%5Sg01OPS5Tg01P7S5U!sA$3O2S5VO4g01PZS5WO7S5Xg01Q:S5Y!t27f3O6S5ZO7S5[Q3EQ5MO1Q5XO8g01Q^!sX,NO2S5\g01R@f0f2Q4]Q1wg01S2S5]O2S5^!{q$!s9$Rf0f2O2Q5]O3dg01T>!u,%f1O3O4S5_i2I4__ff!w_$Ii2J8__varmap!s8$Ji2K5__wi!#v4$Ki2L4__x1!yc$Li2M4__p!s4%MS5`!xA%!|V$Z!wu%aQ1H!yy-!#wI$MS5bf!{$$!#Yz%5@O2S5c!#=O$5dp,!$\1$gO3i2N7__arith!tP$Ni2O;liafast_de!tt%OQ!yg-Q5D!yP$Q!yX&Q5HQ!yD&Q5J!w?7Q!x~9Q5ZQ!x|9Q!xw'T]S5e!tB$VQ!y$%!u@%fO3S5gQ!y$$U@S5h!sA$!yI%!}g$iQ10Q2sO1O3S5jO4Q!y6%kO7S5l!xk,!tL>Q!t-$Q!t%&iQ1<O3S5m!sq&O8Q5\Q5_!xE%!x9%!x0%!x$%!wx%!wu+f1!wS%f0!u7$!%iG&5n!s=&1!uN&oQ1i!#39/!x>&f0Q2l!w|-!wq%!wb%O:Q1EQ!%j/$5cg01UcS5pQ4TO1O2!s>%g01VhS5q!s;$p,1S!#3u$5!$Es%5rO2!sQ'!si%WmS5s!si0Q2mQ!s9&!#7'+4n!#?U&S5t!s~&!ss%O2Q!#7c-Y!%nQ$!#7A%op+01j!yjz!xA@!y8$2eO2S5u!xL$V!x>&Q!~v%v!y1JS!z9%Y5S5w!s7$w!zc02aO2O3S5x!zR'h!s6%y!yTY!wE$ef0O!&H7$5z!#::&IQ1If1!t=$S5{!%}j$5|!yW:4z!&WF%3HspO3S5}!y\/!~@~!~@=!vP$TQ!}W+O7S5~!wIJ!~u%yQ5uO3!sk$!}Q_f0!}I'6!#65%Q5|!y?$!}G=4y!vn161!}L;2m!%w8%2S62Q!}R2Q!}M&Q2c!}L%2e!}L%63!}L-62Q!}G35t!sY%6!%G;+g01YXS64p+02\!#BN%!#C;$!s9%Q1nQ15Q1KQ2dO1S65!&Pm$66O2g01[6S67p+02!$+z%!s`914O1S68!s`&9O2Q67Q2mp+02T!#E,,1O!%BZB2^!#G#%\!#G#DZp+02VO3S6!$g8%6!$g8:!st&!#G#-6!$g8'2W!#G#%V!#G#7W!sA%6!$g8H2`!#G#@p+02OQ!wS%^!wS5_!vq-oO1S6<!vq&=!vq%3]O1S6>!u?&!s_92~O1S6?!s_&@!s_$!#pi$1!s^@4mO1S6A!s^&B!t?%!#UW'1S6C!se=52!s]&D!tv&eO1S6E!sW=4o!sW&F!sW&rO1S6G!uOAVO1S6H!s_&I!s_&xO1S6J!s_>g!sW&K!zT&bO1S6L!sW>b!sW&M!uy&I!s%$!%kI,S6NQ3rO2S6OO1S6P!u+AUO1S6Q!sz&RO2Q!vg?!#<4$2pO1S6SO1S6T!s_&U!|b'Q3rQ4M!w_+Q1g!#4Q$!v;$W!tYAqO1S6X!sx&Y!uU&!v-$Z!~:2!y-/NO1S6[!s\&\O2Q6>O!%r~1!#3s'!sk0`Q66!z=%+02Y!#3F3`Q!#300X!#30Pb!#30%`!#30D^p+02ZO3S6]!#30%^!#30:`!#304^!#30'[!#30%Z!#307[!sA%6]!#30Hd!#30A!s>$f0!vQ0aQ!~h%!~`6bQ!~JCbQ!~4%C!sA8!}p$E!sA8!}Z$G!sA8!}<$J!sA8!|~$L!sA8!|h$P!sA8R!tp=!{i$W!sA8!{2$!{&3bQ!zlPc!v_Dc!v_=c!v_=c!v_=c!v_=c!v_=c!v_=c!v_=c!v_=c!v_:c!v_?!sk3d!~K/]!~K4d!~K2\!~KQf!~K&d!~KEbp+02^O3S6_!~K&`!~K;d!~K5`!~K+_!~K&^!~K8_!sA%6_!~KIh!~KVe!zODf!zO=f!zO=f!zO=f!zO=f!zO=f!zO=f!zO=f!zO=f!zO:f!zOOg!v;=g!v;=g!v;=g!v;=g!v;=g!v;=g!v;=g!v;=g!v;:g!v;=!si3h!}b/a!}b4h!}b2`!}bQj!}b&h!}bEfp+02bO3S6a!}b&b!}b;h!}b5b!}b+c!}b&b!}b8c!sA%6a!}bIl!}bVi!z'=j!z'=j!z'=j!z'=j!z'=j!z'=j!z'=j!z'=j!z':j!z'Mk!uv=k!uv=k!uv=k!uv=k!uv=k!uv=k!uv=k!uv:k!uv;!sg3l!|y/e!|y4l!|y2d!|yQn!|y&l!|yEjp+02fO3S6c!|y&d!|y;l!|y5d!|y+g!|y&f!|y8g!sA%6c!|yH30!|yVm!yf=n!yf=n!yf=n!yf=n!yf=n!yf=n!yf=n!yf:n!yfKo!uY=o!uY=o!uY=o!uY=o!uY=o!uY=o!uY:o!uY9!se230!|?/i!|?330!|?2h!|?P32!|?%30!|?Enp+02jO3S6!#_b&f!|?:!st&O!|?/f!|?+k!|?&j!|?8k!sA%6e!|?I4!|?U31!yI<32!yI<32!yI<32!yI<32!yI<32!yI<32!yI932!yII3!u<=3!u<=3!u<=3!u<=3!u<=3!u<:3!u<7!sc34!{]/m!{]44!{]2l!{]Q6!{]&4!{]D32!{b$O3S6g!{]&h!{];4!{]5h!{]+o!{]&n!{]8o!sA%6g!{]I8!{]V5!y+=6!y+=6!y+=6!y+=6!y+=6!y+:6!y+G7!tw=7!tw=7!tw=7!tw=7!tw:7!tw5!sa38!z{-31!z{48!z{130!z{Q:!z{&8!z{E6p+032O3S6i!z{&j!z{;8!z{5j!z{'33!z{%32!z{733!sA%6i!z{I<!z{V9!xg=:!xg=:!xg=:!xg=:!xg::!xgE;!tZ=;!tZ=;!tZ=;!tZ:;!tZ3!s_3<!zA/5!zA4<!zA24!zAQ>!zA&<!zAE:p+036O3S6k!zA&l!zA;<!zA5l!zA+7!zA&6!zA8!u]$6Q6k!zAI@!zAV=!xJ=>!xJ=>!xJ=>!xJ:>!xJC?!t==?!t==?!t=:?!t=1!s]3@!y_/9!y_4@!y_28!y_Q!&C_%3@!y_E>p+03:O3S6m!y_&n!y_;!&Ce46n!y_+;!y_&:!y_8;!sA%6m!y_ID!y_VA!x,=B!x,=B!x,:B!x,AC!sx=C!sx:C!sx/!s[3D!x}/=!x}4D!x}2<!x}Q!&DX%3!&DXD3Bp+03>O3S6o!x}&p!x};!&D[46p!x}+?!x}&>!x}8?!sA%6o!x}IH!x}VE!wh=F!wh:F!wh?G!s[:G!s[,!sY3H!xC/A!xC4H!xC2@!xCQ!&ED%3!&EDD3Fp+03BO3S6!$k1%6!$k1:3!&ED46!$k1'3!&ED%3!&ED73C!sA%6!$k1H3L!xCVI!wK:J!wK=K!wK/D!wK4K!wK2C!wK5!sv1L!sv/E!sv4L!sv2D!sv1!xAAN!xA&L!xAEJp+03FO3S6!$jW%6!$jW:!st&!xA0!$jW'3G!xA&F!xA8G!sA%6!$jWH3P!$S]C!vI/N!vh/G!vh4O!vh2G!vh1g01\:!$^12!$-P$u!$2n+2S6v!sB$!$-F&6XO2S6wO2g01]Mp+03MQ!%'31!%?H%3N!#>e$p+037f1g01^cQ!%?h,3OO2!$@r+1Gf2O2S6xQ1Nf2f0!un+Df0Q1bp+033O6O2i2P2Hq!s@$Pi2Q1!s1%Qp!{C$!$|G$1b!s}/p+03!'H;$!s0$!t$/!$A-/1Dg01_?S6yQ5Eg01__S6zg01`KS6{!sD%a4S6|Q1DQ3fO2S6}Q!s?$Q!s:&!%x:$O2S6~!s9'_O2S70O3S7!w7%a]S72O2!$BB&O3S73Q!$T;+bIS74!t9%bgS75Q1DO1f1Q!s;$!s+'!s<&2Q!$Tf$2O2S76O4f2!sA'O4O4S77!$C<Z!$SE84O6S78!$BuAUQ1DQ2UO2S79Q5T!$G#%!yH$7:!$NF&7;O7S7<!$Cp+!tmQX!$E'Gw!vI$9!$HQ&!{^'S7=O3!tW+>O7S7?!tW,!t@[g01cES7@!t<'bO2S7A!t5+BO7O8S7C!$ErBi2R4__x!zZ%!'jI$MS7D!z]+Q1Ef2Q1Ff!};%O2S7!$c-$!'x|$Q1If!#Rf-2S7FO2S7GQ1EQ!|e&!tj$O!$\R/!$FW,R!$F]$S7Hf0Q6v!~R+p+03Kf!}~$IO5!$JW/!~&+M!~F%1O6O4Q1!$m%%clS7I!sD$!sb%2!#6}+!s8&3O3p!#Uf&J!}E%Q7DQ!tP7Lf!sQ$J!tP1!#9V%!%M#/3!~H%O3S7!~W%Q7J!%M&%g01e>!sO,O!uQ$O3S7KQ1G!sE%`S7L!u8%Q!s<%3Q1x!s1&2O2!#9;/P!tg$O3!sB$Q1wQ!sa+!sI+Q!ud$O!'{v&!#:\>X!#:\%V!#:\7f2!#:>:V!#:>2f2!#:='Q!#:=%P!#:=7Q!sA&!t{'T!s6$O3S7M!#:OHZ!#:OA1!v,3Rp+03N!v,&S7!wp$!%cU%!#<0'p!#8j$g01fCS7Og01fdS7Pg01glS7Q!$VU$3Vg01i2S7!sx$Xg01j6S7!t;$6yQ!&d1%!s0$Q3]!s/&2b!s/&!$qr'!sQ%!u{$!s\&2MC!sK&1Y!s/'J!sT/Q1G!s],Q!s:2!s/H6O!sSH5D!#7u$3!s$5S7T!s=7g01jSS7U!s0$kZS7Vp!&r#&p+03Up,!+,l'+03TO6g01lhS7WO4S7XO3S7Yg01mlS7ZQ22g01o4S7[g01ofS7\!&Y/0!s%~!s%1|O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rO1S7sO1S7tO1S7uO1S7vO1S7wO1S7xO1S7yO1S7zO1S7{O1S7!tn$}O1S7~O1S80O1S81O1S82O1S83O1S84O1S85g020nS86Q7\Q!sp$8!%0;,S88O4S89Q6yQ7Pg0226g023>S8:!sV$tO1S8;Q88O2S8<Q3qQ3`g024FQ3gQ87O2S8=O4S8>!sg%Q!x0&25NS8?Q8=g026@S8@Q1GO1O4S8A!sO,5]Q7[g027HQ1hg028PQ5>Q8:Q87Q8@g029XS8B!tw%!#9P$8CO2S8DQ8@!$Jv$8EO4S8FQ5DQ7PO1O3S8GO3S8HO3S8I!#BE'!s%%Q!#:l%!}_$5EQ6z!#A~$g02:6S8J!s1&_S8K!sN$gO2S8LQ6}O3!#BO0`O2S8M!s:&!s^$Q8LQ6~O3Q70O3S8NO3S8OO3Q!#BS18P!$]t'!#B98!s613!#BI%3O2S8QO4S8RO4f1!#BN+S8S!#BLp5O6S8T!#BLF6SO2S8UQ5TQ!#BA+8VO7S8W!#BAZ!tb96O6S8X!$`#G!$qZ$2!{A+YQ5f!$`7%!$kU'8ZO7!toq7O6S8[!#DML8UQ7=O3S8\!tb+]!tb/!$n\?2;HS8^!sy'!$m>'0!uj%3S8_!ug&!$gI-m!t?&`!vG&8Y!#Da%3qO2S8aO3!#Et+8bO8O8!$cVGRi2S4__x3!s4$S!#Dh$i2T4__p!#<y$Ti2U4__p!sH%U!}A61Ef3Q1Ff2!#E2&8cQ1Ef5!$cI$f2!$ny-Q1Ef7!sS%1If!#ki,S8d!sF%FQ4Mf3!$}u,!sE&eO2S8fQ1IQ6NQ2mf4!up$!#Ei5!#Eo6S!#Eu$!s+$T!s+$Uf0!#OJ+RO2S8gQ2l!#Dg/!$pE$3Rf9p+02e!#@n$9!#FB0Fg02;kS8hQ7XQ88O2Q!s1&5O2O2eQ!#?Y+!s<$9O4eQ7OQ7PQ7YQ8>Q8H!#Q/%7!#Ri$jQ5F!'Md$8iQ8i!#XO&?Q8iO1S8jg02<oS8k!s|&X!$[7%!$wU%4M!u#$Q8e!vj$!v?$1Q3`O4g02=oQ8if0O2S8l!#UE%Dg02>QS8mf0O1f!z:$nO2i2V2bs!x]$V!#RM&g02?NS8o!uD+3r!&CW-3T!#I:$P!t[4P!t[/S8pQ7Mp+01i!#I#@!w:%3PO5S8q!w80!s]%!$n&o!#O}D!#N^+`O2!$n2+8r!~P+8r!|}CS8s!|;%!#X;+`!{x&Q1HQ1Nf1!%~M4LS8tf0!w,,V!zl%3f7O2!v59!v86!#:0%6!#9m0u!vM,!#7=E!$|;&!#4f$8YQ5iO3S8vO3Q8aO3g02@WS8w!sU4aO3S8xQ8vO3S8!$tu&!#4FFS8z!uE&!#I|$!yn$f0Q4Mf!$cW$S8{!yl&!sB+!s3$8{O2S8|O3!~c/S8!#K|%R!$yd$!vZ0!%Zw$7MO2O=Q!#Q'$!#L;%2S8~f6O6Q1jQ!}F/8jQ!}9+W!}97Q!}96Q8lO3S9!%am&!}'%Q!#H61V!#H60UQ3g!sv$O8O3!}B&VO2e!t_G8hQ!#LO$YQ!#LJ\!#Kk%!#LJRRQ!#K+8Q7UO3!ujCO6Q7WO4S91Q8<!vb6!v_18hQ91Q8=O2!v@1!#6x1>!#6x0AQ8G!#6x0SQ1Df0!#Pj$9!#au&1Q!xo'!#U'$!#M'@!ws&PO8S9!#Q\$e!tz'!#8c$=O2S94!s4'!#Gw%2O3!t|4A!t|1!#GD'!u%&!#ek$PQ!#H$&2S95!u;$NQ4{f0Q1iO!#ZN$!u=%!s\&!sJ&c!s;&!#H$,!s>$!#Gz2Q8MQ71!#G$496!#3`+!#a`C!#`;[8TQ7>O7S97!$}nO!%&$&!v8+O3S98Q7@Q!#_<'!#APJ!#AB$!#A:$!vE07EQ1Ef4Q7FO2S99Q1N!#@u$!wT-:!wD&!#^j>!#?s$f0Q8g!#;E;6!#4W0{!x2$iO2g02A>!s3%!x66!#g?+!whi!w>?7=!%/6/S9;!suC!x@/!%0ZVSQ5TQ98!#9B'!sS?!xi%!%'i+7!#G?L!xm@!+\i+!%uf$f5!#FR'!%cQ-2!#bA-2mf3!y:/!+Kk$Q9!+Kl&!#FEE!yJB!#e>$PO7!yL/O3O6g02AaQ5>Q95O2S9=g02Bi!s6%Q1tQ5B!#>r4!#>g$!#>bIS!#AX+5>!#AX'!w+;!%Fw%5>O2f!%Dx$Ni2W7!%>;%!s7$W!#pm1!{9s!#l%E!#O%@D7!uc$!#N{,2r!#5t$>O2!z_T9>!z_0!z]N!zT/!#ku$1Fg02DZ!#MW+!tg$2S9?O1Q9!+Tq$Q9:Q9?O!#l=CQ!#HK0O4O6!#9Z$Q9=!#9[+eQ1N!#:r&D!#Lp+E!#Lp7FO4eg02E7S9@!#:}$O2O6!s$%g02EXS9A!sW/!#\X$89Q8IO3O4S9BeQ9Bg02F_S9C!sh$!t/'WQ91O3!sX'F!s/'!#]D&!#]v'89!#\[+O3S9D!s,%Ef0O4Q!tL+WQ91Q9EO4S9FeQ9Fg02GmS9G!#{n/ZQ6=O2S9H!$%57ZQ6@O2S9I!$qW-S9J!sN6BO2S9KQ6CO3S9L!sG6DO2S9MQ6EO3S9N!sG6FO2S9OQ6GO3S9P!sG6IO2S9QQ6JO3S9R!sG6KO2S9SQ6LO3S9T!sG6MO2S9UQ6PO3S9V!sG6RO2S9W!u<&X!sG6UO2S9Y!#GX2!#Dx+!#P:-9ZO1S9[O3S9\!sq6YO2S9]Q6ZO3S9^!sG6\O2S9_!w_$S9`!sG66O2S9a!$%:%S!wb%b!sN69O2S9c!$%C+R!$%C0S9dQ5!x-$eO2S9fO2S9gO2S9hO2S9iO2S9jO2S9kO2S9lO2S9mO2S9nO2S9oO2S9pO2fhQ9GQ9JQ9pfd!s1$LQ9of`!s1$NQ9nf\!s1$PQ9mfX!s1$RQ9lfT!s1$TQ9kfP!s1$VQ9jfL!s1$XQ9ifH!s1$\Q9hQ4eQ1=Q6WQ1=!uX%f0Q9[O3i2X1bpB012XS9qg02HHS9rQ1D!sU$7!s%$VQ9Z!#M>%1=!#34$Q67O2S9s!#Q1?!#PtJ8yQ!#PK5!#Pz&8_!}X%t!#P^$9u!#PVM!tg&!#HU%|!#PV0!#Nc-!#P>/f0!#[M/!#P?1!ss%!v3$O3eO8S9vQ9YfDO6!w4$^Q9gf@!s1$`Q9ff?!s1$bQ9ef;!s1$dQ5Bf:Q1tO4!s$=!zG,9HQ67!#O5+Z!#O5]R!#O5XS!#O5NW!#M+0V!#O5'wQ7\Q7uO1S9xO2O1S9y!#62-9I!u]&!sO&yO1S9z!$6y&!sL+K!sL1{O1S9{!su%|!sO0M!sO,8:Q8;Q8@Q3d!#;R$}!s}4O!sT7qO1S9~O2S:0!sW4Q!sW7w!t,$:1!sT4S!u+1vO1S:2!sL4U!sz-5!sD4WQ!uX2Y!tQ1!tT%6Q9{!#EY-Q!u7%3!su4]!sd-E!sD4_Q!wd2a!u81}O1S:4!s]4c!ta17Q8!$AP+!v9$!uM'5BO2!s$=S:6eQ:6eg02HeS:7Q9w!#73%yg02ImS:8!#Bf$JMS:9O2S::g02KUS:;Q1DQ:9Q6<Q9xO4Q6yQ::Q!s=,?Q9z!s=6AQ9{!s=552Q9}!s=54oQ:0!sk6HQ:1!s=51gQ:2!s=6bQ85!sk6Q!tX86TQ:3!s=6XQ8E!s=6[!us95Q:4!s=68Q:5O4Q5DQ::O!#~s7!s$'S:<O3S:=eQ:=Q9GQ1EQ2lQ1Np!%jB6!s%~!s%I_!%kh-!s$uS:>O1S:?O2S:@O2S:!+o7$!#OV&3]O2S:BQ1NQ3]Q!sM%CO2S:D!sM02bO2S:EQ1NQ2b!sM&FO2S:G!sM0!%xR,:HQ1N!%xR/1PO1S:IO2S:JO2S:K!sa/!#@l$2S:L!$?n%SQ1QO2S:MO2S:!#Dy$!&Ga/!sD%OO2S:P!tR01YO2S:QQ1NQ1Y!sM&RO2S:S!sM1!$CG+:T!sS$!%Jg'!ub$UO2S:V!sY1GO2S:W!#P$%!u@%XO2S:Y!u@3TO2S:Z!u@&T!tS&[O2S:!#DS$EQ!sm+!zN%:>!wr%!wT$^O2S:_!sL$!s+:!ta+6!uw$`Q1NQ6OQ!se%aO2S:b!t64!tR$cO2S:d!sB4!uh$eO2S:f!sB3!xZ%gO2S:h!s^4`O2S:iO2S:j!#E4$:kO2S:lO2S:mO2S:nO2S:oO2S:pO2S:qO2S:rO2S:sO2S:tO2S:uO2S:vO2S:wO2S:xO2S:yO2S:zO2S:{O2S:|O2Q9GQ2lQ:@!#CP%5`Q5bf0Q!%ku'2hO3S:!%`Do!%j%J!#q1,!vL%~!#`S'!%_SFS;!#ZV&5n!#pp$:?!#pn0!#RF$S;1!%i`-!ug$;!#Cz/O4Q9GQ:DQ:|!s/$BQ:C!#_`5!#dJ,!#Fy-!%gpr4LO2S;3Q5TQ8Y!#_`&;4Q78!$%O\XQ8T!$$QI!#_j%!#Hw+YO3S;5!tW+6!#_Jc!}<%4Lf1O2f!#u{'f4O!%|/'mf2f3O2S;7!#e>K5dQ51!&0O'!%o<&B!x_%6!{E8!$3<@Q!$NE'!$2`%KQ1D!&1O$8MO3Q71!#GK$!#j^0;8!#w@7!s1$8Qf3!#wK,;9O4!y\Z8T!yvY!$,3&!$,w%R!uH+!$0h%4O2S;:O3S;;!$,|%!zP%OO2S;<!xq+=!tLX!#gs$;!$3S';>Q8XO7O7!{=\8[Q5k!{=K;5Q7@Q!#3j'S;?!{/PS!{50B!$/T?E!$/C%!&9+%f!#gR$!&8}4f2O2S;@f4O!#gt&f6Q1FQ5o!%|B$;A!#`_$;7!#510!$/'L2lQ4~Q4}!&:%,!|098!#5f5GQ:{!s/$EQ:F!#8cb!%u[NQ5x!#8XO!td'!%tq&5{!#8V6Q!%tJp!%sYJx!z50!uGP60Q1NQ5{!#:w9Q!%r{14S;B!wv$KQ:z!s/$HQ:J!u^c!#:f[52!#jK$!%{U0!vT,X!#=}JC!|q'!|J$52!%zR&!&,{8;Df0Q55!#Gi'p!+8|$!xio!v1:!%z5H!v:%4!$31,!#AeUI!se,!vcJE!vc+!%z:&!tR$2!#Ap%I!#Ap8!sN$3!vj?!#32%NQ:y!s/$LQ:M!#EB11Fp+03UQ1L!$8V$U!#K{$!wY9!#BM7!#rtf9!w-V1QO2S;G!#9%'H!#yVf99!$^q%Q!#@kK!#M7'UO2S;I!#xl2Uf<!vq%6!w`6PQ:xQ9GQ4PQ:O!w`3!&p^'!#O;&!s6$!&h,$!wg1S;J!wj6!#Ao6g02L5!s-&!#fc$BQ17O1O2!$Mv&gO2!$N1+!#BD'M!#BM52}O2S;K!$N:$!s?%;KQ70!#W[+!#B_3LQ!$NA76f4!$N+%4O2S;M!$N#$!#Bv&4!#Bv-N!#BvE!#?P?:!#if+!#BH%i!$i:&TO2S;OO3Q!$gW-;P!#INZ!tU@!#CH$!#C`$7O2S;Q!t?+R!#Dn];QQ!#DM&!#DB,S!#CS%!#CQ]!}LE;O!t>+!#L=-!}N%!#CSNi2Y4__x4!s4$Y!}d<1!#mu+f2!&S&'f3O!%=n1!#L?&!$+A+2mf2!#D+%3!#D+'f!&`~&f7!$t;$!s6&R!~e2!#Cf<Y!~w24PQ50!#[t,!#Cl42MCf~!#Co$!~4%9!#3&5SQ:w!s/$QQ:R!#;dx9;!#>=1!#D4E!&:^&7=O3S;U!#AyV!#H>0!#>w'!#]-$If!&|i,S;V!#;J6!#:^$,1KQ3iO2p,1Kp,2HK!#?7~!#?7V3i!#?7S;U!|a$G!vuY!#?+&!''&$Q1NQ;V!#:q0!va1!w/'p,1K!vf<O4S;W!zG$VQ:v!s/$TQ:U!#FA~!#FA?6u!#FAiX!zM06u!#FAAYf0Q6w!#=z'f<!z,~!z,R!$aC'!u~-7B!u~KZ!yV4!$[\$!$R@%b!#E\8[!$UZ0!v,3!#4s%YQ:u!s/$WQ:Xg02M?!t8$Fg02Mm!s1+NbO3Q1GO4S;\Q4]g02OGg02OmO2S;]O4S;^!sk$\Q:t!s/$ZQ:[!#Am4!$ut$Q!#FO$!$T#&!wj~!wj,;H!#;@1!w@I_!w@0Nf0!u4$!w@+!}o8S;`!#ES-VO2S;a!ug;!wL&_Q:s!wL'^Q;\Q!vs%b!sC'rQ!s2,q!s2-p!s2-o!s2'bQ:n!s/$`Q:a!vpcl!#9rT8`Q8xO3S;c!#N+Qd!tu'n!#9b'!$bx%1!$bx%S;e!w99fQ;2!y_o[!#8\Ic!#Pm,]!#PmSg!to'aQ1NQ;e!sj$!uU7hQ!#n'0!yM&dQ:m!yM'c!yM'!s7$fQ:l!s@'e!s@0hQ:k!s@'g!s@0jQ5B!s@'i!s@+!$0a+S;i!$0l>O!$0p&!#s5%g02PSS;j!$0r%[!$0r]!sR&!$0rRT!$0rNX!$0r0W!$0r&;kQ7tO2S;l!#=G%lQ:?!#Eh%!ub+Q;jQ;kQ7uO2S;m!sO&m!sO>vO2S;n!sO&n!sO>wO2S;o!sO&o!#Wj$!sO8xO2S;p!sO&p!#4V'!sO5yO2S;q!sO&q!sO>zO2S;r!sO&r!sO>{O2S;s!sO&s!%4D%!sO7|O2S;!&kn%;t!uC>}O2S;u!sO&u!tI>~O2S;v!sO&v!}:%!sO780O2S;w!sO&w!sO>1O2S;x!sO&x!sO>2O2S;y!sO&y!sO>3O2S;z!sO&z!sO>4O2S;{!sO&{!sO=3^Q84O1S;!vn$}!sW&}!vE=3^Q;|O1S;~O2S<0!sW%<0!wp=3^Q;~O1S<1O2S<2!sW&2!zf=3^Q<1O1S<3O2S<4!sW&4!$kW&!$4I@!s$/S<5eQ<5eg02QWS<6Q;kQ6yQ:8g02R`S<7Q1DO2S<8Q:;Q!s4$Q7tQ:?O4S<9Q6yQ!s@0u!s@&:!s@4v!s@&;!s@4wQ:IO4S<<!s@4xQ1QO4S<=!s@4y!s@&>!s@4z!s@&?!s@4{Q1bO4S<@!s@4|!tP&A!s@4}!st&B!s@4~Q:]O4S<C!s@380!s@&D!s@41!s@&E!s@42!s@&F!s@43!s@&G!s@44!s@&H!s@3;|!u+&I!s@4~!uz&J!s@3<1!wf&K!s@43Q1`O4S<LQ5DQ<8O1S<M!#846!s$7S<NO2S<OeQ<OQ9GQ!#RJ+G!#8^2Z!#8^0YQ3_f0O8S<P!{C&P!'eo&<QpB!+ud$E!swQ!%K%$!s|%R!s|&!'t/&S<!#Wb$3S<T!t#T`!sz%U!sz&U!#P~%S<V!sz'W!szTf!sz%X!sz&!&UM$^O1S<Y!t&%Z!t&'[!t&Tg!t&%\!t&&\!uz+]!sz'^!szTy!sz%_!sz&_!%GS+!sw$`!swTz!sw%a!sw&a!ts+b!sz'c!$3]$<dO2S<eO2S<fO2S<gO2S<hO2!#f\$S?S<i!t5$f0O2S<jQ<QepB0123Q9GQ<TQ<h!{N$i!tU$f0O2Q<S!sH/WQ<g!sr%T!$J7$!so%kQ<V!sM/[Q<f!sM%U^!u>$!sM%lQ<Z!sM/^Q<e!t>,Y!sK%mQ<]!sK/`Q<d!sr%W6S<np!'Xg$!vL=f0O8!se-c!$R,%<ig02XR!#QG%!t8$oQ<b!t8'!$N|2!wi2g02YeS<p!#E#%]!#E#]UQ!#E#WV!#E#9S<q!#E&7!v53O6S<r!#E,$<s!#3W$3S<!#AG%<t!%$;+!#3T5<pQ<s!#3:,3S<!#AW%<u!s_G`!sZ%!#Ab%<v!~r&!sZ@f!sZ%!#Am%<wQ!~J%!sZ@g!sZ%!#Ax%<x!tjGy!sZ%!#B'%<y!}b0!sZ:z!sZ%!#B6%<z!t61!#?W2S<{eQ<{eg02ZjS<|!yZ&\!yZ^T!yZYU!#K[NY!yW1X!#K[&<}Q!#;]13_Q1`!$KO$!s=0!+Vq%!sB8`Q3i!s=6fQ<Y!s=6g!sk9!ws$!s=5!wV$4Q!#=12S<~O2S=0eQ=0Q9Gg02\3S=1!$gG%[Q<sQ:;g02];S=2Q1wg02^AQ!%GI$!$L{%1Q!,$q'=3O3S=4Q22O4S=5O4S=6!#Q{%!yB%!%+s2U!$]6%S=7!#VP%Q!&w{$=7Q=3O!&xq$!#V:/!#wO-8O!#v61!$@$eX!$?HH!#W'>!$81$!$@D+=8!#ZRN!$a1'S=9!$p8Z1EQ1Zf2O2Q;@!w@/f2Q8f!$aD&!#}MA!$GE$!$^'$!$Da$jf7!%]61!#|9,!tK-DQ!%Ix,!%I2D!%Gp[8X!$;?1!#wRo8Y!x4$!%F<'=:!#rVK!%,a$t!#\v%=3O2!'%~1S=;!#x:R!xQ&B!$<g?!%E+&!$;y$!%Du%3Q8dO2S=<!|k+2mf3Q4Mf4!$gD&!|y+!#wiK!%DV;W!'As$!$'b1!yZ$f>p!&SH%3U!#wg3!#9E'!%7=$<sQ8<O2S==!~v2=!t{,O2eg02_GS=>Q<sQ=4O2e!%`0$g02`LQ=2Q1wQ=5O3S=?g02`iS=@!#50,g02am!sL0AO4Q!ss&AO2!%`0,101eQ=6eQ1tO4g02bJS=B!#5{-6yQ:8!sr%O2S=CQ=5Q5DQ=!$uf$=DO4S=EeQ=Eg02cSS=Fp,2fxQ1lg02d_S=GQ7hQ6yQ1wQ22!s/35]Q5DQ1w!$]O$S=HO3S=I!s:$?Q:9!#6y$JQ:<Q<NQ=Dp+03^Q!#<1VVQ!#<1WW!#Be:=KQ7U!#<22[!#<20ZO6S=LQ7WQ1s!%ex%\Q1vg02f7S=MQ8@Q1sO1S=N!w'$9Q7\!#<1$!s4,!%ry%1S=O!s<&:2!sE-fO1S=P!s7-gO1S=Q!s7&87!s/4C!sR-|!t8/7]!s4+9x!s/'z!s/'{!s/3:3!sx'E!s/'5!sA'4!s|-f!s|,}!s=-h!tI0i!tI57\Q7k!s=+:0!s=-m!s=,!sk/o!s=+8=!s=-q!t80r!s40sO1Q5D!y}%3!s$QS=R!s95SQ5Dg02g@S=TO1Q3^Q<3O1S=UQ!#@A$!#[|'!#[k'!#[Z'!#[I'!#[8'!#[#'!#Zn'!#Z]'!#ZL'!#Z;'!#Z&'!#Yq'!#Y`'!#YO'!#Y>'!#Y,'!#Xt'!#Xc'!#XR'<L!s/&!#C|-:]!#C|<!sB8`!s=9f!s=9g!s=9y!s=9z!s=9{!s=9|!s=87]!s=9^!s=9!ux97!u\97a!s=9b!s=9c!s=9d!s=9e!s=9!vw97!vw97h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=%!#`^L!s$cS=VQ6yQ=2Q=4Q5DQ=!%,U$=WQ5D!#<O%=2O2O1S=X!sF'Q6yQ:8!s%'9!#h^$=YQ<7O2S=ZQ:9O2S=[Q:;Q!s4$!s/$YQ<7Q:;!sV%!#L>$O4!%MV%=O!tJ%[!tJ%\O9S=]Q9EQ4]!#in$hFS=^Q5F!%5w$2S=_!sz$!s9+Q!sU$O4S=`O2Q1SQ=_g02iOS=aQ1lQ!#>'$5]Q=IQ=Jg02jPS=bQ1s!#=X$g02k\S=cQ1DQ=KO2Q=DO5Q!%75&8Q=`O3dQ5^g02l<S=dQ16!%x0$6f1!'@Z+6f2O1f1f0O!%]^+lZS=ef3f2O2Q!s/$!%Is$=f!#Cq$!sN%Q=e!-mL$!s/%0!$=r$!sx$3O1!sA$!%z/%S=gQ=f!sB&4O1!t$$!sB&g02mDf2!tO%f0n20!#B'&12!s-%0i2Z2b!%N=$Zi2[2b!'YB$[i2\1n!s1$\S=hQ!uW4=gpB112!#ce$[!s+$\S=if0Q1<Q1uQ67!#>o%j!%1E&s!wL%!uR$!sK%!uT$Q1<Q=jO2O3dO4i2]1HpB212]S=k!-~F$!u4$L!&#<-g02mhS=l!#WU%_!#WU]WQ!#BJWX!#WUN\!#BI0[!#WU&=mg02nmS=nQ=]O1S=o!y>%EQ!-sn&Q!-si$301S=pg0319Q:<g032AO2S=qQ=oO2O2Q2!yV$r!%%Q%!&$F'!,%4%S=s!#Jc,1!v^$33DS=t!#Ga%]Q=mQ=]O4!&'44!,+/%3!,'9$S=u!&'7,!%&^$=mg034HS=v!u;&wO2O1g035JS=xQ=m!se$g036QS=y!sJ&zO3!&'U%!#\v$!y~$2O!&Eb0!xN+`!xN^X!xNYY!xNO]!xN1\!xN+{Q!xA0!wh5b!wh'|!wh2Q!wc+^Q={!wc:`!wc&^!wc&}!wc5{Q!wV%Q=xQ={!sv&!wD9!&1,@a!t:&_!t:&~!&10-!s@-!uc&!&0g%Z!&0g%Y!$Ki0!&036c!v%&>!#RP-!&0600!y/3b!y/^Z!y/Y[!y/O_!y/1^!y/'>1!y/Cdf1O2S>!&3<1!y/0`Q>1!y/:!'J+%3!'I6$S>3!y/4>1!y/->1!sS%!y/4!w30c!w3^[!w3Y\!w3O`!w31_!w3+4Q=of1!w364!#<j$S>!w<'!,1h5!w90aQ>4!w9:!,4[%3!,4[11!w6'4!w6/!#7D$!w63!}7Ae!t/&c!xB&6!}74c!}76^!}7&]!}7Eg!v&%7O!&Mp>!x|+e!x|^]!x|Y^!x|Ob!x|1a!x|+8Q=o!/<I$!x|46!ux%9!v/&h!s5%:!y#>d!v+&f!v+^^!v+Y_!v+Oc!v+1b!v++;!{5:!'K%%3!'J3$S><!z++4!{8';!{8/;!sS%!{84!w&47!vs%!%Qk&i!}$Be!w#&g!w#^_!w#Y`!w#Od!w#1c!w#+>!w#:!,;1%3!,;115!v|'>!v|/>!sP%!v|0!#34@i!t,&g!x-&?!#343g!#345b!#34%a!#34Dk!x6%@!#34?!xj29!sZ%AQ!s]3!xa0!%PL&j!xa^b!xaYc!xaOg!xa1f!xa+B!xa:!'J%%3!'I3$S>C!wZ+8!xd'B!xd/B!sS%!xd2!vH-i!vH&k!vH^c!vHYd!vHOh!vH1g!vH+D!vH:!,?7%3!,?719!vE'D!vE/!t^$i!vE/!|%Am!t'&k!wM&E!|%4k!|%6f!|%&e!|%Eo!#5&4!#<42!x0'k!x0&m!x0^e!x0Yf!x0Oj!x01i!x0+F!x0:!'HZ%3!'Gd$S>G!w'+<!x3&!uo%n!uo^f!uoYg!uoOk!uo1j!uo+H!zA/H!ua%!zA0!v03!,C+%3!,B6$S>I!v0+=Q=j!s@,O3S>Jf0!yD$!sm'!sS0!v]/o!v]^g!v]Yh!v]Ol!v]1k!v]+KQ=N!v]+K!ut%5DQ=T!%ZD$!vb94!}W'n!vb&L!v5+>!vb&!s@%!}3'ef0O1Q>JQ=k!}[&!/P&%sQ1tg037TS>M!s7%O2dO3Q=jO3!%hM%=j!sV$!tQ3!'GZ%4!'Fd$S>N!tQ+@f0!s?,O!&Ds$Xf1Q1uf0O6!sp51!uC&!-c4$S>O!sp+?!s@0O3g0387S>P!#5'<43!te&1!#6000!s=0!#5$0l!#5$%k!$s},>Q!#5'945!#5'>!%gj$!zj&!v0-!vJ0!tL+@!tD&!tL$!'J#,S>RO3S>S!tO14fB!#>u$T!tX&4!s5%U!t[1S>VO2f0Q9GQ>SQ>V!t_$!%p/+f@!%uV$>W!%pu$>X!sD3@O2S>Y!%uV/>Z!sK3BO2S>[!%s=$>\!sD3DO2S>]!%uP$>^!sD3FO2S>_!%uM$>`!sD3IO2S>a!%uJ$>b!sD3KO2S>c!%uG$>d!sD3MO2S>e!%uD$>f!sD3RO2S>g!u&&h!sD3UO2S>iQ6WO3S>j!sD3YO2S>k!%ti$>l!sA0\O2S>m!vl&nO2S>oO2S>pO2S>qO2S>rO2S>sO2S>tO2S>uO2S>vO2S>wO2S>xO2S>y!t>36O2S>z!%u?%k!wK%{!sH09O2S>|Q!%w>$>!%u72>}!%U|$>XQ>x!~#&!yL%2!'x{$!%sX,6>!}['S>~p+01AQ>Wf8Q6=!+Ef$Q20Q6=Q6yQ1~Q69!s/&!'~~+TO1!'~E$?0!sB06u!s=&1!sY312Q6SO1!s^+2Q5DQ1~!#}h&S?!s'$!%Gg%!%qY$>ZQ>w!u?3@!u?2!zq,!uF&?5f|Q>Yf8Q6@!uC-@Q!t'2\Q>v!t'3B!t'2C!s|,6fxQ>[f8Q6B!s|-B!s|3^Q>u!s|3D!s|2E!s|,7ftQ>]f8Q6D!s|-D!s|3`Q>t!s|3F!s|2G!s|,8fpQ>_f8Q6F!s|-F!s|3bQ>s!s|3I!s|2J!s|,9flQ>af8Q6I!s|-I!s|3dQ>r!s|3K!s|2L!s|,:fhQ>cf8Q6K!s|-K!s|3fQ>q!s|3M!s|2P!s|,;fdQ>ef8Q6M!s|-M!s|3hQ>p!s|3RO2Q?6f`Q>gf8Q6R!sf-R!sf3jQ>o!sf3U!td2W!td,<f\Q>if8Q6U!s|-U!s|3lQ>n!s|3Y!s|2Z!s|,=fXQ>kf8Q6Y!s|-Y!s|/!ss2\O2Q>~fWQ>mf8Q6\!s]-\!s]-!$qF99GQ>{Q>}!s|36!}P4+03l!}P,fSQ>zf8Q66!t>-6!t>-g038QS?>Q1=Q!#5=$!#Cr&42!#Cr]j!#CrXk!#CrNo!#Cr0n!#Cr%g038oS??Q=SQ69!u\$1!v7&jO1f<Q69O1!v+$=!s=,O2S?@!&KS%!v#&!s@'!#B~&!#8r'!w71Q2!,\Q%3!'[\,!#8t0!wQ%Q!&+h0!ue%2mQ>Q!#?x,?AQ!&+f-!${8>!%-+A!%A{';U!%Ae-!$Dh@!to$S!&Nm$!uN$f0!uK8!&+@%!#C^$mO!%SP0!+mS$!vO/67Q?AO1O3eQ24fA!w]$f0O6i2^1!,0s$^!{L$>Se!#Bj$f:f1g03:3S?Bf1Q?4Q21Q5^f0O5O2i2_2Hr!u#$_!s+$1!|3%i2`3Hms!sv$`!#}i$i2a4__rc!s4$!+`]$`i2b4Hinv!s4$bf1f0O2n211100001012!$$?%!sF$]i2c3Hf!t<%c!sSEd2H!$HG$d!sRC!s+$2!sL'0!sL-123000i2e1e!u-$ei2f4Hsok!s4$fi2g3Hfb!s3$gi2h3Hv!s3%hi2i5Hpin!uy%ii2j4Hsc!&D6$j!s+$<i2k3Hb!wv%ki2l2C!,3X$l!,`b$DQ7NO1!&R}&!&><&U!#Oc%W!~o^O!~oYP!~oOT!~o1S!#Oc&?CO3S?DQ!&wn&Q!&w6-5]Q8?Q8=!&V3'4S?E!$0E'3S?FO3S?G!$Qj1!$MU/!$Qp0!%MO/!s+-;M!%M?-!%MK/?H!&u434Q8QO4!&u#1?I!$RsAg03;>S?!$V{U!%LX%9O2S?KQ8wQ5S!$Q'&?LO6S?M!%M|v!$Wa$?K!t9+NQ8XO7S?O!$TL\8VO7S?!%O{[!&tt88O6S?QQ!&uut9O6S?RQ!&u:/!&sk&!$U@U!%NL0B012Ui2m4__p!%Nl$m!{$<!#8E$!&_B$g03;bS?S!$7V%?!$th$FQ1Gf4O2S?Uf5O2S?V!$V&'4!&tN&?WQ1Ef9!$S|$f4!&tN2;!sS%1If!'_?,S?!%@T%FQ4Mf5Q8eO2!%8A+6!&t;@!s+/!$Vo6!%OZ/!s+$U!s+$m!$V{-Q!$V{+N!&m$+U!sA%3S?Y!&#[$?ZQ?Y!$WF+!&ts%Qf2f6f8p+02dp+03OO=!wi$!$^'&1FQ8hQ?C!&tr'?C!&tr4U!s<$!&tr,?DQ8>Q?FQ4e!wd$!tc'!tA$OO3S?[!s>$!&h{,90Q8nO!&e~'!s-$DQ!&s_'U!&s_2S!%B^$O!$e43O!&CD-Q?[p+01h!%]V8!&V;-!#4n/!''J83Q76O4f3Q8RO4O4S?\!$`tB!#4z\2qO2S?]!#4z/O6S?^!#4w}]!#4w'_Q8TO7S?`!$c'\7;O7S?a!%JG+C!$a3_!~Q3!~N$!,$r$Q!~I,!#[P$M!~F%c!%vS&f3!~?+!#[S$MQ!$aN$EQ?UQ1Nf4!'EZ8!}TC!%Z&+6vQ!|m2!|i03O!&~]1!#GI$8sQ8tf0Q?Yf6O!&w]68zQ!&tN&Qp!&tN:?[!&tN,!|o&2S?ef5!&tN@VQ67Q8p!&pO<93!&saKVQ!&sa+X!&qSF94!&qK9!#3Q$>!#3Q/!#@`+!#3V%!#3D$3DQ92O!$Gf$Df0Q!ui&!-zN%D!#B>B!&qK%OO8!y\$O1e!sa,!#5>%=!#5I+!&qJ+O1!t}3?EO4eQ!&]M$?D!&]M&!&[x+!sK$!&\Q'?GO3O4S?feQ?fQ!&]A%Y!sF&?EQ9DO3S?g!&\c0VQ7XQ?gO4S?heQ?hQ!&\^1Y!#f-$?i!&\^7Y!#f-$?j!#f-/?k!sN6BO2S?l!#d,$?m!sG6DO2S?n!#f4$?o!sG6FO2S?p!#f7$?q!sG6IO2S?r!#f:$?s!sG6KO2S?t!#f=$?u!sG6MO2S?v!#f@$?w!sG6RO2S?x!u<&y!sG6UO2S?zQ9[O3S?{!sG6YO2S?|!#fI$?}!sG6\O2S?~!#fO$@0!sG66O2S@!#Tj&R!w8$@2!sN69O2S@3Q!&\4'Q!#e{1@4!%1G$@5O2S@!s|$7O2S@8O2S@!sc$:O2S@;O2S@<O2S@=O2S@>O2S@?O2S@@O2fgQ9GQ?kQ@@fc!s1$mQ@?f_!s1$oQ@>f[!s1$qQ@=fW!s1$sQ@<fS!s1$uQ@;fO!s1$wQ@:fK!s1$yQ@9fG!s1${Q@8!#Ve&WQ9qQ9vQ?zfC!#]3$?}Q@7!&X:$@0Q@6f>!s1$2Q@5f:!s1$4Q5Bf9!&XEK?i!#[/%91Q!&V/%@A!{[/!{N$!sG'!&V#3?l!sD-!&Uw$@B!sG0n!sG-!&Ug3?p!sD,!&UT4?r!sD-1!sD4t!sD-2!sD4v!sD,!&U<4?xQ!tu2z!ss-!&Tt3?|!ss-!&Tt3?~Q!vQ1@1!ss-4!sU3!z]%!sD&!&TWI@CeQ@CeQ:7Q91!{Q%:<O3S@DeQ@DQ9GQ!&M,$!&Ld$!&LC$!&Kf'8g!%_O%R!%|v$@EO2S@F!sJ$P!s+$S!s+$V!s+$Y!s+$NQ:tO2S@GO2S@HO2S@IO2S@JO2S@KO2S@LO2S@MO2S@N!&F[FgO3S@O!#=+5;0Q!&DE1!sQ$P!sQ/!&DE'@N!s/$!&DE2!#@[/!&$|-!#T#49!&>8-!'e$-!#Sc/@Q!#EbC!#RbZ?N!#D<$@R!sgZ;4Q8X!#Q1\XQ8[!%c~-6!#PlY!%#-B?bQ?c!z?$FQ4Lf3O2f6!#DT$1M!0V%$!$}A%f4f5O2S@S!#D`Z!#O0$!&EP'!#Nu-Xp+03TO3S@T!#Nu$@UQ@T!&<i/f5f9p+01A!z9%:!za5!#S,;!&E94!s+$!#Z`$!yn-!&%>F!yfE!#XV^!ya;!&Dn;;>Q?Q!&DA_?R!%0$0!&Cl$!#Wmh!s+$!#We<?TQ!#W6'E!#V}%3!&#&%!&6i$!&D0'Uf8!#6`$Q1Ef:!sR+!#WQ'S@!-62%@S!&D$6!#Vp^!&D@'!zR%!&DF7!z[2<!#5k5GQ@MQ!&?U'@L!s/$!&?U+Q;CQ!&<w2f~O!%pp5Q;EQ!&9]2!sP3!tB%@FQ@KQ9GQ8gQ@E!#8A1!&9Z$T!&9Z'Tp!%r1=!#7b=!#UeE!#TlC!#SxD!#SY,!|cT7>!&/`5!#6Fy?dQ1Ef8!#Sp%Nf4!&:S6!#6-R:ZQ6v!z='!#Sq,Tf5f9f;!x#%:!z26PQ@JQ!&:h'!&:-0!#b&3DQ!&8X<5Q!&8N25!#[l15!&8z%5O2!#F8%!y+d!#4_:_!#;`0!sd:!&8q[!&89<;S!#6k%!#6i\!&7+7!#6kVi2n4__x!-%m$n!z`H!s%&SQ1Df4!#\20!#6~%1G!#=y$W!#>A$!sP&!&7l'5O!&7l94!#7L%!#gg%!#7h$5!#7h'f9O!#gr+Nf4f7!s6%Nf5!|,C!#7YBn!|?8!&83$!|?%!#u,'!&8995f9f}!#7b$!&8=$=!|W6SQ@IQ!&0w'@H!s/$!&0w+Q;XQ!&-A3;!#7c8ZQ!&'d3;O!&'d8@GQ!&&z%N!&&z&!&JK6Np!&JK$Q!&JK,Q!tK9_Q;`f0Q;I!sO;!&$b-!&$QlQ;dQ;fQ!#JK0!sA'gQ;hQ!#K90O4Q!%zNPQ;jQ9w!%x;$@!%cm%@X!%oY99w!%x;$@Y!sO&Y!sO>vO2S@Z!sO&Z!sO>wO2S@[!sO&[!%uv99w!%x;$@!%d]%@\!%rW99w!%x;$@!0zM%@]!sO>zO2S@^!sO&^!sO>{O2S@!%e+%@_!%sI99w!%x;$@`!sO&`!uC>}O2S@!%e,%@a!tI>~O2S@b!sO&bQ!%uv89w!%x;$@c!sO&c!sO>1O2S@d!sO&d!sO>2O2S@!0{|%@e!sO>3O2S@f!sO&f!sO>4O2S@!,ir%@g!sO=;!vf$h!sO&h!v==;!v=$i!sO&i!w`=<!ul$j!sO&j!zN=<!uC$k!sO&k!%wsU@leQ@leQ<6!sv$NO2S@meQ@mQ!%q3@!%^62!%q3&@!&%i%@n!%kD&@opB!%q3E!sw5!%q3,@!&%m%@p!s|+q!s|%S@r!t#T!%q3$@!&%F%@s!%q3&@t!sz'u!szT!%q3$@!%f;%@v!%e_%S@w!sz'x!szT!%q'$@!%eK%@y!ur+z!sz'{!szT!%q'$@|!sz&|!%q'0@}!swT!%q'$@~!sw&~!ts'A!#=i$3SA1!#fb$A!s<$3O2SA4O2SA5O2SA6O2Q1DQ<jQ@o!%o5,@rQA6!s?$mQ@q!s?/uQA5!s?$kQ@t!s?/xQA4!s?$lQ@w!s?/{QA3Q!%pM'Xf0O2Q@z!sH/}QA!tT%!%pE4!uf3!%pE0!uQ$!s`$oQA0!%p3IQ<pQ<}!%mr&A!108$QA7!%kMC}!%mr/A!11W$QA8!s_G!%mr$A9!sZ&9!%mrC}!%mr&A!'R\%A:!%mrC}!%mr&A!1$J%A;!tjG!%mr$A!'Zy%A<!%mrC}!%mr&A=!sZ&=!%mrAA>eQA>eQ<|Q;kQ<~O2SA?eQA?Q9GQ!%iS'ZQ<}Q=5O4SA@!%hs?T!%hs&AA!%\{0AA!%hs5!#Hp2!&|>48NO!&`?$SAB!sE&A!'\M'O3!%i=,!#d9f!#cr[5X!#crH!tg:L!s_+=8O8!tR[!$'rD!%k-'!#PP0!%j[$!#e4~EQ6x!#Mj,5Q!1Ai25!#Lt&Q1EQ@W!1<g$!yx,f5Q4Mf6!ys+C!%k]8!#V]X!#[P$VQ1LO2Q5dQ!#eo-Z!sA$O3SA!'}D$SAEQA!s@$Vp,1Sf7f;p+02ip+!+D?%TO;!#I[4!#a8;!$Ay,!$@vC!#eQg!$>b[?Q!%mW^?RQ!%m&/!%lB&!#e=~!#e=1!$=<&!#dW$!$=,%5Q!$<v+2mQAC!%lMA!#TCH!#dv8;a!$<^%!yY$!#]_/!yb+f=!yd+T!#T73!#88'!%le%}!%le$AF!#6h1F!%le/Q=>Q<}!%l`-Q=?Q!%lK'!#8$$!%l;&}!%l;7A@!%l;$Q!%l6'!s\%DO4SAGeQAGQ!%kk+!%Ta%=HQ!%k,1]Q<qQ7UQ<r!%i7/[Q1vQ!%i2%{O1SAHQ!%e#'!%i2,!%h}4!%hu'!%hm':!%gX&!%hm+:Q8<Q9~O2Q!%e65AI!$ue&Q=UQ=VQ=WQ!%Xz,=\O9SAJQ?gQ4]Q!%W_3!s@$O4SAK!#5-$=_Q!%WZ2!uz$!%WU,Q!%WP$<q!%WP4AK!%WP$Q!%SW<!%=n+^!$QK%=K!$Oz$=L!$O[$ALQ=nQAJO1SAM!%Q]7Q=pQ=qQAM!yG$22O3SAN!#~-%!%&:'`!%8>A\QALQAJ!%#y6!,uc%3!,uc3!$#0$ALQ=v!to&OO!$z9%AL!sX%=y!s@&PO!%Q/H=mQ!u]0ANQ!%SL3Q!%SG0!u+-!%S,7Q!te,!%Rs%Q!t]:!%-~5!%OB/1|p!%O\'!tp&!$='%Yp+03X!#9Z+\!s6$O3O4!$w;%!%Pw0O!%7U1!xy1a!$WF]!$W2%!$WFRZ!$WFN^!#JE0]!$WF&AQ!x&4!%Pc0!x&0_QAQ!x&0~!yq5Q!x&-AQ!s\&!x&3!vZ&>1QAM!%K5,!{j+>5Q!%O6D!tW-!%Nt,!%Jd'1!tW-!%Nt&!tW2!%5S@d!|S&!0tP4|!s=,!yj1]!y_$!yj,`!s6$!yj-!~A2!0scD!yx+d!yx^\!yxY]!yxOa!yx1`!yx&QAM!%J`,!xO,9Q!%MT2!xO0cQ>8!xO0!%O%+!%G{'8!xO/8!s\%!xO4!tE2=Q!%KjA>;!tE0!%IB+!%ED';!tE/!%IB%!tE0!ylAh!yl&f!yl9f!yl6a!vo$!yl,d!w#%!yl<jf1O2SARO!%EFA!v5,AQ!sT3!v50g!zB&i!zB^a!zBYb!zBOf!zB1e!#5<'S!xC0!%IW+!%D{&AS!#4d-S!uj%!xC2!%HE/>B!sx0!%Eu+!%BV'B!y=/!%Eu%!sx-!y;Al!y;&j!y;9j!y;6e!y0$!y;,h!s6$!y;=n!%BXL!&j^&l!xm^d!xmYe!xmOi!xm1h!#41'!wp-!%F@+!%B;&>F!wp/Fp+03k!wp1!s`%!%Bu+=Q67!#GL%Tp!%C?'O3SAU!%?s2!s[28hQ>HQAHO!%AD1!%=e9!%@Z,>Q!t:%!%A/&!w~%!%=K$AUQ=hQ!%sV'|QAT!$V]%1{O!%sN1|!%sN'ATO!%sN$pB212]!y6&!%>3%{Q1tQ!%>-%{!%>-$AT!$z-'ATQ!%>-'!%<z,!%=l$!%<y'!v$$Xf1Q1|!%=l,!%?o,?!{5&!%?o&Q!%=M4!%;h,!{c&!%;h0!{c&k!ze%!{c+n!s6$O3SAV!{f5!%;U2!{],!%=2/!uN-!tv&!0{r/}!%=2$j!z7$!tH,m!s6$O3SAWO4SAX!tK0!%=-'3!}35SAY!%='&AXQAYQ9GQ!%8C-!%89'jO1O3SA!%<^,!%82&!tY&!$Q7/A[!sN,24f@Q?0O2SA\!ss&i!sK%]!sK31O2SA^Q!+Q{5i!-8G%!$[j%O3SA_!sa02O2SA`Q67QAW!sF%aO2SAbO2SAcO2SAd!%9n:1!%9n$!%9X$@!%9X7?!#Do%!%8@:1!%8@$?5f{!%7{8!sf1!%7{31!%7{$?6fw!%7e8!sf1!%7e31!%7e$?7fs!%7O8!sf1!%7O3!,eI%?8fo!%798!sf1!%7931!%79$?9fk!%6{8!sf1!%6{31!%6{$?:fg!%6e8!sf1!%6e31!%6e$?;fc!%6O8!sf1!%6O31!%6O'_!%6O8!sf1!%6O31!%6O$?<f[!%698!sf1!%6931!%69$?=fW!%5{8!sf,!s]2!%5{%V!%5{8!s]+!$+s99GQAZQAd!s|3!%5{7kO!%@M+AefR!%5~8!u`0A[QAc!t'39!t'3!#3J%j!%2b6fQQ>|f8Q69!t5-9!t53]QAbQ!%79$A\!#;8%!%79$1!#>{]i!#>{Xj!#>{Nn!#>{0m!#Dj'fQ??QAIQ?0!u^$1!#68+f<Q?0!%771i!vT$6QA]!$_;&!#7[&QAeQ?@!#6%%!s<,!#7{,!%3i%?0!%3i$pB212^!vu$_QAa!vu'^!#F2&!tg+1!tg+!#7T5!+bQ/SAgf<Q?1!u'+Ag!t|$!tc%A^QAg!%9',!st4j!st3h!yV4!sW1k!#8{2!yb%!vP+!t06!sW0SAi!#@O%=QAhQAi!vC,1!vC0!v:&`!v:42!v:,!x_B!$mi%iO8O1SAjf<Q?2!vF,j!vF/`QAj!vF/!%=tA!t$&j!t$%k!vR2!#>y'o!vP$O3O1SAl!vI,eQ1DQAV!{C$!yR&!#C|$!sJ'D!vm,AVO1SAmO2!$sX%!#A>%2fP!u3,kQAm!ve,2!ve/!#4?,AX!%:n,Q!%:i$3!%:i-!tI$!%:c/!sj$!%:\%!s+$!%:T%!s+$b!%9KGc!sLH!%:?c!tl$!%:@$!-oq$g!s+$!-n2$i!s+$!%9k%!sp$lf0O1n10212X12101021112e1112\i2o2b!sx%o!s+$1i2p2R!%:v$pi2q2V!s2%qi2r3Hml!s3$ri2s2P!$Fu$si2t3P1!/Ie$t!u++0!uR9i2u3P2!wE%ui2v3P1!sm%v!s`Ew3P1!%0[$w!%>NDx3P1!yw%x!vh7!sS1y3P1!/K|$y!t$Ez2P!u6%z!t#E{3P!/L}%{!t#E|3P2!uV%|!sSE}3P1!/Mm$}!sSE~3P1!u&%~!u&D303P11pB0130!sSE13P1!s3$31!sSC!sF=i324RODFpB2132i334RODS!s4$3i344Hstp!s4$4i355Hsda8!tA$5i364Hsd!}`$36!u~+!yX62136i374Hdo!sb%7i383Hdo!s3$8!z;?2138i393Ht!}&$39i3:2H!s2%:i3;3Htm!s3$;i3<4Htt'!s4$<i3=4HS8!s4%=i3>4Hsp!s4%>i3?3Cml!tK$?i3@6Celems!s6$@!{pD3A5Cbase!sU$A!wkEB3Cex!sS$B!sSEC3Cst!sS$C!wx?D1a!uA$D!~o$!&m|$!#4h$!/U[%!t8?!s^%0127i3E5Csta!t@%E!uqEF4Cop!sT%F!uCEG3Chm!sS$G!sSEH3Ch!wY%H!sSEI3CBC!sS$I!sSEJ3CDP!sS$J!zc+!sS<K3CH!sS%K!sSC!s+$8!tNC!s+$9!x;?L1C!w[$Li3M3_H!~\%Mi3N2M!tX%N!uZEO2MS!sR$O!sREP3_H!#3<$P!sSEQ2_H!sR$Q!u_H:!sLH;!sLH<!wG?!{''3Qi3R2H!s2%R!uFES4HPB'!sT$S!sTET3HS!sS%T!x0?U3HL!#3b$Ui3V2MF!sY$Vi3W3HAG!s3$W!sf+!|k<X3HR!{;%X!v>H@!v>=i3Y3RSL!ss$Yi3Z3RO!s3%Z!tUE[3L!|j&[!v?E\3R!sS&\!wt?!u&+>!uPH?!srCi3]2H!tF%!#:x?^3HR!{Q%^!s_$ki3_4Hovf!s:$!#EX$=i3`2H!wl%!#EF$Xi3a3!sK'ai3b2!vi&bi3c2!vh&ci3d2!ur&di3e2D!s>%ei3f1!#5L$fi3g2m!~-%gi3h4reg!#9\$ho").
Qed.

Goal True. idtac "h1_scan_step OK". exact I. Qed.

Lemma h1_scan : forall f b regs m1 m DL BC OL SL ovf,
  Z.of_nat f = b + 1 -> GI m1 m DL BC OL SL -> 0 <= b <= ML - 1 -> 0 <= ovf < 600 ->
  0 <= gen_bitlen_find f (W4 DL BC OL SL) b ->
  H1S regs ovf b ->
  let r := gen_bitlen_find f (W4 DL BC OL SL) b in
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x6f8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x720)) : word) m s6u_rom)
    /\ H1F R ovf r (arr_get BC r) /\ 0 <= r <= b
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HK HLb HS8 Hmc Hsp.
  induction f as [|f IH]; intros b regs m1 m DL BC OL SL ovf Hf HG Hb Hovf Hr HR0; [lia|].
  cbn [gen_bitlen_find] in Hr |- *. rewrite bt_bl_count_get in Hr |- *.
  assert (Hb1 : arr_get BC b = 0 -> 1 <= b).
  { intros Cz. rewrite Cz in Hr. cbn in Hr. pose proof (GenBitlenModel.find_spec f _ (b - 1) Hr) as (A & _). cbv zeta in A. lia. }
  destruct (h1_scan_step regs m1 m DL BC OL SL ovf b HG Hb Hovf Hb1 HR0) as (R1 & Hms1 & HR1 & Hfr1).
  destruct (Z.eqb_spec (arr_get BC b) 0) as [Cz|Cz].
  - destruct (IH (b - 1) R1 m1 m DL BC OL SL ovf ltac:(lia) HG ltac:(lia) Hovf Hr HR1) as (R2 & Hms2 & HR2 & Hr2 & Hfr2).
    exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HR2|]. split; [lia|].
    intros r Hq. rewrite (Hfr2 r Hq). exact (Hfr1 r Hq).
  - exists R1. split; [exact Hms1|]. split; [exact HR1|]. split; [lia | exact Hfr1].
Qed.

Goal True. idtac "h1_scan OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma h1_fix1 : forall regs m1 m DL BC OL SL ovf r,
  GI m1 m DL BC OL SL -> 0 <= r <= ML - 1 -> 0 <= ovf < 600 ->
  H1F regs ovf r (arr_get BC r) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x720)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x744)) : word) m' s6u_rom)
    /\ GI m1 m' DL (arr_set (arr_set BC r (wrap16 (arr_get BC r - 1))) (r + 1) (wrap16 (arr_get BC (r + 1) + 2))) OL SL
    /\ H1O R ovf
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb HS8 Hmc Hsp.
  intros regs m1 m DL BC OL SL ovf r HG Hr Hovf HR0.
  openGI HG HC RDL LDL RBC LBC ROL RSL. open_ciT HC.
  destruct HR0 as ((P10 & P11 & P12 & P19 & P24 & P26 & P2 & P16 & P13 & P14 & P15 & P22) & P17 & P5 & P6 & P7 & P28).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof ml_range as Hml.
  assert (Vr : pb BC r = arr_get BC r) by (apply (pb_get BC); [intros q Hq; apply RBC; rewrite <- LBC; exact Hq | rewrite LBC; lia]).
  assert (Vr1 : pb BC (r + 1) = arr_get BC (r + 1)) by (apply (pb_get BC); [intros q Hq; apply RBC; rewrite <- LBC; exact Hq | rewrite LBC; lia]).
  pose proof (RBC r ltac:(lia)) as Rb. pose proof (RBC (r + 1) ltac:(lia)) as Rb1.
  assert (P28' : getr regs 28 = zw (pb BC r)) by (rewrite Vr; exact P28).
  run_open 30%nat [false; false] NoReads H1FP
      [S; T; SP; E; r; MC; K - 1; ML; 0; ovf; 0; 0; 0; 0; 0; NBC; 0; 0; 0; 0] FC DL HP DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: dbg_left.
  nf_in Hms. rewrite ?Vr, ?Vr1 in Hms.
  blk_finG Hms HR Hfr HB HRC HAG MS MP MF HFf [KBlc r; KBlc (r + 1)]
    ltac:(split; [exact RDL|]; split; [exact LDL|]; split; [apply blc_set_range; apply blc_set_range; exact RBC|];
          split; [rewrite !arr_len_set; exact LBC|]; split; [exact ROL | exact RSL])
    ltac:(split; [hregs HR Hfr | fr_weak Hfr]).
  all: try (rewrite ?wrap16_sx_addk; first [reflexivity | f_equal; f_equal; lia]).
Qed.

Goal True. idtac "h1_fix1 OK". exact I. Qed.

Lemma h1_fix2 : forall regs m1 m DL BC OL SL ovf,
  GI m1 m DL BC OL SL -> 0 < ovf < 600 ->
  H1O regs ovf ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x744)) : word) m s6u_rom)
           (mkst R (if 2 <? ovf then ((waddr! (AddrU.f_build_tree + 0x6f4)) : word) else ((waddr! (AddrU.f_build_tree + 0x760)) : word)) m' s6u_rom)
    /\ GI m1 m' DL (arr_set BC ML (wrap16 (arr_get BC ML - 1))) OL SL
    /\ (if 2 <? ovf then H1O R (ovf - 2) else H1C R)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb HS8 Hmc Hsp.
  ltac2:(KReplay.run1z (kr_t_BuildTree6u_8 ()) [] "#2sTp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1CQ1Cg005<S1DQ!s%$g005ZS1Ep,1Fp,4mem0p,1Sp,1pp,3PBLp,2dsp,2spp,1tp,2FCp,2HPp,2DPp,2MCp,1Kf6f5f4f3f2f1OCg006gS1Fg00:US1Gg007^S1Hf1O2Q1Gf1g00:7S1I!uo-1!s%$!s/%!ut$JO1S1KO1!s$%S1L!s,%MO2S1NO2g03<?S1Of9f2O2Q!t;$>;S1P!u@?spf9f8g00?HS1Q!uQ&!uL&f7!uN$Q1I!wL$g008<S1Rp,1K!s:'O2S1S!uo$!uf%!uu$O<O9Q1F!vm$Fg007BS1TQ1Hf0O2S1UQ1Gf0g00@aS1Vp,1tO1O2O2S1W!s[$TQ1Hg00;KS1XQ1Df9f1O3S1Y!vG$Q1YQ!vC0!s%8;!v7%Z!vI'!vQ,[O1S1\O2O2!xz%i201ipB1120!tz%;1S1]!xt%B4S1^Q1Df7O2Q!tx+3!uP+Q!uA&!t_$!zS$_!u>%`!u>+Q!u9%8!u9%a!u9&aQ!tQ/!tL+Q!tG$Q!tB%6O2Q1_!t<&!st&f5!yC%5g00CFS1b!v%'!|1&c!s6$!{{$dO2S1eO!xv%!sd&4!sd%4Q!s?%!s$,g00CcS1fQ1>!s%$fQ!|0$!v/%D=S1gg00E@S1hg00FLS1ip,2fxf=g00GMS1jQ1<Q!zy9!s8/!s>2!~[$kO1S1lO1S1m!u:%n!wr,o!x'3pg00H0S1qO3S1rf;g00HLS1sO5Q!ta'1g00IWS1t!~i$3=]S1uQ1cf6O2S1vQ!ty9!u&/!s5%n!tI1!tQ,wQ!tL%x!sq4!uW/!u04y!s]&zn010!s#$20000f0Q1sO5!xT&!#3xc<f0f:g03>:S1{!|I$g008YS1|!zz%g03?LS1}Q1R!zW&9Q!sB'O3!~1,O1O4f8f7OC!tf$tp-0Q1vQ1Of1Q1Rf6Q1c!yM%1YXS1~f1O1!uN1Q16Q15O1S20!{;$tg00L2S21!~V$M9S2!z4%NIS23O3S24!sM$=g00NiS25f3f1O2S26Q25f?f1O2O3!}f'11r!|@$1!zz%i222m'pB012!s4$31R!s3$3O2f2Q!#5RC;f:Q!#5M39!#5M/Q!#57&8f7f6!#573W!~K3<!~K$27!~K%27!~K&S28!~N?:O2S29!#3m5!#3S3;!t-%:!t-&:!#3SE9!#3S68!~m%8!~m&S2;!sB,!u3%f7!#313!ul<=!td%<!td&<!tdF;!#6U7`Q!vG;29!u;5!uP$Gf9!tw&Q2;!tx,!#4~5Q1gQ1h!#34'AQ1rf?Q!#3H0Q1tQ1=Q!#3>$!w]$=Q1xQ!}r~,1Kf@f0f>Q!}m%=!}L+Q!}c/=!}c=<f;!}c/2=!}c+:!}c&Q!}^820Q!}2'Q!||%C!||/!|w/!|q'!|l+0!xw9?!xw%>!xw&>!{e+?!xz?>O2S2@!x}9!s_@=!{A7!zD%f<!{A+A!sB,!z4$Gf;!{A2!s~3?!z[:!ud2@!ud%B!ud&B!{]@2@!ty5!u6$Gf=!{#+A!z}MEQ1rfC!z}?!vu$C!z}~!z}'Df0fB!z}&A!z}9A!z}=@f?!z}0C!z}+>!z}RG!z}O!x]-AO2S2D!x`GC!x`%E!x`&E!x`AD!x`5@!x`%@!z[+!sB-!z4$Gf?!z[0!tY<D!tY%G!tY&G!#6rEB!|=7A!tD%A!zB+F!z@KIQ1rfG!z@?BO2S2H!z@~!z@'Hf0fF!z@&E!z@9E!z@=DfC!z@0H!z@+B!z@RK!#6?Q!xD4F!xD%I!xD&I!xDFE!xD7D!xD%D!y~+J!sB,C!sB%C!y~-!sz3F!sz7!{\%fE!y@+J!y>IMQ1rfK!y>?FO2S2K!y>~!y>'Lf0fJ!y>&I!y>9I!y>=HfG!y>0K!y>+F!y>RO!#4XYH!w^7!s;$GfH!xZ+L!sB,!~}%fG!xZ+!s`0!y}%fI!x@+L!x>GQQ1rfO!x>?JO2S2M!x>~!x>'Pf0fN!x>&M!x>9M!x>=LfK!x>0M!x>+J!x>RS!x>O!wD'K!wD%K!w~+NQ2N!#S~$OjS2O!w:$I!#SP62!s;:!#Q='!#Uj$2PO1S2QO1S2RO1S2S!#QL,2TO1S2U!#Qb12V!t@71Q!sO5W!ti:1Q2T!sR1O1S2X!xW<fP!#NA4O!#NA8NfMfL!#NA&;!vG%PkS2YfPO1!s5%RDS2Zg00SK!t4%2spO2S2[fQfPO3g00TXS2\fP!y5$R!sF$!u>,!v>'S2]O2S2^Q1dO2S2_!u`78O1S2`!uY/aO3O!#<#IUQ1rfS!|O?NO2S2b!|O~!|O'Tf0fR!|O&Q!|O9Q!|O=PfO!|O0b!|O+N!|ORW!|OLEQ!|$%2VQ2WQ!yp?R!yp5Q!yp9PfOfN!yp/Q2YfS!yk$Q2ZQ2[fTfSO3Q2\fSQ2_Q!x[,!sP$T!sP/UfT!sP%T!sP,!y'GYQ1rfW!y'?RO2S2c!y'~!y''Xf0fV!y'&U!y'9U!y'=TfS!y'0c!y'+R!y'R[!#6TM2YfV!wM/XfW!wM%W!wM/!sD'YfX!sD%X!sD'!wiG]Q1rf[!wi?VO2S2d!wi~!wi'\f0fZ!wi&Y!wi9Y!wi=XfW!wi0d!wi+V!wiR_!wiO!wA$[fZ!wA%[!wA'p,3HLbg00U\!v5%!v-/O4Q!#@@,p,1SO2S2eQ1Tg00V^S2fp,1Sg00W;S2gO2S2hQ1bQ!#j,%1!s%1!#;]%iO1S2jO1S2kO1S2lO1S2mO2S2n!#<v$o!tA/g00XCS2pp,1pO1O2Q1TQ2fQ!s7'!tt&2S2qQ!sf'r!#:'$YPS2s!sU$hQ!sf2q!u?%O2S2t!sS&jS2up,1FQ!uH%!#9k&lO1!s\%I!#9k%v!yY%!sS8!#=K0!s204O1S2wO1S2xO1S2yO1S2zO1S2{!v2%|!#:j'2Q1c!t2A1Q!sU1I!#tQ$2}O3!sZ+!v=13!y'%S2~O2S30O2S31!}$GbQ1rf`!}$?[O2S32!}$~!}$'af0f_!}$&^!}$9^!}$=]f\!}$/32!}$+[!}$Rd!}$OoQ3!#5j$rQ30!w7GfQ1rfd!w7?_O2S33!w7~!w7'ef0fc!w7&b!w79b!w7=af`!w703!w7+_!w7Rh!w7O!w-%FQ2tQ2~!w7GjQ1rfh!w7?cO2S34!w7~!w7'if0fg!w7&f!w79f!w7=efd!w704!w7+c!w7Rl!w7OtQ2~g00[3!#DBHi!#DB4h!#DB8gfffe!#DB%S35fFO<!#7P$\8S36!t</fi!t3'Q35O8!sL%]CS37Q1h!sC%Q35O4!s?%^MS38Q35!#Ky&_dS39!sO'p!sO'Q2Z!u;-fi!#77%\!su&2g!s7,!#6j3!#vJ$`mS3:!vv$A!sl'0O1g00aFS3;Q1@O1S3<O3O1S3=Q!sQ'fkf1O1Q!s?%!wH%i241x!wM$4O2!s$/Q1FQ!v$2j!v$+!w,4i!w,9hfgff!w,+>!v]$Q!vX%!ss$Q3>!v/%38Q3>!#Ch$!vN%j!vN%>!vN7j!v=+j!vN3j!vN7Q!uy/l!uy4!ut5!~9GoQ1rfm!~9?hO2S3?!~9~!~9'nf0fl!~9&k!~99k!~9=jfi!~90?!~9+h!~9Rq!~9N!yq2l!yq=k!yq9jfi!~;$MCO<!yn/m!#@]$!sl3l!sl9kfj!zz$!z_%@!zK,@!zK/m!zK%@!zK7m!z:+m!zK3m!zKDo!zKH!uQ'n!uQ9m!uQ9lfkfj!uQ+A!uQ,A!uQ/n!uQ%A!uQ7n!u@+n!uQ3n!uQDp!uQD!|tGsQ1rfq!|t?lO2S3B!|t~!|t'rf0fp!|t&o!|t9o!|t=nfm!|t0B!|t+l!|tRu!|tO!yN$p!yN9o!yN9nfm!|<$!|g$!yK'!sc4p!sc9ofn!zN$!z3%C!z$/q!z$%C!z$7q!yo+q!z$3q!z$Ds!z$F!u;9q!u;9pfofn!u;+D!u;/r!u;%D!u;7r!u&+r!u;3r!u;Dt!u;B!|;GwQ1rfu!|;?pO2S3E!|;~!|;'vf0ft!|;&s!|;9s!|;=rfq!|;0E!|;+p!|;Ry!|;O!y86s!y89rfq!{h$!|2$!y5-u!#:a8t!sl9sfr!zA$!|x,!yg1u!yV+u!yg3u!ygDw!ygD!u''v!u'9u!u'9tfsfr!u'>!#Wh&\!s~$!u'0v!u'Dx!u'@!{jG{Q1rfy!{j?tO2S3F!{j~!{j'zf0fx!{j&w!{j9w!{j=vfu!{j0F!{j+t!{jR}!{jO!y$$x!y$9w!y$9vfu!{H$!y$;y!xo+y!y$3y!y$D{!y$B!t;3z!t&+z!t;3z!t;D|!t;>!z;Fp+01@Q1rf}!z>?xO2S3G!z>~!z>'~f0f|!z>&{!z>9{!z>=zfy!z>0G!z>+x!z>Qp+01B!#goO!x>/|!x,+}!x>3}!x>C!wV$!xA@!sn$~!t#3~!t#GA!t#<!y@JDQ1r!v:$!yC?|O2S3!$5z~!$5z%p+01Cf0!uO$!yI%!{3&!yL6!s@1!yO4~f}!yO0!$6-+|!yOUF!yOO\!u5$!x<2!w%%!x?FD!x?>!so'C!soGE!so:!y-JH!y-&F!y->!u_$O2S3I!y1~!y1-G!y1%E!y1,D!y1<D!y1<!v`$!wV$!y70I!y7'!uL$!y:UJ!y:TE!x5GH!x5:g00ah!#bnG!#<,++01G!v~%+01F!#<57!tf$!v^$!vE%,2MCfcOG!#a~$c5S3JQ1h!sp$Q!#um'd8S3K!w3&2S3LQ2}g00eJS3MQ3Mg00eiS3NO1O1S3O!$FA'!wr&,2FCO2S3PO7Q1FQ!t-0Q3L!wO$S3QQ2}Q!sc5+01FO2S3R!sc6!}8$1!$ea71Q2xO!$2]/O1S3SO2S3T!t7$M!s%$OO1S3UO1S3!$3y$!$_$-1Q!$0i+S3W!s,%X!uJ+HPO2S3Y!teE!#y1-2Q!$bC$O1S3ZO1S3[!tm+2S3\!wr+3MQ3NO1Q!t>-D!t>$]!u}N1Q2y!t9%^!s,%_!tI'`O2S3aQ1c!w7$_!w1,EO2!t/$g00fHS3b!uL@2Q3!$iU-2S3cQ!vf&3O1O5!tw$!si>2Q!uu1d!sd$S!s_G!vm+2z!uH%e!tW,S3fO2S3g!xR'!s%%VO1S3hO1S3iO1S3jO1S3k!{m$!t>H!s%$!#{+$!u%/lQ!sk%CO5!sh1!|I,gJS3m!|I,nQ2vO2S3oQ3V!#FJ$5O2!s$3!xQ0HQ!|~$!|&0!|Z4HQ!|O>G!xD&!sU0!{m%VQ3XQ!{+4HQ!zJ9!z=4HQ!y]/!}[+b!sE,!y%>HQ!xa:HQ3g!vw&E!sA5!w:'D!w:/HQ!vp?!#;XIM!#;X%K!#;XAFO2S3p!#;X~!#;X+L!#;X$J!#;X+I!#;X;I!#;X?Hp!xy$!#;X-p!#;X-F!#;XT!$J_N!yJ+J!{6GK!{6?JO2S3q!sX5!{9?K!{9KKQ!#5p7I!|R+b!sO,!{C>K!{C;K!{C,H!sA5!{C'G!{C/K!{CB!u4-L!vV?K!~f4L!vSAL!vSKL!~f1q!vI2L!vI@L!vI;L!vI,I!sA5l!vd-!s>/!vI<!~dJQ!~d&O!~dB!zD$r!~d~!~d-P!~d%N!~d,M!~d<M!~d@Lp!xw$!~d/r!~d/J!~dUS!~dWN!zg?MO2S3s!yz2O!zjAO!zjKO!zj1s!zj2O!zj@O!zj;O!zj,L!sA5!zj'K!zj/O!zj@!u$-P!upAP!upKP!#518N!#513P!uz@P!uz;P!uz,M!sA5l!v=-!s>/!uz:!}dJU!}d&S!}dBNO2S3t!}d~!}d-T!}d%R!}d,Q!}d<Q!}d@Pp+01!$R</3t!}d/N!}dUW!}dWR!z@AS!z@KS!z@9Q!z@4S!z@@S!z@;S!z@,P!sA5!z@'O!z@/S!z@>!u0-T!uYKT!uY9R!uY4T!uY@T!uY;T!uY,Q!sA5l!ut-!s>/!uY8!|qJY!|q&W!|qBRO2S3u!|q~!|q-X!|q%V!|q,U!|q<U!|q@Tp+01!$V&/3u!|q/R!|qU[!|qWV!ywKW!yw9U!yw4W!yw@W!yw;W!yw,T!sA5!yw'S!yw/W!yw<!u--X!u-9V!u-4X!u-@X!u-;X!u-,U!sA5l!uI-!s>/!u-6!{}J]!{}&[!{}BVO2S3v!{}~!{}-\!{}%Z!{},Y!{}<Y!{}@Xp+01!$Z>/3v!{}/V!{}U_!{}WZ!yL9X!yL4[!yL@[!yL;[!yL,X!sA5!yL'W!yL/[!yL:!sa-\!t[@\!t[;\!t[,Y!sA5l!tv-!s>/!t[4!{#Ja!{#&_!{#BZO2S3w!{#~!{#-`!{#%^!{#,]!{#<]!{#@\!wq$!{#0w!{#/Z!{#Uc!{#O!wg'^!xy@_!xy;_!xy,\!sA5!xy'[!xy/_!xy8!s_-`!t;;`!t;,]!sA5l!tV-!s>/!t;2!z4Je!z4&c!z4B^O2S3x!z4~!z4-d!z4%b!z4,a!z4<a!z4@`!wO$!z40x!z4/^!z4Ug!z4Wb!xY;c!xY,`!sA5!xY'_!xY/c!xY6!s]-d!sx,a!sx2d!sx,`!sx/d!sx2!yQJi!yQ&g!yQBbO2S3y!yQ~!yQ-h!yQ%f!yQ,e!yQ<e!yQ@d!w2$!yQ0y!yQ/b!yQUk!yQWf!x>,c!x>2g!x>,c!x>/g!x>4!s[-h!s[,d!s[/h!s[0!xqJm!xq&k!xqBfO2S3z!xq~!xq-l!xq%j!xq,i!xq<i!xq@!vk%!xq0z!xq/f!xqUo!xqWj!wy,f!wy/k!wy0g00hU!$$/Tl!$$/'k!$$/;j!vJ$!v1%!w1$+01IOG!yn0lQ3nQ3kQ3!#\?/lQ2fQ3nQ1_O2S3{Q3kg00iaS3|Q1Dp,1t!t|+i251tn011250003!vh%S3}!{#4m!t78mQ!t+$Q3}!z{K22!z{%20!z{BkO2S3~!z{~!z{,21!z{%o!z{,n!z{<n!z{@m!wE$!z{0~!z{/k!z{T24!z{Wo!wu720!wu-!xu$3|Q3|g00k;S40f0O1!u-$T!uN$!$%v'R!$#;'41Q3Kf0O1!y3%!$|m$!s8%g00lSS42Q2}Q1V!sJ%O2!so-!${Q-!$$D$wO1S43!$#4/!t3$4!t++!{{+!sw&!s:$!s2$Q3XO!#K:,!%#x%2MCO2S45Q1G!s3$g00m0S46f1!t]&!%3vIp+025!$Gy&f2!}b'24!}b;23!{A$!yb$!tU%<O;Q1!%mt0Vf4!v4'!%JH/p+027f1O3S4!%bK%47!%JK7!%Dl+p+026O2!sz'3!$ex1p+028!uI'!u>+5!u>+7!u><6!uq$!ub'!$f,%37!yV&9!$+B$!sv&6!sv+8!sv<7!s{-!sv&4!$Tj,f7!sj+9!sj<8!so-!sj&1!#Rz'2;!$-%&3Kf8!y;$!#p_&f8O!#|C%!sS+<!$,l+Q3Kf9!yk%c!s[/9!#q:,2;O2O7!|N,=!se/mf:!t=%vO2!#=Y,!sS+>!sP-;!sP$3k!tJ-!s9$!sV/?!t'1<!tj%_!s^%3|Q1Df<!xP+!#7Y2O5!y5%g00nIS48g00oLS49f=O2!sc&=!sc=3i263Csd!z#$6i274Cdyn!s4$7i283Cmc!s3$8i293CDL!s3$9i2:3CFC!s3$:i2;3HT!s@%;i2<3Ha!%lN$<i2=3Hs!sg%=i2>3L!sg&>i2?3R!s3&?i2@2HB!s2$@i2A3H!tB&Ai2B3HttpB212Bf0Q40g010WS4:!#4]'41Q3KQ4:!#4G2!s9$Q!#4C&!sG&O2Q!#3i7!sf+T!s3'!#3k1!#3^+Q46!ss,!#3ZM4!{^'Q4:!{_+3!{_<!#3V%+020!#3[<!tW,!#3\46!#3\$!%dY$Q4;!%fB&4<!#3_>5O2S4=!t%+!#3c67!#3c2!uG/6!uG<!#3_%!uk&!#3d28!#3d-!sw/!#4]O!#3e-!sk/!#4RO!#3f,:!}j,!w1&S4>!#35'!y>&!#3k/;Q2fQ4>!#3^0!sO%!w`+:O2S4?!#3b-!#4I/m!t9+@!#3f;=Q4@Q3kQ4>!#3|2Q4@!#3?'2VO5g0121S4AQ1DQ2V!#>o%6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!}I%!}G%2KS4B!}G3B!}G5B!}G0B!}GAB!}G/B!}GCB!}G`B!}Gm!uL+!|u7!|h&B!|hMB!|hsB!|hgB!|hq!vR$S4C!|?-B!|h:C!|h3!yj$!|[@!t+&D!|[?D!|[$!#=Y3Q4D!|[,WO5Q!|V&W!|Vy3eS4E!|V3E!|V5E!|V0E!|VAE!|V/E!|VCE!|V`E!|VmE!|VFE!|VME!|VsE!|VgE!|Vq!vR$S4F!|,-E!|V:F!|V3E!|VD!t+&G!|V?G!|V$F!|V5G!|V,X!|V,X!|Vs!#F\%103010101p,3Hmcp+01Op+0!#V[$_ftfpflfWfSf6f2f1O<i2C2t0!si$C!yy'8Q49p,1tO2S4HQ3}O3g015?S4IQ1DQ3}!s+$!u['3!#Sc$f0O5i2D1z!tb$Df1Q4Hf0O6!sO,2!#T4%4HO5g015]Q49!sj'g016hS4Jp+01L!tI$6Q!#Y},23Q4HQ3kg0189!tk-K!#c&023!w7$H!$S,$4L!sX%9<!sX-M!sX:1_O2S4NQ3Vg01:?S4O!#X;%!sU:I!%R6$2S4PQ3VQ46!sU+!sR8!$UY$PO1S4QO1S4RO1S4SO2S4TQ3V!#YQ+!#yH724!ut%Q!uf44Q!u[$Q!uM44Q!uB$Q!u=:4Q!u,=4Q!tb9!#]~I9!#]~%7!#]~@22O2S4U!#]~~!#]~+8f0p+026!#]~'25!#]~:!s@-!#]~5!#5y%!#]~-4U!#]~,22!#]~T;!#]~U26!y$;7!y$;7!y$A7!y$>7!y$<!sg-8!tG;8!tGA8!tG>8!tG8!zGJ=!zG&;!zGB6O2S4V!zG~!zG-<!zG%:!zG,9!zG<9!zG@!#[c$!zG0V!zG/6!zGU?!zGW:!xe;;!xeA;!xe>;!xe:!se-<!t+A<!t+><!t+6!yiJA!yi&?!yiB:O2S4W!yi~!yi-@!yi%>!yi,=!yi<=!yi@<!wB$!yi0W!yi/:!yiUC!yiW>!xJA?!xJ>?!xJ8!sc-@!sc>@!sc4!y,JE!y,&C!y,B>O2S4X!y,~!y,-D!y,%B!y,,A!y,<A!y,@@!vw$!y,0X!y,/>!y,UG!y,WB!x%>C!x%4p,3HspQ!#PJ%a!vR$O2S4YQ1T!s3$Q2nO2S4ZO2S4[p,3HS8!#gq&1;]S4\p,1S!#Dw%]Q1H!%rC$tt!sy&41Q!$zs,4^!t8'f!s=+!#Q]'!sL'!#Q^:!sF'!#Q_$!sc&3XO2S4_O2S4`O2S4aO2g01<=!x0'!#Hw$\!t<,2}O2S4b!tx$g01=Q!sP'!t<+1Q1J!#sp$c!vc,2S4d!uF$!s7&Q1IQ3WO1S4eO2S4f!tE$>g!tE0!ts+2fQ42Q1!su/!yV-3g01@=!tU-!vW%4Q!$u%+Q1T!s4+!#GN+12Q!$w:,2S4gO2S4h!uk-!sY'!we%i!uk$S4j!#U,%hQ4j!}qJP!}q&N!}qBIO2S4k!}q~!}q-O!}q%M!}q,L!}q<L!}q@!su$J!}q0k!}q/I!}qUR!}qN!wO$g01AS!xs32VQ4H!xm%4HQ2XO2O2S4l!xP,!#O&%!xG&m!xG&lQ4m!xGJ!$`i%2!$`iA2NO2S4n!xG~!xG-!$`i$2!$`i+2!$`i;2!$`i?2P!y>$!xG0n!xG/!$`iT2!$`iN!wO$g01Bgp!#3k/HQ4!&=h$Q4K!&$Q,:O1S4oO2S4pO!&df$D;S4q!#UU+U!#\N$!%~@3!%,R$!$%X+rQ!#Ux$np+01Dg01EKS4sQ1cQ2mO2S4tQ1GQ1H!us$S4u!tb&2!yU$!s?$2n!$#B,000S4v!sK&!sY%wg01F3S4xg01FOS4y!t&%f1O3pB0000i2E2Ha!v%$ES4zQ4wQ4x!t6'!t'/!sF${g01G3S4|!#9B,}Q2e!sW'!s7$~!vY']!tj250Q1qi2F6__sat9pB212Fi2G7!s6$1!#ZR$Gi2H!s7&1!s7$HS51Q4xp-0!#:j$GdS52g01HDS53O1g01I0S54Q!s3'PS55Q1Df1O2S56g01InS57Q1D!sE$JLS58g01K0S59!s;'K[S5:g01L:S5;Q5;g01LZS5<g01M:S5=Q!sQ&Q5:Q!sG$Q!sB%^S5>!sB:NBS5?!u#%NmS5@Q1DQ1HO2S5Ag01OPS5Bg01P7S5C!sA$3O2S5DO4g01PZS5EO7S5Fg01Q:S5G!t27f3O6S5HO7S5IQ3;Q5;O1Q5FO8g01Q^!sX,<O2S5Jg01R@f0f2Q4AQ1tg01S2S5KO2S5L!|G$!s9$Rf0f2O2Q5KO3dg01T>!u,%f1O3O4S5Mi2I4__ff!w_$Ii2J8__varmap!s8$Ji2K5__wi!#}{$Ki2L4__x1!yu$Li2M4__p!s4%MS5N!xA%!|z$U!wu%O!yQ%!s3%P!z:-!$#B$MS5Qf0!#?}$!z@$4rO2S5R!#A1$5Sp,1Sp+01gO3i2N7__arith!tZ$Ni2O;liafast_de!t~%OQ!yq-Q52!yZ$Q!yb&Q56Q!yN&Q58!wI7Q!y09Q5HQ!y-9Q!y%'T]S5T!tB$DQ!y2%4rO2O3S5UQ!y/$U@S5V!sG$!yP%cO2S5WQ10Q2lO1O3S5XO4Q!y=%YO7S5Z!xr,!tI>Q!t-$Q!t%&WQ1<O3S5[!sq&O8Q5JQ5M!xL%!x@%!x7%!x/%!x#%!w|+f1!wP%f0!u4$!&6%&5\!s=&1!we&]Q1e!#3O/!x;&f0Q2e!wy-!wn%!w_%O:Q1FQ!&6i$5Rg01UcS5^Q4!$1_$!s>$g01VhS5_!s;$p,1S!#<m%r!|v&`O2!sQ'!si%WmS5a!si0Q2fQ!s9&!#7S+4!$;,&2S5b!s~&!ss%O2Q!#83-V!&;3$!#7i%op+01j!ygz!xA@!y8$2aO2S5c!xL$D!x>&Q!~}%d!y1JA!z9%Y5S5e!s7$e!z`02]!z`%f!zR'dO2S5gO3S5h!yWY!wH$af0O2!~O%i!#:Y&RQ1Rf1!t@$S5j!t8&k!yZ:4Z!#@:%3HspO3S5l!y_/!~@~!~@=!vS$BQ!}Z+O7S5m!wLJ!~u%hQ5cO3!sk$!}T_f0!}L+n!{V'k!yB$!}J=4Y!vn2o!}O;2f!&Cu%2S5pQ!}U2Q!}P&Q2_!}O%2a!}O&q!}O/pQ!}J35b!sY%!sN%!#Pm%~p+02Y!#No%=!#Ch%YQ1jQ15Q1IQ2`O1S5r!'&t$5sO2g01[6S5tp+02R!#EJ$!#H5G\!#H5%Z!#H5AUO2S5!$x,~!$x,+2[!#H5$Y!#H5+X!#H5;X!#H5?Wp+02V!#H5-5!$x,-2U!#H5T^!#H5Jp+02O!x8&[!#H1%!x;-\!x;,1kO1S5v!x;&wO2Q5tQ3LO1S5x!vu&!s_92wO1S5!'0j%5z!s_$!#zx$1!s^@4QO1S5{!s^&|!t?%!vf+1S5}!se=4c!s]&~!tv&TO1S60!sW>S!sW%61!sW&aO1S62!uOARO1S63!s_&4!s_&gO1S65!s_>!ti&66!sW%2^O1S67!sW>_!sW&8!uy&R!s%$e!y_,S69Q3aO2S6:O1S6;!u+AQO1S6<!sz&=O2Q!vg?!#<o$2i!w8$6>!s\&?!u1&fQ3aQ42!{^-!zg$S6@O1S6A!tVAjO1S6B!sx&C!uR&_O1S6DO3!y'<3O1S6E!s\&FO2Q5x!&Lc&!s$1!sh0]Q5s!z7%!|y$!#4$L`!#4$%^!#4$AYO2S6G!#4$~!#4$+_!#4$$]!#4$+\!#4$;\!#4$?[p+02Z!#4$-6G!#4$-Y!#4$Tb!#4$K!sH$f0!wn0^Q!#3`$!#3X5_Q!#3BB_Q!#3+$}!sA8~O2Q!~`7_Q!~R$!~J7_Q!~4$!~+7_Q!}v$!}n7_Q!}`$!}=7_Q!}#<_Q!|d$!|C7_Q!|,$!{}4_Q!{gB!sm1`!v_D`!v_=`!v_=`!v_=`!v_=`!v_=`!v_=`!v_=`!v_=`!v_:`!v_?!sP0a!#3F-Z!#3FMd!#3F%b!#3FA]O2S6!%tK~!%tK+2c!#3F$a!#3F+`!#3F;`!#3F?_p+02^!#3F/H!#3F-]!#3FTf!#3F_b!{JDc!{J=c!{J=c!{J=c!{J=c!{J=c!{J=c!{J=c!{J=c!{J:c!{JA!sk1d!v;=d!v;=d!v;=d!v;=d!v;=d!v;=d!v;=d!v;=d!v;:d!v;=!sN0e!~]/^!~]Nh!~]&f!~]BaO2S6!%yw~!%yw+2g!~]%e!~],d!~]<d!~]@!u1$b!~]0!%yw-2a!~]Uj!~]`f!z~=g!z~=g!z~=g!z~=g!z~=g!z~=g!z~=g!z~=g!z~:g!z~?!si1h!uv=h!uv=h!uv=h!uv=h!uv=h!uv=h!uv=h!uv:h!uv;!sL0i!}t/b!}tNl!}t&j!}tBeO2S6J!}t~!}t-k!}t%i!}t,h!}t<h!}t@gp+02f!}t0J!}t/e!}tUn!}t`j!za=k!za=k!za=k!za=k!za=k!za=k!za=k!za:k!za=!sg1l!uY=l!uY=l!uY=l!uY=l!uY=l!uY=l!uY:l!uY9!sJ0m!}:/f!}:M30!}:&n!}:BiO2S6K!}:~!}:-o!}:%m!}:,l!}:<l!}:@kp+02j!}:0K!}:/i!}:T32!}:`n!zD=o!zD=o!zD=o!zD=o!zD=o!zD=o!zD:o!zD;!se030!u<<30!u<<30!u<<30!u<<30!u<<30!u<930!u<7!sH01!|X/j!|XN4!|X%32!|XBmO2S6L!|X~!|X,33!|X$31!|X+30!|X;!s@-!|X7o!z|$!|X0L!|X/m!|XU6!|X_32!z#=3!z#=3!z#=3!z#=3!z#=3!z#:3!z#9!sc14!tw=4!tw=4!tw=4!tw=4!tw:4!tw5!sF05!{v/n!{vN8!{v&6!{vA31O2S6M!{v~!{v-7!{v%5!{v,4!{v<4!{v?33p+032!{v0M!{v-31!{vU:!{v`6!yb=7!yb=7!yb=7!yb=7!yb:7!yb7!sa18!tZ=8!tZ=8!tZ=8!tZ:8!tZ3!sD09!{<-32!{<N<!{<&:!{<B5O2S6N!{<~!{<-;!{<%9!{<,8!{<<8!{<@7p+036!{<0N!{</5!{<U>!{<`:!yE=;!yE=;!yE=;!yE:;!yE5!s_1<!t==<!t==<!t=:<!t=1!sB0=!zZ/6!zZN@!zZ&>!zZB9O2S6O!zZ~!zZ-?!zZ%=!zZ,<!zZ<<!zZ@;p+03:!zZ0O!zZ/9!zZUB!zZ`>!y$=?!y$=?!y$:?!y$3!s]1@!sx=@!sx:@!sx/!s@0A!yx/:!yxN!&fG%3B!yxB=O2S6P!yx~!yx-!&fJ$3!&fJ+3!&fJ;3@!yx@?p+03>!yx0P!yx/=!yxUF!yx`B!xc=C!xc:C!xc1!s[1D!s[:D!s[,!s>0E!y>/>!y>N!&fW%3!&fWA3AO2S6Q!y>~!y>-!&fW$3!&fW+3!&fW;3!&fW?3C!wb$!y>0Q!y>/!&fWT3J!y>`F!xF:G!xF:H!xF/AO1!$iL$cfg03@]!w1%3me!'=;%pp!&ge,!w0$Q2a!&%p$4[Q1!'Xl'!'m]&!#p{$RQ2aO3S6S!sH$\!sw%Q!s=+TQ!$AG+hQ6RO2!$kX&p!'[W&6U!sG'q!sG0!t`+!sL%VO2S6WO2S6XO2S6Y!z`J!&Y_%3!&Y_A3FO2S6Z!z`~!z`-!&Y_$3!&Y_+3!&Y_;3!&Y_?3H!xl$!z`0Z!z`/!&Y_T3!&Y_N4[Q6YQ1FQ6SQ6X!wXJ!&RS%3!&RSA3JO2S6[!wX~!wX-!&RS$3!&RS+3!&RS;3!&RS?3Lp+03!&RS/6[!wX/!&RST3!&RSN!wO&FQ6TQ6W!wXJ!$j\%3!$j\A3NO2S6\!wX~!wX-!$j\$3!$j\+3!$j\;3!$j\?3Pp+03!$j\/6\!wX/!$j\T3!$j\N!wO&FQ6UQ6V!wXJ!&G-%3!&G-A3RO2S6]!wX~!wX-!&G-$3!&G-+3!&G-;3!&G-?3Tp+03!&G-/6]!wX/!&G-T3!&G-N!wO$g01\:!u3'!${{&2iO1S6!'iL,2S6_!sB$!u^'6BO2S6`O2g01]M!wi&!%NQ0!%aW%!%PK&p+03Df1g01^cS6aQ!%az,3YO2!$[3+1Hf2O2S6bQ1Gf2f0!u4+Df0Q1_p+03@O6O2i2P2Hq!s@$Pi2Q1!s1%!|+-!%HF$1_!t%/!uI0cQ1G!s7+!t7/!$[V$Q!$`+~!$`+56^O2S6d!$`+/S6e!$\3G!sg%!w[$f!sa+gO7!$\>+!te:F!t,Cg01cES6h!$`_&_O2!t/+i!$\_DS6j!wF,6^f0O2S6k!$\d$!t~%l!#I-$5PQ1Gf1!%Jq$6mO!$\f/S6nf!#kv+f!wo$!$`M,!y_+W!y~%>O6O!|%%!u5$lS6o!za&!xl+!}Z,!s<-3O3p+03C!yZ,!xw%6jQ!tO13!tO1O2!yw-!s~'!$Y[-S6pO2Q1GQ6p!%jt%g03Ao!#4l%V!s5$BQS6q!zP$!s;'Q1T!s0$!~e$!#5C+VO2O3!s5,WO2Q1tQ!sb/X!sb+X!sb&!#6lGc!#6l%a!#6l7f3!#6^~!#6^+b!#6^$`!#6^+_!#6^;_!w&0r!#6a4^p+03]!#6a,f3!#6`-\!#6`Te!#6`K1!wW,YO2g01fCS6sg01fdS6tg01glS6u!$m>$3_g01i2S6v!wG$g01j6S6w!{#%_?S6xQ1Dp,1SQ!s0$Q3L!s/&2^!s/&!%49'!s5%1H!s/%!vy$!s:'!sd'!#7m+!sR1+03Z!s:2!s/H6:!sSH52Q1D!|u%!s$3S6y!s=7g01jSS6z!s0$kZS6{!yT,!xL$!yY,!xV$6g01lhS6|O4S6}O3S6~g0226g023>S70g01ofS71!'-#0!s%_kO1S72O1S73O1S74O1S75O1S76O1S77O1S78O1S79O1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BO1S7CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7Jg020nQ!uF;!sK%KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO1S7R!|G-2S7SQ3`Q3Og024FQ3VQ7RO2S7TO4S7UQ6xQ!z{$mlS7VQ23g03C5g028PS7WQ1dQ7WQ4oQ70!te,!t3%XO1S7YO1S7Zg026@S7[g029XS7\Q1!+t='7]!tT'^O2S7_Q7ZO4S7`!tF%Q7VQ5Kg03CgS7aQ7[Q1HO1Q7_O4S7bQ52Q6!~j%7cO3S7d!#>B&!#36&!&Qv-S7e!sB$fQ54!'ul$7fQ7fQ1!#\2$?Q7fO1S7gg02<oS7h!}_&a!$bH%!%#C&!$bL-!%1r'!vi$S7i!u@%jQ3`O2S7!yB$lQ3OO4g02=oQ7ff0O2S7m!#WV%Dg02>QS7nf0O1f1O3O2i2R2bspB012R!#@,&g02?N!#3>&Q3a!&ZE-3]O!t`-7kQ7ep+025!#:h:8!#<91!#A0u!#?ICQ!#?D+\!#?D'O7S7o!#@M'7o!#?OB!se$!#EU,\!#7~$!#??,!&5:2Lf0Q6rf6!ux;!u{5g01bIS7p!sA$5Q1Df!xN$qf!s@$gS7r!#57$4S7s!vL,!$wpE!%'m%g02;HS7t!s4$!%1i$2!yc+uQ5WO3S7vO3!vL&!yl%wO3g02@WS7x!su2Q7wO3S7yQ7vO3S7z!$~0'!vf?i2S4__x!z%%S!u~&!z[$!{\%f0Q42f!#~,$S7{O2!tU$!sB+!tb%|Q7{O2S7}O3!w1%!s+$S!z7-!#^5$S7~!wB0!%lT$7eO2O=Q!#C;$!}i-2f5O6Q1!}\$!}_+7gQ!}R+`Q!|m&Q!|a,Q!|\%Q!#911_!#910^!%Lv/8O3!|z&RO2e!t@A!~l$g02;kS80Q!#=V$bQ6wQ1D!#<D%!#=L~!#=L%[Q!#<-8Q6zO3!uqCO6Q6|O4S81Q7S!x>&O1!vf;80Q81Q7TO2!vC1!#@X+Q6}Q7UO4eS82Q6sQ6tQ6~Q7`Q7c!#76%2fp+03ZQ7]O2S83!uD$Gg02AaS84Q1df0O2S8!#R/$!#NR'!sa%!sT'!#DS$[!#NpP!}@F!#NK&7!%-G$86Q6h!%/S-!#41CG!{n%!uQ%7f0O2!#3s&p+03\O1!{W0!ue$Q83O2S88g02BiS89!s9%Q1qQ4x!uF4!#3j%!uKJA!u5$g!u5B!%D/&dO2f!%AW$Ni2T7!%:h%!s7$T!#Rr~!#Rr7A!w@0S8:!#9=MMO2S8;!sa+<O7S8=!#RjC!%<=?2D7S8>!t8$XO2Q5BQ86!vu+!tg?!yY&!%1]+!#:hJGQ!,:[%8?!#:r%!uM$@O2S8!+z9%g02DZS8BQ2nO1!%;U$!z7%C!#P}$8C!%1Q%!#;=0!zH$!}9$O2S8D!zP/O4S8EO6Q84Q4o!zW&FQ89!s4%!zRn!%?w$o!#>-'!zZB4o!zZ,!zO%S8G!zR_!x~aQ!xy&!%@r'0Q2kO1O3S8H!y4V8H!y4LS8!#5^$!,$'&8B!#EN+!tQ$2S8JO1Q!xq-8J!xq3S8KQ!xf5LO6!sX$!#4B$FO2S8M!y<&e!s?$0Q6}Q7_O2S8N!s4'ZO2!#8M5`O4eS8O!#8M,!#Hl'!#7o1Q1HQ85!#8478?!#8'N8!#3jUW!#8+0!%@QJ6h!xM,!~+HGQ1cf0O!%SW&8C!}H8f2O2S8P!w]/Q88Q!}F%FQ!wf'1HQ8M!wY1!#Lv$O2S8QQ8N!wV6bO4eg02E7!wU%O2S8RO6O6O6g02EXS8S!sU/!#N&%UQ7dO3O4S8TeQ8Tg02F_S8U!si$!t,'`Q8!{\$V!s['b!s/'!#Nq'U!#NV+O3S8WO3S8Xf0O4Q!tD+`Q81Q8XO4S8YeQ8Yg02GmS8Z!#}\/cQ5wO2S8[!#}w%F!sD3zO2S8\!$vl-S8]!sN6|O2S8^Q5}O3S8_!sG6!v>$`Q60O3S8a!sG56!w1$bQ62O3S8c!sG64O2S8dQ65O3S8e!sG66O2S8fQ67O3S8g!sG68O2S8hQ6;O3S8i!sG6=O2S8j!u<&k!sG6?O2S8lQ7lO3S8m!sG6CO2S8nQ6DO3S8o!sG6!~a$p!w5$S8q!vG6sO2S8r!$&7%\!w8%sQ4xO2S8tO2S8uO2S8vO2S8!x%$!s?$yO2S8!wr${O2S8!wT$}O2S8~O2ftQ8ZQ8]Q8~fp!s1$_Q8}fl!s1$aQ8|fh!s1$cQ8{fd!s1$eQ8zf`!s1$gQ8yf\!s1$iQ8xfX!s1$kQ8wfT!s1$mQ8vQ4IQ1=Q6AQ1=!uF%f0!vC$i2U1b!}k$Ug02HHS9!%Fd$=Q5tQ5tQ6@Q7k!#Ki%1=!}v%Q5tO2S91!#PD>Q!#OsJ7zQ!#O&5t!sA$u!#9b/13!w2$92!|a$93!#OP$94!#E}G!#O@57}!#OC0!#W`$!#O3$95!#O'0Q!#Nr1!sh%!v;$O3eO8Q8lfPO6!w6$oQ8ufL!s1$qQ8tfK!s1$sQ4xfJQ1qO4!s$;!z&,8[Q5tQ!#Mq'c!#Mq~!#Mq6\!#MqN`!#Mq0_!#Mq&96Q71Q7KO1S97O2O1S98!#4q-8\!u[&!sO&OO1S99O!$N#%!sL+^!sL-R!sm%:!sG0`!sG-0Q7JQ7[Q3SO1O2S9;!su4b!sT7`O1S9<O2S9=!sW4d!sW7f!t,%>!sT4f!uJ1LO1S9?!sL4h!sL0!#cK5YO1S9@O1S9AO1S9BO1S9CO1S9DO1S9EO1S9F!s|4jQ!v82l!u11SQ!uZ%G!s`4n!sO-[!%CG$9H!sL4pQ!x/2r!s]-Z!sU&4x!#m0$!s$7S9IeQ9Ieg02HeQ96!{B&xg02ImS9J!#K:$JMS9KO2S9Lg02KUS9MQ1DQ9KQ5vQ97O4Q6xQ9LQ!s=,yQ99!s=6{Q7R!s=54cQ9;!s=6SQ9=!s=563Q9>!s=51cQ9?!s=6_Q9F!sk6<!tX86>Q9G!s=6BQ9H!s=6E!us9rQ7ZO4Q52Q9LO!#m}7!s$%S9NO3S9OeS9PQ9OQ8ZQ1FQ2eQ1Gp,!'z>;!s%~!s%C[O1!s$~1S9QO1S9RO2S9S!#zj%!#zm&3LO2S9TQ1GQ3LQ!sJ%UO2S9V!sM02^O2S9WQ1GQ2^!sM&XO2S9Y!sM0!&%w,9ZQ1G!&%w/1LO1S9[O2S9\O2S9]!sa01HO2S9^!#WQ&MO2S9_O2S9!,@Y$!&VV/!sD%aO2S9b!sk1SO2S9!$'~$S!sM&dO2S9!#C%$FQ!$+B0!$#s$9fO2S9!#C&$FQ!tQ+!tx%hO2S9i!t3/p!#kK$S9jQ1G!s3$!t7&kO2S9l!sm3!z'%9Q!wO%mO2S9nO2S9o!sL$!s+:!uG+6:O2S9pQ1GQ6:Q!se%qO2S9r!sS$`!t<4!uG$sO2S9t!uG4!w|$uO2S9v!s^4!wX$wO2S9x!#Cf$9yO2S9zO2S9{O2S9|O2S9}O2S9~O2S:0O2S:1O2S:2O2S:3O2S:4O2S:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2Q8ZQ2eQ9S!#B2%5NQ5Qf0Q!%q0'34O3S:<!#?k/!%eWa!%o?J!#\R,!vL$:=!#OlI!s+$!%df&5\!#nP$9R!#Om0!s+$!%np/!ua%>!ua/O4Q8ZQ9VQ:;!s/$TQ9U!uu+!s%%Q!#Ca%DQ6xQ53g01__S:?g01`KS:@!$#;$a4S:AQ1DQ3UO2S:BQ!s?$Q!s:&!'Ws$O2S:C!s9'NO2S:DO3S:EO3g01a]S:FO2!w5'O3!#Fn+pQ1DQ!#p5-!xm$Gf2Q!#p0+:Hf1!s5/I!$5o|4!u?$JQ5BQ7u!#GI'!%{785O6S:K!#Ub-!t\n!%pH$!#r7$!{d$L!t\B6O6S:M!t\]F!t#;7O6S:N!#XAM5B!#KY,uO3S:O!{a+O8!{eHSi2V4__x3!s4$V!{y%i2W4__p!#[E$Wi2X4__p!sH%X!{76!#5O$41f1O2f!$ZP&TQ2af3O2!,tX$FQ6b!,gq$!#:8$ff3f4O2S:P!||-!s+/!#LH'!s+$V!}<%!s+$W!s+$Xf0Q5SQ4ZQ4!&@`$!&>='!}\&1Np!'lg%34O9!#4F7!uA7!}U&Q:?!}21VO2S:Q!s:%g02:6S:R!s1&_S:SQ1DQ2}O2Q:BO3Q:EO3O3Q!}@@!|y%!}E-!v,$Tf4!}6,O4!}5Z:M!{qY!yb$7u!#R=%!%xK%}O2!|,'!tq$UO3S:V!%tQ%!~%%!s>$W!|E+!~r\!$'++:XQ5BQ:U!sz':NO7O7!}&]!}#98O6S:Y!thA:L!%ww/S:Z!tTs9O6S:[Q5Y!~XK:OQ6hQ!#;,,!~JK!~B%i2Y4__x4!s4$Y!#;K%!~H$!~@%i2Z4__p!sF%Z!|6<1Ff4!~H'ff!&IZ%!#9K$\!&IV7!~l'O!$+2$f7Q1Tf3!&18$:]!s:%9!su&2!&,/+S:^!#ez$:P!#=30!#35BY!#3;4!s+$Zf0Q2eQ4YQ4_Q4^!&I:'!#3MD;!#>25YQ::!s/$WQ9X!#A%b!&'7NQ5f!#@vW!&&J&5j!#@w6Q!&%{p!&%2Jf!{82!uGOnQ1GQ5j!#C@9Q!&$T1!w|%]Q:9!s/$ZQ9\!u[c!#A:\c!#tE$!&1-0!vQ,F!&/}U4c!&/}&Q!&;N6f0Q4f!#OH'p+01LO3!x`o!&/]_!v4%e!$8~,!#IzU[!se,!&/_X!tO$2!#J,%[!#J,94d!vd?!y}&`Q:8!s/$^Q9_g02M!t|$1Tg02Mm!s1+NbO3Q1HO4S:_Q4Ag02OGg02OmO2S:`O4S:a!sk$bQ:7Q8ZQ45Q9a!#NG1!''D+!#T{&!$N>%3Hmc!xP:!#A0@g02L5!s-&^Q1DQ7\Q17O1O2Q:QO3!#AU&!#Kj1OO2S:b!s:'R!s+$!#AT$vO2S:cQ:CO3!s?'cQ:D!#[H+Q!#L$E7qf4Q:TO4!#As':G!#AiQ!#<H?U!#l[+!#A;%W!#A3%2PO2S:dO3Q:XO3O!#z;2!~ym!#M&$!#KL,!#CP[:LQ!#C/&!#B|+:M!#A~]:N!}>G:d!}u58<!#@5R!#@,5!#?k5]Q1Df2!&_e'!#KE$!$Lf'3!#Kb+2!#K^+ff2Q!#@2'f5!#?v,Gf!s6+Gf3Q1M!#?UZf0Q45Q4`!#_2,!&cU'!#?G'2!'_w$K!#?M$!}`%9!#3L5eQ:6!s/$cQ9d!#:K~!#:K9!#H[$!#:C:!#@7E!&D=&:XO3S:e!#7DX!#Dx-!#;$&!#aw%Rf1!#JZ-f!#7Y91Tp,1KQ3XO2p,1Kp,2HK!#;C~!#;CV3X!#;CS:eQ6hQ!$;`'!#;;Y!$lA$Q1GQ:f!{_1!va1!w/'p,1K!vf<!zw&gQ:5Q8ZQ6cQ9f!vzy6e!#Ajb6k!#Ac>6!&$'+f;!yC~!yC/!$lR/6i!x?U6lO2Q6m!uG9_!uG<!w|&iQ:4!#@C&hQ:_Q:`!s@&lQ:3!s/$jQ9k!uuy8:!x>c8?!x>?!#ll$_!{H%+03_!#m0$!xG~!xG-8<!#;X1!xGS8@O2Q1N!uP:!#oN%_!uP=!x6&oQ:2!xP'n!xP'S:g!sC'1Q!s2,0!s2,9~!s2-}!s2'rQ9|!s/$pQ9q!#lb~!#lb-!#9N-!s+%[Q:XO3Q7yO3S:!&VUW!&\m$!&VD$69!#W{$3`O2O2S:i!#Pi7!#ls0!urcI!#8=Ih!#LZ,m!#LZX5OQ1GQ:i!sg$!uO7<!yL6`Q9{Q!#KQ%tQ9z!yX's!#3&/vQ9y!s@'u!s@0xQ4x!s@'w!s@+!$37>!s$1Q!#vb,g02PSS:j!$3G%d!$3G~!$3G6]!$3GNa!$3G0`!$3G&:kQ7IO2S:l!#<g%lQ9R!#Ed%!u`+Q:jQ:kQ7KO2S:!&qu%:m!sO>LO2S:n!sO&n!sO>MO2S:o!sO&o!#S>$!sO8NO2S:!${2%:pQ1M!sO;OO2S:q!sO&q!sO>PO2S:r!sO&r!sO>QO2S:s!sO&s!%$7$!sO8XO2S:t!sO&t!uC>YO2S:u!sO&u!tI=9@O2S:v!sO&v!|y%!sO8AO2S:w!sO&w!sO>BO2S:x!sO&x!sO>CO2S:y!sO&y!sO>DO2S:z!sO&z!sO>EO2S:{!sO&{!sO=3MQ9EO1S:|O2S:}!sW&}!vE=3MQ:|O1S:~O2S;!$L|%;0!wp=3MQ:~O1S;1O2S;2!sW&2!zf=3MQ;1O1S;3O2S;4!sW&4!$l{&!$76>!s$1S;5eQ;5eg02QWQ:kQ6xQ9Jg02R`S;6Q1DO2S;7Q9MQ!s4$Q7IQ9RO4S;8Q6xQ!s@0K!s@&9!s@4L!s@&:!s@4MQ9[O4S;;!s@4NQ1MO4S;<!s@4O!s@&=!s@4P!s@&>!s@4QQ1_O4S;?!s@4X!tP&@!s@4Y!st&A!s@39@Q9mO4S;B!s@4A!s@&C!s@4B!s@&D!s@4C!s@&E!s@4D!s@&F!s@4E!s@&G!s@3:|!u+&H!s@4~!uz&I!s@3;1!wf&J!s@43Q1\O4S;KQ52Q;7O1S;L!#816!s$7S;MO2S;NeS;OQ;NQ8ZQ!#Qj+H!#8^2c!#8^0bQ3Nf0O8S;P!{C&P!'vd&;QpB!,>I$F!swQ!$+Y$!s|%R!s|&R!s|+!#W]$4S;T!t#TO!sz%U!sz&U!#PF%S;V!sz'W!szTU!sz%X!sz&XQ1IQ1ZO1S;Y!t&%Z!t&'[!t&TV!t&%\!t&&\!uz+]!sz'^!szTh!sz%_!sz&_!#5C%!sw'`!swTi!sw%!-w{%;!-w{&S;b!sz'c!$7F$;dO2S;eO2S;fO2S;gO2S;hO2!#e}$S?S;i!t5$f0O2Q;QepB0124Q8ZQ;TQ;h!{N$i!tR$!sH%S!sH/WQ;g!so%TW!tq$!sJ%V!sJ/[Q;f!sJ%U^!u8$!sJ%Z!sJ/^Q;e!t8,b!sH%]!sH/`Q;d!sl%W6!%8`%!v==f0O8!sb-c!$TA%;ig02XR!#R$%!t2$b!t2'!#E&2!wW2g02YeS;!#Dk&f!#Dk~!#Dk6_!#DkN!v,3!#Dk&;k!#3=$3S;!#Dm%;l!%%E+!#3:5;jQ;k!~x-3S;!#D}%;m!s_GO!sZ%!#E0%;n!~X&!sZ@U!sZ%!#E;%;oQ!~0%!sZ@V!sZ%!#EF%;p!tjGh!sZ%!#EQ%;q!}H0!sZ:i!sZ%!#E\%;r!t61!#?=2S;seQ;seg02Z!yO'e!yO~!yO8^!yOOb!yO1a!yO&Q!#;>13NQ1\!s=6!+o`%!sB8OQ3X!s=6UQ;Y!s=6V!sk9hQ1_!s=6i!sT%!#<j32S;teS;uQ;tQ8Zg02\3S;v!$h9%dQ;kQ9Mg02];S;wQ1tg02^AQ!%:T$!$Oa%1Q!,G`';xO3S;yQ23O4S;zO4S;{Q1FQ!sw3Q!sr$Q;yQ5KO4S;!}/$}!y3$Q8Z!yf&7kO2S;~Q!'$f$7jQ;xO!'%\$S<0!#vk5!$8o2!#u{,1cO2S<1Q:b!$8T%!#uj;s!#lWv!%Pv$!$B,'S<2!$3z:4O6S<3O7S<4!#uZZFQ!$Bq0!#[6D!$d9'S<5!#sRO!#sF%S<6!#sI0!~p$6^f1O2S<7f2O2S<8Q1FQ5P!/4Q$!xN$!$ds$2Q42f3!$ds-!#rz3!#Y6&!#B=$!#rh%S<9!$?Q$!#gp,p,1Sf=p+036O6!#Y`-S<:!$?D1!ty'!yM:<1!$>p+!yB2S<;!yE+!$HW[:K!w_A7uQ5BQ!%V]+<<O7S<=!#yUZMQ:ZO7S<>!#z>]YO7S<?!ynJTQ1DQ9!%<&&;xO2S<@!'5U1S<A!#zZW!$;[/!$Fu7f3Q1Tf!%^w%<!s'$CQ1Ff5Q:]O2S<!sJ$7Q:^O2S<E!#3g%2ff3Q42f4!zJ$S<FO2S<G!#3{-H!#zRK!$G82!$:u$6_!$:i$!zm4!%R~$6O9S<I!#aW1!#<L'2fQ80Q;kQ7SO2S<J!$n-$<K!|]%2fQ<J!tz,O2S<Leg02_GS<MQ;kQ;yO2e!%TD$g02`LS<N!#7'&zO3g02`iS<O!#7L,g02amS<P!sL-S<QO4Q!sv%<QO2!%Tp,101eQ;{eQ8ZQ;}!#bo%1FQ;~Q<0O!#V}$TQ3`!xy&RQ1!'Kh$3DYS<!$zw&d!%?8'5KO3S<TO2!#fz/!}fBQO3S<U!}i-!sP<!$/y$hO2O3S<V!sE'b!$/\%!~N2!#8l,!~M\<2Q<<!$+L\KQ!$F\^F!$FA1!tq:5Q<A!$F3T!}H&!}61Q<7Q<B!xe$f4Q!$Dr%Q6b!}$$!{90<G!{-&WO2Q<H!$+EM!'@g,!|_=7!|\/Q8ZQ<RQ<T!%6Wf7wQ5BQ<@!$'B'!vO9Q<R!%6G0g03EY!{V,kQ3OQ!#:;=!#9bO!#8nD!#8OD!#80Q4!%M>$<X!#8$/!#7}dS<Y!v+7CQ<DQ!#7X'<W!%eG%e!yNO!#7A-S<ZQ!#6q0!y2%g03Fhg03GSS<[!#I&'3O!#@J%!$'0$!#E+%\g03GmS<]!#H8%<[g03HRS<^Q1Tg03I2!#Ik+!s_&!%%M%!$0$'<_Q3OQ1c!s?'!s~$`O<!zaa!$2}%W!zaD\!za'O4!zc%Q1=!}\&7kg02lZS<aQ1<f0O2S<bO2S<cQ1GQ<bQ2fQ7kQ<^!,mA$<dO2S<eO2!'DJ$Uf1g03ITS<f!su+Q!sp%!ul$gO2S<h!sp$gQ<eO2S<iO2S<jQ1FQ!s?+!t1%!v2%k!#:y$lg03J;S<mQ<hQ<i!sR4Df0!y]$4Q1cO1S<nO2S<oO2g03JdS<p!s]$hQ4Ap-0Q<hO2Q1]!s1%Q<hO3eO3Q<]!z5'G!sv0G!s=%g03KJQ1Gf!%ty$1i2[1y!sJ$[!sP%S<q!uL$g!xB&<gO2Q<eQ<og03Kh!{:,!s%+2f!t70!s18!sJ$Q1D!s{%g03LN!t^+M!%Ej$!t^$4O2i2\1m!s]$\i2]1n!s1$]Q7k!%0f+7k!up$!s1%!%,h$Q<dQ<ng03MU!{5&!}0&^Q<^!tc:;6!uZ'^!+l:$!s>&!{9%<`O<OBS<rO<O6f0O4Q<lQ4}Q50Q4tQ4vQ4zQ4{Q!'jB$4oO2S<sQ!'j7'4!#X1%1HQ4p!~D1S<t!'iR%!'iz$4o!'iz+!tP$ES<u!'it/!sh0!sF$vQ4|!'wQ1<w!sT&!'xQ,!'iw+i!tR3x!u0&!~'-y!u5,!s<+!u:&7!sf4z!u:0!$<6&!u?4{!u?0!sm0!sF$|!tU'!}8$}!tP-d!tK+!#5}2S<~!tK1d!tF4=0!tF0!'V`1ES=1!v_$!'}w/=!#OF&!+#c+!#>-&}!s1+4b!tZ2=3!$]d9!$fw:iO2!s7&<U!#C?/!sU9j!sU,V!#CnC!$LH/!s+-:Tf5!$LB+!s20!$qd,f!sg2!s>%f3!$g|/5O2!sf/!st1O4!#W+v!%;27!$gh%1Q1!%L=$=4Q!%;/$!%;+$=5!#W`/!#QkC6h!t/&=5Q5W!$NN'!$NPx!#YM$=4!tkH=4!#SX/!$P2yWQ!$tc+9!%Su+!$sD0!#ZnSY!$R0~!$l;,[!#JED!yxAD!yDU!tL'!#Dd&!$QCVi2^4__x5!s4$^!s+$!#D|0=6!#3d;!#@#$!%Bo&<F!%Bh&=7!$L8$Gf1Q2fQ=7!&$L%!#L/'6^!$vA$Tf5Q6B!s?-44!~<$7!#LY,f3O2!/]_$!sH%1f6O2!/WN$F!sh$!/l{$Gf6Q2ff5!'sB$2!#FT9!#F`B!$RO$^!#Fl5=8f0Q4aQ5SQ4g!#j/+!#;G'!#7o'!#C'$>O2p,1Sf<fJp+01Vp+03C!+8q$O=!#D`$i2_!'}q$2!#N%$_i2`!s7&8!s7$`i2a!s7&!$SI$ai2b!s7%3!#EL$bi2c!s7&!%f,$ci2d!s7&!%s3$di2e!s7&!$Al$ei2f!s7&!#F0$fi2g!s7&5!s7$gi2h!s7&!#a?$hi2i!s7&!tx%ii2j3Hx!tR%jO2i2k2Hx!yF$k!#@O$O8!#u:&<L!s+$!#W\%Q!#WW,5tQ<KO1g03N:Q1RQ;x!%l@%!#Wk%O2O2eQ!#YO/Q;yO4!#Z%%Q!#Y|+|O3!sN2!#Yr+|O3S=9!#Yr'=9!#Yr5}e!#wE%g02bJ!sn/6xQ9J!sq%O2S=:Q;zQ6xQ=:Q;|Q52Q=:!#;E$S=;O4S=<eS==Q=<g02cSS=>p,2fxQ1hg02d_S=?Q7=Q6xQ1tQ23!s/&5KQ52Q1!%Vt&=@!s5$?Q9KO1O1S=AQ9NQ;MQ=;p+03gQ!#r7~!#r7/`!#r79S=BQ6z!#r82d!#r80cO6S=CQ6|Q1p!&6k%eQ1sg02f7S=DQ7[Q1wO1S=E!w%$KQ71!#OM$!s4,!%28%!s9'9?!sB-U!sP0V!s4,^!s/'0Q7WQ1_Q7TO2Q7[Q7\!&'?%O2S=F!sc-j!sq0k!s4/72!tL,7!s/'9!sF'R!s/39G!s/'H!s/'F!tf41Q7;!s|,;!s=-=!tI0>!tI571Q7@!s=,=!s=-B!s=,>!s=-D!sy0E!s40F!s40G!s40HO1Q52!zA%3!s$aS=G!%JK$g@S=Hg03NZ!#uX%3OQ=FO4!|T$HO1O3S=IQ3MQ;3O1S=!$4z&!$:G'!$:6'!$9}'!$9l'!$9['!$9J'!$99'!$9$'!$8o'!$8^'!$8M'!$8<'!$8''!$7r'!$7a'!$7P'!$7?'!$7-'!$6u';K!s/&!#zf-9m!#zf<!sB8O!s=9U!s=9V!s=9h!s=9i!s=9j!s=9k!s=872!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=%!$?%L!s$cS=!|a%wQ;y!s/,52Q;w!#37$LO3S=MQ52!#=<%;wO2O1S=NQ=LQ6xQ9J!s%'KQ1DO2S=OQ;6O2S=PQ9KO2S=QQ9MQ!s4$!s/$OQ;6Q9M!sV%!#4W$O4!&,8%T!#4[%Q!tJ%RO9S=SQ8XQ4A!$HB$hFS=TQ54!%mZ$2S=U!sz$!s9+Q!sU$O4S=V!#\'$=Ug02iOS=WQ1hQ!#>]$5KQ=@Q=Ag02jPQ1p!#>=$g02k\S=XQ1DQ=BO2Q=;O5S=YQ!%np&8Q=VO3dQ5Lg02l<S=ZQ16!,KA$6f1O!+#G'6f2O1f1f0!&/U'<af3f2O2!s/%1O2O3S=[!#GL$!sI,!$nZ$!s/$0!$t3$!ss$3O1!sA$!&JE%S=\Q=[!sB&4O1!t$$!sB&g02mDf2!tJ%f0n20!#Be&12!s-%0i2l2b!#^A$li2m2b!+@l$!#_q$]S=]Q!uM4=\pB112l!s+$m!s+$]S=^f0Q1<Q1rQ5tQ1pO1S=_!#gG&p!#`G'<a!sK%!uO$Q1<Q=_O2O3dO4i2n1HpB212nS=`!0?N&f0O!/f}-Fg02mhS=a!$69%h!$69~!$696a!$69Ne!#C#0d!$<b&=bg02nmS=cQ=SO1S=d!y2%FQ!03d&Q!03_$301S=eg0319Q9Ng032AO2S=fQ=dO2O2Q2!}g$g!%bF%25!yI%S=h!%q<%!'b@%S=i!#N@,1!ve$33DS=j!#HF%fQ=bQ=SO4!&Tf4!'fT%3!'fT$S=k!&Ti'0!%c\%=bg034HS=l!uD&mO2O1g035JS=nQ=b!se$g036QS=o!sJ&pO3!&U2%!#PH&!&R7$!xZ/Q!xU+i!xU~!xU8b!xUOf!xU1e!xU+qQ!xH0!wo+!wf+!,fO%S=r!wf2Q!wa+gQ=q!wa:!,j^%3!,j^$S=s!wa5qQ!wT%Q=nQ=q!sv&!wB9!&ZfIk!tC&i!tC&t!&Zi-x!&ZP%S=!/#&%!&ZSgj!&%9$h!&ZS+!#Uc,!&ZS1!s@,O!&j35f!wf%CS=!%][$!&ZK+d!&ZK&!&Z67m!|e%wO!&Z9/S=x!v_-!{'-f0!{#3k!{#~!{#8d!{#Oh!{#1g!{#+y!{#==wO3S=z!zv<iQ=y!zv/!y?-!z\+y!z\/y!s\&!z\3!vf0l!vf~!vf8e!vfOi!vf1h!vf+{Q=df1!vf5!yw+!'gs%S=|!vo<jQ={!~g:!'l&%3!'l&$S=}!}J-!w1&{!w1/{!sv&!w11!~_Jo!t;&!/Jb$S=~Q!~Kpn!~K%l!~K,k!~K<k!~K@j!wY$OCS>0!~K2h!~K?!%\-$S>1!~K2>2!~K<!z]+n!z]~!z]8g!z]Ok!z]1j!z]'>3Q=df3!z]65f6f1O2Q>1O3S>4!zZ<m!uv&o!uv~!uv8h!uvOl!uv1k!uv+5!#4W/~!|L+4!|L&>5!|L->!#8`$!|L5!vZ4!#kX$!yk%!'hx%S>6!vc<n!vc%40!vc~!vc8i!vcOm!vc1l!vc+7!#4K84!'o;%3!'o;$S>8!v}+5!v}'7!v}/7!sS%!v}0!#4IH43!t9%41!t9&9!#4Io42f0!uG&!#4I&o!#4I;o!#4I?n!vh$OCS>:!#4I1l!#4I?5f!&r~3S>;!#4F;!zN29!zN-!,w1%S><!zN;41!zN&3!zN~!zN8l!zNN40!zN1o!zN+=!zN/>9!z4+8!z4'=!z4/=!uh%!z42!v+-2!v+&4!v+~!v+8m!v+O1!v+040!v++>!}T:!'p7%4!'p7$S>?!vF+9!vF'>!vF/>!sS%!vF-!}RJ7!t7&5!t7&@!}Rq6!}R%4!}R+43!}R;!s@-!}R642!vf$OCS>A!}R140!}R@9!}R7B!#>r<!yo'4!yo&6!yo~!yo8o!yoO3!yo12!yo+C!|u0@!yU+<!yU&!uS%7!uS~!uS740!uSO4!uS13!uS+D!{a/!s~$5!{a1!{L3!'pv%4!'pv$S>E!v-+=Q5t!#v~$>Fg03O`S>G!sP%7lg03PbS>HQ3OQ2fQ84Q1_!tr35!tr14!&mj12!#vl'2!#7~$I!tr&S>J!$@S+!wk%!tc2!wk+8!wk~!wk81!wkO!uw3!wk+KQ=E!wk+!~k%Q=IO3S>L!wn<!,Wy%4!,Wy$S>M!v1+>Q>FQ!wa%7Q7lQ!w\A6!tc15!w\C!,:3$!#3+&ef0O1Q>JQ=]Q!#dn'xQ>F!#df&w!#df2x!#df'>F!#df%!#da$!#4<%!0qy%wQ1qg037TS>O!s7%O2dO3Q>FO3!&QY%>F!sV$!v73;!v7&9!v7&P!v7+@f0!v6&9!v6E8!v617!v6CQ!v6+012US>R!#\<%O6!tq5:!tq&8!tq&S!tq+?!v\$!tr$8!trE7!tr16!trCT!yd1!v9/!tF,!v:8o!z%&!t''2!t'5U!}e+V!}e3!t63Q!{<<!'uf%4!'uf$S>W!s`+A!tp,:!tp<!'t=,2S>X!ts5Y!z|7VQ!'GW$>X!zq$!tb3!,ZR%4!,ZR$S>Z!tb+B!tb,;!tb5f0!tN5[!y</Df0!#=i+!'vH-S>\fP!yO+!u{M>\!t@5]!t@&g0387S>^!#@xF?!uh&=!uh&_!#@xp>!#@x$<!#@x+;!#@x;;!v50`!#@{0S>a!v%$p+049OCS>b!#@~18!$W+$>c!#A%:A!#A%6d!#A%6fBQ>^!vR>>!vR&<!vR&e!w{+C!#g|+!vcn=!vc%;!vc,:!vc<:!vc0f!#D`49!vK$OCS>!&I>$OfC!v`&!$A{$S>h!v`35fE!#NK,@!vf7i!vf/!|6=!tv,!,b<-S>j!{35kQ8Z!{|'!}=3k!w$s<Q>k!v\&{!to4!w%&>j!$VF,>lO1S>mO4S>n!vo$!v_$OCS>!&K\$OfB!vt&!,d7$S>pO2S>q!vw3D!vw-!,d-5S>rO2S>sO2f0Q8ZQ>oQ>s!v7$!1&7A!uK'!,{6&!#9B/:!u|$!$dX+!,{7$Q!u@/!v<$!1&E>!t/$f!x'$!%PO%>t!'8g40S>u!s_$!$`?$!'Pk%4:O!0x'-S>v!t4'!0kS2Q>a!t2%!%P8%>w!t28x!t22Q>nO2S>yQ1_O3S>z!sE$!t#&!uZ$!st$!s0$!$w8&>{!sH07!sH+!1&b&S>|O2S>}O2S>~O2S?0O2S?1!%am$X!-';M4;!w[Np!}h+!w]0;g03Q_!t@I,3HLbp,3HFS!tD,+04<!tI+;!tI<:!tN-,2MCQ7!#iV,!#:&+f!}u/S?2f!%1x%!wW$!&lt\94!&#?,y!&#B+7uO3!&#4+!$QEE!tV&!y8%95Q2fQ7|!%{B%!#3w%!ya$!$Nm%!&lF2!uB%!'Cw3UO!'Wa0N!xsK!#5v%<!#5v+?!tR$!y-8!wc9!#8Y:?!#861!yG+Q8Z!tmR=!#?\6`!xX13O2S?4O3S?5!u38<!#3p9!#=b,!tp&S?6!0a,&Q?5O1S?7!s4$ZQ2[p+04>Q?5O3S?8Q2\Q?5!0W_&S?9O2S?:O2g03Ro!uVI!t{Q!#@H9?3O1S?;O4S?<!uD4Q?6f0g03T5!t52!t:,!t?+!tD2!tL+!}>+!tT$?<!vT/!}N,!t@%!}S%4AQ1!t1%O!,PG$!t9%!s3+,2HPO2Q<!$4X'S!sA-DPO2!'OK&}Q2fQ>`!#=%,1!|N'C!v-,!+63+f0O4!s>7!#@'2!+6e-S?=!#@'0!#GP&!t`%Q>aO2Q?;g03UT!tZ1!$o8%p!#9?%!s3+9!s3+!wK$2OPO>Q8ZQ?7Q?:g03VmQ!vR%=Q?5p+03Vg03X?!s8$!s=%7kQ?4g03YJ!s6$O1Q!$vj$!$vP4=XQ1@!|+3?=!#@U12!s-'Q6aQ;6!s\9!v<+!,ut-!|u1>O2S??O2Q;6!#:D%!$wR'2O2S?@O2S?AQ1GQ?@!tr+!$rM$S?B!#Bw']f0Q3Og03ZSS?CQ3OQ?>!vn$<jp+02of2Q!$x[$!sr+<eO2S?D!#h+$!s<,!$x8$?EQ<mQ?AQ?D!sB-oO2Q<p!s=$A!$wk%?AO!$wk&!s=$!$wkB<qQ?@Q?@!ze&?@!$wD&Q!$tW,?E!$tW5<sQ<tQ<uQ<vQ<wQ<xQ<yQ<zQ<{Q<|Q<}Q<~Q=0Q=1Q=2Q=3Q=6Q!$_]Q?!$_]'dp+020p+03]!$_]0!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!,Z<$g!s+$!,XK$i!s+$j!#9U%!$^/$!$^5%!#:&%<6Q!%AX:Vp+03O!%AX1?FQ4IQ;6Q3O!yZ$TQ?B!$s7%012]!s|'YQ<Z!%:o@Vp+01k!t1%!&Z~01TQ<e!sz$e!{N&?4O2S?GQ!z%&3O2S?HO6S?IO8O5!}P$8Q?9g03[c!#84&!}>-p+03RQ?FQ?I!u302uQ2[!{I-!#3=$]g03]!tr$Q2gQ!$Hh$!yu$O2S?JQ!&uq$1DQ2_Q1d!$KA$!s=0fQ2^Q1!&uE'!1ZD&2Q4o!$Hd$?J!$WR$!tH$d!%:Y2!&h,%3^?Q:D!$u6,D!%K\%!178$!%E=+?K!%K\M!%JM-!$lPD!%Ig'!%IbO!u@+<8!%B=$!$k;$1Q42f2!'/+/?L!#HM/!%I4/!&1r0!yH%!#a'%!y>,!wk$7kO2S?MeQ?Me!vk3!v;P!%;8:3!%='1!vW?!%58%U!vW`1Ff2!%;_%TQ2fQ?!/x'$Q5]!vNA_!vNCQ<eQ5!'Y5$!s2$2hO2eO7!{o-dO3eQ?GQ?HO6O9Q!%2?'2_Q<b!#MP$<bQ5!,od%3^kQ??p+04?Q7lf1p!+20$f0O2O5!#3s/?9e!%aB$i2o4HBT!$kV$oi2p3HBT!s3$pQ8ZQ>uQ?!sm$l!s4$vQ?!$@R%8ZQ>xQ>~g03`3p!#S\0>lp+03d!&$v$>zQ>}!#?e&^!#=g,!#I,&f0Q1_!#>a&p+03`Q>yg03a[!#T^4>mO4!'65$>{Q>|p!'Nb&[!%ce-S?N!sH$qQ>r!%FN%!#TD'B!'AV$?O!'=G$?P!sD3zO2S?Q!'AV/?R!sK3|O2S?S!'?=$?T!sD3~O2S?U!'AP$?V!sD261O2S?W!'AM$?X!sD34O2S?Y!'AJ$?!u1366O2S?[!'AG$?\!sD38O2S?]!'AD$?^!sD3=O2S?_!u&&`!sD3?O2S?aQ6AO3S?b!sD3CO2S?c!'A;$?d!sA0FO2S?e!vl&fO2S?gO2S?hO2S?iO2S?jO2S?!~q$lO2S?mO2S?nO2S?oO2S?!$SX&!vZ'sO2S?qQ5tQ>pO1O3Q8ZQ?PQ?p!#mE%!#YF$=!,JQ$!'@&,5x!#k{'?rp+01OQ?Of:Q5wQ4A!$Q?$Q5wQ6xQ20!,RE,4O1Q1qO3!s?32P!s?15sQ52Q20!#8w$O3S?s!#D5%!zK$?RQ?o!tp3z!tp2!yh,!tw%p+01KQ?Qf:Q5z!tt-zQ!t'2TQ?n!t'3|!t'2}!uu,tp+01GQ?Sf:Q5|!t#-|!t#3VQ?m!t#3~!t#160!t}/CQ?Uf:Q5~!s|-~!s|3XQ?l!s|261!s|22!s|'f~Q?Wf:Q61!sy,61!sy3ZQ?k!sy34!sy2!#ql'fzQ?Yf:Q64!sy-4!sy3\Q?j!sy36!sy27!sy+vQ?[f:Q66!sy-6!sy3^Q?i!sy38!sy2;!sy+rQ?]f:Q68!sy-8!sy3`Q?h!sy3=O2Q?tfnQ?_f:Q6=!sf-=!sf3bQ?g!sf3?!ta2A!ta+jQ?af:Q6?!sy-?!sy3dQ?f!sy3C!sy2D!sy+fQ?cf:Q6C!sy-C!sy/!sp2FO2Q?rfeQ?ef:Q6F!s]-F!s]-O4!s$7S?ug038QQ1=Q!#3K$!$#:'=!$#:~!$#:66!$#:N:!#xQ09!$#:%g038oQ=GQ5!uo%!$Lt$4Q4o!'m4$46!'kI$2O1S?vf>Q5s!%Kl%=Q?v!v}$!#6Z$?qQ?v!#|a'!sk27!'d=$?wO2S?xO1S?y!x;/5tQ>c!#4d+Q!'OW1?xQ>hQ9!']H&?w!#=n->c!#UQ'!#al'!&CP>!#CP>86Q7x!,ua,W!#a^I!t^+Q87Q1Rf!$5T%!#aM%!#q6$9!'n01?x!'fL%?wQ!'dp'8IQ8K!sV&!vV$!#a[14O6O8!w7'y!vV$hO1O3eQ25fC!x2$f0O6i2q1!-dF$qO4Q>qe!#mO$f<f1g03:3f1Q?sQ22Q5Lf0O5O2i2r2Hr!uC$!s+%1S?z!{[,i2s3Hms!sx$si2t4__r!#QA$!'nS$!s@%n!s8'0!sL$u4Hinv!s4$u!#DN$n211100001012!s/$0!#Tf$ni2v3Hf!tI%v!sSEw2H!1rF$w!sRC!s+$3!sL'0!sL-124000i2x1!#SO$xi2y4Hsok!s4$yi2z3Hf!#S|$zi2{3Hv!s3%{i2|5Hpin!uk%|i2}4Hsc!#F[$}!s+$=i2~2Co!tJ$~!$l|$Tp!+Lt$cO!'w1-!+1<%!'`2,VQ23Q!+/x2?{!$pV'3S?|O3S?}Q!'wz1?|Q!'fe-!sY,!|C&!'fe%TQ85Q1H!#Ti%!'ws1Tf0!sB/!|]H8!%>IZ!%V{+!#M{G86!s[$A!#M{I!uF,c!#Mi$8C!uQ&!#Ma+Q!'faBTQ8M!s\$e!s2$NQ8Q!'fQ4?{O4eQ!'fD&Q!'f?9?}O3O4S?~eQ?~Q!'f:$!'f&'?{Q8WO3S@0!'ed5@0O4S@1eQ@1Q!'M=$!&:N$!%},$==Q=<Q!%70+Q!%7'723!%7'/@2Q!%6v3!%5L$!%5&5Q!%4}%yO1S@3Q=GQ=IQ=JQ=KQ=MQ!$zi$=RO9S@4Q@0Q4AQ!$yN3!s@$O4S@5!#HX$=UQ!$yI1!t`%!$x~/@5!$x~$Q!$u7<Q=aQ=bQ=cQ@4O1S@6!$ry7Q=eQ=fQ@6O!$re'@7Q!$rE3Q!$r@0@4!$X4+!$q~6Q=l!tD&8!$<?&!$qt%Q=o!s@&9O!$qoH=qQ!u20@7Q!$oLB!tm/!$o27!te-!$o2%!t]:!$KZ>!$np0z!$np&@!'Zq%!$m0%~!${0$!$lOE=y!u_5!$j5A!u_/!$j57!u_-!$j5%!u_4!tL'{Q@6!$h%,@7Q!$gjB!tL/!$gP7!tL-!$gP%!tL2!v}@~Q!vi'!$eN%!vi%!$dm@>3Q@6!$ba,@7Q!$bM?>5!u=0!$`A7!u=,!$`A&!u=4!t:+!$_|>>7!t:/!$]V8!t:-!$]V%!t:0!vO?>9!vO,:!vO/!$Zv?@7Q!$ZY?>=!u'0!$XM7!u'-!$XM%!u'2!$XM/>>!sx0!$V#7!sx-!$V#%!sx-!u{@@!u{,A!u{/!$SGG>C!ti0!$Q;4>D!ti/Dp+045!ti1!s`%!$Nm2yO1S@;Q!$Mc+@<!$McD>KQ@3!t;$!$KG2!$K,/@;Q!$J,7@<!$J,/zQ@;!#rT%1yO!$J,1z!$J,'@;!$J,=yQ1qQ!$J$%y!$J$$@;!#LE'@;Q!$H>$z!$H>,!$G|0zQ!$F|@zQ!$F?+@=!$F??z!$F?3!$C$0zQ!$E=7@=!$E=5!$:d0zQ!$DO4!$D9=zQ!$Cd'Q!$C_=>_!zX,b!zX/!$@vL!$@\0z!$@\/!$>q%~fCO1Q!$>22!$=G;z!$=G0!$;h%~fBO1Q>rO2S@>!$:~,@>Q!#fX$!sH+Q?u!s3&eQ!#M&-!#Lg,!#Ls;!s+$u!#KjGv!sLH!#L^c!tl$x!s+$y!s+$z!s+${!s+$|!s+$!#L2%!sp$~f0O1n200212U!sq%2!sz$!s'$i302b!sy$!%ZN%Ui312Rm!s8$1i322V!s2%2i333Hml!s3$3i343HfPpB0134i353HfS!s3$5!u-+0!uT9i363_H!s3$36!u[7!sS173HFf!sS$7!sSE82_H!sR$8!sR?2!sR$93P17!sS$9i3:3P2!zE$3:i3;3P15!s3$;!uCE<3P14!sS$<!#RRC3=3P1!}c$3=!uCE>3P16!sS$>!t$E?2P!u6%?!t#E@3P!/<b$3@!t#EA3P2!uV%A!sSEB3P19!sS$B!sSEC3P1!u&%C!u&ED3P11!sS$D!sSEE3P1!yw%E!sSC!xO=i3F4RODF!{V$Fi3G4RODS!s4$Gi3H4Hstp!s4$Hi3I5Hsda8!tA$Ii3J4Hsda!s4$J!u~+!yX6213Ji3K4Hdo!sb%Ki3L3Hdo!s3$L!z;?213Li3M3Hte!s3$Mi3N2H!s2%Ni3O3Ht!}m%Oi3P4Htt'!s4$Pi3Q4HS8!s4%Qi3R4Hsp!s4%Ri3S3Cml!tK$Si3T6Celems!s6$T!{pEU5Cbase!sU$U!wkEV3Cex!sS$V!sSEW3Cst!sS$W!sS=i3X1a!uA$X!~C$!$/#$!#6M$!/E:%!t8?!s^%0128i3Y5Csta!t@%Y!uqEZ4Cop!sT%Z!uCE[3Chm!sS$[!sSE\3Ch!wY%\!sSE]3CBC!sS$]!sSE^3CD!#7g$^!zc+!sS<_3CH!sS%_!sSC!s+$9!tNC!s+$:!x;?`1C!w[$`i3a3_H!~\%ai3b2M!tX%b!uZEc2M!#:5$c!t^G!#:-D!sL$8!uRH;!sLH<!sLH=!w:?!zv'38i3d2HD!s2$d!v:Ee4HPB'!sT$e!sTEf3HS!sS%f!w{?g3HL!#3U$gi3h2MF!sY$hi3i3HAG!s3$i!sf+!|^<j3HR!{-%j!v>H!#:f=i3k3RSL!ss$ki3l3RO!s3%l!tUEm3L!|]&m!v?En3R!sS&n!wt?!u&+>!uPH?!srCi3o2H!tF%o!w_?p3HR!sY$3pi3q4Hov!#B4$qi3r2H!w`%ri3s3!s?'si3t2!vW&ti3u2!vV&ui3v2!u`&vi3w2D!s>%w!t^$\i3x2m!}b%xi3y4reg!#98$yo").
Qed.

Goal True. idtac "h1_fix2 OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma h1_trip : forall regs m1 m DL BC OL SL ovf,
  GI m1 m DL BC OL SL -> 0 < ovf < 600 ->
  0 <= gen_bitlen_find (Z.to_nat ML) (W4 DL BC OL SL) (ML - 1) ->
  H1O regs ovf ->
  let r := gen_bitlen_find (Z.to_nat ML) (W4 DL BC OL SL) (ML - 1) in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x6f4)) : word) m s6u_rom)
           (mkst R (if 2 <? ovf then ((waddr! (AddrU.f_build_tree + 0x6f4)) : word) else ((waddr! (AddrU.f_build_tree + 0x760)) : word)) m' s6u_rom)
    /\ GI m1 m' DL (GenBitlenModel.bl_adj ML BC r) OL SL
    /\ (if 2 <? ovf then H1O R (ovf - 2) else H1C R)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb HS8 Hmc Hsp.
  intros regs m1 m DL BC OL SL ovf HG Hovf Hr HR0.
  pose proof ml_range as Hml.
  pose proof HG as (_ & _ & _ & RBC & LBC & _).
  destruct (h1_head regs m ovf HR0 Hovf) as (R1 & Hms1 & HR1 & Hfr1).
  destruct (h1_scan (Z.to_nat ML) (ML - 1) R1 m1 m DL BC OL SL ovf ltac:(lia) HG ltac:(lia) ltac:(lia) Hr HR1)
    as (R2 & Hms2 & HR2 & Hr2 & Hfr2).
  cbv zeta. set (r := gen_bitlen_find (Z.to_nat ML) (W4 DL BC OL SL) (ML - 1)) in *.
  destruct (h1_fix1 R2 m1 m DL BC OL SL ovf r HG ltac:(lia) ltac:(lia) HR2) as (R3 & m3 & Hms3 & HG3 & HR3 & Hfr3).
  destruct (h1_fix2 R3 m1 m3 DL _ OL SL ovf HG3 Hovf HR3) as (R4 & m4 & Hms4 & HG4 & HR4 & Hfr4).
  exists R4, m4. split.
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3 | exact Hms4]. }
  split.
  { unfold GenBitlenModel.bl_adj.
    rewrite (arr_get_set BC r (r + 1)). replace ((r =? r + 1) && arr_inb BC r) with false by (symmetry; rewrite Bool.andb_false_iff; left; apply Z.eqb_neq; lia).
    exact HG4. }
  split; [exact HR4|].
  intros q Hq. rewrite (Hfr4 q Hq), (Hfr3 q Hq), (Hfr2 q Hq). exact (Hfr1 q Hq).
Qed.

Goal True. idtac "h1_trip OK". exact I. Qed.

Lemma h1_loop : forall f regs m1 m DL BC OL SL ovf,
  ovf <= 2 * Z.of_nat f ->
  GI m1 m DL BC OL SL -> 0 < ovf < 600 ->
  GenBitlenModel.gb2_ok ML f (W4 DL BC OL SL) ovf ->
  H1O regs ovf ->
  exists R m' BC',
    gen_bitlen_loop2 f (W4 DL BC OL SL) ML ovf = W4 DL BC' OL SL
    /\ msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x6f4)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x760)) : word) m' s6u_rom)
    /\ GI m1 m' DL BC' OL SL /\ H1C R
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof using HFS HK HLb HS8 Hmc Hsp.
  induction f as [|f IH]; intros regs m1 m DL BC OL SL ovf Hf HG Hovf HOK HR0; [lia|].
  pose proof (GenBitlenModel.gb2_ok_step t ML f ds FC DL HP 1 (K - 1) DP BC OL SL MC ovf HOK) as [Hr Hrest].
  rewrite (GenBitlenModel.GL2_step t ML f ds FC DL HP 1 (K - 1) DP BC OL SL MC ovf). cbv zeta.
  destruct (h1_trip regs m1 m DL BC OL SL ovf HG Hovf Hr HR0) as (R1 & m2 & Hms1 & HG1 & HR1 & Hfr1).
  destruct (Z.ltb_spec 2 ovf) as [C|C].
  - replace (0 <? ovf - 2) with true by (symmetry; apply Z.ltb_lt; lia).
    destruct (IH R1 m1 m2 DL _ OL SL (ovf - 2) ltac:(lia) HG1 ltac:(lia) (Hrest ltac:(lia)) HR1)
      as (R2 & m3 & BC' & E2 & Hms2 & HG2 & HB2 & Hfr2).
    exists R2, m3, BC'. split; [exact E2|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HG2|]. split; [exact HB2|]. intros r Hr'. rewrite (Hfr2 r Hr'). exact (Hfr1 r Hr').
  - replace (0 <? ovf - 2) with false by (symmetry; apply Z.ltb_ge; lia).
    eexists R1, m2, _. split; [reflexivity|]. split; [exact Hms1|]. split; [exact HG1|]. split; [exact HR1 | exact Hfr1].
Qed.

Goal True. idtac "h1_loop OK". exact I. Qed.

End PhaseH.
End Walk.
End FXG.
