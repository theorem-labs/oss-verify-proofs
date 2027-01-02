                                                  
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import BuildTree6u_1 BuildTree6u_2 BuildTree6u_3 BuildTree6u_4.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6u_6 () := KReplay.lz_vm "#$~tC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel6ZIface3arr!sz\4D17b3D6U=BuildTree6u_12CI!tul>!t$+M!u+$bt_upd!xF>Z02C56Stdlib6ZArith6BinInt1Z3sub!w%25Logic2eq!wC/!s{6!w?t7arr_lenC=!wCp63FXG4Walk6PhaseF6F2REGS!um83and00C9!tPZ2E17BitsLib2BR!y\e6Segs6u8s6u_segs!sxe:TreesRod6uAtrees_rod_clear6u!un_6MemRel9!s7$_out!|RtGB!tnf6mapped!{Z:x00I8!t2Z6CatSim6msteps00C!so[8PropExec4mkstK!#5zC!#77,!uC-4True01!zBl7s6u_rom!~Ts8arr_fill!#4p?1!~s~!~s&3!~s6!#9e+4bool!~xa9SymEx2Tac6reg_in!|0s5CLOBIK!u9A2!zVfgetr!#5zf3BRH!#:9;2le!#:U<add!tO_8DSLayout8dsl_SIZE!t9=pow!t9h=p_pending_buf!#4/8or!yya!#5;%;sub_franges!wng6BR_out!u}h;dsl_scalars!swh:dsl_arrays!#4Jk9!#B='9tree_len!t{i9dsl!xu$AC!#?e7notK!#FpB2!tX_<!#38'Lib9BRT_cells!z3f5!so%!wIu4toff!v4<3nat!#K5-!sE71!tdv5tsize!#G&wget!wVf4cell!yAl7dsc_off!swl8BRT_descI!vak<DeflateState7!}n$id!#Kmm!xj,:toff_!xo%!#9-;mul!#:z=tC!umx8sd_elem!#4\`!#JB&3SDA!#K9o3R6uK!x^~id!#G492eq01!tH~_id02!t-~_id03!#9%78eq_ind_r!x`h;sdesc_!#7q`!xh79trod_ok!#Ps`!zX-TP!soiEXP!}Ay=sd_extra_base!t2}max_length!#3u;6modulo!#K6r9toff_mod4!t$s;elems_range!t&ttsize!#5|%!t&s!#;l%_val!w4tSDA!v0y9STP!t$&!|ag@!#YY$_rod_apartC4!zV&9micromega9SatDivModCZ_mod_nonneg!s,&!{/<>pow_pos!sN&I!#XG<0!sj<:pow!sf&!#S1<list01I!u/5:ZM!s1';!t#%!vE$!#hw=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#K2<!v>%!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#[?A1!sxA=!sx0C!zN<4find!vDE!vgF7!#3tg5tr_lo!sqlhi!sqh8tr_sdesc!u}E4!t?_:!#b2$Expr2zw!#C8jApi6u:call_frameC<!#9go!#eS+8ml!#9o%!t0{:base!t2~!u<$EXP_span!}8,5Lists7ListDef6Forall02I!#U,^!xY%8sideco!#tUb!st+c_deno!#Vo_!#iO+3mkEC!#Z%;app!#<`A2!tUi6NoVal!#Cds3stF!vFjF0'K!xzo1K!$+2?5Instr;branch_!sX$5K!#3}h4e!#<M$!sto3!stp2!w0p5!#7Uje!#o$_!#`s%<cell_read_at!#@qH1!#P5<of_nat!sF<9mod_small!#>]5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#Xw8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#i4?0!xFI5!#x#d3rdn!#n=C1!$8}:?!s<26BvBase=bytes_le_to_Z!#;iB1!#:se9scs!#:tn=!tj%_o!{7$!#b>73and!u2a!t=,7pins_ok!#NF<prod00I!#5{n0K!t<A!#LD6!#Rj:2!zoD5Psatz06!sOK2!tLN!tx7!#SR+3!sD@1!t_K5!sOK7!#IwD5!#4]+7!~u&?Relation!#6O+flexivity!sTEBPreOrder_R!s]&!#ne<;le_preorder!z/<:comparison!y?>!sL/!xqL4!v>>3Pol!$D]>1Z03!#<|jvv!}si8vb_goa!#{Om;LmatchModel8pb!#`7d7TreeMem8hv!#b-a!ty@wb!#N5~alkA!#j|$view_bound'!#Igr8stree_dl!y|j3vf!#8ri8f!y}'!#9ihrg!su$!#QVe6region00K!srm!#>Sf7flat_ok!#QU<snd!t6f6sok!t5@fst!#AxJ>Riscv!sE+8store_ok!xci>symex_!s{'!#jk2Peano2l!#ji54Znat5Nat2Z6inj_leC!$E;?;bv_unsigned!#G6A7!#JX%!#Kj<to_na!#C_i8!{]&!|Tj;!vo&ound!#5L{4stC6!|jf9sym_state01!~Ugsentry!~Ui!sr&!tfg!u]-!#^nf3run!yCj!uZ$!ti%!#33;6!#}o$!$Y>=N00!}3A5bv_eq!#6?fregs!#4'a!xO+_reg!#:Zjchang!#YD`!st-sr_pi!$C4`!u\&5sr_i!#9Iginv!w?i4s_pc!snf9mem!#Shd!vF+_log!#Wd[7CatExec6wbytes!#WDRZ_to_le_!sc&!|Y?4BvWf!$8m9x!#@3`7MemFill6cst!#<z/!#Xt80!t:itower!sqg5ms_bb!tchfill!~'a!sq'=!uV%_!sx&!w~77and_!$%%4!sC%5False00!s`86or_i!#|b3!$T5+2!s@<!#|v+!xJ%4List2In!uig;!ub%_joi!svi!va&same!svg<same_outsid!swh:!ug&su!z<`!$Jx/<BRT_blc!yO$!#4E\StoreOk<!#4E$_grow!$G|hB!$k>1_w!}zaRomRead<wr_ok_!#6D%!swf:!sw%!#k9$!|Q7!$EP$!#8GcD!#A[$_!#7p0!#:6^!#pj$@!s7$_out!v3f!sz'!$_@,_here!$Hb;tra!#?lg6s!$Ugc!#AT+:!$hG$_sub".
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


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition FB6 : list (nat * Z) :=
  [(0%nat, 65536); (1%nat, 65536); (2%nat, 573); (3%nat, 256); (4%nat, 65536); (5%nat, 16); (6%nat, 65536)].

Definition stC6 : cfg :=
  CFG FB6 [] [EVar 1%nat] [(addr! (AddrU.f_build_tree + 0x3fc)); (addr! (AddrU.f_build_tree + 0x4c0)); (addr! (AddrU.f_build_tree + 0x578)); (addr! (AddrU.f_build_tree + 0x804))]
      [AV (EAdd (EVar 32) (EShl (EVar 38) 2)) 3008 4 2 (EVar 38);
       AV (EAdd (EVar 33) (EShl (EApp1 2 (EVar 38)) 2)) 2 2 1 (EApp1 2 (EVar 38))].

Definition VB6 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 300); (36%nat, 600); (37%nat, 600);
   (38%nat, 600); (39%nat, 16); (40%nat, 300); (41%nat, 600); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64);
   (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 63); (48%nat, 2 ^ 32); (49%nat, 3000);
   (50%nat, 2 ^ 63); (51%nat, 2 ^ 64)].

Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with stC6 VB6 fuel dirs rds pins pv FC DL HP DP BC.

Local Ltac run_open fuel dirs rds pins pv FC DL HP DP BC := run_with_open stC6 VB6 fuel dirs rds pins pv FC DL HP DP BC.
Local Abbreviation ML := (sd_max_length t).
Local Abbreviation BASE := (sd_extra_base t).
Local Abbreviation NBC := (2 ^ 64 - 1 - (S + 2976)).

(* [comment removed for export] *)
Lemma ml_range : 7 <= ML <= 15.
Proof using t. clear - t. destruct t; cbn; unfold MAX_BITS, MAX_BL_BITS; lia. Qed.
(* [comment removed for export] *)
Lemma base_range : 0 <= BASE < 300 /\ BASE < E.
Proof. pose proof elems_range. destruct t; cbn in *; unfold LITERALS, L_CODES, LITERALS, LENGTH_CODES in *; lia. Qed.
Lemma EXP_span : AddrU.d__dist_code <= EXP t /\ EXP t + 4 * (E - BASE) <= (addr! (AddrU.d_base_dist + AddrU.dz_base_dist)) /\ EXP t mod 4 = 0.
Proof using t. clear - t.
  destruct t; cbn; unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES; repeat split; try lia; reflexivity.
Qed.

(* [comment removed for export] *)
Lemma extra_view_bound : forall x, 0 <= stF (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) (arr_make 1 0) 5%nat x < 16.
Proof.
  intros x. cbn [BuildTree6u_1.stF]. destruct t; cbn [sd_extra_bits].
  - pose proof (extra_lbits_bound x). rewrite Z.mod_small; lia.
  - pose proof (extra_dbits_bound x). rewrite Z.mod_small; lia.
  - pose proof (extra_blbits_bound x). rewrite Z.mod_small; lia.
Qed.
Lemma extra_view_bound' : forall FC DL HP DP BC x, 0 <= stF FC DL HP DP BC 5%nat x < 16.
Proof. intros. apply extra_view_bound. Qed.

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
            | nf; vfix; symex_read_auto
            | nf; vfix; symex_store_auto
            | nf; vfix; symex_sok_auto
            | nf; vfix; zc
            | intros; first [apply extra_view_bound' | nf; first [apply pb_range | apply hv_range | apply wb_range | apply Z.mod_pos_bound; lia]] ].

Section PhaseF.
Variables (FC : arr) (DP : arr) (MC K : Z) (BC : arr) (OL SL : Z).
Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis Hmc : 0 <= MC < E.
Hypothesis HK : 2 <= K <= 571.

Local Abbreviation FREGS := (BuildTree6u_4.FREGS S sp t).
Local Abbreviation LOC2 := (BuildTree6u_4.LOC2 S sp t MC).
Local Abbreviation LOC2_keep := (BuildTree6u_4.LOC2_keep F mem0 mem S p PBL ds ra sp t HH MC).

(* [comment removed for export] *)
Definition F2REGS (R : bvmap 5 word) : Prop :=
  getr R 10 = zw T /\ getr R 11 = zw MC /\ getr R 12 = zw ML /\ getr R 13 = zw (STP t) /\ getr R 14 = zw (EXP t)
  /\ getr R 15 = zw BASE /\ getr R 26 = zw (S + 5912)
  /\ getr R 19 = zw (S + 3008) /\ getr R 22 = zw T /\ getr R 24 = zw (S + 2976) /\ getr R 25 = zw (S + 5300)
  /\ getr R 27 = zw NDP /\ getr R 2 = zw SP.
Definition F2P : list (Z * expr) :=
  [(10, EVar 33); (11, EVar 37); (12, EVar 39); (13, EVar 48); (14, EVar 50); (15, EVar 40); (26, EAdd (EVar 32) (ELit 5912));
   (19, EAdd (EVar 32) (ELit 3008)); (22, EVar 33); (24, EAdd (EVar 32) (ELit 2976)); (25, EAdd (EVar 32) (ELit 5300));
   (27, EVar 45); (2, EVar 34)].
(* [comment removed for export] *)
Definition F3REGS (R : bvmap 5 word) : Prop := F2REGS R /\ getr R 16 = zw (K - 1).
(* [comment removed for export] *)
Definition GS (R : bvmap 5 word) (h ovf : Z) : Prop :=
  getr R 10 = zw T /\ getr R 11 = zw MC /\ getr R 12 = zw ML /\ getr R 13 = zw (STP t) /\ getr R 14 = zw (EXP t)
  /\ getr R 15 = zw BASE /\ getr R 26 = zw (S + 5912)
  /\ getr R 19 = zw (S + 3008) /\ getr R 22 = zw T /\ getr R 24 = zw (S + 2976)
  /\ getr R 27 = zw NDP /\ getr R 2 = zw SP
  /\ getr R 16 = zw NBC /\ getr R 17 = zw ovf /\ getr R 5 = zw 573 /\ getr R 6 = zw 573 /\ getr R 7 = zw NT
  /\ getr R 28 = zw (573 - h) /\ getr R 29 = zw (h * 4) /\ getr R 30 = zw 16.

Local Ltac fregs HR Hfr := unfold F2REGS, F3REGS, GS; repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma f1_blk : forall regs m1 m DL HP0,
  CI m1 m (U FC DL HP0 1 K DP BC OL SL MC) -> LOC2 m1 -> 0 <= arr_get HP0 1 < 573 -> arr_len HP0 = 573 ->
  FREGS regs ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x394)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x3fc)) : word) m' s6u_rom)
    /\ CI m1 m' (U FC DL (arr_set HP0 (K - 1) (arr_get HP0 1)) 1 (K - 1) DP BC OL SL MC)
    /\ F2REGS R
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m DL HP0 HC HLOC R1 LHP HF.
  pose proof HC as (_ & _ & HAG0 & _). pose proof (LOC2_keep m1 m HAG0 HLOC) as ((C16 & C56 & C40 & C32 & C24 & C48) & C64 & C8). clear HAG0.
  open_ci HC. destruct HF as (P9 & P18 & P19 & P22 & P24 & P25 & P27 & P2).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof ml_range as Hml. pose proof base_range as Hbase. pose proof EXP_span as Hexp.
  assert (V1 : hv HP0 1 = arr_get HP0 1) by (apply hv_get; lia).
  assert (C4' : cell s6u_segs m (S + 5304) 4 (K - 1 + 1)) by (replace (K - 1 + 1) with K by lia; exact Chm).
  run_open 40%nat [false; false; false; false; false]
      [RVal (EAdd (EVar 38) (ELit 1)); RVal (EApp1 2 (ELit 1)); RVal (EVar 44); RVal (EAdd (EVar 32) (EVar 49)); RVal (EVar 47);
       RVal (EAdd (EVar 32) (ELit 5912)); RVal (EVar 33); RVal (EVar 37); RVal (EVar 48); RVal (EVar 50); RVal (EVar 40); RVal (EVar 39)]
      [(9, ELit 572); (18, EAdd (EVar 32) (ELit 5308)); (19, EAdd (EVar 32) (ELit 3008)); (22, EVar 33);
       (24, EVar 51); (25, EAdd (EVar 32) (ELit 5300)); (27, EVar 45); (2, EVar 34)]
      [S; T; SP; E; 0; MC; K - 1; ML; BASE; 0; 0; 0; NHP; NDP; NT; SDA t; STP t; dsc_off t; EXP t; S + 2976] FC DL HP0 DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: dbg_left.
  nf_in Hms. rewrite !V1 in Hms.
  blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KHm; KHeap (K - 1)] ltac:(split; [fregs HR Hfr | fr_weak Hfr]).
Qed.

Goal True. idtac "f1_blk OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma f2_fill : forall regs m1 m DL HP,
  CI m1 m (U FC DL HP 1 (K - 1) DP BC OL SL MC) -> arr_len BC = 16 ->
  F2REGS regs ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x3fc)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x4c0)) : word) m' s6u_rom)
    /\ CI m1 m' (U FC DL HP 1 (K - 1) DP (arr_fill BC 0 16 0) OL SL MC)
    /\ F3REGS R
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_BuildTree6u_6 ()) [] "#?O,p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1CQ1Cg005BS1Dp,1Fp,4mem0p,1Sp,1pp,3PBLp,2spf3f2g006US1Ep,2dsp,1tp,2FCf1f0g0084S1F!t~$g008RS1Gp,1KQ!s:&O2S1Hp,2DPp,2BCp,2OLp,2SLp,2MCO<O9g008oS1Ig009IS1Jg009gS1KQ1J!sY$O2!sr$!uu$LO3g00;?S1Mf6!t?$<fS1Ng00=AS1Og00>HS1P!sW$!vk/1!w$71!s/11!w:+QO1S1RO1S1SO1S1TO1!s$'S1UO1S1V!s8,!s<%W!t@71Q!sO5X!ti:1Q1U!sR1O1S1Y!wa<f5Q!wU44f3!w<'Q!w:A;Q!vR$?ZS1Zf5O1!s5%A9S1[g00BF!t:%2spO2S1\f6f5!w>$CYS1]f5Q1GQ1G!sF$!uD-!vD&S1^O2S1_!s@$!zg$`O2S1a!un7!{=$b!ug/cO3O2O2g00DcS1dQ1>!s%$dQ!zz$!tu%E=S1eQ1Pg00FFS1fp,2fxf:g00GMS1gQ1<!w&=!s/5!sG%!}H$hO1S1i!t[,j!s,%kO!w^4lg00H0S1mO3S1nf8g00HLS1oO5Q!t^'1Q!tY3!tA2!tS%jO1S1p!s~'q!t51rQ!t0%sf0Q1oO5S1tO3Q1NQ!}jD9f0!y657f6!y63g00I]!|w'g00K6S1uQ1LQ1uO5S1v!}e6!wK%KTS1wf1O1Q16Q15O1S1xQ!}z$M;S1yg00M[S1zf0g00NhS1{!xC$P>S1|O3S1}Q1I!#4d$P^S1~f3f1O2S20Q1~f<f1O2O3!#4c$i201rpB1120O2O2O2i212m'pB0121O2i221R!s3$2O2f2Q1OQ1PQ1WQ1XQ!|L?7!v<56f5!|LNQ1Zf8!|G$Q1[Q1\f9f8O3Q1]f8Q1aQ!{/'!sP&9!sP/:f9!sP%9!sP,Q!{R7Q!{M$!yh+>Q1nf<!xw$Q!xwL=!xw7;f:!ua3Q!xZ;Q!xU'xQ!w|'Q!wn%@!wn/!wi/!wc'!w^+0Q1Zf;!uz/=f<!uz%<!uz/!sD'>f=!sD%=!sD'!v>GBQ1nf@!v>RA!v>7?f>!v>fD!v>O!un$@f?!un%@!un'p,3HLbg00Qe!u?%!u8/O4!tN$Ng00RmS21Q1up,1SO2S22Q21g00SIS23p,1Sg00SfS24O2S25g00U4S26!#4J&!#;<$27!s6$1!s%1!sB&8O1S29!s2%:O1S2;O2S2<O2O2S2=!tU%Q!tP$g00UQS2>p,1pO1O2Q21Q23Q!s7'!u0&2S2?Q!sf'@!u:%VdS2A!sU$5Q!sf2?!uN%O2S2!#8S%W>S2Cp,1FQ!uW%!uB'!#7e$!#>p$!u'$D!xw%!sS8!#=C1!s2/4O1S2EO1S2FO1S2GO1S2HO1S2I!u{%J!#7N'2Q27!t2A1Q!sU01FQ17O1S2KO3!sZ+!v=13!y?%S2!vH$MO2S2N!{iGGQ1nfE!{iRF!{i7DfC!{ifI!{iN2=Q2!y]%@Q2M!udGKQ1nfI!udRJ!ud7HfG!udfM!udO!u[%NQ2BQ2L!udGOQ1nfM!udRN!ud7LfK!udfQ!udOBQ2Lg00XM!#=5HN!u'5MfL!#=5HS2OfFO<!#3,$YXS2P!tB/fN!t9'Q2OO8!sL%ZiS2QQ1P!sC%Q2OO4!s?%\9S2RQ2OO!#GH%]VS2S!sO'p!sO'Q1[!uA-fN!wb&]!su'4!s7,!~G4!#A;$^eS2T!v|$A!sl'0O1g00_>S2UQ1@O1S2VO3O1S2WQ!sQ'fP!wa$!s?%!#Ae&31x!wS$!#3I%!s$'!z%$!v$1O!v$+!w34NfM!w3KX!vc$Q!v^%!sy$Q2X!v5%2RQ2X!#>4$!vT%O!vT%X!vT7O!vC+O!vT3O!vT7Q!v#/Q!v#4!uz5!|rGTQ1nfR!|rRS!|r7QfP!|rfV!|rO!xL1Q!xL=PfO!#FhI!xI-R!#:s$!u^F!y@;Y!y+,Y!y+/R!y+%Y!y+7R!xs+R!y+3R!y+DT!y+H!uW'S!uW9RfQ!uWKZ!uW,Z!uW/!#3u%Z!uW7S!uF+S!uW3S!uWDU!uWD!{[GXQ1nfV!{[RW!{[7UfT!{[fZ!{[O!x%$U!x%9TfS!{NJ!w~'!uHG!xl;[!xa/V!xa%[!xa7V!xP+V!xa3V!xaDX!xaF!uA9VfU!uAK\!uA/W!uA%\!uA7W!u0+W!uA3W!uADY!uAB!zzG\Q1nfZ!zzR[!zz7YfX!zzf^!zzO!wk6XfW!zqJ!wh-Z!#858!uH6!{e?!xH1Z!x7+Z!xH3Z!xHD\!xHD!u1'[!u19ZfY!u1][!tx+[!u13[!u1D]!u1@!zQG`Q1nf^!zQR_!zQ7]f\!zQfb!zQO!w[$]!w[9\f[!w[]^!wJ+^!w[3^!w[D`!w[B!t;3_!t&+_!t;3_!t;Da!t;>!xnGdQ1nfb!xnRc!xn7af`!xnff!#\uO!ve/a!vT+b!ve3b!veDd!ve@!sk$c!s|3c!s|De!s|<!waGhQ1nff!waRg!wa7efd!wafj!#il$]!wdK]fe!vQ3f!vQDh!vQ>!si$g!siDi!si:!w:GlQ1nfj!w:Rk!w:7ifh!w:fn!{uO]fi!v;Dl!v;:g00_`!#X=G!u^+fk!u`%jfi!#6hFfcOG!#W>$a3S2^Q1PfkQ!#fn'b<S2_p,1tO!y{$`Q2Kg00cTS2aQ2ag00d3S2b!#cT$cg00dRS2d!sV%g00ekS2e!#rw$FCO2S2fO7Q1NQ!t5,Q2`Q27O2S2gQ2KQ2cQ!se'Q!s`$fjO2S2h!s]3!{#$1!#eV1!#dV'F!#uU+!s$%S2iO2S2j!t1$a!s%$cO1S2kO1S2l!so$!#wz-1Q!#yF$S2m!s,%n!s,%o!tb&iO2!t_<qO1S2pO2S2q!wD+2aQ2bO1Q!sg'!wR$O2S2r!uNK1Q!#gc$sO1S2tO1S2uO1S2v!uU'wO2S2xQ27Q2cQ1L!t5+B!w<$y!t5$g00gCS2z!t::!#z?%S2{O2S2|Q!v6&3O1O5!ts$z!ts=p!w/,}O2S2~!sd$H!s_E!#jQ&2H!sd$30!wz-31O2S32!ww'!s%%lO1S33O1S34O1S35O1S36!{8$!t;E!s%$!#kA$!s$+2S37Q!sh$SLO5!se-!{i,hKS38!{i+39Q2DO2S3:Q2l!#33$5O2!s$3!xD,l!{H$!{@2!{m0lQ!{b;k!y~1lQ!{$&l!y`$h!sB2!z-9r!sL2!y;/!y-%!uk&lQ!xc<lQ!x@7lQ32Q!wC6lQ!vq6lQ!vO?!#8QFqQ1nfo!#8QQp!#8Q6nfm!#8Qes!#G8N!wD$n!xyDo!xy<nO2S3;!sR2!x|/!sL$m!yG1o!y'Ho!y'>o!y'=o!y'8o!y':o!y'7o!y'B!tp'p!v5<o!ug1p!v20!vN1p!v'Hp!v'>p!v'=p!v'8p!v':p!v'7p!v'>!|-GuQ1nfs!|-Rt!|-7rfq!|-fw!|-Tr!xU<qO2S3<!wn/s!xX1!sB3!xXFs!xX>s!xX=s!xX8s!xX:s!xX7s!xX@!tn't!~>6r!{U1t!u_Ht!u_>t!u_=t!u_8t!u_:t!u_7t!u_<!{7GyQ1nfw!{7Rx!{77vfu!{7f{!{7Tv!x16t!x11w!x1Hw!x1>w!x1=w!x18w!x1:w!x17w!x1>!tl'x!u:Hx!u:>x!u:=x!u:8x!u::x!u:7x!u::!zCG}Q1nf{!zCR|!zC7zfy!zCep+01@!zFTz!wgH{!wg>{!wg={!wg8{!wg:{!wg7{!wg<!tj'|!tj>|!tj=|!tj8|!tj:|!tj7|!tj8!yQFp+01BQ1n!wy$!yWQp+01!$>Q7~f}!yZiD!yZT~!wH=!uX%!wK;!sD&!wN5!s?%!wQ8!sA&!wT4!s>&!wW8!sa-A!t[@A!t[;A!t[=A!t[:A!t[6!y2JF!y2&D!y2UE!y26p+01!s'$B!y8iH!y8O!v,'C!w?@D!w?;D!w?=D!w?:D!w?8!s_-E!t;;E!t;=E!t;:E!t;4!xRJJ!xR&H!xRUI!xR:Gp!yR%!xRgL!xRWG!vw;H!vw=H!vw:H!vw6!s]-I!sx=I!sx:I!sx2!woJN!wo&L!woUM!wo:Kp!xo%!wogP!woWK!v\=L!v\:L!v\4!s[-M!s[:M!s[0!w7JR!w7&P!w7UQ!w7:O!x7&!w7gT!w7WO!v?:P!v?0g00i\!#l@P!ul$!u^+!t:&!u^2!#lI6p+01IOG!x40QQ39Q36Q2`!tq/QQ23Q39Q1LO2S3=Q36g00jnS3>Q1Jp,1t!t|+i241tn0112400030!s#$S3?!yE4R!t78RQ!t+$Q3?!yALW!yA&U!yAUV!yA:Tp+01S!yAiY!yAWT!v;8U!v;-!w;$3>Q3>g00lNS3@f0O!$0}$1!u/$!#j_'S!#jP+AQ2_f0!$U6$N!$XB&_!$I<%mlS3BQ2KQ2d!sJ%O2!so-!$h_32EO1S3C!#jL/!t3$D!t++!v^'!sw'!t@$!s2$Q2oO!#Bx'J!sU'uf0O2S3Eg00nIS3Ff0Q2df2!tZ'!sK&!#n{'FCf1O3S3GO2Q3FQ3G!t}1!s%8;!tr%H!u,5IO1S3JO2O2S3K!wt%i251i!wy$5!xD$JQ!$rN&FCO2S3L!tm'3!tk+!y,%2S3MQ3F!s3$g00neS3Nf3!u>'!$f|Hp+01\!z\'f4!zZ+[p+01Z!~=GO<O;!$H?1p+01]!t6'!t'+5!t'+\!t0$!t'J8!$@g$p+01!$0=$!sv'6!sv+]!u<&!svH4!$9c,f7!sj+^!so$!sjJ1!#KU$p+01`!#rC&2_f8!z=%!#ar%f8O!#jx%!sS+a!#r1+Q2_f9!$^q&!s[-9!#bM&!t'$O2O7!}P,b!se-38f:!se%DO2!#;?,!sS+c!sP-;!sP$36!tJ-!s9$!sV/d!t'1<!}v%L!s^%3>Q1Jf<!xP+!#6y2O!zy&g010DS3Og011MS3Pf=O2!sc&=!sc=3i263Csd!{k$6i274Cdyn!s4$7i283Cmc!s3$8i293CDL!s3$9i2:3CFC!s3$:i2;3HT!s@%;i2<3Ha!$p9$<i2=3Hs!sg%=i2>2HB!s2$>i2?3H!t$&?i2@3L!ss&@i2A3R!s3&Ai2B3HttpB212Bf0Q3@g012^S3Q!#5_'3AQ2_Q3Q!#5I2!s9$Q!#5E&!sG&O2Q!#4k7!sf'2!s3+!#4m43EQ!#4^%!ss-K!#8C,!#3H&3L!sJ+3!s_$!#3/'Q3N!sb,!#3'M[!|B'Q3!#>C+Zp+01Y!#3+]\!#3+2!t+/!#42O!#3,,]!#3,-!sw/!#3~O!#3--!sk/!#3sO!#3/,_!}3,!wG&S3R!~V+!x_&!#34/`Q23Q3R!#3#0!sO&!#3$&_O2S3S!#3'-!#3j-38!t9+T!#3/;bQ3T!~B$R!#3E2Q3T!~`+1WO5g014>S3U!zL$W!#?:%6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!|j%!|h%4XS3V!|h3V!|h5V!|h0V!|hAV!|h/V!|hCV!|hFV!|h:V!|h`V!|h~!t+/!|hjV!|hgV!|hq!wG$S3W!|?-V!|h:W!|h3!yj$!|[@!t+&X!|[?X!|[$W!|[5X!|[,XO5Q!|V&X!|Vy68S3Y!|V3Y!|V5Y!|V0Y!|VAY!|V/Y!|VCY!|VFY!|V:Y!|V`Y!|V~!t+/!|VjY!|VgY!|Vq!wG$S3Z!|,-Y!|V:Z!|V3Y!|VD!t+&[!|V?[!|V$Z!|V5[!|V,Y!|V,Y!|Vs!#E}%103010101p,3RFCp,3L!s+$Hmcp+01OftfpflfWfSf6f2f1O<i2C2t0!sk$C!{T'OQ3Pp,1tO2S3\Q3?O3g017XS3]!sE$?Q1J!u],X!#T0$f0O5i2D1z!td$Df1Q3\f0O6!sO,W!#TY&\O5g0186Q3P!sj'g019GS3^p+01L!tI$6Q!#Xh-XQ3\Q36g01:^!tk-_!#`31X!w9$\!$>m%`!sX%;g!sX-a!sX:!#Zd$bQ2lg01=0S3c!$/t$!sU;F!%-0$2S3dQ2lQ3N!sU+!sR8!#Sp$QO1S3eO1S3fO1S3gO2S3h!tA%>TS3i!sj'!#4U+!tI-Y!uy%Q!uk4YQ!u`$Q!uR4YQ!uG$Q!uB:YQ!u2=YQ!tg$Q!tb3!#\nI^!#\n%\!#\nT]!#\n9!#4l8!#\nX`!#\nV[!wF;\!wF;\!wFA\!wF>\!wF<!sg-]!tG;]!tGA]!tG>]!tG8!xeJb!xe&`!xeUa!xe:_p!ye%!xegd!xeW_!w';`!w'A`!w'>`!w':!se-a!t+Aa!t+>a!t+6!x/Jf!x/&d!x/Ue!x/:cp!y/%!x/gh!x/Wc!vhAd!vh>d!vh8!sc-e!sc>e!sc4!wKJj!wK&h!wKUi!wK:g!xK&!wKgl!wKWg!vG>h!vG4p,3Hsp!w0$1Q1c!uU$O2S3jQ21!s3$Q2<O2S3kO2S3lp,3HS8!#`a'@8S3m!#DH$DO2S3nQ1u!%Gv$tt!sy&3AQ!$_H,3o!s=&23!s=+!#K+'!sL'!#K,%S3!te+!#K0'!so,q!#K4$!si&2oO2S3rO2S3sO2S3tO2g01@X!sE&!#BJ%m!tB,2KO2S3u!t~$g01B2!sP'!t?+!#n,$7O1S3vO1S3wO1S3x!vt,2S3y!uW$!s7&Q1FQ2nO1S3zO2S3{!tP$CN!tP0!t~,3!ul$7!su-!u\'O2!t`$Dj!t`,!vh&DQ!$ZG-|!s:$8!tK,!#m|'!$\U+S3}O2S3~O2S40!u|,!s\+!w|$41!u|$S4!#5n%40Q4!#4sI25!|N%23!|NT24!|N922p+0!xb-!|N_27!|NN!um$g01FF!w?31WQ3\!#R=$3\Q1YO2O2S43!vn-!#G+%44!vh&!#4j%43Q4!#48I2:!vh&8!vhU9!vh:7p+026!vhi<!vhO3Q45g01G`!|c1uQ3_O2S46Q3FQ3_Q26Q!%Rn%:O1S47O2S48O2S49!|J$I:S4:!#K~'2:!#Ry$!%Pc32tO1S4;O1S4<!{Z$4=!s,%>Q!#LR$!$9}$g01JPS4?!#4\+4@Q22!tg&!s7%A!tu'nO2!u`+000S4Bg01KAS4CQ27Q2;O2S4DQ3F!sa$!u-$E!so';!#x\$1uQ2<!sl3F!sK'!sY$Gg01KiS4Hg01LES4I!t&%f1O3pB0000i2E2Ha!vw$ES4JQ4GQ4H!si'!t'/!sF$KQ!tl%!vf%LQ!ta+47!ta+48!ta3M!s|&!tL%47!tL,!tF'N!tF0!sh0!sF$OQ4?!{h,P!va'\O2Q!vo+44!tF3Q!s\$!#460R!sb'!#5<+4S!sk-1!sk3TQ4?!#7y14U!v?'!#9k'!s7'!sE$V!t2'u!ss3Wp-0!#:t$LiS4Xg01MIS4YO1g01N5S4ZQ!s3'US4[Q1Jf!to$\g01O3S4]Q1J!sE$OQS4^g01P5S4_!s;'P`S4`g01Q?S4aQ4ag01Q_S4bg01R?S4cQ!sQ&Q4`Q!sG$Q!sB%cS4d!sB:SGS4e!u#%T2S4fQ1JQ1uO2S4gg01TUS4hg01U<S4i!sA$3O2S4jO4g01U_S4kO7S4lg01V?S4m!t27f3O6S4nO7S4oQ2UQ4aO1Q4lO8g01V!u$-bO2S4pg01WEf0f2Q3UQ1yg01X7S4qO2S4rQ1I!s9&Wf0f2O2Q4qO3dg01YC!u,%f1O3O4S4si2F4__ffpB212Fi2G8__varmap!s8$Gi2H5__wi!#vu$Hi2I4__x1!zk$Ii2J4__p!s4%JS4t!xA%Q1NQ3E!wu%u!xn%!s3%v!{0-I!s+$JS4wf0Q21!#]&&4>O2S4x!#A;$4yp,1Sp+01nO3i2K7__arith!tZ$Ki2L6__sat9!s6$Li2M7!s6$1!#[9$Mi2N!s7&1!s7$Ni2O!s7&2!s7$Oi2P!s7&3!s7$Pi2Q!s7&4!s7$Qi2R!s7&5!s7$Ri2S!s7&6!s7$SQ4@Q4BQ4DQ4FQ4JQ4KQ4LQ4MQ4NQ4OQ4PQ4QQ4RQ4T!#37%1`O2S4z!#37+1`!#4r+6!sH,{!|@3|!#3B/1`!#3B4}!#3B0{!#3B2~Q4UQ!}0'Q4X!|q$Q!|y&Q4\Q!|e&Q4^!z`7Q!|G9Q4nQ!|E9Q!|@'YbS5!tB%jQ!|I%4>O2O3S51Q!|F$ZES52!s>$!sD$27O2S53Q10Q2:O1O3S54O4Q!|T$55O7S56!|1,!tI>Q!t-$Q!t%%53Q1<O3S57!sq&O8Q4pQ4s!{c%!{W%!{N%!{F%!{>%!{;+f1!zg%f0!ze%58!ze%59O2S5:!sC&1!sC&;!wF3!{X&f0Q22!{>&20O!z7%K!{%%!zv%!zk%!z`%!zU%!zJ%!z?%!z4%i2T!zE&7!s7$Ti2U!s7&8!s7$UO:Q1NQ!%hK$4xg01ZhS5<Q3P!#7J$AQ21g01\3S5=!s;$p,1S!#7c$4>!#5/$5>O2!sQ'!si%]>S5?!si0Q23Q!s9&!#>j+3f!#G7%2S5@!s~&!ss%O2Q!#?J-;!%m%$!#>w%o!#P0$!|^N!{3x!ye?!#8E%cO2S5AQ4hQ4j!yb&Q4nO7S5B!zUI4g!{]%^LS5C!zZ$C!|+01^!|+%D!s6'`!s6%E!zxY!~o$cf0O2f!w[$!#AO&1GQ1Gf1!t=$S5G!#4#$5H!zu:3k!#G%$,3HspO3S5I!zzY!xPOzQ4|Q4}Q!#4i~!#4i=!wX$hQ!#4''O7S5J!#4$I!tw$5EQ5AO3!sk$!#3}^f0!%s`&5K!},'H!zG$!#3m<3j!wv2L!wvY!s+$T!s+$!#3\/23!%wx%2S5MQ!#3b1Q!#3]%Q1a!#DA%c!#3\%N!#3\,5MQ!#3W25@!sY%!sN%!#O?$!#M3$!#M0$>Q1gQ1!&$e$hO1S5O!&,#$5PO2g01^oS5QQ2`O1S5!%_O&!sd92EO1S5S!sd&TO2Q5Q!#N^$1!s^@3eO1S5U!s^&V!s^$!#[#+1S5W!se@1RO1S5X!se&Y!se&_O1S5Z!s_A2Q2!&:`$5[!sd&\!sd&aO1S5]!udA9O1S5^!s_&_!s_&c!u+,`!tKASO1S5a!se&b!se&2O1S5c!s_=3x!sW&d!sW%2jO1S5e!v}ACO1S5f!s_&gO2Q!x6?3g!sO&h!t0&xO1S5i!uBA1!x2$O1S5j!sd&k!sd&|O1S5l!sdC1R!sd%m!sd&n!sd%1GQ1GQ4{!#UX&O2S5oQ2qO2S5pO1S5qO3!s|827!so&r!so&!x|$sO!%oU1!s$'!#X0IA!#X0%?!#X0T@!#X09>p+02=!#X0hC!#X0Jp+027!vV0@Q5P!y-:AQ!~$CAQ!}j%W!sA8!}F$Z!sA8!|{$]!sA8!|]$`!sA8!|9$c!sA8!{{$e!sA8g!uU=!{O$i!sA8!{+$l!sA8!za$!z>3AQ!z0%!z$>!so1B!v|DB!v|=B!v|=B!v|=B!v|=B!v|=B!v|=B!v|=B!v|=B!v|=B!v|:B!v|A!}|JE!}|&C!}|UD!}|:Bp!~|%!}|gG!#c-M!v;/D!y`DE!y`=E!y`=E!y`=E!y`=E!y`=E!y`=E!y`=E!y`=E!y`=E!y`:E!y`C!sm1F!vX=F!vX=F!vX=F!vX=F!vX=F!vX=F!vX=F!vX=F!vX=F!vX:F!vX?!}8JI!}8&G!}8UH!}8:F!xD%!}8hK!}8ZH!y<=I!y<=I!y<=I!y<=I!y<=I!y<=I!y<=I!y<=I!y<=I!y<:I!y<A!sk1J!v;=J!v;=J!v;=J!v;=J!v;=J!v;=J!v;=J!v;=J!v;:J!v;=!|OJM!|O&K!|OUL!|O:J!w}%!|OhO!|OZL!xw=M!xw=M!xw=M!xw=M!xw=M!xw=M!xw=M!xw=M!xw:M!xw?!si1N!uv=N!uv=N!uv=N!uv=N!uv=N!uv=N!uv=N!uv:N!uv;!{mJQ!{m&O!{mUP!{m:N!w^%!{mhS!{mZP!xZ=Q!xZ=Q!xZ=Q!xZ=Q!xZ=Q!xZ=Q!xZ=Q!xZ:Q!xZ=!sg1R!uY=R!uY=R!uY=R!uY=R!uY=R!uY=R!uY:R!uY9!{3JU!{3&S!{3UT!{3:R!w?%!{3hW!{3ZT!x==U!x==U!x==U!x==U!x==U!x==U!x=:U!x=;!se1V!u<=V!u<=V!u<=V!u<=V!u<=V!u<:V!u<7!zQJY!zQ&W!zQUX!zQ:V!vx%!zQh[!zQZX!wx=Y!wx=Y!wx=Y!wx=Y!wx=Y!wx:Y!wx9!sc1Z!tw=Z!tw=Z!tw=Z!tw=Z!tw:Z!tw5!yoJ]!yo&[!yoU\!yo:Z!vY%!yoh_!yoZ\!w[=]!w[=]!w[=]!w[=]!w[:]!w[7!sa1^!tZ=^!tZ=^!tZ=^!tZ:^!tZ3!y5Ja!y5&_!y5U`!y5:^!v:%!y5hc!y5Z`!w>=a!w>=a!w>=a!w>:a!w>5!s_1b!t==b!t==b!t=:b!t=1!xSJe!xS&c!xSUd!xS:b!us%!xShg!xSZd!vy=e!vy=e!vy:e!vy3!s]1f!sx=f!sx:f!sx/!wqJi!wq&g!wqUh!wq:f!uT%!wqhk!wqZh!v\=i!v\:i!v\1!s[1j!s[:j!s[,!w7Jm!w7&k!w7Ul!w7:j!x7&!w7go!w7Zl!v?:m!v?,p,3Hcfg01`9!ub%3me!$_F%!&AW/!uf$Q1c!%ht$3lQ1!&{_'!'8B'cO2S5tQ1cO3S5u!uK$]!sw%Q!s=+vQ!$0K+5Q5tO2!$a+&!$;l$S5wO2S5x!sJ'?!sJ$S5y!$aS+!tf&O2S5zO2S5{O2S5|O2S5}O2S5~!xbI32!xb%30!xbT31!xb:op+02n!xbh34!xbN3lQ5~Q1NQ5uQ5}!uvJ6!uv&4!uvU5!uv933!vv&!uvg8!uvN!um&NQ5vQ5|!uvJ!$^=%3!$^=T3!$^=937!vv&!uvg!$^=N!um&NQ5xQ5{!uvJ>!uv&<!uvU=!uv:;!vv&!uvg!%}'N!um$g01aQQ!$jl'28O1S60!$:5+2S61Q21!s7+Q5^O2S62O2g01c!ur%!$al'c!s[,3Q3F!s7+!uR$!$a>&!%Zu$3vO1S64!$iw'65O1S66O2S67O2S68!sf0!$l;,6!$bS$dW!u',1!&L`-!'KN1!$k2'wO1!s$;S6:Q3aO2S6;Q!$o\'3a!$oV%1G!$mQ+!uX,!#@v$!$ck31!%]V311!tJB<O2S6=!x7$!$hs$a!$^A$6>!$hs$6?O2S6@O2p+01i!$s%'3!%zk-g01f9S6Ag01fZS6Bg01ghS6C!sQ&Ag01i4S6Dp+03Cg01j>!$Se$j[S6E!%e1$SQ!s0$Q2`!s/&1_!s/&!ut+!s>&u!s/%!zR$!s:'H!sR'i!sR0!x/+!sa1!s/7GQ5oQ2jO2S6F!s:&5p!sC1`O2S6G!s`33!tv+8!tJ1a!sP,4XQ1JO1O3!s$IS6Hg01k;S6IO3S6Jg01lHS6K!}m0@p+03?!}b$p,2BCO6g01m\S6LO4S6MO3S6Ng01nfS6OQ1|g0204S6Pg020fS6!#cv$1!zz4!s%~!s%c2:!{,=!s$sS6RO1S6SO1S6!'V0'S6UO1S6Vg0224S6Wg023BS6X!&Sa0!s%^36O1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qQ6QQ2w!#5<$rO4S6sQ6EQ6BQ!yW$Q6PQ!yM,!yP$6TO1S6t!v<'uO1S6vQ!sb%w!sb=2Q!sZ,xO1S6y!sZ&z!t>@!s`%!wY${O1S6|!sj'}O1S6~!sj%70!tF@!sZ'7!s'$2!sZ&3!u^C{O1S7!#8{%S75O1S76!sb&7!t>?!sZ,8O1S79!sZ&:!u^C!tD%RO1S7;O1S7<O1S7=!sr'>O1S7?!sr&@!tN@!sZ+AO1S7B!sZ&C!ufB!t>%D!sb'EO1S7F!sb&G!t>@!sZ+HO1S7I!sZ&J!xFE!u^%KO1S7L!sj'MO1S7N!sj&O!tF@!sZ+PO1S7Q!sZ&R!u^C!t>$!%s?%S7TO1S7U!sb&V!t>@!sZ+WO1S7X!sZ&Y!sZ%g024PQ6qQ2}Q2lQ!#3#7!}%$7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O4S7a!tV:2Q!&d}%7bO1S7cQ!sU%dQ4XQ6BO1O3S7eO3S7fO3S7gO3S7hO3S7iO3S7jO3S7kO3S7lO3S7mO3S7nO3S7oO3S7pO3S7qO3S7rO3S7sO3S7tQ4?!#>Y'7!$p+%!#@D$7vQ!$v,'6>O!$lk07w!$^tB!$^nq!$k#K!$lE02wO2S7xO3S7yQ4h!s<&6UO2!$^;V!$js,!t#%z!sq$!#G=,!$js537O3S7{!$^&$i2V!$j5$2!$j5$Vi2W!s7&!$s=$Wi2X!s7%3!$s=$Xi2Y!s7&!$s=$Yi2Z!s7&!$s=$Zi2[!s7&!$l+$[i2\!s7&!$s=$\i2]!s7&!$s=$]i2^!s7&!$s=$^i2_!s7&!$l/$_Q21g025^S7|Q6MQ6rO2S7}Q!s4&VO2O2eQ!#D9+!s<$sO4eQ6A!{>$NQ6wQ7sQ7uQ!yC~!yCa!y&0u!y&_7z!sg$!xx5Q!xh'!x]%!xR%!xG%!x<%!x1%!w~%!ws%!wh%!w]%!wR+Q!wB,v!wB8w!wB1zQ7r!wB~!wBrx!wBcx!wB~!wB/y!wB8z!wB070Q7q!wB~!wBr}!wBc}!wB~!wB/~!wB770!wB13Q7p!wB~!wBq71!wBb71!wB~!wB-72!wB83!wB17Q7o!wB~!wBr5!wBc5!wB~!wB/6!wB87!wB1:Q7n!wB~!wBr8!wBc8!wB~!wB/9!wB8:!wB1@Q7m!wB~!wBr>!wBc>!wB~!wB/?!wB8@!wB1CQ7l!wB~!wBrA!wBcA!wB~!wB/B!wB8C!wB1GQ7k!wB~!wBrE!wBcE!wB~!wB/F!wB8G!wB1JQ7j!wB~!wBrH!wBcH!wB~!wB/I!wB8J!wB1OQ7i!wB~!wBrM!wBcM!wB~!wB/N!wB8O!wB1RQ7h!wB~!wBrP!wBcP!wB~!wB/Q!wB8R!wB1VQ7g!wB~!wBrT!wBcT!wB~!wB/U!wB8V!wB1YQ7f!wB~!wBrW!wBcW!wB~!wB/X!wB8Y!wB1aQ7eg026h!sK+!$%Y&Q1Hf0Q!&6&$1H!s+$!&^g$Hf0O3!uR$D!w|_!wyC!#j$?!%NA1!$1~$O2S7~O3S80g0288S81Q80!wr&!wpA!uT-Gf0!sv-82Q8!$2;$12If0p,1KO1!wof3mQ1H!%\1%3BQ2Dg028_S83!'Q^$84O2S85O2S86O2g029?Q1HQ86g029bS87!$2`+1HO2S88Q3F!sH%O2S89!$EY$!s<+!t6-!#ot$8:O2S8;O2S8<!t-$:MS8=Q88Q89!s+$<g02;6!s1$8Q3Up-0Q88O2O3g02;\S8>!vJ$J!t-$Jf!%]k$3!s4%Q1Jg02<AS8?Q3Ff1f0O2O1i2`1y!sM$`!sS%S8@!y{%!&?2&HO2Q86Q8;g02<_S8A!t1&!s%/26!t=/!s19!sJ$!tj$U!tY%=ES8B!tg+=hS8CQ26!tg&4O2i2a1m!sc$ai2b1n!s1$bQ27!vS$!tk$27O2S8DQ85Q8:Q!ti83B!tiE3B!ti/Q!td'Q8CQ3B!t_,!tZ%!tU'DQ2D!tU'DO2Q84Q2Kg02>LS8Eg02?1S8F!tV,83Q8!tN;8F!tH'3!&k}$!wQ'GQ2lQ2K!t5'KO2O<OBOBO<O6!~BICQ27Q8:O2!%dZ+!s4$!%dZ$8;O!#vb/!%dL/8:!%dL2!%dI/!sb0!sC$!#3VX!%VjP!#4+?3Q!%\=-S8H!sVA!%W?$!#4Y+!#}b&!'aZ$O1O1S8I!#9L'S8JO7!#:6+!%^8VgQ4h!#5Q+S8K!sVA80g02?PS8L!%eT,0Q1!%fL$8M!#;5&!#;7C!uW$!$=d$7f0O2S8N!%X^$8IO2S8O!#4E$!%]f&f1!#6g-PO2S8QQ3FQ8PQ48O2!#;l0!#6z$p,2HKO2!#7#di2c!#xa%!#zJ$ci2d!s7&!#zJ$dO4O3O6O8Q1dQ4Z!+@Q$8RQ8RQ1!$U3$?Q8RO1g02@7!#<&%BQ5QQ23Q7|Q!$>6$DQ6JQ!$:b1Ap+03@!$:b-Q6LO4S8SQ6qO2Q2}O2O1Q2lO4g02A=S8TQ8R!~y$!$Rz$Jg02A_f0O1Q7|Q8SQ7`O2O3O2i2e2bs!wP$e!#>75a!#>70!$&T'!#BX~!#BX;!%`q<8JO7S8U!#BwH80!#Bw,b!#BwX1Nf1Q8OO2S8VQ21Q8P!sq$!#C%4!%uS%7p,1KO2S8W!zP,3S8X!zSeQ21!#CB&`O2!s1'c!#CM7dO4eg02B\S8Y!xA%O2O6!s$Cg02C=S8Z!sq/!$0z%sQ7tO3O4S8[eQ8[g02DJ!s?$!tF'BQ8SO!$9,&7d!s/'!$1c&!$2h&Q!$3M'!$4:'!$4w'!$5l'!$6Q'!$7>'!$7{'!$8x'!$9]'!$:J'!$;/+!$;|'!$<a's!{5'!$EAE8\f0O4Q!u}+BQ8SQ8\O4S8]eQ8]g02E^S8^!$\y-3EQ5PO2S8_!$km63EQ5TO2S8`!%M=-S8a!sN6VO2S8bQ5WO3S8c!sG6YO2S8dQ5ZO3S8e!sG6\O2S8fQ5]O3S8g!sG6_O2S8hQ5`O3S8i!sG6bO2S8jQ5cO3S8k!sG6dO2S8lQ5eO3S8m!sG6gO2S8n!v&$S8o!sG6hO2S8pQ5iO3S8q!sG6kO2S8rQ5lO3S8s!sG6nO2S8tQ5qO3S8u!sG6rO2S8vQ5sO3S8wQ4HO2S8xO2S8yO2S8zO2S8{O2S8|O2S8}O2S8~O2S90O2S91O2S92O2S93O2ftQ8^Q8aQ93fp!s1$cQ92fl!s1$eQ91fh!s1$gQ90fd!s1$iQ8~f`!s1$kQ8}f\!s1$mQ8|fX!s1$oQ8{fT!s1$qQ8zfP!s1$sQ8yfL!s1$uQ8xfH!s1$wQ4HfGQ1mO4!s$;!uv,8_Q5Q!#9[+E!#9[5Bp+03A!#9[494Q6XQ7ZO1S95O2O1S96!{3/!z~$Q7|Q!sO&^O1S97O2!%UK08b!sL02aQ7_O1S98O1S99!sT4d!sT3!s%;!sg%:O1S9;O1S9<O1S9=O1S9>O1S9?O1S9@O1S9AO1S9BO1S9C!t<4f!t<6!sR%DO1S9EO1S9F!s\4h!s\0!tR%G!sL4j!sL-WQ!$J\$31O!ya$H!sT4l!sT62!&_T$9I!sT4nQ!wQ2p!se-r!sU4r!t'7{!t'%J!sT4t!uU1!vh$K!sL4v!xk1[O1S9L!sL&4HO2!s$;S9MeQ9Meg02F9Q94!zT&Eg02GGS9N!#@B$GgS9OO2S9Pg02I5S9QQ1JQ9OQ5OQ95O4Q6EQ9PQ!s=,SQ97!s=6UQ99!s=6XQ9C!s=6[Q9F!s=6^Q9G!s=6aQ9H!s=53xQ9I!sT6f!u-83gQ6r!sT6jQ9J!s=6mQ9K!s=527Q9LO4Q4XQ9P!#:s>S9RO3S9SeQ9SQ8^Q1NQ22Q3Fp,!+-e;!s%~!s%B3!+%x0!s$6S9T!sIC!s$AS9UO1S9VO2S9W!$w0%!#K9&2`O2S9XQ3FQ2`Q!sJ%YO2S9Z!sM01_O2S9[Q3FQ1_!sM&\O2S9]!sM0!$dO,9^Q3F!$`C,6O2S9!sl$`!t$1uO2S9a!#Rs%!wd%65!u,%bO2S9cO2S9d!sZ&!&wD,!sD%eO2S9f!sD&!#Z{'!sB%gO2S9h!to1!$gw+9i!to$!$a`&1LO2S9jO2S9kQ1NQ68Q1NQ!tG+!tp29U!tp%lO2S9mO2S9n!sL$n!t<06FO2S9oQ3FQ6FQ!sS%pO2S9q!sM05!s:$rQ3FQ5p!sM&sO2S9t!st1GO2S9u!st$G!sM&vO2S9w!tr3!wf%xO2S9y!sB&!&Lt'1FQ9TO1S9zO2S9{O2S9|!sJ'S!sJ$!&U:6!#TN$2sO1S9}O1S9~O1S:!&UO%S:1O2S:2O2S:!$kQ&7v!sr$a!tZ%:4O2S:5!vA&4HO2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2S:?O2S:@O2S:AO2S:BO2S:CO2S:DO2S:EO2S:FO2S:GO2Q8^Q22Q9W!#e__4tQ4wf0Q!&Bb'3:O3S:H!#L@e!#lD~!#lDb4jQ8L!#PK%!x$%I!#Y$&:J!#lJR3Ff1!sl$!#PF82!vx0K!vxeO4Q8^Q9ZQ:G!s/$XQ9Y!w4b!s%+Q!#c^-6EQ4Yg02IUS:Lg02JAS:M!#=h$JjS:NQ1JQ2!'rw$O2S:OQ!sD$Q!s?&cO2S:P!s4'bO2S:QO3S:RO3g02KSS:SO2!xR'O3S:T!xW'g02L?S:U!ss$!s+,g02L]S:V!xC$f4Q!&P=$3O2S:WO4f2Q!sA&O4f1Q!sd4!sU&!}X$Xf4!sS-!s2:O4S:Y!#azv!$K#%!~c$ZQ4hQ!&PY%!vA$[!zF+\Q!&PO96O6O7S:]!{Q,!tjs3DO2S:^!tj,3e!#c&+:_!tg;7O6S:`O7S:a!tj~AO2S:b!vV-!,1}%2S:c!tr+d!tr;8O6S:eO7S:f!tr[l!t&;9O6S:gO7S:h!t&C!tL/!#fND!$`L':cO3S:i!#^&'!s$'!#4_@i2f4__x!#la$fi2g4__x!#wm$gi2h4__x4!s4$h!#51$i2i4__p!sV%ii2j4__p!sV%ji2k4__p!sV%k!#3A;!#=d$6:f3O2!}&%j!s:&3D!s:$6O2S:k!s:'A!s:$8O2S:l!#>H'!~9%mf!|7$n!sQ,5O2S:o!s=%p!#Cf&3f5!sz%q!#n,0!s+8!#7F&f!s+$g!s+$h!#7X$!s+$!'Z}$j!s+$kf0Q4yQ3tQ3~Q6@Q3a!&_G,!&^L%p,1Sf?p+01Mp!'a_%3:!&qf$O=S:r!#8Bd!#8-j!wn4!#84%Q:L!#7d/3!wB$sQ!#8>&M;S:t!s1&dS:uQ!#s2%!#8,&lO2S:vO3S:wQ:RO3O3Q!#8,2x!#=^'!#7B4!#7{&5Q:X!#7qK!xv$yf5!sS-3!s2-5!#7q0z!#7qY:\Q!#5&${!#36Y:_Q!#3w$|!sg[g!#tYX!xX$:cg02NMS:}Q!#6A'2KO2S:~!#6>&4O2S;0O3S;1!&L1$:^!$%p'!tFV7~Q4hQ;!$&\+!#6'8:O6S;2O7O7O7S;3!#73\55O7S;4!v{[!#8x;;O6S;!t&$!#E'I:iQ8LQ!#Dx'!#7DJ!#7<$!#74$!#7+$i2l4__x5!s4$l!#EE%B012i!#7&$!#6z$i2m4__p!sL%m!~CB!#76'4O2!|G$;7!#76+4O2f7O2S;8Q1Nf9!s?&23f!&|=$Kf4O2!'K'7!s`$:!#[P%;!s_$:m!sb+4>O2!&R,&;:!sC$of=O2S;;Q3FQ:q!#G[0!#7STl!#7Y:!s+$mf0Q3tQ3rQ3o!#7b6d!#7kM?S;<!#7kd!#I/%]Q:F!s/$[Q9\!#M=~!#M=<!&]VNQ5D!$:SW!&\l&5G!$:S7!&\E/!#Pr~!#Prs!&[`JD!~m2!v[OKQ3FQ5G!#Pe9Q!&[&/!zLa`Q:E!s/$^Q9_!#~O~!#~OS!#J&ExO2!$0^/Q4n!$/g-l!#~LQQ21Q3x!&do&Q!&tx6f0Q3{!#`~'p+01RO3!wSe!$&h~!$&hU!$4BK3z!$&X+7!#YrT66!#Pf+;=!$'BT21f0!tR%2!#Y}$66O2S;>!w~9y!w~u!|S&dQ:D!s/$aQ9cg02O!tq$21g02O^!s1+PSO3Q1uO4S;?Q3Ug02Q8g02Q^O2S;@O4S;A!sk$fQ:CQ8^Q3MQ9e!#`mg!'`9+!#g>';B!s9$!'Xh$!{%~!{%K!#@OB!#Kr5g02RD!s-&m!s-%SNQ17O1!#K_'34O2O3!#LI&!#]8'v!s/'t!s+$!#L=$DO2S;CQ:PO3!s?&;CQ:Q!#q#+!#LA1!#L>E2!#Kq%!zT$DO4f7!sG'yf7!#Kf-!#LU=7O2!sR/!#LR/7Q:XO4O4!#LJ]g!}n/!#LGR;2!sdF!~k?;0Q81!#Kq&}Q!$AX%i!wV$8O2S;EO3Q7~O3!#8/&!#\Fu!#\;/7O2S;F!#4B'G!#N9];FQ!#Mh4;5!#6$0!#;Ymg!u=-h!#6V'!#LM:<O6S;H!tY]!s|9=O6S;I!#8OF;E!#9-5!tQP;G!tT;>O6!#:+V9bO2S;J!#N~3!#O&V!s+$li2n4__x!'iZ$ni2o4__x!'ib$o!#:l%B!#O>2!s+$mi2p4__p!s`%p!#5vJ!#OM'6!#O9$!#OJ+6O2S;Kf9O2Q1IQ1Jf4!'L\'f5O!'LU/!#_P+4!sh+23f4!#Os%5!#Os'f<O2!$Hf,f8O2f>!s7$f@Q3Ff5f8!sG-3Af7O2fB!#=A$7!w4$!#OcC!#OoN!+3H$o!#>-$!s+$!#O{5!s+$p!#P%%MQ4yQ3s!#P+4p,1S!#}k+!#P952MC!#P:,Q!#P?0mc!#PE%D!#<Dd!#?G%hQ:BQ8^Q88Q9g!#D[~!#D[R8H!#HB08K!#HBR8Nf1O2Q8Q!#C;721p,1K!$Ol$;L!$G],!vye!ve~!ve=!$KeM8LQ!#4;,!vsN8VQ!$Rj$9!$KS7Q!$K7f!zV&kQ:!#F2$iQ9j!#PL~!#PLu60!#PLt60!#PLB62!$0['fA!#PI~!#PI~!#PIf5^!#PI_1L!$Tb]21f0!tO%!#PF%1L!$'E961!wur!|G%68Q:@!s/$3Q67!#MQd!x4qo!#B7:4O6S;M!|3W!#@u$!#@I+NQ4u!'Q&$!|56!#=S$f0Q69Q67!%tF'f@O4!wGe!w3~!w3X!|X<;=O7Q!w40!#XqK!w45!{]$3Ff0!#Yj$2!wB$!#Xw6!wB03!wBr!#X}+?Q!#X;%nQ:>!#Y1&mQ;?Q!#XX$N!sC'=Q!s2&qQ:<!s/$oQ9!%QB~!%QBd!#jU%!'I$,57Q7~O3S;O!%dx3iO2S;PO3S;QO3S;R!#gUW:!#k2%!%|i%3f1!t#&SO2S;!%'88!$9Af!#9r~!#9r<o!wMI;R!#OA,lO2S;U!v{W4uQ3FQ;T!sj$!vf7!$@{e!{~&tQ:;!s/$rQ9s!{I~!{Iq!{;6pO2O3S;VO3S;W!{8lpO2S;XO2S;Y!{8~!{8~!{8dWQ8LQ!{,`Y!{,~!{,'wQ::!s/$uQ9v!#g=mQ!#X<1!$2q-!$1UC!$16D!$0oD!$,}D!$,^D;!|pY:iO3S;Z!#]23!#]-X!#>e/B!#\j2!w=B;7Q;8Q;9Q;:Q;;!}^0:qO2S;[!$'\~Q!$&hf!zSk!zM1!$KG'Q!$IoD!$HMD!$G'D!$EYD!$Dwl;Z!#4%1!z?`!z97!vu<jQ:kQ:lQ:nQ:pQ3FQ;[!#4s0!yzU!yt6Q!$BEf!#5W%yQ:9!#FR&x!#FR&!s7$|Q:8Q8^Q46Q9{!#x%g49Q3_p+01F!#VK~!#VK~!#VK]8LQ!%3&,!#6WI!#l`-z!#VC]3Ff0!%35%!$Zb%z!#VC946!wjo!ya%:3Q:7!ya$SQ:2!#_a~!#_ao!$Ul%!$1#nD!$1#C~!#lG++01M!$1#~!$1#~!$1#g}!#_\_:1O2S;\!#__`!tR$!|B&:1!|B:3|!w{u!|H&5Q:6Q8^Q7vQ:4!|H~!|HrZ!#h{s:!#h{C@Q3af?!$2=~!$2=k!$W-2!$V{%Q:w!$1;%!$15MW!$VA/6!$VMA;D!sI06Q:y!s,%!sJ%X!sD/!$0|^e!$,c]4j!$0-%:~!%Wi&!$+X$8O2S;]Q:[!$4R%!#30'6<!$+r+:g!$'-^2!{?B[Q8LQ;]!#4E5!#9ns!uj%R!uP,;5!$0\~!$0\$2!%uz+Q!$0A];GQ;I!sd-:J!#Omg!%Vs$!#Os<B!$,WLNf6!$+^+0!&e$'f2f!+eS&6<!$,o$!$+T$9Q3Ff6f!'#,';Kf;!$,#-6O2f=!s7%:of?!#9&$5!$UMh!$+\$!$+VG4yQ3~Q68Q6?Q6;!&hv,!$+\8!+XO'af?f@!$+S&!$Ub'A!#6Jd!#Jk%nQ4HQ;N!%=R?!s$1Q!%%_,g02SlS;^!%=b%F!%=b5!%=g%!%=b3;_Q6pO2S;!+?9%;!%/9$!%/Z1;^Q;_Q7ZO2S;a!sO&a!sO>[O2S;b!sO&b!sO>\O2S;c!sO&c!#o7%!sO7]O2S;d!sO&dQ9b!sO;^O2S;e!sO&e!sO>_O2S;f!sO&f!sO=98O2S;g!sO&g!#zL$!sO8:O2S;h!sO&h!uC=9;O2S;i!sO&i!tI><O2S;j!sO&jQ9l!sO;=O2S;k!sO&k!sO>>O2S;l!sO&l!sO>?O2S;m!sO&m!sO>@O2S;n!sO&n!sO>AO2S;o!sO&o!y'=9BO2S;p!sO&p!#O@$!sO8DO2S;q!sO&qQ:1!sO;EO2S;r!sO&r!tI=2aQ9EO1S;sO2S;t!sW&t!uK'!%@M>!s$1S;ueQ;ueg02U6Q;_Q6EQ9NQ8FQ1JO2S;vQ9Q!s4%Q6pQ9VO4S;wQ6EQ!s@/7Z!s@&x!s@4[!s@&y!s@4\Q66O4S;z!s@4]Q9bO4S;{!s@4^!s@&|!s@4_!s@&}!s@398Q1LO4S;~!s@4:!tP%<0!s@4;!st%<1!s@4<Q9lO4S<2!s@4=!s@&3!s@4>!s@&4!s@4?!s@&5!s@4@!s@&6!s@4A!vp%<7!s@4BQ9zO4S<8!s@4DQ:1O4S<9!s@4E!st&:!s@3;s!tP&;Q4XQ;vO1S<<O3!s$IS<=O2S<>eQ<>Q8^Q!#Iu'1u!#8>2Ep+03D!#8>+Q2bf0O8S<!#<i$Q<?Q!,W3%<@pB!-Q}$N!swQ!%1e$!s|%A!s|&A!s|+!,N%$3S<C!t#Tc!sz%D!sz&D!,9b%S<E!sz'F!szTk!sz%!,Zi%<GQ1FQ3HO1S<!~2$S<I!t&'J!t&Tl!t&%K!t&&K!uz+L!sz'M!szS33!sz%N!sz&N!#9m%!sw'O!swT4!sw%P!sw&P!ts+Q!sz'R!%?M$<SO2S<TO2S<UO2S<VO2S<WO2!$YL$VES<X!t5$f0O2Q<@epB!%rt$^Q<CQ<WQ1JQ<X!tR$!sH%B!sH/FQ<V!so%Wc!tq$!sJ%E!sJ/JQ<U!sJ%Y0!u8$!sJ%I!sJ/MQ<T!t8&,2B!tZ&L!sH/OQ<S!sl%ZN!v5<f0O6!sZ-RQ4H!s|%g02\9!$/U%!t&$Q!t&'!#C$2!wO2g02]RS<Y!#Bi%H!#Bi5!tS3!#Bi&<Z!}[%3S<[!wl&[!wl&!}X9<YQ<Z!}>-3S<\!s_&\!s_Gc!sZ%]!sZ&]!|v&!sZ@k!sZ%^!sZ&^Q!|N%!sZ@l!sZ%_!sZ&_!tjF!{f$3S<!#El%<`!{f0!sZ:4!sZ%!#Ew%<a!t61!#=S2S<beQ<beg02^]!wu&G!wu6!'0J$!wu4!#8#22bQ3J!s=6!-4\%!sB8cQ2o!s=6kQ<H!s=6l!sk833Q1!t]634!sT%!#9S32S<ceQ<cQ8^g02_lS<d!%i7%FQ<ZQ9Qg02a:S<eQ1yg02bFS<fQ6qQ2wQ2pO3S<gQ1|O4S<hO4S<iQ1NQ!sh3Q!sc$Q!s^+!%M,%1Q!-[6'<jO3S<kQ4qO4S<lO4S<m!spD<j!%Mw,1Q2uO1S<n!sx'oO3S<p!sx&!s'$r!sxEo!tj,!sp,sO3S<t!sp&uO4S<v!spEsQ1FQ4=O1S<wO3S<x!sf&yO4S<z!sfE!vD-!+u|$O1S<{O3S<|!sp&}O4S<~!spE{!vD04;O1S=!%Q,&=1O3S=2!sx%=3O4S=4!sxD=!'<Z,!sp,5O3S=6!sp&7O4S=8!spE5!%\;29}O1S=9O1S=!'3k%S=;O3S=<!t$&=O4S=>!t$E;!tr-!sp+?O3S=@!sp&AO4S=B!spE?!v^0!tj%!,t4%S=DO3S=E!sx&FO4S=G!sxED!tj-!sp+HO3S=I!sp&JO4S=K!spEHQ:!x0$L!s^&MO4S=N!s^D:!x0-!%W%'=OO3S=P!sp&QO4S=R!tPEO!v<09~O1S=!''Z&=TO3S=U!sx&VO4S=W!sxET!v<-!sp+XO3S=Y!sp&ZO4S=[!spEXQ2iO3S=\!s^&]O4S=^!#@d$=_O2S=`O2S=aO2S=bO2S=cO2S=dO2S=eO2S=fO2S=gO2S=hO2S=iO2S=jO2S=kO2S=lO2S=m!%X|%1Q1uQ2xO2S=nQ21Q2qQ4{O2!$9%~!$9%c!#cN$7y!#cF%S=o!#n#HS=p!$9/+!up%7zO2S=q!#n#4S=r!%[I/<O3S=s!#^edS=t!$A;~!$A;c;VQ!+f/[!$@o$;X!+r]E!vn%u!vne!/=B%!{,%3Q7|Q<ZQ6qO2S=v!'0H$=!s'$x!{C$3Q=vQ2p!+ga%O2eg02cRS=yQ<ZQ<gO2eQ1yp-0g02d]S=z!}M'hO3g02e:S={!}n-g02fDS=|!sL-S=}O4Q!sv%=}O2n01!,xo$20101eQ<ieQ8^Q<mQ=mQ!%n^$!}-&!+~C$<!}]$~!tm&!uQ&2w!s>%>!'`t$yg02faS>1!tY+5iQ2cO4Q4qO3S>2!}ua!yvY!$>c-!#mA8=o!#rrI!#rI$!uh%3O3S>4!zQ1!&;~J3EQ59O2S>5!w,$!,Be$3f1!t%&6!w'&!zg/f0!z^,2S>7!z^eQ8^Q>0Q>!wYa!wV3!#wa%!w[,!vw?7xQ4hQ>!%#U'!vZ:Q>0f0!ugeg02gaS>8!z[+2xQ2cQ!#5M~!#5Me!z;%7yQ5!z0$9!#5[US>:!#5^/23Q7z!,g}$!#5f8S>;Q!#5YfQ87g02i6S><!#Nd'2c!+t%%!'_y%27O2S>=Q8>!#Mm%><Q83!%7%$iP!s]+!sU'!&PR%!$|-&Q2cQ27Q8DO<!{,~!{,C~!w[$!{,E=!{,gO4S>>Q1=!#7%&xg02j2S>?Q1<f0O2S>@O2S>AQ3FQ>@Q23Q2x!vp$cO1S>BO2S>CO2!+l1$Rf1g02j\S>D!su+Q!sp%1O2S>EO2S>F!sp$EQ>CO2S>GO2S>HQ1NQ!s?+!t1%!x7%IO2O2S>JQ8=Q>FQ>G!sM3!&To-7O1S>KO2S>LO2Q8?Q>FO1Q!&Vr<8@!tV$E!xt&!tm%MQ>CQ>L!&T[8!&TP;!tU/3!t>'!s|$!&T[-23!&T[8S>N!ui$x!&SO&xO2Q>BQ>KQ8E!{-&!sk&!&TT>G!z}-S>OOBS>PO<O6f0O4Q>J!#;rb!#4F5!%:I-2O2f!{P+O4S>Q!$6Gv!&e%$!%l['!$,NAcQ8LQ>9!$-[5!$,+Vj!tIT51!tI+S>R!$+XHS>S!x^'!|Q%3f0!#Cg$>Tf1O2!$<i$23Q>T!|3&U!#Ay+f1f2!sI%2Q5;!|K%V!$&u4S>Wf0!}P&=O2p,1Sf;O3S>X!#3Wdi2q3Hx!#4H$qO2i2r2Hx!uQ$r!zg%O8!$%D,!#F--!#@=$Y!#DB,!#D7&Q!#D2-QQ=wO1g02kCS>ZQ1GQ<j!v?$O1!#DI%O2O2eQ!#FA/Q<kO4!#Fs%Q!#Fn+lO3!sN2!#Fd+lO3S>[!#Fd'>[!#Fd5m!#Fd$rQ=l!#Fd%!#Hp$=~!#:5$!#Fl&oO2S>\!#Fl0<j!s>&]!u[9~O1S>^!#Fo-_!#Fo~!#Fo\!#QzE>!,By'>`!#GDP!v@$aO3S>b!#GDU!#G9$!wZ%>6O2S>c!#GD+!t%$d!#GD5Q!#G7k]Q>_!#?0~!#?0@>3!wB$a!#?0C]!#?0fQ!#G2,=~Q2c!#YR~!#YRF>`!#FOJe!#X}+>c!#F?6fQ!#Xbf!#J8~!#J8i>4!#J8%g!#J8Wh!#J82>6!#J8@i!#J8h!#FA-=~Q!#F2$j!#F2+=~Q!#F&$k!#F&,Q!#E}'=~!#D+%l!#Es&kO2S>mO2S>nQ1NQ!s?+!sr%!#<f$!$$r$>pQ8=Q>lQ>m!sM3!#Ec$q!#Ec%l!#EcH>MQ>kQ>q!#EX_>NQ=~Q=~!#E#%=~!#E#'!#DF$r!#DF+p!#DFu!#D&x!#Xn$!#D&Pg!#D&4!#BgLsQ!#Bg3!#@2$t!#Bg0t!y#&uO2O2Q!#BO8vQ!#B;f!s+$q!#J\%!#B-6!#;1%Y!#?e&Q=v!#;/%w!#B6-!#?Y8>!x&$!#B1$o!ua$!#B1@p!#B16q!#B1=qO3S>x!#B1+x!#B15r!#B1$vQ=k!#B1/>\!#B10sO2S>y!#B11o!s>&z!uV9\O1S>{!#B1-|!#B1~!#B1~Q>b!#B1'}!#B1P!v@$~O3S?0!#B1bdO2S?1!#B1+sO2S?2!#B1~>zQ>|!#B1~!#B1Aa!wB$~!#B1Cz!#B1r>\!#B1~!#B1J}!#>HI?3!#B1+?1!#>85?4!#B1~!#B1~!#B1Sb!#B1$?5!#B1V?6!#B13d!#B1??7!#B1t>\!#B1$?8!#B1+>\!#B1$?9!#B17>\!#B1$?:!#AI%?9O2S?;O2S?<Q1NQ!s?+!sr%27O2S?=O2O2S?>Q8=Q?:Q?;!sM3>KO2S??!#B1$?:!#B1K?9Q??!#B1b>\Q>\!#ad&\!#B10?@!#B1'?>!#B1~!#B1pb!#B1S?5!#B1]?!wG+!#B1,oO2S?B!#B1/?B!y#&C!#B1<?D!#B1~!#B13w!#B1/sO2S?E!#B1-!#?Y9w!#B1+s!ua$!#B1@t!#B16u!#B1=uO3S?F!#B1'?F!#B15v!#B1$zQ=j!#B10y!#B10wO2S?G!#B11s!s>&H!uV9yO1S?I!#B1,?J!#B1~!#B1~Q?!':Y'?K!#B1P!v@$LO3S?M!#B1a?2O2S?N!#B1+!t%$O!#B1~?HQ?J!#B1~!#B1A~!wB$L!#B1B?H!#B1sy!#B1~!#B1I?!%pCIS?P!#B1,N!#>86Q!#B1~!#B1~!#B1R?0!#B1%R!#B1WS!#B12?2!#B1@T!#B1uy!#B1%U!#B1,y!#B1%V!#B18y!#B1%W!#B1&VO2S?XO2S?YQ1NQ!s?+!sr%!#<0$Z!#B1$[Q8=Q?WQ?X!sM3!#B1$\!#B1%W!#B1LVQ?\!#B1cyQ>y!#B1&y!#B11]!#B1+[!#B1~!#B1o!#S[$!#B1PR!#B1^^Q!#B14sO2S?_!#B10_!y#&`!#B1=a!#B1~!#B12?E!#B1/wO2S?b!#?d,!#?Y9?E!#B1+w!ua$!#B1@x!#B16y!#B1=yO3S?c!#B1+c!#B15z!#B1$~Q=i!#B1/?G!#B10{O2S?d!#B11w!s>&e!uV9GO1S?f!#B1-g!#B1~!#B1~Q?!%Hp&S?h!#B1P!v@$iO3S?j!#B1bOO2S?k!#B1+!t%$l!#B1~?eQ?g!#B1~!#B1@?L!wB$i!#B1Ce!#B1r?G!#B1~!#B1Jh!#>HJm!#B1,k!#>86n!#B1~!#B1~!#B1SM!#B1%o!#B1Wp!#B13O!#B1@q!#B1t?G!#B1%r!#B1+?G!#B1%s!#B17?G!#B1%t!#B1&sO2S?uO2S?vQ1NQ!s?+!sr%!#<0$w!#B1$xQ8=Q?tQ?u!sM3!#B1$y!#B1%t!#B1LsQ?y!#B1b?GQ?G!#B1%?G!#B11z!#B1+x!#B1~!#B1pM!#B1To!#B1^{Q!#B14wO2S?|!#B10|!y#&}!#B1=~!#B1~!#B13b!#B1/{O2S@0!#B1-!#?Y9b!#B1+{!ua$!#B1@|!#B16}!#B1=}O3S@1!#B1'@1!#B15~eQ8^Q=4Q=h!#B10d!#B1/=1O2S@2!#B11{!s>&3!uV9dO1S@4!#B1,@5!#B1~!#B1~Q?!'r_'@6!#B1O!v@%7O3S@8!#B1blO2S@9!#B1'!t%%:!#B1~@3Q@5!#B1~!#B1AiQ4hQ@7!#B1B@3!#B1sd!#B1~!#B1I@6!#>HI@;!#B1+@9!#>85@<!#B1~!#B1~!#B1Sj!#B1$@=!#B1V@>!#B13l!#B1?@?!#B1ud!#B1$@@!#B1,d!#B1$@A!#B18d!#B1$@B!#AI%@AO2S@CO2S@!sJ$!s?+!sr%27O2S@EO2O2S@FQ8=Q@BQ@C!sM3>KO2S@G!#B1$@B!#B1K@AQ@G!#B1cdQ?d!#B1&d!#B10@H!#B1'@F!#B1~!#B1p!$W3T@=!#B1]@IQ!#B14{O2S@J!#B1/@!+4c%@K!#B1<@L!#B1~!#B12@0!#B1-!#;/$M!#?d,!#?Y9@0!#B1'=!#Vq$!#B1?=2!#B15=3!#B1<=3O3S@N!#B1+N!#B14=4!#B1$8Q=g!#B1/@2!#B105O2S@O!#B10=1!s>&P!uV92O1S@Q!#B1-R!#B1~!#B1~Q@8!#B1'S!#B1P!v@$TO3S@U!#B1a@:O2S@V!#B1+!t%$W!#B1~@PQ@R!#B1~!#B1@@7!wB$T!#B1CP!#B1r@2!#B1~!#B1JS!#>HJX!#B1,V!#>86Y!#B1~!#B1~!#B1R@8!#B1%Z!#B1W[!#B12@:!#B1@\!#B1t@2!#B1%]!#B1+@2!#B1%^!#B17@2!#B1%_!#B1&^O2S@`O2S@aQ1NQ!s?+!sr%!#<0$b!#B1$cQ8=Q@_Q@`!sM3!#B1$d!#B1%_!#B1L^Q@d!#B1b@2Q@!/2w$J!#:,$!#B1-e!#B1+c!#B1~!#B1o!#S[$!#B1PZ!#B1^fQ!#B13!#@,$g!#B10g!y#&h!#B1=i!#B1~!#B13M!#B1/5O2S@j!#B1-!#?Y9M!#B1+5!ua$!#B1@6!#B167!#B1=7O3S@k!#B1+k!#B158!#B1$>Q=f!#B10O!#B10;O2S@l!#B115!s>&m!uV9OO1S@n!#B1-o!#B1~!#B1~Q@!&Id&S@p!#B1P!v@$!ut$r!#B1bWO2S@s!#B1+!t%$t!#B1~@mQ@o!#B1~!#B1AT!wB$q!#B1Cm!#B1sO!#B1~!#B1Jp!#>HJu!#B1,s!#>86v!#B1~!#B1~!#B1SU!#B1%w!#B1Wx!#B13W!#B1@y!#B1uO!#B1%z!#B1,O!#B1%{!#B18O!#B1%|!#B1&{O2S@}O2S@~Q1NQ!s?+!sr%27O2SA0O2O2SA1Q8=Q@|Q@}!sM3>KO2SA2!#B1%|!#B1L{QA2!#B1cOQ@O!#B1&O!#B10A3!#B1'A1!#B1~!#B1pU!#B1Tw!#B1]A4Q!#B145O2SA5!#B1/A5!y#&6!#B1<A7!#B1~!#B13j!#B1/;O2SA8!#B1-!#?Y9j!#B1+;!ua$!#B1@<!#B16=!#B1==O3SA9!#B1'A9!#B15>!#B1$BQ=e!#B10l!#B10?O2SA:!#B11;!s>&;!uV9lO1SA<!#B1,A=!#B1~!#B1~Q@r!#B1&A>!#B1P!v@$?O3SA@!#B1btO2SAA!#B1+!t%$B!#B1~A;QA=!#B1~!#B1AqQ4hQA?!#B1BA;!#B1sl!#B1~!#B1IA>!#>HIAC!#B1+AA!#>85AD!#B1~!#B1~!#B1Sr!#B1$AE!#B1VAF!#B13t!#B1?AG!#B1ul!#B1$AH!#B1,l!#B1$AI!#B18l!#B1$AJ!#AI%AIO2SAKO2SALQ1NQ!s?+!sr%!#<0$M!#B1$NQ8=QAJQAK!sM3!#B1$O!#B1$AJ!#B1KAIQAO!#B1clQ@l!#B1&l!#B11!%R;+AN!#B1~!#B1pr!#B1SAE!#B1^QQ!#B14;O2SAR!#B10!0\j$SAS!#B1=T!#B1~!#B12A8!#B1/?O2SAU!#?d,!#?Y9A8!#B1+?!ua$!#B1@@!#B16A!#B1=AO3SAV!#B1+V!#B15B!#B1$GQ=d!#B1/A:!#B10DO2SAW!#B11?!s>&X!uV9:O1SAY!#B1-Z!#B1~!#B1~QA@!#B1'[!#B1P!v@$\O3SA]!#B1aABO2SA^!#B1+!t%$_!#B1~AXQAZ!#B1~!#B1@A?!wB$\!#B1CX!#B1rA:!#B1~!#B1J[!#>HJ`!#B1,^!#>86a!#B1~!#B1~!#B1RA@!#B1%b!#B1Wc!#B12AB!#B1@d!#B1tA:!#B1%e!#B1+A:!#B1%f!#B17A:!#B1%g!#B1&fO2SAhO2SAiQ1NQ!s?+!sr%!#<0$j!#B1$kQ8=QAgQAh!sM3!#B1$l!#B1%g!#B1LfQAl!#B1bA:QA:!#B1%A:!#B11m!#B1+k!#B1~!#B1o!#S[$!#B1Pb!#B1^nQ!#B14?O2SAo!#B10o!y#&p!#B1=q!#B1~!#B13U!#B1/DO2SAr!#B1-!#?Y9U!#B1+D!ua$!#B1@E!#B16F!#B1=FO3SAs!#B1+s!#B15G!#B1$KQ=c!#B10W!#B10HO2SAt!#B11D!s>&u!uV9WO1SAv!#B1-w!#B1~!#B1~QA!&|z&SAx!#B1P!v@$yO3SAz!#B1b_O2SA{!#B1+!t%$|!#B1~AuQAw!#B1~!#B1A\!wB$y!#B1Cu!#B1sW!#B1~!#B1Jx!#>HJ}!#B1,{!#>86~!#B1~!#B1~!#B1S]!#B1$B0!#B1VB1!#B13_!#B1?B2!#B1uW!#B1$B3!#B1,W!#B1$B4!#B18W!#B1$B5!#AI%B4O2SB6O2SB7Q1NQ!s?+!sr%27O2SB8O2O2SB9Q8=QB5QB6!sM3>KO2SB:!#B1$B5!#B1KB4QB:!#B1cWQAW!#B1&W!#B10B;!#B1'B9!#B1~!#B1p]!#B1SB0!#B1]B<Q!#B14DO2SB=!#B1/B=!y#&>!#B1<B?!#B1~!#B13r!#B1/HO2SB@!#B1-!#?Y9r!#B1+H!ua$!#B1@I!#B16J!#B1=JO3SBA!#B1'BA!#B15K!#B1$NQ=b!#B10t!#B1/:1O2SBB!#B11H!s>&C!uV9tO1SBD!#B1,BE!#B1~!#B1~QAz!#B1&BF!#B1I;\O3SBG!#A~b|O2SBH!#A~'!w8%I!#A~~BCQBE!#A~~!#A~AyQ4hQ;!#]1CBC!#A~st!#A~~!#A~IBF!#>=J!'r9,BH!#>,6K!#A~~!#A~~!#A~Sz!#A~%L!#A~WM!#A~3|!#A~@N!#A~ut!#A~%O!#A~,t!#A~%P!#A~8t!#A~%Q!#A~&PO2SBRO2SBSQ1NQ!s?+!sr%!#;}$T!#A~$UQ8=QBQQBR!sM3!#A~$V!#A~%Q!#A~LPQBV!#A~ctQAt!#A~&t!#A~1W!#A~+U!#A~~!#A~pz!#A~TL!#A~^XQ!#A~4HO2SBY!#A~0Y!y#&Z!#A~=[!#A~~!#A~2B@!#A~-!#;/$!&Fo-!#?N9B@!#A~':!#Vf$!#A~@L!#A~6M!#A~=MO3SB]!#A~+]!#A~5N!#A~$RQ=a!#A~/BB!#]10OO2SB^!#A~0:1!s>&_!uV9BO1SB`!#A~-a!#A~~!#A~~QBG!#A~'b!#]1P!v@$cO3SBd!#B1aBIO2SBe!#B1'!t%%f!#B1~B_QBa!#B1~!#B1@;\!wB$c!#B1C_!#B1rBB!#B1~!#B1Jb!#>HJg!#B1,e!#>86h!#B1~!#B1~!#B1RBG!#B1%i!#B1Wj!#B12BI!#B1@k!#B1tBB!#B1%l!#B1+BB!#B1%m!#B17BB!#B1%n!#B1&mO2SBoO2SBpQ1NQ!s?+!sr%!#<0$q!#B1$rQ8=QBnQBo!sM3!#B1$s!#B1%n!#B1LmQBs!#B1bBBQBB!#B1%BB!#B11t!#B1+r!#B1~!#B1o!#S[$!#B1Pi!#B1^uQ!#B13!#@,$v!#B10v!y#&w!#B1=x!#B1~!#B13\!#]1/OO2SB!&Fo-!#?Y:\!#]1+O!'^a$!#B1?P!#B16Q!#B1=QO3SBz!#B1+z!#B15R!#B1$WQ=`!#B10^!#B10TO2SB{!#]11O!s>&|!uV9^O1SB}!#B1-~!#B1~!#B1~QBd!#B1&C0!#B1PTO2SC1O3SC2!#B1bfO2SC3!#B1+!t%$4!#B1~B|QB~!#B1~!#B1@BcQ4hQC1!#B1C|!#B1s^!#B1~!#B1IC0!#>HIC5!#B1+C3!#>85C6!#B1~!#B1~!#B1Sd!#B1$C7!#B1VC8!#B13f!#B1?C9!#B1u^!#B1$C:!#B1,^!#B1$C;!#B18^!#B1$C<!#AI%C;O2SC=O2SC>Q1NQ!s?+!sr%27O2SC?O2O2SC@Q8=QC<QC=!sM3>KO2SCA!#B1$C<!#B1KC;QCA!#B1c^QB^!#B1&^!#B10CB!#B1'C@!#B1~!#B1pd!#B1SC7!#B1]CCQ!#B13=OO2SCD!#B1/CD!y#&E!#B1<CF!#B1~!#B13y!#B1/TO2SC!&Fo-!#?Y:y!#B1+T!ua$!#B1@U!#B16V!#B1=VO3SCH!#B1'CH!#B15W!#B1$[Q=_!#B10{!#B10XO2SCI!#B11T!s>&J!uV9{O1SCK!#B1,CL!#B1~!#B1~QC!,O|'CM!#B1P!v@$NO3SCO!#B1aC4O2SCP!#B1+!t%$Q!#B1~CJQCL!#B1~!#B1@C1!wB$N!#B1BCJ!#B1s{!#B1~!#B1JM!#>HJR!#B1,P!#>86S!#B1~!#B1~!#B1RC2!#B1%T!#B1WU!#B12C4!#B1@V!#B1u{!#B1%W!#B1,{!#B1%X!#B18{!#B1%Y!#B1&!~z$ZO2SC[Q1NQ!s?+!sr%!#<0$\!#B1$]Q8=QCYQCZ!sM3!#B1$^!#B1%Y!#B1LXQC^!#B1c{QB{!#B1&{!#B11_!#B1+]!#B1~!#B1o!#S[$!#B1PT!#B1^`Q!#B14TO2SCa!#B10a!y#&b!#B1=c!#B1~!#B12CG!#B1/!{3$!&Fo-!#?Y9CG!#B1+X!ua$!#B1@Y!#B16Z!#B1=ZO3SCe!#B1+e!#B15[!#B1$^Q4H!#B1/CI!uJ&j!#A}1X!,0%$Cf!uJ9IO1SCg!#A}-h!#A}~!#A}~QCO!#A}'i!sVA;Q!#AdbQO2SCjQ21Q;S!#AZ~CfQCh!#AZ~!#AZANQ4hQ;P!#AZCf!#AZrCI!#AZ~!#AZJi!#=qJk!#AZ,j!#=a6l!#AZ~!#AZ~!#AZSO!#AZ%m!#AZWn!#AZ3Q!#AZ@o!#AZtCI!#AZ%p!#AZ+CI!#AZ%q!#AZ7CI!#AZ%r!#AZ&qO2SCsO2SCtQ1NQ!s?+!sr%!#;Y$u!#AZ$vQ8=QCrQCs!sM3!#AZ$w!#AZ%r!#AZLqQCw!#AZbCIQCI!#AZ%CI!#AZ1x!#AZ+v!#AZ~!#AZpO!#AZTm!#AZ^yQ!#AZ4XO2SCz!#AZ0!'md$SC{!#AZ=|!#AZ~!#AZ3d!#AZ-2iO!&F=-!#?3:d!#AW'2i!u^$!#AW@\!#AW6]!#AW=]O3SC!'|t+C!'|t5=^e!+b?Gg02kc!t4/!+Wc$!t7$O2SC~Q<hQ6EQC~Q<l!s/'q!s/'u!s/'y!s/'}!s/&=3!s/'7!s/'=!s/'A!s/'F!s/'J!s/'M!s/'Q!s/'V!s/'Z!s/']Q4XQC~O!/'?FD0O4SD1eQD1g02m2p,2fxQ1Pg02nDSD2Q!-yS=;sO1SD3!+4U$!s$,SD4Q6EQ1yQ1|!s/~!s/P4XQ1y!v/ESD5!sZ$?Q9OO1Q8TQ9O!/2X$4X!s<'O1O3SD6Q9RQ<=QD0p+03IQ6HQ6I!+GT2Fp+03E!+GT1Q1l!0Y4%GQ1og02obQ6QQ1rO1SD!xz$9OQ6X!'w3$!s4,!-aF%!s9'9L!sB-k!sP0l!s4/33!s404!s405!s406!s4/6Y!t9,5!s/'!tl'99!s/'C!s/'F!s/'G!s/&7`!s/'c!s|-!uJ,9I!s=-d!tI0e!tI56XQ6g!sK,r!sF'J!s/'H!s/'K!sX-!v$06m!s40n!s40oO1Q4X!xN%3!s$aSD8Q6Eg0311SD9g032=SD:!+=&&c!xZ$uO1!+Kl$D9Q!sB&T!sB>O!sB=:1!s^>H!sB>D!sB>?!sB>;!sB>5!sB>!tv><{!sB>w!sB>s!sB>o!sB>j!sB=2!t>24XQD9!#3?F;QD!+el&!+i3'!+hz'!+hi'!+hX'!+hG'!+h6'!+g}'!+gl'!+g['!+gJ'!+g9'!+g$'!+fo'!+f^'!+fM'!+f<'!+f''!+er'!+ea'<;!s/&!+Ti-9l!+SI4!++L&!sB8c!s=9k!s=9l!s=833!s=94!s=95!s=96!s=86Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9!wi96!wM96d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9!y>96!y>96m!s=9n!s=9o!s=%!+mmL!s$cQ6EQ<eQ<g!s/'k!s/'p!s/'t!s/'x!s/'|!s/&=2!s/'6!s/'<!s/'@!s/'E!s/'I!s/'L!s/'P!s/'U!s/'Y!s/'\Q4XQ<e!#4yF<O3Q4X!#Fd%<eO2O1QD!tV$9N!s%'OQ1JO2SD=Q8FO2SD>Q9OO2SD?Q9QQ!s4$!s/$=Q8FQ9Q!sV%Q6qQ2}O4Q2lO4Q7`!#6]%?!tb$9SD@Q8\Q3UQ9Ng033ISDAQ4Z!/J`$2SDB!sw$!s9+Q!sU$O4SDCO2Q1IQDBg034XQ1PQD2QD4Q4qQD5QD6g035_Q1l!#C8$g0371SDD!t^$HO2QD0O5Q!/Kp&8QDCO3dQ4rg037QSDEQ16!3Nj$6!0sv$!/=1$6f2O1f1f0!/UX&Q>?f3f2O2!s/%1O2O3SDF!#N]$!sI,!,?<$!s/$!/V=+6f3O1!sA$!$9>%SDGQDF!sB&4O1!t$$!sB&g037of2!tJ%f0n20!#LG&12!s-%0i2s2b!#Nv$si2t2b!2JA$t!s+$bSDHQ!uM4DGpB112s!s+$t!s+$bSDIf0Q1<Q1nQ5QQ1lO1SD!+6z&1l!w<%!uM$!sK%!uO$Q1<QDJO2O3dO4i2u1!,dm$uf4f3!u+&!4z9-Ng038SSDK!+hB%J!+hB5G!#Gq$!+m93DLg039^QD@O1SDM!wR%NQ1x!#Q&%!589$3:hg03<6Q9Rg03=DO2QDM!#QV$|O3SD!/L1+!wc%SDO!/L=%!3e#5!u#%>MSD!2Az%3HQDLQD@O4!0{k4!3gV%3!3gV&!s@%f0Q!/CY$!u5$?W!u5&QO2O1g03@_SDRQDL!s_$g03Al!sG&SO!2bT$!#S%$!#TE%!u=$!vk,Q!vf+K!vf6H!vk%!vf5TQ!v\0!v1+!v$+M!v$8Q!u{+IQDT!u{:K!u{&I!u{:TQ!uq%QDRQDT!ss&!ub9!1$&I!1jN%3!1jN$SDU!1$,O!1jQ93J!u;&!1$,fO!y~%VO!16TI!xI1M!xI6!tl%!xI6W!xI=!tN3!x@0KQDW!x@/DU!x%5W!x%/W!s\&!x%3!u10N!u16K!u6%!u15XQDMf1!u15!ve+P!zTBLQDX!zT:!3m8%3L!zT11!uQ'X!uQ/X!ss&!uQ1!zLJ!1i,%3!1i,$SDY!zLP!1i093Np!{O%!zLgS!zL%Z!zLJ!x;+P!x;6M!vI$!+xm4DMf3!x851~f6f1O2Q!tK3!x50O!t>&Q!t>6!u~%!yS6[!z{0Y!xP+4!xP'[!xP/[!t6%!xP4!t}47!t}$!vV%T!z=BP!u-&R!u-6O!u3%!u-5\!zo:!3pp%3P!zo15!uE'\!uE/\!sP%!uE0!zmJ!1hg%3!1hg$SD]!zmP!1hj93R!x-%!zmh!1hjO!x+19!x+-V!x+BS!x+&U!x+6!uE%!x+6^!z40]!wm+8!wm'^!wm/^!t6%!wm2!tR-T!tR&V!tR6S!tW%!tR5_!yX:V!xH&T!yX19!ti'_!ti/_!sP%!ti-!yVJ!1gl%3!1gl$SD`!yVP!1go93V!wP%!yVh!1goN!wP+V!wP&X!wP6U!vJ$!#5J5!xy-`!w6+<!w6&!sv%Y!sv6!uc%!xH6a!wh/a!w+%!wh0!wS3Z!wS&X!wS&b!tT+=Q5!#h@&cg03C5SDdQ!s%O!s}%5ig03D=Q2!2V[%DeO3Q>^Q!s-%{!s-%?I!s-&f!s-%@4!s-&Q!s-&n!s-%A<!s-&Y!s-&v!s-%BD!s-&`!s-&}!s-%CK!s-&g!s-%!u|%SDf!#zF+!wC%!um2!wC+Z!wC6W!wH%!wC5gQD7!wC+g!uu%D;!wC>[!wC&Y!|~1>QDcQ!w3VYQ5iQ!v~~!v~K!|F%ef0O1QDfQDHQ!#P4'sQDc!#P+&r!#P+2s!#P++c!#P+%!#P#$!#7E&!5bx$rQ1mg03E:!s4%O2dO3QDcO3Q3]Q1=QDc!sS$!w33!1mz%3!1mz$SDh!w6+@f0!w5W[!w5~!w5HSDi!w8&i2v1b!{8$vf1Q1sf0O6!ux5\!ux&Z!z,1?!w]$!uvUZ!z,~!z,Og03E]SDj!#9rF_!uy&]!uy&!#9oM^!#9o9\!yk&!#9ofa!#9oHf@QDj!u\>!3Qw%3\!xW1AQ!5kY'!umM!3R093[!y`&!umNA!um21~fC!#BM,!3R6AQD!'gQ$!#7W$!}t-!z}$i!uMR\!sY$!uN6Zp!#77$!uNN@!uN5B!uN-!1y49f0!tQ$BQ6AQ9NQ1J!#dT%kg03F7Q2x!1Nb$DlQ!/se$8!$?m%O4SDmQ6EQDk!s@,B!+G|$SDn!s@4!+cI$SDo!s@4B!s@&p!s@3At!s@&q!s@4W!s@&r!s@4:!s@&s!s@3@l!s@&t!s@4O!s@&u!s@42!s@&v!s@3?d!s@&w!s@4G!s@&x!s@3>y!s@&y!s@4\!s@&z!s@3=~!s@&{!s@32x!s@&|Q4XQDkO1SD}O3SD~O3SE0O3SE1O3SE2O3SE3O3SE4O3SE5O3SE6O3SE7O3SE8O3SE9O3SE:O3SE;O3SE<O3SE=Q!,;6'=|!tA&DmO3SE>O2SE?Q!$7e&QE>Q83Q=z!sK-O1O2SE!%do$SEA!sR'xQ!sc%BQ21QE@!yp%ECO2SED!$MxaCkQCl!,9y/RO3SEE!$8kdQE?eQ8^QEAQE!0Vq`CnQCo!,7}/!tr$F!trgA!tr%BQEC!$Q`~!$>Z>!+w;$!$Q#'!$PKD21Q>TQC!-;y$!,3U'!0X0gEBe!u}~!u}@!$IZ$;Q!u}OC{!$A>$2iO2SEG!v/wCe!$={$Q6AQDkQDlQDnQE<!~D7nO3SEHO2SEI!~D-H!~D1n!~D'J!~D&K!~D-!sc$L!~D$J!~D&MO2SEN!~DcRQCSQ!~4iI!|@%KQE!&V5`CUQCVQ!}|i!%r%$ELQEM!}|~!}|G2!}|Sa!zswL!}|~!}|BT!}|VbQ!}ryM!}r5oQE;!}r7oO3SEOO2SEP!}r-O!}r1o!}r'!$zi$SER!}r-!sc$S!}r$Q!}r&TO2SEU!}rc5QC6!}rjP!|6%RQE!%gk`C8QC9!}rj!%Fj$ESQET!}r~!}rF!%D{'!}rLD!zswS!}r~!}rB7!}rVE!}rzT!}r5pQE:!}r7pO3SEVO2SEW!}r-V!}r1p!}r'!,V6$SEY!}r-!sc$Z!}r$X!}r&[O2SE\!}rbBgQBh!}rj!%4o$EYQE!/i0_QBjQBk!}rjY!tb%ZQE[!}r~!}rGG!}rRBv!zswZ!}r~!}rA!%c2$!}rQBw!}rz[!}r5qQE9!}r7qO3SE]O2SE^!}r-]!}r1q!}r'!&g}$SE`!}r-!sc$a!}r$_!}r&bO2SEc!}rcJQBK!}rj^!|6%`QE!'U#`BMQBN!}rj`!tb%aQEb!}r~!}rF!&8n'!}rLY!zswa!}r~!}rBL!}rVZ!}rzb!}r5rQE8!}r7rO3SEdO2SEe!}r-d!}r1r!}r'!%y[$SEg!}r-!sc$h!}r$f!}r&iO2SEj!}rbA}QA~!}rje!|6%gQE!/M|_QB1QB2!}rjg!tb%hQEi!}r~!}rG]!}rS=!zswh!}r~!}rB0!}rV>!}rzi!}r5sQE7!}r7sO3SEkO2SEl!}r-k!}r1s!}r'm!}r&n!}r-!sc$o!}r$m!}r&pO2SEq!}rc`QAa!}rjl!|6%nQE!1tm_QAcQAd!}rjn!tb%oQEp!}r~!}rG@!}rRAo!zswo!}r~!}rA!&||$!}rQAp!}rzp!}r5tQE6!}r7tO3SErO2SEs!}r-r!}r1t!}r'!&r'$SEu!}r-!sc$v!}r$t!}r&wO2SEx!}rcCQAD!}rjs!|6%uQE!+Sq`AFQAG!}rju!tb%vQEw!}r~!}rF!'Rk'!}rLR!zswv!}r~!}rBE!}rVS!}rzw!}r5uQE5!}r7uO3SEyO2SEz!}r-y!}r1u!}r'!&'a$SE|!}r-!sc$}!}r${!}r&~O2SF0!}rb@uQ@v!}rj!+r>$E|QF0!tbaxQ@y!}rj|!tb%}QE~!}r~!}rGU!}rS5!zsw}!}r~!}rA!'pz$!}rR6!}rz~!}r5vQE4!}r7vO3SF1O2SF2!}r,F1!}r1v!}r&F3!}r%F4!}r,!sc%5Q21QF3!}r%F6O2SF7!}rcXQ@Y!}riF2!|6$F4QF!/p'_Q@[Q@\!}riF!+HX$F5QF6!}r~!}rG8!}rR@g!zsvF5!}r~!}rBZ!}rU@h!}ryF6!}r5wQE3!}r7wO3SF8O2SF!0^c+QF8!}r1w!}r'!'pu$SF;!}r-!sc$<!}r$:!}r&=O2SF>!}rc;Q@<!}rj9!|6%;QF!,Rc`@>Q@?!}rj;!tb%<QF=!}r~!}rF!+lh'!}rLJ!zsw<!}r~!}rB=!}rVK!}rz=!}r5xQE2!}r7xO3SF?O2SF@!}r-?!}r1x!}r'A!}r&B!}r-!sc$C!}r$A!}r&DO2SF!'&3b?mQ?n!}rj@!|6%BQF!'##`?pQ?q!}rj!'dw$FCQFD!}r~!}rGM!}rR?|!zswC!}r~!}rA!,2w$!}rQ?}!}rzD!}r5yQE1!}r7yO3SFFO2SFG!}r-F!}r1y!}r'H!}r&I!}r-!sc$!uF$FH!}r&KO2SF!&;ib?PQ?Q!}rj!'R|$FIQF!&8R`?SQ?T!}rj!$H6$FJQFK!}r~!}rG0!}rS_!zswJ!}r~!}rBR!}rV`!}rzK!}r5zQE0!}r7zO3SFMO2SFN!}r-M!}r1z!}r'!+og$SFP!}r-!sc$Q!}r$O!}r&RO2SFS!}rc3Q?4!}rj!'#e$FPQFS!tba6Q?7!}rj!$H6$FQQFR!}r~!}rF!--e'!}rLB!zswQ!}r~!}rB5!}rVC!}rzR!}r5{QD~!}r7{O3SFTO2SFU!}r-T!}r1{!}r'V!}r&W!}r-!sc$X!}r$V!}r&YO2SF!+$}b>eQ>f!}rjU!|6%WQF!'}f`>hQ>i!}rj!$H6$FXQFY!}r~!}rG4!}rR>t!zswX!}r~!}rA!-Lt$!}rQ>u!}rzY!}r5|QD}!}r7|O3SF[O2SF\!}r-[!}r1|!}r']!}r&^!}r-!sc$_!}r$]!}r&`O2SF!':[b=pQ=r!}rj\!|6%^QF!'7D`>:Q>;!}rj!$H6$F_QF`!}r~!}rF7y!}rST!zsuSFbQF_!}u~!}uB9!}uVU!}uz`!}u'8Y!}u%!267Dg03GB!~J&!%#&$DmQE=O3SFcO3Q3UQ1Bg03GcSFdp+03]g03HnSFeQ1uO1QFcO3SFf!%;+%Bf1QFf!%:C%BQ!sX%^Q!sS/!su%J8SFgf0Q2xQ>C!sF'O4i2w1M!vI$wg03KCSFh!sh12xQ2jQFc!s/$cf1g03LUSFiQ3jQ3kQ2AQ1I!u:&!#4O$j!s:-n!s:&!sN/o!s:&l!s:-p!s:&m!s:-q!s:&n!s:-r!s:&o!s:-s!s:&p!s:-t!s:&q!s:-u!s:&r!s:-v!s:&s!s:-w!s:&t!s:-x!s:&u!s:-y!s:&v!s:-z!s:&w!s:-{!s:&x!s:-|!s:&yg03M2SFzO2SF{O2SF|O2SF}O2SF~O2SG0O2SG1O2SG2O2SG3O2SG4O2SG5O2SG6O2SG7O2SG8O2SG9O2SG:O2SG;!wd&FiQ3oQ3tQG;!s/&FiQ3MQ;B!s8$!s/$FiQ8WQ;LQG;!s/&FiQ22Q4yQG;!s/&!x]+!t$ByQ3{!s8$!s/$FiQ3|Q3~!s8$!s/$FiQ46Q49QG;!s/&FiQ61Q62QG;!s/&FiQ68Q6!sJ$!s/%FiQ6;Q6@!s8$!s/$FiQ3pQ3s!t$$!s/$!s88!0kP$G;!s/&FiQ6=Q6?!s8$!s/$FiQ3qQ3r!s\$!s/$!s84g03MOSG<Q21Q4x!3qM$G=Q5wQG;QG=QG<Q5yQ5zQG;Q5!x>$kSG>QFjQG:QG>QFkQG9!s/$lQG8!s/$mQG7!s/$nQG6!s/$oQG5!s/$pQG4!s/$qQG3!s/$rQG2!s/$sQG1!s/$tQG0!s/$uQF~!s/$vQF}!s/$wQF|!s/$xQF{g03NESG?QFyQFzQ3U!z9%O2!%w,CG@i2x3H3!%;i$x!uT$!5pg$xfxO6SGAi2y3H!5qY%y!v'$A!s2%fxO6i2z3H3!%rX$zi2{3H!5r1%{f6O5i2|3H3!%M?$|i2}3H2!1ga$}!sD%~3H!5rN%~i303H2!so$30!sD$313H!5rr$31i323H1!tr$32f7O!1XE$yi332H!s<%3f>!s<&{i343H2!s3$34fF!s=&}i353H23!s=$5ffO5i363H2!se%6!tG&eO5i373H2!u'$37i383H1!tr$38fdO5i393H1!te%9i3:3H1!v9$3:p+01gO5i3;3H1!sv%;i3<3H1!tY%<p+01lO5i3=3H1!u~$3=i3>3H1!tc%>p+01o!t}%32i3?3H1!v/%?!s@&i3@3H1!ti%@i3A2H!th%A!sF+B2H!tj%Bi3C2H!ti%Cp+03QO5i3D2H!th%Di3E2H!t9%E!1&r$5i3F2H!tf%Fi3G2H!te%G!1DS%!sS%3i3H2H!te%H!0&2%5i3I2H!te%!&JI$u!5,f%5g03N_S!#;J%|QFcO3eO9f2f0O6QFgf2!#:C2!#:{/_!#:{2QFgf0Q=~Q>k!sY,!t@$wQ!#:l$_!#:l4=~Q2cf2Q!#:g8{O3SGC!#:g0!s:$D!#:g0!s:$E!#:g0!s:$F!#:g0!s:$G!#:g0!s:$H!#:g0!s:$I!#:g0!s:$J!#:g0!s:$K!#:g0!s:$L!#:g0!s:$M!#:g0!s:$N!#:g0!s:$O!#:g0!s:$P!#:g0!s:$Q!#:g0{O3QFzO2SGRO2SGSO2SGTO2SGUO2SGVO2SGWO2SGXO2SGYO2SGZO2SG[O2SG\O2SG]O2SG^O2SG_O2SG`O2SGa!#9]3a!#:_3a!#:_3a!#:_3a!#:_3!t$A!#:_$a!#:_3a!#:_3a!#:_3a!#:_3a!#:_3a!#:_3a!#:_3a!#:_3a!#:_3a!#:_3a!#:_3!s8'G<Q!#:O%a!#:O0aQ5yQG>QGCQG`!s/$DQG_!s/$EQG^!s/$FQG]!s/$GQG\!s/$HQG[!s/$IQGZ!s/$JQGY!s/$KQGX!s/$LQGW!s/$MQGV!s/$NQGU!s/$OQGT!s/$PQGSQG?QGQQGR!#:<&{!#:<BSG!%W7$!#:3$!s2&fyO6SGcp!#:++!s2&fy!/rv%!6&_${f6!#8G%|p!#9h'!s0$~pB!#9Z&!s0$!#4z$!#9L,!s6$!#9F,!s6$!#9?,!s6$5fg!sf&!#91&f!s6&!#6r$8fe!s6&!#7I$:p+01h!s9&;!s+$<p+01m!s9&=!s+$>p+020!#8Q&!s+$?!s9/@!s+$A!s9/B!s+$!%mH$!s9&D!s+$!#7}&!s3$F!s+$!#7q1!s+$!#7k'!s4$!#7e1Q!#7`%{!#7`'3f1!#7`$3!#7,2!#7`/`!#7`8>\Q?9!#7`9`!#7`4>\Q2cf3Q!#7`8zO3SGd!#7`0!s:$e!#7`0!s:$f!#7`0!s:$g!#7`0!s:$h!#7`0!s:$i!#7`0!s:$j!#7`0!s:$k!#7`0!s:$l!#7`0!s:$m!#7`0!s:$n!#7`0!s:$o!#7`0!s:$p!#7`0!s:$q!#7`0zO3!#7]0z!#7]%O2SGrO2SGsO2SGtO2SGuO2SGvO2SGwO2SGxO2SGyO2SGzO2SG{O2SG|O2SG}O2SG~O2SH0O2SH1!#6X2H1!#7Z2H1!#7Z2H1!#7Z2H1!#7Z2!t$ByQ3{!s8$!#7Z0H1!#7Z2H1!#7Z2H1!#7Z2H1!#7Z2H1!#7Z2H1!#7Z2!s8/!#7Q$H1!#7Z2H1!#7Z2H1!#7Z2!s8+!#7Z'H1!#7Z/H1!#7Z&dQH0!s/$eQG~!s/$fQG}!s/$gQG|!s/$hQG{!s/$iQGz!s/$jQG!se%kQGx!s/$lQGw!s/$mQGv!s/$nQGu!s/$oQGt!s/$pQGsQG?QGqQGr!#7Q&z!#7Q@SH!#J\,!s2'fzO6S!#Dq$!#7O$!s2'fz!#7O~!#7O5!#6t&!#7O&!#7_&!#7O&!#7_&!#7O,i!s9&!#7O,n!s9&!#7O,1!s9&!#7O,!s9'!#7O,!s9'!#7O,S!s9&!#7Otz!#7O'4f2!#7O$4!#6t2!#7O/a!#7O9yQ?V!#7O9a!#7O5yQ2cf4Q!#7O8yO3SH4!#7O0!s:$5!#7O0!s:$6!#7O0!s:$7!#7O0!s:$8!#7O0!s:$9!#7O0!s:$:!#7O0!s:$;!#7O0!s:$<!#7O0!s:$=!#7O0!s:$>!#7O0!s:$?!#7O0!s:$@!#7O0y!#7;/{!s73|!s7%!#7L$O2SHAO2SHBO2SHCO2SHDO2SHEO2SHFO2SHGO2SHHO2SHIO2SHJO2SHKO2SHLO2SHMO2SHN!#6G3N!#7I3N!#7I3N!#7I3N!#7I3!t$A!#7I$N!#7I3N!#7I3N!#7I3N!#7I3N!#7I3N!#7I3N!#7I3N!#7I3N!#7I3N!#7I3N!#7I3N!#7I3N!#7I0N!#7I%H4QHM!s/$5QHL!s/$6QHK!s/$7QHJ!s/$8QHI!s/$9QHH!s/$:QHG!s/$;QHF!s/$<QHE!s/$=QHD!s/$>QHC!s/$?QHBQG?QH@QHA!#7@&y!#7@>SHOp!#7>+!s2&f{O6SHPp!#7>+!s2&f{!#7>~!#7>5!#6c&!#7>&!#7N&!#7>&!#7N&!#7>,j!s9&!#7>,!#Y#&!#7>,2!s9&!#7>,!s9'!#7>,!s9'!#7>,T!s9&!#7>ty!#7>'5f3!#7>$5!#6c2!#7>/b!#7>8?GQ?s!#7>9b!#7>4?GQ2cf5Q!#7>8xO3SHQ!#7>0!s:$R!#7>0!s:$S!#7>0!s:$T!#7>0!s:$U!#7>0!s:$V!#7>0!s:$W!#7>0!s:$X!#7>0!s:$Y!#7>0!s:$Z!#7>0!s:$[!#7>0!s:$\!#7>0x!#6q/z!s73{!s73|!s7%!#7;&O2SH]O2SH^O2SH_O2SH`O2SHaO2SHbO2SHcO2SHdO2SHeO2SHfO2SHgO2SHhO2SHi!#663i!#783i!#783i!#783i!#783!t$A!#78$i!#783i!#783i!#783i!#783i!#783i!#783i!#783i!#783i!#783i!#783i!#783i!#783i!#780i!#78&QQHh!s/$RQHg!s/$SQHf!s/$TQHe!s/$UQHd!s/$VQHc!s/$WQHb!s/$XQHa!s/$YQH`!s/$ZQH_!s/$[QH^QG?QH\QH]!#7/&x!#7/<SH!0kY$!#7,$!s2&f|O6SH!0kl$!#7,$!s2&f|!#7,~!#7,5!#6R&!#7,&!#7=&!#7,&!#7=&!#7,,k!s9&!#7,+!#W5'!#7,,3!s9&!#7,,!s9'!#7,,!s9'!#7,,U!s9&!#7,tx!#7,'6f4!#7,$6!#6R2!#7,/c!#7,9dQ@A!#7,9c!#7,5dQ2cf6Q!#7,8wO3SHl!#7,0!s:$m!#7,0!s:$n!#7,0!s:$o!#7,0!s:$p!#7,0!s:$q!#7,0!s:$r!#7,0!s:$s!#7,0!s:$t!#7,0!s:$u!#7,0!s:$v!#7,0w!#6O/y!s73z!s73{!s73|!s7%!#7&+O2SHwO2SHxO2SHyO2SHzO2SH{O2SH|O2SH}O2SH~O2SI0O2SI1O2SI2O2SI3!#5}2I3!#7#2I3!#7#2I3!#7#2I3!#7#2!t$ByQ3{!s8$!#7#0I3!#7#2I3!#7#2I3!#7#2I3!#7#2I3!#7#2I3!#7#2!s8/!#6v$I3!#7#2I3!#7#2I3!#7#2!s8+!#7#'I3!#7#/I3!#7#&lQI2!s/$mQI1!s/$nQI0!s/$oQH~!s/$pQH}!s/$qQH|!s/$rQH{!s/$sQHz!s/$tQH!sw%uQHxQG?QHvQHw!#6v&w!#6v:SI!}M%x!td$!s2&f}O6SI!#5v%!u4$!s2&f}!#6t~!#6t5!#6A&!#6t&!#7+&!#6t&!#7+&!#6t,l!s9&!#6t,!#VZ&!#6t,4!s9&!#6t,!s9'!#6t,!s9'!#6t,V!s9&!#6ttw!#6t'7f5!#6t$7!#6A2!#6t/d!#6t8@2Q@^!#6t9d!#6t4@2Q2cf7Q!#6t8vO3SI6!#6t0!s:$7!#6t0!s:$8!#6t0!s:$9!#6t0!s:$:!#6t0!s:$;!#6t0!s:$<!#6t0!s:$=!#6t0!s:$>!#6t0!s:$?!#6t0v!#6,/x!s73y!s73z!s73{!s73|!s7%!#6q-O2SI@O2SIAO2SIBO2SICO2SIDO2SIEO2SIFO2SIGO2SIHO2SIIO2SIJ!#5l3J!#6n3J!#6n3J!#6n3J!#6n3!t$A!#6n$J!#6n3J!#6n3J!#6n3J!#6n3J!#6n3J!#6n3J!#6n3J!#6n3J!#6n3J!#6n3J!#6n3J!#6n3J!#6n0J!#6n%I6QII!s/$7QIH!s/$8QIG!s/$9QIF!s/$:QIE!s/$;QID!s/$<QIC!s/$=QIB!s/$>QIAQG?QI?QI@!#6e&v!#6e8SIKp!#6c+!s2&f~O6SILp!#6c+!s2&f~!#6c~!#6c5!#60&!#6c&!#6s&!#6c&!#6s&!#6c,!#w6&!#6c,!#V#&!#6c,5!s9&!#6c,!s9'!#6c,!s9'!#6c,W!s9&!#6ctv!#6c'8f6!#6c$8!#602!#6c/e!#6c9OQ@{!#6c9e!#6c5OQ2cf8Q!#6c8uO3SIM!#6c0!s:$N!#6c0!s:$O!#6c0!s:$P!#6c0!s:$Q!#6c0!s:$R!#6c0!s:$S!#6c0!s:$T!#6c0!s:$U!#6c0u!#5c/w!s73x!s73y!s73z!s73{!s73|!s7%!#6`0O2SIVO2SIWO2SIXO2SIYO2SIZO2SI[O2SI\O2SI]O2SI^O2SI_!#5[3_!#6]3_!#6]3_!#6]3_!#6]3!t$A!#6]$_!#6]3_!#6]3_!#6]3_!#6]3_!#6]3_!#6]3_!#6]3_!#6]3_!#6]3_!#6]3_!#6]3_!#6]3_!#6]0_!#6]&MQI^!s/$NQI]!s/$OQI\!s/$PQI[!s/$QQIZ!s/$RQIY!s/$SQIX!s/$TQIWQG?QIUQIV!#6T&u!#6T6SI!3tW$!#6R$!s2&p+01@O6SI!0Cw$!#6U$!s2&!sB&p!#6X~!#6X2!#5}&!#6X&!#6h&!#6X&!#6h&!#6X,!#v?&!#6X,!#UR&!#6X,!tg'!#6X,!s9'!#6X,!s9'!#6X,X!s9&!#6Xtu!#6X'9f7!#6X$9!#5}2!#6X/f!#6X9lQAI!#6X9f!#6X5lQ2cf9Q!#6X8tO3SIb!#6X0!s:$c!#6X0!s:$d!#6X0!s:$e!#6X0!s:$f!#6X0!s:$g!#6X0!s:$h!#6X0!s:$i!#6X0t!#5G/v!s73w!s73x!s73y!s73z!s73{!s73|!s7%!#6U2O2SIjO2SIkO2SIlO2SImO2SInO2SIoO2SIpO2SIqO2SIr!#5P3r!#6R3r!#6R3r!#6R3r!#6R3!t$A!#6R$r!#6R3r!#6R3r!#6R3r!#6R3r!#6R3r!#6R3r!#6R3r!#6R3r!#6R3r!#6R3r!#6R3r!#6R3r!#6R0r!#6R&bQIq!s/$cQIp!s/$dQIo!s/$eQIn!s/$fQIm!s/$gQIl!s/$hQIkQG?QIiQIj!#6I&t!#6I4SI!3tB$!#6G$!s2&p+01AO6SI!'DV$!#6G$!s2&!sB&p!#6G~!#6G2!#5l&!#6G&!#6W&!#6G&!#6W&!#6G,!#uH&!#6G,!#T}&!#6G,!tW&!#6G-!s9'!#6G,!s9'!#6G,Y!s9&!#6Gtt!#6G':f8!#6G$:!#5l2!#6G/g!#6G8A:QAf!#6G9g!#6G4A:Q2cf:Q!#6G8sO3SIu!#6G0!s:$v!#6G0!s:$w!#6G0!s:$x!#6G0!s:$y!#6G0!s:$z!#6G0!s:${!#6G0s!#4}/u!s73v!s73w!s73x!s73y!s73z!s73{!s73|!s7%!#6D4O2SI|O2SI}O2SI~O2SJ0O2SJ1O2SJ2O2SJ3O2SJ4!#5?2J4!#6A2J4!#6A2J4!#6A2J4!#6A2!t$ByQ3{!s8$!#6A0J4!#6A2J4!#6A2J4!#6A2J4!#6A2J4!#6A2J4!#6A2!s8/!#68$J4!#6A2J4!#6A2J4!#6A2!s8+!#6A'J4!#6A/J4!#6A&uQJ3!s/$vQJ2!s/$wQJ1!s/$xQJ0!s/$yQI~!s/$zQI}QG?QI{QI|!#68&s!#682SJ!#4Q$x!t8$!s2&p+01BO6SJ!#5u$y!tc$!s2&!sB&p!#66~!#662!#5[&!#66&!#6F&!#66&!#6F&!#66+!#tQ'!#66,!#TP&!#66,8!s9&!#66,!s9'!#66,!s9'!#66,Z!s9&!#66ts!#66';f9!#66$;!#5[2!#66/h!#669WQB4!#669h!#665WQ2cf;Q!#668rO3SJ7!#660!s:$8!#660!s:$9!#660!s:$:!#660!s:$;!#660!s:$<!#660r!#4[/t!s73u!s73v!s73w!s73x!s73y!s73z!s73{!s73|!s7%!#636O2SJ=O2SJ>O2SJ?O2SJ@O2SJAO2SJBO2SJC!#5-3C!#603C!#603C!#603C!#603!t$A!#60$C!#603C!#603C!#603C!#603C!#603C!#603C!#603C!#603C!#603C!#603C!#603C!#603C!#600C!#60%J7QJB!s/$8QJA!s/$9QJ@!s/$:QJ?!s/$;QJ>QG?QJ<QJ=!#6#&r!#6#0SJ!~H$!#5}%!s2&p+01CO6SJEp!#5}+!s2&!sB&p!#5}~!#5}2p!sf&!#5}&!#65&!#5}&!#65&!#5},!#sZ&!#5},!tT'!#5},9!s9&!#5},!s9'!#5},!s9'!#5},[!s9&!#5}tr!#5}'<f:!#5}$<!#5J2!#5}/i!#5}9tQBP!#5}9i!#5}5tQ2cf<Q!#5}8qO3SJF!#5}0!s:$G!#5}0!s:$H!#5}0!s:$I!#5}0!s:$J!#5}0q!#49/s!s73t!s73u!s73v!s73w!s73x!s73y!s73z!s73{!s73|!s7%!#5z8O2SJKO2SJLO2SJMO2SJNO2SJOO2SJP!#4u3P!#5w3P!#5w3P!#5w3P!#5w3!t$A!#5w$P!#5w3P!#5w3P!#5w3P!#5w3P!#5w3P!#5w3P!#5w3P!#5w3P!#5w3P!#5w3P!#5w3P!#5w3P!#5w0P!#5w&FQJO!s/$GQJN!s/$HQJM!s/$IQJLQG?QJJQJK!#5n&q!#5n-SJQp!#5l+!s2&p+01DO6SJ!9~p$!#5l$!s2&!sB&p!#5l~!#5l2q!sf&!#5l&!#5|&!#5l&!#5|&!#5l,!#rc&!#5l,!#SB&!#5l,:!s9&!#5l,!s9'!#5l,!s9'!#5l,\!s9&!#5ltq!#5l'=f;!#5l$=!#592!#5l/j!#5l8BBQBm!#5l9j!#5l4BBQ2cf=Q!#5l8pO3SJS!#5l0!s:$T!#5l0!s:$U!#5l0!s:$V!#5l0p!#3o/r!s73s!s73t!s73u!s73v!s73w!s73x!s73y!s73z!s73{!s73|!s7%!#5i:O2SJWO2SJXO2SJYO2SJZO2SJ[!#4d3[!#5f3[!#5f3[!#5f3[!#5f3!t$A!#5f$[!#5f3[!#5f3[!#5f3[!#5f3[!#5f3[!#5f3[!#5f3[!#5f3[!#5f3[!#5f3[!#5f3[!#5f3[!#5f0[!#5f&SQJZ!s/$TQJY!s/$UQJXQG?QJVQJW!#5]&p!#5]+SJ\p!#5[+!s2&p+01EO6SJ]p!#5[+!s2&!sB&p!#5[~!#5[2r!sf&!#5[&!#5k&!#5[&!#5k&!#5[,!#qf&!#5[,!#Rg&!#5[,;!s9&!#5[,!s9'!#5[,!s9'!#5[,]!s9&!#5[tp!#5['>f<!#5[$>!#5$2!#5[/k!#5[9^QC;!#5[9k!#5[5^Q2cf>Q!#5[8oO3SJ^!#5[0!s:$_!#5[0!s:$`!#5[0o!#3M/q!s73r!s73s!s73t!s73u!s73v!s73w!s73x!s73y!s73z!s73{!s73|!s7%!#5X<O2SJaO2SJbO2SJcO2SJd!#4S3d!#5U3d!#5U3d!#5U3d!#5U3!t$A!#5U$d!#5U3d!#5U3d!#5U3d!#5U3d!#5U3d!#5U3d!#5U3d!#5U3d!#5U3d!#5U3d!#5U3d!#5U3d!#5U0d!#5U&^QJc!s/$_QJbQG?QJ`QJa!#5L&o!#5L&SJ!1{5$!#5J$!s2&p+01FO6SJ!2Dm$!#5J$!s2&!sB&p!#5J~!#5J2s!sf&!#5J&!#5Z&!#5J&!#5Z&!#5J,!#pi&!#5J,!#R4&!#5J,<!s9&!#5J,!s9'!#5J,!s9'!#5J,^!s9&!#5Jto!#5J'?f=!#5J$?!#4o2!#5J/l!#5J9{QCX!#5J9l!#5J5{Q2cf?Q!#5J8nO3SJg!#5J0!s:$h!#5J0n!#3'/p!s73q!s73r!s73s!s73t!s73u!s73v!s73w!s73x!s73y!s73z!s73{!s73|!s7%!#5G>O2SJiO2SJjO2SJk!#4B3k!#5D3k!#5D3k!#5D3k!#5D3!t$A!#5D$k!#5D3k!#5D3k!#5D3k!#5D3k!#5D3k!#5D3k!#5D3k!#5D3k!#5D3k!#5D3k!#5D3k!#5D3k!#5D0k!#5D&gQJjQG?QJhQJi!#5;&n!#5;$SJ!2RR$!#59$!s2&p+01GO6SJ!2RJ$!#59$!s2&!sB&p!#59~!#592!~t'!#59&!#5I&!#59&!#5I&!#59,!#ol&!#59,!#QY&!#59,=!s9&!#59,!s9'!#59,!s9'!#59,_!s9&!#59tn!#59'@f>!#59$@!#4^2!#59/m!#598CIQCq!#599m!#594CIQ2cf@Q!#598mO3SJn!#590m!~a0o!s73p!s73q!s73r!s73s!s73t!s73u!s73v!s73w!s73x!s73y!s73z!s73{!s73|!s7%!#56@O2SJoO2SJp!#413p!#533p!#533p!#533p!#533!t$A!#53$p!#533p!#533p!#533p!#533p!#533p!#533p!#533p!#533p!#533p!#533p!#533p!#533p!#530pQ5yQG?QJnQJo!#5&&mO2O3SJqp!#5$+!s2&p+01HO6SJ!+zm$!#5$$!s2&!sB&p!#5$~!#5$2u!sf&!#5$&!~s'!#5$&!#58&!#5$,!tA'!#5$,!#P~&!#5$,!tG&!#5$-!s9'!#5$,!s9'!#5$,`!s9&!#5$tm!#5$'Af?!#5$$A!#4M2f?QFgfB!%]P2g03O6SJsfC!s@&!%M6/f0f?!%vD~!%vD?4Q4h!1d4+!%vDHtQ>U!%vDu!1N&%CO2eO9QFg!vL&!%PV-JsfD!s;&!%@H/!va~!vaEb!va$g!&7jOBQ>u!vay>\Q>k!va+!vL$!%Ch/JsfE!s;&!%3k/!va~!vaD!0pe$!13C'!vaI_Q?C!vazyQ?9!va+!vL%V!va1F!s;&!%#G/!va~!vaEM!va$R!vaP|Q?`!vay?GQ?V!va+!vL%s!va1G!s;&!$s4/!va~!vaEj!va$o!&cGOJQ?}!vazdQ?s!va+!vL$!$vT/JsfH!s;&!$g2/!va~!vaD!0&E$!0D{'!vaIgQ@K!vay@2Q@A!va+!vL%^!va1I!s;&!$[;/!va~!vaEU!va$Z!vaOA5Q@h!vazOQ@^!va+!vL%{!va1J!s;&!$OU/!va~!vaEr!va$w!vaPRQA6!vazlQ@{!va+!vL$!$Ru/JsfK!s;&!$D$/!va~!vaD!/;}$!/V['!vaIoQAS!vayA:QAI!va+!vL%f!va1L!s;&!$8d/!va~!vaE]!va$!&X1OB=QAp!vazWQAf!va+!vL$!$<+/JsfM!s;&!$,Y/!va~!vaEzQ4h!/#c+!vaIYQB>!vaztQB4!va+!vL%P!va1N!s;&!#z_/!va~!vaD!-Mh$BL!vaPvQBZ!vayBBQBP!va+!vL%m!va1O!s;&!#ov/!va~!vaEd!va$i!vaOCDQBw!vaz^QBm!va+!vL$!#s>/JsfP!s;&!#eF/!va~!vaD!,vp$!-9N'!vaIaQCE!vaz{QC;!va+!vL%X!va1Q!s;&!#[#/!va~!vaEO!va$T!vaPzQCb!vayCIQCX!va+!vL%!#^G,g03PFp+04>!s:'Q!#kj&fQO6g03QVSJt!sH&d!sP1FcO!2Hu$j!#m:04?!sI11BQ!si%@!&QH$2jO4i3J1opB013Jf0fSfQO6!sK&?fS!sK'g03RgfT!u'&2xQ2!t>$47O2SJu!x\+2QF!'ys~!'ys?!,m8$7y!-9u%47!#g:$v!xs$m!xsO23Q>T!uR&wQC{!x~yJuQCq!x~+!vy$!vh,O4!ve~!ve@JvQ81!&[+N!+lb$JwQEGO3!vGt!t+&uQ2j!&Yc%JQ2j!s:$!zb$CfWQ2xf0!#u?%Df2QJuf0!{&+BfV!vx%!3I_$!+b&E4DfW!+b%64Bp+04!87+GSJx!+b+'h!+gC2]!+a~$4!87/5SJyO2!tu$!;OgIWQJx!;O/'WO!,EB$[Q1\!u>&O3SJzQ1]fW!;HY&SJ{O2SJ|O2g03T6!t5Hp,3HLbp,3HFS!v5,!wC%!v<Bp,!9Fy4p+04;!#3f$2f0!v2$!;9+&!u+$0O!:cO&g03ULSJ}QDe!+o5R4E!+o5&SJ~!+o8&SK0!+o;&SK1!+o>&SK2!+oA&SK!+oD'SK4!+oG&SK5!+oJ&SK6!+oM&SK7!+oP&SK8!+oS&SK9!+oV&SK:!+oY&SK;!+o\&SK<!+o_&SK=QCgf1Q!uX%!s?$!s4,;QB}!s4,:QB`!s4,9QBD!s4,8QAv!s4,7QAY!s4,6QA<!s4,5Q@n!s4,4Q@Q!s4,3Q@4!s4,2Q?f!s4,1Q?I!s4,0Q>{!s4+!v|$!s4'!w?'f1f0O5!s$A!}f$!,s'&N!{\$!{&%J|g03VZQ3P!yz$!xhP!xk&C!xk+K>!xk,?!xk,@!xk,A!xk,B!xk,C!xk,D!xk,E!xk,F!xk,G!xk,H!xk,I!xk,J!xk,K!xk,L!+uO&p+047g03X2SKM!u5%KLQCI!w3$!s7'KQB{!s70JQB^!s70IQBB!s70HQAt!s70GQAW!s70FQA:!s70EQ@l!s70DQ@O!s70CQ@2!s70BQ?d!s70AQ?G!s70@Q>y!s70?Q>\!s70>Q=~!s7-!s<%2xQDeg03Y!s6%O1Q!-%{$!2d+4DDQ1@QDeO2SKNO1SKO!$&v$g03ZRSKPQ8FQK!3Od$!&w9&!2Yd$2O2SKQO2SKRQ3FQKQ!sz+!65p$SKSO!+t`&bf0Q2cg03Zn!,-|'KTO6Q>Hp+03Pf2!-'8%!sr+>CO2SKU!,7I$!s<,!2dt$KVQ8=QKRQKU!sB-!2dY%KR!-&lBKQQKQQ!,&Y$!u8%W!2dY%!2bD,KV!#?+_>SQ!2]0,>!2]0,KX!#=qd!s+$qO!61}$r!~l/!u'`=pQ!3%z049O3SKY!u#eSKZQ3]Q8FQ2c!s+$1QK!-<N$!y6%!w2a:Q>;!+o:-!u,%[!u,eQ21Q>C!tv$eQKNQKTO6SK\O8!|]'!2NW0!|J'Q!|E5=~!z%&]!|;,=~!|;-^!|;2!t:$Q>n!|-2!se'>kO2SK_!|-&!s<+!2O/$K`!|-$]QK_!sB-!2N|%K]!|-IKW!2N|%!2My,K!'#1`>sQ>vQ!{g~!{gc!'76$!{Wia!{W4^!{WlhQ>iQ!{Glk!{G3b!{G+!2;m1!{G>>\!{G&c!{G,>\!{G-d!{G8?<!{G2!se'?9O2SKe!{G&!s<+!2<E$Kf!{G$cQKe!sB-!2<:%Kc!{GL!2<:$!2;7,K!6Y=_Q?AQ?D!{G~!{Gd!'JK$!{Gig!{G4d!{Gk!'J^$!{Gk?9!{G3h!{G,!2%'0!{G?y!{G&i!{G-y!{G-j!{G9Y!{G2!se'?VO2SKk!{G&!s<+!2%[$Kl!{G$iQKk!sB-!2%P%Ki!{GMVQ?\Q!2$M,K!6{V_Q?^Q?a!{G~!{GePQ?Q!{Gjm!{G4j!{GlSQ?T!{GmV!{G3n!{G,!1nA0!{G>?G!{G&o!{G,?G!{G-p!{G9v!{G2!se'?sO2SKq!{G&!s<+!1nq$Kr!{G$oQKq!sB-!1nf%Ko!{GMsQ?yQ!1mc,K!/Dn`?{Q?~!{G~!{GemQ?n!{Gjs!{G4p!{GlpQ?q!{Gms!{G3t!{G+!1[W1!{G?d!{G&u!{G-d!{G-v!{G8@D!{G2!se'@AO2SKw!{G&!s<+!1\/$Kx!{G$uQKw!sB-!1[|%Ku!{GL!1[|$!1Zy,K!+I9`@IQ@L!{G~!{Gd!++2$!{Giy!{G4v!{Gk!++E$!{Gk@A!{G3z!{G,!1Hm0!{G>@2!{G&{!{G,@2!{G-|!{G9a!{G2!se'@^O2SK}!{G&!s<+!1IE$K~!{G${QK}!sB-!1I:%K{!{GM^Q@dQ!1H7,K!+E&`@fQ@i!{G~!{GeXQ@Y!{GiL0!{G4|!{Gl[Q@\!{Gm^!{G2L1!{G,!16'0!{G?O!{G%L2!{G-O!{G,L3!{G9~!{G1!se+@{O2SL!5IV%!s<+!16[%L5Q8=QL2QL4!sB-2!{G%L2!{GM{QA2Q!15M,L!1y3`A4QA7!{G~!{GeuQ@v!{Gj6!{G3L3!{GlxQ@y!{Gm{!{G37!{G+!0{A1!{G?l!{G&8!{G-l!{G-9!{G8AL!{G2!se'AIO2SL:!{G&!s<+!0{q$L;!{G$8QL:!sB-!0{f%L8!{GL!0{f$!0zc,L;!{GaQQAT!{G~!{Gd!+eq$!{Gi<!{G49!{Gk!+f+$!{GkAI!{G3=!{G,!0hW0!{G>A:!{G&>!{G,A:!{G-?!{G9i!{G2!se'AfO2SL@!{G&!s<+!0i/$LA!{G$>QL@!sB-!0h|%L>!{GMfQAlQ!0gy,LA!w_anQAq!{G~!{Ge`QAa!{GjB!{G4?!{GlcQAd!{Gmf!{G3C!{G+!0Um1!{G?W!{G&D!{G-W!{G-E!{G8B7!{G2!se'B4O2SLF!{G&!s<+!0VE$LG!{G$DQLF!sB-!0V:%LD!{GL!0V:$!0U7,LG!w_`B<QB?!{G~!{Ge}QA~!{GjH!{G4E!{Gk!,4V$!{GkB4!{G3I!{G,!0C60!{G?t!{G&J!{G-t!{G-K!{G9S!{G2!se'BPO2SLL!{G&!s<+!0Cf$LM!{G$JQLL!sB-!0C[%LJ!{GMPQBVQ!0BX,L!,b{`BXQB[!{G~!{Gd!,GX$!{GiN!{G4K!{GlMQBN!{GmP!{G3O!{G,!00L0!{G>BB!{G&P!{G,BB!{G-Q!{G9p!{G2!se'BmO2SLR!{G&!s<+!00|$LS!{G$PQLR!sB-!00q%LP!{GMmQBsQ!0/n,L!+B``BuQBx!{G~!{GegQBh!{GjT!{G4Q!{GljQBk!{Gmm!{G3U!{G+!/ub1!{G?^!{G&V!{G-^!{G-W!{G8C>!{G2!se'C;O2SLX!{G&!s<+!/v:$LY!{G$VQLX!sB-!/v/%LV!{GL!/v/$!/u+,L!+>Q`CCQCF!{G~!{Gd!,n&$!{Gi!$<'3LW!{Gk!,n=$!{GkC;!{G3[!{G,!/bx0!{G?{!{G&\!{G-{!{G-]!{G9[!{G2!se'CXO2SL^!{G&!s<+!/cP$L_!{G$\QL^!sB-!/cE%L\!{GMXQC^Q!/bB,L!3p>`C`QCc!{G~!{GeRQCS!{Gj`!{G4]!{GlUQCV!{GmX!{G3a!{G,!/Pe0!{G>CI!{G&b!{G,CI!{G-c!{G9t!{G2!se'CqO2SLd!{G&!s<+!/Q=$Le!{G$bQLd!sB-!/Q2%Lb!{GMqQCwQ!/P/,!-%PaCyQC|!{G~!{GekQCl!{Gjf!{G4c!{GlnQCo!{Gmq!{G3gO8O5Q8^QJzQJ{g03\DSLh!$dW&!$Ye+!s:/!$Yh&!s:/!$Yk&!s:/!$Yn&!s:/!$Yq&!s:/!$Yt&!s:/!$Yw&!s:/!$Yz&!s:/!$Y}&!s:/!$Z$&!s:/!$Z'&!s:/!$Z-&!s:/!$Z1&!s:/!$Z4&!s:/!$Z7&!s:,p!$Z:+p+043QKZQK\!y01CQ1\!$Y=,!'n&$bg03]XSLip,1SQ24Q!/2;$!}k$O2SLj!-Gy%1JQ1aQ1`!/6X$!s=/23Q!=B0%2Q12Q!8zc'2Q47O4Q4XQLj!/3s$SLkQ2xQ>B!zS`!$pT]!49T$!+O\Of0!+O[w!6<e$S!4^k$LleQLl!+Oh~!+OhE!4<5'!$w3G>UQ58!v5xQ>CQ4xO2e!s2&25O2eO7!z},>BO3!#3J'O9QKaQKb!{P6!$XR+!{P&Q!{K,LkQ=~!zG~!zGI!+aqOf0!+apx!zG&=~O2SLmeQLm!+b$~!+b$E!zGRu!zG}k!zG-k!zG2!4/S$!zG1gQKh!zG6!$WR+!zG8>\!zG~!zGJb!zGQ!+t,w!zG&>\O2SLneQLn!+t=~!+t=E!zGQ?C!zG|?9!zG,?9!zG2!3si$!zG1mQKn!zG7y!zGAy!zG~!zGI!,-COf0!,-Bx!zG'yO2SLoeQLo!,-R~!,-RE!zGR`!zG}V!zG-V!zG3y!zG5sQKt!zG6!$UR+!zG8?G!zG~!zGJM!zGR|!zG}?GO2SLpeQLp!,@g~!,@gE!zGR}!zG}s!zG-s!zG2!3L=$!zG1yQKz!zG7d!zGAd!zG~!zGJj!zGQ!,Rlw!zG'dO2SLqeQLq!,R|~!,R|E!zGQ@K!zG|@A!zG,@A!zG3d!zG4L0QL1!zG6!$SR+!zG8@2!zG~!zGI!,e&Of0!,e%x!zG&@2O2SLreQLr!,e9~!,e9E!zGRh!zG}^!zG-^!zG2!2|i$!zG16QL7!zG7O!zGAO!zG~!zGJU!zGQ!,w>w!zG'OO2SLseQLs!,wN~!,wNE!zGQA6!zG}{!zG-{!zG3O!zG5<QL=!zG7l!zGAl!zG~!zGJr!zGRR!zG~lO2SLteQLt!zG~!zGA!2U`%!zGQS!zG|AI!zG,AI!zG3l!zG5BQLC!zG6!$PR+!zG8A:!zG~!zGI!-CiOf0!-Chx!zG&A:O2SLueQLu!zG~!zGBb!zGVp!zG}f!zG-f!zG2!2AS$!zG1HQLI!zG7W!zGAW!zG~!zGJ]!zGQ!-U}w!zG'WO2SLveQL!-@M~!-@M@!2-4%!zGPB>!zG|B4!zG,B4!zG3W!zG5NQLO!zG7t!zGAt!zG~!zGJz!zGRY!zG~tO2SLweQLw!zG~!zGBL!zGVZ!zG}P!zG-P!zG3t!zG5TQLU!zG6!$MR+!zG8BB!zG~!zGI!-zPOf0!-zOx!zG&BBO2SLxeQLx!zG~!zGBi!zGVw!zG}m!zG-m!zG2!1^H$!zG1ZQL[!zG7^!zGA^!zG~!zGJd!zGQ!/4dw!zG'^O2SLyeQLy!zG~!zGA!1K%%!zGPCE!zG|C;!zG,C;!zG3^!zG5`QLa!zG7{!zGA{!zG~!zGI!/FzOf0!/Fyx!zG'{O2SLzeQLz!zG~!zGBT!zGVb!zG}X!zG-X!zG3{!zG5fQLg!zG6!$JR+!zG8CI!zG~!zGJO!zGRz!zG}CIO2SL{eQL{!zG~!zGBm!zGV{!zG}q!zG-q!zG2!0{a$!zG0!$RG$21Q1aQ>@O2!$RO%5!0Hq$!&$r%!&&x~!&&x~!&&xDp+044!5]P%!&'%MQJ{!,jQ'^!&4G&Jy!s3$M!&4T$!/oT&h!;SB&L!;RD$L|O2SL}Q5QQ1HO1SL~O3SM0!sa$!sZ,5PO2SM1!8vW3fh!8vT$M!;Dk/SM!sK4VO2SM4!8vQ$M5!sD3YO2SM6!8vN$M7!sD3\O2SM8!8vK$M9!sD3_O2SM:!8vH$M;!sD3bO2SM<!8vE$M=!sD3dO2SM>!8vB$M?!sD3gO2SM@!8v?$MA!sD3hO2SMB!8v<$MC!sD3kO2SMD!8v9$ME!sD3nO2SMF!8v6$MG!sA0rO2SMH!8v0$MIO2SMJO2SMKO2SMLO2SMMO2SMNO2SMOO2SM!w_$QO2SMRO2SMSO2Q3]!su%!ym&PO2!s6$IQ1=f0!uE$!yL$vSMTp+025QM1f`Q5PQ3U!0S-$Q5PQ6EQ1xQL!0v2$x!;Yg,bO1!yP$Q4XQ1xO!$O9$MU!$\y$O6Q8^QM3QMS!tU3T!tU2!yE,!t\%p+021QM2f`Q5T!tY-TQ!t'25QMR!t'3V!t'2W!s|-1mQM4f`Q5V!s|-V!s|37QMQ!s|3Y!s|2Z!s|/iQM6f`Q5Y!s|-Y!s|39QMP!s|3\!s|2]!s|/eQM8f`Q5\!s|-\!s|3;QMO!s|3_!s|2`!s|/aQM:f`Q5_!s|-_!s|3=QMN!s|3b!s|2c!s|/]QM<f`Q5b!s|-b!s|3?QMM!s|3d!s|2e!s|/YQM>f`Q5d!s|-d!s|3AQML!s|3gO2Q!{8$1UQM@f`Q5g!si-g!si3CQMK!si3h!tg2i!tg/QQMBf`Q5h!s|-h!s|3EQMJ!s|3k!s|2l!s|/MQMDf`Q5k!s|-k!s|3GQMI!s|3n!s|2q!s|/IQMFf`Q5n!s|-n!s|/!ss2r!ss2s!ss/HQMHf`Q5r!ss-r!ss-!#9p$!s$5g03^lQ1=Q!#9U$!0<W&4!9%E5!&E8%!0<W3g03_JQD8QL|!t:$1QL~fdQL|!5yG%=QL~O2SMVO6QM!9R%$=QL~!uB/L~!uB'QMV!#6i%L~!s=$eQ1~fi!t&$f0O6i3K1ApB213KO4!#<4%e!&IV$fbf1g03`Tf1QMUQ1{Q4rf0O5O2i3L2HrpB013!+f;$0O4O4i3M5Hsame!su$!;r6$ui3N5Hfill!s;$N!sA,3Mi3O3J!<-S$3Oi3P3J!<-q$3Pi3Q3J!</7$3Qi3R3J!</U$3Ri3S3J!</s$3Si3T3J!<09$3Ti3U2J9!s2$Ui3V2J8!s2$Vi3W2J7!s2$Wi3X2J6!s2$Xi3Y2J!tK%Yi3Z2J!tJ%Zi3[2J!tI%[i3\2J!tH%\i3]2J!tG%]i3^2J!tF%^i3_3F!u<&_i3`3F!u<&`i3a3F!u<&ai3b3F!u<&bi3c3F!u<&ci3d3F!u<&di3e2F!u<%ei3f2F!u<%fi3g2F!u<%gi3h2F!u<%hi3i2F!tK%ii3j2F!tJ%ji3k2F!tI%ki3l2F!tH%li3m2F!tG%mi3n2F!tF%ni3o2E!w^%oi3p2HF!s2$!<6A$w!{A%i3q3Hms!s?$qp!xL&r4__rc!s:$!y#%qi3s4Hinv!s4$s!#C^$n211100001012!s/$0!$ov$ui3t3Hf!sa%t!sSEu2HR!sR$u!sRC!s+$2!sL'0!sL-123000i3v1!zh%vi3w4Hsok!s4$wi3x3Hfb!s3$xi3y3Hv!s3%yi3z5Hpin!uy%zi3{4Hsc!v`%!9]}$=i3|3C4'!s9$|i3}4Hex!vc$3}i3~5Hbas!tC%~i403Hm!{}$40i413HfPpB0141i423HfS!s3$!u7,0!v1:433_!,ut$43!ud7!sS143HFf!sS$4!sSE52_H!sR$5!sR?!xv$462P2!sR$6i473P!,}h$47!wl+!u5<83P!,|<$48!xmD493P!,}z$49!sSE:3P!,|n$4:!ubE;3P!,|w$4;!t$E<3P!-#o$4<!sSE=3P!,}:$4=!tUE>3P!,}S$4>!sSE?3P!,}s$4?!sSE@3P!-$q$4@!sSEA3P!,~[$4A!sSEB3P!,~t$4B!sS=i4C4RODF!{V$Ci4D4RODS!s4$Di4E4Hst!|6$4Ei4F5Hsda8!sy$Fi4G4Hsda!s4$G!yf?214Gi4H4Hdo!sb%Hi4I3Hdo!s3$I!tj+!sa9Ii4J3Ht!}T$4Ji4K2H!s2%Ki4L3Htm!s3$Li4M4Htt!~@$4Mi4N4HS8!s4%Ni4O4Hsp!s4%Oi4P3Cml!tK$Pi4Q6Celems!s6$Q!t[?!vt%R5C!#33$014R!wKES3Cex!sS$S!sSET3Cst!sS$T!wx?U1a!uA$U!~C$!:PD$!#6V$!'P1$7!t8?!s^%0128i4V5Csta!t@%V!uqEW4Cop!sT%W!uCEX3Chm!sS$X!sSEY3Ch!wY%Y!sSEZ3CBC!sS$Z!sSE[3CD!#7g$[!zc+!sS<\3C!,Xg$4\!sSC!s+$9!tNC!s+$!#5==i4]1C!w[$]i4^3_!-02$4^i4_2M!tX%_!uZE`2M!#:5$`!t^G!#:-D!sL$5!uRH;!sLH<!sLH=!w:?!zv'45i4a2HD!s2$a!v:Eb4HPB'!sT$b!sTEc3HS!sS%c!w{?d3HL!#3U$di4e2MF!sY$ei4f3HAG!s3$f!sf+!|^<g3HR!{-%g!v>H>!zRA3pi4h3L!|%&hi4i2H!s2%ii4j2!{?&ji4k2DL!s2$!,Q3$ai4l2m!z7%li4m4reg!#5e$mo").
Qed.

Goal True. idtac "f2_fill OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma shl32_shr30 : forall x, 0 <= x -> x * 2 ^ 32 / 2 ^ 30 = x * 4.
Proof. intros x Hx. replace (x * 2 ^ 32) with (x * 4 * 2 ^ 30) by lia. apply Z.div_mul. lia. Qed.

Lemma f3_blk : forall regs m1 m DL HP BC',
  CI m1 m (U FC DL HP 1 (K - 1) DP BC' OL SL MC) -> LOC2 m1 -> arr_len HP = 573 ->
  (forall i, 0 <= i < tsize t -> 0 <= arr_get DL i < 65536) -> arr_len DL = tsize t ->
  F3REGS regs ->
  let h1 := arr_get HP (K - 1) in
  0 <= h1 < tsize t ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x4c0)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x578)) : word) m' s6u_rom)
    /\ CI m1 m' (U FC (arr_set DL h1 (wrap16 0)) HP 1 (K - 1) DP BC' OL SL MC)
    /\ GS R K 0
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m DL HP BC' HC HLOC LHP RDL LDL HF h1 Rh1.
  pose proof HC as (_ & _ & HAG0 & _). pose proof (LOC2_keep m1 m HAG0 HLOC) as ((C16 & C56 & C40 & C32 & C24 & C48) & C64 & C8). clear HAG0.
  open_ciT HC. destruct HF as ((P10 & P11 & P12 & P13 & P14 & P15 & P26 & P19 & P22 & P24 & P25 & P27 & P2) & P16).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  pose proof ml_range as Hml. pose proof base_range as Hbase. pose proof EXP_span as Hexp. pose proof STP_range as Hstp'.
  assert (Vh1 : hv HP (K - 1) = h1) by (subst h1; apply hv_get; lia).
  assert (Vl : pb DL h1 = arr_get DL h1) by (apply (pb_get DL); [intros q Hq; apply RDL; rewrite <- LDL; exact Hq | rewrite LDL; lia]).
  run_open 40%nat [false; false; false; false; false; false; false; false]
      [RVal (EVar 44); RVal (EVar 38)] (F2P ++ [(16, EVar 38)])
      [S; T; SP; E; 0; MC; K - 1; ML; BASE; 0; 0; 0; NHP; NDP; NT; 0; STP t; dsc_off t; EXP t; 0] FC DL HP DP BC'. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  all: dbg_left.
  nf_in Hms. rewrite !Vh1 in Hms.
  blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KDl h1] ltac:(split; [fregs HR Hfr | fr_weak Hfr]).
  all: f_equal; replace ((K - 1) * 2 ^ 32 + 4294967296) with (K * 2 ^ 32) by lia; rewrite shl32_shr30 by lia; lia.
Qed.

Goal True. idtac "f3_blk OK". exact I. Qed.

End PhaseF.
End Walk.
End FXG.
