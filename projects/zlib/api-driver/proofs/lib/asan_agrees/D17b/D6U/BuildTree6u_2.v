                                                  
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import BuildTree6u_1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6u_2 () := KReplay.lz_vm "#$mQC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel6ZIface3arrI!v>=Z!t:X4D17b3D6U=BuildTree6u_12CI!u/f>!sz+M!u>$bt_upd!vR25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!y1>Z01!s`>t!s`@2!u^f<DeflateState8sd_elemsC<!wTj23FXG4Walk5CREGSC9!t#T2E17BitsLib2BR!y>_6Segs6u8s6u_segs!sr_:TreesRod6uAtrees_rod_clear6u!u\Y6MemRel9!s7$_out!{znGB!tb`6mapped!zh<3sub!|&82ex00I8!tIT6CatSim6msteps00C!siU8PropExec4mkstK!#5gC!#6|,!u7-4True01!z5f7s6u_rom!vc=add!}/wMREGS!#8<;4bool!#4m=3lt!xI;q00!ylY9SymEx2Tac6reg_in!{Pm5CLOBIK!udA2!ye`getr!#4v`3BRH!shY8DSLayout8dsl_SIZE!x#=pow!t3b=p_pending_buf!xt9or!xt[!#3b%;sub_franges!vua6BR_out!ukb;dsl_scalars!sqb:dsl_arrays!#=Ae9!#?t'9tree_len!toc9dsl!xQ$AC!#@h7notK!#DUB2!tRY<!}m+Lib9BRT_cells!ya`5!si%!w1o4toff!uz<3nat!#H`-!sE71!t^p5tsize!#Hhl7arr_get!w>`4cell!xuf7dsc_off!sqf8BRT_descI!#GJq7!}2$id!#M5g!xF,:toff_!xK%!#7x;mu!w+Z8!#F+&3SDA!#Fui3R6uK!v{{!#Bk82eq01!tB|2!t$|3!#6\78eq_ind_r!xBb;sdesc_!#5RZ!xJ79trod_ok!#L9Z!z--TP!sicEXP!#RGr=sd_extra_base!t+wmax_length!~,<6modulo!#Fzl9toff_mod4!szm;elems_range!s|ntsize!#Vj%!s|m!#95%_val!vtnSDA!uvs9STP!sz&!|'a@!#TG$_rod_apartC4!z+&9micromega9SatDivModCZ_mod_nonneg!s,&!z]<>pow_pos!sN&I!#R|<!#PK<:pow!sf&!#NQ<list01I!u/5:ZM!s1';!t#%!v?$!#cA=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#H%<!v>%!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!#V_A1!sxA=!sx0C!zN<4find!vDE!vgF7!#3na5tr_lo!skfhi!skb8tr_sdesc!ukE4!#_4u2C!#dxY:!#^2$Expr2zw!#C-dApi6u:call_fram!#JT<8ltb_spec!#3r;8BoolSpec00!vPv8node_lt2!~tI5!u?<4la!}//5Lists7ListDef6Forall02I!#R#X!wd%8sidecond!#]j[!sn'c_deno!#S]Y!#dN+3mkEC!#V];app!#<EA2!tOc6NoVal!#C'm3stF!v4dF0'K!xVi1K!#}y?5Instr;branch_!sX$3K!~^c4e!#:z$!sni!u8U5!tHj!v$k9!#6Pde!#;m6!#Dn:!#48D5Psatz06!sOK!sxL5!sOK7!uFN!#A<6!#FP+3!sD@!#CUE5!#6rB1!#6&_9scs!#6'h=!t^%_of_rev!#\073and!t~[!t7,7pins_ok!#I4<prod00I!|-i0K!t6A1!#8p+7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#?E<;le_preorder!v-<:comparison!uD>!sL/2!~revv!xVc8vb_goals!uO<3nat!#g0g;LmatchModel8pb!#Us^7TreeMem8hv!#W^[!tm@w!tm'!y&;=mod_pos_bound!#`K}it!#@$m8stree_dl!z9d3vf!#3jc8f!z:&!#4[crg!so$!#G?_6regi!}s$!slg!#9#`7flat_ok!#G><snd!t0`6sok!t/@fst!$Ca:?!s<2>Riscv!sE+8store_ok!xEc>symex_!su+!#=]4;Zify!#8N+w_iff_rev!#`X2Peano2le!#]C7!sk/5mkrel!#iF<of_nat!sF34Znat5Nat2Z6inj_leC!$6J?;bv_unsigned!t_B7!uL&!sMB9and_morph!#q>8!v6%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!w2Eapp!w2=to!w2$!#3kb!~z&!#3kc;!zL&oun!$9zv4stC2!#4%_9sym_state01!#K}i6!snj4!snj=!#80`sentry!#80b!sl&1I!wsj!#Y~`3run!{Ad!uH$!t]%!#8`;6!#x:$!$QZ=N00!#5N@5bv_eq!#;``regs!#9R[!x1+_reg!#?]dchanged!sndsr_pi!$:HZ!uJ&5sr_i!#>Rainv!vyc4s_pc!sh`9mem!#S3^!v-+_log!$FDU7CatExec6wbytes!#A;J6BvBase=Z_to_le_!sc&!{u?4BvWf!$1|9x!#DpZ!$81/<BRT_heap_len!#hkH!tEZ!$E7&7BR_eqst!#M$e!$\N1<!$\N$_cong!$2nbB!$W61_w!$KuZRomRead<wr_ok_!yI&!sq`:!sq%!#C4$!y266!$5j$!{@^D!#7p$_!zi1!|{Y!$@l$@!s7$_out!uy`!st'!$L],_here!ubWStoreOk<!t^%_grows!$9Z;tra!#6}a6s!$DR$3!~O%7tactics<f_equal_help!#dGJ4!#c7=3Pol!$i|>1Z03!#:-b:!$Vp$_sub!#v'{ge2".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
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
      split; [ eapply BR_eqst; [exact HB2|]; clear HB2; st_eqT; try reflexivity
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

Local Ltac nf_in H :=
  let T := type of H in let T' := eval cbn [BuildTree6u_1.stF] in T in symex_recast H T'.


(* [comment removed for export] *)
Definition VB2 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 300);
   (36%nat, 600); (37%nat, 600); (38%nat, 600); (39%nat, 2 ^ 63); (40%nat, 600); (41%nat, 600);
   (42%nat, 65536); (43%nat, 65536); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64);
   (47%nat, 2 ^ 64); (48%nat, 2 ^ 32); (49%nat, 3000); (50%nat, 2 ^ 64); (51%nat, 2 ^ 64)].

Definition stC2 : cfg := CFG FB [] [EVar 1%nat] [(addr! (AddrU.f_build_tree + 0x198)); (addr! (AddrU.f_build_tree + 0xa0c)); (addr! (AddrU.f_build_tree + 0xa40))] [].
Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with stC2 VB2 fuel dirs rds pins pv FC DL HP DP BC.

Local Ltac run_open fuel dirs rds pins pv FC DL HP DP BC := run_with_open stC2 VB2 fuel dirs rds pins pv FC DL HP DP BC.
Local Abbreviation NSTP := (2 ^ 64 - 1 - STP t).

(* [comment removed for export] *)
Lemma node_lt2 : forall mc, mc < 2 -> Z.land (0 - (if mc <? 2 then 1 else 0)) (mc + 1) = mc + 1.
Proof. intros mc H. rewrite (proj2 (Z.ltb_lt mc 2) H). change (0 - 1) with (-1). apply Z.land_m1_l. Qed.
Lemma node_ge2 : forall mc, 2 <= mc -> Z.land (0 - (if mc <? 2 then 1 else 0)) (mc + 1) = 0.
Proof. intros mc H. rewrite (proj2 (Z.ltb_ge mc 2) H). apply Z.land_0_l. Qed.

(* [comment removed for export] *)
Lemma wrap64_mod_add : forall x k, wrap64 (x mod 2 ^ 64 + k) = wrap64 (x + k).
Proof. intros. rewrite !wrap64_mod. rewrite Z.add_mod_idemp_l by lia. reflexivity. Qed.
Lemma wrap64_mod_sub : forall x k, wrap64 (x mod 2 ^ 64 - k) = wrap64 (x - k).
Proof. intros x k. replace (x mod 2 ^ 64 - k) with (x mod 2 ^ 64 + (- k)) by lia. rewrite wrap64_mod_add. f_equal. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma stree_has_STP : stree_has t = true <-> STP t <> 0.
Proof. destruct t; cbn; split; intros; try congruence; lia. Qed.

Definition slen : Z := match t with TL => 288 | TD => 30 | TB => 1 end.

Lemma stree_Len_dl : forall n, stree_Len t n = arr_get stree_dl n.
Proof. intros n. unfold BuildTree6u_1.stree_dl. destruct t; cbn [stree_Len]; rewrite ?arr_get_make; reflexivity. Qed.

Lemma stree_dl_bound : forall n, 0 <= n < slen -> 0 <= arr_get stree_dl n < 16.
Proof.
  intros n _. unfold BuildTree6u_1.stree_dl. destruct t.
  - pose proof (static_ltree_dl_bound n). lia.
  - pose proof (static_dtree_dl_bound n). lia.
  - rewrite arr_get_make. lia.
Qed.

Lemma slen_ge : STP t <> 0 -> 3 <= slen.
Proof. unfold slen. destruct t; cbn; intros; lia. Qed.

Lemma stree_cells : forall m, trees_rod_clear6u m -> STP t <> 0 ->
  cells s6u_segs m (STP t + 2) 4 2 slen (arr_get stree_dl).
Proof.
  intros m HRC Hst. unfold BuildTree6u_1.stree_dl, slen. destruct t; cbn [TreesRod.STP].
  - exact (proj2 (static_ltree_cells R6u _ m trod_ok6u HRC)).
  - exact (proj2 (static_dtree_cells R6u _ m trod_ok6u HRC)).
  - exfalso. apply Hst. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma stree_pb : forall n, 0 <= n < slen -> pb stree_dl n = arr_get stree_dl n.
Proof. intros n Hn. unfold pb. apply Z.mod_small. pose proof (stree_dl_bound n Hn). lia. Qed.

Lemma STP_rod : STP t <> 0 -> AddrU.d__dist_code <= STP t /\ STP t + 2 + 4 * slen <= (addr! (AddrU.d_base_dist + AddrU.dz_base_dist)) /\ STP t mod 2 = 0.   (* B3: the static trees are 2-aligned in the dsl build *)
Proof. unfold slen. destruct t; cbn; intros; repeat split; try lia; reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition DREGS (R : bvmap 5 word) (hl mc : Z) : Prop :=
  getr R 22 = zw T /\ getr R 25 = zw (S + 5300) /\ getr R 26 = zw (S + 2047) /\ getr R 2 = zw SP
  /\ getr R 29 = zw mc /\ getr R 6 = zw hl.

(* [comment removed for export] *)
Definition CB (R : bvmap 5 word) : Prop :=
  getr R 22 = zw T /\ getr R 25 = zw (S + 5300) /\ getr R 26 = zw (S + 2047) /\ getr R 10 = zw (STP t) /\ getr R 2 = zw SP
  /\ getr R 11 = zw (S + 3008) /\ getr R 12 = zw NHP /\ getr R 13 = zw NSTP /\ getr R 14 = zw 2 /\ getr R 15 = zw 572
  /\ getr R 16 = zw (S + 5308) /\ getr R 17 = zw NDP /\ getr R 5 = zw 1.
Definition CBP : list (Z * expr) :=
  [(22, EVar 33); (25, EAdd (EVar 32) (ELit 5300)); (26, EAdd (EVar 32) (ELit 2047)); (10, EVar 48); (2, EVar 34);
   (11, EAdd (EVar 32) (ELit 3008)); (12, EVar 44); (13, EVar 47); (14, ELit 2); (15, ELit 572);
   (16, EAdd (EVar 32) (ELit 5308)); (17, EVar 45); (5, ELit 1)].
Definition CREGS (R : bvmap 5 word) (hl mc : Z) : Prop :=
  CB R /\ getr R 7 = zw mc /\ getr R 29 = zw mc /\ getr R 6 = zw hl.
(* [comment removed for export] *)
Definition MREGS (R : bvmap 5 word) (hl mc' node : Z) : Prop :=
  CB R /\ getr R 6 = zw (4 * hl + 4) /\ getr R 29 = zw mc' /\ getr R 31 = zw mc' /\ getr R 7 = zw node.
Definition MP : list (Z * expr) :=
  CBP ++ [(6, EAdd (EShl (EVar 37) 2) (ELit 4)); (29, EVar 38); (31, EVar 38); (7, EVar 36)].

Section PhaseC.
Variables (DL : arr) (HM : Z) (BC : arr) (MC : Z).
Local Abbreviation W FC HP HL DP OL SL := (U FC DL HP HL HM DP BC OL SL MC).

(* [comment removed for export] *)
Definition l2node (mc : Z) : Z * Z := if mc <? 2 then (mc + 1, mc + 1) else (0, mc).

Definition L2 (X : deflate_state) (mc : Z) : deflate_state * Z := build_tree_loop2 2 X t mc.

Lemma L2_out : forall f FC HP HL DP OL SL mc, 2 <= HL ->
  build_tree_loop2 f (W FC HP HL DP OL SL) t mc = (W FC HP HL DP OL SL, mc).
Proof.
  intros [|f] FC HP HL DP OL SL mc Hhl; [reflexivity|]. cbn [build_tree_loop2]. autorewrite with btupd.
  replace (HL <? 2) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma L2_step : forall f FC HP HL DP OL SL mc, HL < 2 ->
  build_tree_loop2 (Datatypes.S f) (W FC HP HL DP OL SL) t mc =
    (let '(node, mc') := l2node mc in
     build_tree_loop2 f
       (W (arr_set FC node (wrap16 1)) (arr_set HP (HL + 1) node) (HL + 1) (arr_set DP node (wrap8 0)) (wrap64 (OL - 1))
          (if stree_has t then wrap64 (SL - stree_Len t node) else SL)) t mc').
Proof.
  intros f FC HP HL DP OL SL mc Hhl. cbn [build_tree_loop2]. autorewrite with btupd.
  replace (HL <? 2) with true by (symmetry; apply Z.ltb_lt; lia). unfold l2node.
  destruct (mc <? 2); autorewrite with btupd; destruct (stree_has t); autorewrite with btupd; reflexivity.
Qed.

Lemma L2_ge2 : forall FC HP HL DP OL SL mc, 2 <= HL -> L2 (W FC HP HL DP OL SL) mc = (W FC HP HL DP OL SL, mc).
Proof. intros. unfold L2. apply L2_out. assumption. Qed.

Local Ltac dregs HR Hfr := unfold DREGS; repeat split; reg1 HR Hfr.
Local Ltac cregs HR Hfr := unfold CREGS, MREGS, CB; repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
Lemma c_disp : forall regs m1 m FC HP HL DP OL SL mc,
  CI m1 m (W FC HP HL DP OL SL) -> LOC m1 -> 0 <= HL < 600 ->
  L1REGS regs E mc ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x18c)) : word) m s6u_rom)
           (mkst R (if HL <? 2 then ((waddr! (AddrU.f_build_tree + 0xa0c)) : word) else ((waddr! (AddrU.f_build_tree + 0x198)) : word)) m s6u_rom)
    /\ (if HL <? 2 then CREGS R HL mc else DREGS R HL mc)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC HP HL DP OL SL mc HC HLOC Hhl HR0.
  pose proof HC as (_ & _ & HAG0 & _). pose proof (LOC_keep m1 m HAG0 HLOC) as (C16 & C56 & C40 & C32 & C24 & C48). clear HAG0.
  open_ciT HC.
  destruct HR0 as (P22 & P26 & P25 & P10 & P11 & P12 & P13 & P14 & P15 & P29 & P16 & P17 & P5 & P6 & P7 & P28 & P2).
  destruct (Z.ltb_spec HL 2) as [Ch|Ch].
  - run_open 30%nat [true; false] [RVal (EVar 37); RVal (EVar 32)]
        [(22, EVar 33); (26, EAdd (EVar 32) (ELit 2047)); (25, EAdd (EVar 32) (ELit 5300)); (10, EVar 48); (2, EVar 34)]
        [S; T; SP; E; 0; HL; 0; 0; 0; 0; 0; 0; NHP; NDP; NT; NSTP; STP t; dsc_off t; 0; 0] FC DL HP DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [cregs HR Hfr | fr_weak Hfr].
  - run_open 30%nat [false] [RVal (EVar 37)]
        [(22, EVar 33); (26, EAdd (EVar 32) (ELit 2047)); (25, EAdd (EVar 32) (ELit 5300)); (10, EVar 48); (2, EVar 34)]
        [S; T; SP; E; 0; HL; 0; 0; 0; 0; 0; 0; NHP; NDP; NT; NSTP; STP t; dsc_off t; 0; 0] FC DL HP DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [dregs HR Hfr | fr_weak Hfr].
Qed.

Goal True. idtac "c_disp OK". exact I. Qed.

(* [comment removed for export] *)
Lemma c_h1 : forall regs m1 m FC HP HL DP OL SL mc,
  CI m1 m (W FC HP HL DP OL SL) -> 0 <= HL < 2 -> 0 <= mc < E ->
  CREGS regs HL mc ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0xa0c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0xa40)) : word) m' s6u_rom)
    /\ CI m1 m' (W FC HP (HL + 1) DP OL SL)
    /\ MREGS R HL (if mc <? 2 then mc + 1 else mc) (if mc <? 2 then mc + 1 else 0)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_BuildTree6u_2 ()) [] "#2i1p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003nS1CQ1Cg005<S1DQ1CQ1D!s%%g005ZS1Ep,1Fp,4mem0p,1Sp,1pp,3PBLp,2spf8f7g006gS1Fp,2dsp,1tf6p,2DLf5f4p,2HMf3p,2BCf2f1p,2MCO<O9g008@S1Gg008[S1Hg0097S1If5O2S1Jg009US1Kf5g00:1S1L!v%/MO2O2Q1GQ1HQ1If2O2S1NQ1Kf2g00:OS1Op,1tO1O2O2g00;hf<f7f3O3Q!t?$=AS1Pg00>BS1QQ!t%&!s%+1!wJ71!s/11!tY+RO1S1SO1S1TO1S1UO1!s$'S1VO1S1W!s8,!s<%X!t@71Q!sO5Y!ti:1Q1V!sR1O1S1Z!wo<f;Q!wc/:!wc%9f8!wc%7!wc%6f5!wc';!vE%?NS1[f;O1!s5%@gS1\g00An!t,%2spO2S1]f<f;O3g00C;S1^f;g00D?S1_Q1_!sK$!u<-!v<&S1`O2S1a!s@$!{%$bO2S1c!uf7!{W$d!u_/eO3!xF&D\S1fQ1>!s%$fQ!{<$!tz%E6S1gQ1Qg00F9S1hp,2fxf@g00G:S1iQ1<!t:4!wN+1!s5:!}b$jO1S1kO1S1l!t^'m!wR3!s=%ng00G]S1oO3S1pf>g00H9S1qO5Q!t^'1Q!tY31!s+-!s8+!t/:rQ!t&%sf0Q1qO5S1t!{G$Q!}jD?f0!y$0=!y$%<g00IDS1uf;!ta$3O1O2S1v!y=%:!y=%!yM%!}z%!w2%IaS1wf1!xg$K:S1x!#3C$KZS1yf7Q1MO2S1zQ1uf7!s}/{f7n010!s#$20000Q!s`$Q1zQ1{Q1I!sC1O4Q16Q15O1S1|g00L7S1}Q1xg00LQS1~f0g00MXS20!y0$NhS21O3S22Q1}!#5k$OHS23f3f1O2S24Q23fB!s2%5O3!#5m$i201rpB1120O2O2O2i212m'pB0121O2i221R!s3$2O2f3Q1PQ1QQ1XQ1YQ!}4?=!w20<!w2%;!vn$HMf9!vu%8!}=$!}4+Q1[f>!}/$Q1\Q1]f?f>O3Q1^f>Q1cQ!{j'!sP&?!sP/@f?!sP%?!sP,Q!|57Q!|0$!zK+DQ1pfB!y`$Q!y`LC!y`2A!uT%@Q1uf?!x\-26!ud%>!ud%=!u}$!y[+Q!yV$?!xo'yf;!yL%27Q1vf;!y=8!sB$!y=8|Q!xd'Q!xV%Ff1O2!xS'!xN/!xH'!xC+0Q1[fA!vl/CfB!vl%B!vl/!sD'DfC!sD%C!sD'!w0GHQ1pfF!w0RG!w02E!w0%DQ1ufC!w0,!w,%B!w,%Af@!w,5C!w,,?!w,&8Q26f?!w,98Q26!w,IJ!w,O!v]$FfE!v]%F!v]'p,3HLbg00PI!v-%!v#/O4!u;$!#>4%p,1SO2S29!s5$up,1Sg00QKS2:O2S2;g00RSS2<Q1M!v=$1!s%1!#=U$2=O1S2>O1S2?O1S2@O1S2AO2S2BO2O2S2C!tA/g00S0S2Dp,1pO1O2!tH%Q!s7'!tt&2S2EQ!sf'F!#5z$T=S2!sk$2;Q!sf12E!u?%O2S2H!sS&WS2!uu$!uM&!#8n&kO1!s\%L!#;]$2J!yR%!sS8!#:s1!s2/4O1S2KO1S2LO1S2MO1S2NO1S2O!v2%P!#9\'2Q1M!t2A1Q!sU1LQ17O1S2QO3!sZ'!v=23!y'%S2RO2S2!x1$T!|DGMQ1pfK!|DRL!|D2J!|D%IQ1ufH!#4N-U!|G%G!|G%F!|m$!|G2H!|G,D!|G&VQ1ufD!sn/WfD!|V9VQ2W!|VIO!|VN2CQ2T!wf$FQ2S!veGQQ1pfO!veRP!ve2N!ve%MQ1ufL!uu/X!ve%K!ve%JfI!ve5L!ve,H!ve&YQ2UfH!vV9YQ2U!vVIS!vVO!vM%GQ2HQ2R!vVGUQ1pfS!vVRT!vV2R!vV%QQ1ufP!#7[2O!vS%NfM!vS5P!vS,L!vS&ZQ2XfL!vS9ZQ2X!vSIW!vSOHQ2Rg00U`!#A/HT!ur0S!ur%RfQ!ue%P!ue%O!yc$MCO<S2[fFO<!#5Z$VeS2\!t5/fT!t+'Q2[O8!sL%X0S2]Q1Q!sC%Q2[O4!s?%Y:S2^Q2[!#L&&ZQS2_!sO'p!sO'Q1\!u4-fT!xD&^!su':!s7,!#4t3!#E'$[ZS2`!vo$A!sl'0O1g00\3S2aQ1@O1S2bO3O1S2cQ!sQ'fVf1O1Q!s?%!#ER&31x!wF$!#5v%!s$'!zc$!v$1U!v$+!v~/T!v~%S!y{$HM!w,$BCfP!yn$!v~%d!vV$Q!vQ%!sl$Q2d!v$%2^Q2d!#A/$!vG%U!vG%d!vG7U!v6+U!vG3U!vG7Q!ur/W!ur4!um5!}GGZQ1pfX!}GRY!}G2W!vS%VQ1ufU!#4w-e!vc%T!vc%!vs%!}J2U!}J,Q!}J&fQ1ufQ!sn/gfQ!}Y9fQ2g!}YI\!}YO!y@1W!y@8V!uk%U!uT$HM!}P$BC!}P&!u[$!y=-X!#>/$!vR6fU!vB:S2h!yk,h!yk/X!yk%h!yk7X!yZ+X!yk3X!ykDZ!ykH!uJ'Y!uJ4X!uJ%W!v:$HM!uQ$BCfT!v:$!uJ%i!uJ,i!uJ/Y!uJ%i!uJ7Y!u9+Y!uJ3Y!uJD[!uJD!|5G^Q1pf\!|5R]!|52[!v=%ZQ1ufY!{E/j!vM%X!vM%!v]%!|52Y!|5,U!|5&kQ2efU!{~9kQ2e!{~I`!{~O!xf$[!xf4Z!uO%Yf!#@G%W!u?%!{B%!u?$!xc'!v,7fY!uu:S2l!y9/\!y9%l!y97\!y$+\!y93\!y9D^!y9F!u44\!u4%[!us$HM!u;$BCfX!us$!u4%m!u4/]!u4%m!u47]!t{+]!u43]!u4D_!u4B!{EGbQ1pf`!{ERa!{E2_!v0%^Q1uf]!{E/n!v@%\!v@%!vP%!{E2]!{E,Y!{E&oQ2jfY!{E9oQ2j!{EId!{EO!xP1^!uF%]!u/$HM!zn$BC!zn&!u6$!xM-`!#8n3!v,'f]!uu;!xx6`!xg+`!xx3`!xxDb!xxD!t|'a!t|4`!t|%_!ul$HM!u'$BCf\!ul$!t|;a!tk+a!t|3a!t|Dc!t|@!ztGfQ1pfd!ztRe!zt2c!uo%bQ1ufa!zt/p!v#%`!v#%!v7%!zt2a!zt,]!zt&qQ2nf]!zt9qQ2n!ztIh!ztO!x@$c!x@4b!uO%a!u8$HM!zN$BC!zN&!x@;d!x/+d!x@3d!x@Df!x@B!t;3e!t&+e!t;3e!t;Dg!t;>!ySGjQ1pfh!ySRi!yS2g!w&%fQ1ufe!yS/r!w:%d!w:%c!wS$!yS2e!yS,a!yS&sQ2pfa!yS9sQ2p!ySIl!#axO!wW/g!wF+h!wW3h!wWDj!wW@!sk$i!s|3i!s|Dk!s|<!xSGnQ1pfl!xSRm!xS2k!xS%jQ1ufi!xS/t!xS%h!xS%gff!xS5i!xS,e!xS&uQ2rfe!xS9uQ2r!xSIp!xSO^fk!w@3l!w@Dn!w@>!si$m!siDo!si:!x%GrQ1pfp!x%Rq!x%2o!x%%nQ1ufm!#[p2l!w~%kfj!w~5m!w~,i!w~&vQ2tfi!w~9vQ2t!w~It!w~Qo!w&Dr!w&:g00\U!#\PG!vM,qfp!vO%of!#C:%m!vB%l!{k$MCfcOG!#[Q$]bS2wQ1Qfq!#mL+^eS2xp!$+a%S2yQ2Qg00`7S2zQ2zg00`VS2{!#j<$|g00a5S2}!sV%g00bHS2~Q1DfpO2S30O7Q1GQ!t2,Q2y!wO%31Q2QQ2|Q!sb'Q!s]$!u/$O2S32!s`3!{a$1!$$64!#k>$LO!#~Q233O2S34!t4$z!s%$|O1S35O1S36!so$1!#lu,1Q!$&6+S37!s,%8!tb%foO!t\C!#p[-2Q!$%E'39O1S3:!t#,;O2S3<!{%'!td${O1Q!t8+mO!unL1Q2MO1S3=O1S3>!uq-2S3?Q1MQ2|!s]$!tQ$@!v|+BCO2S3A!t4$g00cZS3B!uK=2Q39!t%,S3!sc$DQ36fnO5Q1GQ!sc<2Q!un/EO2S3FQ3!#{@$!saD!vh+2N!sf%G!uV1H!xA'!s%$36O1S3IO1S3JO1S3KO1S3Lfl!t5E!s%$!#rH$!t,/MQ3LfkO5!sb-!|,,d\S3N!|,+3OQ2JO2S3P!uS%MCO5O2!s$3!x@,rQ!|_$!{_5fqO2S3Q!xl/rQ!|35!{~1rQ!{G%36Q38Q!||1rQ!z#?nO!so3!yJ'3@Q!y5&!uu&rQ!x`%o!vn/rQ!x=9rQ3HQ3Lfm!s;2!vq$l!vq+rQ!vO?!#9OFwQ1pfu!#9OQv!#9O1t!#5~$sQ1ufr!#>R,3!#g]%q!#66$pfo!#9R4r!#9R+n!#5%%SQ1ufn!sn/Tfn!#9a73SQ3T!#9aHy!#JcN!x;$t!yz<sO2S3U!xg/u!yzDu!yz1!sd3!yz8!{-1u!ys>u!ys&r!yF/u!ys:u!ys&p!s;2!ys$o!ys+u!ysB!tf'v!urDv!ur0!vb%tO!sI3!|u>r!sS4!v$<v!v$&s!uS/v!v$:v!v$&q!s;2M!v='!s8+!v$<!|sG{Q1pfy!|sRz!|s2x!|s%wQ1ufv!|'/!#h,%u!|s%tfs!|s5v!|s,r!|s&WQ3Rfr!|d9WQ3R!|dI}!|dTx!yDDy!yD6wO!sI3!yD>u!sS4!yD<y!yD&v!xo/y!yD:y!yD&t!s;2!yD$s!yD+y!yD@!td'z!u\6x!u/1z!u\@v!sS4!u\<z!u\&w!u//z!u\:z!u\&u!s;2M!uq'!s8+!u\:!{xFp+01@Q1pf}!{{R~!{{2|!{{%{Q1ufz!{{/!#kB%y!{{%xfw!{{5z!{{,v!{{&YQ3Vfv!{{9YQ3V!{{Hp+01B!{~T|!x~6zO2S3Z!xT/}!y%@y!y%1}!y%>}!y%&z!xT/}!y%:}!y%&x!s;2!y%$w!y%+}!y%>!tb'~!#;1:!u]0~!u0>~!u0&{!t[/~!u0:~!u0&y!s;2M!uE'!s8+!u08!{1JDQ1p!xd$!{4Qp+01!$F'1p+01!$F-$!|1&uf~!{=/[!{=%}!{=%|f{!{=5~!{=,z!{=&\Q3Xfz!{=9\Q3X!{=LF!{=S!uF$!zr@|!zr0!vd%!xk<!sE&!xn$~!xA-!s>&!xq7!sA&!xt$|!s>5!xw${!xw'!s;&!xz:!tr-C!trAC!tr%!x2$!tB2C!tu=C!tu&}!s>5M!u5'!s;/!tu6!zoJH!zo&F!zoUG!zo5E!zo+DQ1u!tk%!zr-!#rP$!vy$!zu$p!{J$+01!$J#4!sb&!z~'~!z~&^Q3[f~!z~9^Q3[!z~LJ!z~WE!xZAF!xZ,C!x#2F!xZ=F!xZ%!v&$!sA5M!sA&@!x`/F!x`:!sa-G!tZ,D!s|2G!tZ=G!tZ,B!sA5M!tu-!s>/!tZ4!z:JL!z:&J!z:UK!z:5I!z:+H!z:&G!z:/_!z:+F!z:+E!v=$!z:8G!z:+p!zH%!z=$`Q3]!s6$!z@9`Q3]!z@LN!z@N!w4+I!xE,F!wg2J!xE=J!xE,E!sA5!xE'D!xE/J!xE8!s_-K!t==K!t=,F!sA5M!tX-!s>/!t=2!yZJP!yZ&N!yZUO!yZ5M!yZ+L!yZ&K!yZ/a!yZ+J!yZ+Ip+01H!yZ8K!yZ0G!yZ&bQ3_!s6$!yZ9bQ3_!yZLR!yZWM!x$=N!x$,I!sA5!x$'H!x$/N!x$6!s]-O!sx,J!sx2O!sx,I!sx/O!sx2!xxJT!xx&R!xxUS!xx5Q!xx+P!xx&O!xx/c!xx+N!xx+!s5$L!xx8O!xx0K!xx&dQ3a!s6$!xx9dQ3a!xxLV!xxWQ!wc,L!wc2R!wc,L!wc/R!wc4!s[-S!s[,M!s[/S!s[0!x>JX!x>&V!x>UW!x>5U!x>+T!x>&S!x>,!x;+R!x;+!u-$P!x;8S!x;0O!x;&eQ3c!s6$!x;9eQ3c!x;LZ!x;WU!wC,O!wC/V!wC0g00eg!#uUP!vp$!sp$!vb+U!vg$!vU+S!vU+R!vZ%,2M!#5s$OG!y70WQ3OQ3LQ2y!tp/WQ1u!s?$@O2S3fQ3Lg00g3S3gQ1Dp,1t!t{+i241tn011240003!vi%S3h!zH4X!t78XQ!t+$Q3h!zDL]!zD&[!zDU\!zD5Z!v`+Y!zD&X!zD6W!vm+Vp!zy&!zD5X!zD0T!zD&i!s}&T!#4[-j!s8$!zV9iQ3j!zVL_!zVWZ!wQ8[!wQ-!xQ$3gQ3gg00hMS3kf0!$oL%!$d4$!#tq'T!#uW+lQ2xf0O1!xg%!$ia%x!$X-%ieS3mQ2QQ2}!sJ%O2!so-!$hE-!#uk$KO1S3n!#td/!t3$o!t+,!#Ql&!sw&Q1H!s2&Q38O!#HP'!$vsH!vj$!y2'!x=%^!y0+]p+01\!x{+[!x{+Zp+01!$AZ';!tg'I!s=$O2Q1K!s0$Q1Of2!uj&!$Sw0p+01a!tX'!tM+!xH$`!tM+_!t\'!tM%]!tM+\!t\'!tM$8!$K{$p+01b!#xU$!su&4!t4&!su&`!sz%!su'^!su+!u]+!$;y%!$DS+f5!s|&!si&a!to'!si%_!si+^!to'!si$1!#Nf+d!#z:&2xf6!wt$!#h5&f6!$%N'+01cO2O7!s],e!#z5+Q2xf7!xV%M!se/7!#hr&!{/+f!s[-3Nf8!t=%JO2!#;7,!sS+g!sP-9!sP$3L!t@-!s9$!sV/h!t'1:!sY%@!s^%3gQ1Df:!xM+!#5n2O5!}v$Dg00jBS3pg00kES3qf;O2!sc&;!sc=3i253Csd!~E$5i264Cdyn!s4$6i273Cmc!s3$7i283CDL!s3$8i293CFC!s3$9i2:3HT!s@%:i2;3Ha!%$O$;i2<3Hs!sg%<i2=3H!st&=i2>2HB!s2$>i2?3HttpB212?f0Q3kg00lPS3r!~|+!~e$Q3r!~f3!s9$Q!~b'!sG&O2Q!~08!sf+H!s3'!~2Z!{%+Q3r!zZ'!{&%!|K+!{&%Z!{&+Yp+01X!~39XO2S3s!~6&XQ1O!u>,!~75`!~73!tR&_!tR+!|=+!tR%\!tR+[!ta'!~83a!~8/!sv&!#30S!~9/!sj&!~}T!~:-c!|>,!v,&S3t!}W+!x+%!~?+bO2S3u!~B/dQ1uQ3t!~51!xb&!~60!~k/3N!t9+v!~:<fQ3v!}M$t!~P3!s?$!}k&1XO5g00mjS3wQ1DQ1X!#;|%5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!|'%!|%%nDS3x!|%3x!|%5x!|%0x!|%Ax!|%/x!|%gxp!|%\!{t2x!{tO!tE$!{tnxp!{texp!{to!v,$S3!$-%+!ww&!{g6y!{g3x!{gD!t+&z!{g?z!{g$y!{g5z!{g,YO5Q!{b&Y!{bmo^S3{!{b3{!{b5{!{b0{!{bA{!{b/{!{bg{p!{bk{!{bO!tE$!{bn{p!{be{p!{bo!v,$S3|!{9-{!{b:|!{b3{!{bD!t+&}!{b?}!{b$|!{b5}!{b,Z!{b,Z!{bg!#C<%10301010!#\Z$p+01SftfpflfWfSf6f2f1O:i2@2t0!s^$@!#DG$Q3pQ3qp,1tO2S3~Q3hO3g0118S40!sE$h!s+$!uD'^!#Nq$f0O5i2A1z!tW$Af1Q3~f0O6!sO,]!#OB&~O5g011VQ3q!sj'g012aS4!tx$L!tI$6Q!#Tg-^Q3~Q3Lg0142!tk,42!#]51^!vx$~!$Cq$43!sX%55!sX-4!sX:3@O2S45Q36g0168S46!$3A$!sU:1L!%:8$2S47Q36Q!%T&'5!sR9!#Pm$RO1S48O1S49!sb%:!t>%7VS4;!sg'!#3Q+!tF-_!uv%Q!uh4_Q!u]$Q!uO4_Q!uD$Q!u?:_Q!u/=_Q!tg$Q!tb3!#XjId!#Xj%b!#XjTc!#Xj4!~i-!#Wk%_!#Wk,4<!~yD!#Xm/_!#Xm/[!#Xm$4=!t$&[!t$/>!s8$!#Xm74=Q4>!#XmKf!#XmVa!x_;b!x_;b!x_Ab!x_>b!x_<!sg-c!tG;c!tGAc!tG>c!tG8!y~Jh!y~&f!y~Ug!y~5e!y~+d!x|&c!x|/?!y~+b!y~+!#W$'!y~5c!y~0_!y~&@Q4<!s6$!yl9@Q4<!ylLj!ylWe!x2;f!x2Af!x2>f!x2:!se-g!t+Ag!t+>g!t+6!y6Jl!y6&j!y6Uk!y65i!y6+h!y6&g!y6/A!y6+f!y6+ep+01d!y68g!y60c!y6&BQ4?!s6$!y69BQ4?!y6Ln!y6Wi!woAj!wo>j!wo8!sc-k!sc>k!sc4!xRI20!xR&n!xRUo!xR5m!xR+l!xR&k!#kN5j!xO+ip+0!t[$!xO5k!xO0g!xO&CQ4A!s6$!xO9CQ4A!xOK22!xOWm!wK>n!wK4p,3HspQ!#Lp%e!vY$O2S4DQ1H!s3$Q2BO2S4EO2S4Fp,3HS8!#b;&194S4G!#HW$JO2S4HQ1I!%X:$ttQ!#NN,!t;&2S4IQ!#NR,!s=%!#NS'!sL'!#NT:!sF'!#NU$!sc'8O2S4!tL$KO2S4LO2g019T!sE&!#Fl$4G!t<,2QO2S4M!tx$g01:h!sP'!t<+!#m8$7O1S4!$cy$4O!vk,2S4P!sO$!s7&Q1LQ3!sR$!s~$R!tM$<>!tM0!t{+1uQ3mQ1M!su-!z;,!t]$=T!t]-!v_%oQ!$cj,4S!s:$N!tK,!#o@'!$eo+S4TO2S4UO2S4V!uy,!s\+!ws%W!uy$S4X!w1%4VQ4X!}IJ;!}I%29!}IT2:!}I428!}I'27!}I%26!}I525!}I'24p+023!}I726!}I/2!#l1$S4!#vp%2!w3-S4Z!s8$!}[9YQ4Z!}[L=!}[N!w'$g01>j!xU31XQ3~!{B%3~Q1ZO2O2S4[!x+-!#La&\!w~&]!w~&[Q4]!w~J@!w~&>!w~U?!w~5=!w~+<!w#&;!w~6:!w~+9p!x[&!w~5;!w~0!%pj%4^!s}&!%pm-4_!s8$!w~9^Q4!$5XK2!$SeN!w'$g01@>!#340IQ4!wn$`Q1KQ42Q!%el+:O1S4aO2S4bO2S4c!~v$ARS4d!#Rq'2@!#YQ$!%c^3!$sI/1S4eQ!#S<$np+01Dg01BbS4f!#6v,gQ!%gT%I!s7&h!tl'HO2!uW+000S4ig01CSS4jQ1MQ2AO2S4kQ1KQ1I!w;&l!so'AO2!s?&2B!sl3m!sK&!sY%ng01D;S4og01DWS4p!t&%f1O3pB0000i2B2Ha!vn$BS4qQ4nQ4o!t6'!t'/!sF$rQ!tl%!v]%sQ!ta+4a!ta+4b!ta3t!s|&!tL%4a!tL,!tF'u!tF0!sh0!sF$vQ4f!|u,w!sN&!}L$!vo,\!tF3x!s\$!#6Y0y!sb'!#7_,z!sk-W!sk3{Q4f!#:A2|!v?'!#<,'!s7'Q!s1+4M!sp3}p-0!#=3$E;S4~g01E[S50O1g01FGS51Q!s3'gS52Q1Df1O2S53g01GES54Q1D!sE$GcS55g01HGS56!s;'I2S57g01IQS58Q58g01J1S59g01JQS5:Q!sQ&Q57Q!sG$Q!sB$K5S5;!sB;YS5<!u#%LDS5=!~d$IO2S5>g01LgS5?g01MNS5@!sA$3O2S5AO4g01N1S5BO7S5Cg01NQS5D!t27f3O6S5EO7S5FQ2aQ58O1Q5CO8g01O5!sX,9O2S5Gg01OWf0f2Q3wQ1xg01PIS5HO2S5IQ1!%}/$1Pif0f2O2Q5HO3dg01QU!u,%f1O3O4S5Ji2C4__ffpB212Ci2D8__varmap!s8$Di2E5__wi!#{$$Ei2F4__x1!zh$Fi2G4__p!s4%GS5K!xA%!#3z'f0O2S5L!x#%M!s:&!s3$N!{7-F!s+$GS5Of0!sJ$!#cZ$4eO2S5P!#C\$5Qp,1Sp+01nO3i2H7__arith!td$Hi2I6__sat9!s6$Ii2J7!s6$1!#b&$Ji2K!s7&1!s7$Ki2L!s7&2!s7$Li2M!s7&3!s7$Mi2N!s7&4!s7$Ni2O!s7&5!s7$Oi2P!s7&6!s7$PQ4gQ4iQ4kQ4mQ4qQ4rQ4sQ4tQ4uQ4vQ4wQ4xQ4yQ4{!#3>%1bO2S5R!#3>+1b!#4y+<!sH,S!|J25T!#3I/1b!#3I35U!#3I/!sh0!sF$VQ4|Q!}:'Q4~!|{$Q!}'&Q53Q!|o&Q55!zj7Q!|Q9Q5EQ!|O9Q!|J'R4S5WQ1DQ5AQ!|S%!xW%XO3S5YQ!|S$RWS5Z!sJ$!|t%MO2S5[Q10Q2@O1O3S5\O4Q!|a%]O7S5^!|>,!tL>Q!t-$Q!t%&[Q1<O3S5_!sq&O8Q5GQ5J!{p%!{d%!{[%!{S%!{K%!{H+f1!zj%f0!u7&`!zh&aO2S5b!sC&1!sC&c!wI3!{[&f0Q29!{A&20O!z:%H!{+%!zy%!zn%!zc%!zX%!zM%!zB%!z7%i2Q!zH&7!s7$Qi2R!s7&8!s7$RO:Q1GQ!%{G$5Pg01S:S5dQ3qO1O2!s>%g01T?S5e!s;$p,1S!#7b$4e!#5<%fO2!sQ'!si%UDS5g!si0Q1uQ!s9&!#>k+4!%2&&2S5h!s~&!ss%O2Q!#?K-A!&#i$!#?%%op!#Tv$!|aM!{6x!ye@!z\%!xO$i!yp$A!yb&Q!#7m$j!zUJ>!{]%VLS5k!s7$k!|/01`O2O3S5l!s6'b!s6%m!zxY!wo$ef0O2!#72$n!#4'&_Q1_f1!t=$S5o!#4&%p!zu:4E!#H@$,3HspO3S5q!zzY!xPN5RQ5TQ5UQ!#4l~!#4l=!wX$?Q!#4''O7S5r!xQJ!#5I$mQ5iO3!sk$!#3}^f0!&-\&5s!},'p!zG$!#3m<4D!wv2t!wvY!s+$Q!s+$!#3\/1u!&2`%2S5uQ!#3b1Q!#3]%Q1c!#D@%!#3\&v!#3\-!#3D'!s9,h!sY%!sN%O2Q1Gg01VoS5wp+02D!#LO%!#MF$3!s9$Q1iQ15Q1LQ2=O1S5x!&BC$5yO2g01XES5zp+02;O1!#Pb%!sc9!$G\%!si$!%EN$5|!sp&}O2Q!sk0!sh:RO1S5~!s[%60!s[+?O1O!%ViJp+02G!#Rj%E!#RjTF!#Rj4D!#Rj'C!#Qk%B!#Qk,61!#Rm'A!#Rm'@!u+$!#Rm7B!#Rm/>!#=A$62!t$&>!t$/!v=$>!#Rm762Q63!#RmKI!#RmJp+027Q!y@%F!y@5G!wq,3nO1S64!wq&5!wq$Q2yO1S66!y<5G!y<04!&TM$67!sd&8!sd%3DO1S69!sdATO1S6:!s_&;!s_%!%Da,!&;702@!#Ss/6<O2O1S6=!t1AjO1S6>!t1&?!t1%4!s_$@!s_>M!sW&A!tb&aO1S6B!t8@2KO1S6C!s_&D!u|&4O1S6E!s_@48O1S6F!s_&G!t@&_Q1_Q5!$]W,S6HQ34O2S6IO1S6J!umASO1S6K!sz&L!sz+6H!#XV$6MO1S6N!sj@5{O1S6O!sj&P!sj&!s_$Q!v$A>O1S6R!s_&S!s_&LQ12Q!%OK%6!xg$U!sl=3@!sd&V!vf&<O1S6W!ujAdO1S6X!s_&Y!uj/3<O2S6ZO1S6[!#4_1!sg/!ws$\!sg&]!u-,3!u'%^O!&/@1!s$'!tc3HQ5y!#5E0!sH6}!sH3!sE0!#6-,C!#6-QK!#6-%I!#6-TJ!#6-4H!#6-'G!#5+%F!zR/!$7t'2E!#6-'D!u+$!#6-7F!#6-/B!#6-%`Q6!#6L$!#5t8`Q61!#5tKM!#5tK!sH$f0!w?0IQ65O2Q!#5L6JQ68O2Q!#5%6JQ6;O2Q!#496JQ6?O2Q!#3s6JQ6AO2Q!#3]6JQ6DO2Q!#3?6JQ6GO2Q!~^7JQ!~H$!~57JQ!}w$!}o7JQ!}Y$!}D7JQ!}6$!}-7JQ!|p$!|]4JQ!|G$!|:MK!vu=K!vu=K!vu=K!vu=K!vu=K!vu=K!vu=K!vu=K!vu=K!vu=K!vu:K!vuA!sm3L!#4/-C!#4/6L!#4/-C!#4/3L!#4/-G!#4/QO!#4/%M!#4/TN!#4/4L!#4/'K!#4/%J!#4/-!$}F'2I!#4/'H!u+$!#4/7J!#4//F!#4/%bQ6_!s6$!#4/8bQ6!#nlLQ!#4/_M!{u=N!{u=N!{u=N!{u=N!{u=N!{u=N!{u=N!{u=N!{u=N!{u=N!{u:N!{uQO!vX=O!vX=O!vX=O!vX=O!vX=O!vX=O!vX=O!vX=O!vX=O!vX:O!vX?!sk3P!#3M-G!#3M6P!#3M-G!#3M3P!#3M-K!#3MQS!#3M%Q!#3MTR!#3M4P!#3M'O!#3M%N!#3M-!%'s'2M!#3M'!#3{$!#3M7N!#3M/J!#3M%dQ6a!s6$!#3M8dQ6!%'sK2U!#3M_Q!{X=R!{X=R!{X=R!{X=R!{X=R!{X=R!{X=R!{X=R!{X=R!{X:R!{XOS!v;=S!v;=S!v;=S!v;=S!v;=S!v;=S!v;=S!v;=S!v;:S!v;=!si3T!~k/K!~k7T!~k/K!~k4T!~k/O!~kRW!~k&U!~kUV!~k5T!~k+S!~k&R!~k/e!~k+Q!~k+P!u+$!~k8R!~k0N!~k&fQ6c!s6$!~k9fQ6!%2KK2Y!~k`U!{;=V!{;=V!{;=V!{;=V!{;=V!{;=V!{;=V!{;=V!{;:V!{;MW!uv=W!uv=W!uv=W!uv=W!uv=W!uv=W!uv=W!uv:W!uv;!sg3X!~1/O!~17X!~1/O!~14X!~1/S!~1R[!~1&Y!~1UZ!~15X!~1+W!~1&V!~1/g!~1+U!~1+T!u+$!~18V!~10R!~1&hQ6e!s6$!~19hQ6e!~1L]!~1`Y!zv=Z!zv=Z!zv=Z!zv=Z!zv=Z!zv=Z!zv=Z!zv:Z!zvK[!uY=[!uY=[!uY=[!uY=[!uY=[!uY=[!uY:[!uY9!se3\!}O/S!}O7\!}O/S!}O4\!}O/W!}OR_!}O&]!}OU^!}O5\!}O+[!}O&Z!}O/i!}O+Y!}O+X!u+$!}O8Z!}O0V!}O&jQ6g!s6$!}O9jQ6g!}OLa!}O`]!zY=^!zY=^!zY=^!zY=^!zY=^!zY=^!zY:^!zYI_!u<=_!u<=_!u<=_!u<=_!u<=_!u<:_!u<7!sc3`!|m/W!|m7`!|m/W!|m4`!|m/[!|mRc!|m&a!|mUb!|m5!$}8'2_!|m&^!|m/k!|m+!$}H'2\!u+$!|m8^!|m0Z!|m&lQ6i!s6$!|m9lQ6i!|mLe!|m`a!z<=b!z<=b!z<=b!z<=b!z<=b!z<:b!z<Gc!tw=c!tw=c!tw=c!tw=c!tw:c!tw5!sa3d!|3/[!|37d!|3/[!|34d!|3/_!|3Rg!|3&e!|3Uf!|35d!|3+c!|3&b!|3/m!|3+a!|3+`!u+$!|38b!|30^!|3&nQ6k!s6$!|39nQ6k!|3Li!|3`e!yw=f!yw=f!yw=f!yw=f!yw:f!ywEg!tZ=g!tZ=g!tZ=g!tZ:g!tZ3!s_3h!{Q/_!{Q7h!{Q/_!{Q4h!{Q/c!{QRk!{Q&i!{QUj!{Q5h!{Q+g!{Q&f!{Q/o!{Q+e!{Q+d!u+$!{Q8f!{Q0b!{Q&pQ6m!s6$!{Q9pQ6m!{QLm!{Q`i!yZ=j!yZ=j!yZ=j!yZ:j!yZCk!t==k!t==k!t=:k!t=1!s]3l!zo/c!zo7l!zo/c!zo4l!zo/g!zoRo!zo&m!zoUn!zo5l!zo+k!zo&j!zo/q!zo+i!zo+h!u+$!zo8j!zo0f!zo&rQ6o!s6$!zo9rQ6o!zoK31!zo`m!y==n!y==n!y=:n!y=Ao!sx=o!sx:o!sx/!s[230!z5/g!z5630!z5/g!z5330!z5/k!z5Q33!z5%31!z5T32!z5430!z5+o!z5&!&UZ-6s!z5+m!z5+l!u+$!z58n!z50j!z5&tQ6q!s6$!z59tQ6q!z5L5!z5_31!xx<32!xx932!xx?3!s[:3!s[,!sY34!yS/k!yS74!yS/k!yS44!yS/o!ySR7!yS&5!ySU6!yS54!yS'33!yS%3!$yh-6u!yS'31!yS'30!u+$!yS732!yS0!&]-%6vQ6s!s6$!yS9vQ6s!ySL9!yS`5!x[:6!x[=7!x[/n!x[77!x[/n!x[47!x[-32!x[,!sk18!t5/o!t578!t5/o!t548!t5/3!t5%!yhJ!%%Q%3!%%QT3!%%Q43!%%Q'3!%%Q%3!%%Q,S6w!yh+!%%T'34!u&$!yh8!%%T/3!%%T%6xQ6!zj%!yh9xQ6u!yhL!%%BN!w7/:!wx-31!wx7;!wx-!xh%!sE2!wx-6!wx'!si1<!si/3!si4<!si/7!sE%!xaH?!xa&=!xaU>!xa5<!xa+;!xa&:!xa,!x^+9!x^+8!t}$!x^8:!x^06!x^&yQ6w!s6$!x^9yQ6w!x^LA!x^Z>!wQ/5!wQ4?!wQ/:O1!%8b$cfg01Y!'iv%3memp,1S!&||1!vx$Q1e!&GF$4FQ1!'ey+!'|d&eO2S6zQ1eO3S6{!vO$^!sw%Q!s=+|Q!$_i'2;Q6zO2!%:n&p!'hd&6}!sG'E!sG0!t`+!sL%~O2S70O2S71O2S7!#3NJ!&T}%3!&T}T3!&T}43!&T}'3@!yk&!'t3-73!yn+>!yn+=p!zK&!yn5?!yn0!'tB%74!t$&!'{j-75!s8$!z$874Q75!z$L!&ULN4FQ7!~\$6{Q71!w7J!&QE%3!&QET3!&QE43!&QE'3!&QE%3!&QE-76!w7+!&QE'3Ap+03!&QE73C!w70!'tL%77Q7!|<%!v}97Q7!$a4K3!&QKN!vt&GQ6|Q70!v}J!&N0%3!&N0T3!&N043!&N0'3!&N0%3!&N0-78!v}+F!v}+Ep+03!&N073!&N0/3!&N0%79Q76!s6$!v}99Q76!v}L!&N0N!vt&GQ6}Q6~!v}J!&KS%3!&KST3!&KS43!&KS'!&,:$+03K!#9z5!&KP'3Ip+03!&KP73!&KP/3!&KP%7:Q78!s6$!vz9:Q78!vzL!&KPN!vq$g01Z[!u$$!t\$g01[=S7;!%p2$!s;&Q1HQ1!u\$HO2!u3&!s@%O3!s5&!%:\$Q1xQ!sb+J!sb2J!#DeK!$:#%3!$:#T3!$:#43!$:#'3!$:#%3R!x-6!$9|'3Pp+03!$9|73!$9|%f!#L@&!$F]-7<!s8$!x27f3Q7!%]?K3!$:#Kf1!w0&K!x%+ap!ze$!${6A!${08Q!${,X!$zk@g01]=S7=Q5[!%/u&7>!$zn'7>!$z9B!|<$Kf0!|9&?Q1Kf1!s3$!v>-Ff0!xj%:O2S7@!$yk$i2S!%,v$3!%6_$Si2T!s7&!%6_$Ti2U!s7&!%6_$Ui2V!s7&!%/K$Vi2W!s7&!%6_$Wi2X!s7&!%6_$Xi2Y!s7&!%6_$Yi2Z!s7&!%/N$Zi2[!s7&!%/N$[O!x`%Dg01]dS7AQ1_Q1I!~x0!'wd$!ys'!yP5!$uS%3!'|D-7BO2S7CQ7BO3g01^BS7Dg01^cS7Eg01_kS7F!%/+$3Tg01a1S7G!vT$g01b5S7H!ta%bRS7I!&If$SQ!s0$Q2y!s/&1a!s/'!%T^&!s5&I!s/%!|V$!s1,M!sE2!s/H6!s/+Z!sA'_Q6HQ2yO2S7J!sC'!t&'42!s/&!%Dc'!t#54~!z^$O3!s$;S7K!s71g01c2S7L!s0$d9S7M!#3S&S!#3S'Rp+03!'z=$O6g01eGS7NO4S7OO3S7Pg01fKS7QQ5Hg01gSS7Rg01hES7S!'=:/!s%q3LO1S7TO1S7UO1S7VO1S7WO1S7XO1S7YO1S7ZO1S7[O1S7\O1S7]O1S7^O1S7_O1S7`O1S7aO1S7bO1S7cO1S7dO1S7eO1S7fO1S7gO1S7hO1S7iO1S7jO1S7kO1S7lO1S7mO1S7nO1S7oO1S7pO1S7qO1S7rg01iMS7sQ1MO1S7tO4S7uQ7IQ7EQ7QQ21g01jUS7vQ7sQ6!u;$wg01kGS7xQ7SQ!sr%yQ7s!{]+1S7zO2S7{O4S7|!sr/Q7vQ!w18!t[%}O1S7~O1S80O1S81O1S82O1S83O1S84Q7xg01lOQ7!&1X%7sQ2Q!|v$85O4S86Q4~Q7EO1O3S87O3S88f1Q1Kg01mWS89Q7OQ7rO2S8:Q!s4&tO2S8;O2eQ!}?,!s?$uO4eQ7D!u1$PQ7|Q87!#7hX!%3ru7>O7S8<!%3HO!%8b'!#4J'8=!%3X%!s>$6TO2!%3`[7?O2S8>Q!%@J&!t3-?!t$$!#8f-!s+$Gf!%I%$Ip+03[O2!s,$p+03UO!%@Z-S!#8c$!#8X$!#8M$!#8B$!#87$!#8+$!#7y$!#7n$Q1H!xI'{O2!s1'wO2!xQ6|!xQ0!yT,!xV7!%HE$MO2S8@Q4lQ4n!%H=0!s@$A!u_-000S8B!%H=0M!%H=38C!%H=/!sh0!sF$D!yyJ!s%%!wW$!s%'7IQ50g01n[S8Eg01oGS8FQ1Dg0200S8GQ1DQ35O2Q!s<+YS8!#9g$21BS8IQ1D!%TW$8JQ!sU%2|O2S8KO3!s6'{O2S8L!#7D$21kS8MO2!{Q'O3!{S'g022WS8NQ1DQ!s+$g0235S8O!zr$f2!s;%Q!%T[$4O2S8Pf4Q!sE&O4S8QO4f1!sL03O2S8R!sL1SO4S8T!%C7|3oO2S8U!|B$!%TY$j!|B+S8VQ!%TL96O6S8WO7S8X!}h,!tjn>!t_-2!}-+Y!%E$'!~{E8YQ5X!~k&!%@2+!t{[!u|97O6S8ZQ7>!t#]!whFlO2S8[!v/-!yd$!%O['8]!tm;8O6S8^!tj/!vUDg023SS8_Q!#6]%!%P+'0!wN+1O3O3!tj&!|X%`O3S8a!to$!%I$-_Q8=O3S8b!wX-!uH%!{O$cO3O3!#7D'!s$%!#7J@i2\4__x!#K]$\i2]4__x3!s4$]i2^4__x4!s4$^!#7t$i2_4__p!sV%_i2`4__p!sV%`!#3e81!%qr%f3O2!}k%d!s:$N!#8T%2Q4eO2!%EF&8eQ1Gf7Q1Kf!#lD$!#is%HQ3lf5O2S8ff9!#QO%uQ3mf4Q8AO2!%a@%_Q6!sz$5!v-$O2!#6f0!s+2!#9Y&\!s+$]!s+$^!#9k$!s+$_!s+$`f0Q4L!#9z+]O2Q4U!%cm,!%br%p,1S!sF$p+01Xp!#ZE&W!%xQ$O;!#:K^i2a!#KL%!%\n$ai2b!s7%4!#M5$b!#:m+85!#:m'84!#:m686O4eg0246!#:o$O2O6O6S8gO6g024WS8h!#;D/!#Bt$uQ88O3O4S8ieQ8ig025^S8j!sB$!t,'UQ!#K[$WQ7HQ!#9O$!#KQ\R!s1,NQ!#IY2Q7LO3Q!#IO+!#U|,p!#Ue'O6Q7NO4S8kO3S8l!u@&86!uI'!#EH'u!#D=+O3O3S8mf0O4Q!u~+UQ8kQ8mO4S8neQ8ng026lS8o!#lW/XQ6!z]$p!%5263XQ68O2S8qQ69O3S8r!sG6;O2S8sQ6!~?$t!sG6?O2S8uQ6@O3S8v!sG6AO2S8wQ6BO3S8x!sG6DO2S8yQ6EO3S8z!sG6GO2S8{Q6JO3S8|!sG6LO2S8}Q6NO3S8~!sG6PO2S90Q6QO3S91!sG6SO2S9!$2?$S9!vG7VO2S94Q6WO3S95!sG6YO2S96Q6[O3S97!sG6]O2S98Q6^O3S99!sG55yO2S9:!#qL%OO1O3S9;!sN6}O2S9<!sN1=!t?60O2S9>!sN&S!sN%?Q4oO2S9@O2S9AO2S9BO2S9CO2S9DO2S9EO2S9FO2S9GO2S9HO2S9IO2S9JO2S9KO2S9LO2S9MO2f~Q8oQ8rQ9Mfz!s1$tQ9Lfv!s1$vQ9Kfr!s1$xQ9Jfn!s1$zQ9Ifj!s1$|Q9Hff!s1$~Q9GfbQ8oQ91Q9Ff^!s1$3Q9EfZ!s1$5Q9DfV!s1$7Q9CfR!s1$9Q9BfQ!s1$;Q9AfM!s1$=Q9@fI!s1$?Q4ofHQ1oO4!s$A!v[,8pQ5zQ89!#3;%X!#3;fS!s1,O!#3;C!'$\'3Tp+03R!#3;/9NQ7SQ7lO1S9OO2!#}^08q!u1&9NQ!#R<%kO1S9PQ7sQ3CO1O2S9Q!s\4s!s\0!sT%6<!sT%R!sT4u!sT-!#Ri083O1S9SO1S9TO1S9UO1S9VO1S9W!sl4w!sl07mO1S9X!sL4y!th63!#DO$9Y!sT4{!sT,84!sD4}!t@0!tk%Z!sL390!sL-t!sD42!sD-w!sD44!t|7;!t|%[!sT46!t^1!vU$\!sL48!sL-z!sD4:!sD-rO2O1S9]!sG0<Q!s72>!sX-y!sv&4o!#?z$!s$=S9^eQ9^eg027GQ9N!|#&Ig028OS9_!#D|$8oS9`O2S9ag02:7S9bQ1DQ9`Q64Q9OO4Q7IQ9aQ!s=,7Q9Q!s=6:Q9R!s=6>Q9W!s=51MQ9X!sT6CQ9Y!s=6FQ84!s=6KQ9Z!s=6OQ7t!s=6RQ7w!s=53@Q9[!sT6XQ9\!s=6\Q7z!s=55xQ7r!s=6|!s=9~Q7yO4Q4~Q9aO!#bk=!s$%S9cO3S9deS9eQ9dQ8oQ1GQ29Q1Kp,!'~-;!s%~!s%a;O1O1S9f!%[d-!s9%g!s93!sI5h!sIC!s$AS9iO1S9jO2S9kO2S9l!|s$!&3:&2yO2S9mQ1KQ2yQ!sM%nO2S9o!sM01aO2S9pQ1KQ1a!sM&qO2S9r!sM1!&@%+9s!sS$!&@%,!v'&!'-s&4NO1S9t!tv,uO1S9vO2S9wO2S9x!t$1IO2S9y!&2}&!st$9u!s_%zO2S9{O2S9|!sZ/p+03TO2S9}!#s/%TQ!sQ%~O2S:0!sQ3PO2S:!#sZ&P!sQ%:2O2S:!#4E$GQ!tM+!uv$:4O2S:5!s?$|!s+,!sN/1LQ9gO1S:6O2S:7O2S:8Q1GQ!s+%!uR+6IO2S:9Q1KQ6!uR+i!uR$::O2S:;O2S:<!sZ1ZO2S:=!sZ$ZQ!sM%>O2S:?!sM07JO2S:@Q1KQ7J!sM&AO2S:B!st1MO2S:C!st$M!sM&DO2S:E!sM&!&9L'1LQ9hO1S:FO2S:GO2S:H!sJ'zQ1K!&D>8!xc%3=!zW0:!um$!to$K!vX3!tQ%LO2S:M!vP$M!#D;$:NO2S:OO2S:!wv$QO2S:RO2S:SO2S:TO2S:UO2S:VO2S:WO2S:XO2S:YO2S:!vQ$[O2S:\O2S:]O2S:^O2S:_O2S:`Q8oQ29Q9k!#y7Y5KQ5Of0Q!&/0'3FO3S:a!#Qo^!#j$~!#j$6!&',JAQ7=!#Y/%!{s%b!#iIV5b!#zo$9j!#i/9!&&X'!vi%c!vi_O4S:dQ8oQ9oQ:_!s/$mQ9n!w$\!#ZH27IQ50Q8E!#fd$!#f6&!'gE$O2S:e!s?'KQ8LO3S:fO3Q!#fE0S:g!ws+!#fC,Q!#f>28Rf3!#ef+!#f1$!#et':h!#eoY!#e/<5O6O7S:i!#b-v!#a{$!#dt'S:jQ8WO7S:k!t<[CQ8ZO7S:l!sgC!t1/!#fwE!#r=&8YO3S:m!#a\O!#aT$!#aL$!{i&B012_!#a-<!#a'&2O2f3O2S:n!s:'l!s:$5O2S:!#=;$Nf7O2S:p!sG,4O2S:q!s=%r!#<0&uf4!s\%s!#`dS!#`^25QQ4L!#`T>!&~y$`!}p$!#`O%:S:t!}v_!}_b!#qk7!}e33I!#q\&Q8H!s+$!#qG&36O2S:uO3Q:fO3!}p6v!}p,!#p$C!#n^[8Z!#kzX!#ia&!#jb$8`Q8\O3S:w!#nI$8U!#o%'!}wW=!sj$!#li&Q8^O7O7O7S:x!}x]5]O7S:y!sgZ:j!#4x:9O6S:zO7S:{!~ZI:mQ7=Q!#:},!~LX^!~R5i2c4__p!#m2$c!ze<8dQ1Gf6!#C1&uf2!&c&$f!$]D$!&b{4f3O2f7!#Rl%:|Q8eQ1GQ:qf:O2S:}Q1KQ:s!#<`0!#lH[!s+$c!#lN$4JQ4I!~q1}!~zL<S:~!~z_O4S;0Q8oQ9rQ:!#_y$pQ9q!#At~!#At6!&>LNQ5l!#AiW!&=b&5o!#Aj6Q!&=;/!#EE~!#EEg!&<JJl!};2!vOOsQ1KQ5o!#E;9Q5!#:3_O4S;1!z-$xQ:]!s/$sQ9w!$4/~!$4/M!#}^D4OO2!&FV4!w\,C!&EPU4O!&EP&Q!&U\6f0Q4R!#Uo'p+01^!$3Pa!$8<~!$8<N!#MIB!$7i'4Q!$7i+7!#N0Uv!$8P]1Hf0!tO%2!#N;%v!#N;94P!wloO4S;2!|/$|Q:\!s/$yQ9{g02:W!tk$Hg02;E!s1+<:O3Q1IO4S;3Q3wg02<_g02=EO2S;4O4S;5Q8oQ:0Q:[!st$}Q9~!#Tha!#[B$!%;u$!s0$p+03X!z\~!z\u!$?SK!yf/z!$5t+;6!yiP8>!y[&zO2S;7!y^8!#_H'^!vtmO4S;8!xn$3Q:Z!s/$1Q:2!xnhZ!#cM,!s6$p+03W!t~aS;9!$VU~!$VU2!$U{,!x?EQ1DQ7?Q!x+1!$Uj$Zf>O2!un_O4!wb$5Q:Y!~Q&:4Q;3Q;4!s@%9|Q:XQ!~%%9|Q:W!s2&:8Q:V!sX'7!sX'S;:!sC'UQ!s2&<Q:T!s/$9Q:;!#^m~!#^m^>!$9>+!$90'5AQ!$8}$S;;!#^{Z!#U/$!$6s&1!$6s%S;<!#@y7!#^~`!vz~!vz8F!vzI;;!#4w+::O2S;=!vlXMQ1KQ;<!sj$!vZ7!#fE_!{m&?Q:S!s/$=Q:>!zj~!zjw!$@t%;O2!zr%>!zrl;!zr%?!zr~!zr~!zrX>Q7=Q!zg`?!zg~Q:BQ:R!s/$@Q:A!#__q!#^hq!#\TD!#\5D!#[SJ!|&2:mO3S;@!#[as!s+$!#[Y?!#Zv$:}!|\0:sO2S;A!#ZwlQ!#Z3`!#phk!#o|,!#oCD!#ndD!#mpD!#mQl;@!~H2!#mCw:nQ:oQ:pQ:r!~{$A!~{1!xuI!xo0Q!#kr`!#3M%EQ:Q!s/$CQ:D!#TU~!#TUo7=!$Uy0:O1!$U&+7S;B!#<7XAO3S;C!#Tf\Kf0Q4b!#;r$D!~W/f1O2S;E!#Tt:`Q42p+01RO3S;F!xD_!#<<~!#<<^C!#<<cE!#<<9f0Q4c!v^/G!v^_!{|&HQ:PQ8oQ4`Q:G!#Qh^Q!t]a!x=~!x=7!|FL!#W@,:FO2S;H!xHW;D!#W@$:F!#A]7!{pa!x8&KQ:O!x8$zQ:J!#fr~!#fri!$j1%!#fjm3o!#fjC!#rp+p+01Y!#fj~!#fj~!#fj[T!#fj_:I!#fjcT!#fj+:I!#5<:S!wlo!|,&MQ:N!#Zb&L!#Zb+I!sC&4oQ;I!$WX?S;JO!$Wc4!$?[%g02=kS;K!$We%Y!$WefT!s1,P!$WeC!+U_'3Up!%-Z%!$We+;LQ7kO2S;M!wB$Q;MQ9jO!$jk&!$An&;KQ;LQ7lO2S;N!sO&N!sO>mO2S;O!sO&O!sO>nO2S;P!sO&P!#mH$!sO8oO2S;Q!sO&Q!#g1$!sO8pO2S;R!sO&R!sO>qO2S;S!sO&S!sO>}O2S;T!sO&T!uC>~O2S;U!sO&U!sx=80O2S;V!sO&V!sO>1O2S;W!sO&WQ:6!sO;2O2S;X!sO&X!sO>3O2S;Y!sO&YQ::!sO:9SO2S;Z!sO&Z!sO>TO2S;[!sO&[!sO>UO2S;\!sO&\!sO>VO2S;]!sO&]Q:F!sO:2zQ9VO1S;^O2S;_!sW&_!#4:$!sW:;^O1S;`O2S;!'X$%;a!tY=2zQ;`O1S;bO2S;c!sW&c!sW'!$ZFD!s$'S;deQ;deg02>o!yC$IQ9_g02@8S;eQ1DO2S;fQ9bQ!s4$Q7kQ9jO4S;gQ7IQ!s@0l!s@&h!s@4m!s@&i!s@4nQ9vO4S;j!s@4oQ9zO4S;k!s@4p!s@&l!s@4q!s@&m!s@4}!tP&n!s@4~!sZ&o!s@380!s@&p!s@41Q:6O4S;q!s@42!s@&r!s@43Q::O4S;s!s@39S!s@&t!s@4T!s@&u!s@4U!s@&v!s@4VQ:FO4S;w!s@3;^Q:IO4S;x!s@4`!st&y!s@4b!s@&zQ4~Q;fO1S;{O3!s$IS;|O2S;}eQ;}Q8oQ!#A&'1I!#8S,!&TC'3W!#8X$,2BCQ2{f0O8S;~!{@&~!#3@%S<!#<g$!$Uh$!swO!$I~$!s|$<1!s|%<1!s|+2!s|%S<!t#U|!sz%4!sz&4!+Cd%S<5!sz'6!szS35!sz%7!sz&7Q1LQ9fO1S<!t&&9!t&':!t&T6!t&%;!t&&;!uz+<!sz'=!szTI!sz%>!sz&>!#5q%S<?!sz'@!szTJ!sz%!'hH%<A!tv+B!sz'C!$W9$<DO2S<EO2S<FO2S<GO2S<HO2!$h9$@WS<I!t5$f0O2Q<0epB0123Q8oQ<3Q<HQ1DQ<!%\r$!sH%2!sH/6Q<G!so%Ao!tq$!sJ%5!sJ/:Q<!%8f%C6!u8$!sJ%9!sJ/=Q<E!t8+BC!sH%<!sH/@Q<D!sl%DN!+Vy$g02E5!#BI$f0O3Q:F!#RKY!#I-2!$Qb%!#I3+!#Y}A7=Q!#PR'!#Gi:Q!$[~%FO2f0!#Fz_3Q<?!v7/CQ4o!vY%g02FS!v/+2Q<B!sN'!#G'2!z+2g02GfS<J!#Fi%[!#FifV!s1,R!#FiC!{J8!#Fi&<K!#5F$3S<L!{T&L!{T&!#5C8<JQ<K!#5%,3S<!#GL%<M!s_G|!sZ%!#GW%<N!#4a%!sZ?35!sZ%!#Gb%<OQ<!sZE6!sZ%!#Gm%<P!tjF3I!sZ%!#Gx%<Q!#3Q%!sZ@J!sZ%!#H'%<R!t61!#AC2S<SeQ<Seg02Hk!y$&Z!y$gU!s1,Q!y$DW!y$+Vp!%1v%!y$+!#<u22{Q:6!s=6!,F9%!sB8|Q38!s=535Q<!s=76!sk83!~-$!s=5J!sT%!#>I32S<TeS<UQ<TQ8og02J4S<V!%3J%YQ<KQ9bg02K<S<WQ1xg02LBQ9PQ3CQ3EO3S<XQ21O4S<YO4S<ZQ1GQ!se3Q!s`$Q<XQ5HO4S<[O4S<\!xR$Q8!%J;&3DO2S<]Q1HQ3FQ5SO2S<^!#eS~!#eS]!$]r1!#~d%CO2S<_O3S<`!$8g&<a!#WfHS<b!#er,!v-$!#~e$!sz$cO2S<d!#Wi4S<e!$jX/H!$6ma<f!$&}~!$&}^!w02EO2S<g!'ah1S<h!$&uV!w,$EO!'aY$S<i!#[p7!$jq+HO3S<j!w,_!#;/%!xS&Q89!|3$PO2S<k!x_&lO!%DY&<k!tk,O2S<meg02MHS<nQ<KQ<XO2eQ1xp-0g02NMS<o!|z'YO3g02NjS<p!}C-g02OnS<q!sL-S<rO4Q!sv&rO!&3K-101eQ<ZeQ8oQ!}f$!}d$GQ<]Q<^O!#RA$H!~g&2S<sQ1!'|N$2PKS<t!tE+69Q36O4Q5!vZ$uO2!$=k~!$=k2!$%>-!#c^8<aQ<h!#bGDQ!#:b$5LQ5a!ur%<dQ<i!#b90f0!y>,!$>A_!w9$sQ<u!#Dl~!#Dl:<_Q5?Q<g!#DlB<s!#Dd`g02QK!y=+3DQ36Q!#42~!#42e<`Q8`O3S<v!#4&/!#84Jw!#4&1Q<c!%Oj$!'n^8S<xQ!#3s`g02RZg02SES<y!#?c'36!#3g%!%rK%2QO2S<zg02S_S<{!#>q%<yg02TDS<|!$Pk$Td!sg+!s_'!+iG%!%d>&Q36Q2Q!s<&!s{%}O<!{%~!{%<!$j~%`!{%Dz!#Lga4Q1=!#5_&Dg02UFS<~Q1<f0O2S=!s'$1Q1KQ=0Q1uQ3DQ<|!-/J$=2O2S=3O2!'kW$_f1g02V0S=!#8m&3DQ!sp%1O2S=5O2S=6!sp$5Q=3O2S=7O2S=8Q1GQ!s?+!t1%!w@$=9O!t0$:g02VWS=;Q=6Q=7!sR31Df!%f+$3Q2QO1S=<O2S==O2g02W@S=>Q=6O1Q<{!xW$DQ1K!sY/!s4$Q1DQ=!$R1$f0O2O1i2d1y!sH$d!sN%S=?!u,$!+oh&=5O2Q=3Q==g02W^!t%'!s%/u!t50!s19u!sS&!s{$g02X!sd&g02XgQ1u!t^&4O2i2e1m!s]$ei2f1n!s1$fQ3D!s%$!tb$3DO2Q=2Q=<g02YK!{j&!s%%<|Q<|!tT:;e!sg&<|!,=u$!s>&!{q%<}O<OBS=@O<O6f0O4Q=:!#;E\!#575!%g\-!x^$A!%$f-!#|>v<`Q!%#b-!}>BYQ7=Q<v!#x[5!$eUVA!tIT5!sS'!#7KI\S=B!xg'!#C+$uf0!#Bu$=Cf!#bc$f1Q1uQ=C!|w&DO!#l^&Hf1f!s2$Kf2Q5cO2!#7{5\S=Ef0!~9&<O2p,1Sf:!#I0`i2g3Hx!#4w$gO2i2h2Hx!uE$h!zL%O8!#YW&<m!s+$!#C2%Q!#C,,5zQ<lO1g02Z0Q1_Q3E!um$!y]%H!&TW$eQ!#D}/Q<XO4!#EW%Q!#ER+[O3!sN3q!sB-S=F!#EH'=F!#EH5\e!#[b%g02ZP!sn/7IQ9_!sq%O2S=GQ<YQ7IQ=GQ<[Q4~Q=!'br$3S=HO4S=IeS=JQ=Ig02[YS=Kp,2fxQ1Qg02\eS=LQ7~Q7IQ1xQ5H!s/&21!s/,4~Q1x!sw'MO3S=N!s:$?Q9`O1O1S=OQ9cQ;|Q=Hp+03\Q!#W1_W!s1,S!#W13S=PQ7L!#W2,Y!#W2'Xp!#}-%BCO6S=QQ7NQ1n!&:-%ZQ1qg02^=S=RQ7sQ1rO1S=!tn$9`Q7S!#=f$!s4,!%69%1S=T!s<&9X!sE,35O1S=U!s7-6O1S=V!s7'z!s/&85!s/%g02_Fg02`N!tJ$I!yu$aVQ7r!%SF$2Q7x!s3$zO2S=WO2S=!t</LO1S=Y!s7,7TO1S=Z!tg'W!s/'!sI'84!s8'!sJ'7t!s/'w!sA'[!s/'\!t#-]O1S=[!s7-^O1S=!sH/_O1S=]!s7-`O1S=^!ss'O!s@-bO1S=_!s7-cO1S=`!sQ'Q!s/'R!sI-fO1S=a!s7&=W!s/37SQ7iO1S=b!s@,4~!zF%3!s$aS=c!%TZ$b^S=dg02cd!#Z~&6Q7{!%PN$=dO1O3S=eQ2zQ;!uW$fQ!#\Q$!#yL'!#y;'!#y&'!#xq'!#x`'!#xO'!#x>'!#x,'!#wt'!#wc'!#wR'!#wA'!#w0'!#vw'!#vf'!#vU'!#vD'!#v3'!#uz';z!s/&!#`4/:!#`4=!sB7|!s=835!s=96!s=9I!s=9J!s=9K!s=9L!s=87T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=%!#~-L!s$cS=!~\$<WQ<X!s/,4~Q<W!#37$hO3S=iQ4~!#=O%<WO2O1S=jQ=h!s<&!s%&`Q1DO2Q;eO2Q9`!sL%kO9S=lQ8mQ3w!$-a$djS=mQ51!%uP$2S=nQ9bQ!s9,Q!sU$O4S=oO2Q1}Q=ng02f3S=pQ1QQ!#>2$5HQ=NQ=Og02g4Q1n!#=\$g02h@S=qQ1DQ=PO2Q=HO5S=rQ!%vf&8Q=oO3dQ5Ig02h`S=sQ16!,bN$6f1!+;P+6f2O1f!#xN$1}Q1DQ<~f3f2O2!s/%1O2O3S=t!#DJ$!sI,!$DA$!s/$0!&Q^$!ss$3O1!sA$!&Mu%S=uQ=t!sB&4O1!t$$!sB&g02i>f2!tJ%f0n20!#B:&12!s-%0i2i2b!#Kk$ii2j2b!+\U$j!#M%$S=vQ!uM4=upB112i!s+$j!s+$fS=wf0Q1<Q1pQ5zQ1nO1S=x!#Ug&n!wB%1!#Qy%Q1p!uO$Q1<Q=xO2O3dO4i2k1!#Fn$kS=yf4f3!u/&L!&Sy,Gg02ibS=z!#rR%]!#rRfX!s1,T!#rRC!,k>'3Yp!#ra%!#xT+={g02jgS=|Q=lO1S=}!xc%GQ1|!#H0%!/_h$2kkS=~g02m3Q9cg02n;O2S>0Q=}O2O2Q21O3S>!+x~$=Q2!v%$O2S>2!%wT%!,j]%S>!&Sj/!v>%o>S>4!#GL%[Q={Q=lO4!&WH4!,nM%3!,nM$S>!/eD+!%o<&={g030BS>6!uD%>7O2O1g031DS>8Q={!se$g032KS>9!sJ&:O3!sw$!'5W&!y^$2O!&Y--GQ!x-+^!x-gY!s1,U!x-D[!x-+Zp!#}k%!x-,>;Q!wy0!wH+!w?+!/6J%S><!w?2Q!w:+\Q>;!w::^!w:&!/9]$S>=!w:4>;Q!w,%Q>8Q>;!sv&!vs9!&\yI`!tC&^!tC&>Q1tO3S>!%c'$!&]#E_!&]#4!,Q-'3\!&Tv%!,A>->@!&]&'!,Q>'!|=%!,Q>'9S>A!tN$!&],%!'[;%3W!sm/BQ>B!&\Q:b!{w%C!&\T0S>D!v@-!&t^1!z91`!z9g[!s1,W!z9D!vS-!v9,!z9+E!z9=>CO3S>F!z0<^Q>E!z0/>>!yn5E!yn/E!s\&!yn3!v?0a!v?g\!s1,X!v?D!,th'3]p!}a&!v?-GQ=}f1!v?5!y%+c!}R'H!vH<_Q>G!}R:a!|5&_!|5&I!vb+1!vb'G!vb/G!sv&!vb1!}JJ!,L^%3!,L^$S>J!}J&K!}JK!,Ld43!,Ld'3!,Ld%3!,Ld->L!}J+!,Ld'!w,%!,Ld+S>M!}J/_Q>@Q>@!}8;f!}8%N!}83O!}8<!yq+c!yqg^!s1,Z!yqD!'^>'3_!uo%!yq0PQ=}!0%+%!yq13f6f1O2Q>NO3S>Q!yn<b!uO&d!uOg_!s1,[!uOD!xd-p!xJ+!uO+R!~u0J!{9+!&,S&>R!{9/R!uA%!{94!v347!v3$!xu%g!}+'S!v<<c!v<&e!v<g`!s1,\!v<D!,~9'3a!vx$!v<1T!~i:e!}T&c!}T&U!vV+5!vV'T!vV/T!sS%!vV0!~gJ!,QG%3!,QG$S>V!~g&W!~gK!,QM43!,QM'3!,QM%3!,QM->X!~g+!,QM'!v<%!,QM+S>Y!~g/cQ>LQ>L!~g;!,Pe5S>Z!#<v<!yb19!yb-!']g%S>[!yb<f!yb&h!ybgc!}'0!ybB!vu-!v[,!yb+\!|x0V!yH+!&6Q&>\!yH/\!uA%!yH2!u]-g!u]&i!u]gd!|L0!u]Bf!u]+e!vA$!u]1]!|A:i!{-&g!{-&^!uw+9!uw']!uw/]!sS%!uw-!|?J!,TP%3!,TP$S>_!|?&`!|?K!,TV43!,TV'3!,TV%3!,TV->!+Ob'3!,TV'!v:%!,TV+S>b!|?/gQ>XQ>X!|?;!,Sn5S>c!|?<!y'+i!y'&k!y'gf!s1,b!y'Dh!v@+g!ut%!y'0d!{b0_!xi+<!xi&!u+%l!u+gg!s1,c!u+D!xF-p!x++!u++e!zN/!x>$j!zN1!z93m!z9&k!z9&f!u_+=Q5z!#pY$>gg033NS>!t@$kQ69g034PS>iQ36!ys&h!ys/j!#Zx$!tA$S>k!$#9+!vk%!t22!vk+m!vkgh!s1,d!vkDj!vk+i!wO$!vk1lQ=S!vk+l!ur%=e!vk>!#t?&!/I1&!u\&>Q>gQ!v[%lQ69Q!vV/!/Hh->m!vV-!|W%ef0O1S>nQ>kQ=vQ!#]#'sQ>g!#\w&r!#\w2s!#\w'>g!#\w%!#\r%>!&X$&1!0>y$rQ1og035M!s4%O2dO3Q>gO3S>pQ40Q1=Q>g!sV$!ua24!,\_%3!,\_$S>q!ud+@f0!uc&n!uc3!,\4,S>r!#;\$s!uf&i2l1b!y>$lf1Q1sf0O6S>t!w'5!'eY%3m!w'1?!v3$!tF$m!tF3!'e+,!zX0ug0360S>v!#7KE42!tF%4!0Af$!#7H%w!#7HI41!#7H4o!z;+n!tv&!/Ib,S>x!#7H'l!#7H'kp!zs&MCO<S>yO9S>z!#7K-mQ>mQ>m!#7K944!#7K6{!#7K6f@Q>v!v+>1!wL&o!wL1AQ!0E$'O3S>|!v=K0!v=5n!v=+m!v=&l!v=/}!v=+k!v=+jp!#5w%!v=%~O9S?!&B,$wfA!sh%>jQ>j!v=33fC!#C7+43!vC6?1!vC/Q>sQ8o!#4}&!{a-!zB$!{8'S?2!#=VJo!s\$!uv1!,e['3lQ>r!ud+!,eL'!#4a$h!#=E+?!#OQ$wf@!v4$Q>aQ>aO4S?!ud25!u^&!,dg5S?5O2S?6O2f0Q8oQ?3Q?6p!#T+$!-1GK3n!uA>!ww'!uCA;g036J!t?I,3HLbp,3HFS!|m2!y[1!tM%!yK@Q3DQ>}f0!$N;x!$9#@g037ZS?7Q<!$BoB!zB$!$N&$!tB$=CQ=!#ai$!$Mt'O1!$6%^OL!x\K!#6o%o!#6o+>}O2O3Q>~O;!|1$!snO40!sn-xO2S?8O3S?9Q>y!0LF&Q?9O1S?!$r|$\Q1]!#4:$?9O3S?;Q1^Q?9!0D=&S?<O2S?=O2g038A!tWI!t<$Q>yf0g039G!yh5!#7\%!#7a'!s'$Q>xQ!#7W&!#7\+!#7a+!#7f/k!z4+!#7p$!z9&wQ1!sJ$oO!,S^$C!t2$!s3++03n!s3&D!v<$!s1%!t=$!sK/l!se-BC!sM++03k!s3/j!sg-MCO2OPO>!~P$:Q?=g03:fQ3q!wZ%?9p+03^g03<8!s8$!s=%3DQ?8g03=C!s6$O1Q!$I\$!$IB4=qQ1@!#=#/n!#=#/2!s-'g03>LQ;e!sX6o!#8J,?>O2S??O2Q;e!xw$!$J#,2O2S?@O2S?AQ1KQ?@!tU+!$EP$S?B!#7n'ff0Q36g03>hS?CQ36Q?>O2O6Q=!'bN$f2Q!$K0$!sr+=3O2S?D!#R6$!s<,!$Je$?EQ=;Q?AQ?D!sB-=O2Q=>Q?A!$J@?=?Q?@Q?@!xN&?@!$Is&Q!$G=,?E!#4GY=BQ!$B/,=!$B/h!s+$gO!$Za$!$Az$!$B$%!ttZ<bQ!$f'1_!$f'a?FQ40Q;eQ36!yA$HQ?B!$VE%012!$Y<YQ<wQ<x!$cw/!tvbQ1HQ=3!tg$!{a'?8O2S?GQ!zU%!#5c$HO6S?IO8O5!}_$;Q?<g03@8!#5\&!}M-p+03ZQ?FQ?I!ux02IQ1]!{u-!''e$fg03AFp,1SQ2:Q7IQ9_!zf%O2S?JQ!&dZ$1DQ1cQ1b!$0`$!s=0uQ!0ed%2Q12Q!&^x'2Q4a!$;`$?J!$<q$Q3DQ=2!#<L~!#<L8!$M&$!#<GNHf0Q=CO2!#<ClQ1H!w$$3!vt$KeQ?Ke!#?N~!#?N9!$_z$Y!v$NQ=DQ5`!v%r!{V$PO2e!s2&2;O2eO7!z_,=2O3eQ?GQ?HO6O9Q!$\0'1cQ=0O2!#9Z%5u!#9-%BTQ??!#Ne$69!#|m%!$X&%5!#4J/?<e!%&%$i2m4HBT!$Ox$mi2n3HB!u;%nS?L!|q$4Q?5!$l>%!#JH'@!'+<$?MQ66O3S?N!sD3!}p$O!'+<$?P!sD3;O2S?Q!'+9$?R!sD3?O2S?S!'+6$?T!sD3AO2S?U!'+3$?V!sD3!yn$W!'+0$?X!sD3GO2S?Y!'+,$?Z!sD3LO2S?[!'+&$?\!sD3PO2S?]!'+#$?^!sD3SO2S?_!''|$?`!sD3VO2S?a!''y$?b!sD3YO2S?c!''v$?d!sA0]O2S?e!''p$?fO2S?gO2S?hO2S?iO2S?jO2S?kO2S?lO2S?mO2S?nO2S?oO2S?pO2S?qO2S?r!tC30O2S?sQ5z!'8v$Q2Q!#AT&2!&}p%S?t!s[25}O2S?uQ5zQ>aO1S?vO3S?w!sL2!,HU+?O1!,FJ$?xO2S?yQ!sW%z!sz0yO2S?{!sA&|O2S?!t4$~!$~1$?NQ?q!#Y{%!#No$0!z9%@!s9$!so$f0!zD$!#Y,$S@1p+01WQ?Mf8Q6!$b#$xQ1~Q65Q7IQ1|Q60!s/&5!#_9$|!,HP,2Q!,Vk$!u-%@2!sP'}!s/&?xQ4~Q1|!v?$@!#_9'S@4!#CK%6!u+$PQ?p!u+38O2S@5!u+09!u+,6p+01SQ?Of8Q68!u+-8Q!t&2RQ?o!t&3;O2S@7!t&0=!t&,8p+01OQ?Qf8Q6;!t&-;!t&3TQ?n!t&3?O2S@9!t&0@!t&,:p+01KQ?Sf8Q6?!t&-?!t&3VQ?m!t&3AO2S@;!t&0B!t&,<p+01GQ?Uf8Q6A!t&-A!t&3XQ?l!t&3DO2S@=!t&0E!t&,>p+01CQ?Wf8Q6D!t&-D!t&3ZQ?k!t&3GO2S@?!t&0J!t&,@f~Q?Yf8Q6G!t#-G!t#3\Q?j!t#3LO2S@A!t#0N!t#,BfzQ?[f8Q6L!t#-L!t#3^Q?i!t#3PO2S@C!t#0Q!t#,DfvQ?]f8Q6P!t#-P!t#3`Q?h!t#3SO2S@E!t#0U!t#,FfrQ?_f8Q6S!t#-S!t#3bQ?g!t#3VO2S@G!t#0W!t#,HfnQ?af8Q6V!t#-V!t#3dQ?f!t#3YO2S@I!t#0[!t#,JfjQ?cf8Q6Y!t#-Y!t#/!sv2]O2S@K!sv0^!sv,LfiQ?ef8Q6]!sv-]!sv-!%@'0!%@5,8oQ?tQ?~g03C\S@MQ1=Q?s!#mD-40!#mDfk!s1,g!#mDC!#]]1j!#mD/@Ng03D:S@OQ=cQ6!'r:$1!#9\'!t;%!'KW'O1S@Pf<Q60O1S@!$x]$=Q@!zi$RO6!#8u%?sQ@PO3S@S!w?&!st/l!st,S@TO1S@U!wO/!#:}1m!#:},!wf%g03E>S@V!v1$!t%$5zQ@T!s\0l!t/+W!#QP%1=!#af$Q5zO2S@X!#FA58@Q8BQ8CQ!'\iH!#FM^8aQ?7!&gl&!&gi&5AO3Q8`!%|I'!#_-J!'PD$0!'PD-!v%&f0!v\'!#_L++048!#G,`!s+$!&5k$bO!-If$=Q@U!wM$WO1O3eQ23fA!yb$f0O6S@Yi2o1A!sX$o!|1$wQ?}Q!|+&!'>T&@NQ!zB%5}!zB&?vf<Q5}!%#r%=Q?vO2S@ZO6Q?w!yo,>jO1S@[!yZ2>m!yH,S@\!zg'!'uD&=Q@[Q@[O3eS@]!t}%5}!t}%!tu-zQ?|!tu'y!tu3?x!tu/?xO1S@^Q!tm%z!tm&@[Q@\Q!t0'?xO2S@_!t3-!t&&{!uy4y!}=,!'w87g!'w8C>a!}d%`f<Q5yO1S@a!u{'`O2S@b!}d,{Q@`O3S@c!vs,!tC8h!tCEjO2S@dO1S@e!up$!}\2dQ>jQ!}38!%1}H!&7c5!#6H$!&t$,g03E[S@f!s1%FDS@g!s1&eS@h!%-L&:uO3Q8L!&s~4@i!$|n1!$|d$!&~{-P!&~k-f5!$}>/5O2S@jf5!'#4-!$}BE!#U\A!#33+YQ8=!#3$'S@!&}j[!#4L?!'fg,2K!&Wq+@lQ8Z!'cKy!'fI,4N!tA-mQ!'bz0!tAP8]Q:z!sd-@k!&?:Zi2p4__x!#TA$p!s+$!'#WC!s%%}Q1Df0Q8?!$Eh%HQ3of5O2f6O2S@!'#j$Jf8!#eq$8ff:!$%L&f4!'a-$!#h@+!#uI+!s+5!%#i'!s+$!&?n-p!s+$!'a755Q!&#r/,1S!&s_++042!~c842!++:H4!-Wc-2S@ofUp+021p!$FV$!&tS$!w:$!#rKZ!#9p'e!#7o$!#7l%yO2S@p!#6b+!#By'?4e!#yF$f:f1g03GCS@qf1Q@4Q20Q5If0O5O2i2q2Hr!xC$q!s+$0!#Cd+i2r3Hms!s~$r!s+$ki2s4__r!&Mj$s!sW$ri2t4Hinv!s4$t!#Zk$n211!vE$1012!vN&!sF$ki2u3Hf!t@%u!sSEv2H!1B,$v!sRC!s+$2!sL'0!sL-123000i2w1e!u-$wi2x4Hsok!s4$xi2y3Hfb!s3$yi2z3Hv!s3%zi2{5Hpin!uy%{i2|4Hsc!#\x$|!s+$<i2}5Hnod!t$%}i2~2C!%6\$~!$hE$!+<,&KO2g03HNp!+80~!+80T[!&2//S@!&vO+@r!%I}GHQ1Mf!{m$!s0$1O!%2E/Q!+7u&!s+$!{[U!$5H&7CQ1IO3!+',,!+,;$R!%&]%4S@sQ!++2$HQ8;Q8:!'jU4@sO4eQ8gO6Q!'j?6!sg$O3O4S@teQ@tQ!'j:$!'hE=@sQ!'hE0@u!'hE5@uO4S@veQ@vQ!'P['9lQ:`Q!'>M-!'#e-!&x`-!&oZ-!&np-!&i47!&gKZ!&P9-!#7{6!#?Z2Q@f!s+$g!s+$hQ1!/OK$!'4X%JO2O3!sO&!'?\':u!'5-0!#Oj$JO2S@wQ!+#O$!s?$@wQ!+#M$!#OB%!+#N8!#@/0!s+$@jf2!#@5,6!#@5/6O2f6!'@@2!'@Y&6Q8P!#@DG!#<d9V!#=JH!#?i?\!#M725[!#?x&=O2S@xO3!#A@-!#A=w!'|<-7O2S@y!~u+z!#@tX!uF$@yQ!'874:z!+#_^!#B9J18!#B9'!'77::O6!+%7r;O6!#F`C7=Q@xO!%D84!tNP@z!tQ;<!uL0;6!#D6&!&\N[pi304__x6pB013!#<a$!&\b5i314__p5!sL$1!#3]D@n!#D'%3!#Ts%1Mf4O!-rg/!#Dt&lf!+i}&HQ1uf3!#UI%4O2!'9}%f9O!%ES'Q1If7O2f;!s7$f=Q1Kf4!':4$!sv,6O2f?O2Q1Kf6Q9z!#:X,!s+A!#ERA30!#EX4!s+$c!sD$1!+#u1ZO2Q5QQ4K!#Et3!#^N'!':g4!$xQ%!':h$]!':m,+!+$?+A!#<h_4Q!&Ar3!&6%%Q!&/9%!%p6$=JQ=IQ!%D~+Q!%Dy-21Q=MO3S@{Q!%DN3!%CK$!%C%5Q=RQ!%Bt9!%Bg4!%B_'!%BW<Q!%A~'!%Av'!%Ans!%Af'!%A^'!%AV'!%AN4!%AF'!%A>=!%A647r!s8'b!s8,!%A-j@|Q=eQ=fQ=gQ=iQ!%4A$=kO9S@}Q@uQ3wQ!%3d3!s@$O4S@~!#C,$=nQ!%3_1!xe%!%3</@~!%3<$Q!%/M<Q=zQ={Q=|Q@}O1SA0!%,^7Q=~Q>0QA0O!%,J'A1Q!%,&3Q!%+}0@}!$[2+!%+c6Q>6!tD&2!$Uh&!%+Y%Q>9!s@&3O!%+TH>;Q!u20A1Q!%&XB!tm/!%&>7!te,!%&>&!t]:!$bp8!%%n$!%$L1p!%$I$IO4Q!%#hF>E!uM5!$}uA!uM/!$}u7!uM-!$}u%!uM4!tL'GQA0!$|8,A1Q!${yB!tL/!${_7!tL-!${_%!tL2!vk:K!s+$!$ym0!yB%!vk%!$yC?>PQA0!$w^,A1Q!$wJ?>R!u?0!$ue7!u?-!$ue%!u?4!t:+!$uH>>T!t:0!$sI7!t:-!$sI%!t:0!vQ:W!s+$!$qW0!w9%!vQ%!$q0?A1Q!$pk?>\!u,0!$o-7!u,-!$o-%!u,2!$o-/>]!sx0!$m/7!sx-!$m/%!sx-!u}:`!s+$!$k=0!vc%!u}%!$jnG>d!tk0!$i14>e!tk/!$gL%!tk/!$bN$>oQ>pQ>tQ>uQ!$^a7!$^<$!$\o1!tR%!t}%!$\HF!$[j$!$ZE1p!#k+$IO4Q!$Yp7!$YP$!$X?1!w'%1IO4SA4Q?5O2SA5!$Wp,A5Q!$7~$A!$7~&!$2z$!$2K-?u!+7Q%gO1O3SA6!sA-y!sA17!#mM+5zQ1I!s<%8O2SA9O2SA:!$1}4@0Q!$1ZV@2Q!$0~&SA;!v,%!$0|4@5Q!$0Y>!s_2!$0Y,@7Q!$06>!s_2!$06,@9Q!$/k>!s_2!$/k,@;Q!$/H>!s_2!$/H,@=Q!$-}>!s_2!$-},@?Q!$-Z;!s\2!$-Z,@AQ!$-7;!s\2!$-7,@CQ!$,l;!s\2!$,l,@EQ!$,I;!s\2!$,I,@GQ!$+~;!s\2!$+~,@IQ!$+[;!s\-!sS&KQ!$+8;!sS,!#J10!#J;,8oQ?tQA:Q!$+31!#x2$@|!$&I+@PQ@QQ@RO6Q@SQ@!#K=$o!}g$6QA9!t]&!$-:&5}O2Q!#{2/p+03h!#{4+faQ?uf8Q5}!u%,5}!v42A7QA8!#zy8@|!#zy+!~W+Q@^!#y4%!~j,2O6QA7!#y&'!tU&!tj5i!tj,!sj0hO1!#cV%!se/!uF-eQ!#{sD@|!#{s+@`Q@aQ@bO6Q!#zj'@e!t_1!#4_%!t]&!#z>41I!#z>q!#yF3!#yL'!+_h,!#_d+Sf4Q8QO!#y&i!'>R&SA<!#YIZlQ8W!#Z/\m!#y$^@z!#b#0A<!'7ym!#Y{8!#wT%1I!#Y^+of4!'x+$!s7&1I!s7$7!s7%:q!+Ys$!#wX&I!#wLY!#wFPQ!#vN7!+YH_!#vN-!|5+eQ!#vI7A!#vI-Q@qf1QA;!#vD-!w&$!#v>3!sl$!#v7%!s+$!#v/%!s+$t!#t~Gu!sLH!#urc!tl$w!s+$x!s+$y!s+$z!s+${!s+$!#uF%!s+$}!sv$~f0O1n200212l!sw%2!t$$!s'$i322b!t#$!,&}%li333HfPpB0133i343HfS!s3$4!tg+0!u59i353_H!s3$35!u<7!sS163HFf!sS$6!sSE72_H!sR$7!sR?2!sR$82P!#d-$8i393P!/yS$39!u5E:2P7!sR$:!t_E;2P!#dm$;i3<3P1!s_%<!xQ+!t3<=3P1!tm%=!#|FC3>3P1!t5%>!sSE?3P14!sS$?!u6E@3P13!sS$@!t$EA3P1!|L$3A!sSEB3P11!sS$B!sSEC2P!t#%C!u%ED3P1!yt%D!sSEE3P!0#N$3E!tTEF3P!0$%$3F!sSEG3P2!u&%G!tUC!sF=i3H4RODF!}0$Hi3I4RODS!s4$Ii3J4Hstp!s4$Ji3K5Hsda8!tA$Ki3L4Hsda!s4$L!z,?213Li3M4Hdo!sb%Mi3N3Hdo!s3$N!{u?213Ni3O3Hte!s3$Oi3P2H!s2%Pi3Q3Htm!s3$Qi3R4Htt'!s4$Ri3S4HS8!s4%Si3T4Hsp!s4%Ti3U3Cml!tK$Ui3V6Celems!s6$V!t[?!w<%W5Cbase!sU$W!xmEX3Cex!sS$X!sSEY3Cst!sS$Y!wx?Z1a!uA$!#:9$!,9Q$!#7Z$!0-U%!t8?!s^%0127i3[5Csta!t@%[!uqE\4Cop!sT%\!uCE]3Chm!sS$]!sSE^3Ch!wY%^!sSE_3CBC!sS$_!sSE`3CD!#9;$`!|aEa3CH!sS%a!sSC!s+$8!tNC!s+$9!x;?b1C!w[$bi3c3_H!#4_$ci3d3MP!#3k$d!u[Ee2M!#;b$e!t_G!#;[D!sL$7!uSH:!sLH;!sLH<!w;?!zw'37i3f2HD!s2$f!v:Eg4HPB'!sT$g!sTEh3HS!sS%h!w|?i3HL!#3V$ii3j2MF!sY$ji3k3HAG!s3$!#6s+!|_<l3HR!{/%l!v>H!#<j=i3m3HR!yG%!$8_$=i3n3H!|d&ni3o2H!t:%oi3p2mc!s2$pi3q2SL!s2$qi3r2O!s2%ri3s2!|F&si3t2H!s>%ti3u2!|1&ui3v2F!sz%!$<|$ei3w2m!{%%wi3x4reg!#6W$xo").
Qed.

Goal True. idtac "c_h1 OK". exact I. Qed.

(* [comment removed for export] *)
Lemma c_h1n : forall regs m1 m FC HP DP OL SL,
  CI m1 m (W FC HP 0 DP OL SL) ->
  CREGS regs 0 (-1) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0xa0c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0xa40)) : word) m' s6u_rom)
    /\ CI m1 m' (W FC HP 1 DP OL SL)
    /\ MREGS R 0 0 0
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m FC HP DP OL SL HC HR0. open_ciT HC.
  destruct HR0 as ((P22 & P25 & P26 & P10 & P2 & P11 & P12 & P13 & P14 & P15 & P16 & P17 & P5) & P7 & P29 & P6).
  pose proof Hcf as (_ & HFf & _ & HfS & HfP). unfold dsl_SIZE in HfS.
  run_open 40%nat [true; false; false] NoReads (CBP ++ [(7, ELit 18446744073709551615); (29, ELit 18446744073709551615); (6, ELit 0)])
      [S; T; SP; E; 0; 0; 0; 0; 0; 0; 0; 0; NHP; NDP; NT; NSTP; STP t; dsc_off t; 0; 0] FC DL HP DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  blk_fin Hms HR Hfr HB HRC HAG MS MP MF HFf [KHl] ltac:(split; [cregs HR Hfr | fr_weak Hfr]).
Qed.

Goal True. idtac "c_h1n OK". exact I. Qed.



Lemma L2_hl1 : forall FC HP DP OL SL mc,
  L2 (W FC HP 1 DP OL SL) mc =
    (let '(node, mc') := l2node mc in
     (W (arr_set FC node (wrap16 1)) (arr_set HP 2 node) 2 (arr_set DP node (wrap8 0)) (wrap64 (OL - 1))
        (if stree_has t then wrap64 (SL - stree_Len t node) else SL), mc')).
Proof.
  intros. unfold L2. rewrite L2_step by lia. unfold l2node.
  destruct (mc <? 2); (rewrite L2_out by lia); reflexivity.
Qed.

Lemma L2_hl0 : forall FC HP DP OL SL,
  L2 (W FC HP 0 DP OL SL) (-1) =
    (W (arr_set (arr_set FC 0 (wrap16 1)) 1 (wrap16 1)) (arr_set (arr_set HP 1 0) 2 1) 2
        (arr_set (arr_set DP 0 (wrap8 0)) 1 (wrap8 0)) (wrap64 (wrap64 (OL - 1) - 1))
        (if stree_has t then wrap64 ((if stree_has t then wrap64 (SL - stree_Len t 0) else SL) - stree_Len t 1)
         else (if stree_has t then wrap64 (SL - stree_Len t 0) else SL)), 1).
Proof.
  intros. unfold L2. rewrite L2_step by lia. unfold l2node. cbn [Z.ltb Z.compare Pos.compare].
  replace (-1 + 1) with 0 by reflexivity. replace (0 + 1) with 1 by reflexivity.
  rewrite L2_step by lia. unfold l2node. cbn [Z.ltb Z.compare Pos.compare].
  replace (1 + 1) with 2 by reflexivity. replace (0 + 1) with 1 by reflexivity.
  rewrite L2_out by lia. reflexivity.
Qed.

End PhaseC.

End Walk.
End FXG.
