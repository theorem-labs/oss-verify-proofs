                                                  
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import BuildTree6u_1 BuildTree6u_2 BuildTree6u_pq BuildTree6u_pq2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_BuildTree6u_3 () := KReplay.lz_vm "#$qAC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel6ZIface3arrI!v>=Z!t:X4D17b3D6U=BuildTree6u_12CI!u/f>!sz+M!u>$bt_upd!ttm3LOC!stnFRM!st_>!st/pq2PQ!y425Logic2eq!y+o7arr_len!|H>Z02!vDl25DREGS!uP83and00C9!t9T2E17BitsLib2BR!tz_6Segs6u8s6u_segs!sr_:TreesRod6uAtrees_rod_clear6u!u\Y6MemRel9!s7$_out!}hnGB!tb`6mappedC56Stdlib6ZArith6BinInt1Z3sub!{6:x00I8!tIT6CatSim6msteps00C!siU8PropExec4mkstK!#7UC!#8j,!u7-4True01!z5f7s6u_rom!#3LnDI!xE`4cell!xC=addK!#:a:3nat!#;p-!sE71C=!{#j33FXG4Walk6PhaseD5OREGS!u1=div!#<l;4bool!#49Z9SymEx2Tac6reg_in!}[m5CLOBIK!u,A2!{p`getr!u#m8LOC_keep!viY<!ss+Lib7dsc_off!#;Be<DeflateState8sd_elems!#;I?1!y`=pow!tbf9!#@v'4t!u\Y!#9p1Api6u:call_frame!wIY8DSLayout=p_pending_buf!v+<2le!#3w_;sub_franges!#8~8or!}P[!uB+8dsl_SIZEK!#?n;1C!#8]?;bv_unsigne!#Egm8loc_!#6p?>pow_pos_nonneg!wM>tI!#:K<0!s^<:pow!t&'4!sJ&9micromega9SatDivModCZ_mod!sP&!t[C6modulo!#4f<list01I!t?5:ZM!s1';!s{%!v~$!#MO=!sr%0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F6!sJF4K!uHL!tA77EnvRing5PExpr!wd8!sI22!sIE1!tbD3Op2!t;G4K!w+A1!sF<!#Ts&2!x5<8B!v7&!sH6!{b-CZ!sT$Checker_sound!#4i72eq!t^>!#>^$1!t:A=!t:0C!{T<4find!y3F5!#O7`3BRH!sha6BR_out!#9%a;dsl_scalars!sqb:dsl_arrays!#>vo9tree_len!toc9dsl_pendAC!#;f7not!#CVe9BRT_cells!#>o_5!si%!vgo5tsize!#YZqge!vSg8BRT_descI!#G+q7!yS$id!#\Jg!vi,:toff_!vn%!#Gg;mul!zpZ!#YY&3SDA!#ZJi3R6uK!v{{1!t$|2!t$|3!~c88eq_ind_r!x$b;sdes!#Fs$!#_Tj9trod_ok!#_LZ!yl-TP!sicEXP!#Qgr=sd_extra_base!t+wmax_length!#LJl9!~h$mod4!szm;elems_range!s|ntsize!#Uj$!s|n!#We%_val!vtnSDA!uvs9STP!sz&!{ca@!#g:$_rod_apart!#D]E!#H_E7!teb5tr_lo!skfhi!skb8tr_sdesc!snY:!#bH$Expr2zw!#Im+5Lists7ListDef6Forall02I!#BEX!t3%8sideco!#qX\!sn+c_de!#Dp[!#e3+3mkEC!#LX:3app!#VmA2!tOc6NoVal!#3$m3stF!v4dF0'K!xVi5K!zSc4e!#T[$!sni3!uNj!sna6region01!#K{_<cell_read_at!#WPH!#hO<6of_nat!sF<9mod_small!#T|5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#E?8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#_e;3na!#_d8!#cV:2!xrD5Psatz!#_u7!sO82!tLN!#^jI5!#s_^3rdn!#;+ded!#_SC1!$8>:?!s<26BvBase=bytes_le_to_Z!#<3B1!#;C_9scs!#;Dh=!t^%_o!}c$!#6`i1!tdc7pins_ok!#hf<prod00I!t~i0K!t6A1!|;K5!sOK7!#EtD5!#4t+7!#34%?Relation!#6f+flexivity!sTEBPreOrder_R!s]&!#YA<;le_preorder!wK<:comparison!va>!sL/2!}pevv!ysc8vb_goa!#`zg;LmatchModel8pb!#L\^7TreeMem8hv!#NG[!tm@w!tm'!xc;=mod_pos_bound!#Vl}it!#Flm8stree_dl!yrd3vf!#4hc8f!ys'!#5Ybrg!so$I!#E;f!#N%`7flat_ok!#M<<snd!t0`6sok!t/@fst!#<}J>Riscv!sE+8store_ok!wWc>symex_!su'!$%L2Peano2l!$%J54Znat5Nat2Z6inj_le!#DCA7!#Ge%!#Hw<to_na!#>:c8!yy&!zjd;!v9&oundC<!~7j!$<7+4stC3!trc6NoDirs!#Nr_9sym_state01!#Aai:!~>asentry00K!slg1I!v;j!#3u`3run!zPd!uH$!t]%!#3\;6!#hi$!$W2=N00!$6}@5bv_eq!#6\`regs!#4N[!x1+_reg!#9kdchanged!sndsr_pi!#~~Z!uJ&5sr_i!#9Nainv!vyc4s_pc!sh`9mem!#Nl^!v-+_log!#SBU7CatExec6wbytes!#R6RZ_to_le_!sc&!{u?4BvWf!$2o9x!#O}Z!$'s4other!v#^D!~W%_!uP1!#=M<9i!$@v'!u8X!$2`&@!$E&,_mono!v/f<BRT_max_cod!#pvbB!$[e1_w!#}+Y7RomRead<wr_ok_!z6&!sq`:!sq%!#`O$!yw66!$#-$!|pZ!#d|$>!s7$_out!t6%!yxVStoreOk<!ui%_grow!$3]`@cell_write!{^&!yJeB!sz-same_at!$&z;tra!#7na6s!$3{]!#9J+:!$Wk$_sub".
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
Local Abbreviation DREGS := (BuildTree6u_2.DREGS S sp t).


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


Definition stC3 : cfg := CFG FB [] [EVar 1%nat] [AddrU.f_pqdownheap; (addr! (AddrU.f_build_tree + 0x1d0))] [].
Local Ltac run fuel dirs rds pins pv FC DL HP DP BC := run_with stC3 VB fuel dirs rds pins pv FC DL HP DP BC.

Local Ltac run_open fuel dirs rds pins pv FC DL HP DP BC := run_with_open stC3 VB fuel dirs rds pins pv FC DL HP DP BC.
Section PhaseD.
Variables (FC DL : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z).
Local Abbreviation W h := (U FC DL h HL HM DP BC OL SL MC).

Hypothesis RFC : forall i, 0 <= i < tsize t -> 0 <= arr_get FC i < 65536.
Hypothesis RDP : forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256.
Hypothesis Hhl : 2 <= HL <= 572.
Hypothesis LFC : arr_len FC = tsize t.
Hypothesis LDP : arr_len DP = 573.
Hypothesis Hmc : 0 <= MC < 600.
Let Hhl' : 1 <= HL <= 572 := conj (Z.le_trans 1 2 HL ltac:(clear - Hhl; lia) (proj1 Hhl)) (proj2 Hhl).

Local Abbreviation PQ := (BuildTree6u_pq.PQ t HL).
Local Abbreviation DI := (BuildTree6u_pq.DI F mem0 S p PBL ds sp t FC DL HL HM DP BC OL SL MC).
Local Abbreviation pq_run := (BuildTree6u_pq2.pq_run F mem0 mem S p PBL ds ra sp t HH FC DL HL HM DP BC OL SL MC RFC RDP Hhl' LFC LDP).

(* [comment removed for export] *)
Definition OREGS (R : bvmap 5 word) (n : Z) : Prop :=
  getr R 10 = zw S /\ getr R 11 = zw T /\ getr R 12 = zw n /\ getr R 1 = zw (addr! (AddrU.f_build_tree + 0x1c8))
  /\ getr R 8 = zw 1 /\ getr R 19 = zw n /\ getr R 20 = zw S /\ getr R 22 = zw T
  /\ getr R 24 = zw (S + 2976) /\ getr R 25 = zw (S + 5300) /\ getr R 26 = zw (S + 2047) /\ getr R 2 = zw SP.
(* [comment removed for export] *)
Definition EREGS (R : bvmap 5 word) : Prop :=
  getr R 20 = zw S /\ getr R 22 = zw T /\ getr R 24 = zw (S + 2976) /\ getr R 25 = zw (S + 5300)
  /\ getr R 26 = zw (S + 2047) /\ getr R 2 = zw SP.

Local Ltac oregs HR Hfr := unfold OREGS, EREGS; repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma d_pro : forall regs m1 m h MC0 regs0,
  CI m1 m (U FC DL h HL HM DP BC OL SL MC0) -> LOC m1 -> FRM m1 regs0 -> PQ h -> arr_len h = 573 ->
  DREGS regs HL MC ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x198)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_pqdownheap) : word) m' s6u_rom)
    /\ DI m' m' h /\ LOC m' /\ FRM m' regs0 /\ cell s6u_segs m' (SP + 8) 8 MC
    /\ OREGS R (HL / 2)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_BuildTree6u_3 ()) [] "#<$>p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005<S1CQ1>g005ZS1Dp,1Fp,4mem0p,1Sp,1pp,3PBLp,2spf4f3g006gS1Ep,2dsp,1tp,2FCp,2DLf2p,2HLp,2HMp,2DPp,2BCp,2OLp,2SLf1O<O9g008@S1F!t-%2spp,1tf5O4g009NS1G!t9%6f2O3g00:\S1H!t6&HLf5!s;$;jS1IQ1Cg00<DS1JQ1Cf6O2g00=VS1KQ11!v[$1!s%-!v[$LO1!s$%S1M!s,%N!sv$>4S1O!t_1:!uB'MCO6f5Q!v:D:f9Q!v598!v5B7!v5&?DS1Pg00?_S1Qg00@`S1RQ1K!y$11!y=71!s/11!yO+SO1S1TO1S1UO1S1V!uw'O1S1WO1S1X!s8,!s<%Y!t@71Q!sO5Z!ti:1Q1W!sR1O1S1[!v]<f:!vV:9!vVB8O<O;Q!vQ$AlS1\f:O1!s5%CES1]g00DL!xC+O2S1^f;f:!x_$EYS1_f:g00F]S1`Q1`!sK$!uH-VO1S1a!u2%bO2S1c!sC$!}'$dO2S1e!uu4!yt&S1f!s,%gO3O2!zT$G:S1hQ1>!s%$hQ!}9$!tx%GTS1iQ1Rg00HWS1jp,2fxf?g00IXS1kQ1<!t5-1!{?1!w>5!s5%4O1S1lO1S1m!t`'n!s,%o!w^3O1S1pg00J;S1qO3S1rf=g00JWS1sO5Q!t^'1Q!tY3!tD2!te51Q!tQ%t!t3%u!tH5!tN'vQ!tI%wf0Q1sO5S1xO3!v<%KbS1y!}-?ds!}h+!yO,!yMA!~1$f0f0f<ODQ1PQ!#4920O4S1z!s@$!#4:%0f:!t`'M0S1{Q1Rf0g00N2S1|Q!y0&8O1S1}O2S1~g00NOS20Q!s%7g00NnS2!us%22O1S23O1S24O1S25O1S26O1S27O1S28!#4-$5S29!tM%OMS2:f1g00PmS2;!u`$!w\'!~P%2<O2S2=O2S2>Q16Q1!sy$?Q1Ig00QJS2@g00QjS2A!u9$S1S2B!zb$TAS2CO3S2DQ1I!#9B$TaS2Ef3f1O2S2FQ2EfAf1O2O3!#9A$i201rpB1120O2!s$,i212m'pB0121O2i221R!s3$2O2f0Q1QQ1RQ1YQ1ZQ!~s?<!~s:;!~sB:!~s&Q1\f=!~n$Q1]Q1^f>f=O3Q1_f=Q1eQ!}S'!sP&>!sP/?f>!sP%>!sP,Q!}v7Q!}q$!|4+CQ1rfA!{&$Q!{&&Q!z}~@!z}&!zi2!u2$PQ!yH$Q2>Q2?Q!xA'Q!x3%E!x3/!x-5!x$'!w{/\f@!v@/BfA!v@%A!v@/!sD'CfB!sD%B!sD'!v\GGQ1rfE!v\~!v\1D!v\9B!v\DI!v\U!v4$EfD!v4%E!v4'g00Ub!uW03mem!u]9ra!ub/HHfGfFf1fAO?!#4n3FO4f0!s<4GO4!u`${Q1RfHQ!#4f+9O1S2GO2S2HQ28Q1|p,1Sg00W5S2Ip,1tO!~]$JO5!sf9!#>e1!#44%KO1S2L!s2%MO1S2NO2S2OQ28p,1S!sr>mO1S2PO1S2QO2S2R!tb,!t<7!s524O1S2SO1S2TO1S2UO1S2VO1S2WO1S2!#@P-2S2Y!tT;:O1S2ZO2S2[Q28g00X@S2\!v%&!u|@!tI$]O1S2^O1S2_O2S2`!sj%YYS2aO5!sa8!sT%bO1S2cO2S2d!uk$`Q1`g00Z7S2eQ2<Q1dO2S2f!sZ$3!u9%g!wu,ZTS2h!wu,iO2S2jO5!zU'!}8GMQ1rfK!}8~!}81J!}89H!}8DO!}8U!w;$JQ!{I%!{21KQ!zU8KQ!z:%!y=1KQ!y&$Q!x}7KQ!xZ$Q!xU-KQ!x:%!wP1!sW'L!tH9L!tH8L!tH>L!tH5L!tH4!xpGQQ1rfO!xp~!xp1N!xp9L!xpDS!xpZN!w89O!w88O!w8>O!w85O!w86!sU'P!t/8P!t/>P!t/5P!t/2!x?GUQ1rfS!x?~!x?1R!x?9P!x?DW!x?ZR!vw8S!vw>S!vw5S!vw4!sS'T!so>T!so5T!so0!wfGYQ1rfW!wf~!wf1V!wf9T!wfD[!wfZV!v_>W!v_5W!v_2!sQ'X!sQ5X!sQ-!w0G]Q1rf[!w0~!w01Z!w09X!w0D_!w0ZZ!vA5[!vA-p,3Hcfg00[f!uj%!#EA&g00]8S2kp,1pO1!#]g,Q1gO7S2l!u7$Pg00^ES2mQ1g!sD$O2S2nQ2m!sQ%!#@/%K!#Bf&1Q!#D/$o!#D/$pO1S2qO2S2rO2S2sO2S2t!s{&aS2up,1F!#Yy+gO2S2vQ1gO3S2w!tM$_!t~%Q!s=+x!sd%_jS2yQ2m!#A=+`DS2zO2S2{Q2vO2!tp'p,1SO2O2S2|Q!sX'Q!uk1O2S2}!s[0!sG+!s`%~O2S30O2S31O2S32!xE+^f[O3f0Q2tQ3!zs$2wQ31!sE+bf_!sE%!s<%PQ2xQ30!sE+ffc!sE%!s<%PQ2|Q2~!sE+jfg!sE%|Q2~p,3HspQ2tg00aLS33!xX&n!#H^82]O1S34!#Ya'35O2S36!#Eg$agS37Q1<Q2EfkQ1kQ15!#E1&!#Z/$38!un$39!}k/!t842bO1S3:!t-%;O2S3<Q28Q!t%5}!s|&=!s|%>O5S3?!t#82WO1S3@O2S3A!sr9!z#%7O1S3B!t}+C!t#%DO5S3E!u$>!u-&SO1S3F!v:,GO2S3H!t><2Q3BO1S3I!t>+J!t>%KO5S3L!t><u!t+%MO2S3N!uD>!t+%OO1S3P!t/&Q!t/%RO5S3S!wI?P!u:'TO2S3U!t4<mO1S3V!t+&W!t+%XO5S3Y!vMA3O!t/'ZO1S3[O2S3\!t4<t!v@+]!t1%^O5S3_!t1BI!t/%`!s,%aO2S3b!t1;3FO1S3c!t4&d!t4%eO5S3f!t49fO1S3gO2S3h!sz;2T!u,+i!sw%jO5S3k!u,<;O1S3lO1S3mO2S3n!t#82_!sz&o!sz%pO5S3q!v%A2!#e|'S3rO2S3s!u~<4O1S3t!t1&u!t1%vO5S3w!t1;2!#o^$3xO2S3y!x2<UO1S3z!t#&{!t#%|O5S3}!s|6aO1S3~O2S40!}e?TO1!w%'4!#6Q$42O5S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2g00bQS4>!#Y5R2HHfofnQ36Q39fYg00cdS4?Q2<Q2qO2S4@g00dLS4AQ2aQ2!t=$BQ2m!s4$qO2Q!s?&rO2!#=9'000S4C!sK'!sY$Dg00dhS4Eg00eDS4F!t/%f1O3pB0000i232HapB0123S4GQ4DQ4E!si'!t'/!sF$Hg00ehS4I!#XV$}O2S4J!sT%!#:x$S4K!sc&!sC%L!s4%g00fYS4M!s]-N!u/3OQ!uu%1dO2S4PQ!ue+1d!ue,f!s\3Q!u$&!uP%1d!uP,!uJ'R!uJ1f!uJ3SQ1C!#wi$g9S4Tg00gYS4UO1g00hES4VQ!s3'eS4W!sP%iCS4XQ1Cf!yT$Yf1g00iaS4ZQ1CO1O4S4[g00j?S4\!s8$g00j]S4]g00kAS4^!s;'klS4_g00lKS4`Q4`g00lkS4ag00mKS4bQ!sQ&Q4_Q!sG$Q!sB%oS4c!sB:nSS4d!tt%o>S4e!s1&aS4f!u_$!{L$gg010DS4h!s9$!#:/0!#pR'2UO1S4iO1S4jO!#]H+1S4kO2S4lO3S4mg010gS4ng011NS4oQ1CQ!t8&!#ly%2S4pQ!t8&gO2S4qO3O4g0121S4rO7Q!uA9Q!u<$Q4pQ4nQ4gO4Q4rO7O7S4sg012QS4tQ4`O1Q!vD9!s|Bm!s|$!t|%o!t6'!tr%bO2S4uO3S4v!s9'!zP$wO3!tS&!t&Be!s+$vQ4uO3!u32O8g0133!sd,aO2S4xg013Uf0f2g014GS4yQ2@g014aS4zO2S4{Q1I!s9%5Af0f2O2Q4zO3dg015mQ1CQ2af1O3O4S4|i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!|<$7i284__x!#IL$8!|#%!#E~'f0Q!xh%}Q1`f1!x<$O2Q2mf1f0!#6F$~!sS,1!sS%50!#aw$f2!vx%51!vm$!s^$Q1|Q51!s>$f1O2!}O07!s+$8f0!#G]'f8O3i297__arith!u5$9i2:7__sat57!s7$:i2;!s7&8!s7$;i2<!s7&9!s7$<i2=!s7%60!s7$=i2>!s7&1!s7$>!u;&2{Q1e!tw+1c!tw$!#I7&eS52Q4@Q4CQ4GQ4HQ4JQ4O!xh$TQ4UO1Q!#3?%Q!#3/$1O2S53Q!~n&!zs:g016LS54!{7V!{'%g!z3$S55!z6$!zG$55!{+&35O2O3S56!{+N56!{i'}O2S57O3S58!t&61KQ3`O1S59!t2%:!{X+Q!uDX!u02~!s|%;Q4nQ!u6J!tu3!v5$<!}?,7Q4xQ4|!|4%!|$%!{w%!{o%!{^&1P!xl$`f0!z|&=!zr$=!vk$S5>!{,,>!vA&?!sG&59O2S5@O!#Ze%!sL&=!uB$S5AQ!sb'!sW+!t-%BO!#Sd%1127!{c&O1!{R'?6!zf$!{/%?i2@!zv%1!{/%@i2A!s7&!sX%A!#B[+oQ36Q28Q39O5S5C!s?0!#M>$>!#Mt-oQ!#L`%D!s<2!#K^$K!s<2!#Jn$R!s<2!#Iv$X!s<2!#H~$^!s<2!#H1$e!s<2!#GK$j!s<2!#F`$p!s<2!#Es$v!s<2!#E0$|!#W1'oQ!#DJ$42!#j#+!s$1S5D!sR&p!vR'!#Dv&lQ!#QA$O5fh!sJ&q!sJ3m!sJ+S5!#Oc,rQ!#QE1nQ!#Q7$!t~/rQ!#Pv1nQ!#P[$!sK2H!sK3J!sK6N!sK3Q!sK6U!sK3W!sK6\!sK3]!sK6b!sK3d!sK6h!sK3i!sK6n!sK3o!sK6s!sK3u!sK6y!sK3{!sK'!sH&!#JF1nQ!#J-$!y1=Ff1i2B4HFRMpB012Bi2C1H!s1$C!#;L$n211100001012!s/$00OBQ33Q3?Q4=Q!#JH]<Q3>fYQ!#9nJ!#9dC!#7AW!#9Q8;!#7G$G!#9QNGQ!#9F$HQ4nQ!#9$b!#8j%!tOI!tA&!#8\Y!#8R+;O2S5I!#8R+I!#8R%JQ!#8G/5AQ!sL'5JQ!#81?!#8#$!#7t$!#7i+5CQ!#4C-<!#4C2!#3O%fhQ5EQ5F!{j,s!sS3o!sS+S5K!sN0A!sN3!#4#3s!#4#2o!#4#5s!#4#2o!#4#5s!#4#2o!#4#5s!#4#2o!#4#5s!#4#2o!#4#5s!#4#2o!#4#5s!#4#2o!#4#5s!#4#2o!#4#5s!#4#2o!#4#2s!#4#2o!#4#?S5L!s_&t!x>3p!xk,!#kF&u!sJ3q!xb-M!tu,v!xb3r!xb6v!xb3r!xb6v!xb3r!xb6v!xb3r!xb6v!xb3r!xb6v!xb3r!xb6v!xb3r!xb6v!xb3r!xb6v!xb3r!xb6v!xb3r!xb3v!xb3r!xbBNf1!#9Y&D2H!#Wt$D!#9Z<!sR%!#:$IEQ4<!#:$^AQ3D!#:$~!#:$]@!#:$$O!#:$NO!#:$%P!#:$m!tOI!tA&!#:$c@O2S5Q!#:$+Q!#:$%R!#:$4!sL&5R!#:$e!#3G0l!#3G'!#:$-5KQ!#4n-A!#4n2!sY'0Q5MQ5N!|b,w!sS3s!sS+S5S!sN0H!sN3!#4R3w!#4R2s!#4R5w!#4R2s!#4R5w!#4R2s!#4R5w!#4R2s!#4R5w!#4R2s!#4R5w!#4R2s!#4R5w!#4R2s!#4R5w!#4R2s!#4R2w!#4R2s!#4R=S5T!s]&x!wo3t!xD/!sJ%y!sJ3u!x;-U!ts,z!x;3v!x;6z!x;3v!x;6z!x;3v!x;6z!x;3v!x;6z!x;3v!x;6z!x;3v!x;6z!x;3v!x;6z!x;3v!x;6z!x;3v!x;3z!x;3v!x;@V!#9e+E2H!s2%E!#9eG!#:3jLQ4;!#:3^HQ3K!#:3~!#:3]G!#:3$W!#:3NW!#:3%X!#:3m!tOI!tA&!#:3cGO2S5Y!#:3+Y!#:3%Z!#:34!sL&5Z!#:3e!#3F0l!#3F'!#:3=!sY1p!sY,!#:3,5SQ!#5H-H!#5H2!sY-UQ5V!}a,{!sS3w!sS+S5[!sN0N!sN3!#5+3{!#5+2w!#5+5{!#5+2w!#5+5{!#5+2w!#5+5{!#5+2w!#5+5{!#5+2w!#5+5{!#5+2w!#5+5{!#5+2w!#5+2{!#5+2w!#5+;S5\!s[&|!wH3x!wu/!sJ%}!sJ3y!wl-]!tq,~!wl3z!wl6~!wl3z!wl6~!wl3z!wl6~!wl3z!wl6~!wl3z!wl6~!wl3z!wl6~!wl3z!wl6~!wl3z!wl3~!wl3z!wl>^!#9p+F2H!#t%$F!#9JG!#:>~!#:>4SQ4:!#:>^NQ3R!#:>~!#:>]M!#:>$_!#:>N_!#:>%`!#:>m!tOI!tA&!#:>cMO2S5a!#:>+!$-2%5b!#:>4!sL&5b!#:>e!#3E0l!#3E'!#:>=!sY1p!sY,!#:><!sY1t!sY0!#:>&5[Q!#5z-N!#5z2!sY-]Q5^!~`+p+01@!sV3{!sV+S5c!sQ3U!sQ3!#5d2!sN&\!sN3]!sN9b!sN3d!sN9h!sN3i!sN9n!sN3o!sN9s!sN3u!sN9y!sN3!#5v/!sK%!#5y1{!#5y9S5d!s\,A!w<3|!wl/!sM+B!sM3}!wc-e!t{0C!wc3~!wc9C!wc3~!wc9C!wc3~!wc9C!wc3~!wc9C!wc3~!wc9C!wc3~!wc9C!wc3~!wc6C!wc3~!wc<f!#:\+G2H3!s2$G!#9hG!#;&~!#;&ZYQ49!#;&^UQ3X!#;&~!#;&]T!#;&$g!#;&Ng!#;&%h!#;&m!tOI!tA&!#;&cTO2S5i!#;&+i!#;&%j!#;&4!sL&5j!#;&e!#3Y0l!#3Y'!#;&=!sY1p!sY,!#;&<!sY1t!sY0!#;&9!sY1x!sY0!#;&&5cQ!#6r1U!#6r2!s\-eQ5f!#3h/D!sV2!#8a%!sY&S5k!sT3\!sT6!#6Y6D!#6Y1!sQ&d!sQ9h!sQ6i!sQ9n!sQ6o!sQ9s!sQ6u!sQ9y!sQ6!#6h3D!#6h1!sN%!#6k6S5l!s],E!w&6A!w]/!sP+F!sP6B!wT-m!u,0G!wT6C!wT9G!wT6C!wT9G!wT6C!wT9G!wT6C!wT9G!wT6C!wT9G!wT6C!wT6G!wT6C!wT:n!#;?+H2H4!s2$H!#9}G!#;e~!#;e~Q3_Q48!#;e^\Q3^!#;e~!#;e][!#;e$o!#;eNo!#;e%p!#;em!tOI!tA&!#;ec[O2S5q!#;e+q!#;e%r!#;e4!sL&5r!#;ee!#Gp0l!#3g'!#;e=!sY1p!sY,!#;e<!sY1t!sY0!#;e9!sY1x!sY0!#;e<!s\1|!s\0!#;e&5kQ!#7g1\!#7g5!s_-mQ5n!#4s/H!sY6D!sY+S5s!sT3b!sT6!#7E6H!#7E5D!#7E8H!#7E5D!#7E8H!#7E5D!#7E8H!#7E5D!#7E5H!#7E5D!#7E5S5t!s[,I!vU6E!w0/!sP+J!sP6F!w#-u!u'0K!w#6G!w#9K!w#6G!w#9K!w#6G!w#9K!w#6G!w#9K!w#6G!w#6K!w#6G!w#8v!#;D+I2H5!s2$I!#9\G!#;j~!#;j~!#;jJfQ47!#;j^bQ3e!#;j~!#;j]a!#;j$w!#;jNw!#;j%x!#;jm!tOI!tA&!#;jcaO2S5y!#;j+y!#;j%z!#;j4!sL&5z!#;je!#\40l!#3`'!#;j=!sY1p!sY,!#;j<!sY1t!sY0!#;j9!sY1x!sY0!#;j<!s\1|!s\0!#;j<!#6`3A!s_0!#;j&5sQ!#8A1b!#8A5!s_-uQ5v!#5x/L!sY6H!sY+S5{!sT3h!sT6!#7w6L!#7w5H!#7w8L!#7w5H!#7w8L!#7w5H!#7w5L!#7w5H!#7w3S5|!sY,M!v$6I!v[/!sP+N!sP6J!vR-}!u%0O!vR6K!vR9O!vR6K!vR9O!vR6K!vR9O!vR6K!vR6O!vR6K!vR6~!#;I+J2H!#3J$J!#9;G!#;o~!#;o~!#;opkQ46!#;o^hQ3j!#;o~!#;o]gO2O3S60!#;oM60!#;o$61!#;ol!tOJ!tA&!#;ocgO2S6!$tH+62!#;o$63!#;o3!sL'63!#;oe!#pU0l!#3Y'!#;o=!sY1p!sY,!#;o<!sY1t!sY0!#;o9!sY1x!sY0!#;o<!s\1|!s\0!#;o<!#6Y3A!s_0!#;o<!s_4E!s_0!#;o&5{Q!#8s1h!#8s5!s_-}Q5~!#6}/P!sY6L!sY+S64!sT3n!sT6!#8Q6P!#8Q5L!#8Q8P!#8Q5L!#8Q5P!#8Q5L!#8Q1S6!sW-Q!uS6M!v-/!sP+R!sP6N!u}-6!u#0S!u}6O!u}9S!u}6O!u}9S!u}6O!u}6S!u}6O!u}47!#;N+K2H7!s2$K!#8rG!#;t~!#;t~!#;t~!#;t:qQ45!#;t^nQ3p!#;t~!#;t]m!#;t$8!#;tN8!#;t%9!#;tm!tOI!tA&!#;tcmO2S6:!#;t+:!#;t%;!#;t4!sL&6;!#;te!$+{0l!#3R'!#;t=!sY1p!sY,!#;t<!sY1t!sY0!#;t9!sY1x!sY0!#;t<!s\1|!s\0!#;t<!#6R3A!s_0!#;t<!s_4E!s_0!#;t<!s_4I!s_0!#;t&64Q!#9M1n!#9M5!s_,66Q67!#8&/T!sY6P!sY+S6<!sT3s!sT6!#9'6T!#9'5P!#9'5T!#9'5P!#9'/S6=!sU,U!t~6Q!uY/!sP+V!sP6R!uP->!t}0W!uP6S!uP9W!uP6S!uP6W!uP6S!uP2?!#;S+L2H8!s2$L!#8QG!#;y~!#;y~!#;y~!#;y`wQ44!#;y^sQ3v!#;y~!#;y]r!#;y$@!#;yN@!#;y%A!#;ym!tOI!tA&!#;ycrO2S6B!#;y+B!#;y%C!#;y4!sL&6C!#;ye!$AN0l!#3K'!#;y=!sY1p!sY,!#;y<!sY1t!sY0!#;y9!sY1x!sY0!#;y<!s\1|!s\0!#;y<!#6K3A!s_0!#;y<!s_4E!s_0!#;y<!s_4I!s_0!#;y<!s_4M!s_/!#;y'6<Q!#:#1s!#:#5!s_->Q6?!#9//X!sY6T!sY+S6D!sT3y!sT6!#9]3X!#9]5T!#9],S6E!sS,Y!tQ6U!u+/!sP+Z!sP6V!t{-F!t{0[!t{6W!t{6[!t{6W!t{0G!#;X+M2H9!s2$M!#80G!#;~~!#;~~!#;~~!#;~~!#;~&}Q43!#;~^yQ3|!#;~~!#;~]x!#;~$H!#;~NH!#;~%I!#;~m!tOI!tA&!#;~cxO2S6J!#;~+J!#;~%K!#;~4!sL&6K!#;~e!$U~0l!#3D'!#;~=!sY1p!sY,!#;~<!sY1t!sY0!#;~9!sY1x!sY0!#;~<!s\1|!s\0!#;~<!#6D3A!s_0!#;~<!s_4E!s_0!#;~<!s_4I!s_0!#;~<!s_4M!s_/!#;~=!s_4Q!s_0!#;~&6DQ!#:Y1y!#:Y5!s_-FQ6G!#:4/\!sY6X!sY+S6L!sQ/!#:74X!#:7'S6M!sQ,]!s|6Y!tW/!sP+^!sP6Z!tN-N!sQ,_!tN6[!tN-O!#;]+N3H1!#7H$N!#7hG!#<+~!#<+~!#<+~!#<+~!#<+L!#;{\40Q42!#;{~!#;{M5;!#;eM5;!#;e%!%CCn!tOI6!%CCb5A!$7<+A!#;Z%Q!$7<4!sL&6Q!#;Zd!$j51l!~o+!#;Z<!sY2p!sY,!#;Z;!sY2t!sY0!#;Z8!sY2x!sY0!#;Z;!s\2|!s\0!#;Z;!#5o4A!s_0!#;Z;!s_5E!s_0!#;Z;!s_5I!s_0!#;Z;!s_5M!s_/!#;Z<!s_5Q!s_0!#;Z;!s_5U!s_0!#;Z&6LQ!#:b0!s_5Y!s_0NQ6Of!#4y-!#9c~!#9c~!#9c~!#9c~!#9cqO4!s$9!&Cw'nfkO3ei2O4Hsp'pB212Oi2P3_!%2B%Pi2Q3HfS!s3$Q!t9'00!t0&!t_1Ci2R3_!%En%R!sS+1!sS;S3_!%Y&%S!sSET2_!%l2$T!sR?212C!uS+\fY!&N9%!&reI]!&re9\!&NG@f[!&re,]!&ny-^f]!&kM$]!&re0!&PPDbQ1rf`!&PP~!&PP/_!&PP8]!&PPCd!&PPQY!wSL_!wS:^!wSB]!wS-`!wS/af`!wS%`!&w:5a!sP/bfa!sP%a!&w:PfQ1rfd!w{~!w{1c!w{9a!w{Dh!&w:Vc!v@/efd!v@%d!&w:6ffe!sD%e!&w:NjQ1rfh!v\~!v\1g!v\9e!v\Dl!&w:Yhf!v#$_fh!v4'p,3HLbg0170!u]%!uV/!&vA%PQ!&BL%{Q2rO2O2S6R!s?&!&@{%!&V6'!s7$}!sM+S!sJ$!&5<&!sM3p!&WK&6T!sN$!&Xf%!&uS$2QO2Q1}!v%&!sA0!&?/51Q2VO1S6UO1O1S6!'7]+2Q2<!sjA1Q!sU01K!&So$6WO3!sZ'!&Y/1!}k$O2S6XO2S6YO2S6Z!ytGoQ1rfm!yt~!yt1l!yt9j!ytDq!ytT6RQ6ZQ1PQ6SQ6Y!v&GsQ1rfq!v&~!v&1p!v&9n!v&Du!v&U!uy%PQ6TQ6X!v&GwQ1rfu!v&~!v&1t!v&9r!v&Dy!v&UTQ6Xg0182!#<_Hv!#<_9u!#<_AtO<S6[fFO<Q1Pg0197S6\!tA/fv!t8'Q6[O8!sL%:BS6]Q1R!sC%Q6[O4!s?%;LS6^Q6[!'AU%1<cS6_!sO'p!sO'Q1]!u@-fv!x#&_!su&2z!s7,!#3H3Q1=g01=lS6`!w%$A!sl'0O1Q4tQ1@O1S6aO3O1S6bQ!sL'fxf1O1Q!s?%!wN%i2U1x!wS$U!wS/!#;R$!u{2w!u{+!w,9v!w,BuO<S6c!v]$Q!vX%!sx$Q6c!v/%6^Q6!#=:%!vN%w!vN%c!vN7w!v=+w!vN3w!vN7Q!u~/y!u~4!uy5!}1G|Q1rfz!}1~!}11y!}19w!}1D~!}1U!xi1y!xiBx!xiBwO<!xf/z!#<3$!sq8y!sqBxO<S6d!yH,d!yH/z!yH%d!yH7!y7,z!yH3z!yHD|!yHH!uV'{!uV>z!uVByO<S6e!uV,e!uV/{!uV%e!uV7{!uE+{!uV3{!uVD}!uVD!{vF!#]{$1rf~!{y~!{y1}!{y9{!{yCp+0!&RM$!{|Q!xL$}!xL>|!xLB{O<!xI+!sh9}!shB|O<S6f!y'/~!y'%f!y'7~!xr+~!y'3~!y'C!x=$!y-F!uC>~!uCB}O<S6g!uC-p+01@!uF%g!uF6!sE$!u8'!sR'!uL/!s:$!uOGB!uOB!{UJEQ1r!yb$!{X~!{X0!u2$!{[8!v:-!{^AG!{^U!xN:!y8$!u/B!td$<!xQ2C!#9B<!uW$!szEA!|W'!y64C!xz/C!y66C!y6GE!y6D!uE-D!uEAC!uEEB!uE<D!u1/D!uE6D!uEGF!uE@!{SJI!{S&G!{S~!{S4F!{S<D!{SGK!{SU!xD'F!xDAE!xDED!xD<G!x0/G!xD6G!xDGI!xDB!tG6H!t3/H!tG6H!tGGJ!tG>!ycJM!yc&K!yc~!yc4J!yc<H!ycG!'LyU!wF3J!w2/K!wF6K!wFGM!wF@!sq'L!t,6L!t,GN!t,<!xKJQ!xK&O!xK~!xK4N!xK<L!xKG!'LTU!vp$N!w+6O!w+GQ!w+>!so'P!soGR!so:!wsJU!ws&S!ws~!ws4R!ws<P!wsGW!wsZR!vnGU!vn:g01>E!#\yG!#9%++01T!#9-0S!#9-DRfcOG!#\'$?RS6h!#:/%TQ2iQ6WQ22g01@US6ip,1tO1g01AhS6jQ1C!t9$O2S6kO!$'9$!sb,1|Q2i!'0?$6l!sm%Q!sh'Q!sc'DLO2S6m!sc6!#Lc$!#jZ1!#iz&2T!'&Y-!#jd$nO2S6o!t7$4Q1N!t1&+01SO2!t-E!+#0'nO1S6pO1S6q!t&,rO2S6s!sU$3O1Q20Q21O1!t4,,2DPO2S6t!u?J!'+i-S6uO2S6vQ2<Q22Q2G!sz+B!vx$wO!$mb2!u372Q6p!sz/xO2S6yQ24!xl$O5!siC2Q!uf,O2S6z!sa&M!sa42YQ28!yV$!s|G!t&&UO!wt/2S6{!sk%S!sk$!sh/Q2!$Lw&|Q24!z\$!&5v4!#G6%!w,'U!zg+!yx-!zP3UQ!zE6m!sK5!yY7T!yY4UQ!x~:t!sO5!xI/!x<3UQ!wl<UQ!wL<U!wL=UQ!vz9UQ!vo+S!vo5!#7aIZ!#7a%X!#7a~!#7a2W!#7a;U!#7aF\!#H`T!x&'W!ynGX!ynGX!yn9W!yn4X!ynKX!ynAX!yn=X!yn=X!yn=X!yn:X!yn,V!yn7!u%-Y!vHGY!vH9X!vH4Y!vHKY!vHAY!vH=Y!vH=Y!vH=Y!vH:Y!vH,W!vH3!}6J^!}6&\!}6~!}64[!}6<Y!}6G`!}6][!yGG\!yG9[!yG4\!yGK\!yGA\!yG=\!yG=\!yG=\!yG:\!yG,Z!yG5!u#-]!uy9\!uy4]!uyK]!uyA]!uy=]!uy=]!uy=]!uy:]!uy,[!uy1!|@Jb!|@&`!|@~!|@4_!|@<]!|@Gd!|@]_!xx9^!xx4`!xxK`!xxA`!xx=`!xx=`!xx=`!xx:`!xx,^!xx3!t}-a!uNKa!uNAa!uN=a!uN=a!uN=a!uN:a!uN,_!uN/!{FJf!{F&d!{F~!{F4c!{F<a!{FGh!{F]c!xMKd!xMAd!xM=d!xM=d!xM=d!xM:d!xM,b!xM1!t{-e!t{Ae!t{=e!t{=e!t{=e!t{:e!t{,c!t{,!zHJj!zH&h!zH~!zH4g!zH<e!zHGl!zH]g!wzAh!wz=h!wz=h!wz=h!wz:h!wz,f!wz/!sa-i!tZ=i!tZ=i!tZ=i!tZ:i!tZ,g!tZ'!yTJn!yT&l!yT~!yT4k!yT<i!yTF20!#aKT!vH'k!wY=l!wY=l!wY=l!wY:l!wY,!+4$4p+01m!t==m!t==m!t=:m!t=,k!t=%!xnI22!xn%20!xn~!xn4o!xn<m!xnG4!xn]o!w<<20!w<<20!w<920!w<,n!w<'!s]-1!sx=1!sx:1!sx,oO5!x4L6!x4&4!x4~!x4323!x4;21!x4G8!x4\23!vw=4!vw:4!vw+22O5!wo25!s[:5!s[,3O5!wRJ:!wR&8!wR~!wR47!wR<5!wRG<!wR]7!vZ:8!vZ,6O5g01C:!#paS29!#pa/!t4$!#pa@27p+01IO!%/P/29Q2JQ28Q2i!tp/9!#il%2GO2S6}Q28g01DFS6~Q1Cp,1t!t{+i2V1tn0112V0003!$kJ$S70!y_4:!t78:Q!t+$Q70!y[L?!y[&=!y[~!y[4<!y[<:!y[GA!y[]<!vV8=!vV-!wV$6~Q6~g01E`S71f0!$8{$2m!#qH0!#oY'S72Q2hf0!$_W$!sO%|!s8&g01G8S73Q6WQ6i!sJ%O2!#pP0!+lF,!+4@+!t',4!s|,!#M-%!so'Q2m!s2&Q1N!uu'Q1C!sU&2af0O2S75Q4Af0Q6if2!tM'!$cq&!#x2+f1O3S76!'~r$76!#rB5!s%/3lO1S77!t{58O1S79O2O2S7:!wh%i2W1i!wm$W!x8$CQ1J!#yP,7;!th'3!$o0Jp+02C!$5_&f3!}r1!$=BD2A!$o7$!+^a+f4p+02EO4Q1Hf5!sg%+02DO3Q!+xg,f6p+02H!t-'MCO6!sk07p+02GO4!yo,HQ!+_<-Q2If8!wH$!z:-I!+GI'f9!+GG$!s@'JQ!+[P'!+[0'Q2hf:!x3%O5!$Rs1p+02K!vG'!v<+;!v<1J!v<EIO<O8!$Jy$p+02!$1k$!su'<!su1K!suEJO<O4!$C8,f=!si1L!siEKO<O1!#NX'2N!v'->!{n$!#gi&f>!#qw&!sS+OQ1|!sV-?!$jc&!s[-?!#hD'!wA'P!s[/If@!~8%}O2!#9_%N!wn/Q!sP-A!t,%!x`,h!s9%!sV/R!t'1B!sY%G!s^%6~Q1CfB!xC+!#8[2O5!|R%g01GUS7<g01HXS7=fCO2!sc&C!sc=3i2X3Csd!}D$Xi2Y4Cdyn!s4$Yi2Z3Cmc!s3$Zi2[3CDL!s3$[i2\3CFC!s3$\i2]3HT!s@%]i2^3Ha!+rc$^i2_3Hs!sg%_i2`3C48!s3$`i2a3C3!%6~$ai2b3C16!s3$bi2c5HLOCm!s5$ci2d3HDR!s3$di2e3HPQ!s3$ei2f4HLO!tS%fi2g2HB!s2$gi2h3L!tl&hi2i3R!s3&ii2j3Ht!+'8$jf0Q71g01IcS7>!#7w'72Q2hQ7>!#7a2!s9$Q!#7]&!sG&O2Q!#737!sf'2m!s3'!#754!#7'+!ss-:!#:a,!#5r&7;!sJ+!#5fOB!|n'Q7>!|o1!$M#D2@!#5g2Q7>p+02DO4Q1H!sx%!#5i$C!#5i0!sN&G!#5j:!sF&F!#5k-G!#5k2!v0&S7?!|5/H!#5o'!sF%!#620!#5p6!sn+@!#5t9J!#5t2!vJ4I!vJEH!#5u0K!#5u-!sv4!#6mI!#5v-!sj4!#6bI!#5w,MQ7@!#55'!zO%!#5k0NQ1|Q7@!#5^0!sO&!#5_/O!sO$?!#5R-M!wP/PQ7?Q28Q7@!#5h2!s?$!#5'%1YO5Q4y!{q$Y!#Bw%X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!+Ai$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!~[%!~Y%K=S7A!~Y3A!~Y5A!~Y0A!~YAA!~Y/A!~YCA!~YFA!~Y^A!~YgAp!~Y-A!~Y=!sN$!~Y>!sF$!~YC!v0$S7B!~Y;A!~YJ!sn&C!~YMA!~YrA!~YfA!~YfC!~0-A!~Y:C!~Y3A!~Y:B!~Y?B!~Y$C!~Y5B!~Y,Z!~Y,Z!~Y~!~YBLWS7D!~Y3D!~Y5D!~Y0D!~YAD!~Y/D!~YCD!~YFD!~Y^D!~YgDp!~Y-D!~Y=!sN$!~Y>!sF$!~YC!v0$S7E!~Y;D!~YJ!sn&F!~YMD!~YrD!~YfD!~YfF!~0-D!~Y:F!~Y3D!~Y:E!~Y?E!~Y$F!~Y5E!~Y,[!~Y,[!~Y~!~Y<!#Lm%103010101p,3RFCp,3LFCp+01Op+02:p+028p+026p+01hp+01dp+01Xp+01SftfpflfWfSf6f2f1OBi2k2t!%LG$k!}t'<Q7=p,1tO2S7GQ70O3g01N1S7H!sE$0!uz$!vF'@!#\\$f0O5i2l1z!u%$lf1Q7Gf0O6!sO,?!#],&GO5g01NOQ7=!sj'g01OZS7Ip!$_=%tO!&PQ/2@Q7G!#bG$Pk!tk-!,-y-!sM%1|Q7G!$Mg$7K!sX%Qn!sX-L!sX:2GO2S7MQ24g01S1S7Np!+x12!sU/3VO2S7OQ24!+x[/!s|4_O2S7P!s|%TOS7Q!sR'!#6X+!t+-A!u\%Q!uN4AQ!uC$Q!u54AQ!u&$Q!t}:AQ!tr=AQ!tg$Q!tb3!#e@IF!#e@%D!#e@~!#e@2C!#e@;A!#e@FH!#e@\C!wa;D!wa;D!waAD!wa>D!wa<!sg-E!tG;E!tGAE!tG>E!tG8!y$JJ!y$&H!y$~!y$4G!y$<E!y$GL!y$]G!wF;H!wFAH!wF>H!wF:!se-I!t+AI!t+>I!t+6!xJJN!xJ&L!xJ~!xJ4K!xJ<I!xJGP!xJ]K!w'AL!w'>L!w'8!sc-M!sc>M!sc4!wfJR!wf&P!wf~!wf4O!wf<M!wfGT!wf]O!vb>P!vb4!,,>'p,3HS8!#@t%4NQ2a!%Xq$ttQ!#M`,!s]&2S7RQ!#Md,!s=%!#Me'!sL'!#Mf:!sF'!#Mg$!sc&1NO2S7!%Xe$7TO2g01Um!sB'!td%M!t9,6WO2S7U!tu$g01WA!sP'!t9$3P!uu,2S7VQ2m!s7+!tV$MO1S7!si$X!t8$XW!t80!tc,|Q73Q2<!su-!u>'O2!tH$Y!tr+!%[]&74Q!,Rm,7Y!tK$I!tK-!#vX&!,Pu+S7ZO2S7[O2S7\!ud-!s\+}O2S7]!ud$S7^!vq%7\Q7^!{jJ]!{j&[!{j~!{j4Z!{j<X!{jG!,:~T!v0$g01[C!wZ31YQ7G!z/%7GQ1!w/$_O2S7`!w4,!#GB'a!w-&b!w-&`Q7b!w-J!$Va%2!$Va~!$Va22!$Va;2!$VaF2!$VaT!v0$g01\W!}+02aQ7JO2S7cQ4AQ7J!,>'%2!{B$dO2S7e!|{$]kS7f!#LO+bp,1SQ4kQ!#LQ$np!'I'$JQ4O!&090?!st,g!,$K+2Z!,$K'7dO!+u8+000S7h!,$K/2Z!,$K37i!,$K/!sh0!sF$jQ4I!y1,k!sN'GO2Q!,&Z&Q7a!tF3lQ4I!}u3m!u#'!~{-n!sk-]!sk3o!sk$!#5H0p!sk'!#71'!s7&6W!s1+7U!sp3qp-0Q!&3kA]!&3kk!&HY$2aO2S7rQ!+}6-S7sg01_;S7t!sf7f3O6S7uO7S7vQ!,#d&7sO8!&2T@i2m4__p!%{A$mS7w!ud&1PQ75f!w-$x!v9%!s3%y!xP-!+{L$mS7zf0Q2m!#\Z&4kO2S7!%ld$S7!s:$!$B0$3!&2i:i2n!+ry%2!s7$ni2o!s7&!sZ%oi2p!s7&!u:%pi2q!s7&!uE%qi2r!s7&6!s7$r!{l67gQ7hQ7iQ7jQ7kQ7lQ7mQ7oQ4PQ4QQ4RQ4SQ7pQ!xau7u!xdBmQ4ng01__S7}!xu-<O2S7~Q10Q2pO1O3S8!'3{&S81O7S82!xY+!t-EQ!t%%7~Q1<O3S8!,+_&!y9C!y1%!y-+f1Q2mQ4!%qe$S84O2S85Q2mQ50!,4-2!y7&f0Q4!$0@$+020!xu=!xj%!x_%!xT%!xI%!x>%i2s!xO&!,&'$si2t!s7&!,&'$tO:Q1!%s?&7{g01`BS86Q7=!~I%yQ2mg01aGS87!s;$p,1S!~W%4k!}%%88O2!sQ'!si%bLS89!si0Q1|Q!s9&Q1KQ3:O1S8:O2S8;!sw&!sl%O2Q!#7P-c!%v:$!#7O%op+01j!zaN!zUx!yJAq!#4,08<Q7uO7S8=!z2I!#4m%oQ!&Aq%wO3S8>!z2Y!w=$gf0O2S8?f1O2S8@!#7W%!,16$!,0v$S8A!,4}$8B!zF:2!#>m&3HspO3S8C!zKY!#3c~!#3csgQ4nQ!#3@,DO7S8E!#3@IeQ1CQ8>Q4qO3S8F!sq$!#3@^f0!#3?%GO2S8H!|_'B!,<,$8I!#3J<2n!x&2J!x&Y!s+$s!s+$!#39/1|!&$m%2S8KQ!#3?1Q!#3:%!,63+g!#39%L!#39,8KQ!#3428;!sY%!sN%!#Tb%!#Ds$Ep+02fQ3dO2g01cTS8MQ2iO1S8N!#Fy%!sN1uO2Q8MQ6yO1S8O!sI8{!sI%!%8O,!-<L-1!#9=$!$Dv+8PO2O1S8Q!ss7!,Mr%<!,Jk$8R!t%&cO1S8S!sW=!tC%!,z4%8T!sd&U!sd$!#u[$1O3!s`<SO1S8!,SC%8W!s['HLO1!&%w&!#\JKi!#Jn%g!#Jn~!#Jn2f!#Jn;d!#JnFk!#JnPp!#QM$!vj-h!ye$Q!yX7i!yX&O!sA8!yP$!xv6iQ!xh%S!sA8!xE?iQ!x/=!so1j!th=j!th=j!th=j!thAj!th:!yoJm!yo&k!yo~!yo4j!yo<h!yoGo!#^ST!vO-l!wg=m!wg=m!wg=m!wgAm!wg<!sm1n!tK=n!tK=n!tKAn!tK8!y2I31!y2&o!y2~!y24n!y2<l!y2F33!y2_30!wJ<31!wJ<31!wJ@31!wJ:!sk12!t-=2!t-A2!t-6!xPJ5!xP%33!xP~!xP332!xP;30!xPG7!xP`4!w,=5!w,A5!w,8!si16!siA6!si4!wnJ9!wn&7!wn~!wn46!wn<4!wnG;!wn`8!vhA9!vh4!,zM$Q!,yt$!,vV%!vzH>!vz&<!vz~!vz4;!vz<9!vzG@!vzT!,y`2!v9HB!v9&@!v9~!v94?!v9<=!v9GD!v9U!,|T1!v9H!$1Q%3!$1Q~!$1Q23!$1Q;3!$1QF3!$1QT!-#H2!v9H!$-b%3!$-b~!$-b23!$-b;3!$-bF3!$-bT!v0$g01dXS8Xg01e9S8Yg01fAS8Z!#^f$3Ig01gGS8[p+03Kg01hK!$e^$hhS8\!$wp$SQ!s0$Q2i!s/&1c!s8'!#zG&!s5&a!s/%!v3$!s1+MC!sE2!s/H!$G6$6oO2S8]!s:1sO2S8^!sW'j!s`37J!s8'I!tl8Q2aQ4TQ1CO1O3!s$IS8_g01iHS8`O3S8ag01jOS8b!xz2+03H!xu,O6g01k]S8cO4S8dO3S8eg01laS8fg01miS8g!-^K7!s%^8O1S8hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO1S8pO1S8qO1S8rO1S8sO1S8tO1S8uO1S8vO1S8wO1S8xO1S8yO1S8zO1S8{O1S8|O1S8}O1S8~O1S90O1S91O1S92O1S93Q2!$C-%o1S94Q8gQ!sI%5Q!ujS!sw%6O1S97O1S98O1S99O1S9:O1S9;O1S9<O1S9=O1S9>O1S9?O1S9@O1S9AO1S9BO1S9CO1S9!$Mi$9EO4S9FQ8\Q8Yg0209g021AS9GQ93Q1}Q1dO3S9HQ9GQ9E!s7$K!-3<$9IO3S9JO2S9K!se%Q8fQ93Q2NQ28Q95O4S9LQ4TQ8YO1O3S9MO3S9Ng022GS9O!}&'!-N1'Q2J!#Lq$!$Gy$2J!{L$I!s2%f0O!+gi$l!#i/R!sl$!#cy44[!#cy+!#bcD4gQ4pO3S9Pg023QS9QQ9P!'%B'!#bfC!,rO&!uD%1|f0f!wC$RQ9RO3!#bJ,8f0!}`+!#l@$S9S!#bI$i2u!#n1$3!$K`$ui2v!s7&!'$v$vi2w!s7&!#ty$wi2x!s7&!#o^$xi2y!s7&!tx%yi2z!s7&!u'%zi2{!s7&!#ty${i2|!s7&!#oa$|Q4M!ws$eQ2<Q73Q1}g0248S9T!}$%9UO2S9VO2S9WO2g024XS9XQ2JQ9Wg025;S9YQ1!$#_&2!yW$ZQ4A!sH%O2S9[!#Hw$!s<+!t9-!#}%$9\O2S9]O2S9^!t1$5fS9_Q9ZQ9[!s+$^g026OS9`!s4$ZQ4yp-0Q9Z!$1r$275S9a!y-'AQ1C!&|m%U!s4%Q1Cg027ZS9bQ4A!&uP$O1i2}1y!sM$}!sS%S9c!zt%!$R`%2JO2Q9WQ9]g0288S9d!xd'!s%-2e!t=/!s19!sJ$!tj$y!tY%8^S9e!tg+9AS9fQ2e!tg&4O2i2~1m!sc$~i301npB0130Q2<Q2<!tk'<O2Q9VQ9\Q!tf873!tfE!sJ$!tf+Q!ta'Q9fQ73!t\,!tW%!tR&!wy$!$Uy&!x&$gQ9U!yK%9eS9hg02:JS9i!tY,9TQ9T!tQ:9i!tK'T!%/F$!wQ'jQ28Q1}Q9gO<S9kOBOBS9lO<O6!#p=N?Q2<Q!yt%m!$-$+9\!$-$'9!$'s29n!$-$/9\!$-$39o!$-$/!sh0!sF$p!#qQ'!#nl&!s%'8\Q4Ug02:iS9qg02;US9r!xs%<>S9sQ1CQ25O2S9tQ!s?$Q!s:&3O2S9u!s4'1O2S9vO3S9w!{e$<gS9xO2S9y!t0%Q9q!se14O2S9z!s:12O2S9{Q!sn%|O3Q9xO2!#6T&O3S9}O3S9~!#6^+WQ1CQ4Yf!s1+!s+/XQ1Cf4O2S:0f4Q!-1T+:1f3!s5,!sA/O4S:2!$-t|1YO2S:!-,+$!-03$LO2!#td&:4Q!$-w96O6O7S:5!#u#+!tgs7!vD$6!tg$p!t_+!'=XB!-1R$!sg%ZO2S:!'{I&O7S:9!t|Z7sQ81O7S::!ue~2O2S:;!wN-!uv$!'>I&S:=!wQ;7O6S:>O7S:?!tm+!tVW!#~z$!#=t'S:@!sVA9Pg02=SS:A!#z;,7O8!s$%!#>[Fi314__x3pB0131i324__x4!s4$!#56$mi334__p!s4$33!#305!#<>$1Yf3O2!|f%B!s:&74f!vq$CQ2mf2!x|$O2S:D!#<q'!sE%E!#y|$f2Q4kO2!&zm&:F!sl'2f5O2S:Gf8O2S:H!#=W+1|f4!sB%I!#5|$:!#|5$!#5~0!s+2!#@}'pB1131!s+$!%2Z$m!s2$3f0Q7TQ7_Q7G!$;P+!#AO-fdfip+02W!$Kr$O:!#A[$!#AP$!#AE$!#A:$!#A/$!#@|$!#@q$!#@f$!#@[$i34!#@l%8pB2134i35!s7&!sr$35O4O3O6O8Q1hQ4V!&ne$:JQ:JQ1!#b&$?Q:JO1S:Kg02>:S:L!#FW%J!#{S$g02?:S:MQ!#Pd$LQ8aQ!#MB6I!#MB-Q8cO4S:NQ93O2S:OQ2GO2O1Q28O4g02@>S:PQ:Jf0O2S:Q!#_R%Cg02@`S:Rf0O1Q:MQ:NQ9EO2O3O2i362bs!yU$6O2eQ!#RQ+Q8dQ9FO4eQ8XQ8YQ8eQ9KQ9M!$,<a!zb7C!#9e88jO2S:S!s:'t!#9h&!%lH$O2S:TO3S:U!#9j%S:V!sn&!s/k!t^3hO2!#;B07O2S:WQ:UO3!#;?&!s`9iO2S:X!sc1!|?$Y!s:'z!#<0$:Z!sq+S:[!st3:SQ:Z!sE+\!sE4!t0':Y!tb/S:]!uP'!sY'!s86[!s8,!#=S'!s$ES:^!#=pN5O2f5!#=m-_!#=a-!#=y-O4S:`!#=mB!-DwW!#Nv$pQ4lO3S:a!$7w+4g!$2o$:b!'QCG!$41$!#<j,cO7S:d!#;IZ!uAV!$4h$!#@6%K!%Ov,!/;T12Q3Z!%N,2O1O1S:eO2S:f!ue+b!#=4Z1!-KW91!/=:0!-[T&!t[9gO2S:hQ4nQ!$<A'!$=dF7r!wH+i!'Uh$!vi\:3!v%`!yp$:3!v2&8:O2O3S:j!uH1!ts%O7S:k!yA~!yA3!{N%!xYa!wb%!{W+!v'Bl!wb2l!wb\!u2&!wb`!wL%!u2,!t]%O7S:m!wLZ:4Q!#E+$n!#Fsv!#IO%!#Fh$!/52%2S:!,'rH:o!vO$!#IQ-p!tsw!$G4%!#5X+q!#HR:8O6S:!sI$s!w5[!#IV;9O6S:tO7S:uQ!-V`_!'y0'wO3S:vQ!'yD'!#9%':oO3S:!+tO%:x!{oI!~t%w!~t&9IO2S:y!-Vf%!tA'!sw%z!ww+!#JD&!#JJL!#JB$!#J:$i374__x5!s4$!$F/&B0133i384__p!#Jp$8!#Bm;!$Cl$50!-M^%gO2S:{O2Q2m!#c#$O2S:|Q1!$E;&8IQ:e!$DK':gQ8BO!$DK&!sI,1Y!$P|-1YQ8:O2S:}!sT/O2S:~!t#,1|f3!$Yq$;0!t11f3O!$QJ&!s:&;0!t0/:}!sH-O2S;!%e]'Yf7O2f8O2S;2!#Ly+6!uT%6!#Lv&;3!#Lv+6O2f;O2S;4!#Lc+9O2f=O2S;5!uI-`f7!$Nq$;6!-d1$1|Q1|f8f9O2S;7!#]~$;8!$H:%|Q;7!x}$!s1$6!sD&9!#M8A!#MJM37!#MP-!s+$8!#MV%|!#MY>!#vr$<f`fa!#Md2?!#Md,!#Mp$;!s+$<!s+$=!s+$>i39!#MA$62pB2139i3!-[9%63!s7$:i3!-[9%6!{6$3;i3!-[9%6!{A$3<i3!-[9&6!s7$=!w,,:MQ8d!#Lo$;:!w-+!s<&EO2S;;!vj$!w,,;!w,,!+S:$O2!#LZ5K!#LZ0!#n`'Q!#nQ-!/7j&p!$[@%j!#nS$!$K`$!#l6%p,1S!#nU`!$SM>!#EiA9Q!$X,+!'p&D!t~$f0!t|%!'oH&1S!'oG/!#S<MQ!-mF%9WO2Q9X!s2&Q!#lF$4KQ4A!sE+S;<!#l<$!s=-]O2S;=O2Q9_Q4KQ;<!s+$=Q9`!sL$K!#ku%4KO2O3Q!#kp<9c!wi'!#g;$!#p?$!#kI$Q!#f{S9mQ9nQ9oQ!#eg&!whC!#:v8!#^[,!#_,<!xLC!#\:2!xPFPQ75Q8!$|d%7yQ4Af1!#Z#2!xg+!~J$O2!xlYpB21!#sF$!#Xl0!#Xd-:KQ!#XW2Q:OQ2N!#Wm'Q!#W^+Q!#WY05!#WY$!#WS;LO4eg02A]!}y%O2O6O6O6g02B>S;>!sR/!#z5$9FQ9NO3O4S;?eQ;?g02CE!sc$!t#'JQ:NO3!sU'L!s/'K!sg,!#ze'O3O3S;@f0O4Q!t;+JQ:NQ;@O4S;AeQ;AQ3!$:]0MQ3dO2S;B!$R;63!+E\$S;CQ8OO3S;D!sG6{O2S;EQ8QO3S;F!sG58RO2S;GQ8SO3S;H!sG6UO2S;I!$<P-S;J!sN6!}k$K!$<Y-S;LQ4EO2S;MO2S;NO2S;OO2S;PO2fTQ33Q;DQ;PfP!s1$FQ;OfL!s1$HQ;NfH!s1$JQ;MfD!s1$LQ4EfCQ1q!'oC0!tW';BQ8MQ!#^o'M!#^o:J!#^o4;QQ8gQ91O1S;RO!%x~%!s~+C!s~&;QQ94Q95g02DSS;SQ6xO1O2S;T!sY4E!sY2Q;SQ8P!sT%U!sT4G!sT-3!sD4I!sD,8gQ99O1S;V!sL4K!sL18O1S;W!sL&4EO!$4R,S;XeQ;Xeg02E[Q;Q!vK&\g02FcS;Y!#aG$GCS;ZO2S;[g02HKS;\Q1CQ;ZQ3cQ;RO4Q8\Q;[Q!s=,tQ;T!s=6zQ;U!s=52<Q93!s=58TQ;V!s=6VQ;WO4Q4TQ;[!#\f0S;]O3S;^eQ;^!|K$!#9#-!&#N@!s%~!s%:78!#X,<!#X3%;_!sIC!s$AS;`O1S;aO2S;!%,e%!$%i+iO2S;cQ4AQ2iQ!sJ%dO2S;e!sM01cO2S;fQ4AQ1c!sM&gO2S;h!st1!%5F+;i!sz$!%5F-!ui%1Q11!/6>%!tk%jO1S;kO2S;lO2S;m!sx1!t9$n!#{x%!sl%;j!s_%oO2S;pO2S;q!sZ/!#3q$2S;r!xb$2HLQ!sQ%sO2S;t!sQ2MCO2S;u!sQ%MC!sQ&vO2S;wQ1PQ!t&%!s+/1PQ!t_+79O2S;xO2S;y!s?$y!u408]O2S;zQ4AQ8]!u4'!/9&$;{O2S;|O2S;}!sZ1^O2S;~!sZ$^Q!sM$<0O2S<1!v71jO2S<!$#1$j!sM&3O2S<4!tr3!wt$<5O2S<!%Tb$PQ!%0''1KQ;_O1S<7O2S<8O2S<9!sJ'!sf%!%9&6!x2%4i!y{0<:O2S<;O2S<<!tQ4!tm$=O2S<>Q1PQ<>!#8R$<?O2S<@O2S<AO2S<BO2S<CO2S<DO2S<!sI$FO2S<GO2S<HO2S<IO2S<JO2S<KO2S<LO2S<MO2S<NO2S<OO2S<PO2Q33Q4KQ;b!#GpS7wQ7zf0Q!%'6'2X!$}?/!#FXO!$zt~!$zt,!%%4KgQ:A!#VR%!y+%Q!#DF&!$toN85!#D?$;aO!%$sB!vZ\O4Q33Q;eQ<!#>G$cQ;d!vnV!#WT8!#oi2TQ!$,[6<R!#ndB:1!#nH/4!sC'!s8%f4!#o#%!}M$S!#@%$S<T!#IkC5!#aS~Q1CQ2o!$,e+<U!#bq$<V!tDx;!#`|0<WQ:!s-$X!$+e\:tO7S<Y!sgC!t1-:@!#^V\!#^H-!#^@$i3>4__p!$&2$>!y{<!$%k-!xp$Zf6O2S<[!s='2f3!#\C%<\!#7~'!sQ%]f:O2S<^Q1PQ:G!s3%_!#<y&|f5!sp%`!#[;E!$%SC!#[%$!s+$>f0Q7|Q7TQ7[!#[2&!#8M&!#[;&p,1Sfefjfq!~=$!#[%%=!~CY!~/_!#~OE!$9~%g02Hk!s-%ITQ1C!%@4$9zO3!~U$!~W6a!~WD_!$8h/5!~W25Q:0!~M'b!~MD!#lzZ<U!|Z&c!#j=Zt!$5rX!#iP%g02J=!s1$h!vt'S<dQ:<!vr$4nQ:!/7&'!$7%\!%RF'S<e!sz$!$6{&!#lH::O6!#q\%<f!v6C!$92[<W!tM;;O6O7S<g!#=#H9PQ:AQ!#<t,!#4T^!#k|0!#4Z$!#4R$i3?4__p!#lJ$?!|TB!#ii'4O!$6f$<h!#4w+4O2f7O2S<iQ1Pf9!sS'|f3!%Yn$f4O!%Yg8!s`$:!#P{%<jQ1PQ<]Q!#kI$!$8-%<k!#5E%=O2S<lQ4AQ<`!#?K0!#iEg!#5B$!s+$?!#iQ%SQ7R!#5K5!%Yx'!#5T@?!#5TX!#@q%hQ<O!s/$fQ;g!#Da~!#Da0!%?cO55!#DVW!%?A&8A!#DW6Q!%>r/!#G~~!#G~[!%=rI55!}}2!vCOHQ4AQ8A!#Gt9Q!%=3/!ytUmQ<N!s/$iQ;l!%GM~!%GMd!+v:$PO2Q4!%GU,Q7uO7!wM+!%T6D!v{0!#41$3Pf0!/PJ$Q!%S}6f0Q7X!#WP'fo!#OU~!#OUg!#GA:!%F=G!$LH%W!#Ix'!v|-!#PKLk!se,!%F9X!tO$2!#PV%k!#PV97V!w]f!{o&qQ<M!s/$nQ;pg02J`Q1CQ2mg02KN!s1+LCO3Q2aO4S<mQ4yg02Lhg02MNO2S<nO4S<o!sk$tQ<!#hd$rQ;s!|e~!|ee7~!|]s2<!|]C2m!#_]$!#[z%!/l2$<pO!0^o&3Hhl!|t~!|t~!|tQ<p!|ta!#TU-q!|wZ!tR$!|w'oO2S<r!wz:Q2<!#di%!wmf!}+&wQ<K!s/$uQ;v!#_r[;vp,2MCp,3Hmc!yO~!yO~!yO$<q!xu-!x@W4Af0!y,%2Q!x6:;u!vJf!#62+JQ!#5H%qQ<I!s2-H!s2'yQ<G!#6V&xQ<mQ!#5}$s!sC'FQ!s2&}Q<E!s/$zQ;|!$U#a!w_Y!#dUJ!%_W-!s+%83Q<eO3S<t!$w%,!#RT$nO2O3O3S<u!#dyY!#Zt%!&JC%f1!sy%2S<v!#e4CZO3S<w!xQYp!$&W,!wT~!wT=!%pl,!wT@<u!#5h,{O2S<x!w0W7xQ4AQ<v!sj$!#?T8|!vv0y!vve!|U%<1Q<!$$;$~Q<0!{`~!{`q!{R6r!{R'z!{Rl!#UQ%!wZ8Q!{B~!{B~!{BOzQ:AQ!{7`{!{7:Q!{#n4Q<C!s/$2Q<3!vob!#\i>!#eO,!#dff!#dGD!#aYf!#`zJ!|j29PO3S<|!#a0~13>p!#a$F<hQ<iQ<jQ<kQ<l!}[0<`O2S<}!#_i~!#_iVgflfsp+02Z!#_i`p!#3/l!v|9!#y:,!#xGf!#wKD!#vWD!#v8O!#4l@|!#4l1!#vbl!z|&!vu;:BQ<[Q<\Q<^Q<_Q4AQ<}!#5^0!zeT!#uf^!zM4=!zMe!#6y%6Q<B!#H,%<5!#H,&!s@$9Q<AQ33Q7cQ<8!#Mq[7eQ7Jfc!#T<~!#T<~!#T<E:A!&0~,0Q1:O1!06a'!#TDV!$5A$~!#^=[4Af0Q7d!#TD+<7!#Eg:c!wb`!y>&<Q<@!y>$nQ<;!#]A~!#]Ac!$,y%!#]Am74!#fxC[!~2+fj!#]&~!#]&~!#]&H!$kb,!{\V:!#fpcZ!{Y-:!{Y;Y!wUf!{_&>Q<?!#69&=!#W@'=0!sC&4EQ=0!$O_1!s$?Q!$At,g02N4S=1!$O}%N!$O}:K!$O}4=2Q90O2S=3!%3h$=3Q;aO2!$G}1=1Q=2Q91O2S=4!sO&4!sO>2O2S=5!sO&5!sO>6O2S=!'Ld%=6!#l7$!sO87O2S=7!sO&7!#\c&!sO68O2S=8!sO&8!sO>9O2S=9!sO&9!sO>:O2S=:!sO&:!sO>;O2S=;!sO&;!sO><O2S=<!sO&<!sO>=O2S==!sO&=Q!'O@$!sO7>O2S=>!sO&>!sO>?O2S=?!sO&?Q;{!sO;@O2S=@!sO&@!sO>AO2S=A!sO&A!sO>BO2S=B!sO&B!y'>CO2S=C!sO&!#;$$!sO9DO2S=D!sO&D!~s%!sO720Q9DO1S=EO2S=F!sW&F!tz=20Q=EO1S=GO2S=H!sW&H!sW'!$Vk0!s$?S=IeQ=Ieg02O8Q=2Q8\Q;YQ9iQ1!u\$JQ;\!s4%Q90Q;aO4S=KQ8\Q!s@01!s@&L!s@42!s@&M!s@4!|[$4S=N!s@4!|L$4S=O!s@48!s@&P!s@49!s@&Q!s@4:!s@&R!s@4;!s@&S!s@4<!s@&T!s@4!{J$4S=U!s@4>!s@&V!s@4!{+$4S=W!s@4@!s@&X!s@4A!s@&Y!s@4B!vp&Z!s@4!zH$4S=[!s@4!z9$4S=\!s@3=E!t6&]!s@4G!s@&^Q4TQ=JO1S=_O3!s$IS=`O2S=aeQ=aQ3!%V8$!{#'!#8F6!%mI,Q21f0O8S=b!{;&b!#33%S=!'PI$!/u,$!swO!%?2$!s|%!0]K%=d!s|+e!s|%S=f!t#T2!sz%g!sz&g!'8/%S=h!sz'i!szT3!sz%j!sz&jQ1KQ77O1S=k!t&%l!t&'m!t&T4!t&%n!t&&n!uz+o!sz'p!szT5!sz%!0d&%=q!#5d%S=r!sz's!szT6!sz%t!sz&t!tv+u!sz'v!$Wv$=wO2S=xO2S=yO2S=zO2S={O2!$ET$PAS=|!t5$f0O2Q=c!'2n$UQ33Q=fQ={!{N$|!tR$!sH%e!sH/iQ=z!so%QY!tq$!sJ%h!sJ/mQ=!%`5%R`!u8$!sJ%l!sJ/pQ=x!t8+B!tZ&o!sH/sQ=w!sl%T8!'eI$g02T_!#C^%0O3Q<7!#QhS!#GT2!$GS%!#GY+!#_cA:AQ!#Nt'!#F?:Q!$\]$<7O2f0!#ESY3Q=r!v'/vQ4E!vM%g02V=!u{+2Q=u!sN'!#E\2!yx2g02WPS=}!#EE%P!#EE:!z3-!#EE'~!#4/$3S>0!z=%>0!z=&!#4+8=}Q=~!#3j,3S>1!s_&1!s_G2!sZ%2!sZ&2!#3J%!sZ@3!sZ%!#G8%>3Q!~z%!sZ@4!sZ%!#GC%>4!tjG5!sZ%!#GN%>5!~:&!sZ@6!sZ%!#GY%>6!t61!#@#2S>7eQ>7eg02XU!wu&O!wu;L!wu4!#:S22!w9$!s=5!+=~%!sB8!w8$!s=5!vs$!s=54!sk9!v9$!s=5!ut$4Q!#<#32S>8eQ>8Q33g02Y^S>9!$z'%NQ=~Q;\g02ZfS>:Q2@Q9HQ2CO4S>;O4S><Q1PQ!sU3Q!sP&J!sP&=O4S>>!sP?!%x0&2GO3S>?Q4zO4S>@O4S>A!t0A!sP%BO4S>C!#7+$>DO2S>E!$g+$!x{%1~O2S>FQ!%63%c!%1y$2fO2!#UR~!#UR/!$H@P!%=-'S>G!$HCX1|Q8!,ye%>HO2S>I!#sk5!$HQ&S>J!#6#RS>K!#{R~!#{R<!$HcI!%B'$!&_IX!&_5+A!y@,!v]7!$HkYp!#gO0!#4b'!%9J$=~!%9`$>L!x,&MO2S>N!ta&>L!ta,O2eg02[lS>O!s\$HO2eQ2@p-0g02]1S>P!|6&>;O3g02]NS>Q!|W-g02^RS>R!sL-S>SO4Q!sv%>SO2n!,q`&20101eQ><eQ33Q>>Q>E!|n,6|O2S>T!tq&2J!%;C$2fO2S>U!|qV!#mM8!$`o2u!$k~6!ya+!%qXD!$k0[:7Q:>!#_m-!#`}Ps!$`G$>!#rlC!%J|-!#z:Ee!v4$P!%IP$>!07m&S>X!#r7rS>Y!#r:>1PQ:Cf6!#V$$:Ef8O2Q!$i6,Q:!0^A%>ZO2S>[!#rMjS>\!%EA+[!%kw?gfl!#rN-<!}}YS>]!#yld!v[09}!z}p!%v\D!$%VD!%tp,!#h<@!z<'!%Pw&!#6y'S>^!z?h!z&8:DQ:FQ:!#7W&:I!#4%-_!yq_f!%rUCifnp+02\!%rU&S>`!y_Yp!#8^CEO2S>!0-9%>b!%K,'>a!ue,O2S>ce!#7a%9J!#8Y'Q!#8T+=O3Q!#8O/Q!#8J+=O3S>d!#8J+d!#8J5>!#8J$AQ>DQ!%5o$!#B2$2H!tP&!u1&!#CO$2S>eQ!1,i%2^oS>f!tH+8MQ1~O1S>g!%B^$4zO3S>h!#BmO!|^4Q!#qJn8<Q8D!#81,!sM:>G!{|G!-U1'!v4%iO3S>j!#@,0!%H#J8?Q8G!w/%>I!#@4+!t#%k!%H39!&x<+!%H5e!xq$eQ>h!#UY~!#UY457Q4nQ>i!#UYB>e!#UQZg02_oS>l!zd+1~Q28Q!#Ff~!#Ffe!%`z%z!#>4%m!#Fte>H!'ji%!#Ft@S>n!w%Sp!y^-S>oQ9Yg02a>S>p!#Rs'2!%]B&!'N$%!#5I$qQ9a!#Q|%>pQ9T!$`=$aXS>r!s`+!sX'!&=7%!$y0'>s!&<>,!zs~!zs6!$zS$57!zsDq!#]F[4Q1=!#6u&~!-B8$f0O2S>tO2S>uQ4AQ>tQ1|Q1~Q9UO2S>vO2!&{8$Wf1g02b:S>w!sh3!vV$xO2S>y!sh$xQ>vO2S>zO2S>{Q1PQ!s?+!t%%!wm%|!#9}$}Q9_Q>yQ>z!sM4!&A@,}O1S>~O2S?0O2Q9bQ>yO1!%YY?!tV$x!xO&!tm$?1Q>vQ?0!&D781|!&D7D!sJ$!t>$!&D731|!&D78S?2!uB$~!z%'~O2Q9UQ>~Q9kOBS?3O<O6f0O4Q>}!z/T!t\&!z53[!$1%wzQ4!%v]LpQ:AQ>m!$,]4!tIW8>!tIT8F!#;tK!#Dy$S?4!xx'!{E%!1;J$}O2S?5f!#dF$f1Q1|Q?5!s=&6!#@U,8B!1G'$Af2Q8I!#<G2!#Dl$S?7f0!|C&;O2S?8!%iA$9!$-|Zi3@3Hx!~l$3@O2i3A2Hx!z6$A!zp%O8!$-M,!#Um-!'zg$!#Bf'!#B[&Q!#BV0>MO!~T$aS?9Q1`Q2!'O}$O1!#Be%O2O2e!#DT2?O4!#D|4@!#D|=@O3S?:!#D|'?:!#D|5A!#D|$CQ4E!#D|&TQ>U!#Dt-9IO2S?;!u?86|O1S?<Q24!#Do&?=!#Do`!#NO6~!#NO~!#NOb!#Ek:XQ>^O7!#N3~!#N3%1PQ>[Q>_!$HH?!#N$CQ!#MNfQ33Q?;Q?=!#Em~!#Em::y!#=xB?;!#=xZQ!#Eh,6|Q24Q!#Vu~!#Vu~!#Vu|>WQ<d!#Vu2?>!{hgS??!#VxG>Z!%@Q$?@!1av3!{vSS?A!{yi9YQ!#H$-4!#H$0!t}%B!#H$4Q!#G{5>sQ24Q6W!#A%%!sb%C!#Gv~!#Gv<<d!||DB!#Gvf6|Q>tO2S?D!#Gl+6|!vB$4O1S?EO2S?F!#Gt&2f1Q!#Go'6|!#Ev%G!#F}%?FO2S?HO2S?IQ1PQ!s?+!sz%!vn%!1vb$?KQ9_Q?GQ?H!sM3!#F6,6WO1S?LO2S?M!#Ge$?G!#GeH?1Q?FQ?M!#GZ_?2!u,$|!x~'|O2Q?EQ?LQ9h!ye&!#3b%!&d0>j!yk&?CO<OBS?N!#G_'?K!#mM[!uH3!&LM726O2Q9w!&Lq9:W!&K{+!#mq+!#ms,!&JK5!%O@$0!&JJ-!s202!%Oc+!s=-O4!%P&'<S!s?1!#Igv!&8k/g!&=C&9O2S?OO3!#VB$?P!#HhS!sw%?PQ<d!$YS7!#Kxm!&c],3I!$QK'!#qF^!t>A6Q4nQ?!1<WH?OQ!$So:!t`9!#raO!#t;:c!whH!#Nu+O!$n'sS?Q!}4<!#N8'1|f0f3O!/v-%?R!#N>0RQ6!0St$!#It'Yf5O2!#sL&!$Zk$5!&;8$5!$VK&1PQ<]f9!sI,2!&;?&!s7%!%^$$Q4Af6Q1|f5Q4k!t2%!#=4=!#=:A!$o56S?Sf!&:B1!$gN2Q?8p,1Sf9fjfop+02]!$gQe@!#W=$!#P#4>cQ1PQ!#MN9>bO1Q!#Ob$9I!#ObD9J!#Ob6B!#Ob=BO3S?T!#Ob+T!#Ob5Ce!$;;,g02cA!sr/!$Ns$!su$O2S?UQ>;Q8\Q?UQ>=!s/'@!s/'BQ4TQ?!&[B,S?VO4S?WeQ?Wg02dJp,2fxQ1Rg02eVS?XQ8}g02fnS?YQ8\Q1?Q;ZO1Q:PQ;ZQ9E!#8]$!s<25!#8W$!s<&!t;%S?ZQ;]Q=`Q?Vp+03QQ8_Q8`!$8;7N!$8;1Q1p!'9a%OQ1sg02h5Q;SQ1vO1S?[!ux$ZQ8g!#Bc$!s4%;!,wF7!s5+!2nl6?\!sd+93!s{-3!s=+8gQ24!s405!t?,W!s=-7!tV33O1!s^/8h!t9,5!sP'R!s/%g02i>Q;W!#ek,?]!sa-l!so0m!s40n!s40o!s40p!s40q!s4+!t'+!tX+8gQ8t!u8,R!s=-v!u-,!&/}&6uO1!xt%;ZQ;T!s/'U!s\-z!tI0{!t%,V!s=-}!sK0~O1Q4T!yV%3!s$aS?^!&0+$jFS?_g02kLS?`!'4C%24!&-p'?_Q?`!$;a&8!s=%4TQ?_!{#'aQ20Q=G!tv%=JQ!$X['!$XJ'!$X9'!$X$'!$Wo'!$W^'!$WM'!$W<'!$W''!$Vr'!$Va'!$VP'!$V?'!$V-'!$Uu'!$Ud'!$US'!$UB'!$U1'=^!s/&!$Ae-;{!$Ae<!sB82!s=93!s=94!s=95!s=96!s=97!s=98!s=88h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=%!$]=L!s$cQ8\Q>:Q9H!s/'J!s/&>?!s8,4TQ>:!#3E&b!s]'!#=E$>:O2S?cQ!$H-$!sq%9J!#3z%cO1O3Q?b!sU&!s%&ZQ1CO2S?dQ9iO2S?eQ;ZO2S?fQ;\Q!s4$!s/$dQ9iQ;\!sV%!'B7$O4!$+j$95!vZ%!sYEG!sY+E!tb&f!#71%9S?gQ;@Q4yQ;Yg02lRS?hQ4V!&GN$2S?!sp$!s9,Q!sU$O4S?jO2Q1IQ?ig02m[Q1RQ?XQ8}Q4zQ?YQ?Zg02n\Q1p!#>g$g02ohS?k!xN$_O2Q?VO5Q!&H^&8Q?jO3dQ4{g030HS?lQ16!,@=$6f1!+CQ%IQ16f2O1f!$Y@$!&K;$37f3f2O2!s/%1O2O3S?m!#FL$!sI,!${P$!s/$0O2!sc&6f3O1!sA$!'PP%S?nQ?m!sB&4O1!t$$!sB&g030ff2!tJ%f0!/6G/!s-%0i3B2b!#En$Bi3C2b!#JZ$Cp!#v9%oQ!uM4?npB113B!s+$C!s+$0S?pf0Q1<Q1rQ8MQ1pO1S?q!#vo&p!w<%!uM$!sK%!uO$Q1<Q?qO2O3dO!#L?$Cf4f3!u#&L!'UZ,Pg031JS?r!$TS%R!$TS:O!$YJ4?sg032OQ?gO1S?tf!'fx&?!#H=%!3+Z$33Sg034[Q;]g035cO2Q?tO2O2Q2CO3S?u!&GL%2E!w^%S?v!&K~%!+RV5!u#%6fS?w!#GN%PQ?sQ?gO4!'Wj4!+UB%3!+UB&!s@%f0!&H\%!u5$7j!u5&xO2O1g038lS?yQ?s!s_$g03:3!sG&zO!'k#$!'rY&pB!'VE$!vk/Q!vf+S!vf;P!vf6{Q!v\0!v1+!v$+U!v$8Q!u{+QQ?{!u{:S!u{&Q!u{:{Q!uq%Q?yQ?{!ss&!ub9!'\%I!-HU%3!-HU$S?|!'\+~!'\+,!-HX;3!-HXF3W!z;%}O!'\/N!xd2U!xd;R!xd6~!xd=!tT3!x[0SQ?~!x[/?|!xD5~!xD/~!s\&!xD3!u10V!u1;S!u15@0Q?tf1!u15!vk+X!zoBTQ@0!zo:V!yU&T!zo11!uQ&@0!uQ-@!xM$T!uQ3!zgJY!t8&!2pW$S@1!zg~!zg/V!zg<T!zgG[!zg$@!'cpP!xV+X!xV;U!$e\4?tf3!xS6Ef6f1O2Q@!xP?W!t>&Y!t>;V!yn63!y&/@1!xk+4!xk'3!xk/3!t6%!xk4!t}47!t}$!v\%\!zXBX!u-&Z!u-;W!u-64!{2:!-FU%3X!{215!uE'4!uE/4!sP%!uE0!{0J!+``%3!+``$S@!'kw~!'kw-!+`c;3!+`cF3!+`cT!xG29!xG-^!xGB[!xG&]!xG;Z!xG66!zO0!x0,8!x0'6!x0/6!t6%!x02!tR-\!tR&^!tR;[!tR67!ys:!-C:%3\!ys19!ti'7!ti/7!sP%!ti-!yqJa!t4&_!yq&8!yq~!yq/^!yq<\!yqGc!yqT!wk+^!wk&`!wk;]!#6$5!y<-8!wQ+<Q!&ik-a!sv;^!xc69!x'/9!wG%!x'0!wn3!+h;%3!+h;$S@:!tT+=Q8M!#d~$@;g03;6S@<Q@<!sS%>gg03<8S@=!,p2$MCO2S@>O3Q?<Q@=!,z%$!s;%?!tL+S@@!#zd+!uk%!t=2!uk+b!uk;_!uk6AQ?[!uk+A!to%?a!uk>c!uk&a!{i1>Q@;Q!u[+aQ>gQ!uI+!u<,!y2%ef0O1Q@@Q?oQ!#N%'wQ@;!#My&v!#My2w!#My'@;!#My/!zB&1!3WZ$vQ1qg03=5!s4%O2dO3Q@;O3Q7HQ1=Q@;!sS$!uI3e!uI&c!x6&B!uL+@f0!uK,c!uK3S@!/'A$O3i3D1bpB013Df1Q1w!,8k$!t63d!t6&b!vY1?!us$!t4'b!vY:g03=XS@D!#3GFg!t7&e!t7&!#3D~!#3D'd!#3D;b!#3DFi!#3DNf@Q@D!uw>!-B$%3d!w01AQ!3\i'!v0~!v0+!-B9;3!-B90:fAQ2=O2!v71EfC!#<Y,!-BFGQ@CQ3!}j'!{,/!yx$C!uo~!uo%Q@CQ@C!xa%!uq%!3QQ0Q@C!$It%!v'%!sS&`!tb&{!u,$C!$]R$!#5Z$5!v?&@!v?8B!v?-g!v??!w<%!,NmN3c!,Ie&!#6F4b!v%B!xO$<O;g03>!/PMHp,3HLb!t=,+03d!tB1c!tBEbQ1~Q@>f0OJQ!%+^+~Q9TQ?kQ1@Q@>O2S@EO1S@FO2S@G!$n%$@H!'8;%2{!%,C$@IQ2mQ@Gp!/]|%!sE'}!sE&J!sE%!-ue'!sJ%!/];%~Q@FO!w0L!#5K%i!#5K&S@K!w>=h!uzEgO<O;!xr+!s+8f0Q>KQ>FeQ7HQ9iQ28!s+$!vL,!'u#$S@L!$AC%0130Q>oQ2mQ>v!s:$eS@MQ@Eg03??S@N!#=]-OO6S@P!t%1yQ!vp&L!vp'!s{%g03@OQ!wW%Q!w$$aQ!w`%R!$mbb!$Y|W4!'JK,!'IGVm!$}`+4v!$76$@S!$70H!s[$@S!s[$Q4!2x`1!$2IF!uk'~!'Gs,!2v:$}O2S@T!$s}'@T!s9$f!zt$!#34,!$0B%f!2vM,YO!$XV-!'B^;pB21!'ht%!sJ$3!sJ$3!sJ$3=i3E4cstr!s4$E!x{,>v!x{'S@UeQ!s&$EQ@OO6!yS4!|~%L!|~0!zU&@QQ!yCh!yF7!&f~+<SO4S@V!yVD!yKV9!$=G$oQ1!'SN$q!3#&I!'Sz$!y=-!zy`!tT&!zy%!tZ+u!$?<&@!2?~N@W!{+]!xD$1!wZ,!{2%9R!2~]%!3#5'!#pS$!'OE+f1f2O!'Ln$`f3!'M'$@X!{b&!2?G+@Y!{b@pB1131!$vs+PB!z2,fX!#HA%!{s`!{k-J!#6N&!{;-!{i:!#9P'!#7B%3!#6='A4!sA$2vQ1g!$m;$fU!$i'V!$u9>!zD@bQ!%@?-!${LD2mQ:{Q?5!wE$!0:@9!$YVN!ub~!ub3>!#8,,:b!}`1!umF?6Q1|Q:{!{+&!uuhO8!y3/UO3!yW+O5!#?hQe!#N5'!#?e;d!#?eDc!#C}%BC!#C}O3HFS!tC+!t_&f!#AI+Z!tV1e!tVEdQ6|!#KQ%!$qzu!y<@WQ9QQ!%<o'!#=QM!#UG$1|Q9R!#4g%[Q@[O3!#4P-Q!+A{&!y@TL!x~NQ@Z!#T'+!x|;e!#L~EO<O;Q33!#N+{!#V2&g!yB,\!#WC+]Q@]!y`$!#NJ9]O4S@^!#NM/!sV$dO3S@!3O'+Q@]!#NP/S@`!#NS%DQ2=O2S@a!#NV2F!#NV,!+z+5S@bO2S@cO2S@dO2S@e!%Qf$!4<#BQ!uI$!wY=f!wYHS@fO!'=?$!4>k+!vE%3S@g!zE'J!-vl$3fO2Q1NO3S@h!ts&!y]K]Q@f!05b&Q@]O1S@!%hQ$]Q1^!uA%O3S@jQ1_!uL$!0-T$S@kO2S@lO2f0Q33Q@iQ@lg03CSQ7=!xZ%!wl%3g03DeS@m!s;&\Q6|Q@?Q!s7&!s<%1~Q@>g03F0!s6$O1Q!$aW$!%&:'@GO2O2g03G9S@nQ9iQ@EQ9!tv$!%&1-2O2S@oO2S@pQ4AQ@oQ@L!#E\+f0Q28!#=N$>{p+031f2!$b,%!sV+>vO2S@q!#kc$!s<,!%&S$@rQ9_Q@pQ@q!sB,!%&8&@p!$aQB@oQ@o!#ar%!tt%s!%&8%!%$\,@r!#5`S?4Q!${h,<O2S@t!#Zc$!${h[p!$RZ'2!$RZ%!$R`&Q>KQ@PO8!wh&!$f64!#Tr%?O2S@u!#QX$vO2O2Q!w~&u!w~,6|!u~&w!vj&!sk'!#R9&x!x'14Q@N!#hE-yO6Q?Ip+02L!x8,!sr'?FO2S@z!x8&!s<+!$f~$@{!x8$wQ@z!sB-!$fc%@w!x8I@s!$fc%!$e&,@{!x,UQQ!$X'E@tp,1Sf9p+01Ep+01Jp+037!$X1j!xU4!u<S>YQ!%OBKp+0!/eI%p+033!%OHa@|!#HU&4!#Xp%@x!#Xa-!#Q+^??Q?A!%K+Cp+0!/-r$Hp+035p!+>a_pB!%<n,@}Q2mQ?F!#Zm$Q@uQ@yO6S@~O8O5Q33Q@jQ@kg03GU!#7T$O2Q!%9b+eQ>!%ug%>tQ8K!#6A%HaSA0Q@?Q@KQ?<f1QA0Q@>p!#]u%f1p+030!%6T%5O5!y+0@ke!%pM%33Q@gQ@hp+03`p+03_!s=+^Q@eQ!3lx&Q@]!4-c6!s=$!4%0+SA1!sA1!3|2'SA2!s@1!3wd1SA3!sF1!3sz'SA4!s=-!3s~'SA5O2SA6O2SA7O2SA8!v4$IiSA9!sS$\!+aX+!#:I$A!%iO&g!s@,1~Q@!1=~/!sC-O5SA:!sB3!4'l5!s@&!3~m4!s?&!3zF:!sE&!3v[1!s<&!41T3SA;!sG,h!ts-p!$@N$!sA'i!u60!1B|/3j!u6<j!u6;j!u6Aj!u68j!u68=!0oH%!-0v$C!0U1<!$t}U!#PxB!#\08!%m?P>j!#YU&!%m<W>!'&Z7!'6Y[SA>!%-Ya!vRZ!%MCO>j!#]i$A?Q!%MCek!%MCG!vhSp!#7P,!t8&2H!%I7$A!%,x$eSAAQ>KQ>oQ@HeSAB!#XWr!#azU!vp%!#[R,!#YCD!{#,!0o~H!$t;&Q5=!%XD$A!+ec$Q?!$sd$Q?6QAC!#YUk!tA&A@!%I\$!#rS%HO2O2eO=QA>QAAQ@|Q!#<;$@!#p&$SADeSAE!%7Ld!$w65!+L',!+K3D!+IQD!+CXD!+?TD!&kQD!+=bD!+<SD!+;qa!zY&!+;GOxQ<dO3SAF!zg2!$|p+!$|tn!xa=|Q:~Q;1Q;2Q;3Q;4Q!+7i/|Q;6!{q&!%IB$Q!+7V-8!%3b$AHQAGO!#ii-!s+G!$|5Of!+7NKZf~p+01@!#FZ8?SAI!}c-!#k,Y!}o,6|!}o&v!}o-33QA1QA8Q!#Bw+!#?l&!#Bx5!sA+!#By'A:Q!#A21!#@S+!#A3$A<QA=!#?~/k!#El0J!sC3!#@{8k!#@{@k!#@{7k!#@{3SAK!sE,l!tX/!-0G,3m!tq1L!t90n!tq;n!tqAn!tq8n!tq6M!#Bl/D!0qKA!#C:~!#C:~!%m'2NO2O3SAN!#CP_!%lv%NO2SAO!#C[qP!#C[~!#C[iAN!#C[%Q!#C[eAO!#C[~!#C[/O!#C[%R!#C[&SQ>KQ!#CT~!#CTLQ!#CTS!{',!#CTU!zz$T!#CT4T!#CTsR!#CT/O!#CT'PQASQ@|Q!#CB~!#CB~!#CB~!#CB~!#CBBQ!#CBM!#C4$!zG-!#C4~!#C4Z!{Q$U!#C40AHQAU!#C%~38Q!#B8nR!#B8/O!#B8-2QA7!#B8,!#>t%!#B75!s@'!#B6=!#?Y'!#B51AJQ!#@a1!sP+f0QALQAM!#?l/o!#a//V!sB3!#@O>o!#@O7o!#@O1SAW!sC+40!t]1!s>+1!tT0X!t5/42!tT@42!tT742!tT4Y!#A{/!17QB!#BI81!#BIG1!#BI~!#BIwQ!#BI$Z!#BIfQO2SA[!#BIq\!#BI~!#BIjZ!#BI%]!#BIf[!#BI~!#BI/R!#BI%^!#BI&_!#BI~!#BIP]!#BITZ!#BI]!zz$`!#BI4`!#BIs^!#BI/R!#BI'\QA_!#BI~!#BI~!#BI~!#BI~!#BIF]!#BITZ!#BI~!#BIc!{Q$a!#BI4a!#BI~!#BIq^!#BI/R!#BI-3QA6!#BI,!#?#/!#BO5!sF1!#BU=!#?p1!#B[C!sV2!#Ba-AVQ!#AQ1!sS6XQAY!#@}/3!#|}5b!sH3!#AG53!#AG/SAc!sA,4!tH7!sD+5!t?6d!t?06!t?86!t?2e!#B^/F!#][G!#C+20!#C+G!#^O~!#^O~!#^OBZ!#C+$f!#C+fZO2SAg!#C+qh!#C+~!#C+jf!#C+%i!#C+fg!#C+~!#C+/[!#C+%j!#C+&k!#C+~!#C+Pi!#C+Tf!#C+]!zz$l!#C+4l!#C+sj!#C+/[!#C+'hQAk!#C+~!#C+~!#C+~!#C+~!#C+Fi!#C+Tf!#C+~!#C+c!{Q$m!#C+4m!#C+~!#C+qj!#C+/[!#C+-4QA5!#C+,!#?+%!#B~5!s@'!#Bx=!#?i'!#BrC!sP+!#Bl@!sM0!#Bf&AbQ!#Aq1!sM0dQA!3fa/47!$@l/n!s?0!$@n,o!s?,8!sy1!s>+9!sp0p!s?,:!sp0q!#BE/G!#AQG!#Bk~!#Bk~!#Bk~!#BkB_!#Bk$r!#Bkf_O2SAs!#Bkqt!#Bk~!#Bkjr!#Bk%u!#Bkfs!#Bk~!#Bk/`!#Bk%!%':&Aw!#Bk~!#BkPu!#BkTr!#Bk]!zz$x!#Bk4x!#Bksv!#Bk/`!#Bk'tQAw!#Bk~!#Bk~!#Bk~!#Bk~!#BkFu!#BkTr!#Bk~!#Bkc!{Q$y!#Bk4y!#Bk~!#Bkqv!#Bk/!|S,!#Bb'!#?1%!#Bb5!s@'!#Bb=!#?n'!#BbC!sP+!#Bb@!sM0!#Bb<!sM0!#Bb&AnQ!#B61!sM0pQAqf!#?z-G!#x;GF!sLH!#yU~!#yU~!#yUxc!#Ab$z!#AbfcO2SA{!#Abq|!#Ab~!#Abj!'#r%A}!#Abf{!#Ab~!#Ab/d!#Ab%~!#Ab%B0!#Ab~!#AbP}!#AbTz!#Ab]cO2SB1!#Ab3B1!#Abs~!#Ab/d!#85'|QB0!#Ab~!#Ab~!#Ab~!#Ab~!#AbF}!#AbTz!#Ab~!#Abc!{Q$2!#Ab3B2!#Ab~!#Abq~!#Ab/!|S'!'gv,@^eQ33Q@_Q@d!$v</!58f0p+03d!58i%SB3O!$vQ0!4~00!sR&!5b~$B4O5SB!sU2A!sU6!5bT$B6O5SB7!sU1H!sU6!%&/$B8O5SB9!sU1N!sU6!5a9$B:O5SB;!sU1U!sU6W!sU%<O5SB=!sU1\!sU6]!sU%>O5SB?!sU1b!sU6!wM$SB@O5SBA!sU1h!sU6i!sU%BO5SBC!sU1n!sU6o!sU%DO5SBE!sU1s!sU6u!sU%FO5SBG!sU1y!sU6{!sU%HO5SBI!sR,!2T+33d!2T+%SBJO5SBKO2SBLO2SBMO2SBNO2SBOO2SBPO2SBQO2SBRO2SBSO2SBTO2SBUO2!#IJ+!zL%B3!#IJ4!s@+!${b6!sC'O5SBV!sB3!zs$B4!$CX1g!z]&B6!s?5!zG$B8!s?5!z1$B:!s?5!ys$B<!s?5!y]$B>!s?5!yG$B@!s?5!y1$BB!s?5!xs$BD!s?5!x]$BF!s?5!xG$BH!$F1-g!x1&BJ!${J+!s$1SB!#LF+3h!~~6e!5Di'p+03:!sS,i!sS6f!5E>+B!$Fj/3j!#3U5g!5ED4!sQ&A!sQ6C!sQ9H!sQ6J!sQ9N!sQ6Q!sQ9U!sQ6W!sQ9\!sQ6]!sQ9b!sQ6d!sQ9h!sQ6i!sQ9n!sQ6o!sQ9s!sQ6u!sQ9y!sQ6!2rq%!sN/!#3%4g!3/O,!s$7SBYf1i3F5HFRM!#=o$F!#P]0!#QQ4!#D</!#DN$7mQ7o!#PE~!#PE,!5U4'!#P/^35O2SBZ!#P/D!/M%5SB[!uy;!#G'-!#OW~!v,$!5Wf$!#OIaBZ!#OIL!/P,A!sx&36!#O1$B\!#O1&]!vM<!'th%!w'8^!w'GQ!'Q}%!tiC@HeSB_!sx<!#PCt!wc%!#PCO!{?,!#PCK5?!#P0-5>O!#P0?!vC6!sn&B\!#Op-36O!#Op%B[Q!x+=!#In/!''n2{!,_F,vO3SB`!'rK<!'M5[:!,Op;4O6O!'rA]!s|:5O6SBa!t#-!'qT$!#MbJ2!'Bv7!&|N&1O2SBb!%i}$PQ7yf!'8@%!#4b$1|f2!&}W+Bc!#M53!#Lo/2!'i},|!+Xv-!%Ek&Bp+02oO6!y4ASBd!};H!xq9uQ!xca!'?pO!'>n$!wPG!w>,BbQ2mf1!'$_,7!|d%!,QM&!#5z&c!/u3%f!w<=!-{u1p+01Dp+031!%n4/!#4UBADeSBe!#<OA!w49!-q/'zQ:TO!-[e2y!wH,O3SBf!wM+!%ukD!#YwE!-IcZ:qQBaO7SBg!#Xf_!#6j%!#XfN!#6j,!#X^V!#<6'!#X:'1PQ<ZQ2mf3!-CX&Bh!s;$]f5O2SBi!#XJ/@X!#?h%j!#<l$>Z!#7k%@QBjO!#XJ:!#X25!,-{%!%1]5T!~E-7SBk!zDA!#8V+!#Ws,!#8V+33QB5QBU!#P<,!#OA%!#P<5!s@'!#P<'BVQ!#LG1<!#LG5!#KD%p+03:QBXQB!$QH/3k!s\6h!5W^+Bl!sT3A!sT6!#K}6k!#K}5h!#K}8k!#K}5h!#K}8k!#K}5h!#K}8k!#K}5h!#K}8k!#K}5h!#K}8k!#K}5h!#K}8k!#K}5h!#K}8k!#K}5h!#K}8k!#K}5h!#K}5k!#K}5h!#K}?SBm!se,l!y-6i!5^23p+03m!sP6j!yX-!4W2/3n!yX6k!yX9n!yX6k!yX9n!yX6k!yX9n!yX6k!yX9n!yX6k!yX9n!yX6k!yX9n!yX6k!yX9n!yX6k!yX9n!yX6k!yX9n!yX6k!yX6n!yX6k!yXBo!$@O$!#RL%!3/SA!#Rr~!#RrhG!#Rrf;O2SBp!#RrYq!#Rr~!#RrLH!#Rrfp!#Rrs<!#Rr%r!#Rr&sQB^Q!#QH~!#QH4H!#QHTG!#QHTJ!#QH/!'q/&!#QHTr!#QH/<O!#QH&qQBsQBdQ!#GMI!#Fi~!#Fi7!#FJbH!#FJTG!#FJqBhQ!#F-5!~|$t!#F-4tO!#F-OQ!#EaJr!#Ea/!xo+33QB7QBT!#Ea,!#mc%!#Ea5!s@'!#Ea=!#={3e!#={'p!#Ea0BlQ!#?_1A!#?_5!5c]+BnQBo!#:o/o!sY6!5j1+SBu!sT3H!sT6!#?=6o!#?=5l!#?=8o!#?=5l!#?=8o!#?=5l!#?=8o!#?=5l!#?=8o!#?=5l!#?=8o!#?=5l!#?=8o!#?=5l!#?=8o!#?=5l!#?=5o!#?=5l!#?==SBv!sc+40!xY6m!5ik3p+041!sP6!67<+SBw!u3/42!y'6o!y'842!y'6o!y'842!y'6o!y'842!y'6o!y'842!y'6o!y'842!y'6o!y'842!y'6o!y'842!y'6o!y'842!y'6o!y'542!y'6!6&z>SBx!#E@/E!#E@G!#Ef~!#Ef~!#Ef'O!#Eff@O2SBy!#EfYz!#Ef~!#EfLP!#Effy!#EfsA!#Ef%{!#Ef&|!#Ef~!#Ef8P!#EfTO!#EfTR!#Ef/QO!#EfZ{!#Ef/AO!#Ef&zQB|!#Ef~!#Ef~!#EfFP!#EfTO!#Ef~!#Ef'!~|$}!#Ef4}O!#Efx{!#Ef/!xo+33QB9QBS!#Ef,!$42%!#Ef5!s@'!#Ef=!#=t3e!#=t'p!#EfB!sb4i!5o+-!#Ef'BuQ!#@91H!#@95!s_-wQBx!#;t/3!sY540!5ot+B~!sT3N!sT6!#?o63!#?o440!#?o83!#?o440!#?o83!#?o440!#?o83!#?o440!#?o83!#?o440!#?o83!#?o440!#?o83!#?o440!#?o53!#?o440!#?o;SC!#EH,4!x+61!5uF3p+045!sP62!xV,C1!u106!xV63!xV96!xV63!xV96!xV63!xV96!xV63!xV96!xV63!xV96!xV63!xV96!xV63!xV96!xV63!xV66!xV63!xV>2!#EE/F!#DwG!#Ek~!#Ek~!#EkQW!#EkfGO2SC3!#EkXC4!#Ek~!#EkLX!#EkeC3!#Eks!&;%%C5!#Ek%C6!#Ek~!#Ek8X!#EkTW!#EkTZ!#Ek/YO!#EkYC5!#Ek/!&/F'C4QC6!#Ek~!#Ek~!#EkFX!#EkTW!#Ek~!#Ek'!~|$7!#Ek3C!,?R&!#EkqC5!#Ek/!&57-B;QBR!#Ek,!$R^%!#Ek5!s@'!#Ek=!#\63e!#=m'!#EkC!sb4i!5z/-!#Ek=!s_4m!s_0!#Ek&B~Q!#@k1N!#@k5!s_,C1QC2!#<y/7!sY64!5{U+C8!sT3U!sT6!#@I67!#@I54!#@I87!#@I54!#@I87!#@I54!#@I87!#@I54!#@I87!#@I54!#@I87!#@I54!#@I57!#@I54!#@I9SC9!s_,8!wW65!6$U649!sP66!x%-!&X|/4:!x%67!x%9:!x%67!x%9:!x%67!x%9:!x%67!x%9:!x%67!x%9:!x%67!x%9:!x%67!x%6:!x%67!x%<;!#EJ/G!#DVG!#Ep~!#Ep~!#Epw_!#EpfMO2SC<!#EpY=!#Ep~!#EpL`!#Epf<!#EpsN!#Ep%>!#Ep&?!#Ep~!#Ep8`!#EpT_!#EpTb!#Ep/!%pu&!#EpT>!#Ep/NO!#Ep&=QC?!#Ep~!#Ep~!#EpF`!#EpT_!#Ep~!#Ep'!~|$@!#Ep4@O!#Epx>!#Ep/!xo+33QB=QBQ!#Ep,!$q7%!#Ep5!s@'!#Ep=!#zU3e!#=f'!#EpC!sb4i!6+N-!#Ep=!s_4m!s_0!#Ep<!#?d31!s_/!#Ep'C8Q!#AE1U!#AE5!s_-:QC;!#=~/;!sY68!6-R+CA!sT3\!sT6!#@{6;!#@{58!#@{8;!#@{58!#@{8;!#@{58!#@{8;!#@{58!#@{8;!#@{58!#@{5;!#@{58!#@{7SCB!s],<!w&69!w]/!sP+=!sP6:!wT-C!u,0>!wT6;!wT9>!wT6;!wT9>!wT6;!wT9>!wT6;!wT9>!wT6;!wT9>!wT6;!wT6>!wT6;!wT:D!#EO/H!#D5G!#Eu~!#Eu~!#Eu~!#EuAg!#EufTO2SCE!#EuYF!#Eu~!#EuLh!#EufE!#EusU!#Eu%G!#Eu&H!#Eu~!#Eu8h!#EuTg!#EuTj!#Eu/iO!#EuZG!#Eu/UO!#Eu&FQCH!#Eu~!#Eu~!#EuFh!#EuTg!#Eu~!#Eu'!~|$I!#Eu4!,Ap0!#EulG!#Eu/!xo+33QB?QBP!#Eu,!%7m%!#Eu5!s@'!#Eu=!$@y3e!#=_'!#EuC!sb4i!66R-!#Eu=!s_4m!s_0!#Eu<!#?]31!s_/!#Eu=!s_45!s_0!#Eu&CAQ!#Aw1\!#Aw5!s_-CQCD!#?'/?!sY6<!sY+SCJ!sT3b!sT6!#AU6?!#AU5<!#AU8?!#AU5<!#AU8?!#AU5<!#AU8?!#AU5<!#AU5?!#AU5<!#AU5SC!%cQ+4@!vU6=!w0/!sP+A!sP6>!w#-!&xc/4B!w#6?!w#9B!w#6?!w#9B!w#6?!w#9B!w#6?!w#9B!w#6?!w#6B!w#6?!w#8M!#ET/I!#ClG!#Ez~!#Ez~!#Ez~!#Ezgo!#Ezf[O2SCN!#EzYO!#Ez~!#EzLp!#EzfN!#Ezs\!#Ez%P!#Ez&Q!#Ez~!#Ez8p!#EzTo!#EzTr!#Ez/qO!#EzZP!#Ez/\O!#Ez&OQCQ!#Ez~!#Ez~!#EzFp!#EzTo!#Ez~!#Ez'!~|$R!#Ez4RO!#EzxP!#Ez/!xo+33QBAQBO!#Ez,!%VP%!#Ez5!s@'!#Ez=!$_J3e!#=X'!#EzC!sb4i!sb+!#Ez@!s_4m!s_0!#Ez<!#?V31!s_/!#Ez=!s_45!s_0!#Ez<!s_49!s_0!#Ez&CJQ!#BQ1b!#BQ5!s_-LQC!&zC/4C!sY6!6q4+SCS!sT3h!sT6!#B/6C!#B/5!6q784C!#B/5!6q784C!#B/5!6q754C!#B/5!6q74SCT!sY,!6t654!6K^/!sP+!6L054B!vR-U!u%0F!vR6!6p584F!vR6!6p584F!vR6!6p584F!vR6!6p554F!vR6!6p54SCV!#EY/J!#CKG!#F#~!#F#~!#F#~!#F#~!#F#1w!#F#faO2SCW!#F#YX!#F#~!#F#Lx!#F#fW!#F#sb!#F#%Y!#F#&Z!#F#~!#F#8x!#F#Tw!#F#Tz!#F#/!&=v&!#F#TY!#F#/bO!#F#&XQCZ!#F#~!#F#~!#F#Fx!#F#Tw!#F#~!#F#'!~|$[!#F#4[O!#F#xY!#F#/!xo+33QBCQBN!#F#,!%u8%!#F#5!s@'!#F#=!$}x3e!#=Q'!#F#C!sb4i!sb+!#F#@!s_4m!s_0!#F#<!#?O31!s_/!#F#=!s_45!s_0!#F#<!s_49!s_0!#F#<!s_4=!s_0!#F#&CSQ!#C'1h!#C'5!s_-UQC!%}%/4!73m54!6{N+SC\!sT3n!sT6!#Ba6!73p54!6{Q84!73p54!6{Q54!73p54!6{Q2SC]!sW,!6}{54!6UA/!sP+!6Uk54F!u}-!7Q~/4J!u}6!6zO84J!u}6!6zO84J!u}6!6zO54J!u}6!6zO2SC_!#E^/K!#C&G!#F+~!#F+~!#F+~!#F+~!#F+V!6cf'!#F+_gO2SC`!#F+Ya!#F+~!#F+K!6f@$!#F+b`!#F+sh!#F+%b!#F+&c!#F+~!#F+7!v9%!#F+O!ym,!#F+K63!#F+-62O!#F+Zb!#F+/hO!#F+&aQCc!#F+~!#F+~!#F+E!wl&!#F+N!wl-!#F+~!~|$d!#F+4dO!#F+xb!#F+/!xo+33QBEQBM!#F+,nQ28QBD!#F+5!s@'!#F+=!%DS3e!#=J'!#F+C!sb4i!sb+!#F+@!s_4m!s_0!#F+<!#?H31!s_/!#F+=!s_45!s_0!#F+<!s_49!s_0!#F+<!s_4=!s_0!#F+<!s_4!6]&/!#F+'C\Q!#C]1n!#C]5!s_-^QC_!#B:/!7>a54!7,h+SCe!sT3s!sT6!#C;6!7>d54!7,k54!7>d54!7,k0SCf!sU,!7/h54!6^|/!sP+!6_N54J!uP-g!t}0N!uP6!7+i84N!uP6!7+i54N!uP6!7+i0SCh!#Ec/L!#BaG!#F1~!#F1~!#F1~!#F1~!#F1}8!#F1fmO2SCi!#F1Yj!#F1~!#F1L9!#F1fi!#F1sn!#F1%k!#F1&l!#F1~!#F189!#F1T8!#F1T;!#F1/:O!#F1Zk!#F1/nO!#F1&jQCl!#F1~!#F1~!#F1F9!#F1T8!#F1~!#F1'!~|$m!#F14!'EG<!#F1`k!#F1/!xo+33QBGQBL!#F1,sQ28QBF!#F15!s@'!#F1=!#=C23e!#=C'!#F1C!sb4i!sb+!#F1@!s_4m!s_0!#F1<!#?A31!s_/!#F1=!s_45!s_0!#F1<!s_49!s_0!#F1<!s_4=!s_0!#F1<!s_4!6g:/!#F1=!s_4!6g:/!#F1'CeQ!#D71s!#D75!s_-gQCh!#C?/!7IU54!78&+SCn!sT3y!sT6!#Cm3!7IX54!78,-SC!'-r,!79U54!6h_/!sP+!6i154N!t{-p!t{0R!t{6!77'54R!t{6!77'-SCq!#Eh/M!#B@G!#F6~!#F6~!#F6~!#F6~!#F6~!#F6G@!#F6frO2SCr!#F6Ys!#F6~!#F6LA!#F6fr!#F6ss!#F6%t!#F6&u!#F6~!#F68A!#F6T@!#F6TC!#F6/BO!#F6Zt!#F6/sO!#F6&sQCu!#F6~!#F6~!#F6FA!#F6T@!#F6~!#F6'!~|$v!#F64!/6T$!#F6tt!#F6/!xo+33QBIQBK!#F6,yQ28QBH!#F65!s@'!#F6=!#=<23e!#=<'!#F6C!sb4i!sb+!#F6@!s_4m!s_0!#F6<!#?:31!s_/!#F6=!s_45!s_0!#F6<!s_49!s_0!#F6<!s_4=!s_0!#F6<!s_4!6qJ/!#F6=!s_4!6qJ/!#F6=!s_4!6qJ/!#F6'CnQ!#Di1y!#Di5!s_-pQCq!#DD/!7TI54!7BD+SCw!sQ/!#DG4!7BG+SCx!sQ,!7CB54!6rB/!sP+!6rl54R!tN-y!sQ,V!tN6!7AE+SCz!#Em/N!#AwG!#F;~!#F;~!#F;~!#F;~!#F;~!#F;mH!#F;fxO2SC{!#F;Y|!#F;~!#F;LI!#F;f{!#F;sy!#F;%}!#F;&~!#F;~!#F;8I!#F;TH!#F;TK!#F;/JO!#F;Z}!#F;/yO!#F;&|QC~!#F;~!#F;~!#F;FI!#F;TH!#F;~!#F;'xO2SD0!#F;3D0O!#F;x}!#F;/!xo+!#F2'!#<J$B!,AC5!s@+!#F2<!#=/33e!#=/'!#F2B!sb5i!sb+!#F2?!s_5m!s_0!#F2;!#?,41!s_/!#F2<!s_55!s_0!#F2;!s_59!s_0!#F2;!s_5=!s_0!#F2;!s_5!6{z/!#F2<!s_5!6{z/!#F2<!s_5!6{z/!#F2<!s_5!6{z/!#F2'CwQ!#E:0!s_5!6{z/CyQCzf!#?X-!#DB~!#DB~!#DB~!#DB~!#DB~!#DB~!#DB6!73&'!#DB_~O2SD1!#DBXD2!#DB~!#DBL!&SKfD1!#DBr40!#DB$D3!#DB%D4!#DB~!#DB8!&SKU;!#DBTQ!$hx/A!#DBZD3!#DB-40!#>Q&D2QD4!#DB~!#DB~!#DBF!&SKU;!#DB~!#DB'!~|$5!#DB45!#DBxD3!#DB-!xo+O4!s$9Q@_!'iq$`Q@c!#Dg+!,w3+!#Di$g03K7!#Dk'!/qS$!sG'!yY%!yk/!'xM_!x#?:zQ9Q!}B/!|kC!,vh$?5Q?5!,}|&!'w?b>KQ@MO9!s-%Q@|Q@~!,i:0!wM$>!+0n$SD6!wP$x!}L$O!,iMe!'wY~!'wY~!'wY~!'wY_!#7Y$!#3@O:!'wY~!'wY];9!#3m$!'wN,!2as~!'wNo!|7%?F!|7&!,p>'!#qB$@aQ@bQ!2S0,fD!4&',lO!:O0%D7O2SD8Q8Mp,1SO1O3SD!'un$!s]62S!s]+:O2SD;Q8NO3SD<!sW89I!sR&=O2SD>Q8MQ2=O1SD?O3SD@!sZ238O2SDAQ8MQ?\O1SDBO3SDC!sL3!sr$DQ8M!/Ih+SDEO3SDF!sQ3QO2SDGQ!t=%H!sD3WO2SDI!un0J!sJ3dO2SDK!u[&L!sD3oO2SDMQ8MQ6vO1SD!sL$O!sL3uO2SDP!2Vz$DQ!sD3{O2SDR!2Vw$DS!sA/8RO2SDT!2Vq$DUO2SDVO2SD!u-$XO2SDYO2SDZO2SD[O2SD\O2SD]O2SD^O2g03LMSD_Q1=QD8!-go/i!-go:fp!-go3D`g03LkSDaQ?^QD7O2O2O1!vS+f@QD7O!04N$=!vi,2SDbO6QD9!-ew%!s?'Q1=!uX%f0!w>-!}v$DSDcQDb!uw&!sW+!sL,eSDdQ2EfE!tT$f0O6i3G1A!{t$GQ33QD<QD^Q!uh&;!uh&D`Q!u1&:!u1'Nf@QD:!u',NO2SDeO6QD<!t}'N!tw0N!tq,fQDe!tq'N!s@$eSDg!te&:!te%!t`-@QD]!t`'>!t`4=!vk+Q!;=_&!:kM+!4]`$2O1SDhf@QD=!u#+DhO2SDiO6!tW&D>QDh!-j&'Dh!u2/D?!u2,j!sf'?!-kM%!sS$D?!u:$k!u:&=!u:4CQD\!u:'A!u:3!'w1%1QDBf@Q38!ts,BO2SDlO6QDC!th'B!th0B!th'QDl!t]'B!s=$e!tZ%38!tZ4FQD[!tZ'D!tZ4!vn'DEf@Q3!vO-EO2SDmO6QDF!tZ'E!tZ0E!tZ,m!tZ'E!s=$!tZ'!v65HQDZ!tZ'G!tZ4Q!tZ'hf@Q3QO1Q!wx/G!wx2DjQ!wH'3Q!t84JQDY!t8'I!t84W!}I53WO1Q!}8%J!}83DcQ!|V'3W!t94LQDX!t9'K!t94d!|Q/3dO1Q!|F%L!|F,DfQ!{v'3d!t,4OQDW!t,'M!t,4o!vR'!t,$o!x-,!}X$nO6QDO!vR'!}X0D!}X+QDn!w&'N!s=$!x-'o!tZ4QQDV!tZ'P!tZ4u!ua'Of@Q3u!#34+OO2SDoO6QDQ!ul'O!tZ/8O!tZ,o!#31&O!s=$!tZ'u!tZ4SQDU!tZ'R!tZ4{!tZ'Qf@Q3{!tZ,QO2SDpO6QDS!tZ'Q!tZ0Q!tZ,p!tZ'Q!s=$!tZ'{!tZ0!tQ&T!tQ38R!tQ'Sf@Q8R!tQ,SO2SDqO6QDU!tQ'S!tQ0S!tQ,q!tQ'S!s=$!tQ&8R!tQ/!#N0:ae!-Ec$f>f1g03Mof1Q8\Q2?Q38!s/'=!s/&D7!s/':!s/'!sA'3Q!s/'W!s/'oQ4TQ2?!/^?4Q2BQ4{f0O5O2i3H2Hr!u?$!7Y#$0!tk,i3I3HBT!u6$Ii3J4HBT!0;2$J!s+-I!sS'K3Hms!s9$KpB212Ci3L4__rc!s:$L!t2$Ki3M4Hinv!s4$!7a@BCi3N3Hf!tm%N!sSEO2HR!sR$O!sRC!s+$2!sL'!+SI-12U000i3P1e!u-$Pi3Q4Hsok!s4$Qi3R3Hfb!s3$Ri3S3Hv!s3%Si3T5Hpin!uy%Ti3U4Hsc!vN%U!v/$_i3V3HfP!tq$V!tQ$!7^c2!tw9S!tw7!uq1W3HFf!t#$W!sSC!s+$T!sL?!x'%X2P6!sx$Xi3Y3P29!s3$Y!u$Ci3Z2P!#L;$Z!u-E[3P!#M$$3[!xNE\3P2!-9}$\!sSE]3P2!tU%]!tU=i3^4RODF!wl$^i3_4RODS!s4$_i3`4Hstp!s4$`i3a5Hsda!#Nq$ai3b4Hsda!s4$b!t\+!v26213bi3c4Hdo!sb%ci3d3Hdo!s3$d!vm?213di3e3Ht!zJ%ei3f2H!s2%fi3g3Htm!s3$gi3h4Htt'!s4$hi3i4HS8!s4%!5?W$Oi3j3Cml!tC$ji3k6Celem!3TH$k!xBEl5Cbase!sU$l!xEEm3Ce!0G/$m!sSEn3Cst!sS$n!wp?o1a!uG$!#g<$X!ze%!sj$!5C@%!{9A3!w7$2Zi3p5Csta!t@%p!uqEq4Cop!sT%q!uCEr3Ch!#Tm$r!sSEs3Ch!wY%s!sSEt3CB!/Zx$t!sSEu3CD!#3o$u!|9Ev3CH!sS%v!sSC!s+$[!tNC!s+$\!x;?w1C!w[$w!sQ$Ri3x2M!tQ%x!uSEy2MS!sR$y!tWHS!sLHT!sLH]!sLH^!sLH_!w3?!zo+Ti3z2HD!uf$z!v:E{4HPB'!sT${!sTE|3HS!sS%|!wt?}3HL!#3T$}i3~2MF!sY$~i403HAGpB0140!sf+!|W;413HR!up$41!v>Hg!v>B!#yG$`i423C24!t#$2!t#Ha!v7D433C4!s3$43!tT?!sS%43C56!sS$4!tNHb!sL?!#5+$2!+lV&Ri454HAG!t[%5!w+C!s+$!{WR1!tT<012di463HLh!tM$!#cB$!1A@$!7yG$fi472H!xD%7i485regs!tz%8i493MC!s3%9i4:1!sk%:!s_$~i4;2m1!s8$;i4<4regs!s4$<o").
Qed.

Goal True. idtac "d_pro OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition LREGS (R : bvmap 5 word) (n : Z) : Prop :=
  getr R 1 = zw (addr! (AddrU.f_build_tree + 0x1c8)) /\ getr R 8 = zw 1 /\ getr R 19 = zw n /\ getr R 20 = zw S /\ getr R 22 = zw T
  /\ getr R 24 = zw (S + 2976) /\ getr R 25 = zw (S + 5300) /\ getr R 26 = zw (S + 2047) /\ getr R 2 = zw SP.

Lemma d_latch : forall regs m n,
  LREGS regs n -> 1 <= n < 300 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_build_tree + 0x1c8)) : word) m s6u_rom)
                   (mkst R (if 1 <? n then ((waddr! AddrU.f_pqdownheap) : word) else ((waddr! (AddrU.f_build_tree + 0x1d0)) : word)) m s6u_rom)
    /\ (if 1 <? n then OREGS R (n - 1) else EREGS R)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19]%bv = false -> getr R r = getr regs r).
Proof.
  clear Hmc. intros regs m n (P1 & P8 & P19 & P20 & P22 & P24 & P25 & P26 & P2) Hn.
  pose proof HLb as HL'. destruct HL' as (HS' & _). unfold dsl_SIZE in HS'. pose proof Hsp as Hsp'. pose proof Htt as Htt'.
  pose proof elems_range as He.
  destruct (Z.ltb_spec 1 n) as [Cn|Cn].
  - run_open 20%nat [true] NoReads
        [(8, ELit 1); (19, EVar 36); (20, EVar 32); (22, EVar 33); (24, EAdd (EVar 32) (ELit 2976));
         (25, EAdd (EVar 32) (ELit 5300)); (26, EAdd (EVar 32) (ELit 2047)); (2, EVar 34)]
        [S; T; SP; E; n; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL DL DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [oregs HR Hfr | fr_weak Hfr].
  - run_open 20%nat [false] NoReads
        [(8, ELit 1); (19, EVar 36); (20, EVar 32); (22, EVar 33); (24, EAdd (EVar 32) (ELit 2976));
         (25, EAdd (EVar 32) (ELit 5300)); (26, EAdd (EVar 32) (ELit 2047)); (2, EVar 34)]
        [S; T; SP; E; n; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] FC DL DL DP BC. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. split; [oregs HR Hfr | fr_weak Hfr].
Qed.

Goal True. idtac "d_latch OK". exact I. Qed.

Lemma d_step : forall regs m1 m h n,
  DI m1 m h -> OREGS regs n -> 1 <= n -> n * 2 <= HL ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_pqdownheap) : word) m s6u_rom)
                      (mkst R (if 1 <? n then ((waddr! AddrU.f_pqdownheap) : word) else ((waddr! (AddrU.f_build_tree + 0x1d0)) : word)) m' s6u_rom)
    /\ DI m1 m' (ds_heap (pqdownheap (W h) t n))
    /\ (if 1 <? n then OREGS R (n - 1) else EREGS R)
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  clear Hmc. intros regs m1 m h n HD HO Hn1 Hn2.
  destruct HO as (P10 & P11 & P12 & P1 & P8 & P19 & P20 & P22 & P24 & P25 & P26 & P2).
  assert (Hrq : ret_ok (zw (addr! (AddrU.f_build_tree + 0x1c8)))) by (apply ret_ok_lit; [lia | reflexivity]).
  destruct (pq_run regs m1 m h n (zw (addr! (AddrU.f_build_tree + 0x1c8))) HD ltac:(lia) P10 P11 P12 P2 P1 Hrq) as (R1 & m2 & Hms1 & HD1 & Q2 & Hfr1).
  symex_pc_lit_in Hms1.
  assert (HL1 : LREGS R1 n).
  { unfold LREGS. rewrite !Hfr1 by reflexivity. repeat split; assumption. }
  destruct (d_latch R1 m2 n HL1 ltac:(lia)) as (R2 & Hms2 & HX2 & Hfr2).
  exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HD1|]. split; [exact HX2|].
  intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

Goal True. idtac "d_step OK". exact I. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition L3 (h : arr) (n : Z) : deflate_state := build_tree_loop3 (Z.to_nat n) (W h) t n.

Lemma d_loop : forall k n regs m1 m h,
  n <= Z.of_nat k -> DI m1 m h -> OREGS regs n -> 1 <= n -> n * 2 <= HL ->
  exists R m' h', L3 h n = W h'
    /\ msteps s6u_segs (mkst regs ((waddr! AddrU.f_pqdownheap) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_build_tree + 0x1d0)) : word) m' s6u_rom)
    /\ DI m1 m' h'
    /\ EREGS R
    /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r).
Proof.
  clear Hmc. induction k as [|k IH]; intros n regs m1 m h Hk HD HO Hn1 Hn2; [lia|].
  unfold L3. replace (Z.to_nat n) with (Datatypes.S (Z.to_nat (n - 1))) by lia.
  cbn [build_tree_loop3]. replace (1 <=? n) with true by (symmetry; apply Z.leb_le; lia).
  rewrite (pqdownheap_shape (W h) t n). autorewrite with btupd.
  destruct (d_step regs m1 m h n HD HO Hn1 Hn2) as (R1 & m2 & Hms1 & HD1 & HO1 & Hfr1).
  destruct (Z.ltb_spec 1 n) as [Cn|Cn].
  - destruct (IH (n - 1) R1 m1 m2 _ ltac:(lia) HD1 HO1 ltac:(lia) ltac:(lia)) as (R2 & m3 & h' & E2 & Hms2 & HD2 & HO2 & Hfr2).
    unfold L3 in E2. exists R2, m3, h'. split; [exact E2|].
    split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HD2|]. split; [exact HO2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - replace (n - 1) with 0 by lia. replace (Z.to_nat 0) with 0%nat by lia. cbn [build_tree_loop3].
    eexists R1, m2, _. split; [reflexivity|]. split; [exact Hms1|]. split; [exact HD1|]. split; [exact HO1 | exact Hfr1].
Qed.

Goal True. idtac "d_loop OK". exact I. Qed.

End PhaseD.
End Walk.
End FXG.
